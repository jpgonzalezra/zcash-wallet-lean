module

public import ZcashWallet.Search

@[expose] public section

namespace ZcashWallet

/-- The Ironwood and Orchard notes of a wallet from NU6.3 on, or of a selection from it,
each oldest first. -/
structure PoolNotes where
  ironwood : List Nat
  orchard : List Nat
  deriving DecidableEq, Repr

def PoolNotes.sum (notes : PoolNotes) : Nat :=
  notes.ironwood.sum + notes.orchard.sum

/-- A transaction paying one Orchard receiver from NU6.3 on, with no change output. The
Ironwood bundle carries the Ironwood spends and the recipient output, padded to two actions.
The Orchard bundle exists when Orchard notes are spent, one action each, padded to two. -/
def minPoolShape (selection : PoolNotes) : TxShape :=
  ⟨0, 0, 0, 0, if selection.orchard = [] then 0 else max selection.orchard.length 2,
    max selection.ironwood.length 2⟩

/-- The same transaction with a change output in the Orchard bundle, where a spend and an
output do not share an action. -/
def orchardChangeShape (selection : PoolNotes) : TxShape :=
  ⟨0, 0, 0, 0, selection.orchard.length + 1, max selection.ironwood.length 2⟩

def minPoolFee (parameters : Parameters) (selection : PoolNotes) : Nat :=
  fee parameters.marginalFee parameters.graceActions (minPoolShape selection)

def orchardChangeFee (parameters : Parameters) (selection : PoolNotes) : Nat :=
  fee parameters.marginalFee parameters.graceActions (orchardChangeShape selection)

/-- The turnstile: change returns to Orchard only when less value returns than the Orchard
notes remove, measured by what would remain at the changeless fee. Otherwise it goes to
Ironwood, where it shares the bundle's actions and adds nothing to the fee. -/
def ChangeInOrchard (parameters : Parameters) (payment : Nat) (selection : PoolNotes) :
    Prop :=
  selection.sum - (payment + minPoolFee parameters selection) < selection.orchard.sum

instance (parameters : Parameters) (payment : Nat) (selection : PoolNotes) :
    Decidable (ChangeInOrchard parameters payment selection) :=
  inferInstanceAs (Decidable (_ < _))

def poolFee (parameters : Parameters) (payment : Nat) (selection : PoolNotes) : Nat :=
  if ChangeInOrchard parameters payment selection then orchardChangeFee parameters selection
  else minPoolFee parameters selection

inductive PoolOutcome where
  | funded (selection : PoolNotes) (fee change : Nat)
  | insufficient (required available : Nat)
  deriving DecidableEq, Repr

def PoolOutcome.answer : PoolOutcome → Answer
  | .funded selection fee _ => .funded selection.sum fee
  | .insufficient required available => .insufficient required available

def eligiblePools (parameters : Parameters) (wallet : PoolNotes) : PoolNotes :=
  ⟨wallet.ironwood.filter (fun value => parameters.marginalFee < value),
    wallet.orchard.filter (fun value => parameters.marginalFee < value)⟩

/-- The change strategy on a fixed selection: it reports the inputs short of the payment
and the changeless fee, then of the payment and the fee with change, then of what the
change lacks to reach the dust threshold. -/
def balancePools (parameters : Parameters) (payment : Nat) (selection : PoolNotes) :
    PoolOutcome :=
  let minFee := minPoolFee parameters selection
  let fee := poolFee parameters payment selection
  let total := selection.sum
  if total < payment + minFee then .insufficient (payment + minFee) total
  else if total < payment + fee then .insufficient (payment + fee) total
  else
    let change := total - (payment + fee)
    if change = 0 ∨ parameters.dustThreshold ≤ change then .funded selection fee change
    else .insufficient (total + (parameters.dustThreshold - change)) total

/-- What the data source returns from one pool: its oldest notes up to the first that
brings their value to `required`, or all of them. -/
def shortestPrefix : Nat → List Nat → List Nat
  | _, [] => []
  | required, note :: rest =>
    if required = 0 then [] else note :: shortestPrefix (required - note) rest

/-- The notes the selector balances for a requirement: those of the first pool that covers
it alone, Ironwood before Orchard, or those of both. -/
def trimmedSelection (required : Nat) (wallet : PoolNotes) : PoolNotes :=
  let ironwood := shortestPrefix required wallet.ironwood
  let orchard := shortestPrefix required wallet.orchard
  if required ≤ ironwood.sum then ⟨ironwood, []⟩
  else if required ≤ orchard.sum then ⟨[], orchard⟩
  else ⟨ironwood, orchard⟩

/-- The greedy loop over two pools: balance the selection, and on an insufficient-funds
report select again for the value it asks for, stopping when the data source offers no more
value than was balanced. `passesLeft` bounds the loop. -/
def selectPoolsFrom (parameters : Parameters) (wallet : PoolNotes) (payment : Nat) :
    Nat → PoolNotes → Nat → PoolOutcome
  | 0, selection, required => .insufficient required selection.sum
  | passesLeft + 1, selection, _ =>
    match balancePools parameters payment selection with
    | .insufficient newRequired _ =>
      let offered : PoolNotes :=
        ⟨shortestPrefix newRequired wallet.ironwood, shortestPrefix newRequired wallet.orchard⟩
      if offered.sum ≤ selection.sum then .insufficient newRequired selection.sum
      else
        selectPoolsFrom parameters wallet payment passesLeft
          (trimmedSelection newRequired wallet) newRequired
    | funded => funded

def selectPools (parameters : Parameters) (wallet : PoolNotes) (payment : Nat) :
    PoolOutcome :=
  let offered := eligiblePools parameters wallet
  selectPoolsFrom parameters offered payment
    (offered.ironwood.length + offered.orchard.length + 2) ⟨[], []⟩ 0

/-- The passes of the default spend policy: every pool, then Sapling, Orchard and Ironwood
alone. -/
def poolPasses (parameters : Parameters) (wallet : PoolNotes) : List (Nat → Answer) :=
  [wallet, ⟨[], []⟩, ⟨[], wallet.orchard⟩, ⟨wallet.ironwood, []⟩].map
    fun permitted payment => (selectPools parameters permitted payment).answer

def currentPoolSearch (parameters : Parameters) (amount : Nat) (wallet : PoolNotes) :
    SearchResult :=
  searchWith amount (poolPasses parameters wallet)

/-- The selections the greedy selector can balance: the oldest notes of one pool, or every
note of both. -/
def candidateSelections (parameters : Parameters) (wallet : PoolNotes) : List PoolNotes :=
  let offered := eligiblePools parameters wallet
  offered.ironwood.inits.map (⟨·, []⟩) ++ offered.orchard.inits.map (⟨[], ·⟩) ++ [offered]

def ValidPool (parameters : Parameters) (amount payment : Nat) (selection : PoolNotes) :
    Prop :=
  ValidAt parameters.dustThreshold amount payment selection.sum
    (poolFee parameters payment selection)

/-- The largest payment a selection funds. With change in Orchard it is the best payment at
that fee. When that payment would send its change to Ironwood, the largest payment is the
best one at the changeless fee among those the Ironwood notes cover with that fee. -/
def bestPoolPayment (parameters : Parameters) (amount : Nat) (selection : PoolNotes) : Nat :=
  let withOrchardChange := bestPaymentAt parameters.dustThreshold amount selection.sum
    (orchardChangeFee parameters selection)
  if ChangeInOrchard parameters withOrchardChange selection then withOrchardChange
  else
    bestPaymentAt parameters.dustThreshold
      (min amount (selection.sum - selection.orchard.sum)) selection.sum
      (minPoolFee parameters selection)

theorem ValidPool.le_bestPoolPayment {parameters : Parameters} {amount payment : Nat}
    {selection : PoolNotes} (isValid : ValidPool parameters amount payment selection) :
    payment ≤ bestPoolPayment parameters amount selection := by
  unfold ValidPool poolFee at isValid
  unfold bestPoolPayment
  simp only
  by_cases paymentInOrchard : ChangeInOrchard parameters payment selection
  · simp only [paymentInOrchard, ↓reduceIte] at isValid
    have bound := isValid.le_bestPaymentAt
    by_cases bestInOrchard : ChangeInOrchard parameters
        (bestPaymentAt parameters.dustThreshold amount selection.sum
          (orchardChangeFee parameters selection)) selection
    · simp only [bestInOrchard, ↓reduceIte]
      exact bound
    · unfold ChangeInOrchard at paymentInOrchard bestInOrchard
      omega
  · simp only [paymentInOrchard, ↓reduceIte] at isValid
    obtain ⟨positive, fits, change, balanced, changeOk⟩ := isValid
    by_cases bestInOrchard : ChangeInOrchard parameters
        (bestPaymentAt parameters.dustThreshold amount selection.sum
          (orchardChangeFee parameters selection)) selection
    · simp only [bestInOrchard, ↓reduceIte]
      unfold ChangeInOrchard at paymentInOrchard bestInOrchard
      omega
    · simp only [bestInOrchard, ↓reduceIte]
      unfold ChangeInOrchard at paymentInOrchard
      exact ValidAt.le_bestPaymentAt ⟨positive, by omega, change, balanced, changeOk⟩

theorem bestPoolPayment_valid {parameters : Parameters} {amount : Nat}
    {selection : PoolNotes} (positive : 0 < bestPoolPayment parameters amount selection) :
    ValidPool parameters amount (bestPoolPayment parameters amount selection) selection := by
  unfold ValidPool poolFee
  unfold bestPoolPayment at positive ⊢
  simp only at positive ⊢
  by_cases bestInOrchard : ChangeInOrchard parameters
      (bestPaymentAt parameters.dustThreshold amount selection.sum
        (orchardChangeFee parameters selection)) selection
  · simp only [bestInOrchard, ↓reduceIte] at positive ⊢
    exact bestPaymentAt_valid positive
  · simp only [bestInOrchard, ↓reduceIte] at positive ⊢
    obtain ⟨_, fits, change, balanced, changeOk⟩ := bestPaymentAt_valid positive
    have inIronwood : ¬ ChangeInOrchard parameters
        (bestPaymentAt parameters.dustThreshold
          (min amount (selection.sum - selection.orchard.sum)) selection.sum
          (minPoolFee parameters selection)) selection := by
      unfold ChangeInOrchard
      omega
    simp only [inIronwood, ↓reduceIte]
    exact ⟨positive, by omega, change, balanced, changeOk⟩

/-- The largest of the best payments of the candidate selections, or zero when none of them
funds a payment. -/
def poolSearch (parameters : Parameters) (amount : Nat) (wallet : PoolNotes) : Nat :=
  ((candidateSelections parameters wallet).map (bestPoolPayment parameters amount)).foldr
    max 0

/-- What `poolSearch` returns is a payment one of the candidate selections funds within
the amount. -/
theorem poolSearch_valid {parameters : Parameters} {amount : Nat} {wallet : PoolNotes}
    (positive : 0 < poolSearch parameters amount wallet) :
    ∃ selection ∈ candidateSelections parameters wallet,
      ValidPool parameters amount (poolSearch parameters amount wallet) selection := by
  obtain ⟨selection, isCandidate, isBest⟩ := List.mem_map.mp (foldr_max_mem positive)
  refine ⟨selection, isCandidate, ?_⟩
  unfold poolSearch at positive ⊢
  rw [← isBest] at positive ⊢
  exact bestPoolPayment_valid positive

/-- No candidate selection funds a payment larger than the one `poolSearch` returns. -/
theorem poolSearch_complete {parameters : Parameters} {amount payment : Nat}
    {wallet selection : PoolNotes}
    (isCandidate : selection ∈ candidateSelections parameters wallet)
    (isValid : ValidPool parameters amount payment selection) :
    payment ≤ poolSearch parameters amount wallet :=
  le_trans isValid.le_bestPoolPayment
    (le_foldr_max (List.mem_map.mpr ⟨selection, isCandidate, rfl⟩))

/-- An Ironwood wallet pays the fee an Orchard wallet paid before NU6.3. -/
theorem poolFee_ironwood_only (payment : Nat) (notes : List Nat) :
    poolFee zip317 payment ⟨notes, []⟩ = selectionFee orchardBeforeNu63 notes := by
  simp [poolFee, ChangeInOrchard, minPoolFee, minPoolShape, selectionFee, fee,
    logicalActions, orchardBeforeNu63]

/-- From NU6.3 on an Orchard wallet pays for one action per note and three more. -/
theorem poolFee_orchard_only {payment : Nat} {notes : List Nat} (positive : 0 < payment)
    (hasValue : 0 < notes.sum) :
    poolFee zip317 payment ⟨[], notes⟩ = 5000 * (notes.length + 3) := by
  have inOrchard : ChangeInOrchard zip317 payment ⟨[], notes⟩ := by
    simp only [ChangeInOrchard, PoolNotes.sum, List.sum_nil]
    omega
  unfold poolFee
  simp only [inOrchard, ↓reduceIte]
  simp [orchardChangeFee, orchardChangeShape, fee, logicalActions, zip317, ceilDiv,
    p2pkhStandardInputSize, p2pkhStandardOutputSize]

/-- The wrapper's first miss carries over to an Ironwood wallet: three notes of 6,000 and an
amount of 12,000, where two notes fund 2,000. -/
theorem currentPoolSearch_misses_a_valid_payment :
    currentPoolSearch zip317 12000 ⟨[6000, 6000, 6000], []⟩ =
      .noPaymentWithinAmount (some 18000) ∧
    poolSearch zip317 12000 ⟨[6000, 6000, 6000], []⟩ = 2000 := by
  decide +kernel

/-- So does the second: the search settles for 1,000 at an exact debit, and two notes fund
2,000. -/
theorem currentPoolSearch_exact_debit_is_not_the_largest :
    currentPoolSearch zip317 16000 ⟨[6000, 6000, 9000], []⟩ = .found 1000 16000 ∧
    poolSearch zip317 16000 ⟨[6000, 6000, 9000], []⟩ = 2000 := by
  decide +kernel

/-- An Orchard wallet from NU6.3 on: notes of 13,000, 13,000 and 7,000 and an amount of
26,000. The search reports that no payment fits, and the two oldest notes fund 1,000. -/
theorem currentPoolSearch_misses_a_valid_orchard_payment :
    currentPoolSearch zip317 26000 ⟨[], [13000, 13000, 7000]⟩ =
      .noPaymentWithinAmount (some 33000) ∧
    poolSearch zip317 26000 ⟨[], [13000, 13000, 7000]⟩ = 1000 := by
  decide +kernel

/-- A wallet with both pools: an Ironwood note of 16,000, an Orchard note of 8,000 and an
amount of 17,000. The search settles for 1,000, and the Ironwood note alone funds 6,000. -/
theorem currentPoolSearch_misses_a_larger_payment_across_pools :
    currentPoolSearch zip317 17000 ⟨[16000], [8000]⟩ = .found 1000 11000 ∧
    poolSearch zip317 17000 ⟨[16000], [8000]⟩ = 6000 := by
  decide +kernel

end ZcashWallet
