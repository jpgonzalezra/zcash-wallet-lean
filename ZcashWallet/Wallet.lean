module

public import ZcashWallet.Fee
public import Mathlib.Data.List.Sublists

@[expose] public section

namespace ZcashWallet

structure Parameters where
  marginalFee : Nat
  graceActions : Nat
  dustThreshold : Nat

/-- ZIP 317 before Revision 2, with the change strategy's default dust threshold. -/
def zip317 : Parameters := ⟨5000, 2, 5000⟩

/-- The parameters from the fee reduction of ZIP 2009 on: a marginal fee of 1,000, with the
dust threshold following it. -/
def zip317Reduced : Parameters := ⟨1000, 2, 1000⟩

structure Policy extends Parameters where
  /-- The shape of a transaction that spends this many notes and pays one recipient. -/
  shape : Nat → TxShape

/-- An Orchard wallet before NU6.3: the spends share the bundle's actions with the recipient
output and the change output, and the bundle is padded to two actions. -/
def orchardBeforeNu63 : Policy :=
  ⟨zip317, fun spends => ⟨0, 0, 0, 0, max spends 2, 0⟩⟩

def selectionFee (policy : Policy) (selection : List Nat) : Nat :=
  fee policy.marginalFee policy.graceActions (policy.shape selection.length)

/-- A payment that inputs worth `total` fund at `fee` with a debit within `amount`: the
change is nothing or at least the dust threshold. -/
def ValidAt (dustThreshold amount payment total fee : Nat) : Prop :=
  0 < payment ∧
  payment + fee ≤ amount ∧
  ∃ change, total = payment + fee + change ∧ (change = 0 ∨ dustThreshold ≤ change)

def ValidWith (policy : Policy) (amount payment : Nat) (selection : List Nat) : Prop :=
  ValidAt policy.dustThreshold amount payment selection.sum (selectionFee policy selection)

def Valid (policy : Policy) (notes : List Nat) (amount payment : Nat) : Prop :=
  ∃ selection, selection.Sublist notes ∧ ValidWith policy amount payment selection

def validWith (policy : Policy) (amount payment : Nat) (selection : List Nat) : Bool :=
  let debit := payment + selectionFee policy selection
  let change := selection.sum - debit
  decide (0 < payment ∧ debit ≤ amount ∧ debit ≤ selection.sum ∧
    (change = 0 ∨ policy.dustThreshold ≤ change))

def valid (policy : Policy) (notes : List Nat) (amount payment : Nat) : Bool :=
  notes.sublists.any (validWith policy amount payment)

theorem validWith_iff (policy : Policy) (amount payment : Nat) (selection : List Nat) :
    validWith policy amount payment selection = true ↔
      ValidWith policy amount payment selection := by
  unfold validWith ValidWith ValidAt
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨positive, fits, covered, changeOk⟩
    exact ⟨positive, fits, selection.sum - (payment + selectionFee policy selection),
      by omega, changeOk⟩
  · rintro ⟨positive, fits, change, balanced, changeOk⟩
    refine ⟨positive, fits, by omega, ?_⟩
    have changeIs : selection.sum - (payment + selectionFee policy selection) = change := by
      omega
    rw [changeIs]
    exact changeOk

theorem valid_iff (policy : Policy) (notes : List Nat) (amount payment : Nat) :
    valid policy notes amount payment = true ↔ Valid policy notes amount payment := by
  unfold valid Valid
  simp only [List.any_eq_true, List.mem_sublists, validWith_iff]

instance (policy : Policy) (notes : List Nat) (amount payment : Nat) :
    Decidable (Valid policy notes amount payment) :=
  decidable_of_iff _ (valid_iff policy notes amount payment)

example : Valid orchardBeforeNu63 [16000] 16000 1000 := by decide
example : ¬ Valid orchardBeforeNu63 [16000] 16000 1001 := by decide
example : Valid orchardBeforeNu63 [16000] 16000 6000 := by decide

example : Valid orchardBeforeNu63 [14000, 4000, 4000] 14000 3000 := by decide
example : ¬ Valid orchardBeforeNu63 [14000, 4000, 4000] 14000 3001 := by decide
example : Valid orchardBeforeNu63 [14000, 4000, 4000] 14000 4000 := by decide

example : Valid orchardBeforeNu63 [13000] 14000 3000 := by decide
example : ¬ Valid orchardBeforeNu63 [13000] 14000 4000 := by decide

theorem valid_payments_need_not_be_an_interval :
    ∃ (notes : List Nat) (amount low middle high : Nat),
      low < middle ∧ middle < high ∧
      Valid orchardBeforeNu63 notes amount low ∧
      ¬ Valid orchardBeforeNu63 notes amount middle ∧
      Valid orchardBeforeNu63 notes amount high :=
  ⟨[16000], 16000, 1000, 1001, 6000, by decide⟩

/-- The least change inputs worth `total` can leave with the debit within `amount`: nothing,
the excess over `amount`, or the dust threshold when that excess is dust. -/
def smallestChangeAt (dustThreshold amount total : Nat) : Nat :=
  if total ≤ amount then 0
  else if dustThreshold ≤ total - amount then total - amount
  else dustThreshold

def bestPaymentAt (dustThreshold amount total fee : Nat) : Nat :=
  total - fee - smallestChangeAt dustThreshold amount total

theorem ValidAt.le_bestPaymentAt {dustThreshold amount payment total fee : Nat}
    (isValid : ValidAt dustThreshold amount payment total fee) :
    payment ≤ bestPaymentAt dustThreshold amount total fee := by
  obtain ⟨positive, fits, change, balanced, changeOk⟩ := isValid
  unfold bestPaymentAt smallestChangeAt
  split_ifs <;> omega

theorem bestPaymentAt_valid {dustThreshold amount total fee : Nat}
    (positive : 0 < bestPaymentAt dustThreshold amount total fee) :
    ValidAt dustThreshold amount (bestPaymentAt dustThreshold amount total fee) total fee := by
  refine ⟨positive, ?_, smallestChangeAt dustThreshold amount total, ?_, ?_⟩
  all_goals
    unfold bestPaymentAt smallestChangeAt at *
    split_ifs at * <;> omega

/-- The largest payment that inputs worth `total` fund at `fee`, when there is one, leaves
no change, debits exactly `amount`, or leaves change at the dust threshold. -/
theorem bestPaymentAt_bounds {dustThreshold amount total fee : Nat}
    (positive : 0 < bestPaymentAt dustThreshold amount total fee) :
    bestPaymentAt dustThreshold amount total fee + fee = total ∨
    bestPaymentAt dustThreshold amount total fee + fee = amount ∨
    bestPaymentAt dustThreshold amount total fee + fee + dustThreshold = total := by
  unfold bestPaymentAt smallestChangeAt at *
  split_ifs at * <;> omega

def bestPayment (policy : Policy) (amount : Nat) (selection : List Nat) : Nat :=
  bestPaymentAt policy.dustThreshold amount selection.sum (selectionFee policy selection)

theorem ValidWith.le_bestPayment {policy : Policy} {amount payment : Nat}
    {selection : List Nat} (isValid : ValidWith policy amount payment selection) :
    payment ≤ bestPayment policy amount selection :=
  ValidAt.le_bestPaymentAt isValid

theorem bestPayment_valid {policy : Policy} {amount : Nat} {selection : List Nat}
    (positive : 0 < bestPayment policy amount selection) :
    ValidWith policy amount (bestPayment policy amount selection) selection :=
  bestPaymentAt_valid positive

/-- Every valid payment is at most the best payment of some selection, which is itself
valid: a complete search only has to reach the best payment of each selection. -/
theorem Valid.le_valid_bestPayment {policy : Policy} {notes : List Nat}
    {amount payment : Nat} (isValid : Valid policy notes amount payment) :
    ∃ selection, selection.Sublist notes ∧
      payment ≤ bestPayment policy amount selection ∧
      Valid policy notes amount (bestPayment policy amount selection) := by
  obtain ⟨selection, isSublist, validWithSelection⟩ := isValid
  have bound := validWithSelection.le_bestPayment
  have positive : 0 < bestPayment policy amount selection :=
    Nat.lt_of_lt_of_le validWithSelection.1 bound
  exact ⟨selection, isSublist, bound, selection, isSublist, bestPayment_valid positive⟩

/-- Three notes of 6,000 and an amount of 12,000: two notes pay exactly 2,000, one note
cannot pay the fee, and three notes cost more than the amount. -/
theorem three_equal_notes_only_payment (payment : Nat) :
    Valid orchardBeforeNu63 [6000, 6000, 6000] 12000 payment ↔ payment = 2000 := by
  constructor
  · rintro ⟨selection, isSublist, positive, fits, change, balanced, changeOk⟩
    rw [show [6000, 6000, 6000] = List.replicate 3 6000 from rfl,
      List.sublist_replicate_iff] at isSublist
    obtain ⟨count, countLe, rfl⟩ := isSublist
    simp only [selectionFee, fee, logicalActions, ceilDiv, orchardBeforeNu63, zip317,
      p2pkhStandardInputSize, p2pkhStandardOutputSize, List.sum_replicate,
      List.length_replicate, smul_eq_mul] at *
    omega
  · rintro rfl
    decide

/-- One note of 16,000 and an amount of 16,000: the valid payments are those up to 1,000,
which leave change of at least the dust threshold, and 6,000, which leaves none. -/
theorem one_note_valid_payments (payment : Nat) :
    Valid orchardBeforeNu63 [16000] 16000 payment ↔
      (0 < payment ∧ payment ≤ 1000) ∨ payment = 6000 := by
  constructor
  · rintro ⟨selection, isSublist, positive, fits, change, balanced, changeOk⟩
    rw [show [16000] = List.replicate 1 16000 from rfl,
      List.sublist_replicate_iff] at isSublist
    obtain ⟨count, countLe, rfl⟩ := isSublist
    simp only [selectionFee, fee, logicalActions, ceilDiv, orchardBeforeNu63, zip317,
      p2pkhStandardInputSize, p2pkhStandardOutputSize, List.sum_replicate,
      List.length_replicate, smul_eq_mul] at *
    omega
  · rintro (⟨positive, small⟩ | rfl)
    · refine ⟨[16000], List.Sublist.refl _, positive, ?_, 6000 - payment, ?_, ?_⟩
      all_goals
        simp only [selectionFee, fee, logicalActions, ceilDiv, orchardBeforeNu63, zip317,
          p2pkhStandardInputSize, p2pkhStandardOutputSize, List.sum_cons, List.sum_nil,
          List.length_cons, List.length_nil]
        omega
    · decide

end ZcashWallet
