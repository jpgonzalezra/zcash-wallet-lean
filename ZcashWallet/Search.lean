module

public import ZcashWallet.Selector

@[expose] public section

namespace ZcashWallet

/-- What the search reads from an input selector's answer. -/
inductive Answer where
  | funded (inputs fee : Nat)
  | insufficient (required available : Nat)
  deriving DecidableEq, Repr

def Outcome.answer : Outcome → Answer
  | .funded selection fee _ => .funded selection.sum fee
  | .insufficient required available => .insufficient required available

/-- The selections one fee-included search may perform, over all of its passes. -/
def selectionLimit : Nat := 32

structure SearchState where
  /-- The largest payment that fit so far, with its debit. -/
  best : Option (Nat × Nat)
  maxInputs : Nat
  /-- The smallest debit above the amount that a selection produced. -/
  smallestExcessDebit : Option Nat

inductive SearchResult where
  | found (payment debit : Nat)
  | insufficientFunds (available : Nat)
  | noPaymentWithinAmount (smallestDebit : Option Nat)
  deriving DecidableEq, Repr

/-- The payment between `floor` and the smallest unfit payment above it, or that unfit
payment once when nothing lies between them. -/
def bisect (amount : Nat) (state : SearchState) (tried unfit : List Nat) (floor : Nat) :
    Option Nat :=
  if state.maxInputs < amount then none
  else
    match (unfit.filter (floor < ·)).min? with
    | none => none
    | some ceiling =>
      let midpoint := floor + (ceiling - floor) / 2
      if floor < midpoint then some midpoint
      else if ceiling ∈ tried then none
      else some ceiling

/-- The payment the next selection is asked for: the one the last answer pointed to, or a
bisection when that one is zero, already tried, or no larger than the best. -/
def nextPayment (amount : Nat) (state : SearchState) (payment : Nat)
    (tried unfit : List Nat) : Option Nat :=
  match state.best with
  | some (bestPayment, bestDebit) =>
    if payment = 0 ∨ payment ∈ tried ∨ payment ≤ bestPayment then
      if bestDebit = amount then none else bisect amount state tried unfit bestPayment
    else some payment
  | none =>
    if payment = 0 ∨ payment ∈ tried then bisect amount state tried unfit 0
    else some payment

/-- One pass of the search, with `ask` the selector under the pass's spend policy. Returns
the state and the selections left. -/
def searchPass (amount : Nat) (ask : Nat → Answer) :
    Nat → Nat → List Nat → List Nat → SearchState → SearchState × Nat
  | 0, _, _, _, state => (state, 0)
  | selectionsLeft + 1, payment, tried, unfit, state =>
    match nextPayment amount state payment tried unfit with
    | none => (state, selectionsLeft + 1)
    | some candidate =>
      if candidate ∈ tried then (state, selectionsLeft + 1)
      else
        match ask candidate with
        | .funded inputs fee =>
          let debit := candidate + fee
          let maxInputs := max state.maxInputs inputs
          if amount < debit then
            let smallestExcessDebit :=
              match state.smallestExcessDebit with
              | some smallest => min smallest debit
              | none => debit
            searchPass amount ask selectionsLeft (amount - fee) (candidate :: tried)
              (candidate :: unfit) ⟨state.best, maxInputs, some smallestExcessDebit⟩
          else
            let improves :=
              match state.best with
              | some (bestPayment, _) => decide (bestPayment < candidate)
              | none => true
            searchPass amount ask selectionsLeft (amount - fee) (candidate :: tried)
              unfit
              ⟨if improves then some (candidate, debit) else state.best, maxInputs,
                state.smallestExcessDebit⟩
        | .insufficient required available =>
          let maxInputs := max state.maxInputs available
          if required ≤ available then
            (⟨state.best, maxInputs, state.smallestExcessDebit⟩, selectionsLeft)
          else
            let lowered := candidate - (required - available)
            searchPass amount ask selectionsLeft lowered (candidate :: tried)
              ((lowered + 1) :: candidate :: unfit)
              ⟨state.best, maxInputs, state.smallestExcessDebit⟩

def searchPasses (amount : Nat) :
    List (Nat → Answer) → Nat → SearchState → SearchState
  | [], _, state => state
  | ask :: laterPasses, selectionsLeft, state =>
    if state.best.any (fun best => best.2 = amount) then state
    else
      let (afterPass, left) := searchPass amount ask selectionsLeft amount [] [] state
      searchPasses amount laterPasses left afterPass

/-- The fee-included search over the selector of each pass. -/
def searchWith (amount : Nat) (passes : List (Nat → Answer)) : SearchResult :=
  let final := searchPasses amount passes selectionLimit ⟨none, 0, none⟩
  if final.maxInputs < amount then .insufficientFunds final.maxInputs
  else
    match final.best with
    | some (payment, debit) => .found payment debit
    | none => .noPaymentWithinAmount final.smallestExcessDebit

/-- The fee-included search over the notes each pass may draw upon. -/
def currentSearch (policy : Policy) (amount : Nat) (passes : List (List Nat)) :
    SearchResult :=
  searchWith amount (passes.map fun notes payment => (select policy notes payment).answer)

/-- The passes of the default spend policy over a wallet whose notes are all Orchard: every
pool, then Sapling, Orchard and Ironwood alone. -/
def orchardWalletPasses (notes : List Nat) : List (List Nat) :=
  [notes, [], notes, []]

/-- The same passes over a wallet whose notes are all Ironwood. -/
def ironwoodWalletPasses (notes : List Nat) : List (List Nat) :=
  [notes, [], [], notes]

/-- Three notes of 6,000 and an amount of 12,000: the search reports that no payment fits,
and 2,000 does. -/
theorem currentSearch_misses_a_valid_payment :
    currentSearch orchardBeforeNu63 12000 (orchardWalletPasses [6000, 6000, 6000]) =
      .noPaymentWithinAmount (some 18000) ∧
    Valid orchardBeforeNu63 [6000, 6000, 6000] 12000 2000 := by
  decide +kernel

/-- An exact debit is not the largest payment: the search settles for 1,000 from three
notes, and the selector funds 2,000 from two with a smaller debit. -/
theorem currentSearch_exact_debit_is_not_the_largest :
    currentSearch orchardBeforeNu63 16000 (orchardWalletPasses [6000, 6000, 9000]) =
      .found 1000 16000 ∧
    select orchardBeforeNu63 [6000, 6000, 9000] 2000 = .funded [6000, 6000] 10000 0 := by
  decide +kernel

/-- The largest of the best payments of the oldest-first prefixes of the eligible notes, or
zero when none of them funds a payment. -/
def prefixSearch (policy : Policy) (amount : Nat) (notes : List Nat) : Nat :=
  ((eligible policy notes).inits.map (bestPayment policy amount)).foldr max 0

theorem le_foldr_max {values : List Nat} {value : Nat} (isMember : value ∈ values) :
    value ≤ values.foldr max 0 := by
  induction values with
  | nil => simp at isMember
  | cons head tail ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp isMember with rfl | inTail
    · exact le_max_left _ _
    · exact le_trans (ih inTail) (le_max_right _ _)

theorem foldr_max_mem {values : List Nat} (positive : 0 < values.foldr max 0) :
    values.foldr max 0 ∈ values := by
  induction values with
  | nil => simp at positive
  | cons head tail ih =>
    rw [List.foldr_cons] at positive ⊢
    rcases max_cases head (tail.foldr max 0) with ⟨isHead, _⟩ | ⟨isTail, _⟩
    · rw [isHead]; exact List.mem_cons_self
    · rw [isTail] at positive ⊢
      exact List.mem_cons_of_mem _ (ih positive)

/-- What `prefixSearch` returns is a valid payment, funded by a prefix of the eligible
notes. -/
theorem prefixSearch_valid {policy : Policy} {amount : Nat} {notes : List Nat}
    (positive : 0 < prefixSearch policy amount notes) :
    ∃ selection, selection <+: eligible policy notes ∧
      ValidWith policy amount (prefixSearch policy amount notes) selection := by
  obtain ⟨selection, isPrefix, isBest⟩ := List.mem_map.mp (foldr_max_mem positive)
  refine ⟨selection, (List.mem_inits _ _).mp isPrefix, ?_⟩
  unfold prefixSearch at positive ⊢
  rw [← isBest] at positive ⊢
  exact bestPayment_valid positive

/-- No prefix of the eligible notes funds a payment larger than the one `prefixSearch`
returns. -/
theorem prefixSearch_complete {policy : Policy} {amount payment : Nat}
    {notes selection : List Nat} (isPrefix : selection <+: eligible policy notes)
    (isValid : ValidWith policy amount payment selection) :
    payment ≤ prefixSearch policy amount notes :=
  le_trans isValid.le_bestPayment
    (le_foldr_max (List.mem_map.mpr ⟨selection, (List.mem_inits _ _).mpr isPrefix, rfl⟩))

theorem prefixSearch_valid_in_wallet {policy : Policy} {amount : Nat} {notes : List Nat}
    (positive : 0 < prefixSearch policy amount notes) :
    Valid policy notes amount (prefixSearch policy amount notes) := by
  obtain ⟨selection, isPrefix, isValid⟩ := prefixSearch_valid positive
  exact ⟨selection, isPrefix.sublist.trans List.filter_sublist, isValid⟩

example : prefixSearch orchardBeforeNu63 12000 [6000, 6000, 6000] = 2000 := by decide
example : prefixSearch orchardBeforeNu63 16000 [6000, 6000, 9000] = 2000 := by decide
example : prefixSearch orchardBeforeNu63 16000 [6000, 7000, 8000] = 3000 := by decide

end ZcashWallet
