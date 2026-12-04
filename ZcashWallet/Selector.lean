module

public import ZcashWallet.Wallet

@[expose] public section

namespace ZcashWallet

inductive Outcome where
  | funded (selection : List Nat) (fee change : Nat)
  | insufficient (required available : Nat)
  deriving DecidableEq, Repr

/-- The notes the data source offers: those worth more than the marginal fee. -/
def eligible (policy : Policy) (notes : List Nat) : List Nat :=
  notes.filter (fun value => policy.marginalFee < value)

/-- The change strategy on a fixed selection: when the inputs do not cover the payment and
the fee it asks for that total, and when the change would be dust it asks for the inputs
plus what the change lacks to reach the threshold. -/
def balance (policy : Policy) (payment : Nat) (selection : List Nat) : Outcome :=
  let fee := selectionFee policy selection
  let total := selection.sum
  if total < payment + fee then .insufficient (payment + fee) total
  else
    let change := total - (payment + fee)
    if change = 0 ∨ policy.dustThreshold ≤ change then .funded selection fee change
    else .insufficient (total + (policy.dustThreshold - change)) total

/-- The greedy loop: add the oldest remaining notes until they reach `required`, balance,
and on an insufficient-funds report continue toward the value it asks for. When no note
remains, the last balance is the answer. -/
def accumulate (policy : Policy) (payment : Nat) (taken : List Nat) (required : Nat) :
    List Nat → Outcome
  | [] => balance policy payment taken
  | note :: rest =>
    if taken.sum < required then accumulate policy payment (taken ++ [note]) required rest
    else
      match balance policy payment taken with
      | .insufficient newRequired _ =>
        accumulate policy payment (taken ++ [note]) newRequired rest
      | funded => funded

def select (policy : Policy) (notes : List Nat) (payment : Nat) : Outcome :=
  accumulate policy payment [] 0 (eligible policy notes)

/-- What a funded outcome guarantees about its selection. -/
def Outcome.Balanced (policy : Policy) (payment : Nat) (selection : List Nat)
    (fee change : Nat) : Prop :=
  fee = selectionFee policy selection ∧
  selection.sum = payment + fee + change ∧
  (change = 0 ∨ policy.dustThreshold ≤ change)

theorem balance_funded {policy : Policy} {payment fee change : Nat}
    {taken selection : List Nat}
    (isFunded : balance policy payment taken = .funded selection fee change) :
    selection = taken ∧ Outcome.Balanced policy payment selection fee change := by
  unfold balance at isFunded
  simp only at isFunded
  split_ifs at isFunded with short changeOk
  obtain ⟨rfl, rfl, rfl⟩ := Outcome.funded.inj isFunded
  exact ⟨rfl, rfl, by omega, changeOk⟩

/-- An insufficient-funds report always asks for more than the selection holds, so the
selector's `RequirementCovered` error has no counterpart here. -/
theorem balance_insufficient {policy : Policy} {payment required available : Nat}
    {taken : List Nat}
    (isShort : balance policy payment taken = .insufficient required available) :
    available = taken.sum ∧ taken.sum < required := by
  unfold balance at isShort
  simp only at isShort
  split_ifs at isShort with short changeOk
  · obtain ⟨rfl, rfl⟩ := Outcome.insufficient.inj isShort
    exact ⟨rfl, short⟩
  · obtain ⟨rfl, rfl⟩ := Outcome.insufficient.inj isShort
    exact ⟨rfl, by omega⟩

theorem accumulate_funded {policy : Policy} {payment fee change : Nat}
    {selection : List Nat} (remaining taken : List Nat) (required : Nat)
    (isFunded : accumulate policy payment taken required remaining =
      .funded selection fee change) :
    selection <+: taken ++ remaining ∧
      Outcome.Balanced policy payment selection fee change := by
  induction remaining generalizing taken required with
  | nil =>
    obtain ⟨rfl, balanced⟩ := balance_funded isFunded
    exact ⟨by simp, balanced⟩
  | cons note rest ih =>
    unfold accumulate at isFunded
    split_ifs at isFunded with stillShort
    · have := ih (taken ++ [note]) required isFunded
      simpa using this
    · split at isFunded
      · have := ih (taken ++ [note]) _ isFunded
        simpa using this
      · next balanceResult notInsufficient =>
        obtain ⟨rfl, balanced⟩ := balance_funded isFunded
        exact ⟨List.prefix_append _ _, balanced⟩

/-- A funded selection is a prefix of the eligible notes and makes the payment valid for
any amount that covers its debit. -/
theorem select_funded {policy : Policy} {notes selection : List Nat}
    {payment fee change amount : Nat}
    (isFunded : select policy notes payment = .funded selection fee change)
    (positive : 0 < payment) (fits : payment + fee ≤ amount) :
    selection <+: eligible policy notes ∧ Valid policy notes amount payment := by
  obtain ⟨isPrefix, feeIs, balanced, changeOk⟩ := accumulate_funded _ _ _ isFunded
  rw [List.nil_append] at isPrefix
  refine ⟨isPrefix, selection, isPrefix.sublist.trans List.filter_sublist, positive, ?_,
    change, ?_, changeOk⟩
  · rw [← feeIs]; exact fits
  · rw [← feeIs]; exact balanced

example : select orchardBeforeNu63 [6000, 6000, 6000] 2000 =
    .funded [6000, 6000] 10000 0 := by decide
example : select orchardBeforeNu63 [6000, 6000, 9000] 2000 =
    .funded [6000, 6000] 10000 0 := by decide
example : select orchardBeforeNu63 [6000, 6000, 9000] 1000 =
    .funded [6000, 6000, 9000] 15000 5000 := by decide
example : select orchardBeforeNu63 [6000, 7000, 8000] 3000 =
    .funded [6000, 7000] 10000 0 := by decide
example : select orchardBeforeNu63 [14000, 4000, 4000] 3000 =
    .insufficient 18000 14000 := by decide

end ZcashWallet
