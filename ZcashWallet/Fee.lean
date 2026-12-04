module

public import Mathlib.Tactic

@[expose] public section

namespace ZcashWallet

/-- The counts the ZIP 317 fee depends on. -/
structure TxShape where
  transparentInputSize : Nat
  transparentOutputSize : Nat
  saplingSpends : Nat
  saplingOutputs : Nat
  orchardActions : Nat
  ironwoodActions : Nat

def p2pkhStandardInputSize : Nat := 150

def p2pkhStandardOutputSize : Nat := 34

def ceilDiv (numerator denominator : Nat) : Nat :=
  (numerator + denominator - 1) / denominator

def logicalActions (shape : TxShape) : Nat :=
  max (ceilDiv shape.transparentInputSize p2pkhStandardInputSize)
      (ceilDiv shape.transparentOutputSize p2pkhStandardOutputSize)
    + max shape.saplingSpends shape.saplingOutputs
    + shape.orchardActions
    + shape.ironwoodActions

def fee (marginalFee graceActions : Nat) (shape : TxShape) : Nat :=
  marginalFee * max graceActions (logicalActions shape)

theorem grace_fee_le_fee (marginalFee graceActions : Nat) (shape : TxShape) :
    marginalFee * graceActions ≤ fee marginalFee graceActions shape := by
  unfold fee
  apply Nat.mul_le_mul_left
  exact le_max_left graceActions (logicalActions shape)

theorem marginalFee_dvd_fee (marginalFee graceActions : Nat) (shape : TxShape) :
    marginalFee ∣ fee marginalFee graceActions shape := by
  unfold fee
  exact Nat.dvd_mul_right marginalFee (max graceActions (logicalActions shape))

/-- Every count of `smaller` is at most the same count of `larger`. -/
def TxShape.CountsLe (smaller larger : TxShape) : Prop :=
  smaller.transparentInputSize ≤ larger.transparentInputSize ∧
  smaller.transparentOutputSize ≤ larger.transparentOutputSize ∧
  smaller.saplingSpends ≤ larger.saplingSpends ∧
  smaller.saplingOutputs ≤ larger.saplingOutputs ∧
  smaller.orchardActions ≤ larger.orchardActions ∧
  smaller.ironwoodActions ≤ larger.ironwoodActions

theorem ceilDiv_mono {smaller larger : Nat} (denominator : Nat) (le : smaller ≤ larger) :
    ceilDiv smaller denominator ≤ ceilDiv larger denominator := by
  unfold ceilDiv
  apply Nat.div_le_div_right
  omega

theorem logicalActions_mono {smaller larger : TxShape} (le : smaller.CountsLe larger) :
    logicalActions smaller ≤ logicalActions larger := by
  obtain ⟨inputSize, outputSize, spends, outputs, orchard, ironwood⟩ := le
  have inputActions := ceilDiv_mono p2pkhStandardInputSize inputSize
  have outputActions := ceilDiv_mono p2pkhStandardOutputSize outputSize
  unfold logicalActions
  omega

theorem fee_mono (marginalFee graceActions : Nat) {smaller larger : TxShape}
    (le : smaller.CountsLe larger) :
    fee marginalFee graceActions smaller ≤ fee marginalFee graceActions larger := by
  have actions := logicalActions_mono le
  unfold fee
  apply Nat.mul_le_mul_left
  omega

/-- `fee_for(0, 5)` in the tests of `zcash_primitives/src/transaction/fees/zip317.rs`. -/
example : fee 5000 2 ⟨0, 0, 0, 0, 0, 5⟩ = 5 * 5000 := by decide

/-- `fee_for(2, 3)` in the same tests. -/
example : fee 5000 2 ⟨0, 0, 0, 0, 2, 3⟩ = 5 * 5000 := by decide

end ZcashWallet
