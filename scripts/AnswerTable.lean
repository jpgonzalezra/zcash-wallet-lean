import ZcashWallet
open ZcashWallet

/-- A note as the Rust table names it: the pool, then the value. -/
structure LabeledNote where
  isIronwood : Bool
  value : Nat

def orchard (value : Nat) : LabeledNote := ⟨false, value⟩

def ironwood (value : Nat) : LabeledNote := ⟨true, value⟩

def walletLabel (notes : List LabeledNote) : String :=
  ",".intercalate
    (notes.map fun note => (if note.isIronwood then "I" else "O") ++ toString note.value)

def poolNotes (notes : List LabeledNote) : PoolNotes :=
  ⟨(notes.filter (·.isIronwood)).map (·.value), (notes.filter (!·.isIronwood)).map (·.value)⟩

/-- The values from `first` to `last` grid steps, with `grid` zatoshis per step. -/
def gridValues (grid first last : Nat) : List Nat :=
  (List.range (last - first + 1)).map fun offset => (first + offset) * grid

def oneAndTwoNoteWallets (grid : Nat) (pool : Nat → LabeledNote) : List (List LabeledNote) :=
  (gridValues grid 21 35).map (fun value => [pool value])
    ++ (gridValues grid 6 20).flatMap fun older =>
      [pool older] :: (gridValues grid 6 20).map fun newer => [pool older, pool newer]

def threeNoteWallets (grid : Nat) (pool : Nat → LabeledNote) : List (List LabeledNote) :=
  (gridValues grid 6 13).flatMap fun oldest =>
    (gridValues grid 6 13).flatMap fun middle =>
      (gridValues grid 6 13).map fun newest => [pool oldest, pool middle, pool newest]

def mixedIronwoodValues (grid : Nat) : List Nat := [6, 8, 11, 16].map (· * grid)

def mixedOrchardValues (grid : Nat) : List Nat := [8, 13, 21, 26].map (· * grid)

def mixedWallets (grid : Nat) : List (List LabeledNote) :=
  ((mixedIronwoodValues grid).flatMap fun ironwoodValue =>
    (mixedOrchardValues grid).map fun orchardValue =>
      [ironwood ironwoodValue, orchard orchardValue])
  ++ ((mixedIronwoodValues grid).zip (mixedOrchardValues grid)).map
    (fun (ironwoodValue, orchardValue) => [orchard orchardValue, ironwood ironwoodValue])
  ++ ((mixedIronwoodValues grid).flatMap fun older =>
    (mixedIronwoodValues grid).flatMap fun newer =>
      (mixedOrchardValues grid).map fun orchardValue =>
        [ironwood older, ironwood newer, orchard orchardValue])
  ++ ((mixedIronwoodValues grid).flatMap fun ironwoodValue =>
    (mixedOrchardValues grid).flatMap fun older =>
      (mixedOrchardValues grid).map fun newer =>
        [ironwood ironwoodValue, orchard older, orchard newer])

def describeSearch : SearchResult → String
  | .found payment debit => s!"funded {payment} {debit - payment}"
  | .insufficientFunds available => s!"insufficient {available}"
  | .noPaymentWithinAmount smallestDebit => s!"nopayment {smallestDebit.getD 0}"

def printLines (label : String) (grid : Nat) (notes : List LabeledNote)
    (ordinary : Nat → String) (search prefixes : Nat → String) : IO Unit := do
  let total := List.sum (notes.map (·.value))
  for step in List.range (total / grid) do
    let amount := (step + 1) * grid
    IO.println s!"{label} {walletLabel notes} {amount} ordinary {ordinary amount}"
    IO.println s!"{label} {walletLabel notes} {amount} fee_included {search amount}"
    IO.println s!"{label} {walletLabel notes} {amount} candidates {prefixes amount}"

def printBefore (wallets : List (List LabeledNote)) : IO Unit := do
  for notes in wallets do
    let values := notes.map (·.value)
    printLines "before" 1000 notes
      (fun payment =>
        match select orchardBeforeNu63 values payment with
        | .funded selection fee change =>
          s!"funded {payment} {selection.length} 0 {fee} {change}"
        | .insufficient required available => s!"insufficient {required} {available}")
      (fun amount =>
        describeSearch (currentSearch orchardBeforeNu63 amount (orchardWalletPasses values)))
      (fun amount => toString (prefixSearch orchardBeforeNu63 amount values))

def printAfter (label : String) (parameters : Parameters) (grid : Nat)
    (wallets : List (List LabeledNote)) : IO Unit := do
  for notes in wallets do
    let wallet := poolNotes notes
    printLines label grid notes
      (fun payment =>
        match selectPools parameters wallet payment with
        | .funded selection fee change =>
          s!"funded {payment} {selection.orchard.length} {selection.ironwood.length} {fee} {change}"
        | .insufficient required available => s!"insufficient {required} {available}")
      (fun amount => describeSearch (currentPoolSearch parameters amount wallet))
      (fun amount => toString (poolSearch parameters amount wallet))

def main (arguments : List String) : IO Unit :=
  match arguments with
  | ["before-orchard"] =>
    printBefore (oneAndTwoNoteWallets 1000 orchard ++ threeNoteWallets 1000 orchard)
  | ["after-orchard"] =>
    printAfter "after" zip317 1000
      (oneAndTwoNoteWallets 1000 orchard ++ threeNoteWallets 1000 orchard)
  | ["after-ironwood"] =>
    printAfter "after" zip317 1000
      (oneAndTwoNoteWallets 1000 ironwood ++ threeNoteWallets 1000 ironwood)
  | ["after-mixed"] => printAfter "after" zip317 1000 (mixedWallets 1000)
  | ["reduced-orchard"] =>
    printAfter "reduced" zip317Reduced 200
      (oneAndTwoNoteWallets 200 orchard ++ threeNoteWallets 200 orchard)
  | ["reduced-ironwood"] =>
    printAfter "reduced" zip317Reduced 200
      (oneAndTwoNoteWallets 200 ironwood ++ threeNoteWallets 200 ironwood)
  | ["reduced-mixed"] => printAfter "reduced" zip317Reduced 200 (mixedWallets 200)
  | _ =>
    IO.println
      "usage: before-orchard | after-orchard | after-ironwood | after-mixed | \
        reduced-orchard | reduced-ironwood | reduced-mixed"
