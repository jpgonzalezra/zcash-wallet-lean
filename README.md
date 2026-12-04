# zcash-wallet-lean

Lean 4 proofs about Zcash wallet algorithms. The first subject is the fee-included payment
search of [zcash/librustzcash#3185](https://github.com/zcash/librustzcash/pull/3185):
`propose_fee_included_transfer` takes an `amount` and looks for the largest payment whose
value plus fee is at most that amount.

The pull request has had two searches. The first (commit `a99926ab3e`) wrapped the input
selector and searched over its answers. Here it is `currentSearch` and `currentPoolSearch`,
and the model shows that it misses payments. The second (commit `4ed981a883`) is inside the
input selector and tries the selections the greedy selector can balance. Here it is
`prefixSearch` and `poolSearch`, and the model proves they return the largest payment those
selections fund.

This is a model. Nothing here is a proof about the Rust code: the model was written from a
reading of the code and compared with it on small wallets, as described below.

## Results

A wallet here holds Orchard notes before NU6.3, or Ironwood and Orchard notes from NU6.3 on,
and pays one Orchard receiver.

| Theorem | File | Statement |
|---|---|---|
| `one_note_valid_payments` | `Wallet.lean` | One note of 16,000 and an amount of 16,000: the valid payments are 1 to 1,000 and 6,000. The valid payments need not be an interval. |
| `bestPaymentAt_bounds` | `Wallet.lean` | For inputs of a given value at a given fee, the largest payment with a debit within `amount`, when there is one, leaves no change, debits exactly `amount`, or leaves change at the dust threshold. |
| `Valid.le_valid_bestPayment` | `Wallet.lean` | Every valid payment is at most the best payment of some selection, and that payment is valid. |
| `select_funded` | `Selector.lean` | What the greedy selector funds is a prefix of the eligible notes, oldest first, and a valid payment. |
| `currentSearch_misses_a_valid_payment` | `Search.lean` | Before NU6.3, three notes of 6,000 and an amount of 12,000: the first search of #3185 reports that no payment fits, and 2,000 does. |
| `currentSearch_exact_debit_is_not_the_largest` | `Search.lean` | Before NU6.3, notes of 6,000, 6,000 and 9,000 and an amount of 16,000: the first search stops at 1,000 with a debit of exactly 16,000, and two notes fund 2,000. |
| `prefixSearch_valid`, `prefixSearch_complete` | `Search.lean` | A search over the oldest-first prefixes returns a valid payment, and no prefix funds a larger one. |
| `poolFee_ironwood_only`, `poolFee_orchard_only` | `Pools.lean` | From NU6.3 on, an Ironwood wallet pays the fee an Orchard wallet paid before, and an Orchard wallet pays for one action per note and three more. |
| `bestPoolPayment_valid`, `ValidPool.le_bestPoolPayment` | `Pools.lean` | From NU6.3 on the fee of a selection can depend on the payment, because the turnstile rule decides the pool of the change. The largest payment of a selection is the better of two candidates, one per change pool. |
| `currentPoolSearch_misses_a_valid_payment`, `currentPoolSearch_exact_debit_is_not_the_largest` | `Pools.lean` | Both misses carry over to an Ironwood wallet with the same notes and amounts. |
| `currentPoolSearch_misses_a_valid_orchard_payment` | `Pools.lean` | An Orchard wallet from NU6.3 on, notes of 13,000, 13,000 and 7,000 and an amount of 26,000: the first search reports that no payment fits, and two notes fund 1,000. |
| `currentPoolSearch_misses_a_larger_payment_across_pools` | `Pools.lean` | An Ironwood note of 16,000, an Orchard note of 8,000 and an amount of 17,000: the first search returns 1,000, and the Ironwood note alone funds 6,000. |
| `poolSearch_valid`, `poolSearch_complete` | `Pools.lean` | A search over the selections the greedy selector can balance, in either pool or both, returns a valid payment, and none of those selections funds a larger one. |

`prefixSearch` and `poolSearch` compute the best payment of each candidate selection and
return the largest. They do not call the selector and have no selection limit, but they
have to see the notes, so they belong inside the input selector, not in a wrapper around it.

A payment that needs a selection skipping an older note is out of reach of any search over
this selector, `prefixSearch` included: with notes of 6,000, 6,000 and 7,000 and an amount
of 13,000 before NU6.3, the first and third notes fund 3,000, and the best prefix funds
2,000.

## How the model follows the code

Files are in librustzcash. Line numbers are at commit `a99926ab3e` and are given only for
files the pull request has not changed since.

| Lean | Rust |
|---|---|
| `fee`, `logicalActions` (`Fee.lean`) | `FeeRule::fee_required`, `zcash_primitives/src/transaction/fees/zip317.rs:202-212` |
| `zip317` (`Wallet.lean`): marginal fee 5,000, 2 grace actions, dust threshold 5,000. `zip317Reduced`: the same with 1,000, from the fee reduction of ZIP 2009 on | `marginal_fee` and `GRACE_ACTIONS` in the same file; the dust threshold is the marginal fee, in `zcash_client_backend/src/fees/zip317.rs` |
| `orchardBeforeNu63` (`Wallet.lean`): an Orchard bundle whose action count is the larger of the spend count and 2 | The recipient output plus the change output, with the builder's padding to two actions |
| `minPoolShape`, `orchardChangeShape` (`Pools.lean`) | `BundleType::num_actions` in the `orchard` crate: from NU6.3 an Orchard spend and an Orchard output do not share an action, and the recipient output goes in the Ironwood bundle |
| `ChangeInOrchard` (`Pools.lean`) | `select_change_pool` in `zcash_client_backend/src/fees/common.rs` |
| `eligible`, `eligiblePools` | `select_spendable_notes_matching_value`, `zcash_client_sqlite/src/wallet/common.rs:916`: `rn.value > :min_value` |
| `balance`, `balancePools` | `single_pool_output_balance` in `zcash_client_backend/src/fees/common.rs`: the insufficient-funds reports for the changeless fee, for the fee with change, and for dust change |
| `accumulate`, `select` (`Selector.lean`) | The loop of `GreedyInputSelector::propose_transaction`, with notes drawn oldest first by `commitment_tree_position` |
| `shortestPrefix`, `trimmedSelection`, `selectPools` (`Pools.lean`) | The same loop over two pools: each pool returns its oldest notes up to the requirement, and the first pool that covers it alone is spent alone, Ironwood before Orchard |
| `searchWith` and its helpers (`Search.lean`), `currentSearch`, `currentPoolSearch` | `propose_fee_included_transfer` in `zcash_client_backend/src/data_api/wallet.rs` at `a99926ab3e`, the first search |
| `prefixSearch` (`Search.lean`), `poolSearch` (`Pools.lean`) | `propose_fee_included` in `zcash_client_backend/src/data_api/wallet/input_selection.rs` at `4ed981a883`, the second search |
| `orchardWalletPasses`, `poolPasses` | The four passes of `SpendPolicy::default()`: every pool, then Sapling, Orchard and Ironwood alone |

## How the model was compared with the code

A theorem about the model is not a theorem about the Rust. To narrow the gap, the model's
answers were compared with the Rust, using tests that are not part of the pull request.
`rust/answer-table-tests.patch` adds them to librustzcash at `4ed981a883`; see
"Repeating the comparison" below.

Method. For each wallet and each amount that is a multiple of 1,000 up to its balance, the
Rust was asked for an ordinary transfer of that amount (`propose_transfer`) and for a
fee-included transfer of it (`propose_fee_included_transfer`), and the model for the same
two answers (`scripts/AnswerTable.lean`). The wallets are every wallet of one note from
6,000 to 35,000, of two notes from 6,000 to 20,000 and of three notes from 6,000 to 13,000,
in steps of 1,000, in three settings: Orchard notes before NU6.3, Orchard notes with NU6.3
active, and Ironwood notes with NU6.3 active. A fourth set has 148 wallets with NU6.3 active
that hold one or two Ironwood notes and one or two Orchard notes. For an ordinary
transfer an answer counts as the same when the number of notes spent from each pool, the fee
and the change agree. For a fee-included transfer it is the payment and the fee. When both
sides return an error, it is the kind of error and its values.

Results.

| Wallets | Ordinary transfers | Fee-included transfers | Candidate search pays more | Pays less |
|---|---|---|---|---|
| Orchard before NU6.3 | 21,057 of 21,057 | 21,057 of 21,057 | 2,472 | 0 |
| Orchard, NU6.3 active | 21,057 of 21,057 | 21,057 of 21,057 | 26 | 0 |
| Ironwood, NU6.3 active | 21,057 of 21,057 | 21,057 of 21,057 | 2,472 | 0 |
| Both pools, NU6.3 active | 5,777 of 5,777 | 5,777 of 5,777 | 911 | 0 |

These numbers are from the first search, with the same tests applied at `a99926ab3e`. The
"Fee-included transfers" column compares the Rust with the model of the first search
(`currentSearch` or `currentPoolSearch`). The last two columns compare the candidate search
(`prefixSearch` or `poolSearch`) with the Rust's fee-included answer. The
candidate search returns a payment on the grid in 31,013 cases, and in all of them the
Rust's ordinary transfer of that payment is funded with a debit within the amount.

The first search was then rewritten inside the input selector, as a search over the
selections the greedy selector can balance (the second search). On the same wallets its
payment equals the candidate search's in all 68,948 cases, and the ordinary transfers are
unchanged. With the fee reduction of ZIP 2009 in effect
(`zip317Reduced`: a marginal fee and a dust threshold of 1,000), on the three NU6.3 sets with
every value divided by five, the ordinary transfers agree in 47,891 of 47,891 cases and the
second search's payment equals the candidate search's in all of them.

Limitations. The comparison covers at most three notes, or four across two pools, and
values and amounts on a grid of 1,000. For a fee-included transfer that succeeds it compares
the payment and the fee, not the notes. No wallet in it reaches the case where change goes
to Ironwood while Orchard notes are spent: the selector spends Orchard notes only when the
Ironwood notes fall short. `bestPoolPayment` covers that case from a reading of
`select_change_pool`, not from a measurement.

## Repeating the comparison

These commands repeat the comparison for the second search. They run from the root of this
repository, with `LIBRUSTZCASH` set to a librustzcash checkout at `4ed981a883`. The Rust
side takes about an hour on four cores. `tables.log` and the `lean-*.txt` files are written
to the current directory. The table above, for the first search, does not come out of them:
at `a99926ab3e` the function also took an input selector, so the tests in the patch need
that argument added to build there.

```sh
git -C "$LIBRUSTZCASH" apply "$PWD/rust/answer-table-tests.patch"
(cd "$LIBRUSTZCASH" && cargo test --release -p zcash_client_sqlite \
  --features orchard,transparent-inputs --lib \
  -- --ignored --nocapture --test-threads=4 answer_table_) > tables.log
for wallets in before-orchard after-orchard after-ironwood after-mixed \
    reduced-orchard reduced-ironwood reduced-mixed; do
  lake env lean --run scripts/AnswerTable.lean $wallets > lean-$wallets.txt
done
models=$(ls lean-*.txt | paste -sd,)
python3 scripts/compare_candidates.py tables.log "$models"
python3 scripts/compare_tables.py tables.log "$models"
```

`compare_candidates.py` counts, per set of wallets, the cases where the Rust's fee-included
payment equals the candidate search's. `compare_tables.py` counts equal ordinary transfers.
Its `fee_included` lines compare the Rust with the model of the first search, so at `4ed981a883` they differ
wherever the first search missed a payment.

## What the model leaves out

- Sapling, transparent inputs and outputs, and Sprout.
- ZIP 318 canonical crossings. When the transaction has one Orchard input, its payment is a
  canonical denomination and its anchor is on the grid boundary, the Ironwood bundle is not padded and the
  fee is one marginal fee lower. No amount in the comparison reaches the smallest canonical
  denomination, 0.01 ZEC.
- Note locking and `NoteSelection::PreferSingle`.
- `ChangeError::DustInputs`: the data source never offers a note at or below the marginal
  fee, so the change strategy has none to report.
- `GreedyInputSelectorError::RequirementCovered`: `balance_insufficient` proves the
  one-pool model's reports always ask for more than the selection holds.
- Split change, change memos, and every dust policy other than the default.
- Overflow, the transaction size limit, and every selector error other than insufficient
  funds.

Two statements hold on every case compared and are not proven: that the first search
never returns more than the candidate search, and that the greedy selector funds the payment
the candidate search returns with a debit of at most `amount`.

## Building

Lean comes from [elan](https://github.com/leanprover/elan). `lean-toolchain` picks the
version.

```sh
lake exe cache get
lake build
lake env lean --run scripts/AnswerTable.lean after-mixed
```

The last command prints the model's answers for one set of wallets: `before-orchard`,
`after-orchard`, `after-ironwood`, `after-mixed`, and `reduced-orchard`, `reduced-ironwood`,
`reduced-mixed` for the reduced fee.

A theorem counts as proven when `lake build` finishes with no `sorry` warning and
`#print axioms` on it lists nothing beyond `propext`, `Classical.choice` and `Quot.sound`.
