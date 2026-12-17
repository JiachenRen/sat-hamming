# Hamming Approximation for 3-SAT at and Beyond Half Distance

Jiachen Ren · Southwest Petroleum University, China · [ORCID](https://orcid.org/0009-0003-6606-5413)

## Reproduction

Use Lean 4.12.0, a built [mathlib4 v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0) tree, and Python 3.9 or newer. The build reads the matching mathlib installation, including its dependency builds. Neither Python script needs third-party Python packages or network access. From this directory run

```text
python -B -X utf8 verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
python -B -X utf8 controls.py
```

The directory passed to `--mathlib` must contain `.lake/build/lib` and `.lake/packages`. In the archives the shared [replay driver](../carry-scaling-audit/Replay.lean) is in the neighboring directory. Use `--replay` to override that path.

The verifier builds the 17 modules in dependency order in an empty temporary directory. It prints definitions and 58 theorem signatures, checks every local theorem's transitive axioms and asks Lean to replay the declarations over just the external imports. The [reference log](verification.txt) reports 277 theorem declarations including generated ones. The only axioms in the combined closure are `propext`, `Classical.choice` and `Quot.sound`. The count includes auxiliary lemmas. A compiler-created unsafe placeholder cannot justify a theorem.

## Theorem 1 · the elementary reduction

The declarations are in namespace `Half`. Start with `reduction` in [Pub61Theorem.lean](Pub61Theorem.lean). It uses the following finite model.

* The original input F is an arbitrary finite set of signed width-three clauses over n named variables. Each clause excludes one pattern on a triple of variables. A repeated name permits a shorter clause. The predicate `Proper` requires three distinct variables in each oracle clause.
* A reply assigns every variable of the query. Only a satisfiable proper query imposes a condition. For some satisfying assignment at distance D the required bound is `(p * (2*D - N))^2 ≤ (p-1)^2 * N` for a positive integer p. Subtraction of natural numbers truncates at zero. This is exactly twice the excess-distance test in the paper after squaring. At p = 1 it reduces to 2D ≤ N. The oracle need not return that satisfying assignment.
* The output of `recover` is present exactly on satisfiable inputs, and any assignment it returns satisfies F. The theorem also bounds queries, final list length, variables and clauses. The statement quantifies over all input sizes and formulas. It assumes the specified replies, never a solver for F.
* `half_distance` is a separate entry point for clauses of width at most three without padding. It charges every variable, including scratch bits and selector links.

| File | Main declarations and role |
|---|---|
| [Pub61CNF](Pub61CNF.lean) | `sat_gate`, `sat_each`, `chain_some`, `chain_pick`, `size_bound`. Truth-table compilation, selector semantics and the clause bound. |
| [Pub61Walsh](Pub61Walsh.lean) | `ortho3`, `parseval`, `distance_id`, `distant`. The signed parity table and a far row for every received block. |
| [Pub61Query](Pub61Query.lean) | `extend`, `extract`, `exact_projection`. Both directions of the actual CNF encoding. The recovered prefix and the parity word use the same row. |
| [Pub61Budget](Pub61Budget.lean) | `card_extra`, `count_rows`, `polynomial_envelope`. Exact counts and polynomial bounds. |
| [Pub61Cut](Pub61Cut.lean) | `far_spec`, `survives`, `deletion`. Removal by index, with arbitrary replies to unsatisfiable queries. |
| [Pub61Search](Pub61Search.lean) | `trim_keeps`, `walk_budget`, `walk_keeps`, `sound`, `solves`, `half_distance`. The list recursion, call counter and final check. |
| [Pub61Padding](Pub61Padding.lean) | `pad_proper`, `pad_sat`, `dist_pad`. The same two extra names work across all clauses. |
| [Pub61Theorem](Pub61Theorem.lean) | `radius_one`, `arithmetic`, `project_good`, `reduction`. Integer margin and final theorem for three distinct names per clause. |

## Scope of the first proof

Lean checks a finite mathematical reduction. It uses classical enumerations of finite types. These specify the order of equally valid choices. An implementation can use lexicographic order for the words, rows and clauses. The proof on paper accounts for generating them, forming the queries, scanning the rows, simulating a promised solver with a clock, and verifying the final assignments. The Lean program is a specification. No Lean declaration asserts a machine-time bound, the NP-completeness of 3-SAT or a decision of P versus NP. The theorem concerns deterministic approximation.

## Theorem 2 · a larger radius and randomized replies

The second proof works with the same finite Hamming metric. It uses a different query. Check the printing of `Realizes`, `marked`, `Hit` and `Loses` in the log together with the signatures of `certified_fraction`, `deletion_risk` and `adaptive_risk`. Here `size` is the cardinality cast to an integer.

| File | Checked statement and inputs |
|---|---|
| [Pub61Phase](Pub61Phase.lean) | `majority_spec` compiles the masked gate by checking three input pairs. `chain_mask` handles literal chains. `table_exact` tests every prefix bit on four arbitrary tables. `choose_phase` averages the predicted signs. |
| [Pub61Layout](Pub61Layout.lean) | `layout_size`, `layout_charge` and `layout_spec` count the actual auxiliary coordinates and identify the forced bits. G holds n+b+8 bits. J has the prefix length. W' holds the masked address circuit. The charge is size G + 11 size J + 8. |
| [Pub61Characters](Pub61Characters.lean) | `cube_pairs` proves the characteristic-two identity. `column_second` and `fourth` count the surviving terms for signed columns using the character table. |
| [Pub61Moments](Pub61Moments.lean) | `fourth_gain`, `conditional_shift`, `block_bounds` and `many_bases` implement the moment argument. The last estimate uses an integer quadratic majorant for the indicator of a favorable pair. |
| [Pub61Address](Pub61Address.lean) | `address_count` gives the fraction 1/256 for arbitrary received sign arrays. The field has r squared elements, r at least four. The index type I has b elements with b at least 512. |
| [Pub61Certificate](Pub61Certificate.lean) | `upper_sound` and `excludes` compare the computed score with any realization of a label. `certified_fraction` injects favorable base pairs into marked labels assuming 32 times the charge is at most br. Here R = 1024 times 2 to the power b. |
| [Pub61Realization](Pub61Realization.lean) | `binaryTable` supplies the character identities from any additive binary basis. `row_realizes` joins the actual parity and lookup wire values. The address slices and underlying masked signals can be arbitrary functions of the base and signs. |
| [Pub61Sampling](Pub61Sampling.lean) | `uncorrelated` exchanges a fresh seed with a single sample. `batch_tail` counts independent finite tuples by their second moment. `maximum_rate` applies even when several labels tie. |
| [Pub61Risk](Pub61Risk.lean) | `deletion_risk` bounds loss by 4 R squared divided by the sample count. `adaptive_risk` accumulates a uniform one-step loss estimate over histories. |

A label consists of two field elements, b signs and a two-bit phase. The predicate `Hit` requires a live label and a realizing word at distance D with 32(2D − N) < br. It suffices to have a nearby satisfying assignment with the specified signals. A realizing word may be unconstrained on charged auxiliary bits. The loss event means that no live position other than the selected one survives. The batch theorem assumes uniform seeds, a most-frequently marked choice and at most 1/(2R) failures per call. Its hypotheses concern one sublist with a live row. On an empty sublist the proof on paper uses survival outside it. The adaptive lemma applies to any state space with that one-step bound on every live state. In the paper use B = 4(nM+1), L = 16(nM+1)R squared, and at most nM steps.

For this second construction the paper supplies the finite field and its basis, assembles all gates into one formula, proves extension and extraction for the whole formula, and relates the asymptotic parameters to the integer bounds. The formal proofs check the stated finite components. The uniform complexity argument and converses are written for both theorems.

## Finite controls

The separate finite controls use binary words of length one on each axis for the parity test. This checks the encoding below the asymptotic scale. The production size inequality is tested separately. The pruning check uses a width-four list and deliberately deletes a live row when two are available. For Theorem 2 the controls vary all four prefix values independently, check signed moments in fields of orders four and sixteen, test large integer budgets, and enumerate every five-sample batch of nonempty mark sets on three rows. The tie count describes possible losses in this finite example. It is not a probability under the approximation promise.

```text
Padding cases 6912
Selector settings 544
Block assignments and minimum farthest distance (4096, 6)
Scratch and prefix cases 6144
Deletions and deliberate live deletions (458752, 321581)
Parameter pairs 1536
Phase and prefix tests 1024
Signed moment tables 136
Larger-radius budgets 36
Batches and possible losses under ties (16807, 7689)
```
