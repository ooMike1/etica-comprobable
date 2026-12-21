# Study v0.64 · Who Has to Prove Their Case? Defaults, Two-Sided Risk, and Reversibility

If nobody has proved that a minimal State is needed for a free market to work, should we take abolishing the State as the default? **Only if not forcing always comes first, or if undoing a mistake costs nothing. When error hurts on both sides, choosing the default is not a step of logic: it is a choice of value. Even two standard rules of prudence—avoiding the worst outcome and avoiding the largest avoidable mistake—can pick opposite defaults on the same table. And when switching is costly, the exact same caution argues against creating a compulsory power without proof and against abolishing an existing State all at once, unless the existing State is already doing enough harm or closing the exit.** Between keeping everything unchanged and abolishing everything at once sits a third option: testing withdrawal in one unit at a time with rollback, which beats both extremes under moderate or low reversal costs—except for whoever holds an absolute priority. [Lean proofs](../lean/Estudio_v64.lean)

The [v0.63](study_v63.md) release is preserved intact.

## 1. The problem

[v0.18](estudio_v18.md) proved that when observation does not decide, treating what has not been refuted as true accepts both a claim and its negation at once. Yet in v0.18 and [v0.55](study_v55.md) precaution still pointed in one direction: protecting a being that might feel, because the grave error sat on one side.

The releases on the State ([v0.58](study_v58.md)–[v0.60](study_v60.md)) left a different gap. Their theorems compare voluntary orders, protective States, and guarantor States *given the numbers*—how many victims are left uncovered (`sinCubrir`) and how many innocent people are forced to pay (`obligados`)—while [STATE.md](../STATE.md) notes that in real societies those numbers are not known together. That invites a natural question: while the need for a minimal State is not proved, where does the burden of proof fall?

Two opposite answers are common in political philosophy:

1. **The burden falls on the State.** Because a State uses force against people who have not consented, whoever defends it must prove that it is needed; until then, the default is no State.
2. **The burden falls on abolishing it.** Because dismantling an existing order may fail in ways that are hard or impossible to undo, whoever proposes to abolish it must prove that voluntary means can hold; until then, changes should be small and reversible.

This release formalizes the general problem behind both answers: **how defaults work when the facts are unsettled and getting it wrong hurts on both sides.**

## 2. One-sided precaution vs. two-sided risk

**Model.** [TwoSidedPrecaution.lean](../lean/Estudio_v64/TwoSidedPrecaution.lean) links [v0.18](estudio_v18.md) and [v0.59](study_v59.md). Two worlds remain unrefuted by what is seen (`Estudio18.NoRefuta`): world 0, where an action or institution `A` is unnecessary, and world 1, where it is needed. Each candidate default (`a` or `b`) is described by its loss in each world (`Estudio59.Perdidas 2`). Alongside values that count both worlds (`Estudio59.Valor`), priorities, weighted sums, and minimax loss (`Estudio59.menorMaximo`), the module defines **avoidable mistake (regret)** in each world, `arrepentimiento x y i := x i - y i`, and **minimax regret**, `peorArrepentimiento x y := mayor (arrepentimiento x y)`.

**Result** (`precaucion_en_dos_sentidos`).

- **When logic settles the default.** Every value that counts both worlds accepts `a` over `b` if and only if `a 0 ≤ b 0 ∧ a 1 ≤ b 1`: `a` never loses more than `b` in either world.
- **When risk is two-sided (`b 0 < a 0 ∧ a 1 < b 1`).** Neither option is ruled out for everyone. Putting world 0 first makes `b` the unique best default; putting world 1 first makes `a` the unique best default. Weighted sums `(p0, p1)` (whether weights represent beliefs or relative severity) prefer `a` if and only if `p0 * (a 0 - b 0) ≤ p1 * (b 1 - a 1)`, and positive weights exist on both sides.
- **Why v0.18 had one safe default.** If caution costs `0` in the non-sentient world and avoids `d > 0` in the sentient world (`par 0 0` vs. `par 0 d`), every value chooses caution as unique best. As soon as caution carries any positive cost `c > 0` in the safe world (`par c 0` vs. `par 0 d`), universal dominance disappears, and weighted rules pick caution if and only if `p0 * c ≤ p1 * d`.
- **Two rules of prudence disagree on the same scale.** Under two-sided risk, minimax regret compares only the two avoidable mistakes (`a 0 - b 0 ≤ b 1 - a 1`), whereas minimax loss compares the worst total outcomes (`max (a 0) (a 1)` vs. `max (b 0) (b 1)`). On the table `a = (3, 6)` and `b = (0, 7)`, minimax loss strictly chooses `a` (`6 < 7`) while minimax regret strictly chooses `b` (`1 < 3`).

[Defaults under two-sided risk](../lean/Estudio_v64/TwoSidedPrecaution.lean)

**Reading.** Cass Sunstein (2003, 2005) noted that a strong precautionary principle becomes paralyzing whenever risks sit on both sides of a decision. The theorem gives that point an exact boundary. When one option never worsens either open world, logic hands us a single default. As soon as each option risks a distinct loss in a different open world, saying «until X is proved, default to Y» stops being a neutral rule of proof: it encodes which error one fears more, or how likely one thinks each world is.

Even setting aside differing moral values and putting both losses on a single scale does not settle prudence. In the witness `a = (3, 6)` against `b = (0, 7)`, keeping `a` avoids the single worst peak (`7`), but in world 1 it saves only `1` unit over `b` while wasting `3` in world 0. Avoiding the worst peak (Wald's minimax) and avoiding the largest avoidable blunder (Savage's minimax regret) pull in opposite directions.

## 3. Starting point, transition costs, and reversal

Why does «do not create a compulsory power without proof» sound more compelling to many people than «eradicate an existing State without proof»? One reason could be sheer bias in favor of whatever already exists, which [v0.37](estudio_v37.md) rejected when unanimity turned the status quo into a hidden privilege. Another reason is the real cost of moving and of undoing a mistake.

**Model.** [StartingPointAndReversal.lean](../lean/Estudio_v64/StartingPointAndReversal.lean) models a two-stage decision over `T ≥ 1` periods. An institution starts either absent (`inicio = false`) or present (`inicio = true`). In world 0 it is unnecessary (each period with it loses `dCon`); in world 1 it is needed (each period without it loses `dSin`). Switching from absent to present costs `cSubir`, and switching from present to absent costs `cBajar`. After period 1, the true world is learned, and whoever guessed wrong either endures the wrong state for all `T` periods or pays the reverse switching cost to correct it for the remaining `T - 1` periods (`costeSecuencial`). A variant (`costeEsperarConCierre`) lets waiting raise the later dismantling cost to `cBajarTarde` (a closing window or ratchet, connecting with [v0.54](estudio_v54.md)).

| Starting point | Period-1 choice | Loss in world 0 (unneeded) | Loss in world 1 (needed) |
|---|---|---|---|
| Absent (`false`) | Wait (`false`) | `0` | `min (T * dSin) (dSin + cSubir)` |
| Absent (`false`) | Create (`true`) | `cSubir + min (T * dCon) (dCon + cBajar)` | `cSubir` |
| Present (`true`) | Wait (`true`) | `min (T * dCon) (dCon + cBajar)` | `0` |
| Present (`true`) | Abolish (`false`) | `cBajar` | `cBajar + min (T * dSin) (dSin + cSubir)` |

**Result** (`punto_de_partida_y_reversion`).

- **Zero switching costs erase the starting point.** When `cSubir = 0` and `cBajar = 0` (with `1 ≤ T`), starting absent and starting present give the exact same losses for each period-1 choice. What already exists has zero privilege by itself.
- **Prohibitive transition costs make staying dominant.** If `T * dSin ≤ cSubir`, waiting absent is no worse than creating in both worlds; if `T * dCon ≤ cBajar`, waiting present is no worse than abolishing in both worlds.
- **Same caution, opposite defaults.** Whenever per-period harms are equal (`dCon = dSin`, `1 ≤ T`) and switching costs are positive (`0 < cSubir`, `0 < cBajar`), minimax regret strictly picks **do not create yet (`false`)** when starting from absent, and strictly picks **do not abolish yet (`true`)** when starting from present.
- **When waiting ceases to be prudent (predatory status quo).** Starting from present when dismantling pays off in world 0 (`dCon + cBajar ≤ T * dCon`), minimax regret strictly prefers abolishing now over waiting if and only if `cBajar + min (T * dSin) (dSin + cSubir) < dCon`.
- **Closing window.** Even with equal per-period harms (`dCon = dSin`), if waiting raises the later cost of dismantling (`cBajarTarde`) enough that `cBajar + min (T * dSin) (dSin + cSubir) < min (T * dCon) (dCon + cBajarTarde) - cBajar`, minimax regret flips from waiting to abolishing now. (Witness: `T = 5`, `d = 2`, `cSubir = 1`, `cBajar = 1`, `cBajarTarde = 8`, where abolition regret is `4` against waiting regret `9`.)

[Starting point and reversal](../lean/Estudio_v64/StartingPointAndReversal.lean)

**Reading.** Nick Bostrom and Toby Ord (2006) separate irrational status quo bias from real transition costs. Part 1 shows the same line formally: if switching were costless and instantly reversible, the starting point would drop out of the equations completely. Part 3 shows why, once real transition and reversal costs enter, the *exact same* impartial rule of prudence yields opposite defaults: do not impose a new compulsory institution without proof, and do not tear down an existing one all at once without proof.

Parts 4 and 5 keep that caution from turning into blind defense of the status quo. If an existing State is already predatory enough (`dCon` larger than dismantling plus the bounded harm if needed—echoing the predatory collapse case noted in [v0.58](study_v58.md), question 7), or if waiting lets power entrench itself beyond reversal (the ratchet of [v0.54](estudio_v54.md) and the irreversible-delay limit of [v0.51](estudio_v51.md)), the very same rule flips to acting now.

## 4. A third option: reversible stepwise withdrawal

The two-option frame—keep everything as it is or abolish everything at once—misses a third option already central to [v0.51](estudio_v51.md) and [v0.60](study_v60.md). If a society keeps everything unchanged forever, it never learns whether voluntary means would have worked (just as [v0.60](study_v60.md) proved that data cannot rule out untried sizes).

**Model.** [ReversibleReductionPilot.lean](../lean/Estudio_v64/ReversibleReductionPilot.lean) compares three strategies across `n ≥ 2` communities (or independent functions) and `T ≥ 2` periods, using `Estudio51.danoTotal`, `Estudio51.danoPiloto`, and `Estudio60.soloJuntas`:

- **Keep all (`mantener`):** never tests withdrawal; loses `n * T * dCon` in world 0 and `0` in world 1.
- **Abolish all at once (`erradicar`):** loses `0` in world 0 and `n * T * dSin` in world 1.
- **Reversible withdrawal pilot (`piloto`):** withdraws in `1` of `n` units during period 1, then extends if voluntary means hold or rolls back at cost `cRev` if a gap appears; loses `(n - 1) * dCon` in world 0 (the exact delay cost of [v0.51](estudio_v51.md)) and `dSin + cRev` in world 1.

**Result** (`piloto_frente_a_extremos`).

- **Strict priorities still pick the two extremes.** For any `n ≥ 2`, `T ≥ 2`, `dCon > 0`, `dSin > 0`, and any `cRev` (even `cRev = 0`), putting world 0 first chooses total abolition and putting world 1 first chooses keeping everything.
- **Three exact regimes of reversal cost (with `dCon = dSin = d > 0`):**

| Reversal cost `cRev` | Minimax (`menorMaximo`) | Equal weights `(1, 1)` | Any weighted sum | Status |
|---|---|---|---|---|
| `cRev < n * (T - 1) * d` | Pilot (unique best) | Pilot (unique best) | Pilot wins for `(1, 1)` | Cheaply reversible |
| `n * (T - 1) * d < cRev < (n * T - 1) * d` | Pilot (unique best) | Loses to extremes | **Never** best for any positive weights | Minimax-only compromise |
| `(n * T - 1) * d ≤ cRev` | Loses to abolition | Loses to abolition | Never best | **Ruled out** (dominated by abolition) |

- **General minimax boundary and interdependence limit.** For arbitrary `dCon, dSin`, the pilot has strictly lower worst-case loss than both extremes if and only if `max ((n - 1) * dCon) (dSin + cRev) < min (n * T * dCon) (n * T * dSin)`. And when two functions work only together (`Estudio60.soloJuntas`), stepping down to `1` is ruled out while `0` and `2` are not.

[Reversible withdrawal pilot](../lean/Estudio_v64/ReversibleReductionPilot.lean)

**Reading.** Karl Popper's piecemeal reform ([v0.51](estudio_v51.md)) is neither a magic compromise that convinces every value nor always viable. Whoever puts «never force» or «never risk a victim» above everything else still picks an extreme even when reversal is free. For everyone else, reversal cost splits the map into three sharp regions: when reversal is cheap, testing locally beats both extremes even on average; in the middle band, it survives only for someone who limits worst-case loss (matching the geometry of [v0.59](study_v59.md), § 2, where a compromise beats every weighted sum); and once reversal costs `(n * T - 1) * d` or more, the pilot is strictly dominated and loses to everyone. Finally, as [v0.60](study_v60.md) showed, stepping down one function at a time works only where functions do not depend on one another.

## 5. Applying the burden of proof to the State

**Model.** [StateDefault.lean](../lean/Estudio_v64/StateDefault.lean) tests the opening question directly on `Estudio59.Hechos` and `Estudio58.Caso`. Two worlds are open: `h0`, where voluntary means leave nobody uncovered (`sinCubrir = 0`), and `h1`, where they leave `g > 0` victims uncovered (`sinCubrir = g`). The protective State covers everyone and forces `f` innocent people (`obligados = f`) in both worlds. Each option is evaluated both in each known world and by its worst-case pair `(max uncovered, max forced)` under doubt (`peorAnteDuda`).

**Result** (`el_estado_ante_la_duda`).

- **Below the non-coercive ceiling of v0.59 (`f = 0`, `0 < g`).** If protection is paid for within the four sources that force nobody ([v0.59](study_v59.md), § 4), the protective State ties the voluntary order in `h0`, strictly beats it in `h1`, and is the unique best default under uncertainty for **every** value that counts both losses—including «not forcing first».
- **Above the ceiling (`0 < f`, `0 < g`): absolute priorities do not wait for proof.** Neither option is ruled out under doubt, and the two strict priorities behave asymmetrically with respect to evidence:
  - Whoever puts **not forcing first** (`prioridad [1, 0]`) chooses the voluntary order in `h0`, under doubt, **and even in `h1` after the gap `g > 0` is proved.**
  - Whoever puts **protection first** (`prioridad [0, 1]`) chooses the protective State under doubt and in `h1`, and switches to the voluntary order only if `h0` is proved (zero victims left uncovered).
- **Who actually waits for proof.** A weighted value `ponderado (par wV wF)` with positive weights strictly prefers the voluntary order in `h0` and switches to the protective State in `h1` if and only if `wF * f ≤ wV * g`.
- **Link to v0.58 and the starting point.** Two concrete societies of `Estudio58.Caso` realize the two worlds (`poderNecesario = 0` vs. `poderNecesario = 3`, `1` uncovered). And for someone who weighs the two ongoing harms equally with positive transition costs, section 3 applies directly: do not create compulsory power without proof, and do not abolish an existing State all at once without proof.

[Applying the burden of proof to the State](../lean/Estudio_v64/StateDefault.lean)

**Reading.** This sharpens the original question into four separate findings:

| Part of the claim | What the proofs show | Section |
|---|---|---|
| «Until a minimal State is proved necessary, abolishing it is the prudent default» | Does not follow from logic alone; when both sides carry risk, the default encodes a choice of value | 2, 5 |
| «A State must prove its need because it uses force» | Holds above the non-coercive ceiling of v0.59, and only as a normative premise; below that ceiling (`obligados = 0`), keeping protection wins for every value | 5 |
| «Whoever defaults to no State is merely waiting for proof» | **Corrected.** Whoever puts not forcing strictly first still rejects a coercive State even *after* a gap is proved; only someone who weighs forcing against victims actually waits for proof | 5 |
| «The same rule applies to creating a State and abolishing an existing one» | **Corrected.** Only if switching and reversal cost nothing; with positive switching costs, the same caution opposes creating without proof and opposes abolishing all at once, favoring reversible local or function-by-function tests | 3, 4 |

## 6. Enumerations

`python3 versiones/pruebas_v64.py` rewrites all four models from the prose using only the Python standard library and checks them exhaustively:

- **Two-sided risk:** `2,401` pairs of options in `{0..6}²`, `441` strictly two-sided; minimax loss and minimax regret strictly disagree in `70` of them, including `(3, 6)` against `(0, 7)`; zero-cost caution always dominates and positive-cost caution never does.
- **Starting point and reversal:** `6,480` environments (`T ∈ 1..5`, harms and switching costs in `0..5`): `180` zero-cost cases are strictly symmetric across starting points, `750` equal-harm positive-cost cases yield opposite minimax-regret defaults from absent vs. present, `623` cases match the predatory-status-quo flip condition, and `486` equal-harm cases flip under a closing window (`cBajarTarde`), including the witness `(5, 2, 2, 1, 1)` with `cBajarTarde = 8` (`4 < 9`).
- **Reversible withdrawal pilot:** across `n, T ∈ 2..5`, `d ∈ 1..4`, and `cRev ∈ 0..n*T*d+1`, `1,400` cases fall in the cheap regime (pilot beats both extremes in minimax and equal weights), `64` on the boundary, `336` in the minimax-only regime (verified against all `624` non-zero weight pairs in `{0..24}²` and the exact sum condition), and `288` in the dominated regime; `1,728` unequal-harm cases match the exact minimax boundary, and `soloJuntas` rules out `k = 1`.
- **State default:** `6` below-ceiling cases (`f = 0`, protective State always best) and `36` above-ceiling cases (`f > 0`, priorities invariant as proved), with `691` weighted trade-off switches matching `wF * f ≤ wV * g`, plus both concrete `Estudio58` societies.

## 7. What changes in the study

No theorem from `v0.4` to `v0.63` changes. On the three-zone map ([v0.42](estudio_v42.md)):

- **Objective zone:** the exact line between one-sided and two-sided precaution; the disagreement between minimax loss and minimax regret; the zero-cost symmetry of starting points; the opposite defaults produced by positive switching costs; the predatory-status-quo and closing-window flips; the three reversal-cost regimes of a stepwise pilot; and the invariance of strict priorities to proof above the v0.59 ceiling.
- **Overlap zone:** testing reductions locally or function by function where functions are separable and reversal is cheap, and keeping the protective State below the non-coercive ceiling of v0.59.
- **Subjective zone:** which error weighs more when risk is two-sided (forcing innocent people vs. leaving victims uncovered), whether to choose by minimax loss, minimax regret, or probabilities, and whether to hold an absolute priority or weigh the two losses against each other.

[STATE.md](../STATE.md) and its six translations add a short summary of what to do while the facts about the State are not settled.

## 8. New assumptions

The register from [v0.9](estudio_v09.md#7-registro-de-supuestos) and the additions from v0.10 to [v0.63](study_v63.md#7-new-assumptions) remain in effect. These rows are added.

| Assumption | Class | Origin | When dropped or varied |
|---|---|---|---|
| Losses in the two open worlds are compared on a single scale in minimax loss, minimax regret, and sequential cost | Representation | [v0.64](../lean/Estudio_v64/TwoSidedPrecaution.lean), [StartingPointAndReversal.lean](../lean/Estudio_v64/StartingPointAndReversal.lean) | Without a common scale between forcing and leaving victims uncovered, only dominance and priority orders apply, as in section 5 (`StateDefault.lean`), and neither default is selected for all values |
| The true world is learned after period 1, and reversal is possible at a known finite cost `cSubir` / `cBajar` / `cRev` | Simplification | [v0.64](../lean/Estudio_v64/StartingPointAndReversal.lean), [ReversibleReductionPilot.lean](../lean/Estudio_v64/ReversibleReductionPilot.lean) | If the true world is never learned even after waiting (passive ignorance), section 4 shows keeping everything pays `n * T * dCon` forever; if reversal is impossible (`cRev ≥ (n * T - 1) * d`), the pilot loses its advantage and is dominated |
| Communities or functions in the withdrawal pilot do not depend on one another | Descriptive assumption | [v0.64](../lean/Estudio_v64/ReversibleReductionPilot.lean) | When functions only work together (`Estudio60.soloJuntas`), partial withdrawal is ruled out |
| The two open State worlds share the same number of forced people `obligados` | Simplification | [v0.64](../lean/Estudio_v64/StateDefault.lean) | If `obligados` differs between worlds, `peorAnteDuda` takes `max f0 f1`; the contrast between `f = 0` and `f > 0` and the invariance of `[1, 0]` still hold whenever `0 < f0` and `0 < f1` |

## 9. Interlocutors

| Study result | Interlocutor | Relation |
|---|---|---|
| One-sided precaution vs. two-sided risk (v0.64) | Sunstein (2003, 2005); v0.18, v0.55 | Formalizes why precaution ceases to yield a single safe default as soon as acting cautiously carries a positive cost or risk in the other world |
| Minimax loss vs. minimax regret disagreement (v0.64) | Wald (1950); Savage (1951) | Shows on a two-world table that even two classic non-probabilistic rules of prudence pick opposite defaults |
| Zero-cost symmetry vs. transition costs (v0.64) | Bostrom and Ord (2006); v0.37, v0.51, v0.54 | Separates illegitimate status quo bias (zero weight when switching is free) from genuine transition, reversal, and ratchet costs |
| Burden of proof on political authority (v0.64) | Mill (1859), Huemer (2013), via SEP entries on *Liberalism* and *Anarchism*; v0.58, v0.59 | Locates where the presumption against coercion bites (above the non-coercive ceiling of v0.59) and separates absolute priority from conditional waiting for proof |
| Reversible stepwise withdrawal (v0.64) | Popper (1945), via Thornton (2026 [1997]) in [v0.51](estudio_v51.md); v0.60 | Gives the exact three reversal-cost regimes separating average advantage, minimax-only compromise, and dominance |

## 10. What remains open

- How to estimate real transition and reversal costs—for example, the risk that dismantling a public body creates an irreversible power vacuum versus the risk that creating one becomes impossible to repeal ([v0.54](estudio_v54.md)).
- How to design reversible local withdrawals in real societies without harming neighboring communities ([v0.37](estudio_v37.md), [v0.51](estudio_v51.md)).
- Which real-world public functions are separable enough to be tested one by one ([v0.60](study_v60.md)).

## 11. Balance

Asking «who has to prove their case?» does not bypass values when both mistakes are grave. If a protective State stays below the non-coercive ceiling of v0.59, keeping it beats abolishing it even for someone who puts not forcing first. Above that ceiling, putting not forcing strictly first does not wait for proof at all, and putting protection first does not abolish without proof of safety. For anyone who weighs both risks against each other, the starting point carries no moral privilege of its own, yet positive reversal costs turn the same caution against creating compulsory power without proof and against abolishing an existing State all at once—pointing instead toward reversible, stepwise tests where functions can be separated.

## Sources

No unverified literal quotations are used in this release; secondary summaries and encyclopedia entries are marked explicitly.

- Bostrom, N., and Ord, T. (2006). «The Reversal Test: Eliminating Status Quo Bias in Applied Ethics». *Ethics* 116 (4): 656–679. [secondary summary]
- Courtland, S. D., Gaus, G., and Schmidtz, D. (2022 [1996]). «Liberalism». *Stanford Encyclopedia of Philosophy*, § 1.1 (on Mill's presumption in favor of liberty). [entry summary]
- Fiala, A. (2021 [2017]). «Anarchism». *Stanford Encyclopedia of Philosophy* (on the burden of proof against political authority). [entry summary]
- Huemer, M. (2013). *The Problem of Political Authority: An Examination of the Right to Coerce and the Duty to Obey*. Basingstoke: Palgrave Macmillan. [secondary summary]
- Popper, K. R. (1945). *The Open Society and Its Enemies*, vol. 1, via Thornton, S. (2026 [1997]). «Karl Popper». *Stanford Encyclopedia of Philosophy*, § 10 (cited and verified in [v0.51](estudio_v51.md)). [entry]
- Savage, L. J. (1951). «The Theory of Statistical Decision». *Journal of the American Statistical Association* 46 (253): 55–67. [secondary summary]
- Sunstein, C. R. (2003). «Beyond the Precautionary Principle». *University of Pennsylvania Law Review* 151 (3): 1003–1058; and (2005) *Laws of Fear: Beyond the Precautionary Principle*, Cambridge University Press. [secondary summary]
- Wald, A. (1950). *Statistical Decision Functions*. New York: Wiley. [secondary summary]
