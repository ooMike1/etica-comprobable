# Philosophical and Formal Audit · Study v0.64

On 21 December 2026 (`2026-12-21T23:44:58+01:00`), `./verificar.sh` was run on the project using Lean 4.19.0, Lake 5.0.0, and elan 4.5.0. Mathlib remains pinned to commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All sources from v0.4 to v0.63 are preserved without changes. Lake compiled all fifty-nine libraries (`Estudio_v06` through `Estudio_v64`) and the unified entry point `lean/Estudio.lean`, verified `Estudio_v04.lean` and `Estudio_v05.lean`, and all sixty-one Python programs exited cleanly (128 commands, 0 errors; [results_v64.txt](results_v64.txt)).

## Logical inventory

There are 4 new public theorems, bringing the repository total to **609** proved theorems (and **200** main results in `lean/Estudio.lean`). Ten auxiliary theorems are private. None uses `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, or custom axioms. All four public theorems (`precaucion_en_dos_sentidos`, `punto_de_partida_y_reversion`, `piloto_frente_a_extremos`, and `el_estado_ante_la_duda`) depend only on standard logical axioms: `[propext, Classical.choice, Quot.sound]`.

`TwoSidedPrecaution` imports `Estudio_v18.Precaucion` and `Estudio_v59.ValuesAndFrontier`; `StartingPointAndReversal` imports `TwoSidedPrecaution`; `ReversibleReductionPilot` imports `Estudio_v51.ReformaGradualYReversibilidad`, `Estudio_v59.ValuesAndFrontier`, and `Estudio_v60.HowManyFunctions`; and `StateDefault` imports `Estudio_v58.GapAndNeededPower`, `Estudio_v59.ValuesAndFrontier`, and `StartingPointAndReversal`. No older module or definition is altered, and no new module imports Mathlib directly.

| Result and class | Premises or representation choices | What dropping or varying a condition shows |
|---|---|---|
| `precaucion_en_dos_sentidos`, general dominance equivalence, two-sided trade-off theorem, link to `Estudio18`, and minimax vs. minimax-regret witness | Losses across two unrefuted worlds live in `Estudio59.Perdidas 2`; minimax loss and minimax regret assume both worlds' losses are measured on a single scale | Setting false-alarm cost `c = 0` restores universal dominance (the idealized `v0.18` case); any `c > 0` breaks it. Without a shared scale between distinct harms, only dominance and lexicographic orders apply, as in `StateDefault` |
| `punto_de_partida_y_reversion`, two-stage sequential theorem over `T ≥ 1` periods with learning after period 1, symmetry, opposite-default theorem, predatory-flip equivalence, and closing-window witness | Truth is learned after period 1; switching costs `cSubir` and `cBajar` are finite and known; harms `dCon` and `dSin` share one scale | Setting `cSubir = cBajar = 0` erases the starting point completely (part 1). Raising `dCon` above `cBajar + min (T * dSin) (dSin + cSubir)` flips minimax regret to abolishing now (part 4). Letting waiting raise future dismantling cost (`cBajarTarde`) flips it even with equal per-period harms (part 5) |
| `piloto_frente_a_extremos`, three-strategy theorem over `n ≥ 2`, `T ≥ 2` with three exact `cRev` regimes, unequal-harm boundary, and `Estudio60.soloJuntas` link | Keeping everything without testing never reveals world 0; units are separable in parts 1–4; `dCon = dSin = d > 0` in the three-regime split | Dropping separability (`Estudio60.soloJuntas`) makes partial withdrawal ruled out (part 5). With `n * (T - 1) * d < cRev < (n * T - 1) * d`, the pilot survives only under minimax and loses to every positive weighted sum; once `(n * T - 1) * d ≤ cRev`, it is strictly dominated by abolition |
| `el_estado_ante_la_duda`, application to `Estudio59.Hechos` and `Estudio58.Caso` across two open worlds (`sinCubrir = 0` vs. `> 0`) | Both worlds share the same `obligados`; options under doubt are evaluated by worst-case `(max uncovered, max forced)` without collapsing the two into one scalar | Setting `obligados = 0` (below the `v0.59` non-coercive ceiling) makes the protective State the unique best default for every value, including «not forcing first». Above the ceiling, strict priorities never wait for proof, and only weighted trade-offs switch between worlds (iff `wF * f ≤ wV * g`) |

## Circularity, redundancy, and scope

- **What is close to definitional.** The first equivalence of `precaucion_en_dos_sentidos` applies `Estudio59.valores_y_frontera` to two worlds, and the general minimax condition for unequal harms in `piloto_frente_a_extremos` unfolds `max` and `min`. Both are stated clearly as boundary characterizations, not as hidden discoveries.
- **What is substantive.** Four results do real mathematical work: (a) minimax loss and minimax regret disagree on the same single-scale two-sided table (`(3, 6)` vs. `(0, 7)`, 70 of 441 strictly two-sided pairs in `{0..6}²`); (b) zero switching costs erase the starting point while positive switching costs make the exact same minimax-regret rule produce opposite defaults from absent vs. present (and flip under predatory harm or a closing window); (c) the reversible withdrawal pilot has three exact `cRev` regimes, including a non-empty middle band where it uniquely wins minimax yet loses to *every* positive weighted sum; and (d) above the `v0.59` ceiling, strict priorities are invariant to proof in opposite directions.
- **Scalar comparison is kept explicit.** Modules 1–3 use one numeric loss scale when comparing minimax loss, minimax regret, and transition costs; Module 4 keeps uncovered victims and forced citizens on separate axes (`Perdidas 2`) unless a value explicitly supplies weights `(wV, wF)`.
- **No empirical register is added.** Empirical questions on State gaps, collapses, and sizes were already registered in `v0.58`–`v0.60`.

## Consistency with earlier releases

- **v0.18 and v0.55** retain their single safe precaution rule where acting cautiously carries no comparable grave harm on the other side; `v0.64` shows explicitly what breaks when caution itself has positive cost.
- **v0.37** rejected giving the status quo a hidden privilege through unanimity; `v0.64` confirms that the starting point has zero weight when switching costs nothing, and locates any asymmetry strictly in transition and reversal costs.
- **v0.51 and v0.54** fit directly: the pilot delay cost `(n - 1) * d` matches `Estudio51.gananciaTotal - gananciaPiloto`, and the closing-window flip mirrors the ratchet of `v0.54` and the irreversible-delay limit of `v0.51`.
- **v0.58–v0.60** remain intact; `STATE.md` and its six translations add a short summary of `v0.64`. `RELIGION` does not deal with institutional defaults and stands unchanged.
- **N1–N5** do not change.

## Quotations

No unverified literal quotations are included in `study_v64.md`. Secondary summaries and encyclopedia entries are labeled explicitly in the Sources list.

## Before publication

Before closing the release, the following checks were run:

- **Relative links check:** an automated scan across `study_v64.md`, all 7 `STATE*.md`, all 7 `SYNTHESIS*.md`, all 15 `README*.md`, and `versiones/README.md` caught one broken relative link in `SYNTHESIS.md` (`estudio_v18.md` instead of `versiones/estudio_v18.md`), which was fixed.
- **Code cleanup:** one unused private helper (`par_eval`) was removed from `TwoSidedPrecaution.lean`, and an imprecise weight-range assertion in `pruebas_v64.py` was tightened to an exact equivalence over `1..7`.
- **Deliberate breakages in Python:** 8 in-memory mutations to `pruebas_v64.py` (breaking `max_regret`, dropping `c_down`, shifting both pilot regime boundaries by 1, swapping priority axes, changing `≤` to `<`, inverting `soloJuntas`, and flipping zero-cost dominance) were all caught (`8/8`).
- **Translations:** updates to the eight extra `README.<lang>.md` files remain AI-assisted translations pending review by native speakers, as noted in `CLAUDE.md`.
