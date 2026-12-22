# Study v0.65 · Desirable Values in an Open Society: Compassion, Civic Virtues, and Their Limits

Which personal and civic values make an open society work better, where do they fall short or become dangerous without justice, and can they be made compulsory? **None of them follows from logic alone, and forcing personal virtue by law violates justice. Yet under the aims of an open society—protecting the vulnerable, keeping laws and compulsory power small, sustaining shared resources, and keeping power under control—seven voluntary values play distinct, non-redundant roles: compassion, honesty, prudence, tolerance, responsibility, civic courage, and humility before error.** Every one of them also has a real failure mode when taken to an extreme or cut loose from justice: compassion without limits turns into paternalism, favoritism, blind forgiveness, or burnout; civic courage without proof or institutions harms the innocent or achieves nothing; honesty without limits aids an aggressor; humility without an evidence filter turns into credulity; prudence without limits becomes paralysis; tolerance of coercion collapses open liberty. Formally, every disposition facing deficiency and excess splits into two exact regimes: where a clean boundary separates them (`lo ≤ hi`), a healthy band achieves zero loss on both sides; where risks genuinely overlap (`hi < lo`), both extremes are objectively ruled out, and choosing the balance inside `[hi, lo]` remains a choice of value. [Lean proofs](../lean/Estudio_v65.lean)

The [v0.64](study_v64.md) release is preserved intact.

## 1. The problem

Earlier releases built the legal and institutional floor of an open society ([v0.42](estudio_v42.md), [v0.62](study_v62.md)) and examined when compulsory power is needed ([v0.58](study_v58.md)–[v0.60](study_v60.md)). Along the way, three open tensions kept reappearing:

1. **A just society can still be cold.** Case 13a of [v0.62](study_v62.md) showed that a society can satisfy all four points of justice and still leave an adult who cannot use opportunities with nothing.
2. **Formal institutions break down under pure self-interest.** [v0.53](estudio_v53.md) proved that when the harm of collusion is spread across many citizens (`D ≤ N * costeOrg`), rational self-interest alone never mobilizes even with transparency and recall; [v0.46](estudio_v46.md) showed that speaking up fails whenever sanctions cost anything; and [v0.43](estudio_v43.md) showed that shared resources collapse if participants do not respect quotas.
3. **Character cannot be imposed as a rule of logic or law.** [v0.34](estudio_v34.md) showed that an empty morality is logically coherent, and [v0.36](estudio_v36.md) showed that involuntary feelings cannot be duties and sincere love grants no license to rule «for someone's own good».

This release examines a core set of **seven voluntary civic values**—**compassion, honesty, prudence, tolerance, responsibility, civic courage, and humility before error**—testing for each one what it achieves, what fails without it, and where its unguarded or extreme form fails. The seven are a focused civic core, not an exhaustive catalogue of every valuable human trait.

## 2. Compassion: what it adds beyond justice, and where it fails without limits

**Model.** [CompassionAndItsLimits.lean](../lean/Estudio_v65/CompassionAndItsLimits.lean) links [v0.36](estudio_v36.md), [v0.39](estudio_v39.md), [v0.41](estudio_v41.md), [v0.51](estudio_v51.md), [v0.53](estudio_v53.md), [v0.58](study_v58.md), and [v0.62](study_v62.md). Generalizing case 13a of v0.62, `sociedadDesamparada a` leaves a helpless adult (`brunoNoPuede`) at `0` while Ana has `a` and two real options (`umbral = 0`). `sociedadCompasivaVoluntaria a t` transfers `t` voluntarily from Ana to Bruno with no imposed burden. To test burnout and exploitation over `T` rounds, `reservaSinLimite R c T` gives `c` unconditionally while `reservaConSuelo R v c T` gives `c` only while keeping at least the helper's vital floor `v`.

**Result** (`compasion_y_sus_limites`).

- **Closing the gap left by justice alone, without force.** For any `0 < t < a`, `sociedadDesamparada a` is just (`Estudio62.Justa false`) yet leaves Bruno at `0`; `sociedadCompasivaVoluntaria a t` stays strictly just with `umbral = 0`, lifts Bruno above `0`, and strictly improves the worst-off (`Estudio53.prefLeximin`). In `Estudio58`, raising voluntary compassionate restraint by `d` cuts needed compulsory power unit for unit (`poderNecesario cs - d`), down to `0` once `poderNecesario cs ≤ d`.
- **Four countermodels to compassion without justice:**
  - *Involuntary emotion and logic ([v0.36](estudio_v36.md)):* under «ought implies can», feeling compassion cannot be a duty (only acting with care can), and a morality without compassion (`moralVacia`) stays logically coherent.
  - *No right to impose «their own good» ([v0.36](estudio_v36.md)):* clashing compassionate paternalists (`tituloPaternalista`) cannot both hold authority in a coherent morality.
  - *Partiality and public office ([v0.36](estudio_v36.md), [v0.41](estudio_v41.md)):* selective compassion toward a visible sufferer violates anonymity and, in public office, turns into nepotism (`HayNepotismo`).
  - *Blind forgiveness vs. compassionate repair ([v0.39](estudio_v39.md), [v0.51](estudio_v51.md)):* forgiving a culprit's debt without effort (`fondoConPerdon`) breaks accountable repair (`¬ CumpleRespaldoJusto`), whereas compassionate repair protecting the culprit's vital floor (`recobroConSueloVital`) preserves subsistence AND recovers strictly more for the victim when `ing < T * (ing - mVital)`.
- **Exploitation trap vs. bounded self-respecting compassion.** Unconditional giving drains any reserve `R` to `0` once `R ≤ T * c` (`0 < c`), and unilateral additive care leaves the helper at `0` while the egoist takes `3` ([v0.36](estudio_v36.md)). Keeping a vital floor `v ≤ R` preserves `v ≤ reservaConSuelo R v c t` in every round `t` while still helping whenever `v + c ≤ R`, and non-additive unilateral care avoids total servitude (`1 > 0`, [v0.53](estudio_v53.md)).
- **Symmetric ties.** When two strangers suffer equally (`(d, 0)` vs. `(0, d)`), both additive (`valUniversal`) and non-additive (`prefLeximin`) impartial compassion tie completely: impartial tie-breaking rules are still required.

[Compassion and its limits](../lean/Estudio_v65/CompassionAndItsLimits.lean)

**Reading.** Martha Nussbaum (2001, via Stueber's SEP entry on *Empathy*) separates **empathy** (understanding another's perspective, which can even be used manipulatively) from **compassion** (concern aimed at serious suffering). Śāntideva ([v0.43](estudio_v43.md)) extends compassion to every sentient being regardless of ability to bargain. The proofs show why compassion is genuinely desirable in an open society—it fills the cold gap left by justice alone and shrinks the need for compulsory power—and why it cannot replace justice: without boundaries of consent, impartiality in public office, accountability, and self-respect, compassion turns into domination, favoritism, impunity, or ruin.

## 3. Civic courage: breaking dispersed-cost apathy and its limits

**Model.** [CivicCourageAndOversight.lean](../lean/Estudio_v65/CivicCourageAndOversight.lean) extends [v0.53](estudio_v53.md) and [v0.46](estudio_v46.md). In `movilizaConValentia t r perd coste val`, a citizen with civic courage `val` is willing to bear up to `val` of personal cost beyond their private stake `perd` to expose and check proven collusion when transparency (`t`) and recall (`r`) hold. To model retaliation when speaking up, `costeEnGrupo c rRep m := c + rRep / m` splits retaliation risk `rRep` across `m` citizens who act together. Finally, `resultadoIntervencion dano c actua viable` compares victims left and personal cost when an action is viable or futile.

**Result** (`valentia_civica_y_control`).

- **Closing the `v0.53` dispersed-cost apathy trap.** Mobilization activates if and only if `t = true ∧ r = true ∧ coste < perd + val`. For any payoff profile (`pSolo < pHonesto < pColusion`, `pSancion < pHonesto`) where dispersed harm `D ≤ N * coste` blocks self-interested citizens and keeps `(corrupto, corrupto)` stable, civic courage bridging `coste < D / N + val` restores `(honesto, honesto)` as the **unique** Nash equilibrium.
- **First-mover fear trap and courageous minorities.** If retaliation alone exceeds ordinary citizens' courage (`valResto ≤ c + rRep`) while sharing it among `k ≥ 1` citizens drops below their threshold (`c + rRep / k < valResto`), ordinary citizens stay silent alone (`m = 1`), join for every group size `m ≥ k`, and a courageous pioneer (`c + rRep < valPionero`) breaks silence even at `m = 1`.
- **Virtue cannot replace institutions.** If transparency (`t = false`) or recall (`r = false`) is absent, **no** amount of civic courage (`∀ val : Nat`) removes `(corrupto, corrupto)` collusion.
- **Two excesses of courage.** Acting against an innocent person on unproven rumor harms the innocent (`0 < s`) while requiring proof protects them ([v0.46](estudio_v46.md)); and a non-viable solo act (`viable = false`) with cost `c > 0` leaves the exact same victims (`dano`) at strictly higher personal cost than holding back to organize a viable response (separating civic courage from recklessness).

[Civic courage and oversight](../lean/Estudio_v65/CivicCourageAndOversight.lean)

**Reading.** Mancur Olson (1965, [v0.53](estudio_v53.md)) showed why rational self-interest lets small organized groups exploit dispersed majorities even under formal checks. Civic courage supplies what pure self-interest lacks—especially when a minority breaks the first-mover fear trap so others can safely join. At the same time, part 3 keeps civic virtue honest: courage without transparency and recall hits a wall, and courage without evidence or viability turns into vigilante harm or pointless sacrifice.

## 4. Honesty, humility before error, and responsibility

**Model.** [HonestyHumilityAndResponsibility.lean](../lean/Estudio_v65/HonestyHumilityAndResponsibility.lean) connects [v0.20](estudio_v20.md), [v0.21](estudio_v21.md), [v0.38](estudio_v38.md), [v0.39](estudio_v39.md), [v0.43](estudio_v43.md), and [v0.59](study_v59.md). For honesty in `Estudio59.topeConciencia`, `cuantosHonestos c` counts citizens who report truthfully rather than free-riding. For humility before error over `T` periods, `perdidaDogmatica` never revises a failing belief (`T * dErr`), `perdidaHumilde` revises once after verified failure in period 1 (`dErr + cRev`) and ignores unverified noise when right (`0`), and `perdidaCredula` revises on every noisy challenge (`kFalsas * cRev` when right).

**Result** (`honestidad_humildad_y_responsabilidad`).

- **Honesty and its limit (`v0.20`, `v0.59`).** Telling the full truth never leaves a decision-maker worse off for their own end than a lie, whereas lying decides in their place (`Estudio20`). In `Estudio59`, `topeConciencia L H c = n * L + cuantosHonestos c * (H - L)`: every additional honest citizen (`L < H`) strictly raises the ceiling of protection that can be funded without forcing anyone. *Countermodel to blind truth-telling (rigorism):* telling the truth to an active aggressor leads to the victim being harmed (`-10`), while misleading the aggressor protects the victim (`0`).
- **Humility before error between dogmatism and credulity (`v0.21` + revision).** Whenever `1 < T`, `cRev < (T - 1) * dErr`, `0 < kFalsas`, and `0 < cRev`, evidence-guided humility strictly dominates **dogmatism** across both worlds (`dErr + cRev < T * dErr` when wrong, `0 = 0` when right) and strictly dominates **credulity** (`0 < kFalsas * cRev` when right, equal when wrong). *Countermodel to unguided switching:* without telling an isolated error apart from a common error, neither «always switch» nor «never switch» always wins (`Estudio21`).
- **Responsibility and its limit (`v0.38`, `v0.39`, `v0.43`).** On a tight shared resource (`n * q = u`, `1 ≤ u`), voluntary adherence avoids collapse at zero policing cost (`colapsa u (n * q) = false`), whereas a single irresponsible extra unit collapses it for everyone (`colapsa u (n * q + 1) = true`). Sincere acknowledgment of fault is indispensable to repair moral harm (`Estudio39`). *Countermodel to unbounded blame:* no single scale combines control and unforeseeable luck (`Estudio38`), so blaming people for accidents beyond their control breaks fairness.

[Honesty, humility, and responsibility](../lean/Estudio_v65/HonestyHumilityAndResponsibility.lean)

**Reading.** Virtue epistemology (Turri, Alfano, and Greco's SEP entry) treats intellectual humility as owning one's fallibility without collapsing into skepticism or gullibility. The revision model gives that balance a sharp boundary: humility beats dogmatism because errors compound over time, and beats credulity because revision is filtered by verified failure rather than noise. Likewise, honesty expands voluntary cooperation and non-coercive funding, yet stops short of aiding an unjust aggressor; responsibility keeps commons alive and repairs moral harm, yet stops short of moral luck.

## 5. Prudence, tolerance, and the general virtue band

**Model.** [PrudenceToleranceAndBalance.lean](../lean/Estudio_v65/PrudenceToleranceAndBalance.lean) links [v0.35](estudio_v35.md), [v0.47](estudio_v47.md), [v0.59](study_v59.md), and [v0.64](study_v64.md), and states a general structural theorem for any disposition of intensity `x : Nat` facing two risks: **deficiency loss** `lo - x` below a floor `lo`, and **excess loss** `x - hi` above a ceiling `hi` (`perfilVirtud lo hi x := par (lo - x) (x - hi)`).

**Result** (`prudencia_tolerancia_y_equilibrio`).

- **Prudence between recklessness and paralysis (`v0.64`).** Under two-sided uncertainty (`2 ≤ n`, `2 ≤ T`, `0 < d`) with low or moderate reversal cost (`cRev < (n * T - 1) * d`), stepwise reversible piloting strictly beats both leaping blindly and never testing in worst-case loss. Yet when ongoing harm is predatory or waiting closes the exit (`cBajarTarde`), refusing to act loses strictly more avoidable mistake than acting now.
- **Tolerance between repression and surrendering to coercion (`v0.35`, `v0.47`).** One tolerant person dissolves Sen's clash of meddling spheres. Repressing peaceful liberties (`r > 0`) destroys open liberty in finite time (`L ≤ t * r`); tolerating active coercion (`c > 0`) is logically irrealizable alongside equal liberty (`¬ Composible`) and also destroys open liberty in finite time (`L ≤ t * c`); bounded defense (`c ≤ d`) keeps `L` intact at every step.
- **General virtue-band theorem (`lo` vs. `hi`):**
  - *Clean boundary (`lo ≤ hi`, e.g., separating peaceful debate from active coercion, or private care from public office):* every `x ∈ [lo, hi]` achieves `(0, 0)` loss and is best for **every** value counting both risks (`CuentaTodo`), while every deficiency (`x < lo`) and every excess (`hi < x`) is objectively ruled out (`Descartada`).
  - *Overlapping trade-off (`hi < lo`, e.g., compassion vs. exploitability under hidden motives, or humility vs. false alarms under noisy signals):* **no** intensity achieves `(0, 0)`; `perfilVirtud lo hi x` is undominated—and uniquely best for some value counting both risks—**if and only if** `hi ≤ x ∧ x ≤ lo`. Every deficiency below `hi` and excess above `lo` is objectively ruled out, while putting «avoid excess» first uniquely picks `hi` and putting «avoid deficiency» first uniquely picks `lo`.

[Prudence, tolerance, and balance](../lean/Estudio_v65/PrudenceToleranceAndBalance.lean)

**Reading.** Aristotle (*Nicomachean Ethics* II.6, via Kraut's SEP entry) observed that ethical virtues fail in two opposite directions: deficiency and excess. The general band theorem shows why «the more of a virtue, the better» is false and sharpens Aristotle's mean into two distinct cases. Where a clear institutional or behavioral line separates good practice from harm (`lo ≤ hi`), logic identifies a clean healthy band. Where the two risks genuinely overlap (`hi < lo`), logic still rules out both extremes objectively, yet stops at the band `[hi, lo]`: where to stand inside that band is a free choice of each person or society—the exact same geometry found for State sizes in [v0.60](study_v60.md).

## 6. Place of desirable values in the open society

**Model.** [ValuesInTheOpenSociety.lean](../lean/Estudio_v65/ValuesInTheOpenSociety.lean) tests whether virtue can be compelled by law (`sociedadImponeVirtud` lays an unconsented burden `cargaPorFaltaDeVirtud` on a harmless person under `Estudio62.Justa`), models a schematic 7-role profile (`PerfilCivico`, `sostieneConvivenciaAbierta`) gathering the seven distinct roles proved in sections 2–5, and maps all results onto the three zones of [v0.42](estudio_v42.md).

**Result** (`valores_en_la_sociedad_abierta`).

- **Voluntary status.** Forcing personal virtue by law against someone who harms nobody violates point 1 of justice (`¬ Punto1 false`, `¬ Justa false`). Practicing compassion and civic values voluntarily at `umbral = 0` is strictly just (`Justa false`).
- **Non-redundancy of the seven roles (schematic synthesis).** `sostieneConvivenciaAbierta p = true` holds if and only if all seven roles are present; all seven are jointly consistent (`perfilCompleto`), and dropping any single one produces a distinct failure (7 isolated countermodels).
- **Two-way necessity between values and institutions:**
  - *Values without institutions fail:* whenever even one unchecked case has `freno c ≤ c.ganancia`, compulsory power remains necessary (`0 < poderNecesario cs`); and if transparency or recall is absent, civic courage alone cannot stop collusion.
  - *Institutions without values fail:* formal justice without compassion still leaves the helpless at `0` (`sociedadDesamparada`), and formal oversight without civic courage still collapses under dispersed-cost apathy (`D ≤ N * coste`).
- **Three-zone placement (`Estudio42`):**
  - *Objective zone:* conditional consequences of each value and its excesses (including ruling out intensities outside `[lo, hi]` when `lo ≤ hi`, transparency, recall, and the veto on harming third parties).
  - *Overlap / shared zone:* how much common support a society chooses to make shared, and where a community's norms sit inside an overlapping virtue band `[hi, lo]`.
  - *Subjective zone:* cultivating these values personally, choosing which virtues to emphasize in one's own life, and giving beyond duty with one's own means without harming anyone.

| Value | What it sustains in an open society | What breaks without it | Its excess or unguarded failure |
|---|---|---|---|
| **Compassion** | Helps the helpless; lowers needed force; humane repair | Cold justice leaves helpless at `0` (`v0.62` 13a) | Paternalism, favoritism, blind forgiveness, burnout |
| **Honesty** | Trustworthy choice; raises non-coercive funding (`v0.59`) | Deception decides for others; free-riding shrinks funding | Rigorism aiding an aggressor (`v0.20`) |
| **Prudence** | Reversible pilots under two-sided risk (`v0.64`) | Irreversible leaps and ruin (`v0.51`, `v0.64`) | Paralysis before predatory harm or a closing window |
| **Tolerance** | Peaceful pluralism; dissolves Sen's clash (`v0.35`) | Repression collapses open liberty (`v0.47`) | Tolerating active coercion collapses open liberty (`v0.47`) |
| **Responsibility** | Keeps shared resources intact; repairs moral harm | Commons collapse (`v0.43`); moral harm stays open (`v0.39`) | Blaming unforeseeable luck (`v0.38`) or impossible duties |
| **Civic courage** | Breaks dispersed-cost apathy and fear traps (`v0.53`) | Formal oversight dies under apathy (`v0.53`) | Vigilante rumor (`v0.46`) or futile self-destruction |
| **Humility before error** | Caps avoidable error by revising on evidence | Dogmatism accumulates error forever | Credulity chasing every noisy false alarm (`v0.21`) |

[Values in the open society](../lean/Estudio_v65/ValuesInTheOpenSociety.lean)

## 7. Enumerations

`python3 versiones/pruebas_v65.py` rewrites all five models from the prose using only the Python standard library and checks them exhaustively:

- **Compassion:** `36` voluntary transfers (`a ∈ 2..9`, `t ∈ 1..a-1`) strictly improve leximin; `7,776` power-substitution cases verify `reinf == max(0, base - d)`; `1,584` reserve-floor trajectories confirm `bounded >= v` while unbounded giving hits `0`; `902` compassionate-repair cases beat crushing seizure; `10` symmetric ties tie under both sum and leximin.
- **Civic courage:** across `20` general payoff profiles, `16,520` dispersed-cost apathy cases are fixed exactly when `coste < D // N + val` (verified in both directions) while `27,000` institutional-limit checks confirm missing transparency or recall keeps `(C, C)` alive; `874` fear-trap cascades confirm monotonicity for all `m ≥ k`; `36` recklessness comparisons confirm non-viable acts add personal cost with zero gain.
- **Honesty, humility, and responsibility:** `620` exact ceiling identities across all `2^n` profiles (`n ∈ 0..4`) with `980` strict raises from adding one honest citizen; `930` cases where evidence-guided humility strictly dominates both dogmatism and credulity; `64` tight commons quotas where `n * q` survives and `n * q + 1` collapses.
- **Virtue band:** across all `64` threshold pairs `(lo, hi) ∈ {0..7}²` and intensities `0..11`, `36` separable pairs yield `120` zero-loss optimal points and `312` ruled-out extremes; `28` overlapping pairs yield zero perfect points, `112` undominated points matching `hi ≤ x ≤ lo` exactly, `224` ruled-out extremes, and opposite priority picks (`hi` vs. `lo`).
- **Open-society profile:** all `2⁷ = 128` combinations of the seven civic roles checked exhaustively: `1` passes all seven, `7` single-value drops all fail.

## 8. What changes in the study

- **Seven desirable civic values integrated as voluntary proposals** alongside the practical care of [v0.36](estudio_v36.md) and [v0.53](estudio_v53.md), subordinated to justice ([v0.62](study_v62.md)) and kept outside the logical core ([v0.34](estudio_v34.md)).
- **N1–N5 and the four-point definition of justice (`v0.62`) do not change:** virtue strengthens an open society without expanding what the law may force on harmless people.
- **An open gap of v0.53 is partially closed:** dispersed-cost apathy can be broken not only by lowering auditing costs (`costeOrg < D / N`), but also by civic courage (`costeOrg < D / N + val`) combined with transparency and recall—and by courageous minorities lowering shared retaliation risk.
- **The seven-value table is explicitly open:** these seven roles match specific failure modes in the study; other personal values (gratitude, generosity, creativity, patience, friendship) remain fully welcome in the subjective zone.

## 9. New assumptions

The register from [v0.9](estudio_v09.md#7-registro-de-supuestos) and the additions from v0.10 to [v0.64](study_v64.md#8-new-assumptions) remain in effect. These rows are added.

| Assumption | Class | Origin | When dropped or varied |
|---|---|---|---|
| The seven civic values (compassion, honesty, prudence, tolerance, responsibility, civic courage, humility before error) are promoted as voluntary ideals under justice, not logical necessities or legal obligations | Normative proposal | [v0.65](../lean/Estudio_v65/ValuesInTheOpenSociety.lean) | Dropping them stays logically coherent (`moralVacia`), but leaves helpless people uncovered, raises the compulsory power needed, and exposes oversight to apathy; forcing them by law violates point 1 of justice (`¬ Justa false`) |
| Civic courage enters as a personal willingness `val` to absorb cost/risk for a proven public cause, and retaliation risk splits across `m` speakers (`rRep / m`) | Descriptive / modeling choice | [v0.65](../lean/Estudio_v65/CivicCourageAndOversight.lean) | If retaliation does not dilute with group size (e.g., indiscriminate collective punishment), the cascade threshold changes; without transparency or recall, no `val` stops collusion |
| Evidence-guided humility distinguishes verified failure from unverified false alarms | Simplification | [v0.65](../lean/Estudio_v65/HonestyHumilityAndResponsibility.lean) | When signals themselves are noisy (`Estudio21` common error), false alarms and missed errors overlap, turning humility into the overlapping band case (`hi < lo`) of section 5 |
| Deficiency loss (`lo - x`) and excess loss (`x - hi`) are linear in intensity `x : Nat` | Representation | [v0.65](../lean/Estudio_v65/PrudenceToleranceAndBalance.lean) | Any monotone non-increasing deficiency loss zero at `≥ lo` and non-decreasing excess loss zero at `≤ hi` yields the same split between clean band (`lo ≤ hi`) and overlapping trade-off (`hi < lo`) |
| Seven-flag civic profile (`PerfilCivico`) | Schematic synthesis | [v0.65](../lean/Estudio_v65/ValuesInTheOpenSociety.lean) | Demonstrates that the seven roles address distinct failures from sections 2–5; it does not prove that only seven values matter or that real traits operate independently |

## 10. Interlocutors

| Study result | Interlocutor | Relation |
|---|---|---|
| Compassion distinct from empathy; bounded by justice (v0.65) | Nussbaum (2001), via Stueber (SEP *Empathy*); Śāntideva via Goodman (2024, [v0.43](estudio_v43.md)); Kant ([v0.36](estudio_v36.md)) | Separates voluntary practical compassion from involuntary feeling, paternalism, partiality in office, and blind forgiveness |
| Virtues failing in deficiency and excess (v0.65) | Aristotle, *Nicomachean Ethics* II.6, via Kraut (SEP *Aristotle's Ethics*); Hursthouse and Pettigrove (SEP *Virtue Ethics*) | Formalizes the mean as a healthy band with two exact regimes: clean separation (`lo ≤ hi`) vs. overlapping trade-off (`hi < lo`) |
| Civic courage and voluntary citizenship (v0.65) | Leydet (SEP *Citizenship*); Crittenden and Levine (SEP *Civic Education*); Olson (1965, [v0.53](estudio_v53.md)) | Shows how civic courage overcomes dispersed-cost apathy and fear traps only alongside transparency and recall, without making virtue coercive |
| Humility before error between dogmatism and credulity (v0.65) | Turri, Alfano, and Greco (SEP *Virtue Epistemology*); Popper ([v0.51](estudio_v51.md)); [v0.21](estudio_v21.md) | Formalizes epistemic humility as evidence-filtered revision dominating both dogmatism and credulity |

## 11. What remains open

- How real societies cultivate voluntary civic values—through family, education, shared norms, and example—without turning civic education into state indoctrination or coercion.
- How to measure when a helper's self-protective boundary turns from legitimate self-respect into indifference, and where inside an overlapping virtue band (`hi < lo`) different cultures legitimately stand.
- How retaliation dilution (`rRep / m`) behaves under modern institutions and digital platforms, where harassment can target pioneers disproportionately even in large groups.
- How virtues interact psychologically (for instance, whether cultivating honesty reinforces humility or whether excessive focus on compassion weakens willingness to enforce accountability), which schematic boolean profiles do not capture.

## 12. Balance

Justice sets the floor of an open society, not its whole life. Without voluntary values—compassion for those who cannot cope, honesty in dealing and contributing, prudence before irreversible leaps, tolerance for peaceful disagreement, responsibility for shared limits, civic courage against dispersed abuse, and humility before error—even well-designed rules grow cold, fragile, and overloaded with force. Yet without the floor of justice, every one of those same values has an excess that harms people. Logic cannot compel anyone to adopt them, nor pick a single point where risks overlap; what it can show is why an open society works best with **justice as its floor, institutions that can be checked, and voluntary virtues as its living margin above that floor**.

## Sources

No unverified literal quotations are used in this release; encyclopedia entries and secondary summaries are marked explicitly.

- Aristotle, *Nicomachean Ethics* II.6, via Kraut, R., «Aristotle's Ethics», *Stanford Encyclopedia of Philosophy*. [Entry](https://plato.stanford.edu/entries/aristotle-ethics/) [entry summary]
- Crittenden, J., and Levine, P., «Civic Education», *Stanford Encyclopedia of Philosophy*. [Entry](https://plato.stanford.edu/entries/civic-education/) [entry summary]
- Goodman, C. (2024 [2010]). «Ethics in Indian and Tibetan Buddhism», *Stanford Encyclopedia of Philosophy* (cited in [v0.43](estudio_v43.md)). [Entry](https://plato.stanford.edu/entries/ethics-indian-buddhism/)
- Hursthouse, R., and Pettigrove, G., «Virtue Ethics», *Stanford Encyclopedia of Philosophy*. [Entry](https://plato.stanford.edu/entries/ethics-virtue/) [entry summary]
- Leydet, D., «Citizenship», *Stanford Encyclopedia of Philosophy*. [Entry](https://plato.stanford.edu/entries/citizenship/) [entry summary]
- Nussbaum, M. C. (2001). *Upheavals of Thought: The Intelligence of Emotions*, Cambridge University Press, via Stueber, K., «Empathy», *Stanford Encyclopedia of Philosophy*. [Entry](https://plato.stanford.edu/entries/empathy/) [entry summary]
- Olson, M. (1965). *The Logic of Collective Action*, Harvard University Press (cited in [v0.53](estudio_v53.md) and [v0.54](estudio_v54.md)). [secondary summary]
- Turri, J., Alfano, M., and Greco, J., «Virtue Epistemology», *Stanford Encyclopedia of Philosophy*. [Entry](https://plato.stanford.edu/entries/epistemology-virtue/) [entry summary]
