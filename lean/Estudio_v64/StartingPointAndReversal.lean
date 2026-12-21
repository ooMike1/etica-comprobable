import Estudio_v64.TwoSidedPrecaution

/-!
# Study v0.64 · Starting point, transition costs, and reversal

An institution (a State, a compulsory rule, or an agency) can be absent (`false`) or present
(`true`). Over a horizon of `T` periods, the truth is learned after period 1: in world 0 the
institution is unnecessary (keeping it loses `dCon` per period); in world 1 it is needed
(lacking it loses `dSin` per period). Switching from absent to present costs `cSubir`, and
switching from present to absent costs `cBajar`. After learning the truth in period 1, whoever
guessed wrong either stays in the wrong state for all `T` periods or pays the reverse switching
cost to fix it for the remaining `T - 1` periods.

1. **No privilege for what exists.** When switching costs nothing (`cSubir = 0 ∧ cBajar = 0`),
   starting with the institution absent and starting with it present produce the exact same
   losses. The status quo earns zero moral weight by itself.
2. **Prohibitive transition costs.** If switching costs at least as much as enduring the wrong
   state for the whole horizon, staying put is no worse than leaping in both worlds.
3. **Same caution, opposite defaults.** When per-period harms are equal (`dCon = dSin`) and
   switching costs are positive, minimizing the largest avoidable mistake strictly selects
   «do not create yet» when starting from absent, and «do not abolish yet» when starting from
   present.
4. **When waiting ceases to be prudent.** If an existing institution's ongoing harm `dCon`
   exceeds the full bounded cost of a mistaken abolition, or if waiting closes the exit by
   raising the later dismantling cost `cBajarTarde`, the same rule flips to abolishing now.
-/

namespace Estudio64

open Estudio59 (Perdidas NoPeor par)

/-- Parameters of a two-stage institutional choice with learning after period 1. -/
structure Entorno where
  T      : Nat
  dCon   : Nat
  dSin   : Nat
  cSubir : Nat
  cBajar : Nat
  deriving DecidableEq, Repr

/-- Total loss in `(world 0: unnecessary, world 1: needed)` given starting state `inicio` and
    period-1 action `accion1`, assuming the optimal correction after learning in period 1. -/
def costeSecuencial (e : Entorno) (inicio accion1 : Bool) : Perdidas 2 :=
  match inicio, accion1 with
  | false, false => par 0 (min (e.T * e.dSin) (e.dSin + e.cSubir))
  | false, true  => par (e.cSubir + min (e.T * e.dCon) (e.dCon + e.cBajar)) e.cSubir
  | true,  true  => par (min (e.T * e.dCon) (e.dCon + e.cBajar)) 0
  | true,  false => par e.cBajar (e.cBajar + min (e.T * e.dSin) (e.dSin + e.cSubir))

/-- Loss of waiting when delay raises the future cost of dismantling from `e.cBajar` to
    `cBajarTarde` (a closing window or ratchet). -/
def costeEsperarConCierre (e : Entorno) (cBajarTarde : Nat) : Perdidas 2 :=
  par (min (e.T * e.dCon) (e.dCon + cBajarTarde)) 0

private theorem mayor_dos' (x : Perdidas 2) : Estudio59.mayor x = max (x 0) (x 1) := by
  simp [Estudio59.mayor]

/-- (1) With zero switching costs (`cSubir = 0 ∧ cBajar = 0`) and `1 ≤ T`, the starting point
        changes nothing: both starting points yield identical losses for each period-1 action.
    (2) If `T * dSin ≤ cSubir`, staying absent is no worse than creating in both worlds; if
        `T * dCon ≤ cBajar`, staying present is no worse than dismantling in both worlds.
    (3) With equal per-period harms (`dCon = dSin`), `1 ≤ T`, and positive switching costs,
        minimax regret strictly picks `false` (do not create yet) when starting from `false`,
        and strictly picks `true` (do not abolish yet) when starting from `true`.
    (4) Starting from `true` when dismantling pays off in world 0 (`dCon + cBajar ≤ T * dCon`),
        minimax regret strictly prefers dismantling now over waiting if and only if
        `cBajar + min (T * dSin) (dSin + cSubir) < dCon`.
    (5) Even with equal per-period harms (`dCon = dSin`), if waiting raises the later
        dismantling cost enough (`cBajarTarde`), minimax regret flips from waiting to
        dismantling now; an explicit witness shows the condition is satisfiable. -/
theorem punto_de_partida_y_reversion :
    (∀ e : Entorno, 1 ≤ e.T → e.cSubir = 0 → e.cBajar = 0 → ∀ a : Bool,
      costeSecuencial e true a = costeSecuencial e false a) ∧
    ((∀ e : Entorno, e.T * e.dSin ≤ e.cSubir →
        NoPeor (costeSecuencial e false false) (costeSecuencial e false true)) ∧
      (∀ e : Entorno, e.T * e.dCon ≤ e.cBajar →
        NoPeor (costeSecuencial e true true) (costeSecuencial e true false))) ∧
    (∀ e : Entorno, 1 ≤ e.T → e.dCon = e.dSin → 0 < e.cSubir → 0 < e.cBajar →
      peorArrepentimiento (costeSecuencial e false false) (costeSecuencial e false true) <
        peorArrepentimiento (costeSecuencial e false true) (costeSecuencial e false false) ∧
      peorArrepentimiento (costeSecuencial e true true) (costeSecuencial e true false) <
        peorArrepentimiento (costeSecuencial e true false) (costeSecuencial e true true)) ∧
    (∀ e : Entorno, e.dCon + e.cBajar ≤ e.T * e.dCon →
      (peorArrepentimiento (costeSecuencial e true false) (costeSecuencial e true true) <
          peorArrepentimiento (costeSecuencial e true true) (costeSecuencial e true false) ↔
        e.cBajar + min (e.T * e.dSin) (e.dSin + e.cSubir) < e.dCon)) ∧
    ((∀ (e : Entorno) (cBajarTarde : Nat),
        e.cBajar + min (e.T * e.dSin) (e.dSin + e.cSubir) <
          min (e.T * e.dCon) (e.dCon + cBajarTarde) - e.cBajar →
        peorArrepentimiento (costeSecuencial e true false) (costeEsperarConCierre e cBajarTarde) <
          peorArrepentimiento (costeEsperarConCierre e cBajarTarde)
            (costeSecuencial e true false)) ∧
      (∃ (e : Entorno) (cBajarTarde : Nat),
        1 ≤ e.T ∧ e.dCon = e.dSin ∧ 0 < e.cSubir ∧ 0 < e.cBajar ∧
        peorArrepentimiento (costeSecuencial e true false) (costeEsperarConCierre e cBajarTarde) <
          peorArrepentimiento (costeEsperarConCierre e cBajarTarde)
            (costeSecuencial e true false))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e hT hS hB a
    have h1 : e.dCon ≤ e.T * e.dCon := Nat.le_mul_of_pos_left e.dCon hT
    have h2 : e.dSin ≤ e.T * e.dSin := Nat.le_mul_of_pos_left e.dSin hT
    cases a <;> funext i <;> match i with
      | 0 | 1 => simp only [costeSecuencial, par, hS, hB] <;> omega
  · intro e h i
    match i with
    | 0 | 1 => simp only [costeSecuencial, par]; omega
  · intro e h i
    match i with
    | 0 | 1 => simp only [costeSecuencial, par]; omega
  · intro e hT heq hS hB
    have hTd : e.dSin ≤ e.T * e.dSin := Nat.le_mul_of_pos_left e.dSin hT
    constructor
    · simp only [peorArrepentimiento, arrepentimiento, mayor_dos', costeSecuencial, par, heq]
      omega
    · simp only [peorArrepentimiento, arrepentimiento, mayor_dos', costeSecuencial, par, heq]
      omega
  · intro e hworth
    simp only [peorArrepentimiento, arrepentimiento, mayor_dos', costeSecuencial, par]
    omega
  · intro e cT h
    simp only [peorArrepentimiento, arrepentimiento, mayor_dos', costeSecuencial,
      costeEsperarConCierre, par]
    omega
  · refine ⟨⟨5, 2, 2, 1, 1⟩, 8, by decide, rfl, by decide, by decide, ?_⟩
    simp only [peorArrepentimiento, arrepentimiento, mayor_dos', costeSecuencial,
      costeEsperarConCierre, par]
    omega

end Estudio64
