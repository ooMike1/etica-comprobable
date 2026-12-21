import Estudio_v51.ReformaGradualYReversibilidad
import Estudio_v59.ValuesAndFrontier
import Estudio_v60.HowManyFunctions

/-!
# Study v0.64 · Reversible stepwise withdrawal against both extremes

When an existing compulsory arrangement spans `n ≥ 2` communities (or independent functions)
over `T ≥ 2` periods and nobody knows whether voluntary means suffice, there is a third option
between keeping everything unchanged and abolishing everything at once: testing withdrawal in
`1` unit during period 1, extending it if voluntary means work, or rolling it back at cost
`cRev` if a gap appears (`Estudio51.danoPiloto`, `Estudio51.danoTotal`).

1. **Lexicographic extremes still pick the two ends.** Whoever puts «never force in world 0»
   strictly first chooses total abolition, and whoever puts «never leave victims in world 1»
   strictly first chooses keeping everything—even when reversal costs nothing (`cRev = 0`).
2. **Three exact regimes of reversal cost (`dCon = dSin = d > 0`).**
   - *Cheaply reversible (`cRev < n * (T - 1) * d`):* the pilot strictly beats both extremes
     under both minimax (`menorMaximo`) and equal weights `(1, 1)`.
   - *Moderately costly (`n * (T - 1) * d < cRev < (n * T - 1) * d`):* the pilot is not ruled
     out and still strictly beats both extremes under minimax, yet **no** weighted sum with
     positive weights puts it among the best.
   - *Too costly (`(n * T - 1) * d ≤ cRev`):* the pilot is ruled out for everyone, dominated by
     total abolition.
3. **General minimax boundary and interdependence limit.** For unequal harms `dCon, dSin`, the
   pilot has strictly smaller worst-case loss than both extremes if and only if
   `max ((n - 1) * dCon) (dSin + cRev) < min (n * T * dCon) (n * T * dSin)`. And when two
   functions only work together (`Estudio60.soloJuntas`), stepping down to `1` is ruled out
   while `0` and `2` are not.
-/

namespace Estudio64

open Estudio51 (danoTotal danoPiloto gananciaTotal gananciaPiloto)
open Estudio59 (Perdidas NoPeor Mejor UnicoMejor Descartada prioridad ponderado menorMaximo
  mayor par suma)

/-- Keeping everything without testing: never learns that voluntary means suffice. -/
def perdidaMantener (n T dCon : Nat) : Perdidas 2 :=
  par (danoTotal n T dCon) 0

/-- Abolishing everything at once: pays no unnecessary coercion, risks full loss across all `n`. -/
def perdidaErradicar (n T dSin : Nat) : Perdidas 2 :=
  par 0 (danoTotal n T dSin)

/-- Reversible withdrawal pilot in `1` of `n` units during period 1: delays withdrawal in `n - 1`
    units by 1 period in world 0, and exposes only `1` unit plus reversal cost `cRev` in world 1. -/
def perdidaPiloto (n dCon dSin cRev : Nat) : Perdidas 2 :=
  par ((n - 1) * dCon) (danoPiloto dSin cRev)

/-- The set of the three strategies. -/
def tresEstrategias (n T dCon dSin cRev : Nat) (z : Perdidas 2) : Prop :=
  z = perdidaMantener n T dCon ∨
  z = perdidaErradicar n T dSin ∨
  z = perdidaPiloto n dCon dSin cRev

private theorem mayor_dos'' (x : Perdidas 2) : mayor x = max (x 0) (x 1) := by
  simp [mayor]

private theorem suma_dos'' (x : Perdidas 2) : suma x = x 0 + x 1 := by
  simp [suma]

private theorem noPeor_dos'' {x y : Perdidas 2} : NoPeor x y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => match i with | 0 => h0 | 1 => h1⟩

private theorem split_nT (n T d : Nat) (hn : 2 ≤ n) (hT : 2 ≤ T) :
    (n - 1) * d + d = n * d ∧ n * d + n * (T - 1) * d = n * T * d ∧
    (n * T - 1) * d + d = n * T * d := by
  have h1 : (n - 1) + 1 = n := by omega
  have h2 : 1 + (T - 1) = T := by omega
  have h3 : 1 ≤ n * T := Nat.mul_pos (by omega) (by omega)
  have h4 : (n * T - 1) + 1 = n * T := by omega
  refine ⟨?_, ?_, ?_⟩
  · calc (n - 1) * d + d = (n - 1) * d + 1 * d := by rw [Nat.one_mul]
      _ = ((n - 1) + 1) * d := (Nat.add_mul ..).symm
      _ = n * d := by rw [h1]
  · calc n * d + n * (T - 1) * d = (n * 1 + n * (T - 1)) * d := by rw [Nat.mul_one, Nat.add_mul]
      _ = n * (1 + (T - 1)) * d := by rw [← Nat.mul_add]
      _ = n * T * d := by rw [h2]
  · calc (n * T - 1) * d + d = (n * T - 1) * d + 1 * d := by rw [Nat.one_mul]
      _ = ((n * T - 1) + 1) * d := (Nat.add_mul ..).symm
      _ = n * T * d := by rw [h4]

/-- (1) Strict lexicographic priorities still choose the two extremes (even when `cRev = 0`),
        and the delay cost of the pilot in world 0 matches `Estudio51.gananciaTotal - gananciaPiloto`.
    (2) Regime 1 (`cRev < n * (T - 1) * d`): with equal per-period harms `d > 0`, the pilot is
        the unique best strategy under both minimax and equal weights `(1, 1)`.
    (3) Regime 2 (`n * (T - 1) * d < cRev ∧ cRev < (n * T - 1) * d`): the pilot is not ruled
        out and remains the unique best strategy under minimax, yet NO weighted sum with at
        least one positive weight puts it among the best.
    (4) Regime 3 (`(n * T - 1) * d ≤ cRev`): the pilot is ruled out for everyone, dominated by
        total abolition.
    (5) General minimax condition for arbitrary `dCon, dSin`, plus the interdependence limit
        from `Estudio60.soloJuntas` where the intermediate step `1` is ruled out. -/
theorem piloto_frente_a_extremos :
    (∀ n T dCon dSin cRev : Nat, 2 ≤ n → 2 ≤ T → 0 < dCon → 0 < dSin →
      UnicoMejor (prioridad [0, 1]) (tresEstrategias n T dCon dSin cRev)
        (perdidaErradicar n T dSin) ∧
      UnicoMejor (prioridad [1, 0]) (tresEstrategias n T dCon dSin cRev)
        (perdidaMantener n T dCon) ∧
      gananciaPiloto n T dCon + perdidaPiloto n dCon dSin cRev 0 = gananciaTotal n T dCon) ∧
    (∀ n T d cRev : Nat, 2 ≤ n → 2 ≤ T → 0 < d → cRev < n * (T - 1) * d →
      UnicoMejor (menorMaximo 2) (tresEstrategias n T d d cRev) (perdidaPiloto n d d cRev) ∧
      UnicoMejor (ponderado (par 1 1)) (tresEstrategias n T d d cRev)
        (perdidaPiloto n d d cRev)) ∧
    (∀ n T d cRev : Nat, 2 ≤ n → 2 ≤ T → 0 < d →
      n * (T - 1) * d < cRev → cRev < (n * T - 1) * d →
      ¬ Descartada (tresEstrategias n T d d cRev) (perdidaPiloto n d d cRev) ∧
      UnicoMejor (menorMaximo 2) (tresEstrategias n T d d cRev) (perdidaPiloto n d d cRev) ∧
      ∀ w : Perdidas 2, (∃ i, 0 < w i) →
        ¬ Mejor (ponderado w) (tresEstrategias n T d d cRev) (perdidaPiloto n d d cRev)) ∧
    (∀ n T d cRev : Nat, 2 ≤ n → 2 ≤ T → 0 < d → (n * T - 1) * d ≤ cRev →
      Descartada (tresEstrategias n T d d cRev) (perdidaPiloto n d d cRev)) ∧
    ((∀ n T dCon dSin cRev : Nat,
        (mayor (perdidaPiloto n dCon dSin cRev) < mayor (perdidaMantener n T dCon) ∧
          mayor (perdidaPiloto n dCon dSin cRev) < mayor (perdidaErradicar n T dSin)) ↔
        max ((n - 1) * dCon) (dSin + cRev) < min (n * T * dCon) (n * T * dSin)) ∧
      (¬ Estudio60.NumeroDescartado Estudio60.soloJuntas 0 ∧
        Estudio60.NumeroDescartado Estudio60.soloJuntas 1 ∧
        ¬ Estudio60.NumeroDescartado Estudio60.soloJuntas 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Estudio60.cuantas_funciones.2.2.2.1⟩
  · intro n T dCon dSin cRev hn hT hdC hdS
    have hposM : 0 < danoTotal n T dCon :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hdC
    have hposE : 0 < danoTotal n T dSin :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hdS
    have hposP0 : 0 < (n - 1) * dCon := Nat.mul_pos (by omega) hdC
    have hposP1 : 0 < danoPiloto dSin cRev := by unfold danoPiloto; omega
    refine ⟨⟨.inr (.inl rfl), ?_⟩, ⟨.inl rfl, ?_⟩, ?_⟩
    · rintro y (rfl | rfl | rfl) hpref
      · simp only [prioridad, Estudio59.antes, perdidaMantener, perdidaErradicar, par] at hpref
        omega
      · rfl
      · simp only [prioridad, Estudio59.antes, perdidaPiloto, perdidaErradicar, par] at hpref
        omega
    · rintro y (rfl | rfl | rfl) hpref
      · rfl
      · simp only [prioridad, Estudio59.antes, perdidaMantener, perdidaErradicar, par] at hpref
        omega
      · simp only [prioridad, Estudio59.antes, perdidaMantener, perdidaPiloto, par] at hpref
        omega
    · exact (Estudio51.reforma_gradual_y_reversibilidad.2.2.1 n T dCon hn hT hdC).1
  · intro n T d cRev hn hT hd hc
    obtain ⟨h1, h2, h3⟩ := split_nT n T d hn hT
    have hposD : 0 < (n - 1) * d := Nat.mul_pos (by omega) hd
    have hlt0 : (n - 1) * d < n * T * d := by omega
    have hlt1 : d + cRev < n * T * d := by omega
    refine ⟨⟨.inr (.inr rfl), ?_⟩, ⟨.inr (.inr rfl), ?_⟩⟩
    · rintro y (rfl | rfl | rfl) hpref
      · simp only [menorMaximo, mayor_dos'', perdidaMantener, perdidaPiloto,
          danoTotal, danoPiloto, par] at hpref
        omega
      · simp only [menorMaximo, mayor_dos'', perdidaErradicar, perdidaPiloto,
          danoTotal, danoPiloto, par] at hpref
        omega
      · rfl
    · rintro y (rfl | rfl | rfl) hpref
      · simp only [ponderado, suma_dos'', perdidaMantener, perdidaPiloto,
          danoTotal, danoPiloto, par] at hpref
        omega
      · simp only [ponderado, suma_dos'', perdidaErradicar, perdidaPiloto,
          danoTotal, danoPiloto, par] at hpref
        omega
      · rfl
  · intro n T d cRev hn hT hd hlo hhi
    obtain ⟨h1, h2, h3⟩ := split_nT n T d hn hT
    have hpos0 : 0 < (n - 1) * d := Nat.mul_pos (by omega) hd
    have hlt0 : (n - 1) * d < n * T * d := by omega
    have hlt1 : d + cRev < n * T * d := by omega
    refine ⟨?_, ⟨.inr (.inr rfl), ?_⟩, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl, hle, hne⟩
      · have := noPeor_dos''.mp hle
        simp only [perdidaMantener, perdidaPiloto, danoTotal, par] at this; omega
      · have := noPeor_dos''.mp hle
        simp only [perdidaErradicar, perdidaPiloto, danoTotal, danoPiloto, par] at this; omega
      · exact hne hle
    · rintro y (rfl | rfl | rfl) hpref
      · simp only [menorMaximo, mayor_dos'', perdidaMantener, perdidaPiloto,
          danoTotal, danoPiloto, par] at hpref
        omega
      · simp only [menorMaximo, mayor_dos'', perdidaErradicar, perdidaPiloto,
          danoTotal, danoPiloto, par] at hpref
        omega
      · rfl
    · rintro w ⟨i, hi⟩ ⟨-, hbest⟩
      have hM := hbest _ (.inl rfl)
      have hE := hbest _ (.inr (.inl rfl))
      simp only [ponderado, suma_dos'', perdidaMantener, perdidaErradicar, perdidaPiloto,
        danoTotal, danoPiloto, par] at hM hE
      have hM' : w 1 * (d + cRev) ≤ w 0 * (n * T * d - (n - 1) * d) := by
        rw [Nat.mul_sub_left_distrib]
        have : w 0 * ((n - 1) * d) ≤ w 0 * (n * T * d) :=
          Nat.mul_le_mul_left (w 0) (Nat.le_of_lt hlt0)
        omega
      have hE' : w 0 * ((n - 1) * d) ≤ w 1 * (n * T * d - (d + cRev)) := by
        rw [Nat.mul_sub_left_distrib]
        have : w 1 * (d + cRev) ≤ w 1 * (n * T * d) :=
          Nat.mul_le_mul_left (w 1) (Nat.le_of_lt hlt1)
        omega
      have hw0 : 0 < w 0 := Nat.pos_of_ne_zero fun hw0z => by
        have hw1p : 0 < w 1 := by match i with | 0 => omega | 1 => exact hi
        rw [hw0z, Nat.zero_mul] at hM'
        have : 0 < w 1 * (d + cRev) := Nat.mul_pos hw1p (by omega)
        omega
      have hw1 : 0 < w 1 := Nat.pos_of_ne_zero fun hw1z => by
        rw [hw1z, Nat.zero_mul] at hE'
        have : 0 < w 0 * ((n - 1) * d) := Nat.mul_pos hw0 hpos0
        omega
      have hltA : n * T * d - (n - 1) * d < d + cRev := by omega
      have hltB : n * T * d - (d + cRev) < (n - 1) * d := by omega
      have hmulL : w 1 * (d + cRev) * (w 0 * ((n - 1) * d)) ≤
          w 0 * (n * T * d - (n - 1) * d) * (w 1 * (n * T * d - (d + cRev))) :=
        Nat.mul_le_mul hM' hE'
      have hmulStrict : (n * T * d - (n - 1) * d) * (n * T * d - (d + cRev)) <
          (d + cRev) * ((n - 1) * d) :=
        Nat.mul_lt_mul_of_lt_of_lt hltA hltB
      have hmulPos : w 0 * w 1 * ((n * T * d - (n - 1) * d) * (n * T * d - (d + cRev))) <
          w 0 * w 1 * ((d + cRev) * ((n - 1) * d)) :=
        Nat.mul_lt_mul_of_pos_left hmulStrict (Nat.mul_pos hw0 hw1)
      have hreL : w 1 * (d + cRev) * (w 0 * ((n - 1) * d)) =
          w 0 * w 1 * ((d + cRev) * ((n - 1) * d)) := by
        calc w 1 * (d + cRev) * (w 0 * ((n - 1) * d))
            = w 1 * ((d + cRev) * (w 0 * ((n - 1) * d))) := Nat.mul_assoc ..
          _ = w 1 * (w 0 * ((d + cRev) * ((n - 1) * d))) := by rw [Nat.mul_left_comm (d + cRev)]
          _ = w 1 * w 0 * ((d + cRev) * ((n - 1) * d)) := (Nat.mul_assoc ..).symm
          _ = w 0 * w 1 * ((d + cRev) * ((n - 1) * d)) := by rw [Nat.mul_comm (w 1) (w 0)]
      have hreR : w 0 * (n * T * d - (n - 1) * d) * (w 1 * (n * T * d - (d + cRev))) =
          w 0 * w 1 * ((n * T * d - (n - 1) * d) * (n * T * d - (d + cRev))) := by
        calc w 0 * (n * T * d - (n - 1) * d) * (w 1 * (n * T * d - (d + cRev)))
            = w 0 * ((n * T * d - (n - 1) * d) * (w 1 * (n * T * d - (d + cRev)))) :=
                Nat.mul_assoc ..
          _ = w 0 * (w 1 * ((n * T * d - (n - 1) * d) * (n * T * d - (d + cRev)))) := by
                rw [Nat.mul_left_comm (n * T * d - (n - 1) * d)]
          _ = w 0 * w 1 * ((n * T * d - (n - 1) * d) * (n * T * d - (d + cRev))) :=
                (Nat.mul_assoc ..).symm
      rw [hreL, hreR] at hmulL
      omega
  · intro n T d cRev hn hT hd hc
    obtain ⟨_, _, h3⟩ := split_nT n T d hn hT
    have hpos0 : 0 < (n - 1) * d := Nat.mul_pos (by omega) hd
    refine ⟨perdidaErradicar n T d, .inr (.inl rfl), ?_, ?_⟩
    · rw [noPeor_dos'']
      simp only [perdidaErradicar, perdidaPiloto, danoTotal, danoPiloto, par]
      omega
    · intro h
      have := noPeor_dos''.mp h
      simp only [perdidaErradicar, perdidaPiloto, danoTotal, danoPiloto, par] at this
      omega
  · intro n T dCon dSin cRev
    simp only [mayor_dos'', perdidaPiloto, perdidaMantener, perdidaErradicar,
      danoTotal, danoPiloto, par]
    omega

end Estudio64
