import Estudio_v58.GapAndNeededPower
import Estudio_v59.ValuesAndFrontier
import Estudio_v64.StartingPointAndReversal

/-!
# Study v0.64 · Applying the burden of proof to the State

Tests the claim: «until the necessity of a minimal State is proved, the default is to
eradicate the State». Two worlds remain open (`h0`, where voluntary means leave nobody
uncovered, and `h1`, where they leave `g > 0` uncovered), and the protective State forces
`f` people who harm nobody (`Estudio59.Hechos`).

1. **Below the non-coercive ceiling of `v0.59` (`f = 0`).** The protective State forces nobody
   in either world and covers the gap in `h1`. Under uncertainty, keeping it is the unique best
   default for *every* value that counts both losses—including «not forcing first».
2. **Above the ceiling (`0 < f`, `0 < g`): absolute priorities do not wait for proof.**
   - Whoever puts «not forcing» strictly first chooses the voluntary order not only under doubt,
     but *even after* a positive gap `g > 0` is proved.
   - Whoever puts «protecting everyone» strictly first chooses the protective State under doubt,
     and only switches if it is proved that voluntary means leave zero uncovered.
3. **Who actually waits for proof.** Only a value that weighs both losses against each other
   changes its choice between `h0` and `h1` (specifically when `wF * f ≤ wV * g`).
4. **Link to `Estudio58` and the starting point.** Two concrete societies of `Estudio58.Caso`
   realize `poderNecesario = 0` (`h0`) and `0 < poderNecesario` (`h1`), and for equal ongoing
   harms with positive transition costs, the same minimax-regret caution opposes creating
   compulsory power without proof and opposes abolishing an existing State all at once.
-/

namespace Estudio64

open Estudio58 (Caso poderNecesario descubiertos)
open Estudio59 (Perdidas Hechos Estado pierde CuentaTodo UnicoMejor Descartada
  prioridad ponderado par suma)

/-- The two losses that separate the voluntary order from the protective State:
    `(uncovered victims, people forced to pay)`. -/
def parEstado (h : Hechos) (e : Estado) : Perdidas 2 :=
  par (pierde h e 0) (pierde h e 1)

/-- Worst-case `(uncovered, forced)` across two open worlds `h0` and `h1`. -/
def peorAnteDuda (h0 h1 : Hechos) (e : Estado) : Perdidas 2 :=
  par (max (pierde h0 e 0) (pierde h1 e 0)) (max (pierde h0 e 1) (pierde h1 e 1))

/-- The two options in a known world `h`: voluntary order vs. protective State. -/
def dosEstados (h : Hechos) (z : Perdidas 2) : Prop :=
  z = parEstado h .voluntario ∨ z = parEstado h .protector

/-- The two options under uncertainty between `h0` and `h1`. -/
def dosEstadosDuda (h0 h1 : Hechos) (z : Perdidas 2) : Prop :=
  z = peorAnteDuda h0 h1 .voluntario ∨ z = peorAnteDuda h0 h1 .protector

/-- Concrete `Estudio58` society where voluntary restraint covers every case (`poderNecesario = 0`). -/
def sociedadSinHueco : List Caso := [⟨3, 2, 2, 0⟩]

/-- Concrete `Estudio58` society where a gap remains (`poderNecesario = 3`, `descubiertos 0 = 1`). -/
def sociedadConHueco : List Caso := [⟨5, 1, 1, 1⟩]

private theorem noPeor_dos''' {x y : Perdidas 2} : Estudio59.NoPeor x y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => match i with | 0 => h0 | 1 => h1⟩

private theorem suma_dos''' (x : Perdidas 2) : suma x = x 0 + x 1 := by
  simp [suma]

/-- (1) Below the non-coercive ceiling (`f = 0`, `0 < g`), the protective State ties the
        voluntary order in `h0`, strictly beats it in `h1`, and is the unique best default
        under uncertainty for *every* value that counts both losses.
    (2) Above the ceiling (`0 < f`, `0 < g`), under uncertainty neither option is ruled out:
        «not forcing first» (`prioridad [1, 0]`) chooses the voluntary order in `h0`, under
        doubt, *and* in `h1` (proof of a gap does not change it); «protection first»
        (`prioridad [0, 1]`) chooses the protective State under doubt and in `h1`, and chooses
        the voluntary order only when `h0` is proved.
    (3) A weighted value `ponderado (par wV wF)` with positive weights strictly prefers the
        voluntary order in `h0`, and switches to the protective State in `h1` if and only if
        `wF * f ≤ wV * g`.
    (4) Concrete `Estudio58` witnesses realize the two worlds (`poderNecesario = 0` vs. `> 0`),
        and under equal ongoing harms with positive transition costs, minimax regret selects
        not creating from `false` and not abolishing all at once from `true`. -/
theorem el_estado_ante_la_duda :
    (∀ h0 h1 : Hechos, h0.sinCubrir = 0 → 0 < h1.sinCubrir →
      h0.obligados = 0 → h1.obligados = 0 →
      parEstado h0 .protector = parEstado h0 .voluntario ∧
      ∀ v, CuentaTodo v →
        UnicoMejor v (dosEstadosDuda h0 h1) (peorAnteDuda h0 h1 .protector)) ∧
    (∀ h0 h1 : Hechos, h0.sinCubrir = 0 → 0 < h1.sinCubrir →
      0 < h0.obligados → h1.obligados = h0.obligados →
      ¬ Descartada (dosEstadosDuda h0 h1) (peorAnteDuda h0 h1 .voluntario) ∧
      ¬ Descartada (dosEstadosDuda h0 h1) (peorAnteDuda h0 h1 .protector) ∧
      UnicoMejor (prioridad [1, 0]) (dosEstadosDuda h0 h1) (peorAnteDuda h0 h1 .voluntario) ∧
      UnicoMejor (prioridad [1, 0]) (dosEstados h0) (parEstado h0 .voluntario) ∧
      UnicoMejor (prioridad [1, 0]) (dosEstados h1) (parEstado h1 .voluntario) ∧
      UnicoMejor (prioridad [0, 1]) (dosEstadosDuda h0 h1) (peorAnteDuda h0 h1 .protector) ∧
      UnicoMejor (prioridad [0, 1]) (dosEstados h1) (parEstado h1 .protector) ∧
      UnicoMejor (prioridad [0, 1]) (dosEstados h0) (parEstado h0 .voluntario)) ∧
    (∀ (h0 h1 : Hechos) (wV wF : Nat),
      h0.sinCubrir = 0 → 0 < h0.obligados → h1.obligados = h0.obligados →
      0 < wV → 0 < wF →
      ((ponderado (par wV wF)).prefiere (parEstado h0 .voluntario) (parEstado h0 .protector) ∧
        ¬ (ponderado (par wV wF)).prefiere (parEstado h0 .protector) (parEstado h0 .voluntario)) ∧
      ((ponderado (par wV wF)).prefiere (parEstado h1 .protector) (parEstado h1 .voluntario) ↔
        wF * h1.obligados ≤ wV * h1.sinCubrir)) ∧
    ((poderNecesario sociedadSinHueco = 0 ∧ descubiertos 0 sociedadSinHueco = 0 ∧
        0 < poderNecesario sociedadConHueco ∧ descubiertos 0 sociedadConHueco = 1) ∧
      ∀ e : Entorno, 1 ≤ e.T → e.dCon = e.dSin → 0 < e.cSubir → 0 < e.cBajar →
        peorArrepentimiento (costeSecuencial e false false) (costeSecuencial e false true) <
          peorArrepentimiento (costeSecuencial e false true) (costeSecuencial e false false) ∧
        peorArrepentimiento (costeSecuencial e true true) (costeSecuencial e true false) <
          peorArrepentimiento (costeSecuencial e true false) (costeSecuencial e true true)) := by
  refine ⟨?_, ?_, ?_, ⟨by decide, punto_de_partida_y_reversion.2.2.1⟩⟩
  · intro h0 h1 hs0 hs1 ho0 ho1
    constructor
    · funext i
      match i with
      | 0 | 1 => simp [parEstado, pierde, par, hs0, ho0]
    · intro v hv
      refine ⟨.inr rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · exfalso
        refine hv (peorAnteDuda h0 h1 .protector) (peorAnteDuda h0 h1 .voluntario) ?_ ?_ hpref
        · rw [noPeor_dos''']; simp [peorAnteDuda, pierde, par, hs0, ho0, ho1]
        · intro h
          have := noPeor_dos'''.mp h
          simp [peorAnteDuda, pierde, par, hs0, ho0, ho1] at this
          omega
      · rfl
  · intro h0 h1 hs0 hs1 ho0 hoeq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨y, rfl | rfl, hle, hne⟩
      · exact hne hle
      · have := noPeor_dos'''.mp hle
        simp [peorAnteDuda, pierde, par, hs0, hoeq] at this; omega
    · rintro ⟨y, rfl | rfl, hle, hne⟩
      · have := noPeor_dos'''.mp hle
        simp [peorAnteDuda, pierde, par, hs0, hoeq] at this; omega
      · exact hne hle
    · refine ⟨.inl rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · rfl
      · simp only [prioridad, Estudio59.antes, peorAnteDuda, pierde, par, hs0, hoeq] at hpref
        omega
    · refine ⟨.inl rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · rfl
      · simp only [prioridad, Estudio59.antes, parEstado, pierde, par, hs0] at hpref; omega
    · refine ⟨.inl rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · rfl
      · simp only [prioridad, Estudio59.antes, parEstado, pierde, par, hoeq] at hpref; omega
    · refine ⟨.inr rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · simp only [prioridad, Estudio59.antes, peorAnteDuda, pierde, par, hs0, hoeq] at hpref
        omega
      · rfl
    · refine ⟨.inr rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · simp only [prioridad, Estudio59.antes, parEstado, pierde, par] at hpref; omega
      · rfl
    · refine ⟨.inl rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · rfl
      · simp only [prioridad, Estudio59.antes, parEstado, pierde, par, hs0] at hpref; omega
  · intro h0 h1 wV wF hs0 ho0 hoeq hwV hwF
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show suma (fun i => par wV wF i * parEstado h0 .voluntario i) ≤
        suma (fun i => par wV wF i * parEstado h0 .protector i)
      rw [suma_dos''', suma_dos''']
      simp [parEstado, pierde, par, hs0]
    · show ¬ (suma (fun i => par wV wF i * parEstado h0 .protector i) ≤
        suma (fun i => par wV wF i * parEstado h0 .voluntario i))
      rw [suma_dos''', suma_dos''']
      simp only [parEstado, pierde, par, hs0, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      have : 0 < wF * h0.obligados := Nat.mul_pos hwF ho0
      omega
    · show suma (fun i => par wV wF i * parEstado h1 .protector i) ≤
        suma (fun i => par wV wF i * parEstado h1 .voluntario i) ↔ _
      rw [suma_dos''', suma_dos''']
      simp [parEstado, pierde, par]

end Estudio64
