import Estudio_v35.Tolerancia
import Estudio_v47.AsimetriaYComposibilidad
import Estudio_v59.ValuesAndFrontier
import Estudio_v64.StartingPointAndReversal
import Estudio_v64.ReversibleReductionPilot

/-!
# Study v0.65 · Prudence, tolerance, and the virtue band (deficiency vs. excess)

1. **Prudence between recklessness and paralysis (`v0.64`).** Under two-sided risk with low or
   moderate reversal cost (`cRev < (n * T - 1) * d`), a reversible pilot beats leaping blindly
   and never testing in worst-case loss; yet when an ongoing harm is predatory or waiting closes
   the exit (`cBajarTarde`), refusing to act loses strictly more avoidable mistake than acting.
2. **Tolerance between repression and surrendering to coercion (`v0.35`, `v0.47`).** Just one
   tolerant person dissolves Sen's clash of meddling spheres, while repressing peaceful liberties
   destroys open liberty in finite time (`L ≤ t * r`). Conversely, tolerating active coercion is
   not jointly realizable (`¬ Composible`) and also collapses open liberty in finite time
   (`L ≤ t * c`), whereas bounded defense (`c ≤ d`) keeps `L` intact.
3. **General theorem on virtues as a healthy band (`Aristotle, Nicomachean Ethics II.6` under
   separable vs. overlapping risks).** Model a disposition of intensity `x : Nat` facing
   deficiency loss `lo - x` below `lo` and excess loss `x - hi` above `hi`:
   - *Clean boundary (`lo ≤ hi`):* every `x ∈ [lo, hi]` achieves zero loss on both sides and is
     best for EVERY value counting both risks, while every deficiency (`x < lo`) and every excess
     (`hi < x`) is objectively ruled out (`Descartada`).
   - *Overlapping trade-off (`hi < lo`):* no intensity avoids both losses at once; an intensity
     `x` is undominated (and uniquely best for some value counting both risks) **if and only if**
     `hi ≤ x ∧ x ≤ lo`. Every deficiency below `hi` and excess above `lo` is ruled out for
     everyone, while strict priorities pick opposite ends (`hi` vs. `lo`), leaving the balance
     inside `[hi, lo]` as a genuine choice of value.
-/

namespace Estudio65

open Estudio59 (Perdidas NoPeor Valor CuentaTodo Mejor UnicoMejor Descartada prioridad par)

/-- Two-sided loss of a disposition of intensity `x`: deficiency loss below `lo`, excess loss
    above `hi`. -/
def perfilVirtud (lo hi x : Nat) : Perdidas 2 :=
  par (lo - x) (x - hi)

/-- Set of loss profiles reachable by varying intensity `x : Nat`. -/
def rangoVirtud (lo hi : Nat) (p : Perdidas 2) : Prop :=
  ∃ x : Nat, p = perfilVirtud lo hi x

private theorem noPeor_dos_v {x y : Perdidas 2} : NoPeor x y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => match i with | 0 => h0 | 1 => h1⟩

/-- (1) Prudence: under reversible two-sided uncertainty (`cRev < (n * T - 1) * d`), stepwise
        piloting beats both extremes in worst-case loss; yet under predatory ongoing harm or a
        closing window, waiting loses strictly more avoidable mistake than acting (`Estudio64`).
    (2) Tolerance: one tolerant agent resolves Sen's clash (`Estudio35`), while both unlimited
        toleration of coercion (`L ≤ t * c`) and repression of peaceful liberty (`L ≤ t * r`)
        collapse open liberty to `0`, and bounded defense (`c ≤ d`) keeps `L` intact (`Estudio47`).
    (3) General virtue-band theorem (separable vs. overlapping thresholds):
        - If `lo ≤ hi`, every `x ∈ [lo, hi]` achieves `(0, 0)` and is best for every value
          counting both risks, while every `x < lo` and `hi < x` is ruled out (`Descartada`).
        - If `hi < lo`, no intensity achieves `(0, 0)`; `perfilVirtud lo hi x` is not ruled out
          (and is uniquely best for some value counting both risks) if and only if
          `hi ≤ x ∧ x ≤ lo`; every `x < hi` and `lo < x` is ruled out; putting «avoid excess»
          first uniquely picks `hi`, and putting «avoid deficiency» first uniquely picks `lo`. -/
theorem prudencia_tolerancia_y_equilibrio :
    ((∀ n T d cRev : Nat, 2 ≤ n → 2 ≤ T → 0 < d → cRev < (n * T - 1) * d →
        Estudio59.mayor (Estudio64.perdidaPiloto n d d cRev) <
          Estudio59.mayor (Estudio64.perdidaMantener n T d) ∧
        Estudio59.mayor (Estudio64.perdidaPiloto n d d cRev) <
          Estudio59.mayor (Estudio64.perdidaErradicar n T d)) ∧
      (∀ e : Estudio64.Entorno, e.dCon + e.cBajar ≤ e.T * e.dCon →
        e.cBajar + min (e.T * e.dSin) (e.dSin + e.cSubir) < e.dCon →
        Estudio64.peorArrepentimiento (Estudio64.costeSecuencial e true false)
            (Estudio64.costeSecuencial e true true) <
          Estudio64.peorArrepentimiento (Estudio64.costeSecuencial e true true)
            (Estudio64.costeSecuencial e true false)) ∧
      (∃ e : Estudio64.Entorno, ∃ cBajarTarde : Nat,
        e.dCon = e.dSin ∧
        Estudio64.peorArrepentimiento (Estudio64.costeSecuencial e true false)
            (Estudio64.costeEsperarConCierre e cBajarTarde) <
          Estudio64.peorArrepentimiento (Estudio64.costeEsperarConCierre e cBajarTarde)
            (Estudio64.costeSecuencial e true false))) ∧
    ((∀ {A B : Type} (pref : Bool → (A × B) → (A × B) → Prop)
        (propioA : A → A → Prop) (a0 : A) (b0 : B),
        Estudio35.Tolerante Prod.fst propioA (pref true) →
        (∀ a, ¬ propioA a a0) → (∀ b, ¬ pref false (a0, b) (a0, b0)) →
        Estudio35.OptimoPareto pref (a0, b0) ∧ Estudio35.Equilibrio pref (a0, b0)) ∧
      (Estudio34.Composible Estudio47.cumpleTol Estudio47.normaLibertadIgual ∧
        ¬ Estudio34.Composible Estudio47.cumpleTol Estudio47.normaToleranciaIlimitada) ∧
      (∀ L c r d t : Nat, 0 < c → 0 < r → L ≤ t * c → L ≤ t * r → c ≤ d →
        Estudio47.libertadIlimitada L c t = 0 ∧
        Estudio47.libertadRepresiva L r t = 0 ∧
        Estudio47.libertadDefendida L c d t = L)) ∧
    ((∀ lo hi : Nat, lo ≤ hi →
        (∀ x : Nat, lo ≤ x → x ≤ hi →
          perfilVirtud lo hi x = par 0 0 ∧
          ∀ v, CuentaTodo v → Mejor v (rangoVirtud lo hi) (perfilVirtud lo hi x)) ∧
        (∀ x : Nat, x < lo ∨ hi < x →
          Descartada (rangoVirtud lo hi) (perfilVirtud lo hi x))) ∧
      (∀ lo hi : Nat, hi < lo →
        (∀ x : Nat, perfilVirtud lo hi x ≠ par 0 0) ∧
        (∀ x : Nat,
          (¬ Descartada (rangoVirtud lo hi) (perfilVirtud lo hi x) ↔ hi ≤ x ∧ x ≤ lo) ∧
          ((∃ v, CuentaTodo v ∧ UnicoMejor v (rangoVirtud lo hi) (perfilVirtud lo hi x)) ↔
            hi ≤ x ∧ x ≤ lo)) ∧
        UnicoMejor (prioridad [1, 0]) (rangoVirtud lo hi) (perfilVirtud lo hi hi) ∧
        UnicoMejor (prioridad [0, 1]) (rangoVirtud lo hi) (perfilVirtud lo hi lo))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n T d cRev hn hT hd hcRev
    have hsplit : (n - 1) * d < n * T * d := by
      have h1 : n - 1 < n := by omega
      have h2 : n ≤ n * T := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * T := Nat.mul_le_mul_left n (by omega)
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h1 h2) hd
    have h2 : d + cRev < n * T * d := by
      have h3 : 1 ≤ n * T := Nat.mul_pos (by omega) (by omega)
      have h4 : (n * T - 1) * d + d = n * T * d := by
        calc (n * T - 1) * d + d = (n * T - 1) * d + 1 * d := by rw [Nat.one_mul]
          _ = ((n * T - 1) + 1) * d := (Nat.add_mul ..).symm
          _ = n * T * d := by rw [Nat.sub_add_cancel h3]
      omega
    have hEq := (Estudio64.piloto_frente_a_extremos.2.2.2.2.1 n T d d cRev).mpr (by omega)
    exact hEq
  · intro e hle hpred
    exact (Estudio64.punto_de_partida_y_reversion.2.2.2.1 e hle).mpr hpred
  · obtain ⟨e, cT, _, heq, _, _, hlt⟩ := Estudio64.punto_de_partida_y_reversion.2.2.2.2.2
    exact ⟨e, cT, heq, hlt⟩
  · intro A B pref propioA a0 b0 htol ha hb
    have h := Estudio35.tolerancia_concilia.1 pref propioA a0 b0 htol ha hb
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · exact Estudio47.asimetria_y_supervivencia_tolerancia.1
  · intro L c r d t hc hr htc htr hcd
    exact ⟨(Estudio47.asimetria_y_supervivencia_tolerancia.2.2.1 L c t hc htc).1,
           (Estudio47.asimetria_y_supervivencia_tolerancia.2.2.2.2 L r t hr htr).1,
           Estudio47.asimetria_y_supervivencia_tolerancia.2.2.2.1 L c d t hcd⟩
  · intro lo hi hle
    refine ⟨?_, ?_⟩
    · intro x hlo hhi
      have hz : perfilVirtud lo hi x = par 0 0 := by
        funext i; match i with
        | 0 => simp [perfilVirtud, par]; omega
        | 1 => simp [perfilVirtud, par]; omega
      refine ⟨hz, ?_⟩
      rw [hz]
      exact (Estudio59.valores_y_frontera.2.1 (rangoVirtud lo hi) (par 0 0) ⟨x, hz.symm⟩).mpr
        fun y _ i => match i with | 0 => Nat.zero_le _ | 1 => Nat.zero_le _
    · intro x hlt
      refine ⟨perfilVirtud lo hi lo, ⟨lo, rfl⟩, ?_, ?_⟩
      · exact noPeor_dos_v.mpr ⟨by simp [perfilVirtud, par], by simp [perfilVirtud, par]; omega⟩
      · intro hback
        have ⟨h0, h1⟩ := noPeor_dos_v.mp hback
        simp only [perfilVirtud, par] at h0 h1
        omega
  · intro lo hi hlt
    have hnd : ∀ x : Nat,
        ¬ Descartada (rangoVirtud lo hi) (perfilVirtud lo hi x) ↔ hi ≤ x ∧ x ≤ lo := by
      intro x
      constructor
      · intro hnot
        constructor
        · exact Classical.byContradiction fun hxh => hnot <|
            ⟨perfilVirtud lo hi hi, ⟨hi, rfl⟩,
              noPeor_dos_v.mpr ⟨by simp [perfilVirtud, par]; omega,
                                by simp [perfilVirtud, par]⟩,
              fun hback => by
                have ⟨h0, _⟩ := noPeor_dos_v.mp hback
                simp only [perfilVirtud, par] at h0
                omega⟩
        · exact Classical.byContradiction fun hxl => hnot <|
            ⟨perfilVirtud lo hi lo, ⟨lo, rfl⟩,
              noPeor_dos_v.mpr ⟨by simp [perfilVirtud, par],
                                by simp [perfilVirtud, par]; omega⟩,
              fun hback => by
                have ⟨_, h1⟩ := noPeor_dos_v.mp hback
                simp only [perfilVirtud, par] at h1
                omega⟩
      · rintro ⟨hhi, hlo⟩ ⟨_, ⟨y, rfl⟩, hyx, hxy⟩
        have ⟨h0, h1⟩ := noPeor_dos_v.mp hyx
        simp only [perfilVirtud, par] at h0 h1
        apply hxy
        exact noPeor_dos_v.mpr ⟨by simp [perfilVirtud, par]; omega,
                                by simp [perfilVirtud, par]; omega⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x heq
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      simp only [perfilVirtud, par] at h0 h1
      omega
    · intro x
      have huv := Estudio59.valores_y_frontera.1.1 (rangoVirtud lo hi) (perfilVirtud lo hi x)
        ⟨x, rfl⟩
      exact ⟨hnd x, huv.trans (hnd x)⟩
    · refine ⟨⟨hi, rfl⟩, ?_⟩
      rintro _ ⟨y, rfl⟩ hpref
      simp only [prioridad, Estudio59.antes, perfilVirtud, par] at hpref
      funext i; match i with
      | 0 => simp [perfilVirtud, par]; omega
      | 1 => simp [perfilVirtud, par]; omega
    · refine ⟨⟨lo, rfl⟩, ?_⟩
      rintro _ ⟨y, rfl⟩ hpref
      simp only [prioridad, Estudio59.antes, perfilVirtud, par] at hpref
      funext i; match i with
      | 0 => simp [perfilVirtud, par]; omega
      | 1 => simp [perfilVirtud, par]; omega

end Estudio65
