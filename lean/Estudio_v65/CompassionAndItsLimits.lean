import Estudio_v36.Limites
import Estudio_v41.Esferas
import Estudio_v51.SegundaOportunidadYFrontera
import Estudio_v53.CuidadoSinSumarPersonas
import Estudio_v58.GapAndNeededPower
import Estudio_v62.RivalDefinitions

/-!
# Study v0.65 · Compassion: what it adds beyond justice, and where it fails without limits

Tests whether compassion is a desirable value in an open society—where it covers gaps that
justice alone leaves open, and where unguarded or unbounded compassion fails:

1. **Closing the gap left by justice alone (`v0.62`, `v0.58`).** Case 13a of `v0.62` showed
   that a society can satisfy all four points of justice (`Estudio62.Justa false`) and still
   leave an adult who cannot use opportunities with zero well-being. A voluntary transfer
   within the helper's surplus keeps the society strictly just with zero compulsory threshold,
   lifts the helpless person above zero, and strictly improves the worst-off (`prefLeximin`).
   In `Estudio58`, voluntary compassionate restraint also reduces the compulsory power needed
   unit for unit (`poderNecesario cs - d`), down to zero once `poderNecesario cs ≤ d`.
2. **Four countermodels to compassion without justice (`v0.36`, `v0.39`, `v0.41`, `v0.51`).**
   - Under «ought implies can», involuntary emotion cannot be mandated—only practical action—
     and a compassionless morality remains logically coherent.
   - Clashing compassionate paternalists cannot both hold authority to impose «their own good».
   - Selective pity violates anonymity and turns into nepotism in public office.
   - Blind forgiveness erases accountability (`¬ CumpleRespaldoJusto`), whereas compassionate
     repair protecting the culprit's vital minimum avoids ruin AND recovers strictly more for
     the victim (`ing < T * (ing - mVital)`).
3. **Exploitation trap vs. bounded self-respecting compassion (`v0.36`, `v0.53`).** Unconditional
   giving drains any finite reserve `R` to `0` in finite rounds (`R ≤ T * c`) and exposes a
   unilateral additive helper to complete exploitation (`0` against `3`). Protecting a vital
   floor `v` keeps the helper at or above `v` in every round `t` while still helping whenever
   `v + c ≤ R`, and non-additive care avoids total servitude (`1 > 0`) while stabilizing mutual
   cooperation.
4. **Symmetric ties.** When two strangers suffer equally (`(d, 0)` vs. `(0, d)`), impartial
   compassion—both additive and non-additive—ties completely, so impartial tie-breaking rules
   remain necessary.
-/

namespace Estudio65

open Estudio62 (Sociedad Justa par brunoNoPuede)
open Estudio53 (minBien maxBien prefLeximin)

/-- A society with no burdens (`impuestas = []`, `umbral = 0`), where Ana has two real options
    and Bruno cannot use opportunities, with well-being profile `b`. -/
def sociedadSinCargas (b : Bool → Nat) : Sociedad Bool where
  umbral := 0
  puedeUsar := id
  opciones := brunoNoPuede
  bien := b

/-- Case 13a generalized: Ana (`true`) has well-being `a`; Bruno (`false`) cannot use
    opportunities and is left at `0` with no compulsory threshold. -/
def sociedadDesamparada (a : Nat) : Sociedad Bool :=
  sociedadSinCargas (par a 0)

/-- Voluntary compassionate relief: Ana transfers `t` to Bruno with her own means, imposing no
    burden on anyone (`impuestas = []`, `umbral = 0`). -/
def sociedadCompasivaVoluntaria (a t : Nat) : Sociedad Bool :=
  sociedadSinCargas (par (a - t) t)

/-- Remaining reserve of a helper who gives `c` unconditionally for `T` rounds. -/
def reservaSinLimite (R c T : Nat) : Nat :=
  R - T * c

/-- Remaining reserve of a helper who gives `c` per round only while keeping at least their
    vital floor `v` (`v + c ≤ prev`). -/
def reservaConSuelo (R v c : Nat) : Nat → Nat
  | 0     => R
  | t + 1 =>
    let prev := reservaConSuelo R v c t
    if v + c ≤ prev then prev - c else prev

private theorem suelo_invariante (R v c : Nat) (h : v ≤ R) :
    ∀ t : Nat, v ≤ reservaConSuelo R v c t
  | 0     => h
  | t + 1 => by
    have ih := suelo_invariante R v c h t
    dsimp only [reservaConSuelo]
    split
    · omega
    · exact ih

private theorem justa_sinCargas (b : Bool → Nat) : Justa false (sociedadSinCargas b) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro xc hx; cases hx
  · intro xc hx; cases hx
  · intro d hd; cases hd
  · intro _ x _ hpu
    cases x
    · cases hpu
    · intro i
      by_cases hi : i = 0
      · exact ⟨1, by omega, 1, rfl, Nat.le_refl _⟩
      · exact ⟨0, Ne.symm hi, 1, rfl, Nat.le_refl _⟩
  · intro xc hx; cases hx

/-- (1) Voluntary compassion closes the solidarity gap left by justice alone without force,
        strictly improves the worst-off (`prefLeximin`), and lowers needed compulsory power
        unit for unit (`Estudio58`).
    (2) Four limits of compassion without justice: cannot be mandated as an involuntary feeling
        and is not logically deduced (`v0.36`); grants no paternalistic authority (`v0.36`);
        selective compassion breaks anonymity (`v0.36`) and becomes nepotism in public office
        (`v0.41`); blind forgiveness breaks accountability (`v0.39`) while compassionate repair
        with a vital floor protects subsistence AND recovers more for the victim (`v0.51`).
    (3) Unconditional giving drains any reserve `R` to `0` in finite time and leaves a
        unilateral additive carer exploited at `0` (`v0.36`), whereas keeping a vital floor
        preserves `v` in every round `t` while still helping in round 1, and non-additive care
        avoids total servitude (`v0.53`).
    (4) Under symmetric suffering `(d, 0)` vs. `(0, d)`, both additive and non-additive
        impartial compassion tie completely. -/
theorem compasion_y_sus_limites :
    (((∀ b : Bool → Nat, Justa false (sociedadSinCargas b)) ∧
      ∀ a t : Nat, 0 < t → t < a →
        Justa false (sociedadDesamparada a) ∧
        (sociedadDesamparada a).bien false = 0 ∧
        Justa false (sociedadCompasivaVoluntaria a t) ∧
        (sociedadCompasivaVoluntaria a t).umbral = 0 ∧
        0 < (sociedadCompasivaVoluntaria a t).bien false ∧
        prefLeximin (sociedadCompasivaVoluntaria a t).bien (sociedadDesamparada a).bien) ∧
      (∀ (d : Nat) (cs : List Estudio58.Caso),
        Estudio58.poderNecesario (cs.map (Estudio58.reforzar d)) =
          Estudio58.poderNecesario cs - d ∧
        (Estudio58.poderNecesario cs ≤ d →
          Estudio58.poderNecesario (cs.map (Estudio58.reforzar d)) = 0))) ∧
    (((∀ debe, Estudio34.DeberImplicaPoder Estudio36.cumpleAfecto debe → ¬ debe () .sentir) ∧
        Estudio33.Coherente (@Estudio34.moralVacia Unit Estudio36.ActoAmor)
          Estudio36.ActoAmor.contrario ∧
        ¬ (@Estudio34.moralVacia Unit Estudio36.ActoAmor) () .actuar) ∧
      (¬ ∃ debe, Estudio33.DaAutoridad Estudio36.tituloPaternalista debe ∧
        Estudio33.Coherente debe (!·)) ∧
      (Estudio36.prefierePor (Estudio36.valSelectivo true)
          (Estudio36.perfil 2 0) (Estudio36.perfil 1 4) ∧
        ∀ mC mA : Nat, mC < mA →
          Estudio41.HayNepotismo ⟨.comun, mC, mA, true⟩ ∧
          ¬ Estudio41.RespetaEsfera ⟨.comun, mC, mA, true⟩) ∧
      ((∀ dano recursos : Nat, recursos < dano →
          ¬ Estudio39.CumpleRespaldoJusto dano recursos
            (Estudio39.fondoConPerdon dano recursos)) ∧
        (∀ D ing mVital T : Nat,
          0 < mVital → mVital < ing → ing < D → ing < T * (ing - mVital) →
          Estudio51.recobroAsfixiante D ing <
            Estudio51.recobroConSueloVital D ing mVital T))) ∧
    (((∀ R c T : Nat, 0 < c → R ≤ T * c →
          reservaSinLimite R c T = 0 ∧ reservaSinLimite R c R = 0) ∧
        Estudio35.Equilibrio Estudio36.prefCuidadoUnilateral (false, true) ∧
        Estudio35.valorEntrometido true (false, true) = 0) ∧
      ((∀ R v c : Nat, v ≤ R → ∀ t : Nat, v ≤ reservaConSuelo R v c t) ∧
        (∀ R v c : Nat, 0 < c → v + c ≤ R →
          reservaConSuelo R v c 1 = R - c ∧ reservaConSuelo R v c 1 < R) ∧
        Estudio35.Equilibrio Estudio53.prefCuidadoNoAditivoUnilateral (true, true) ∧
        0 < Estudio35.valorEntrometido true (true, true))) ∧
    (∀ d : Nat, 0 < d →
      Estudio36.valUniversal (Estudio36.perfil d 0) =
        Estudio36.valUniversal (Estudio36.perfil 0 d) ∧
      ¬ prefLeximin (Estudio36.perfil d 0) (Estudio36.perfil 0 d) ∧
      ¬ prefLeximin (Estudio36.perfil 0 d) (Estudio36.perfil d 0)) := by
  refine ⟨⟨⟨justa_sinCargas, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro a t ht hta
    refine ⟨justa_sinCargas _, rfl, justa_sinCargas _, rfl, ht, ?_⟩
    left
    simp [minBien, sociedadCompasivaVoluntaria, sociedadDesamparada, sociedadSinCargas, par]
    omega
  · intro d cs
    have hsub := Estudio58.hueco_y_poder_necesario.2.2.1 d cs
    exact ⟨hsub, fun hle => by rw [hsub]; exact Nat.sub_eq_zero_of_le hle⟩
  · exact ⟨Estudio36.limites_del_amor.2.2.1.1,
           Estudio36.limites_del_amor.2.2.2.1,
           Estudio36.limites_del_amor.2.2.2.2.2⟩
  · exact Estudio36.limites_del_amor.1.2
  · exact ⟨Estudio36.selectivo_y_universal.1.1,
           Estudio41.esfera_privada_y_nepotismo.2.1⟩
  · intro dano recursos hlt
    exact (Estudio39.respaldo_sin_perdon.2.1 dano recursos hlt).2.2
  · intro D ing mVital T hm hmi hiD hiT
    exact (Estudio51.segunda_oportunidad_y_frontera.1 D ing mVital T hm hmi hiD hiT).1
  · intro R c T hc hRTc
    have hRRc : R ≤ R * c := by
      calc R = R * 1 := (Nat.mul_one R).symm
        _ ≤ R * c := Nat.mul_le_mul_left R hc
    exact ⟨Nat.sub_eq_zero_of_le hRTc, Nat.sub_eq_zero_of_le hRRc⟩
  · exact Estudio36.alcance_del_cuidado.2.1.1
  · exact Estudio36.alcance_del_cuidado.2.1.2.2.2
  · exact suelo_invariante
  · intro R v c hc hvc
    have h1 : reservaConSuelo R v c 1 = R - c := by
      simp [reservaConSuelo, hvc]
    exact ⟨h1, by omega⟩
  · exact Estudio53.cuidado_sin_sumar_personas.2.2.2.1
  · decide
  · intro d _
    refine ⟨?_, ?_, ?_⟩
    · simp [Estudio36.valUniversal, Estudio36.perfil]
    · simp [prefLeximin, minBien, maxBien, Estudio36.perfil]
    · simp [prefLeximin, minBien, maxBien, Estudio36.perfil]

end Estudio65
