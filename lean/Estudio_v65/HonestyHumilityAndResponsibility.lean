import Estudio_v20.Mentira
import Estudio_v21.Revision
import Estudio_v38.Previsibilidad
import Estudio_v39.Respaldo
import Estudio_v43.Interdependencia
import Estudio_v59.SourcesThatForceNobody

/-!
# Study v0.65 · Honesty, humility before error, and responsibility — with their limits

Examines three core virtues of everyday and public life—each with what it achieves and a concrete
countermodel showing where its blind or unbounded form fails:

1. **Honesty (`v0.20`, `v0.59`).**
   - Telling the full truth to a decision-maker never leaves them worse off than a lie, while
     lying decides in their place (`Estudio20`).
   - In `Estudio59`, `topeConciencia L H c = n * L + countTrue c * (H - L)`: every additional
     honest citizen who reveals truthfully rather than free-riding raises the non-coercive
     funding ceiling by exactly `H - L` (`0 < H - L`), widening what a society can fund without
     forcing anyone.
   - *Countermodel to blind truth-telling (rigorism):* telling the truth to an aggressor leads
     to the victim being harmed (`-10`), whereas misleading the aggressor avoids the harm (`0`).
2. **Humility before error (`v0.21` + dynamic revision).**
   - Over `T` periods with an initial belief that may be wrong (error loss `dErr` per period)
     or right (with `kFalsas` noisy false challenges), evidence-guided humility (revising upon
     verified failure, ignoring unverified noise) strictly beats **dogmatism** (never revising,
     losing `T * dErr`) whenever `1 < T` and `cRev < (T - 1) * dErr`, and strictly beats
     **credulity** (revising on every challenge, losing `kFalsas * cRev` when right) whenever
     `0 < kFalsas` and `0 < cRev`—dominating both across the two worlds.
   - *Countermodel to unguided revision (`Estudio21`):* without telling an isolated error apart
     from a common error, neither «always switch» nor «never switch» wins in every case.
3. **Responsibility (`v0.38`, `v0.39`, `v0.43`).**
   - In a shared resource with tight sustainable capacity `n * q = u` (`1 ≤ u`), voluntary
     adherence keeps the resource intact at zero policing cost (`colapsa u (n * q) = false`),
     while a single irresponsible extra unit (`+ 1`) collapses it for everyone.
   - Money alone never repairs moral harm without sincere acknowledgment of fault (`Estudio39`).
   - *Countermodel to unbounded blame (`Estudio38`):* no single scale combines control and
     unforeseeable luck, so blaming people for unforeseeable accidents breaks fairness.
-/

namespace Estudio65

open Estudio59 (topeConciencia sumaZ)

/-- Number of citizens who act honestly by conscience in a profile `c : Fin n → Bool`. -/
def cuantosHonestos : {n : Nat} → (Fin n → Bool) → Nat
  | 0,     _ => 0
  | _ + 1, c => (if c 0 then 1 else 0) + cuantosHonestos (fun i => c i.succ)

private theorem topeConciencia_exacto :
    ∀ {n : Nat} (L H : Int) (c : Fin n → Bool),
      topeConciencia L H c = (n : Int) * L + (cuantosHonestos c : Int) * (H - L)
  | 0,     _, _, _ => by simp [topeConciencia, sumaZ, cuantosHonestos]
  | n + 1, L, H, c => by
    have ih := topeConciencia_exacto L H (fun i => c i.succ)
    simp only [topeConciencia, sumaZ, cuantosHonestos] at ih ⊢
    rw [ih]
    cases hc : c 0 <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
    · rw [Int.natCast_succ, Int.add_mul]; omega
    · rw [Nat.add_comm 1, Int.natCast_succ, Int.natCast_succ, Int.add_mul, Int.add_mul]; omega

private theorem cuantosHonestos_lt :
    ∀ {n : Nat} (c0 c1 : Fin n → Bool),
      (∀ i, c0 i = true → c1 i = true) →
      (∃ j, c0 j = false ∧ c1 j = true) →
      cuantosHonestos c0 < cuantosHonestos c1
  | 0,     _,  _,  _,   ⟨j, _⟩ => j.elim0
  | n + 1, c0, c1, hle, ⟨j, hj0, hj1⟩ => by
    have hstep : ∀ {k : Nat} (a b : Fin k → Bool),
        (∀ i, a i = true → b i = true) → cuantosHonestos a ≤ cuantosHonestos b := by
      intro k
      induction k with
      | zero => intros; exact Nat.le_refl _
      | succ k ihk =>
        intro a b hab
        simp only [cuantosHonestos]
        have htail := ihk (fun i => a i.succ) (fun i => b i.succ) (fun i => hab i.succ)
        cases ha0 : a 0 <;> cases hb0 : b 0 <;> simp only [ha0, hb0, ↓reduceIte, Bool.false_eq_true]
        · omega
        · omega
        · exact absurd (hab 0 ha0) (by rw [hb0]; decide)
        · omega
    simp only [cuantosHonestos]
    refine Fin.cases ?_ ?_ j hj0 hj1
    · intro h0 h1
      have htail := hstep (fun i => c0 i.succ) (fun i => c1 i.succ) (fun i => hle i.succ)
      simp only [h0, h1, ↓reduceIte, Bool.false_eq_true]
      omega
    · intro j' hj0' hj1'
      have htail := cuantosHonestos_lt (fun i => c0 i.succ) (fun i => c1 i.succ)
        (fun i => hle i.succ) ⟨j', hj0', hj1'⟩
      cases hc0 : c0 0 <;> cases hc1 : c1 0 <;> simp only [hc0, hc1, ↓reduceIte, Bool.false_eq_true]
      · omega
      · omega
      · exact absurd (hle 0 hc0) (by rw [hc1]; decide)
      · omega

/-- Total loss of dogmatism (never revises even after verified failure). -/
def perdidaDogmatica (err : Bool) (T dErr : Nat) : Nat :=
  if err then T * dErr else 0

/-- Total loss of evidence-guided humility (revises once after verified failure in period 1,
    ignores unverified false alarms when right). -/
def perdidaHumilde (err : Bool) (dErr cRev : Nat) : Nat :=
  if err then dErr + cRev else 0

/-- Total loss of credulity (revises on every challenge, paying `kFalsas * cRev` when right). -/
def perdidaCredula (err : Bool) (dErr cRev kFalsas : Nat) : Nat :=
  if err then dErr + cRev else kFalsas * cRev

/-- (1) Honesty: telling the full truth never worsens a decision-maker's choice while lying
        decides for them (`Estudio20`); each additional honest contributor raises the
        non-coercive ceiling `topeConciencia` by `H - L` (`Estudio59`); and telling the truth
        to an aggressor is a countermodel to blind rigorism (`Estudio20`).
    (2) Humility before error: evidence-guided humility strictly dominates dogmatism across
        both worlds whenever `1 < T` and `cRev < (T - 1) * dErr`, and strictly dominates
        credulity whenever `0 < kFalsas` and `0 < cRev`; without an evidence filter separating
        own from common error, neither «always switch» nor «never switch» always wins (`Estudio21`).
    (3) Responsibility: keeping a tight shared quota (`n * q = u`) prevents collapse at zero
        policing cost while a single irresponsible extra unit collapses it (`Estudio43`);
        money without acknowledgment never repairs moral harm (`Estudio39`); and no single
        measure combines control and unforeseeable luck (`Estudio38`). -/
theorem honestidad_humildad_y_responsabilidad :
    ((∀ (fin : Int → Int) (a b : Int), fin b < fin a →
        ∀ (reales : List Int) (t : Int), t ∈ reales →
          (∀ x, Estudio20.Elige fin (Estudio20.mentira a b t reales) x → x.2 = t) ∧
          (∀ x, Estudio20.Elige fin (Estudio20.verdad (Estudio20.mentira a b t reales)) x →
            fin t ≤ fin x.2)) ∧
      (∀ {n : Nat} (L H : Int) (c : Fin n → Bool),
        topeConciencia L H c = (n : Int) * L + (cuantosHonestos c : Int) * (H - L)) ∧
      (∀ {n : Nat} (L H : Int) (c0 c1 : Fin n → Bool), L < H →
        (∀ i, c0 i = true → c1 i = true) → (∃ j, c0 j = false ∧ c1 j = true) →
        topeConciencia L H c0 < topeConciencia L H c1) ∧
      ((∀ x ∈ Estudio20.verdad Estudio20.conMentira,
          Estudio20.Elige Estudio20.quiereDanar (Estudio20.verdad Estudio20.conMentira) x →
            x.2 = -10) ∧
        (∀ x ∈ Estudio20.conMentira,
          Estudio20.Elige Estudio20.quiereDanar Estudio20.conMentira x → x.2 = 0))) ∧
    ((∀ T dErr cRev kFalsas : Nat,
        1 < T → cRev < (T - 1) * dErr → 0 < kFalsas → 0 < cRev →
        (perdidaHumilde true dErr cRev < perdidaDogmatica true T dErr ∧
          perdidaHumilde false dErr cRev = perdidaDogmatica false T dErr) ∧
        (perdidaHumilde true dErr cRev = perdidaCredula true dErr cRev kFalsas ∧
          perdidaHumilde false dErr cRev < perdidaCredula false dErr cRev kFalsas)) ∧
      ((∀ x ∈ Estudio21.errorPropio,
          Estudio20.Elige Estudio20.quiereBien Estudio21.errorPropio x → x.2 = 8) ∧
        (∀ x ∈ Estudio21.errorComun,
          Estudio20.Elige Estudio20.quiereBien Estudio21.errorComun x → x.2 = 3))) ∧
    ((∀ u n q : Nat, 1 ≤ u → n * q = u →
        Estudio43.colapsa u (n * q) = false ∧
        Estudio43.colapsa u (n * q + 1) = true) ∧
      (∀ (d : Estudio38.Dano) (pago : Nat), ¬ Estudio38.reparadoMoral d.moral ⟨pago, false⟩) ∧
      (¬ ∃ j, Estudio38.DependeDeControl j ∧ Estudio38.MideDanoEfectivo j)) := by
  refine ⟨⟨?_, fun L H c => topeConciencia_exacto L H c, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro fin a b h reales t ht
    have hm := Estudio20.la_mentira_decide_por_el_otro fin a b h reales t ht
    exact ⟨hm.2.1, hm.2.2⟩
  · intro n L H c0 c1 hLH hle hex
    rw [topeConciencia_exacto L H c0, topeConciencia_exacto L H c1]
    have hlt : cuantosHonestos c0 < cuantosHonestos c1 := cuantosHonestos_lt c0 c1 hle hex
    have hltZ : (cuantosHonestos c0 : Int) < (cuantosHonestos c1 : Int) := Int.ofNat_lt.mpr hlt
    have hmul : (cuantosHonestos c0 : Int) * (H - L) < (cuantosHonestos c1 : Int) * (H - L) :=
      Int.mul_lt_mul_of_pos_right hltZ (by omega)
    omega
  · exact ⟨Estudio20.la_verdad_al_agresor.1, Estudio20.la_verdad_al_agresor.2.1⟩
  · intro T dErr cRev kFalsas hT hcrev hk hc
    have hsplit : dErr + (T - 1) * dErr = T * dErr := by
      have : 1 + (T - 1) = T := by omega
      calc dErr + (T - 1) * dErr = 1 * dErr + (T - 1) * dErr := by rw [Nat.one_mul]
        _ = (1 + (T - 1)) * dErr := (Nat.add_mul ..).symm
        _ = T * dErr := by rw [this]
    have hpos : 0 < kFalsas * cRev := Nat.mul_pos hk hc
    exact ⟨⟨by simp [perdidaHumilde, perdidaDogmatica]; omega, rfl⟩,
           ⟨rfl, by simp [perdidaHumilde, perdidaCredula]; exact hpos⟩⟩
  · exact ⟨Estudio21.ni_cambiar_ni_mantener_ganan_siempre.1.2.2,
           Estudio21.ni_cambiar_ni_mantener_ganan_siempre.2.2.2⟩
  · intro u n q _ hnq
    refine ⟨?_, ?_⟩
    · simp [Estudio43.colapsa, hnq]
    · simp [Estudio43.colapsa, hnq]
  · exact Estudio39.respaldo_sin_perdon.2.2.2
  · exact Estudio38.culpa_y_reparacion.1

end Estudio65
