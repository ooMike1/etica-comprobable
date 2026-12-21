import Estudio_v18.Precaucion
import Estudio_v59.ValuesAndFrontier

/-!
# Study v0.64 · Defaults under two-sided risk

When what can be seen does not rule out either of two worlds (`Estudio18.NoRefuta`), an action
that is taken «by default» faces two possible losses: what it loses in world 0 (where it is
unnecessary) and what it loses in world 1 (where it is needed).

1. **One-sided vs. two-sided risk.** Every value that counts both worlds accepts `a` over `b`
   if and only if `a` loses no more than `b` in either world. Whenever each option loses
   strictly less in one open world (`b 0 < a 0 ∧ a 1 < b 1`), neither is ruled out: putting
   world 0 first picks `b`, putting world 1 first picks `a`, and weighted sums switch at
   `p0 * (a 0 - b 0) ≤ p1 * (b 1 - a 1)`.
2. **Why `v0.18` had a single default.** Precaution against harming a possibly sentient being
   is best for every value when acting cautiously costs nothing in the non-sentient world
   (`c = 0`). As soon as caution carries a positive cost `0 < c`, risk is two-sided and
   universal dominance disappears.
3. **Prudence rules themselves disagree.** Even on a single shared scale of loss, minimizing
   the worst outcome (`Estudio59.menorMaximo`) and minimizing the largest avoidable mistake
   (minimax regret) can select opposite defaults on the same two-sided table.
-/

namespace Estudio64

open Estudio18 (NoRefuta)
open Estudio59 (Perdidas NoPeor Valor CuentaTodo Mejor UnicoMejor Descartada
  prioridad ponderado menorMaximo mayor par suma)

/-- Avoidable mistake (regret) of choosing `x` instead of `y` in each of the two worlds. -/
def arrepentimiento (x y : Perdidas 2) : Perdidas 2 :=
  fun i => x i - y i

/-- Largest avoidable mistake across the two worlds. -/
def peorArrepentimiento (x y : Perdidas 2) : Nat :=
  mayor (arrepentimiento x y)

/-- The two candidate defaults as an option set. -/
def parOpciones (a b : Perdidas 2) (z : Perdidas 2) : Prop :=
  z = a ∨ z = b

private theorem noPeor_dos {x y : Perdidas 2} : NoPeor x y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => match i with | 0 => h0 | 1 => h1⟩

private theorem mayor_dos (x : Perdidas 2) : mayor x = max (x 0) (x 1) := by
  simp [mayor]

private theorem suma_dos (x : Perdidas 2) : suma x = x 0 + x 1 := by
  simp [suma]

/-- (1) Every value that counts both worlds prefers `a` to `b` if and only if `a` is no worse
        than `b` in either world.
    (2) Under genuine two-sided risk (`b 0 < a 0 ∧ a 1 < b 1`): neither option is ruled out;
        putting world 0 first makes `b` the unique best default; putting world 1 first makes
        `a` the unique best default; positive weights `(p0, p1)` prefer `a` to `b` if and only
        if `p0 * (a 0 - b 0) ≤ p1 * (b 1 - a 1)`; and there exist positive weights strictly
        choosing `a` and positive weights strictly choosing `b`.
    (3) Connection to `Estudio18.Precaucion`: if two worlds are indistinguishable by what is
        seen (`obs w0 = obs w1`), both are unrefuted (`NoRefuta`). When caution costs `0` in
        the safe world and saves `d > 0` in the risky world, every value that counts both
        worlds chooses caution as unique best; when caution carries any cost `c > 0`, neither
        option is best for every value, and weighted rules pick caution iff `p0 * c ≤ p1 * d`.
    (4) Under two-sided risk, minimax regret compares the two avoidable mistakes
        (`a 0 - b 0 ≤ b 1 - a 1`), while minimax loss compares `max (a 0) (a 1)` with
        `max (b 0) (b 1)`. There is a two-sided table where minimax loss strictly chooses `a`
        and minimax regret strictly chooses `b`. -/
theorem precaucion_en_dos_sentidos :
    (∀ a b : Perdidas 2,
      (∀ v, CuentaTodo v → v.prefiere a b) ↔ a 0 ≤ b 0 ∧ a 1 ≤ b 1) ∧
    (∀ a b : Perdidas 2, b 0 < a 0 → a 1 < b 1 →
      ¬ Descartada (parOpciones a b) a ∧
      ¬ Descartada (parOpciones a b) b ∧
      UnicoMejor (prioridad [0, 1]) (parOpciones a b) b ∧
      UnicoMejor (prioridad [1, 0]) (parOpciones a b) a ∧
      (∀ p0 p1 : Nat,
        (ponderado (par p0 p1)).prefiere a b ↔ p0 * (a 0 - b 0) ≤ p1 * (b 1 - a 1)) ∧
      (∃ p0 p1 : Nat, 0 < p0 ∧ 0 < p1 ∧
        (ponderado (par p0 p1)).prefiere a b ∧ ¬ (ponderado (par p0 p1)).prefiere b a) ∧
      (∃ p0 p1 : Nat, 0 < p0 ∧ 0 < p1 ∧
        (ponderado (par p0 p1)).prefiere b a ∧ ¬ (ponderado (par p0 p1)).prefiere a b)) ∧
    ((∀ {W O : Type} (obs : W → O) (siente : W → Prop) (w0 w1 : W),
        obs w0 = obs w1 → ¬ siente w0 → siente w1 →
        NoRefuta obs (fun w => ¬ siente w) w0 ∧ NoRefuta obs siente w0) ∧
      (∀ d : Nat, 0 < d →
        ∀ v, CuentaTodo v → UnicoMejor v (parOpciones (par 0 0) (par 0 d)) (par 0 0)) ∧
      (∀ c d : Nat, 0 < c → 0 < d →
        (¬ ∀ v, CuentaTodo v → Mejor v (parOpciones (par c 0) (par 0 d)) (par c 0)) ∧
        (¬ ∀ v, CuentaTodo v → Mejor v (parOpciones (par c 0) (par 0 d)) (par 0 d)) ∧
        (∀ p0 p1 : Nat,
          (ponderado (par p0 p1)).prefiere (par c 0) (par 0 d) ↔ p0 * c ≤ p1 * d))) ∧
    ((∀ a b : Perdidas 2, b 0 < a 0 → a 1 < b 1 →
        (peorArrepentimiento a b ≤ peorArrepentimiento b a ↔ a 0 - b 0 ≤ b 1 - a 1)) ∧
      (∃ a b : Perdidas 2, b 0 < a 0 ∧ a 1 < b 1 ∧
        mayor a < mayor b ∧ peorArrepentimiento b a < peorArrepentimiento a b)) := by
  have hdom : ∀ a b : Perdidas 2,
      (∀ v, CuentaTodo v → v.prefiere a b) ↔ a 0 ≤ b 0 ∧ a 1 ≤ b 1 := by
    intro a b
    have h2 := Estudio59.valores_y_frontera.2.1 (parOpciones a b) a (.inl rfl)
    constructor
    · intro h
      have hM : ∀ v, CuentaTodo v → Mejor v (parOpciones a b) a := fun v hv =>
        ⟨.inl rfl, fun y hy => by
          rcases hy with rfl | rfl
          · exact v.respeta _ _ (fun _ => Nat.le_refl _)
          · exact h v hv⟩
      exact noPeor_dos.mp (h2.mp hM b (.inr rfl))
    · intro ⟨h0, h1⟩ v _
      exact v.respeta _ _ (noPeor_dos.mpr ⟨h0, h1⟩)
  refine ⟨hdom, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b h0 h1
    have hndA : ¬ Descartada (parOpciones a b) a := by
      rintro ⟨y, rfl | rfl, hle, hne⟩
      · exact hne hle
      · have := noPeor_dos.mp hle; omega
    have hndB : ¬ Descartada (parOpciones a b) b := by
      rintro ⟨y, rfl | rfl, hle, hne⟩
      · have := noPeor_dos.mp hle; omega
      · exact hne hle
    have hpri0 : UnicoMejor (prioridad [0, 1]) (parOpciones a b) b := by
      refine ⟨.inr rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · simp only [prioridad, Estudio59.antes] at hpref; omega
      · rfl
    have hpri1 : UnicoMejor (prioridad [1, 0]) (parOpciones a b) a := by
      refine ⟨.inl rfl, fun y hy hpref => ?_⟩
      rcases hy with rfl | rfl
      · rfl
      · simp only [prioridad, Estudio59.antes] at hpref; omega
    have hpond : ∀ p0 p1 : Nat,
        (ponderado (par p0 p1)).prefiere a b ↔ p0 * (a 0 - b 0) ≤ p1 * (b 1 - a 1) := by
      intro p0 p1
      show suma (fun i => par p0 p1 i * a i) ≤ suma (fun i => par p0 p1 i * b i) ↔ _
      rw [suma_dos, suma_dos]
      simp only [par, Nat.mul_sub_left_distrib]
      have ha : p0 * b 0 ≤ p0 * a 0 := Nat.mul_le_mul_left p0 (Nat.le_of_lt h0)
      have hb : p1 * a 1 ≤ p1 * b 1 := Nat.mul_le_mul_left p1 (Nat.le_of_lt h1)
      omega
    have hA : ∃ p0 p1 : Nat, 0 < p0 ∧ 0 < p1 ∧
        (ponderado (par p0 p1)).prefiere a b ∧ ¬ (ponderado (par p0 p1)).prefiere b a := by
      refine ⟨1, a 0 - b 0 + 1, by omega, by omega, ?_, ?_⟩
      · rw [hpond]
        have : 1 ≤ b 1 - a 1 := by omega
        have := Nat.mul_le_mul_left (a 0 - b 0 + 1) this
        omega
      · show ¬ (suma (fun i => par 1 (a 0 - b 0 + 1) i * b i) ≤
            suma (fun i => par 1 (a 0 - b 0 + 1) i * a i))
        rw [suma_dos, suma_dos]
        simp only [par]
        have : 1 ≤ b 1 - a 1 := by omega
        have hmul : (a 0 - b 0 + 1) * 1 ≤ (a 0 - b 0 + 1) * (b 1 - a 1) :=
          Nat.mul_le_mul_left _ this
        rw [Nat.mul_sub_left_distrib] at hmul
        have hb : (a 0 - b 0 + 1) * a 1 ≤ (a 0 - b 0 + 1) * b 1 :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt h1)
        omega
    have hB : ∃ p0 p1 : Nat, 0 < p0 ∧ 0 < p1 ∧
        (ponderado (par p0 p1)).prefiere b a ∧ ¬ (ponderado (par p0 p1)).prefiere a b := by
      refine ⟨b 1 - a 1 + 1, 1, by omega, by omega, ?_, ?_⟩
      · show suma (fun i => par (b 1 - a 1 + 1) 1 i * b i) ≤
            suma (fun i => par (b 1 - a 1 + 1) 1 i * a i)
        rw [suma_dos, suma_dos]
        simp only [par]
        have : 1 ≤ a 0 - b 0 := by omega
        have hmul : (b 1 - a 1 + 1) * 1 ≤ (b 1 - a 1 + 1) * (a 0 - b 0) :=
          Nat.mul_le_mul_left _ this
        rw [Nat.mul_sub_left_distrib] at hmul
        have ha : (b 1 - a 1 + 1) * b 0 ≤ (b 1 - a 1 + 1) * a 0 :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt h0)
        omega
      · rw [hpond]
        have : 1 ≤ a 0 - b 0 := by omega
        have := Nat.mul_le_mul_left (b 1 - a 1 + 1) this
        omega
    exact ⟨hndA, hndB, hpri0, hpri1, hpond, hA, hB⟩
  · intro W O obs siente w0 w1 heq hns hs
    exact ⟨⟨w0, rfl, hns⟩, ⟨w1, heq.symm, hs⟩⟩
  · intro d hd v hv
    refine ⟨.inl rfl, fun y hy hpref => ?_⟩
    rcases hy with rfl | rfl
    · rfl
    · exfalso
      exact hv (par 0 0) (par 0 d) (noPeor_dos.mpr ⟨by simp [par], by simp [par]⟩)
        (fun h => by have := noPeor_dos.mp h; simp [par] at this; omega) hpref
  · intro c d hc hd
    refine ⟨?_, ?_, ?_⟩
    · intro hall
      have h := (hdom (par c 0) (par 0 d)).mp fun v hv => (hall v hv).2 _ (.inr rfl)
      simp [par] at h; omega
    · intro hall
      have h := (hdom (par 0 d) (par c 0)).mp fun v hv => (hall v hv).2 _ (.inl rfl)
      simp [par] at h; omega
    · intro p0 p1
      show suma (fun i => par p0 p1 i * par c 0 i) ≤ suma (fun i => par p0 p1 i * par 0 d i) ↔ _
      rw [suma_dos, suma_dos]
      simp [par]
  · intro a b h0 h1
    simp only [peorArrepentimiento, arrepentimiento, mayor_dos]
    omega
  · refine ⟨par 3 6, par 0 7, by simp [par], by simp [par], ?_, ?_⟩
    · simp only [mayor_dos, par]; omega
    · simp only [peorArrepentimiento, arrepentimiento, mayor_dos, par]; omega

end Estudio64
