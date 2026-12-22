import Estudio_v40.Contrapesos
import Estudio_v46.PresionSocialYLimites
import Estudio_v53.ControlConCosteCiudadano

/-!
# Study v0.65 · Civic courage: breaking dispersed-cost apathy and its limits

`Estudio_v53.ControlConCosteCiudadano` proved that when the total harm `D` of collusion between
public officials is spread across `N` citizens so that `D ≤ N * costeOrg`, purely self-interested
citizens never mobilize even with formal transparency and recall, leaving `(corrupto, corrupto)`
as a stable equilibrium. And `Estudio_v46` showed that speaking up fails whenever sanctions
carry any positive personal cost.

Here **civic courage** (`valentia`) is modeled as the personal cost or risk a citizen is willing
to bear to expose and resist a proven abuse:

1. **Closing the apathy trap (`Estudio53`).** Even when `D ≤ N * costeOrg` (so rational
   self-interest fails), if civic courage bridges the gap (`costeOrg < D / N + valentia`)
   alongside transparency and recall, `(honesto, honesto)` is restored as the unique Nash
   equilibrium.
2. **First-mover fear trap and courageous minorities.** When retaliation risk `rRep` is shared
   among `m` citizens who speak up together (`c + rRep / m`), ordinary citizens stay silent
   alone (`m = 1`, `valResto ≤ c + rRep`), yet join once a critical mass `k` forms (`c + rRep / k
   < valResto`, and for every `m ≥ k`), while a courageous pioneer (`c + rRep < valPionero`)
   breaks silence even alone.
3. **Institutional boundary.** Without transparency (`t = false`) or without recall (`r = false`),
   no amount of civic courage (`∀ val : Nat`) eliminates `(corrupto, corrupto)` collusion.
4. **Excesses of courage.** Acting on unproven rumor harms innocent people (`Estudio46`), and
   taking on a ruinous cost `c > 0` in a non-viable solo act that saves `0` victims is strictly
   worse on personal loss with zero public gain (distinguishing civic courage from recklessness).
-/

namespace Estudio65

open Estudio40 (Actitud EsEquilibrioPago)
open Estudio53 (pagoOrganoA pagoOrganoB ciudadanoMoviliza perdidaPorCiudadano)

/-- Citizens mobilize against collusion when transparency and recall hold and their individual
    stake plus civic courage exceeds the personal cost of verifying and acting. -/
def movilizaConValentia (transparente revocable : Bool)
    (perdidaIndiv costeOrg valentia : Nat) : Bool :=
  transparente && revocable && decide (costeOrg < perdidaIndiv + valentia)

/-- Personal cost plus retaliation risk split across `m` citizens acting together. -/
def costeEnGrupo (c rRep m : Nat) : Nat :=
  c + rRep / m

/-- Whether a citizen with civic courage `val` joins when `m` citizens act together. -/
def intervieneEnGrupo (c rRep m val : Nat) : Bool :=
  decide (costeEnGrupo c rRep m < val)

/-- Outcome pair `(victimsLeft, personalCost)` of an action against an abuse causing `dano`
    victims when acting costs `c` and succeeds iff `viable = true`. -/
def resultadoIntervencion (dano c : Nat) (actua viable : Bool) : Nat × Nat :=
  if actua then
    (if viable then 0 else dano, c)
  else
    (dano, 0)

/-- (1) Exact activation rule for civic courage, and closing the `v0.53` dispersed-cost apathy
        trap: whenever `D ≤ N * coste`, purely self-interested citizens (`val = 0`) leave
        `(corrupto, corrupto)` stable, whereas civic courage bridging `coste < D / N + val`
        restores `(honesto, honesto)` as the unique Nash equilibrium.
    (2) Fear trap and cascade: if acting alone exceeds ordinary citizens' courage
        (`valResto ≤ c + rRep`) while sharing retaliation among `k ≥ 1` drops below it
        (`c + rRep / k < valResto`), ordinary citizens stay silent alone (`m = 1`), join for
        every group size `m ≥ k`, and a pioneer (`c + rRep < valPionero`) can act alone.
    (3) Virtue cannot replace institutional checks: if transparency or recall is missing,
        no finite civic courage `val : Nat` eliminates `(corrupto, corrupto)` collusion.
    (4) Excesses of courage: acting on rumor harms innocent people while requiring proof
        protects them (`Estudio46`); and a non-viable solo act (`viable = false`) with cost
        `0 < c` leaves the exact same victims (`dano`) at strictly higher personal cost (`0 < c`)
        than holding back to organize a viable response. -/
theorem valentia_civica_y_control :
    ((∀ (t r : Bool) (perd coste val : Nat),
        movilizaConValentia t r perd coste val = true ↔
          t = true ∧ r = true ∧ coste < perd + val) ∧
      (∀ pSolo pHonesto pColusion pSancion D N coste val : Nat,
        pSolo < pHonesto → pHonesto < pColusion → pSancion < pHonesto →
        0 < N → D ≤ N * coste → coste < perdidaPorCiudadano D N + val →
        ciudadanoMoviliza true true (perdidaPorCiudadano D N) coste = false ∧
        EsEquilibrioPago
          (pagoOrganoA pSolo pHonesto pColusion pSancion
            (ciudadanoMoviliza true true (perdidaPorCiudadano D N) coste))
          (pagoOrganoB pSolo pHonesto pColusion pSancion
            (ciudadanoMoviliza true true (perdidaPorCiudadano D N) coste))
          .corrupto .corrupto ∧
        movilizaConValentia true true (perdidaPorCiudadano D N) coste val = true ∧
        ∀ a b : Actitud,
          EsEquilibrioPago
            (pagoOrganoA pSolo pHonesto pColusion pSancion
              (movilizaConValentia true true (perdidaPorCiudadano D N) coste val))
            (pagoOrganoB pSolo pHonesto pColusion pSancion
              (movilizaConValentia true true (perdidaPorCiudadano D N) coste val))
            a b ↔ (a = .honesto ∧ b = .honesto))) ∧
    (∀ c rRep k valResto valPionero : Nat,
      0 < k → valResto ≤ c + rRep → c + rRep / k < valResto → c + rRep < valPionero →
      intervieneEnGrupo c rRep 1 valResto = false ∧
      intervieneEnGrupo c rRep 1 valPionero = true ∧
      ∀ m : Nat, k ≤ m → intervieneEnGrupo c rRep m valResto = true) ∧
    (∀ pSolo pHonesto pColusion pSancion perd coste val : Nat,
      pHonesto < pColusion →
      movilizaConValentia false true perd coste val = false ∧
      movilizaConValentia true false perd coste val = false ∧
      EsEquilibrioPago
        (pagoOrganoA pSolo pHonesto pColusion pSancion
          (movilizaConValentia false true perd coste val))
        (pagoOrganoB pSolo pHonesto pColusion pSancion
          (movilizaConValentia false true perd coste val))
        .corrupto .corrupto ∧
      EsEquilibrioPago
        (pagoOrganoA pSolo pHonesto pColusion pSancion
          (movilizaConValentia true false perd coste val))
        (pagoOrganoB pSolo pHonesto pColusion pSancion
          (movilizaConValentia true false perd coste val))
        .corrupto .corrupto) ∧
    ((∀ s : Nat, 0 < s →
        Estudio46.sancionConPruebas false s = 0 ∧
        Estudio46.sancionConPruebas false s < Estudio46.sancionPorRumor true s) ∧
      (∀ dano c : Nat, 0 < c →
        (resultadoIntervencion dano c true false).1 = (resultadoIntervencion dano c false false).1 ∧
        (resultadoIntervencion dano c false false).2 < (resultadoIntervencion dano c true false).2 ∧
        (resultadoIntervencion dano c true true).1 = 0)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro t r perd coste val
    simp only [movilizaConValentia, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  · intro pSolo pHonesto pColusion pSancion D N coste val hsh hhc hph hN hDN hval
    have hdisp := Estudio53.control_parametrico_y_apatia.2.2.1
      pSolo pHonesto pColusion pSancion D N coste hhc hN hDN
    have hmov : movilizaConValentia true true (perdidaPorCiudadano D N) coste val = true := by
      simp [movilizaConValentia, hval]
    have heq := (Estudio53.control_parametrico_y_apatia.1
      pSolo pHonesto pColusion pSancion hsh hph true true
      (perdidaPorCiudadano D N + val) coste).2 (by simp [ciudadanoMoviliza, hval])
    have hcm : ciudadanoMoviliza true true (perdidaPorCiudadano D N + val) coste = true := by
      simp [ciudadanoMoviliza, hval]
    rw [hcm] at heq
    refine ⟨hdisp.2.1, hdisp.2.2, hmov, ?_⟩
    rw [hmov]
    exact heq
  · intro c rRep k valResto valPionero hk hsolo hklt hpion
    refine ⟨?_, ?_, ?_⟩
    · simp only [intervieneEnGrupo, costeEnGrupo, Nat.div_one, decide_eq_false_iff_not]
      omega
    · simp only [intervieneEnGrupo, costeEnGrupo, Nat.div_one, decide_eq_true_eq]
      exact hpion
    · intro m hkm
      have hdiv : rRep / m ≤ rRep / k := Nat.div_le_div_left hkm hk
      simp only [intervieneEnGrupo, costeEnGrupo, decide_eq_true_eq]
      omega
  · intro pSolo pHonesto pColusion pSancion perd coste val hhc
    have hf1 : movilizaConValentia false true perd coste val = false := rfl
    have hf2 : movilizaConValentia true false perd coste val = false := rfl
    have hcol := Estudio53.control_parametrico_y_apatia.2.2.2.2
      pSolo pHonesto pColusion pSancion perd hhc
    have hz1 : ciudadanoMoviliza false true perd 0 = false := rfl
    have hz2 : ciudadanoMoviliza true false perd 0 = false := rfl
    rw [hf1, hf2]
    rw [hz1, hz2] at hcol
    exact ⟨rfl, rfl, hcol.2.2.1, hcol.2.2.2⟩
  · intro s hs
    have h := Estudio46.presion_social_y_sus_limites.2.2.2.1 s hs
    exact ⟨h.1, h.2.2⟩
  · intro dano c hc
    exact ⟨rfl, hc, rfl⟩

end Estudio65
