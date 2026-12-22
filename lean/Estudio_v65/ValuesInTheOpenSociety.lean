import Estudio_v42.MapaFrontera
import Estudio_v65.CompassionAndItsLimits
import Estudio_v65.CivicCourageAndOversight
import Estudio_v65.PrudenceToleranceAndBalance

/-!
# Study v0.65 · Desirable values in an open society: voluntary status, independence, and three zones

Integrates the seven civic values examined in v0.65—compassion, honesty, prudence, tolerance,
responsibility, civic courage, and humility before error—into the architecture of the study:

1. **Voluntary status (`v0.62`, `v0.34`).** Imposing a legal burden on a person solely for
   lacking an internal virtue—when they harm nobody, broke no agreement, and owe no common
   contribution—violates point 1 of justice (`¬ Estudio62.Justa false`). Practicing all seven
   values voluntarily is fully compatible with justice at `umbral = 0`.
2. **Schematic independence of the seven civic roles (`PerfilCivico`).** In a 7-role profile
   capturing the distinct problems addressed by each value across the study, all seven together
   sustain open coexistence, and dropping any single one leaves a distinct failure (7 isolated
   countermodels, checked across all 128 profiles in Python). This model shows non-redundancy
   among these seven roles; it does not claim they exhaust human virtue.
3. **Symmetry between values and institutions (`v0.58`, `v0.53`, `v0.62`).** Civic values reduce
   compulsory power unit for unit (`poderNecesario cs - d`), yet cannot replace justice and
   oversight when an unchecked gap persists or transparency/recall fail; conversely, formal
   justice and oversight without civic values leave helpless members at `0` (`v0.62` case 13a)
   and succumb to dispersed-cost apathy (`v0.53`).
4. **Placement in the three-zone map (`v0.42`).** Conditional effects and excesses sit in the
   objective zone; shared community thresholds and where a community balances overlapping
   virtue risks `[hi, lo]` sit in the shared/overlapping zone; and choosing which virtues to
   cultivate personally and going beyond duty with one's own means sit in the subjective zone.
-/

namespace Estudio65

open Estudio62 (Sociedad Carga Justa Punto1)

/-- A burden imposed solely to compel personal virtue: no valid consent, no harm stopped,
    no harm repaired, no care for someone unable to decide, and no common contribution. -/
def cargaPorFaltaDeVirtud : Carga := {}

/-- A society that lays `cargaPorFaltaDeVirtud` on a harmless member. -/
def sociedadImponeVirtud : Sociedad Bool where
  umbral := 0
  impuestas := [(false, cargaPorFaltaDeVirtud)]

/-- Schematic 7-role civic profile corresponding to the seven values studied in v0.65. -/
structure PerfilCivico where
  compasion         : Bool
  honestidad        : Bool
  prudencia         : Bool
  tolerancia        : Bool
  responsabilidad   : Bool
  valentiaCivica    : Bool
  humildadAnteError : Bool
  deriving DecidableEq, Repr

/-- All seven civic roles active together. -/
def sostieneConvivenciaAbierta (p : PerfilCivico) : Bool :=
  p.compasion &&
  p.honestidad &&
  p.prudencia &&
  p.tolerancia &&
  p.responsabilidad &&
  p.valentiaCivica &&
  p.humildadAnteError

def perfilCompleto : PerfilCivico :=
  { compasion := true
  , honestidad := true
  , prudencia := true
  , tolerancia := true
  , responsabilidad := true
  , valentiaCivica := true
  , humildadAnteError := true }

def sinCompasion : PerfilCivico := { perfilCompleto with compasion := false }
def sinHonestidad : PerfilCivico := { perfilCompleto with honestidad := false }
def sinPrudencia : PerfilCivico := { perfilCompleto with prudencia := false }
def sinTolerancia : PerfilCivico := { perfilCompleto with tolerancia := false }
def sinResponsabilidad : PerfilCivico := { perfilCompleto with responsabilidad := false }
def sinValentiaCivica : PerfilCivico := { perfilCompleto with valentiaCivica := false }
def sinHumildad : PerfilCivico := { perfilCompleto with humildadAnteError := false }

/-- (1) Virtue cannot be forced by law without violating justice (`¬ Justa false`), whereas
        practicing compassion and civic values voluntarily with `umbral = 0` is strictly just.
    (2) Exact characterization, joint satisfiability, and strict 7-way independence of the
        schematic civic profile (`sostieneConvivenciaAbierta`).
    (3) Two-way necessity between values and institutions:
        - Values without institutions still fail if any unchecked gap remains (`0 < poderNecesario`)
          or if transparency/recall fail (`Estudio53`);
        - Institutions without values still leave helpless members at `0` (`sociedadDesamparada`)
          and fail under dispersed-cost apathy (`D ≤ N * coste`).
    (4) Three-zone placement (`Estudio42`): objective zone (transparency, recall, no harm to
        third parties, and ruling out extremes outside `[hi, lo]`), shared/overlapping zone
        (legitimate pluralism across valid societies on common thresholds and overlapping
        virtue trade-offs), and subjective zone (personal choices with one's own means without
        harming anyone). -/
theorem valores_en_la_sociedad_abierta :
    (¬ Punto1 false sociedadImponeVirtud ∧
      ¬ Justa false sociedadImponeVirtud ∧
      ∀ a t : Nat, Justa false (sociedadCompasivaVoluntaria a t)) ∧
    ((∀ p : PerfilCivico,
        sostieneConvivenciaAbierta p = true ↔
          p.compasion = true ∧ p.honestidad = true ∧ p.prudencia = true ∧
          p.tolerancia = true ∧ p.responsabilidad = true ∧ p.valentiaCivica = true ∧
          p.humildadAnteError = true) ∧
      sostieneConvivenciaAbierta perfilCompleto = true ∧
      sostieneConvivenciaAbierta sinCompasion = false ∧
      sostieneConvivenciaAbierta sinHonestidad = false ∧
      sostieneConvivenciaAbierta sinPrudencia = false ∧
      sostieneConvivenciaAbierta sinTolerancia = false ∧
      sostieneConvivenciaAbierta sinResponsabilidad = false ∧
      sostieneConvivenciaAbierta sinValentiaCivica = false ∧
      sostieneConvivenciaAbierta sinHumildad = false) ∧
    (((∀ cs : List Estudio58.Caso, (∃ c ∈ cs, Estudio58.freno c ≤ c.ganancia) →
          0 < Estudio58.poderNecesario cs) ∧
        (∀ pSolo pHonesto pColusion pSancion perd coste val : Nat,
          pHonesto < pColusion →
          movilizaConValentia false true perd coste val = false ∧
          movilizaConValentia true false perd coste val = false)) ∧
      ((∀ a : Nat, Justa false (sociedadDesamparada a) ∧
          (sociedadDesamparada a).bien false = 0) ∧
        (∀ D N coste : Nat, 0 < N → D ≤ N * coste →
          Estudio53.ciudadanoMoviliza true true
            (Estudio53.perdidaPorCiudadano D N) coste = false))) ∧
    ((∀ s : Estudio42.SociedadModelo, Estudio42.CumpleMarco s →
        s.transparente = true ∧ s.revocable = true ∧ ¬ Estudio41.AdmisibleN3 ⟨100, 1⟩) ∧
      (∀ lo hi x : Nat, lo ≤ hi → (x < lo ∨ hi < x) →
        Estudio59.Descartada (rangoVirtud lo hi) (perfilVirtud lo hi x)) ∧
      ((∃ s1 : Estudio42.SociedadModelo, Estudio42.CumpleMarco s1 ∧
          Estudio41.parcialidadAcotada s1.umbralUrgencia Estudio42.casoIntermedio = true) ∧
        (∃ s2 : Estudio42.SociedadModelo, Estudio42.CumpleMarco s2 ∧
          Estudio41.parcialidadAcotada s2.umbralUrgencia Estudio42.casoIntermedio = false) ∧
        (∀ lo hi x : Nat, hi < lo →
          (¬ Estudio59.Descartada (rangoVirtud lo hi) (perfilVirtud lo hi x) ↔
            hi ≤ x ∧ x ≤ lo))) ∧
      (Estudio42.CumpleMarco Estudio42.sociedadBase ∧
        Estudio41.RespetaEsfera (Estudio42.opcionPrivada true) ∧
        Estudio41.RespetaEsfera (Estudio42.opcionPrivada false) ∧
        Estudio41.AdmisibleN3 ⟨2, 0⟩)) := by
  refine ⟨⟨by decide, by decide, ?_⟩,
    ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro a t
    exact compasion_y_sus_limites.1.1.1 _
  · intro p
    simp only [sostieneConvivenciaAbierta, Bool.and_eq_true, and_assoc]
  · intro cs ⟨c, hc, hle⟩
    exact Classical.byContradiction fun h0 => by
      have hz : Estudio58.poderNecesario cs = 0 := by omega
      have hall := (Estudio58.hueco_y_poder_necesario.1.2.1 cs).mp hz c hc
      omega
  · intro pSolo pHonesto pColusion pSancion perd coste val hhc
    have h := valentia_civica_y_control.2.2.1 pSolo pHonesto pColusion pSancion perd coste val hhc
    exact ⟨h.1, h.2.1⟩
  · intro a
    exact ⟨compasion_y_sus_limites.1.1.1 _, rfl⟩
  · intro D N coste hN hle
    exact (Estudio53.control_parametrico_y_apatia.2.2.1 0 1 2 0 D N coste
      (by omega) hN hle).2.1
  · intro s hs
    have hm := Estudio42.mapa_de_las_tres_zonas.1 s hs
    exact ⟨hm.1, hm.2.1, hm.2.2.2.1⟩
  · intro lo hi x hle hout
    exact (prudencia_tolerancia_y_equilibrio.2.2.1 lo hi hle).2 x hout
  · exact Estudio42.mapa_de_las_tres_zonas.2.1.1
  · exact Estudio42.mapa_de_las_tres_zonas.2.1.2
  · intro lo hi x hlt
    exact ((prudencia_tolerancia_y_equilibrio.2.2.2 lo hi hlt).2.1 x).1
  · exact ⟨Estudio42.mapa_de_las_tres_zonas.2.2.1,
           Estudio42.mapa_de_las_tres_zonas.2.2.2.1,
           Estudio42.mapa_de_las_tres_zonas.2.2.2.2.1,
           Estudio42.mapa_de_las_tres_zonas.2.2.2.2.2.2.2⟩

end Estudio65
