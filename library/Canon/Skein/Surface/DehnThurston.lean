import Canon.Skein.Surface.SimpleDiagram
import Canon.Skein.Pants.Basic


noncomputable section

open Set

namespace DehnThurston

def annulusStrip : Set (Circle × ℝ) := {p | 0 ≤ (p.1 : ℂ).re ∧ p.2 ∈ Icc (-1) 1}

def redHexagon : Set ℂ := closure (connectedComponentIn (pants \ ⋃ k, triangularModelArc k) 0)

def pantsBoundaryCircle (k : Fin 3) : Set ℂ := range (pantsCircle k (![4, 1, 1] k))

def pantsEdge (k : Fin 3) : Set ℂ := segment ℝ 0 (![4 * Complex.I, -1, 1] k)

def IsModelCurveMate (k : Fin 3) (γ : C(unitInterval, ℂ)) : Prop :=
  Topology.IsEmbedding γ ∧ γ 0 ∈ pantsBoundaryCircle (k + 1) ∧
    γ 1 ∈ pantsBoundaryCircle (k + 2) ∧ (∀ t, t ≠ 0 → t ≠ 1 → γ t ∈ interior pants) ∧
    ∃ a ∈ pantsEdge k ∩ interior pants, a ≠ 0 ∧ range γ ∩ pantsY = {a} ∧
      ∀ j t, γ t ∈ pantsEdge j \ {0} →
        (∃ᶠ s in nhds t, ![(γ s).re, (γ s).im, (γ s).im] j < 0) ∧
          ∃ᶠ s in nhds t, 0 < ![(γ s).re, (γ s).im, (γ s).im] j

def coordinateMonoid {ι κ : Type*} (leg : κ → Fin 3 → ι) : AddSubmonoid ((ι → ℤ) × (ι → ℤ)) where
  carrier := {v | 0 ≤ v.1 ∧ (∀ c, Even (v.1 (leg c 0) + v.1 (leg c 1) + v.1 (leg c 2))) ∧
    ∀ i, v.1 i = 0 → 0 ≤ v.2 i}
  zero_mem' := ⟨le_rfl, fun _ ↦ by
    simp only [Fin.isValue, Prod.fst_zero, Pi.zero_apply, add_zero, Even.zero], fun _ _ ↦ le_rfl⟩
  add_mem' {a b} ha hb := by
    refine ⟨add_nonneg ha.1 hb.1, fun c ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨x, hx⟩ := ha.2.1 c; obtain ⟨y, hy⟩ := hb.2.1 c
      refine ⟨x + y, ?_⟩
      change a.1 (leg c 0) + b.1 (leg c 0) + (a.1 (leg c 1) + b.1 (leg c 1)) +
        (a.1 (leg c 2) + b.1 (leg c 2)) = _
      linarith
    · have hi' : a.1 i + b.1 i = 0 := hi
      have h1 : 0 ≤ a.1 i := ha.1 i; have h2 : 0 ≤ b.1 i := hb.1 i
      change 0 ≤ a.2 i + b.2 i
      linarith [ha.2.2 i (by linarith), hb.2.2 i (by linarith)]

def coordinateGroup {ι κ : Type*} (leg : κ → Fin 3 → ι) : AddSubgroup ((ι → ℤ) × (ι → ℤ)) :=
  AddSubgroup.closure (coordinateMonoid leg)

def triangularCoordinateMonoid {ι κ : Type*} (leg : κ → Fin 3 → ι) :
    AddSubmonoid ((ι → ℤ) × (ι → ℤ)) where
  carrier := {v | v ∈ coordinateMonoid leg ∧
    (∀ c k, v.1 (leg c k) ≤ v.1 (leg c (k + 1)) + v.1 (leg c (k + 2))) ∧ ∀ i, v.1 i = 0 → v.2 i = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ by
    simp only [Prod.fst_zero, Pi.zero_apply, Fin.isValue, add_zero, Std.le_refl], fun _ _ ↦ rfl⟩
  add_mem' {a b} ha hb := by
    refine ⟨add_mem ha.1 hb.1, fun c k ↦ ?_, fun i hi ↦ ?_⟩
    · change a.1 (leg c k) + b.1 (leg c k) ≤ a.1 (leg c (k + 1)) + b.1 (leg c (k + 1)) +
        (a.1 (leg c (k + 2)) + b.1 (leg c (k + 2)))
      linarith [ha.2.1 c k, hb.2.1 c k]
    · have hi' : a.1 i + b.1 i = 0 := hi
      have h1 : 0 ≤ a.1 i := ha.1.1 i; have h2 : 0 ≤ b.1 i := hb.1.1 i
      change a.2 i + b.2 i = 0
      rw [ha.2.2 i (by linarith), hb.2.2 i (by linarith), add_zero]

end DehnThurston

namespace ParametrizedPantsDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {B : Finset F} (P : ParametrizedPantsDecomposition 𝓝 F B)

def IsClosedCoordinateDatum : Prop :=
  P.d = 0 ∧ ConnectedSpace F ∧ Finite P.Pants ∧ Nonempty P.Pants ∧
    ∀ c, Function.Injective fun k ↦ (P.leg c k).1

def pantsCurve (i : Fin (P.d + P.s)) : Set F := P.annulus i '' univ ×ˢ {0}

def largePants (c : P.Pants) : Set F :=
  P.pantsPiece c ∪ ⋃ k, P.annulus (P.leg c k).1 ''
    univ ×ˢ (if (P.leg c k).2 then Icc 0 1 else Icc (-1) 0)

def dualGraphNbhd : Set F :=
  (⋃ i, P.annulus i '' DehnThurston.annulusStrip) ∪ ⋃ c, P.chart c '' DehnThurston.redHexagon

def redHexagon (c : P.Pants) : Set F := P.largePants c ∩ P.dualGraphNbhd

def coordinateMonoid : AddSubmonoid ((Fin (P.d + P.s) → ℤ) × (Fin (P.d + P.s) → ℤ)) :=
  DehnThurston.coordinateMonoid fun c k ↦ (P.leg c k).1

def coordinateGroup : AddSubgroup ((Fin (P.d + P.s) → ℤ) × (Fin (P.d + P.s) → ℤ)) :=
  DehnThurston.coordinateGroup fun c k ↦ (P.leg c k).1

def IsInTautStandardPosition (Y : Set F) : Prop :=
  P.IsInStandardPosition Y ∧ (∀ j (h : unitInterval → F ≃ₜ F),
    Continuous (fun q : unitInterval × F ↦ h q.1 q.2) → h 0 = Homeomorph.refl F →
    (∀ τ i, h τ '' P.annularNbhd i = P.annularNbhd i) →
    (∀ τ i ε, h τ (P.boundaryCurve i ε 1) = P.boundaryCurve i ε 1) →
    (Y ∩ (P.dualGraph ∩ P.annularNbhd j)).encard ≤
      (h 1 '' Y ∩ (P.dualGraph ∩ P.annularNbhd j)).encard) ∧
    ∀ c, ∃ (n : Fin 3 → ℕ) (h : unitInterval → F ≃ₜ F),
      Continuous (fun q : unitInterval × F ↦ h q.1 q.2) ∧ h 0 = Homeomorph.refl F ∧
      (∀ τ, h τ '' P.pantsPiece c = P.pantsPiece c) ∧ (∀ τ, h τ '' P.dualGraph = P.dualGraph) ∧
      h 1 '' Y ∩ P.pantsPiece c = P.chart c '' DehnThurston.pantsDiagram n

/-- The half in `c` of the collar of the boundary component `k` of the pair of pants `c`. -/
def legCollar (c : P.Pants) (k : Fin 3) : Set F :=
  P.annulus (P.leg c k).1 '' univ ×ˢ (if (P.leg c k).2 then Icc 0 1 else Icc (-1) 0)

/-- The path `γ` is an arc in the pair of pants `c` from its boundary component `k` to its boundary
component `l`: it leaves and reaches the pants curves of these components on their sides in `c`, and
in between it is simple and meets no pants curve of `c`. Two boundary components of `c` may lie on
one pants curve. -/
def IsPantsArc (c : P.Pants) (k l : Fin 3) (γ : C(unitInterval, F)) : Prop :=
  InjOn γ (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : unitInterval) 1,
    γ t ∈ P.largePants c ∧ ∀ j, γ t ∉ P.pantsCurve (P.leg c j).1) ∧
    (γ 0 ∈ P.pantsCurve (P.leg c k).1 ∧ ∀ᶠ t in nhdsWithin 0 (Ioi 0), γ t ∈ P.legCollar c k) ∧
    γ 1 ∈ P.pantsCurve (P.leg c l).1 ∧ ∀ᶠ t in nhdsWithin 1 (Iio 1), γ t ∈ P.legCollar c l

/-- The simple diagram `Y` is triangular: it is taut with every pants curve, and in every pair of
pants `c` it consists of arcs that join two different boundary components of `c`. -/
def IsTriangularDiagram (Y : Set F) : Prop :=
  (∀ i, IsTautPair Y (P.pantsCurve i)) ∧ ∀ c, ∀ x ∈ Y ∩ P.largePants c,
    ∃ (k l : Fin 3) (γ : C(unitInterval, F)), k ≠ l ∧ P.IsPantsArc c k l γ ∧ x ∈ range γ ∧
      range γ ⊆ Y ∧ ∀ t ∈ Ioo (0 : unitInterval) 1, γ '' Ioo 0 1 = connectedComponentIn
        {y ∈ Y ∩ P.largePants c | ∀ j, y ∉ P.pantsCurve (P.leg c j).1} (γ t)

def IsInSpecialPosition (Y : Set F) : Prop :=
  P.IsTriangularDiagram Y ∧ (∀ i ε, IsTautPair Y (range (P.boundaryCurve i ε))) ∧
    IsTautPair Y P.dualGraph ∧ (∀ i ε, Disjoint Y (P.dualGraph ∩ range (P.boundaryCurve i ε))) ∧
    ∀ Y' : Set F, SimpleCurveSystem.IsotopicRel (∅ : Set F) Y Y' →
      (∀ i ε, IsTautPair Y' (range (P.boundaryCurve i ε))) → ∀ c,
        (Y ∩ P.dualGraph ∩ P.pantsPiece c).encard ≤ (Y' ∩ P.dualGraph ∩ P.pantsPiece c).encard

end ParametrizedPantsDecomposition
