import Canon.Skein.Surface.DehnThurston
import Canon.Skein.Link.FramedSubmanifold
import Mathlib.Combinatorics.Graph.Basic


noncomputable section

open Set Real NNReal

def standardPants : Set ℂ :=
  Metric.closedBall 0 1 \ (Metric.ball (-(1 / 2)) (1 / 4) ∪ Metric.ball (1 / 2) (1 / 4))

def standardPantsBoundary (k : Fin 3) (θ : Circle) : ℂ :=
  ![1 / 2 - (θ : ℂ) / 4, -(1 / 2) + (θ : ℂ) / 4, Complex.I * θ] k

structure PantsGluing where
  Pants : Type
  Annuli : Type
  [finite_pants : Finite Pants]
  [finite_annuli : Finite Annuli]
  [nonempty_pants : Nonempty Pants]
  glue : Pants × Fin 3 → Annuli × Fin 2
  glue_injective : Function.Injective glue

namespace PantsGluing

variable (G : PantsGluing)

def Rel : (Σ _ : G.Pants, standardPants) ⊕ (Σ _ : G.Annuli, Circle × unitInterval) →
    (Σ _ : G.Pants, standardPants) ⊕ (Σ _ : G.Annuli, Circle × unitInterval) → Prop
  | .inl ⟨i, z⟩, .inr ⟨j, q⟩ => ∃ k e θ, G.glue (i, k) = (j, e) ∧
      (z : ℂ) = standardPantsBoundary k θ ∧
      q = (if (k = 2 ↔ e = 1) then θ⁻¹ else θ, if e = 0 then 0 else 1)
  | _, _ => False

abbrev Surface : Type := Quot G.Rel

open Classical in
def sideVertex (s : G.Annuli × Fin 2) : G.Pants ⊕ (G.Annuli × Fin 2) :=
  if h : s ∈ range G.glue then .inl h.choose.1 else .inr s

def dualGraph : Graph (G.Pants ⊕ (G.Annuli × Fin 2)) G.Annuli where
  vertexSet := range Sum.inl ∪ Sum.inr '' (range G.glue)ᶜ
  IsLink j x y := x = G.sideVertex (j, 0) ∧ y = G.sideVertex (j, 1) ∨
    x = G.sideVertex (j, 1) ∧ y = G.sideVertex (j, 0)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp only [Fin.isValue, true_or, or_true]
  left_mem_of_isLink := by
    rintro e x y (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> unfold sideVertex <;> split_ifs <;>
      simp_all only [Fin.isValue, mem_union, mem_range, mem_image, mem_compl_iff, Prod.exists,
        not_exists, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, exists_eq, exists_eq_right,
        exists_false, and_false, or_false, or_true, not_false_eq_true, implies_true]

def IsInternalEdge (j : G.Annuli) : Prop := ∀ e, (j, e) ∈ range G.glue

end PantsGluing

structure GluedPantsDecomposition (X : Type*) [TopologicalSpace X] where
  gluing : PantsGluing
  homeomorph : X ≃ₜ gluing.Surface

namespace SurfaceLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓝 : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F] [ChartedSpace H F]

def multicurves : Set (Quot (SurfaceLink.Isotopic (𝓝 := 𝓝) (F := F))) :=
  {c | ∃ L, Quot.mk _ L = c ∧ ∀ k, ¬(L.toFun k).Nullhomotopic}

variable {𝓝 F} in
def IsSimpleLamination (L : SurfaceLink 𝓝 F) : Prop :=
  (∀ k, ¬(L.toFun k).Nullhomotopic ∧ ¬L.IsBoundaryParallel k ∧
    ¬∃ A : C(Circle × Ico (0 : ℝ) 1, F),
      Topology.IsClosedEmbedding A ∧ ∀ θ, A (θ, 0) = L.toFun k θ) ∧
  Pairwise fun k k' ↦ ¬SimpleCurveSystem.IsotopicRel ∅ (range (L.toFun k)) (range (L.toFun k'))

def simpleLaminations : Set (Quot (SurfaceLink.Isotopic (𝓝 := 𝓝) (F := F))) :=
  {c | ∃ L, Quot.mk _ L = c ∧ L.IsSimpleLamination}

def intersectionFunction (γ : multicurves 𝓝 F) : multicurves 𝓝 F → ℝ≥0 := fun δ ↦
  ((geometricIntersection (⋃ k, range (γ.1.out.toFun k))
    (⋃ k, range (δ.1.out.toFun k))).toNat : ℝ≥0)

def measuredLaminations : Set (multicurves 𝓝 F → ℝ≥0) :=
  closure {f | ∃ (t : ℝ≥0) (γ : multicurves 𝓝 F), f = t • intersectionFunction 𝓝 F γ}

abbrev ProjectiveMeasuredLamination : Type _ :=
  Quot fun f g : {f // f ∈ measuredLaminations 𝓝 F ∧ f ≠ 0} ↦ ∃ t : ℝ≥0, 0 < t ∧ f.1 = t • g.1

end SurfaceLink

namespace ContinuousMap

variable {S : Type*} [MetricSpace S]

def IsClosedGeodesic (γ : C(Circle, S)) : Prop :=
  ∃ ℓ > 0, ∀ t : ℝ, ∃ ε > 0, ∀ s ∈ Ioo (t - ε) (t + ε), ∀ s' ∈ Ioo (t - ε) (t + ε),
    dist (γ (Circle.exp (2 * π * s / ℓ))) (γ (Circle.exp (2 * π * s' / ℓ))) = |s - s'|

def IsBoundaryGeodesic (γ c : C(Circle, S)) : Prop := γ.IsClosedGeodesic ∧ γ.Homotopic c

end ContinuousMap
