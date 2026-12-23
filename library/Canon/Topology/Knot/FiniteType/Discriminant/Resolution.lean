import Canon.Topology.Knot.FiniteType.Discriminant.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic

noncomputable section
open Filter Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ, F) ∞ X]

variable (F E X) in
/-- A hypersurface with transversal self-intersections: a proper smooth immersion `X → E` of a
manifold of codimension one such that, at any finite set of points with a common image, normal
vectors to the sheets summing to zero all vanish (the `k + 1` sheets meet transversally).
See more: cdm-vassiliev-book, §15.2.4, unnumbered.
Catalogue: qt-def-co-orientation. -/
structure TransverseHypersurface where
  /-- The immersion; its image is the discriminant `Σ`. -/
  toFun : X → E
  contMDiff : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ toFun
  injective_mfderiv : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) toFun p)
  finrank_add_one : Module.finrank ℝ F + 1 = Module.finrank ℝ E
  isProperMap : IsProperMap toFun
  transverse : ∀ (s : Finset X) (w : X → E), (∀ p ∈ s, ∀ q ∈ s, toFun p = toFun q) →
    (∀ p ∈ s, ∀ v, @inner ℝ E _ (w p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) toFun p v) = 0) →
    ∑ p ∈ s, w p = 0 → ∀ p ∈ s, w p = 0

namespace TransverseHypersurface

/-- A *co-orientation* of `Σ`: a continuous field of unit normal vectors on the sheets, i.e. on
`X`, hence multi-valued at the self-intersection points of `Σ`.
See more: cdm-vassiliev-book, §15.2.4, unnumbered.
Catalogue: qt-def-co-orientation. -/
structure Coorientation (D : TransverseHypersurface E F X) where
  /-- The unit normal at each point of `X`. -/
  toFun : X → E
  continuous : Continuous toFun
  norm_eq_one : ∀ p, ‖toFun p‖ = 1
  inner_mfderiv : ∀ p v, @inner ℝ E _ (toFun p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) D.toFun p v) = 0

/-- The stratum `Σ^(i)`: the points of `i`-fold self-intersection, where exactly `i + 1` sheets
meet; `Σ^(0)` is the smooth part of `Σ`.
See more: cdm-vassiliev-book, §15.2.4, unnumbered.
Catalogue: qt-def-stratification-of-a-co-oriented-discriminant-by-self-interse. -/
def stratum (D : TransverseHypersurface E F X) (i : ℕ) : Set E :=
  {x | (D.toFun ⁻¹' {x}).encard = i + 1}

open Classical in
/-- The extension of `f ∈ H⁰(V - Σ, R)` to `V`: at `x`, with fibre `P = ι⁻¹(x)`, the eventual value
as `ε → 0⁺` of `∑_σ (∏_p σ_p) f(x + ε w_σ)` over sign vectors `σ : P → {±1}`, where `w_σ` has
`⟨w_σ, ν_p⟩ = σ_p` (into the quadrant `σ`). Off `Σ` it is `f`; at a smooth point `f(x₊) - f(x₋)`.
See more: cdm-vassiliev-book, §15.2.4, unnumbered.
Catalogue: qt-con-extension-of-a-locally-constant-function-on-v-to-the-strata. -/
def Coorientation.extend {D : TransverseHypersurface E F X} (ν : D.Coorientation) {R : Type*}
    [AddCommGroup R] (f : LocallyConstant (↥(Set.range D.toFun)ᶜ) R) (x : E) : R :=
  let g : E → R := fun y => if h : y ∈ (Set.range D.toFun)ᶜ then f ⟨y, h⟩ else 0
  let w : (D.toFun ⁻¹' {x} → ℤˣ) → E := fun σ =>
    Classical.epsilon fun w => ∀ p, @inner ℝ E _ w (ν.toFun (Subtype.val p)) = ((σ p : ℤ) : ℝ)
  let A : ℝ → R := fun ε => ∑ᶠ σ, ((∏ᶠ p, σ p : ℤˣ) : ℤ) • g (x + ε • w σ)
  if h : ∃ r, ∀ᶠ ε in 𝓝[>] 0, A ε = r then h.choose else 0

end TransverseHypersurface

/-- A discriminant `Σ ⊂ V` filtered by closed subspaces `Σ_0 ⊆ Σ_1 ⊆ ⋯ ⊆ Σ`.
See more: cdm-vassiliev-book, §15.2.4, unnumbered (⸢Definition.⸣).
Catalogue: qt-def-vassiliev-invariant-2. -/
structure FilteredDiscriminant (V : Type*) [TopologicalSpace V] where
  /-- The discriminant `Σ`. -/
  carrier : Set V
  /-- The filtration `Σ_i`. -/
  filt : ℕ → Set V
  isClosed_filt : ∀ i, IsClosed (filt i)
  monotone_filt : Monotone filt
  filt_subset : ∀ i, filt i ⊆ carrier

/-- `f ∈ H⁰(V - Σ, R)` is a *Vassiliev invariant of degree `i`*: it is the restriction of a locally
constant function on `V - Σ_i` (by Alexander duality: linking with a class of `H_{dim V-1}(Σ_i^•)`).
See more: cdm-vassiliev-book, §15.2.4, unnumbered (⸢Definition.⸣).
Catalogue: qt-def-vassiliev-invariant-2. -/
def FilteredDiscriminant.IsVassilievInvariant {V : Type*} [TopologicalSpace V]
    (D : FilteredDiscriminant V) {R : Type*} (i : ℕ) (f : LocallyConstant (↥D.carrierᶜ) R) : Prop :=
  ∃ g : LocallyConstant (↥(D.filt i)ᶜ) R, ∀ x : ↥D.carrierᶜ,
    f x = g ⟨x, fun h => x.2 (D.filt_subset i h)⟩

/-- The *simplicial resolution* `Ỹ ⊆ Y × V` of `f : A → Y` along `e : A → V`: the `(y, v)` with `v`
in the convex hull of `e(f⁻¹(y))`; `f̃` is the first projection.
See more: cdm-vassiliev-book, §15.2.2, unnumbered.
Catalogue: qt-def-simplicial-resolution. -/
def simplicialResolution {A Y V : Type*} [AddCommGroup V] [Module ℝ V] (f : A → Y) (e : A → V) :
    Set (Y × V) :=
  {q | q.2 ∈ convexHull ℝ (e '' (f ⁻¹' {q.1}))}

/-- The skeletal filtration `Ỹ_i`: the `(y, v)` with `v` in the convex hull of the images under
`e` of at most `i` points of the fibre over `y`; `Ỹ_0 = ∅`. No injectivity or affine independence
of `e` on fibres is assumed; when `e` is affinely independent on each fibre, the hulls are
simplices and `Ỹ_i` is the union of their `(i - 1)`-skeleta (otherwise, e.g. with collinear
images, `Ỹ_2` can already be the whole hull).
See more: cdm-vassiliev-book, §15.2.2, unnumbered.
Catalogue: qt-def-skeletal-filtration-of-a-simplicial-resolution. -/
def simplicialResolutionSkeleton {A Y V : Type*} [AddCommGroup V] [Module ℝ V] (f : A → Y)
    (e : A → V) (i : ℕ) : Set (Y × V) :=
  {q | ∃ s ⊆ f ⁻¹' {q.1}, s.encard ≤ i ∧ q.2 ∈ convexHull ℝ (e '' s)}

/-- The incidence space `Σ̃ ⊆ Σ(U) × Sym²(ℝ)`, `Sym²(ℝ) = {(x, y) | x ≤ y}`: the `(f, (x, y))` with
`f ∈ U` and either `x ≠ y`, `f(x) = f(y)`, or `x = y`, `f'(x) = 0`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-the-incidence-space-tilde-over-the-discriminant. -/
def LongCurve.incidenceSpace (U : Set LongCurve) : Set (LongCurve × ℝ × ℝ) :=
  {q | q.1 ∈ U ∧ q.2.1 ≤ q.2.2 ∧
    ((q.2.1 ≠ q.2.2 ∧ q.1 q.2.1 = q.1 q.2.2) ∨ (q.2.1 = q.2.2 ∧ deriv q.1 q.2.1 = 0))}

/-- The simplicial resolution `σ` of `Σ̃ → Σ`, with the pair `(x, y)` as vertex `δ_{(x,y)}` of
`(ℝ × ℝ) →₀ ℝ`: the `(f, τ)` with `τ` a convex combination of pairs respected by `f`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-the-simplicial-resolution-of-the-discriminant. -/
def LongCurve.discriminantResolution (U : Set LongCurve) : Set (LongCurve × ((ℝ × ℝ) →₀ ℝ)) :=
  simplicialResolution (fun q : LongCurve.incidenceSpace U => q.1.1) fun q => Finsupp.single q.1.2 1

/-- A transversal pair `Σ₁ = V₁ ∩ Σ₂ ⊂ V₁ ⊂ V₂`, `s = dim V₂ - dim V₁`: an `ε`-neighbourhood `V_ε`
of `V₁` with `V_ε ∩ Σ₂ ≅ Σ₁ × ℝ^s`, restricting to `x ↦ (x, 0)` on `Σ₁`, whose `ℝ^s` factor is
the normal direction of `V₁`: a linear normal coordinate `V → ℝ^s` with kernel `V₁`, followed by
one fixed reparametrisation `ψ`, the same over all of `Σ₁` (the only choice left is the global
orientation of `ℝ^s`). `V₂ = V` is finite-dimensional, so `s` is the codimension of `V₁`.
See more: cdm-vassiliev-book, §15.2.3, unnumbered.
Catalogue: qt-con-pontrjagin-thom-construction. -/
structure PontryaginThomData (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (s : ℕ) where
  /-- The discriminant `Σ₂ ⊆ V₂ = V`. -/
  disc : Set V
  /-- The subspace `V₁`. -/
  sub : Submodule ℝ V
  finrank_add : Module.finrank ℝ sub + s = Module.finrank ℝ V
  /-- The normal coordinate of `V₁` in `V₂`: a linear map `V₂ → ℝ^s` with kernel `V₁`. -/
  normal : V →L[ℝ] (Fin s → ℝ)
  ker_normal : LinearMap.ker (normal : V →ₗ[ℝ] Fin s → ℝ) = sub
  /-- The radius `ε` of the neighbourhood `V_ε` of `V₁`. -/
  ε : ℝ
  ε_pos : 0 < ε
  /-- The fixed reparametrisation `ψ` of the normal coordinate giving the `ℝ^s` factor. -/
  normalChart : (Fin s → ℝ) → (Fin s → ℝ)
  /-- The identification `V_ε ∩ Σ₂ ≅ Σ₁ × ℝ^s`. -/
  slice : ↥{x : disc | x.1 ∈ Metric.thickening ε (sub : Set V)} ≃ₜ
    ↥((sub : Set V) ∩ disc) × (Fin s → ℝ)
  slice_snd : ∀ x, (slice x).2 = normalChart (normal x.1.1)
  slice_symm_zero : ∀ x, (slice.symm (x, 0)).1.1 = x.1

namespace PontryaginThomData
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {s : ℕ}
open OnePoint (infty)
open Classical in
/-- The collapse `Σ₂^• → (Σ₁ × ℝ^s)^• = Σ^s Σ₁^•`: `V_ε ∩ Σ₂` through the slice, the rest to `∞`.
See more: cdm-vassiliev-book, §15.2.3, unnumbered.
Catalogue: qt-con-pontrjagin-thom-construction. -/
def collapseFun (P : PontryaginThomData V s) :
    OnePoint P.disc → OnePoint (↥((P.sub : Set V) ∩ P.disc) × (Fin s → ℝ))
  | infty => infty
  | (x : P.disc) => if h : x.1 ∈ Metric.thickening P.ε (P.sub : Set V) then ↑(P.slice ⟨x, h⟩)
      else infty

/-- The collapse as a continuous map of one-point compactifications.
See more: cdm-vassiliev-book, §15.2.3, unnumbered.
Catalogue: qt-con-pontrjagin-thom-construction. -/
def collapse (P : PontryaginThomData V s) :
    C(OnePoint P.disc, OnePoint (↥((P.sub : Set V) ∩ P.disc) × (Fin s → ℝ))) where
  toFun := P.collapseFun
  continuous_toFun := by
    have hc1 : ∀ (x : P.disc) (h : x.1 ∈ Metric.thickening P.ε (P.sub : Set V)),
        P.collapseFun x = ↑(P.slice ⟨x, h⟩) := fun x h => by
      simp only [collapseFun, h, ↓reduceDIte, Set.mem_ofPred_eq]
    refine continuous_def.2 fun W hW => ?_
    by_cases hi : infty ∈ W
    · refine (OnePoint.isOpen_iff_of_mem (show infty ∈ P.collapseFun ⁻¹' W from hi)).2 ?_
      have e : ((↑) ⁻¹' (P.collapseFun ⁻¹' W))ᶜ = Subtype.val '' (P.slice ⁻¹' ((↑) ⁻¹' W)ᶜ) := by
        ext x; refine ⟨fun hx => ?_, fun ⟨y, hy, e⟩ => e ▸ by
          simpa only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, hc1 y.1 y.2,
            Subtype.coe_eta, Set.preimage_compl] using hy⟩
        by_cases h : x.1 ∈ Metric.thickening P.ε (P.sub : Set V)
        · exact ⟨⟨x, h⟩, by simpa only [Set.mem_ofPred_eq, Set.preimage_compl, Set.mem_compl_iff,
            Set.mem_preimage, hc1 x h] using hx, rfl⟩
        · exact absurd (by simpa only [Set.mem_preimage, collapseFun, h, ↓reduceDIte] using hi :
            x ∈ (↑) ⁻¹' (P.collapseFun ⁻¹' W)) hx
      have hK := (P.slice.isCompact_preimage.2 ((OnePoint.isOpen_iff_of_mem hi).1 hW).2).image
        continuous_subtype_val
      exact e ▸ ⟨hK.isClosed, hK⟩
    · refine (OnePoint.isOpen_iff_of_notMem (show infty ∉ P.collapseFun ⁻¹' W from hi)).2 ?_
      have e : (↑) ⁻¹' (P.collapseFun ⁻¹' W) = Subtype.val '' (P.slice ⁻¹' ((↑) ⁻¹' W)) := by
        ext x; refine ⟨fun hx => ?_, fun ⟨y, hy, e⟩ => e ▸ by
          simpa only [Set.mem_ofPred_eq, Set.mem_preimage, hc1 y.1 y.2, Subtype.coe_eta] using hy⟩
        by_cases h : x.1 ∈ Metric.thickening P.ε (P.sub : Set V)
        · exact ⟨⟨x, h⟩, by simpa only [Set.mem_ofPred_eq, Set.mem_preimage, hc1 x h] using hx, rfl⟩
        · exact absurd (by simpa only [Set.mem_preimage, collapseFun, h, ↓reduceDIte] using hx) hi
      exact e ▸ (Metric.isOpen_thickening.preimage continuous_subtype_val).isOpenMap_subtype_val _
        (((OnePoint.isOpen_iff_of_notMem hi).1 hW).preimage P.slice.continuous)

open AlgebraicTopology in
/-- The Pontrjagin–Thom map `H_i(Σ₂^•; R) → H_i((Σ₁ × ℝ^s)^•; R)` induced by the collapse; the
suspension isomorphism onto `H̃_{i-s}(Σ₁^•; R)` is not in Mathlib.
See more: cdm-vassiliev-book, §15.2.3, unnumbered.
Catalogue: qt-con-pontrjagin-thom-construction. -/
def homologyMap (P : PontryaginThomData V s) (R : Type) [Ring R] (i : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) i).obj (.of R R)).obj (.of (OnePoint P.disc)) ⟶
      ((singularHomologyFunctor (ModuleCat.{0} R) i).obj (.of R R)).obj
        (.of (OnePoint (↥((P.sub : Set V) ∩ P.disc) × (Fin s → ℝ)))) :=
  ((singularHomologyFunctor (ModuleCat.{0} R) i).obj (.of R R)).map (TopCat.ofHom P.collapse)

end PontryaginThomData
