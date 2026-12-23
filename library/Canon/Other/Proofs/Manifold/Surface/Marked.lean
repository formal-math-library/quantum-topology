import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Manifold.Isotopy
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Marked surfaces

A marked surface is a compact oriented smooth surface, possibly with boundary and possibly
disconnected, with a finite set of marked points. Removing the marked points gives a punctured
bordered surface: marked points of the interior become interior punctures and those on the
boundary cut it into boundary edges.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set TopologicalSpace

namespace Canon

/-- A marked surface: a compact oriented smooth surface, possibly with boundary, with a finite set
of marked points.



-/
structure MarkedSurface where
  /-- The underlying space. -/
  carrier : Type
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- Its charts in the half-plane. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- Its orientation. -/
  orientation : ManifoldOrientation (𝓡∂ 2) carrier
  /-- The marked points. -/
  marked : Finset carrier

namespace MarkedSurface

/-- A marked surface is used as its underlying space. -/
instance : CoeSort MarkedSurface Type := ⟨carrier⟩

variable (S T U : MarkedSurface)

instance : TopologicalSpace S.carrier := S.topologicalSpace

instance : T2Space S.carrier := S.t2Space

instance : CompactSpace S.carrier := S.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ S.carrier := S.isManifold

/-- The boundary of the surface, marked points included.



-/
def boundary : Set S.carrier := (𝓡∂ 2).boundary S.carrier

/-- The interior of the surface, marked points included. -/
def interior : Set S.carrier := (𝓡∂ 2).interior S.carrier

/-- The punctured bordered surface of a marked surface: the surface with its marked points
removed, as an open subset.



-/
def punctured : Opens S.carrier :=
  ⟨(S.marked : Set S.carrier)ᶜ, (S.marked.finite_toSet.isClosed).isOpen_compl⟩

/-- The orientation of the punctured surface, inherited from the marked surface.

-/
def puncturedOrientation : ManifoldOrientation (𝓡∂ 2) S.punctured :=
  S.orientation.restrict S.punctured

/-- All marked points lie on the boundary.

-/
def BoundaryMarked : Prop := (S.marked : Set S.carrier) ⊆ S.boundary

/-- There is a marked point and every component of the boundary contains one, so that removing the
marked points leaves a punctured bordered surface.



-/
def IsPuncturedBordered : Prop :=
  S.marked.Nonempty ∧ ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x

/-- A boundary edge: a connected component of the boundary with the marked points removed.



-/
def IsBoundaryEdge (b : Set S.carrier) : Prop :=
  ∃ x ∈ S.boundary \ S.marked, b = connectedComponentIn (S.boundary \ S.marked) x

/-- The boundary edges of a marked surface, as subsets.

-/
abbrev BoundaryEdge : Type := {b : Set S.carrier // S.IsBoundaryEdge b}

variable {S}

/-- A pair of tangent vectors at a point is a positive frame: it is a basis that gives the
orientation of the surface there. -/
def IsPositiveFrame (x : S.carrier) (v w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Canon.IsPositiveFrame (S.orientation.orient x)
    fun i => ![v, w] (Fin.cast finrank_euclideanSpace_fin i)

/-- A vector at a boundary point points along the induced orientation of the boundary: it is
tangent to the boundary and, followed by an inward vector, makes a positive frame, so that the
surface lies to its left. In the chart at a boundary point the tangent line of the boundary is
the second axis and the first unit vector points inwards. -/
def IsPositiveBoundaryVector (x : S.carrier) (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x ∈ S.boundary ∧ v 0 = 0 ∧ IsPositiveFrame x v (EuclideanSpace.single 0 1)

/-- The point `x` comes before `y` on a boundary edge: a path in the boundary that avoids the
marked points and follows the induced orientation leads from `x` to `y`.



-/
def BoundaryPrecedes (x y : S.carrier) : Prop :=
  ∃ (γ : ℝ → S.carrier) (s t : ℝ), ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Ioo 0 1) ∧
    0 < s ∧ s < t ∧ t < 1 ∧ γ s = x ∧ γ t = y ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ S.marked ∧
      IsPositiveBoundaryVector (γ u) (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ u (1 : ℝ))

/-- A homeomorphism of the surface is isotopic to the identity relative to the marked points: a
level-preserving homeomorphism of the cylinder joins the identity to it and fixes every marked
point at every time.



-/
def IsIsotopicToId (φ : S.carrier ≃ₜ S.carrier) : Prop :=
  ∃ F : I × S.carrier ≃ₜ I × S.carrier, (∀ z, (F z).1 = z.1) ∧ (∀ x, F (0, x) = (0, x)) ∧
    (∀ x, F (1, x) = (1, φ x)) ∧ ∀ t, ∀ p ∈ S.marked, F (t, p) = (t, p)

namespace IsIsotopicToId

variable {φ ψ : S.carrier ≃ₜ S.carrier}

lemma areIsotopic (h : IsIsotopicToId φ) : AreIsotopic (Homeomorph.refl S.carrier) φ :=
  let ⟨F, h₁, h₀, h', _⟩ := h
  ⟨F, h₁, h₀, h'⟩

lemma apply_marked (h : IsIsotopicToId φ) {p : S.carrier} (hp : p ∈ S.marked) : φ p = p := by
  obtain ⟨F, -, -, h₁, hfix⟩ := h
  exact (congrArg Prod.snd ((h₁ p).symm.trans (hfix 1 p hp)))

protected lemma refl : IsIsotopicToId (Homeomorph.refl S.carrier) :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

protected lemma trans (hφ : IsIsotopicToId φ) (hψ : IsIsotopicToId ψ) :
    IsIsotopicToId (φ.trans ψ) := by
  obtain ⟨F, hF, hF₀, hF₁, hFm⟩ := hφ
  obtain ⟨G, hG, hG₀, hG₁, hGm⟩ := hψ
  refine ⟨F.trans G, fun z => ?_, fun x => ?_, fun x => ?_, fun t p hp => ?_⟩
  · show (G (F z)).1 = z.1
    rw [hG, hF]
  · show G (F (0, x)) = (0, x)
    rw [hF₀, hG₀]
  · show G (F (1, x)) = (1, ψ (φ x))
    rw [hF₁, hG₁]
  · exact (congrArg G (hFm t p hp)).trans (hGm t p hp)

protected lemma symm (hφ : IsIsotopicToId φ) : IsIsotopicToId φ.symm := by
  obtain ⟨F, hF, hF₀, hF₁, hFm⟩ := hφ
  refine ⟨F.symm, fun z => ?_, fun x => F.symm_apply_eq.2 (hF₀ x).symm,
    fun x => F.symm_apply_eq.2 (by rw [hF₁, φ.apply_symm_apply]),
    fun t p hp => F.symm_apply_eq.2 (hFm t p hp).symm⟩
  conv_rhs => rw [show z.1 = (F (F.symm z)).1 by rw [F.apply_symm_apply]]
  exact (hF _).symm

/-- Isotopy to the identity is invariant under conjugation by a homeomorphism that preserves the
set of marked points. -/
lemma conj (hφ : IsIsotopicToId φ) {g : S.carrier ≃ₜ S.carrier}
    (hg : g '' S.marked = S.marked) : IsIsotopicToId ((g.symm.trans φ).trans g) := by
  obtain ⟨F, hF, hF₀, hF₁, hFm⟩ := hφ
  refine ⟨((((Homeomorph.refl I).prodCongr g.symm).trans F).trans
    ((Homeomorph.refl I).prodCongr g)), fun z => ?_, fun x => ?_, fun x => ?_, fun t p hp => ?_⟩
  · show (F (z.1, g.symm z.2)).1 = z.1
    rw [hF]
  · show ((F (0, g.symm x)).1, g (F (0, g.symm x)).2) = (0, x)
    rw [hF₀]; simp
  · show ((F (1, g.symm x)).1, g (F (1, g.symm x)).2) = (1, g (φ (g.symm x)))
    rw [hF₁]
  · have hp' : g.symm p ∈ S.marked := by
      obtain ⟨q, hq, rfl⟩ := (Set.ext_iff.1 hg p).2 hp
      simpa using hq
    exact (congrArg (Prod.map id g) (hFm t _ hp')).trans (Prod.ext rfl (g.apply_symm_apply p))

end IsIsotopicToId

/-- An isomorphism of marked surfaces: an orientation preserving diffeomorphism that carries the
marked points of the first exactly onto those of the second.

-/
structure Iso (S T : MarkedSurface) where
  /-- The underlying diffeomorphism. -/
  toDiffeomorph : S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ T.carrier
  isOrientationPreserving : IsOrientationPreserving S.orientation T.orientation toDiffeomorph
  image_marked : toDiffeomorph '' S.marked = T.marked

namespace Iso

variable {S T U : MarkedSurface}

lemma ext {f g : Iso S T} (h : f.toDiffeomorph = g.toDiffeomorph) : f = g := by
  cases f; cases g; cases h; rfl

/-- The identity of a marked surface. -/
def refl (S : MarkedSurface) : Iso S S where
  toDiffeomorph := Diffeomorph.refl (𝓡∂ 2) S.carrier ∞
  isOrientationPreserving := isOrientationPreserving_id _
  image_marked := by simp

/-- The composite of two isomorphisms. -/
def trans (f : Iso S T) (g : Iso T U) : Iso S U where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  isOrientationPreserving := g.isOrientationPreserving.comp f.isOrientationPreserving
    (g.toDiffeomorph.mdifferentiable (by simp)) (f.toDiffeomorph.mdifferentiable (by simp))
  image_marked := by simp [Set.image_comp, f.image_marked, g.image_marked]

/-- The inverse of an isomorphism. -/
def symm (f : Iso S T) : Iso T S where
  toDiffeomorph := f.toDiffeomorph.symm
  isOrientationPreserving y := by
    have h := f.isOrientationPreserving (f.toDiffeomorph.symm y)
    simp only [Diffeomorph.apply_symm_apply] at h
    refine h.symm fun v => ?_
    have hc := mfderiv_comp y (f.toDiffeomorph.mdifferentiable (by simp) (f.toDiffeomorph.symm y))
      (f.toDiffeomorph.symm.mdifferentiable (by simp) y)
    rw [← Diffeomorph.coe_trans, Diffeomorph.symm_trans_self, Diffeomorph.coe_refl,
      mfderiv_id] at hc
    exact (DFunLike.congr_fun hc v).symm
  image_marked := by simp [← f.image_marked, Set.image_image]

end Iso

end MarkedSurface

end Canon
