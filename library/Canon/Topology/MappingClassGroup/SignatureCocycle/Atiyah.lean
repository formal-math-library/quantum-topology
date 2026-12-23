/-
Atiyah's signature cocycle on the mapping class group of a closed surface.
-/
import Canon.Lemmas.Manifold.SignatureUniqueCorners
import Canon.Lemmas.FurtherNotions.PantsBundle.Exists
import Canon.Lemmas.FurtherNotions.PantsBundle.Formula

/-!
# Atiyah's signature cocycle

Two mapping classes `φ` and `ψ` of a closed oriented surface `Y` are the monodromies of a bundle
`D(φ, ψ)` with fibre `Y` over the pair of pants.  Its signature depends only on `φ` and `ψ`.

## Main definitions

* `MappingClassGroup.PantsBundle oY φ ψ`: the bundle `D(φ, ψ)`.
* `MappingClassGroup.atiyahCocycle oY`: Atiyah's signature cocycle.
-/

open AlgebraicTopology BordismPresentation.SignatureLayer FurtherNotions.PantsBundle
open scoped Manifold ContDiff

noncomputable section

namespace MappingClassGroup

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y] (oY : Manifold.Orientation (𝓡 2) Y)

/-- The fibre bundle `D(φ, ψ)` over the pair of pants with fibre the closed oriented surface `Y`
and monodromies the mapping classes `φ` and `ψ`: a compact smooth 4-manifold with boundary and a
projection that is, over a neighbourhood of each point, the first projection of the product with
`Y`, as smooth manifolds.  The orientation is that of the pair of pants followed by that of `Y`.

See more: standard textbooks
Convention: the pants are the disc of radius 3 in the oriented plane `ℂ` without the open discs of radius 1/2 about ±1; the loops `a`, `b` run from 0 clockwise on the unit circles about -1, 1; monodromy is inverse transport, so products of loops, left factor first, go to products; the fibre over 0 is `Y`. -/
structure PantsBundle (φ ψ : Surface.Mod oY (∅ : Set Y)) where
  /-- The total space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 4) carrier]
  [isManifold : IsManifold (𝓡∂ 4) ∞ carrier]
  /-- The orientation of the total space. -/
  orientation : Manifold.Orientation (𝓡∂ 4) carrier
  /-- The projection to the pair of pants. -/
  proj : carrier → pants
  /-- The projection is locally trivial, with the smooth structures and the orientations. -/
  exists_trivialization : ∀ b, ∃ e : Bundle.Trivialization Y proj,
    b ∈ e.baseSet ∧ IsOrientedTrivialization oY orientation e
  /-- The monodromies round the two holes are `φ` and `ψ`. -/
  exists_isMonodromy : ∃ e : Bundle.Trivialization Y proj,
    origin ∈ e.baseSet ∧ IsOrientedTrivialization oY orientation e ∧
      ∃ f h : Surface.diffeoGroup oY (∅ : Set Y), QuotientGroup.mk f = φ ∧ QuotientGroup.mk h = ψ ∧
        IsMonodromy e (-1) (f : Y ≃ₜ Y) ∧ IsMonodromy e 1 (h : Y ≃ₜ Y)

variable {oY}

namespace PantsBundle

variable {φ ψ : Surface.Mod oY (∅ : Set Y)} (D : PantsBundle oY φ ψ)

instance : TopologicalSpace D.carrier := D.topologicalSpace

instance : CompactSpace D.carrier := D.compactSpace

instance : T2Space D.carrier := D.t2Space

instance : ChartedSpace (EuclideanHalfSpace 4) D.carrier := D.chartedSpace

instance : IsManifold (𝓡∂ 4) ∞ D.carrier := D.isManifold

end PantsBundle

variable [CompactSpace Y] [T2Space Y] [Nonempty Y]

/-- **Meyer's formula**: the signature of the bundle `D(φ, ψ)` is minus Meyer's signature of the
actions of `φ` and `ψ` on the first cohomology of the surface. -/
theorem PantsBundle.isSignature {f h : Surface.diffeoGroup oY (∅ : Set Y)}
    (D : PantsBundle oY (QuotientGroup.mk f) (QuotientGroup.mk h)) {v : singularChain Y (1 + 1)}
    (hv : Manifold.IsFundamentalCycle oY v) :
    Manifold.IsSignature 1 D.orientation
      (-LinearMap.BilinForm.meyerFormSig (cupOn hv.boundary_eq_zero)
        (cohomologyAction (f : Y ≃ₜ Y)) (cohomologyAction (h : Y ≃ₜ Y))) := by
  obtain ⟨e, he, heo, f', h', hf, hh, hm⟩ := D.exists_isMonodromy
  rw [← cohomologyAction_eq_of_mk_eq hf, ← cohomologyAction_eq_of_mk_eq hh]
  exact IsPantsBundle.isSignature_meyerFormSig ⟨fun b => (D.exists_trivialization b).imp
    fun _ h => h.1, e, he, fun x hx => (heo x (hx ▸ he)).2, hm⟩ hv

/-- The bundle `D(φ, ψ)` exists. -/
instance (φ ψ : Surface.Mod oY (∅ : Set Y)) : Nonempty (PantsBundle oY φ ψ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective ψ
  obtain ⟨E, _, _, _, _, _, oE, p, h1, e, h2, h3, h4, h5⟩ := exists_orientedBundle oY
    ⟨(f : Y ≃ₜ Y).toEquiv, f.2.1.1.1, f.2.1.1.2.1⟩ ⟨(h : Y ≃ₜ Y).toEquiv, h.2.1.1.1, h.2.1.1.2.1⟩
    f.2.1.1.2.2 h.2.1.1.2.2
  exact ⟨⟨E, oE, p, h1, e, h2, h3, f, h, rfl, rfl, h4, h5⟩⟩

variable (oY) in
/-- **The signature of the bundle `D(φ, ψ)` depends only on `φ` and `ψ`**, and there is such a
bundle. -/
theorem existsUnique_isSignature (φ ψ : Surface.Mod oY (∅ : Set Y)) :
    ∃! s : ℤ, ∃ D : PantsBundle oY φ ψ, Manifold.IsSignature 1 D.orientation s := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective ψ
  obtain ⟨v, hv⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oY (n := 1 + 1) (by simp)
  obtain ⟨D⟩ : Nonempty (PantsBundle oY (QuotientGroup.mk f) (QuotientGroup.mk h)) := inferInstance
  exact ⟨_, ⟨D, D.isSignature hv⟩, fun s ⟨D', h'⟩ => h'.eq_of_corners (D'.isSignature hv)⟩

variable (oY) in
/-- **Atiyah's signature cocycle** on the mapping class group of the closed oriented surface `Y`:
`d(φ, ψ)` is the signature `σ(D(φ, ψ))` of the bundle over the pair of pants with monodromies `φ`
and `ψ`, which exists and whose signature is the same for all such bundles.

See more: standard textbooks
Convention: that of `MappingClassGroup.PantsBundle` for the loops and the monodromy. -/
def atiyahCocycle (p : Surface.Mod oY (∅ : Set Y) × Surface.Mod oY (∅ : Set Y)) : ℤ :=
  Exists.choose (ExistsUnique.exists (show ∃! s : ℤ, ∃ D : PantsBundle oY p.1 p.2,
    Manifold.IsSignature 1 D.orientation s from existsUnique_isSignature oY p.1 p.2))

end MappingClassGroup
