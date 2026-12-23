/-
Flat structures on the universal covering of a surface of finite type.
-/
import Canon.Published2.HalfTranslation.Basic
import Canon.Surface.MeasuredFoliationPair
import Canon.Topology.Covering.Deck
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Flat structures on the universal covering

A quadratic differential on a closed surface with marked points, which amounts to a transverse pair
of measured foliations, lifts to the universal covering of the surface without the marked points.
The deck transformations preserve the lifted half-translation structure, its cone points are those
over the zeros, and over the marked points it has cusps.

## Main definitions

* `Published2.HalfTranslation.FlatCovering ι π`: a flat structure on the universal covering `π` of a
  surface of finite type.
* `Published2.HalfTranslation.FlatCovering.IsStretchLift F θ Φ c`: the map `Φ` is a lift of a map
  that stretches the flat surface `S` by `c`.
* `Published2.HalfTranslation.FlatCovering.lift`: the lift of a transverse pair of foliations.
-/

open Filter Set
open scoped Topology

namespace Published2.HalfTranslation

variable {X S Sbar : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Sbar]

/-- A *flat structure on the universal covering* `π : X → S` of a surface `S` of finite type, with
`ι : S → Sbar` the inclusion in the closed surface where the punctures are filled in.  It is a
half-translation structure on `X` that every deck transformation preserves, with finitely many
orbits of cone points.  The cusps, which lie over the punctures, are flat as well: at each
puncture the natural charts have some number of prongs, here one or more.

See more: bmw-thurston-s-theorem p.3
See more: masur-minsky-geometry-complex-curves p.28 -/
structure FlatCovering (ι : S → Sbar) (π : X → S) extends FlatStructure X where
  isPuncturedSurface : ∃ g n, Surface.IsPuncturedSurface ι g n
  isCoveringMap : IsCoveringMap π
  simplyConnectedSpace : SimplyConnectedSpace X
  isStretch_deck : ∀ g ∈ deckTransformations π, toFlatStructure.IsStretch g 1
  finite_image_singular : (π '' singular).Finite
  cusps : ∀ q ∉ range ι, ∃ p, HasProngs charts (ι ∘ π) q p

/-- The homeomorphism `Φ` of the universal covering is a *lift of a stretch* of the flat surface
`S`: it stretches the flat structure `F` by `c`, and it permutes the orbits of the deck
transformations, `Φ (g x) = θ g (Φ x)` for the automorphism `θ` of their group.  For `c > 1` the map
of `S` with the lift `Φ` is pseudo-Anosov, and `c` is its stretch factor.

See more: bmw-thurston-s-theorem p.3 -/
def FlatCovering.IsStretchLift {ι : S → Sbar} {π : X → S} (F : FlatCovering ι π)
    (θ : MulAut (deckTransformations π)) (Φ : X ≃ₜ X) (c : ℝ) : Prop :=
  F.IsStretch Φ c ∧ ∀ (g : deckTransformations π) (x : X), Φ (g.1 x) = (θ g).1 (Φ x)

/-- The *lift* of a transverse pair `F` of measured foliations on a closed surface with marked
points to the universal covering `π : X → S` of the surface without them.  Its cone points are the
points over the singular points of `F` in `S`, and its natural charts are those of `F` after `π`, on
the open sets where `π` is injective.

See more: masur-minsky-geometry-complex-curves p.28 -/
def FlatCovering.lift {ι : S → Sbar} {π : X → S} (F : Surface.TransverseMeasuredFoliations ι)
    (hι : ∃ g n, Surface.IsPuncturedSurface ι g n) (hπ : IsCoveringMap π)
    (hX : SimplyConnectedSpace X) : FlatCovering ι π where
  t2Space := by
    have := F.t2Space
    have : T2Space S := F.isOpenEmbedding.isEmbedding.t2Space
    refine ⟨fun x y hxy => ?_⟩
    by_cases h : π x = π y
    · exact hπ.isSeparatedMap x y h hxy
    · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation h
      exact ⟨_, _, hU.preimage hπ.continuous, hV.preimage hπ.continuous, hx, hy, hUV.preimage π⟩
  singular := π ⁻¹' F.singular
  charts := {E | ∃ e ∈ F.charts, ∃ s : OpenPartialHomeomorph X S, ⇑s = π ∧ E = s.trans e}
  eventually_notMem_singular x := by
    have := F.t2Space
    have : T2Space S := F.isOpenEmbedding.isEmbedding.t2Space
    obtain ⟨s, hx, rfl⟩ := hπ.isLocalHomeomorph x
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [s.open_source.mem_nhds hx, (s.continuousAt hx).eventually
      ((F.finite_singular.subset (sdiff_subset (t := {s x}))).isClosed.isOpen_compl.mem_nhds
        (by simp))] with y hy hys hne hs
    exact hys ⟨hs, fun h => hne (s.injOn hy hx h)⟩
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := F.exists_chart (π x) hx
    obtain ⟨s, hxs, rfl⟩ := hπ.isLocalHomeomorph x
    exact ⟨s.trans e, ⟨e, he, s, rfl, rfl⟩, hxs, hxe⟩
  compatible := by
    rintro _ ⟨e, he, s, hs, rfl⟩ _ ⟨e', he', s', hs', rfl⟩ x ⟨hx, hx'⟩
    obtain ⟨σ, c, h⟩ := F.compatible e he e' he' (π x) ⟨hs ▸ hx.2, hs' ▸ hx'.2⟩
    refine ⟨σ, c, (hπ.continuous.continuousAt.eventually h).mono fun w hw => ?_⟩
    simpa [hs, hs'] using hw
  prongs q hq := by
    have : Nonempty S := ⟨π q⟩
    obtain ⟨p, h, -, hp, hqh, h0, hpr⟩ := F.prongs (ι (π q)) (Or.inl (mem_image_of_mem ι hq))
    obtain ⟨s, hqs, hs⟩ := hπ.isLocalHomeomorph q
    refine ⟨p, hp (mem_image_of_mem ι hq),
      s.trans ((F.isOpenEmbedding.toOpenPartialHomeomorph ι).trans h),
      ⟨hqs, mem_univ _, hs ▸ hqh⟩, by simpa [← hs] using h0, ?_⟩
    rintro _ ⟨e, he, t, ht, rfl⟩ x hx hxh
    obtain ⟨a, ha⟩ := hpr e he (π x) (ht ▸ hx.2) (hs ▸ hxh.2.2)
    refine ⟨a, (hπ.continuous.continuousAt.eventually ha).mono fun w hw => ?_⟩
    simpa [← hs, ht] using hw
  isPuncturedSurface := hι
  isCoveringMap := hπ
  simplyConnectedSpace := hX
  isStretch_deck g hg := by
    have hπg : ∀ x, π (g x) = π x := fun x => congrFun hg x
    constructor
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        show π (g x) ∈ F.singular
        rw [hπg]
        exact hx
      · intro hy
        refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
        show π (g.symm y) ∈ F.singular
        rw [← hπg, g.apply_symm_apply]
        exact hy
    · rintro _ ⟨e, he, s, hs, rfl⟩ _ ⟨e', he', s', hs', rfl⟩ x hx hx'
      obtain ⟨σ, c, h⟩ := F.compatible e he e' he' (π x) ⟨hs ▸ hx.2, hπg x ▸ hs' ▸ hx'.2⟩
      refine ⟨σ, c, (hπ.continuous.continuousAt.eventually h).mono fun w hw => ?_⟩
      simpa [hs, hs', hπg] using hw
  finite_image_singular := F.finite_singular.subset (image_preimage_subset π _)
  cusps q hq := by
    obtain ⟨p, h, -, -, hqh, h0, hpr⟩ := F.prongs q (Or.inr hq)
    refine ⟨p, h, hqh, h0, ?_⟩
    rintro _ ⟨e, he, t, ht, rfl⟩ x hx hxh
    obtain ⟨a, ha⟩ := hpr e he (π x) (ht ▸ hx.2) hxh
    refine ⟨a, (hπ.continuous.continuousAt.eventually ha).mono fun w hw => ?_⟩
    simpa [ht] using hw

end Published2.HalfTranslation
