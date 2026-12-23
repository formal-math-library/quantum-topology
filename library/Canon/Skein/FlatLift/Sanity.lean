/-
Tests for flat lifts.
-/
import Canon.Skein.FlatLift
import Canon.Lemmas.Export.Skein.FlatLift
import Canon.Lemmas.Skein.CircleBandPair
import Canon.Skein.Framing.Sanity

/-!
# Tests for `Skein.FramedLink.IsFlatLift`

The flat annulus around the unit circle is a flat lift of it, also at height `1`; every multicurve
of an oriented surface has a flat lift at every height, and it is isotopic to the vertical band; the vertical cylinder over the
circle is none; a flat lift determines its height and projects onto a set containing the curves.
-/

namespace Skein.FlatLiftSanity

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The curves lie under their flat lift. -/
theorem subset_image_fst {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {C : Set F} {h : ℝ}
    (hL : L.IsFlatLift C h) : C ⊆ Prod.fst '' (L : Set (F × ℝ)) := fun x hx =>
  ⟨(x, h), FramingSanity.subset_of_isFramingOf hL.1 ⟨hx, rfl⟩, rfl⟩

/-- A flat lift of a non-empty system of curves has only one height. -/
theorem height_unique {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {C D : Set F} {h k : ℝ}
    (hC : C.Nonempty) (hL : L.IsFlatLift C h) (hL' : L.IsFlatLift D k) : h = k := by
  obtain ⟨x, hx⟩ := hC
  exact (hL'.2 (FramingSanity.subset_of_isFramingOf hL.1 (show (x, h) ∈ C ×ˢ {h} from ⟨hx, rfl⟩))).2

/-- Example: the unit circle of `ℂ` has a flat lift at height `0`, which is the flat annulus. -/
theorem exists_isFlatLift_circle :
    ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ), L.IsFlatLift {z : ℂ | ‖z‖ = 1} 0 := by
  obtain ⟨L, hL, hK⟩ := FramingSanity.isFramingOf_flat_annulus
  refine ⟨L, ?_, ?_⟩
  · convert hK using 1
    ext x
    simp
  · rw [hL]
    exact fun x hx => ⟨trivial, hx.2.2⟩

/-- The cylinder `S¹ × [-1, 1]` is no flat lift of the unit circle: it stands upright. -/
theorem not_isFlatLift_cylinder (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ))
    (hL : (L : Set (ℂ × ℝ)) = {x | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) :
    ¬ L.IsFlatLift {z : ℂ | ‖z‖ = 1} 0 := fun h => by
  have hm : ((1 : ℂ), (1 : ℝ)) ∈ (L : Set (ℂ × ℝ)) := by
    rw [hL]
    simp
  exact one_ne_zero (α := ℝ) (h.2 hm).2

/-- The empty link is no flat lift of a non-empty system of curves. -/
theorem not_isFlatLift_empty [IsManifold (I.prod 𝓘(ℝ, ℝ)) ∞ (F × ℝ)] [T2Space (F × ℝ)]
    {C : Set F} (hC : C.Nonempty) (h : ℝ) :
    ¬ (∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).IsFlatLift C h := fun hL => by
  obtain ⟨x, hx⟩ := hC
  have hm : ((x, h) : F × ℝ) ∈ C ×ˢ {h} := ⟨hx, rfl⟩
  rw [(FramingSanity.isFramingOf_empty_iff _).1 hL.1] at hm
  exact hm

/-- A flat lift is isotopic through bands to the vertical band over its curves. -/
theorem exists_bandIsotopic_vertical [IsManifold I ∞ F] [T2Space F]
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {C : Set F} {h : ℝ} (hL : L.IsFlatLift C h) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 ∧ L.BandIsotopic L' :=
  Export.exists_bandIsotopic_prod_Icc_of_flat (Set.prod_singleton ▸ hL.1) hL.2

/-- Every smooth multicurve of an oriented surface has a flat lift at every height. -/
theorem exists_isFlatLift {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {D : Set S} (hD : Surface.IsSmoothMulticurve D) (h : ℝ) :
    ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), L.IsFlatLift D h := by
  obtain ⟨L, h1, h2⟩ := Export.exists_flat_framedLink o hD h
  exact ⟨L, by rwa [← Set.prod_singleton] at h2, h1⟩

/-- Example: the round annulus at height `1` is a flat lift of the unit circle to this height,
though it is wider than the circle. -/
theorem exists_isFlatLift_annulus :
    ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      (L : Set (ℂ × ℝ)) = {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2} ×ˢ {1} ∧
        L.IsFlatLift {z : ℂ | ‖z‖ = 1} 1 := by
  have hb := Export.isBandFamily_levelCopy CircleBand.isBandFamily_flat 1
  refine ⟨⟨_, 1, _, hb, rfl⟩, ?_, ⟨inferInstance, inferInstance, 1, _, hb, rfl, ?_⟩, ?_⟩
  · rw [← CircleBand.bandSet_flat]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨i, u, t, ht, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨i, u, t, ht, rfl⟩, rfl⟩
    · rintro ⟨⟨i, u, t, ht, e⟩, hy⟩
      exact ⟨i, u, t, ht, Prod.ext e (Eq.symm hy)⟩
  · ext ⟨x, y⟩
    simp only [mem_prod, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq, CircleBand.flat_zero,
      exists_const]
    constructor
    · rintro ⟨hx, rfl⟩
      have hx' : x ∈ range CircleBand.curve := by rwa [CircleBand.range_curve]
      obtain ⟨t, rfl⟩ := hx'
      exact ⟨t, rfl, rfl⟩
    · rintro ⟨t, rfl, rfl⟩
      exact ⟨CircleBand.norm_curve t, rfl⟩
  · rintro x ⟨i, s, t, -, rfl⟩
    exact ⟨trivial, rfl⟩

end Skein.FlatLiftSanity
