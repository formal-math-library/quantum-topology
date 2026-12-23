import Canon.Published2.SuturedManifold.Decorated.Sanity
import Canon.Published2.SuturedManifold.ParallelTowards
import Canon.Published2.SuturedManifold.Parts.Sanity
import Canon.Surface.Curve
import Canon.Sutured.Models.BallLevels

/-!
# Tests for boundary curves parallel towards a `u`-suture

In the ball whose equator is a `u`-suture a horizontal disc off the equator has a boundary circle
that is parallel towards this suture exactly if the disc is transversely oriented upwards, towards
`R₊`; it does not matter whether the disc lies above or below the equator.  This is the orientation
for which the boundary of the disc is homologous to the suture.  Without `u`-sutures no curve is
parallel towards one.
-/

namespace Published2.SuturedManifold.ParallelTowardsTest

open scoped Manifold ContDiff
open Set Topology Manifold Sutured.Test Test

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : DecoratedSuturedManifold o} {C A : Set M}

/-- The end of a trivialising annulus is a simple closed curve. -/
theorem isSimpleClosedCurve (h : IsTrivialisingAnnulus γ C A) : Surface.IsSimpleClosedCurve C := by
  obtain ⟨-, -, i, -, e, he, -, rfl, -⟩ := h
  refine ⟨fun z => e (z, 0), he.comp (isEmbedding_prodMkLeft 0), ?_⟩
  ext x
  simp

/-- Without `u`-sutures there are no trivialising annuli. -/
theorem not_isTrivialisingAnnulus (h : γ.uSutures = ∅) : ¬ IsTrivialisingAnnulus γ C A := by
  rintro ⟨-, -, i, hi, -⟩
  simp [h] at hi

end General

noncomputable section

/-- The horizontal disc in the ball over the parallel with the parameter `c`. -/
def disc (c : ℝ) : C(ClosedBall 2, ClosedBall 3) :=
  ⟨fun x => slice (x, c), contMDiff_slice.continuous.comp (by fun_prop)⟩

/-- The transverse orientation of the disc, upwards for positive and downwards for negative `σ`. -/
def discBicollar {σ : ℝ} (hσ : σ ≠ 0) (c : ℝ) : (disc c).Bicollar where
  toFun := ⟨sliceMap σ c, (contMDiff_sliceMap σ c).continuous⟩
  isOpenEmbedding := isOpenEmbedding_sliceMap hσ c
  zero x := by simp [sliceMap, disc]

variable {c : ℝ}

theorem mem_levelCircle {s : ℝ} {p : Circle × ℝ} : band p ∈ levelCircle s ↔ p.2 = s :=
  (band_injective.mem_set_image).trans (by simp)

theorem range_suture : range (ballSutured.suture (0 : Fin 1)) = levelCircle 0 := by
  ext x
  simp only [mem_range, levelCircle, mem_image, mem_prod, mem_univ, true_and, mem_singleton_iff]
  exact ⟨fun ⟨z, h⟩ => ⟨(z, 0), rfl, h⟩, fun ⟨⟨z, t⟩, (h : t = 0), h'⟩ => ⟨z, by subst h; exact h'⟩⟩

theorem levelAnnulus_subset_positivePart (hc : 0 < c) :
    range (levelAnnulus c 0) ⊆ positivePart ballSutured := by
  rintro _ ⟨⟨z, u⟩, rfl⟩
  refine (collar_mem_positivePart ballSutured (0 : Fin 1) _).2 ?_
  show 0 ≤ c + (0 - c) * (u : ℝ)
  nlinarith [u.2.2]

theorem levelAnnulus_subset_negativePart (hc : c < 0) :
    range (levelAnnulus c 0) ⊆ negativePart ballSutured := by
  rintro _ ⟨⟨z, u⟩, rfl⟩
  refine (collar_mem_negativePart ballSutured (0 : Fin 1) _).2 ?_
  show c + (0 - c) * (u : ℝ) ≤ 0
  nlinarith [u.2.2]

/-- The part of the sphere between a parallel and the equator is a trivialising annulus. -/
theorem isTrivialisingAnnulus_ball (hc : c ≠ 0) :
    IsTrivialisingAnnulus decoratedBall (levelCircle c) (range (levelAnnulus c 0)) := by
  refine ⟨hc.lt_or_gt.symm.imp levelAnnulus_subset_positivePart levelAnnulus_subset_negativePart,
    ?_, (0 : Fin 1), trivial, levelAnnulus c 0, isEmbedding_levelAnnulus hc, rfl, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨⟨z, t⟩, ⟨-, rfl : t = c⟩, rfl⟩ h
    obtain ⟨i, z', h⟩ := (mem_sutures_iff_exists _ _).1 h
    exact hc (congrArg Prod.snd (band_injective h)).symm
  · simpa using levelAnnulus_image_end c 0 0
  · rw [show decoratedBall.suture (0 : Fin 1) = ballSutured.suture (0 : Fin 1) from rfl,
      range_suture]
    simpa using levelAnnulus_image_end c 0 1

/-- On a trivialising annulus of the parallel all other points lie on the side of the equator. -/
theorem height_of_isTrivialisingAnnulus (hc : c ≠ 0) {A : Set (ClosedBall 3)}
    (hA : IsTrivialisingAnnulus decoratedBall (levelCircle c) A) :
    (∀ x ∈ A \ levelCircle c, 0 < (bandHeight c - x.val 2) * c) ∧
      ∀ x ∈ levelCircle c, x ∈ A ∧ (𝓝[A \ levelCircle c] x).NeBot := by
  obtain ⟨hA, -, i, -, e, he, rfl, h0, h1⟩ := hA
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  have hs : ∀ p, ‖(e p).val‖ = 1 := fun p => by
    have : e p ∈ (𝓡∂ 3).boundary (ClosedBall 3) :=
      positivePart_union_negativePart ballSutured ▸ .inl (hA.elim (fun h => .inl (h ⟨p, rfl⟩))
        fun h => .inr (h ⟨p, rfl⟩))
    rwa [ClosedBall.boundary_eq] at this
  have hJ : ∀ p, e p ∉ levelCircle c ↔ p ∈ (univ : Set Circle) ×ˢ {0}ᶜ := fun p => by
    rw [← h0, he.injective.mem_set_image]
    simp
  constructor
  · have hI : IsPreconnected ({0}ᶜ : Set unitInterval) := by
      rw [show ({0}ᶜ : Set unitInterval) = Ioi 0 by ext u; simp [unitInterval.pos_iff_ne_zero]]
      exact isPreconnected_Ioi
    have hpos : 0 < (bandHeight c - (e (1, 1)).val 2) * c := by
      obtain ⟨z, hz⟩ := h1.subset ⟨(1, 1), rfl, rfl⟩
      rw [← hz, show (decoratedBall.suture i z).val 2 = bandHeight 0 from val_band_two _,
        bandHeight_zero, sub_zero]
      rcases hc.lt_or_gt with hc | hc
      · exact mul_pos_of_neg_of_neg (bandHeight_zero ▸ bandHeight_lt_iff.2 hc) hc
      · exact mul_pos (bandHeight_zero ▸ bandHeight_lt_iff.2 hc) hc
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    by_contra hneg
    obtain ⟨q, hq, hq'⟩ := (isPreconnected_univ.prod hI).intermediate_value ((hJ p).1 hp)
      (show ((1 : Circle), (1 : unitInterval)) ∈ univ ×ˢ {0}ᶜ by simp)
      (f := fun p => (bandHeight c - (e p).val 2) * c)
      ((continuous_const.sub (continuous_two.comp e.continuous)).mul continuous_const).continuousOn
      ⟨not_lt.1 hneg, hpos.le⟩
    refine (hJ q).2 hq ?_
    rw [levelCircle_eq]
    exact ⟨hs q, (sub_eq_zero.1 ((mul_eq_zero.1 hq').resolve_right hc)).symm⟩
  · intro x hx
    rw [← h0] at hx
    obtain ⟨⟨z, u⟩, rfl : u = 0, rfl⟩ := hx
    refine ⟨⟨_, rfl⟩, mem_closure_iff_nhdsWithin_neBot.1 (map_mem_closure e.continuous
      (s := (univ : Set Circle) ×ˢ {0}ᶜ) ?_ fun p hp => ⟨⟨p, rfl⟩, (hJ p).2 hp⟩)⟩
    rw [closure_prod_eq, (dense_compl_singleton (0 : unitInterval)).closure_eq]
    simp

/-- The boundary of a horizontal disc is parallel towards the equator exactly if the disc is
oriented upwards. -/
theorem isParallelTowards_disc_iff {σ : ℝ} (hσ : σ ≠ 0) (hc : c ≠ 0) :
    IsParallelTowards decoratedBall (discBicollar hσ c) (levelCircle c) ↔ 0 < σ := by
  have hx : band ((1 : Circle), c) ∈ levelCircle c := mem_levelCircle.2 rfl
  constructor
  · rintro ⟨-, A, hA, h⟩
    obtain ⟨hlt, hne⟩ := height_of_isTrivialisingAnnulus hc hA
    obtain ⟨hxA, hne⟩ := hne _ hx
    rcases h with ⟨hA', h⟩ | ⟨hA', h⟩
    · obtain ⟨_, ⟨p, hp, rfl⟩, hy⟩ := ((h _ hx).and self_mem_nhdsWithin).exists
      have h1 : 0 ≤ c := (collar_mem_positivePart ballSutured (0 : Fin 1) _).1 (hA' hxA)
      have h2 := pos_of_mul_pos_left (hlt _ hy) h1
      rw [show ((discBicollar hσ c).toFun p).val 2 = bandHeight (c + σ * p.2) from
        val_slice_height _ _, sub_pos, bandHeight_lt_iff] at h2
      exact pos_of_mul_neg_left (by linarith) (le_of_lt hp)
    · obtain ⟨_, ⟨p, hp, rfl⟩, hy⟩ := ((h _ hx).and self_mem_nhdsWithin).exists
      have h1 : c ≤ 0 := (collar_mem_negativePart ballSutured (0 : Fin 1) _).1 (hA' hxA)
      have h2 := neg_of_mul_pos_left (hlt _ hy) h1
      rw [show ((discBicollar hσ c).toFun p).val 2 = bandHeight (c + σ * p.2) from
        val_slice_height _ _, sub_neg, bandHeight_lt_iff] at h2
      exact pos_of_mul_pos_left (by linarith) (le_of_lt hp)
  · intro h
    refine ⟨?_, _, isTrivialisingAnnulus_ball hc, ?_⟩
    · rintro _ ⟨⟨z, t⟩, ⟨-, rfl : t = c⟩, rfl⟩
      exact ⟨rimPoint z, slice_rimPoint z t⟩
    · have key : ∀ y ∈ range (levelAnnulus c 0) \ levelCircle c,
          ∃ p : ClosedBall 2 × ℝ, p.2 * c < 0 ∧ (discBicollar hσ c).toFun p = y := by
        rintro _ ⟨⟨⟨z, u⟩, rfl⟩, hy⟩
        have hu : (u : ℝ) ≠ 0 := fun hu => hy ⟨(z, c), ⟨trivial, rfl⟩, by simp [levelAnnulus, hu]⟩
        refine ⟨(rimPoint z, -c * u / σ), ?_, ?_⟩
        · have := mul_pos (pow_pos (abs_pos.2 hc) 2) (lt_of_le_of_ne u.2.1 hu.symm)
          rw [sq_abs] at this
          show -c * u / σ * c < 0
          rw [div_mul_eq_mul_div, div_neg_iff]
          exact .inr ⟨by linarith, h⟩
        · refine (slice_rimPoint z _).trans (congrArg (fun t => band (z, t)) ?_)
          show c + σ * (-c * u / σ) = c + (0 - c) * u
          field_simp
          ring
      rcases hc.lt_or_gt with hc | hc
      · refine .inr ⟨levelAnnulus_subset_negativePart hc, fun x _ => ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        obtain ⟨p, hp, rfl⟩ := key y hy
        exact ⟨p, pos_of_mul_neg_left hp hc.le, rfl⟩
      · refine .inl ⟨levelAnnulus_subset_positivePart hc, fun x _ => ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        obtain ⟨p, hp, rfl⟩ := key y hy
        exact ⟨p, neg_of_mul_neg_left hp hc.le, rfl⟩

/-- Some curves have a trivialising annulus, but are not parallel towards a `u`-suture, as the
surface is not oriented in the right way. -/
theorem exists_not_isParallelTowards :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : DecoratedSuturedManifold o) (F : Type)
      (_ : TopologicalSpace F) (f : C(F, X)) (B : f.Bicollar) (C A : Set X),
      C ⊆ range f ∧ IsTrivialisingAnnulus γ C A ∧ ¬ IsParallelTowards γ B C :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, decoratedBall, _, _, disc 1,
    discBicollar (σ := -1) (by norm_num) 1, levelCircle 1, _,
    ((isParallelTowards_disc_iff one_ne_zero one_ne_zero).2 one_pos).1,
    isTrivialisingAnnulus_ball one_ne_zero,
    fun h => by linarith [(isParallelTowards_disc_iff (by norm_num) one_ne_zero).1 h]⟩

/-- The `u`-sutures matter: an annulus that ends in one of them is no longer trivialising when the
suture is not distinguished. -/
theorem exists_isTrivialisingAnnulus :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : DecoratedSuturedManifold o) (C A : Set X),
      IsTrivialisingAnnulus γ C A ∧ ¬ IsTrivialisingAnnulus ⟨γ.toSuturedManifold, ∅⟩ C A :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, decoratedBall, levelCircle 1, _,
    isTrivialisingAnnulus_ball one_ne_zero, not_isTrivialisingAnnulus rfl⟩

/-- The horizontal disc cuts the ball into the part above it and the part below it. -/
theorem disc_sides (c : ℝ) :
    (range (disc c))ᶜ ⊆ {x | bandHeight c < x.val 2} ∪ {x | x.val 2 < bandHeight c} ∧
      (discBicollar one_ne_zero c).toFun '' {p | 0 < p.2} ⊆ {x | bandHeight c < x.val 2} ∧
      (discBicollar one_ne_zero c).toFun '' {p | p.2 < 0} ⊆ {x | x.val 2 < bandHeight c} := by
  have h (p : ClosedBall 2 × ℝ) : ((discBicollar one_ne_zero c).toFun p).val 2 =
      bandHeight (c + 1 * p.2) := val_slice_height _ _
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rcases lt_trichotomy (bandHeight c) (x.val 2) with h | h | h
    · exact .inl h
    · exact (hx (exists_slice_eq_of_height h.symm)).elim
    · exact .inr h
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, h, bandHeight_lt_iff]
    linarith [hp.out]
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, h, bandHeight_lt_iff]
    linarith [hp.out]

/-- The disc meets the sphere in its rim. -/
theorem disc_inter_part {P : Set (ClosedBall 3)} (hP : P ⊆ {x | ‖x.val‖ = 1})
    (h : levelCircle c ⊆ P) : range (disc c) ∩ P = levelCircle c := by
  refine Subset.antisymm ?_ (subset_inter (fun x hx => ?_) h)
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [levelCircle_eq]
    exact ⟨hP hx, val_slice_height x c⟩
  · obtain ⟨⟨z, t⟩, ⟨-, rfl : t = c⟩, rfl⟩ := hx
    exact ⟨rimPoint z, slice_rimPoint z t⟩

theorem parts_subset_sphere :
    positivePart ballSutured ∪ negativePart ballSutured ⊆ {x | ‖x.val‖ = 1} := fun x hx => by
  have : x ∈ (𝓡∂ 3).boundary (ClosedBall 3) := positivePart_union_negativePart ballSutured ▸ .inl hx
  rwa [ClosedBall.boundary_eq] at this

/-- **The side of the annulus in `R₊`.** Some surface cuts a ball in two and has a single boundary
curve; this curve lies in the interior of `R₊` and is parallel towards a `u`-suture, and the sutures
lie on the negative side of the surface. -/
theorem exists_isParallelTowards_positivePart :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : DecoratedSuturedManifold o) (F : Type)
      (_ : TopologicalSpace F) (f : C(F, X)) (B : f.Bicollar) (C U V : Set X),
      IsParallelTowards γ B C ∧ range f ∩ positivePart γ.toSuturedManifold = C ∧
        Disjoint C (negativePart γ.toSuturedManifold) ∧ IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
        (range f)ᶜ ⊆ U ∪ V ∧ B.toFun '' {p | 0 < p.2} ⊆ U ∧ B.toFun '' {p | p.2 < 0} ⊆ V ∧
        sutures γ.toSuturedManifold ⊆ V := by
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, decoratedBall, _, _, disc 1,
    discBicollar one_ne_zero 1, levelCircle 1, _, _,
    (isParallelTowards_disc_iff one_ne_zero one_ne_zero).2 one_pos,
    disc_inter_part (subset_union_left.trans parts_subset_sphere) ?_, ?_,
    isOpen_lt continuous_const continuous_two, isOpen_lt continuous_two continuous_const,
    disjoint_left.2 fun x h h' => lt_asymm h.out h'.out, (disc_sides 1).1, (disc_sides 1).2.1,
    (disc_sides 1).2.2, ?_⟩
  · rintro _ ⟨⟨z, t⟩, ⟨-, rfl : t = 1⟩, rfl⟩
    exact (collar_mem_positivePart ballSutured (0 : Fin 1) _).2 zero_le_one
  · rw [disjoint_left]
    rintro _ ⟨⟨z, t⟩, ⟨-, rfl : t = 1⟩, rfl⟩ h
    exact absurd ((collar_mem_negativePart ballSutured (0 : Fin 1) _).1 h) (by norm_num)
  · intro x hx
    obtain ⟨i, z, rfl⟩ := (mem_sutures_iff_exists _ _).1 hx
    exact (val_band_two _).trans_lt (bandHeight_lt_iff.2 one_pos)

/-- **The side of the annulus in `R₋`.** Some surface cuts a ball in two and has a single boundary
curve; this curve lies in the interior of `R₋` and is parallel towards a `u`-suture, and the sutures
lie on the positive side of the surface. -/
theorem exists_isParallelTowards_negativePart :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : DecoratedSuturedManifold o) (F : Type)
      (_ : TopologicalSpace F) (f : C(F, X)) (B : f.Bicollar) (C U V : Set X),
      IsParallelTowards γ B C ∧ range f ∩ negativePart γ.toSuturedManifold = C ∧
        Disjoint C (positivePart γ.toSuturedManifold) ∧ IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
        (range f)ᶜ ⊆ U ∪ V ∧ B.toFun '' {p | 0 < p.2} ⊆ U ∧ B.toFun '' {p | p.2 < 0} ⊆ V ∧
        sutures γ.toSuturedManifold ⊆ U := by
  have hc : (-1 : ℝ) ≠ 0 := by norm_num
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, decoratedBall, _, _, disc (-1),
    discBicollar one_ne_zero (-1), levelCircle (-1), _, _,
    (isParallelTowards_disc_iff one_ne_zero hc).2 one_pos,
    disc_inter_part (subset_union_right.trans parts_subset_sphere) ?_, ?_,
    isOpen_lt continuous_const continuous_two, isOpen_lt continuous_two continuous_const,
    disjoint_left.2 fun x h h' => lt_asymm h.out h'.out, (disc_sides (-1)).1, (disc_sides (-1)).2.1,
    (disc_sides (-1)).2.2, ?_⟩
  · rintro _ ⟨⟨z, t⟩, ⟨-, rfl : t = -1⟩, rfl⟩
    exact (collar_mem_negativePart ballSutured (0 : Fin 1) _).2 (by norm_num)
  · rw [disjoint_left]
    rintro _ ⟨⟨z, t⟩, ⟨-, rfl : t = -1⟩, rfl⟩ h
    exact absurd ((collar_mem_positivePart ballSutured (0 : Fin 1) _).1 h) (by norm_num)
  · intro x hx
    obtain ⟨i, z, rfl⟩ := (mem_sutures_iff_exists _ _).1 hx
    exact (bandHeight_lt_iff.2 (by norm_num)).trans_eq (val_band_two _).symm

end

end Published2.SuturedManifold.ParallelTowardsTest
