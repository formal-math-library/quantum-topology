import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Ends
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabScale

/-!
# Diagrams containing a copy of a diagram in a slab

A diagram contains a copy of another in the slab between two levels when its part there is the
other squeezed into the slab and, just outside, it is vertical over the points of the other's
objects. The halves of a stacked diagram are such slabs.

## Main definitions

* `Canon.SkeinDiagram.IsSlabCopy`.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Z' : SkeinObject V I S}

/-- A decorated point is over one of the points of `Z`, with its framing. -/
def IsOnLine (Z : SkeinObject V I S) (d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) : Prop :=
  ∃ j, d.framed.proj.1 = (Z.point j).proj ∧
    (d.framed.2 : E × ℝ) = (((Z.point j).2 : E), 0)

/-- The part of `U` between the heights `a` and `b` is `T` squeezed between them, and next to
this slab `U` is vertical over the points of the objects of `T`. -/
structure IsSlabCopy (U : SkeinDiagram X' Z') (T : SkeinDiagram X Y) (a b : ℝ) : Prop where
  nonneg : 0 ≤ a
  lt : a < b
  le_one : b ≤ 1
  picture_eq : U.picture.restrict {z | z.2 ∈ Icc a b} = T.picture.map (slabScale a b)
  below : ∃ ε > 0, ∀ d ∈ U.picture.ribbons, d.framed.proj.2 ∈ Icc (a - ε) a → IsOnLine X d
  above : ∃ ε > 0, ∀ d ∈ U.picture.ribbons, d.framed.proj.2 ∈ Icc b (b + ε) → IsOnLine Y d

namespace IsSlabCopy

variable {U : SkeinDiagram X' Z'} {T : SkeinDiagram X Y} {a b : ℝ} (h : IsSlabCopy U T a b)
include h

omit [FiniteDimensional ℝ E] in
/-- A point of `U` in the slab is the image of one of `T`, with its decoration. -/
lemma exists_strand {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e)
    (hh : (U.graph.curve e t).2 ∈ Icc a b) :
    ∃ σ, ∃ u ∈ T.graph.domain σ,
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) (T.graph.band σ u) =
          U.graph.band e t ∧
        T.graph.strandColour σ = U.graph.strandColour e ∧
        ∃ r : ℝ, 0 < r ∧ (U.graph.velocity e t : E × ℝ) =
          r • mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) (T.graph.curve σ u)
            (T.graph.velocity σ u) := by
  have hm : ((U.graph.band e t, ⟨U.graph.curve e t, (1 : ℝ) • U.graph.velocity e t⟩,
      U.graph.strandColour e) : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) ∈
        (U.picture.restrict {z | z.2 ∈ Icc a b}).ribbons :=
    ⟨⟨e, t, ht, 1, one_pos, rfl⟩, hh⟩
  rw [h.picture_eq] at hm
  obtain ⟨_, ⟨σ, u, hu, r, hr, rfl⟩, he⟩ := hm
  have hv := congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => (d.2.1.2 : E × ℝ)) he
  refine ⟨σ, u, hu, congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => d.1) he,
    congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => d.2.2) he, r, hr, ?_⟩
  refine ((one_smul ℝ (U.graph.velocity e t : E × ℝ)).symm.trans hv.symm).trans ?_
  exact map_smul (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) (T.graph.curve σ u)) r
    (T.graph.velocity σ u)

omit [FiniteDimensional ℝ E] in
/-- Every point of `T` is seen in `U`. -/
lemma exists_strand_rev {σ : T.graph.Strand} {u : ℝ} (hu : u ∈ T.graph.domain σ) :
    ∃ e, ∃ t ∈ U.graph.domain e,
      U.graph.curve e t = slabScale a b (T.graph.curve σ u) ∧
        U.graph.strandColour e = T.graph.strandColour σ := by
  have hm : ((tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) (T.graph.band σ u),
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b)
        ⟨T.graph.curve σ u, (1 : ℝ) • T.graph.velocity σ u⟩, T.graph.strandColour σ) :
          RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) ∈ (T.picture.map (slabScale a b)).ribbons :=
    ⟨_, ⟨σ, u, hu, 1, one_pos, rfl⟩, rfl⟩
  rw [← h.picture_eq] at hm
  obtain ⟨⟨e, t, ht, r, hr, he⟩, -⟩ := hm
  exact ⟨e, t, ht,
    (congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => d.1.proj) he).symm,
    (congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => d.2.2) he).symm⟩

omit [FiniteDimensional ℝ E] in
/-- The slab holds exactly the images of the points of `T`. -/
lemma mem_iff_exists {e : U.graph.Strand} {t : ℝ} (ht : t ∈ U.graph.domain e) :
    (U.graph.curve e t).2 ∈ Icc a b ↔
      ∃ σ, ∃ u ∈ T.graph.domain σ, slabScale a b (T.graph.curve σ u) = U.graph.curve e t := by
  refine ⟨fun hh => ?_, fun ⟨σ, u, hu, he⟩ => ?_⟩
  · obtain ⟨σ, u, hu, hb, -⟩ := h.exists_strand ht hh
    exact ⟨σ, u, hu, congrArg Bundle.TotalSpace.proj hb⟩
  · obtain ⟨η, hη⟩ := T.collar
    rw [← he, slabScale_snd_mem_Icc_iff h.lt]
    exact IsCollarWidth.height_mem (T := T) hη σ hu

omit [FiniteDimensional ℝ E] in
/-- A coupon of `U` is the image of one of `T` or misses the slab. -/
lemma coupon_cases (c : Fin U.graph.numCoupons) :
    (∃ c₀, U.graph.label c = T.graph.label c₀ ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, U.graph.coupon c p = slabScale a b (T.graph.coupon c₀ p)) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (U.graph.coupon c p).2 ∉ Icc a b := by
  refine or_iff_not_imp_right.2 fun hn => ?_
  push Not at hn
  obtain ⟨p, hp, hh⟩ := hn
  have hm : ((fun q : Icc (0 : ℝ × ℝ) 1 => U.graph.coupon c q, U.graph.label c) :
      (Icc (0 : ℝ × ℝ) 1 → S × ℝ) × CouponLabel V (CouponColour V)) ∈
        (U.picture.restrict {z | z.2 ∈ Icc a b}).coupons := ⟨⟨c, rfl⟩, ⟨p, hp⟩, hh⟩
  rw [h.picture_eq] at hm
  obtain ⟨_, ⟨c₀, rfl⟩, he⟩ := hm
  exact ⟨c₀, (congrArg Prod.snd he).symm,
    fun q hq => (congrFun (congrArg Prod.fst he) ⟨q, hq⟩).symm⟩

omit [FiniteDimensional ℝ E] in
/-- Every coupon of `T` is seen in `U`. -/
lemma exists_coupon_rev (c₀ : Fin T.graph.numCoupons) :
    ∃ c, U.graph.label c = T.graph.label c₀ ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, U.graph.coupon c p = slabScale a b (T.graph.coupon c₀ p) := by
  have hm : ((slabScale a b ∘ fun q : Icc (0 : ℝ × ℝ) 1 => T.graph.coupon c₀ q,
      T.graph.label c₀) : (Icc (0 : ℝ × ℝ) 1 → S × ℝ) × CouponLabel V (CouponColour V)) ∈
        (T.picture.map (slabScale a b) :
          RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)).coupons := ⟨_, ⟨c₀, rfl⟩, rfl⟩
  rw [← h.picture_eq] at hm
  obtain ⟨⟨c, hc⟩, -⟩ := hm
  exact ⟨c, congrArg Prod.snd hc, fun q hq => congrFun (congrArg Prod.fst hc) ⟨q, hq⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Just below the slab a strand is on one of the lines under it, and just above on one above. -/
lemma exists_band_eq_of_near : ∃ ε > 0, ∀ (e : U.graph.Strand) (t : ℝ), t ∈ U.graph.domain e →
    ((U.graph.curve e t).2 ∈ Icc (a - ε) a → ∃ j, (U.graph.curve e t).1 = (X.point j).proj ∧
      U.graph.band e t = (⟨((X.point j).proj, (U.graph.curve e t).2),
        (((X.point j).2 : E), (0 : ℝ))⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))) ∧
    ((U.graph.curve e t).2 ∈ Icc b (b + ε) → ∃ j, (U.graph.curve e t).1 = (Y.point j).proj ∧
      U.graph.band e t = (⟨((Y.point j).proj, (U.graph.curve e t).2),
        (((Y.point j).2 : E), (0 : ℝ))⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))) := by
  obtain ⟨ε₁, hε₁, hX⟩ := h.below
  obtain ⟨ε₂, hε₂, hY⟩ := h.above
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun e t ht => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · obtain ⟨j, h1, h2⟩ := hX (U.graph.band e t, ⟨U.graph.curve e t, (1 : ℝ) • U.graph.velocity e t⟩,
      U.graph.strandColour e) ⟨e, t, ht, 1, one_pos, rfl⟩
      ⟨le_trans (by linarith [min_le_left ε₁ ε₂]) hh.1, hh.2⟩
    exact ⟨j, h1, Bundle.TotalSpace.ext (Prod.ext h1 rfl) (heq_of_eq h2)⟩
  · obtain ⟨j, h1, h2⟩ := hY (U.graph.band e t, ⟨U.graph.curve e t, (1 : ℝ) • U.graph.velocity e t⟩,
      U.graph.strandColour e) ⟨e, t, ht, 1, one_pos, rfl⟩
      ⟨hh.1, hh.2.trans (by linarith [min_le_right ε₁ ε₂])⟩
    exact ⟨j, h1, Bundle.TotalSpace.ext (Prod.ext h1 rfl) (heq_of_eq h2)⟩

end IsSlabCopy

end Canon.SkeinDiagram

end
