/-
The chart of the column of an arc and the families of handle cobordisms in it.
-/
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Tubes
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Verticals
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square

/-!
# Handle cobordisms differing on the arc

The chart of the column of the arc of a handle space is a positive embedding of a neighbourhood
of the column.  So handle cobordisms on one space with different expressions on the arc are a
cube family in it.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.injOn_arcMap`,
  `IsHandleMap.preservesAt_arcChart`.
* `BordismPresentation.ModularFunctor.IsHandleMap.isCubeFamily`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter

noncomputable section

universe w v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}

/-- The domain of the chart of the column. -/
def arcDomain (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  arcPlace r ⁻¹' (ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 2)

/-- It is open. -/
theorem isOpen_arcDomain (r : ℝ) : IsOpen (arcDomain r) :=
  (isOpen_ball.prod isOpen_Ioo).preimage (contDiff_arcPlace r).continuous

namespace IsHandleMap

variable (hq : IsHandleMap G X Y B q r)
include hq

/-- The coordinates about the arc are injective. -/
theorem injOn_arcMap : InjOn (arcMap X a b q) (ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 2) := by
  have hm : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) r → z ∈ closedBall (0 : ℂ) 1 := fun hz =>
    ball_subset_closedBall (ball_subset_ball (hq.radius_le.trans (by norm_num)) hz)
  have hm' : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) r → seamReflection z ∈ ball (0 : ℂ) r := fun hz =>
    mem_ball_zero_iff.2 ((norm_seamReflection _).trans_lt (mem_ball_zero_iff.1 hz))
  rintro ⟨z, u⟩ ⟨hz, hu⟩ ⟨z', u'⟩ ⟨hz', hu'⟩ h
  simp only [arcMap] at h
  split_ifs at h with h1 h2 h2
  · rcases (hq.eq_iff _ ⟨mem_univ _, hu.1.le, h1⟩ _ ⟨mem_univ _, hu'.1.le, h2⟩).1 h with
      he | ⟨-, -, he⟩
    · obtain ⟨hx, rfl⟩ := Prod.mk.inj he
      obtain ⟨-, rfl⟩ := X.disc_inj (hm hz) (hm hz') hx
      rfl
    · rcases he with ⟨w, hw, -, hy⟩ | ⟨w, hw, -, hy⟩
      · exact absurd (X.disc_inj (hm hz') (
          mem_closedBall_zero_iff.2 ((norm_seamReflection w).trans_le
            (mem_closedBall_zero_iff.1 hw))) hy).1 G.ne
      · exact absurd (X.disc_inj (hm hz)
          (mem_closedBall_zero_iff.2 ((norm_seamReflection w).trans_le
          (mem_closedBall_zero_iff.1 hw))) hy).1 G.ne
  · rcases (hq.eq_iff _ ⟨mem_univ _, hu.1.le, h1⟩ _ ⟨mem_univ _, by
        constructor <;> linarith [hu'.2, not_le.1 h2]⟩).1 h with he | ⟨-, hb, -⟩
    · exact absurd (X.disc_inj (hm hz) (hm (hm' hz')) (Prod.mk.inj he).1).1 G.ne
    · exact absurd (show 2 - u' = 1 from hb) (by linarith [not_le.1 h2])
  · rcases (hq.eq_iff _ ⟨mem_univ _, by constructor <;> linarith [hu.2, not_le.1 h1]⟩ _
        ⟨mem_univ _, hu'.1.le, h2⟩).1 h with he | ⟨hb, -, -⟩
    · exact absurd (X.disc_inj (hm hz') (hm (hm' hz)) (Prod.mk.inj he).1.symm).1 G.ne
    · exact absurd (show 2 - u = 1 from hb) (by linarith [not_le.1 h1])
  · rcases (hq.eq_iff _ ⟨mem_univ _, by constructor <;> linarith [hu.2, not_le.1 h1]⟩ _
        ⟨mem_univ _, by constructor <;> linarith [hu'.2, not_le.1 h2]⟩).1 h with he | ⟨hb, -, -⟩
    · obtain ⟨hx, hu2⟩ := Prod.mk.inj he
      obtain ⟨-, hzz⟩ := X.disc_inj (hm (hm' hz)) (hm (hm' hz')) hx
      refine Prod.ext ((starRingEnd ℂ).injective ?_) (by simpa using hu2)
      simpa [seamReflection] using hzz
    · exact absurd (show 2 - u = 1 from hb) (by linarith [not_le.1 h1])

/-- The chart of the column is injective on its domain. -/
theorem injOn_arcChart : InjOn (arcChart X a b q r) (arcDomain r) := by
  refine hq.injOn_arcMap.comp (fun p _ p' _ h => ?_) fun p hp => hp
  have hl : r / 4 ≠ 0 := by linarith [hq.radius_pos]
  rw [arcPlace_eq_tubePlace] at h
  exact (tubeDiffeo (1 / 2, 1 / 2) (3 / 4) hl (by norm_num : (1 / 2 : ℝ) ≠ 0)).injective h

/-- The chart of the column preserves orientation. -/
theorem preservesAt_arcChart {p : ℝ × ℝ × ℝ} (hp : p ∈ arcDomain r) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt B.orientation
      (arcChart X a b q r) p := by
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  rw [arcChart, arcPlace_eq_tubePlace]
  rw [arcDomain, arcPlace_eq_tubePlace] at hp
  refine preservesAt_tube (i := a) hq.radius_pos two_pos (lt_min hδ one_pos) hq.regular_arc
    (fun z hz u hu => ?_) (by linarith [hq.radius_pos]) (by norm_num) _ _ hp
  rw [arcMap, if_pos (hu.2.le.trans (min_le_right _ _))]
  exact hin a z hz u ⟨hu.1.le, hu.2.trans_le (min_le_left _ _)⟩

end IsHandleMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The verticals of a handle cobordism avoid the column of its arc. -/
theorem IsHandleMap.notMem_column_of_mem_verticals (hq : IsHandleMap G X Y B q r)
    {lS : S.index → C} {V V' : C}
    {z : Σ x : B.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ (verticalPart ((fun i => X.mark i (lS i)) '' range G.keep) (Ioo 0 1)
        (fun t x => q (x, t)) ⊔
      verticalPart {X.mark a V, X.mark b V'} (Ioc 0 (1 / 4)) fun t x => q (x, t)).1) :
    z.1 ∉ arcChart X a b q r '' columnSlab := by
  rintro ⟨p, hp, he⟩
  have hpl := arcPlace_mem hq.radius_pos (columnSlab_subset_column hp)
  have hu : 1 / 4 < (arcPlace r p).2 ∧ (arcPlace r p).2 < 7 / 4 := by
    constructor <;> simp only [arcPlace] <;> linarith [hp.2.1, hp.2.2]
  have hm : (arcPlace r p).1 ∈ closedBall (0 : ℂ) 1 :=
    ball_subset_closedBall (ball_subset_ball (hq.radius_le.trans (by norm_num)) hpl.1)
  have hm' : seamReflection (arcPlace r p).1 ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 ((norm_seamReflection _).trans_le (mem_closedBall_zero_iff.1 hm))
  -- the point of the column as a point of one of the two discs at a height in `(1/4, 1]`
  obtain ⟨i, w, hi, hw, h, hh, hzi⟩ : ∃ i w, (i = a ∨ i = b) ∧ w ∈ closedBall (0 : ℂ) 1 ∧
      ∃ h ∈ Ioc (1 / 4 : ℝ) 1, z.1 = q (X.disc i w, h) := by
    rw [← he, arcChart, Function.comp_apply, arcMap]
    split_ifs with h1
    · exact ⟨a, _, Or.inl rfl, hm, _, ⟨hu.1, h1⟩, rfl⟩
    · exact ⟨b, _, Or.inr rfl, hm', _, ⟨by linarith [hu.2], by linarith [not_le.1 h1]⟩, rfl⟩
  rcases hz with ⟨_, ⟨k, ⟨j, rfl⟩, rfl⟩, t, ht, c, -, d, -, e, rfl⟩ |
    ⟨m, hmk, t, ht, c, -, d, -, e, rfl⟩
  · rcases (hq.eq_iff _ ⟨mem_univ _, ht.1.le, ht.2.le⟩ _
      ⟨mem_univ _, (by linarith [hh.1] : (0 : ℝ) ≤ h), hh.2⟩).1 hzi with heq | ⟨ht1, -, -⟩
    · obtain ⟨rfl, -⟩ := X.disc_inj (mem_closedBall_self zero_le_one) hw (Prod.mk.inj heq).1
      have hk : G.keep j ∈ range G.keep := ⟨j, rfl⟩
      rw [G.range_keep, mem_compl_iff, mem_insert_iff, mem_singleton_iff] at hk
      exact hk hi
    · exact absurd ht1 ht.2.ne
  · rcases (hq.eq_iff _ ⟨mem_univ _, ht.1.le, (by linarith [ht.2] : t ≤ 1)⟩ _
      ⟨mem_univ _, (by linarith [hh.1] : (0 : ℝ) ≤ h), hh.2⟩).1 hzi with heq | ⟨ht1, -, -⟩
    · have := (Prod.mk.inj heq).2
      linarith [ht.2, hh.1]
    · linarith [ht.2, show t = 1 from ht1]

/-- **Handle cobordisms on one space are a cube family in the column of the arc.** -/
theorem IsHandleMap.isCubeFamily (hq : IsHandleMap G X Y B q (1 / 4)) {lS : S.index → C}
    {l : T.index → C} {V V' : C} {ι : Type w}
    {E : ι → RibbonDiagramB C (.of (V, true)) (.of (V', false))}
    {W : ι → DecoratedCobordism (X.decorate lS) (Y.decorate l)}
    (hW : ∀ i, ∃ ψ : (W i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (W i).toBordismB B ψ ∧ (W i).weight = 0 ∧
        (W i).graph.figure.map ψ = handleFigure X a b q (range G.keep) lS (1 / 4) (E i)) :
    IsCubeFamily W E := by
  refine ⟨B, arcChart X a b q (1 / 4), arcDomain (1 / 4), _, 0, isOpen_arcDomain _,
    fun p hp => arcPlace_mem hq.radius_pos hp, fun p hp => ?_, hq.injOn_arcChart,
    fun p hp => hq.preservesAt_arcChart hp,
    fun z hz => hq.notMem_column_of_mem_verticals hz, ?_, hW⟩
  · exact (ContMDiffAt.comp p ((hq.regular_arc _ hp).contMDiffAt.of_le le_rfl)
      (contDiff_arcPlace _).contDiffAt.contMDiffAt).contMDiffWithinAt
  · rintro w (hw | hw) <;> exact absurd hw (notMem_empty w)

end BordismPresentation.ModularFunctor

end
