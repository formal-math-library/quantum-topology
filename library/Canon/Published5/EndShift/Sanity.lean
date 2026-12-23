/-
Tests for tangles with their ends moved off the marked points.
-/
import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Published5.EndShift.HalfPlane
import Canon.Lemmas.Published5.EndShift.Push
import Canon.Published5.EndShift

/-!
# Tests for the moved ends

* Every marked surface has exactly one punctured surface.  It is the interior if no point is marked,
  and the complement of the marked points if every boundary component has one.
* The ends of every tangle can be moved off the marked points, and the result is unique up to
  isotopy.  The heights of the points do not change.
* In the half-plane the ends move down the boundary line, and up for the opposite orientation.  The
  U-turn between two marked points becomes an arc between two edges.
* There is at most one linear map that moves the ends, and it is a homomorphism of algebras; without
  marked points it exists.
-/

namespace Published5.EndShift

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.HalfPlaneBoundary Skein.MarkedHalfPlane MixedLemmas.Skein Export

section Punctured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {P : Set S}
  {U V : TopologicalSpace.Opens S} {x : S}

/-- The boundary points of the punctured surface are the unmarked points of the boundary components
with marked points. -/
theorem mem_iff_of_isPuncturedSurface (h : IsPuncturedSurface P U) (hx : x ∈ (𝓡∂ 2).boundary S) :
    x ∈ U ↔ x ∉ P ∧ (connectedComponentIn ((𝓡∂ 2).boundary S) x ∩ P).Nonempty := by
  have h1 : x ∉ U ↔ x ∈ P ∪ {x ∈ (𝓡∂ 2).boundary S |
      Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) P} := by
    rw [← h.compl_eq]
    rfl
  rw [← not_iff_not, h1, mem_union, mem_ofPred_eq, not_and_or, not_not, not_nonempty_iff_eq_empty,
    disjoint_iff_inter_eq_empty]
  exact or_congr Iff.rfl (and_iff_right hx)

/-- A punctured surface in the sense of the lemmas. -/
theorem isPunctured_of_isPuncturedSurface (h : IsPuncturedSurface P U) : IsPunctured P U := by
  have key : ∀ x ∉ U, x ∈ P ∪ {x ∈ (𝓡∂ 2).boundary S |
      Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) P} := fun x hx => h.compl_eq.subset hx
  refine ⟨h.finite, fun x hx => h.compl_eq.symm.subset (Or.inl hx), fun x hx => ?_,
    fun x hx hP => ?_⟩
  · exact (key x hx).elim (fun hP => h.subset_boundary hP) fun h => h.1
  · exact ((key x hx).resolve_left hP).2.symm

/-- The interior points of the surface lie in the punctured surface. -/
theorem mem_of_isPuncturedSurface (h : IsPuncturedSurface P U) (hx : (𝓡∂ 2).IsInteriorPoint x) :
    x ∈ U :=
  (isPunctured_of_isPuncturedSurface h).mem_of_isInteriorPoint x hx

/-- The marked points determine the punctured surface. -/
theorem eq_of_isPuncturedSurface (h : IsPuncturedSurface P U) (h' : IsPuncturedSurface P V) :
    U = V :=
  SetLike.coe_injective (compl_injective (h.compl_eq.trans h'.compl_eq.symm))

/-- **Every marked surface has a punctured surface.** -/
theorem exists_isPuncturedSurface [T2Space S] [IsManifold (𝓡∂ 2) 1 S] (hP : P.Finite)
    (hb : P ⊆ (𝓡∂ 2).boundary S) : ∃ U, IsPuncturedSurface P U :=
  ⟨⟨_, isOpen_compl_union_disjoint hP hb⟩, hP, hb, compl_compl _⟩

/-- If every boundary component has a marked point, only the marked points are missing. -/
theorem isPuncturedSurface_iff_of_nonempty (hP : P.Finite) (hb : P ⊆ (𝓡∂ 2).boundary S)
    (hc : ∀ x ∈ (𝓡∂ 2).boundary S, (connectedComponentIn ((𝓡∂ 2).boundary S) x ∩ P).Nonempty) :
    IsPuncturedSurface P U ↔ (U : Set S) = Pᶜ := by
  have h1 : {x ∈ (𝓡∂ 2).boundary S | Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) P} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => not_disjoint_iff_nonempty_inter.2 (hc x hx.1) hx.2
  refine ⟨fun h => compl_injective (h.compl_eq.trans ?_), fun h => ⟨hP, hb, ?_⟩⟩
  · rw [h1, union_empty, compl_compl]
  · rw [h1, union_empty, h, compl_compl]

/-- Without marked points the punctured surface is the interior of the surface. -/
theorem isPuncturedSurface_empty_iff :
    IsPuncturedSurface ∅ U ↔ (U : Set S) = (𝓡∂ 2).interior S := by
  have h1 : (∅ ∪ {x ∈ (𝓡∂ 2).boundary S |
      Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) ∅}) = ((𝓡∂ 2).interior S)ᶜ := by
    simp only [disjoint_empty, and_true, ofPred_mem_eq, empty_union]
    exact ((𝓡∂ 2).compl_interior).symm
  exact ⟨fun h => compl_injective (h.compl_eq.trans h1), fun h =>
    ⟨finite_empty, empty_subset _, (congrArg _ h).trans h1.symm⟩⟩

end Punctured

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S}
  {U : TopologicalSpace.Opens S}
  {Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)}

/-- A push moves the marked points forward. -/
theorem movesForward_of_isEndPush (h : IsEndPush o P Φ) : MovesForward o P Φ := by
  obtain ⟨h1, h0, ψ, hψ, hd, -, hb⟩ := h
  refine ⟨h1, h0, fun b hbP t ht hP => ?_, fun b hbP => ⟨ψ ⟨b, hbP⟩, (hψ _).1, (hψ _).2, ?_⟩⟩
  · obtain ⟨y, hy, hy0, hy1, hyt⟩ := hb ⟨b, hbP⟩ t ht
    have hyt' : (Φ (t, b)).2 = ψ ⟨b, hbP⟩ y := congrArg Prod.snd hyt
    have h00 : bpt 0 ∈ standardHalfDisc := bpt_mem_standardHalfDisc (by simp)
    rw [bpt_eq_halfPoint, show RelFibred.halfPoint 0 0 = 0 from RelFibred.halfPoint_eta 0] at h00
    have h2 : (⟨_, hP⟩ : P) = ⟨b, hbP⟩ := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨0, h00, (hψ ⟨_, hP⟩).2⟩ ⟨y, hy, hyt'.symm⟩
    have h3 : ψ ⟨b, hbP⟩ y = ψ ⟨b, hbP⟩ 0 :=
      hyt'.symm.trans ((congrArg Subtype.val h2).trans (hψ ⟨b, hbP⟩).2.symm)
    rw [(hψ _).1.2.2.1 hy h00 h3] at hy1
    exact lt_irrefl _ hy1
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    obtain ⟨y, hy, hy0, hy1, hyt⟩ := hb ⟨b, hbP⟩ t ht
    exact ⟨y, hy, hy0, hy1, (congrArg Prod.snd hyt).symm⟩

variable {T T₁ : MarkedTangle (𝓡∂ 2) P} {T' T₁' : StatedSurfaceTangle (𝓡∂ 2) U}

/-- The heights of the points do not change. -/
theorem image_snd_eq_of_isEndShift (h : IsEndShift o T T') :
    Prod.snd '' T'.1.1 = Prod.snd '' T.1.1 := by
  obtain ⟨-, -, Φ, -, he⟩ := h
  have := congrArg (Prod.snd '' ·) he
  simpa only [image_image] using this

/-- With a marked point, the tangle with moved ends is no tangle of the whole surface. -/
theorem not_isEndShift_top (hP : P.Nonempty) (T : MarkedTangle (𝓡∂ 2) P)
    (T' : StatedSurfaceTangle (𝓡∂ 2) (⊤ : TopologicalSpace.Opens S)) : ¬ IsEndShift o T T' :=
  fun h => (isPunctured_of_isPuncturedSurface h.1).notMem _ hP.some_mem trivial

variable [T2Space S]

/-- **The ends of every tangle can be moved off the marked points.** -/
theorem exists_isEndShift (o : Manifold.Orientation (𝓡∂ 2) S) (hU : IsPuncturedSurface P U)
    (T : MarkedTangle (𝓡∂ 2) P) : ∃ T' : StatedSurfaceTangle (𝓡∂ 2) U, IsEndShift o T T' := by
  obtain ⟨Φ, hΦ, h⟩ := exists_push o (isPunctured_of_isPuncturedSurface hU)
  obtain ⟨T', hT', he⟩ := h T
  exact ⟨T', hU, hT', Φ, hΦ, he⟩

/-- **The tangle with moved ends is unique up to isotopy**, and isotopic tangles give isotopic
ones. -/
theorem isotopicB_of_isEndShift (hT : T.IsotopicB T₁) (h : IsEndShift o T T')
    (h₁ : IsEndShift o T₁ T₁') : T'.IsotopicB T₁' := by
  obtain ⟨hU, hp, Φ, hΦ, he⟩ := h
  obtain ⟨-, hp₁, Ψ, hΨ, he₁⟩ := h₁
  exact (movesForward_of_isEndPush hΦ).isotopicB (isPunctured_of_isPuncturedSurface hU)
    (movesForward_of_isEndPush hΨ) hT hp hp₁ he he₁

/-- Moving the ends is compatible with stacking tangles. -/
theorem exists_isEndShift_stack (o : Manifold.Orientation (𝓡∂ 2) S) (hU : IsPuncturedSurface P U)
    (T₁ T₂ : MarkedTangle (𝓡∂ 2) P) : ∃ T₁' T₂' : StatedSurfaceTangle (𝓡∂ 2) U,
      IsEndShift o T₁ T₁' ∧ IsEndShift o T₂ T₂' ∧
        IsEndShift o (T₁.stack T₂) (T₁'.stack T₂') := by
  obtain ⟨Φ, hΦ, h⟩ := exists_push o (isPunctured_of_isPuncturedSurface hU)
  obtain ⟨T₁', h₁, e₁⟩ := h T₁
  obtain ⟨T₂', h₂, e₂⟩ := h T₂
  refine ⟨T₁', T₂', ⟨hU, h₁, Φ, hΦ, e₁⟩, ⟨hU, h₂, Φ, hΦ, e₂⟩, hU, ?_, Φ, hΦ, ?_⟩
  · change _ '' T₁'.1.2 (-1) ∪ _ '' T₂'.1.2 (-1) = ∅
    rw [show T₁'.1.2 (-1) = ∅ from h₁, show T₂'.1.2 (-1) = ∅ from h₂, image_empty, image_empty,
      union_empty]
  · have key : ∀ (g : ℝ → ℝ) {A : Set (U × ℝ)} {B : Set (S × ℝ)},
        (fun p : U × ℝ => ((p.1 : S), p.2)) '' A = (fun p : S × ℝ => ((Φ (1, p.1)).2, p.2)) '' B →
        (fun p : U × ℝ => ((p.1 : S), p.2)) '' (Prod.map id g '' A) =
          (fun p : S × ℝ => ((Φ (1, p.1)).2, p.2)) '' (Prod.map id g '' B) := by
      intro g A B e
      have h := congrArg (Prod.map id g '' ·) e
      beta_reduce at h
      rw [image_image, image_image] at h ⊢
      exact h
    change _ '' (_ ∪ _) = _ '' (_ ∪ _)
    rw [image_union, image_union, key _ e₁, key _ e₂]

/-- The tangle with moved ends is a shifted lift in the wider sense of `Export.IsShiftedLift`, where
the whole tangle may move. -/
theorem isShiftedLift_of_isEndShift {T : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ}
    (h : IsEndShift o T T') : Export.IsShiftedLift o T T' := by
  obtain ⟨hU', hp, Φ, hΦ, he⟩ := h
  have hU := isPunctured_of_isPuncturedSurface hU'
  have hf := movesForward_of_isEndPush hΦ
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts o hU.finite fun x hx => hU.mem_boundary x (hU.notMem x hx)
  obtain ⟨n, m, c, a, σ, hc, hB, -⟩ := T.2
  have hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S => (Φ p).2 :=
    contMDiff_snd.comp Φ.contMDiff
  have h0 : ∀ {X : Type} (f : X → S × ℝ), Prod.map (fun x => (Φ (0, x)).2) id ∘ f = f := fun f =>
    funext fun x => Prod.ext (congrArg Prod.snd (hf.zero _)) rfl
  have hpar : ∀ u ∈ Ioc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S)
      (fun i => Prod.map (fun x => (Φ (u, x)).2) id ∘ c i)
      (fun j => Prod.map (fun x => (Φ (u, x)).2) id ∘ a j) := fun u hu => by
    have h := isEndMove_forward (U := U) (κ := κ) hf hf 0 u fun i => by
      rw [hf.zero]
      exact forward_mem_edgeAfter hU hκ hf i hu
    simp only [hf.zero] at h
    exact isTangleParam_of_isEndMove hU hκ (hχ.comp (contMDiff_const.prodMk contMDiff_id)) h hc
  refine ⟨hp, n, m, fun u i => Prod.map (fun x => (Φ (u, x)).2) id ∘ c i,
    fun u j => Prod.map (fun x => (Φ (u, x)).2) id ∘ a j, ⟨fun i => ?_, fun j => ?_⟩, ?_, ?_,
    fun u hu => ⟨hpar u hu, fun p hp => ?_⟩, fun j t ht => ⟨?_, fun _ _ _ _ => rfl⟩, ?_⟩
  · have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ => c i p.2 :=
      (hc.1.1.1 i).comp contDiff_snd.contMDiff
    exact (hχ.comp (contDiff_fst.contMDiff.prodMk (contMDiff_fst.comp h2))).prodMk
      (contMDiff_snd.comp h2)
  · have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => a j p.2) (univ ×ˢ bandRect) :=
      (hc.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
    exact (hχ.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (contMDiff_fst.comp_contMDiffOn h2))).prodMk (contMDiff_snd.comp_contMDiffOn h2)
  · simpa only [h0] using hc
  · simpa only [h0] using hB
  · by_contra hn
    obtain ⟨j, t, ht, s, hs, rfl⟩ := (hpar u hu).exists_end_of_mem_boundary hp
      (TangleStack.mem_boundary_prod_real_iff.2 (hU.mem_boundary _ hn))
    exact hn ((hpar u hu).2.1 j t ht s hs).1.1
  · obtain ⟨ψ, hψ, hψ0, hev⟩ := hf.after _ (hc.2.1 j t ht 0 (by norm_num)).1
    refine ⟨ψ, hψ, 0, ?_, rfl, ?_, hev⟩
    · have h := bpt_mem_standardHalfDisc (u := 0) (by simp)
      rwa [bpt_eq_halfPoint, show RelFibred.halfPoint 0 0 = 0 from RelFibred.halfPoint_eta 0] at h
    · rw [hψ0]
      exact (congrArg Prod.snd (hf.zero _)).symm
  · rw [he, hB]
    exact (TangleStack.bandSystemSet_comp _ c a).symm

end General

section HalfPlane

variable {P : Set (EuclideanHalfSpace 2)}
  {Φ : (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
    (ℝ × EuclideanHalfSpace 2)} {b : EuclideanHalfSpace 2} {t : ℝ}
  {T' : StatedSurfaceTangle (𝓡∂ 2) opens}

/-- The half-plane without `(0, 0)` and `(0, 1)` is the punctured surface for these marked points,
but not for the first one alone: the second one lies on the same boundary component. -/
theorem isPuncturedSurface_opens :
    IsPuncturedSurface ((opens : Set (EuclideanHalfSpace 2))ᶜ) opens ∧
      ¬ IsPuncturedSurface {bpt 0} opens := by
  refine ⟨⟨isPunctured_opens.finite, fun _ hx => isPunctured_opens.mem_boundary _ hx,
    compl_opens_eq_union⟩, fun h => ?_⟩
  have hb : bpt 1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (bpt_val_zero 1)
  refine ((mem_iff_of_isPuncturedSurface h hb).2 ⟨fun h => ?_, bpt 0, ?_, rfl⟩)
    ⟨bpt_val_zero 1, Or.inr (bpt_val_one 1)⟩
  · have := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h
    simp only [bpt_val_one] at this
    exact one_ne_zero this
  · rw [connectedComponentIn_boundary_eq hb]
    exact mem_range_self 0

/-- **The direction of the motion.**  The standard orientation of the half-plane `{x₀ ≥ 0}` directs
its boundary line downwards, and the marked points move down. -/
theorem snd_lt_of_isEndPush (h : IsEndPush halfPlaneOrientation P Φ) (hb : b ∈ P)
    (ht : t ∈ Ioc (0 : ℝ) 1) : (Φ (t, b)).2.1 1 < b.1 1 := by
  obtain ⟨-, -, ψ, hψ, -, -, h⟩ := h
  obtain ⟨y, -, hy0, hy1, hyt⟩ := h ⟨b, hb⟩ t ht
  have h1 := snd_lt_snd_of_isOrientedHalfDisc (hψ ⟨b, hb⟩).1 (x := 0) rfl hy0 hy1
  rw [(hψ ⟨b, hb⟩).2] at h1
  rw [hyt]
  exact h1

/-- With the opposite orientation they move up. -/
theorem lt_snd_of_isEndPush_neg (h : IsEndPush (-halfPlaneOrientation) P Φ) (hb : b ∈ P)
    (ht : t ∈ Ioc (0 : ℝ) 1) : b.1 1 < (Φ (t, b)).2.1 1 := by
  obtain ⟨-, -, ψ, hψ, -, -, h⟩ := h
  obtain ⟨y, -, hy0, hy1, hyt⟩ := h ⟨b, hb⟩ t ht
  have h1 := snd_lt_snd_of_isOrientedHalfDisc (isOrientedHalfDisc_comp_flipChart (hψ ⟨b, hb⟩).1)
    (x := bpt (-y.1 1)) (y := bpt 0) (bpt_val_zero _) (bpt_val_zero _)
    (by rw [bpt_val_one, bpt_val_one]; exact neg_pos.2 hy1)
  rw [Function.comp_apply, Function.comp_apply, flipChart_bpt, flipChart_bpt, neg_neg, neg_zero,
    ← eq_bpt hy0, bpt_eq_halfPoint, show RelFibred.halfPoint 0 0 = 0 from RelFibred.halfPoint_eta 0,
    (hψ ⟨b, hb⟩).2] at h1
  rw [hyt]
  exact h1

/-- **Every end of a tangle in the half-plane moves down the boundary line**, at its height. -/
theorem exists_lower_of_isEndShift {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)}
    {T : MarkedTangle (𝓡∂ 2) P} {T' : StatedSurfaceTangle (𝓡∂ 2) U}
    (h : IsEndShift halfPlaneOrientation T T') {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ T.1.1)
    (hb : p.1 ∈ P) : ∃ q ∈ T'.1.1, (q.1 : EuclideanHalfSpace 2).1 0 = 0 ∧
      (q.1 : EuclideanHalfSpace 2).1 1 < p.1.1 1 ∧ q.2 = p.2 := by
  obtain ⟨-, -, Φ, hΦ, he⟩ := h
  obtain ⟨q, hq, hqe⟩ := he.symm ▸ mem_image_of_mem
    (fun p : EuclideanHalfSpace 2 × ℝ => ((Φ (1, p.1)).2, p.2)) hp
  have h1 : (q.1 : EuclideanHalfSpace 2) = (Φ (1, p.1)).2 := congrArg Prod.fst hqe
  refine ⟨q, hq, ?_, h1 ▸ snd_lt_of_isEndPush hΦ hb ⟨one_pos, le_rfl⟩, congrArg Prod.snd hqe⟩
  obtain ⟨-, -, ψ, hψ, -, -, h⟩ := hΦ
  obtain ⟨y, -, hy0, -, hyt⟩ := h ⟨_, hb⟩ 1 ⟨one_pos, le_rfl⟩
  rw [h1, show (Φ (1, p.1)).2 = ψ ⟨_, hb⟩ y from congrArg Prod.snd hyt]
  exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (((hψ _).1.2.2.2 y).2 hy0)

/-- A translation moves all points, also those far from the marked points; it is no push. -/
theorem not_isEndPush_slide {v : ℝ} (hv : v ≠ 0) :
    ¬ IsEndPush halfPlaneOrientation ((opens : Set (EuclideanHalfSpace 2))ᶜ)
      (SurfaceDiagram.slide !₂[0, v] (by simp)) := by
  rintro ⟨-, -, ψ, hψ, -, hf, -⟩
  have hfin : Finite ((opens : Set (EuclideanHalfSpace 2))ᶜ : Set _) := isPunctured_opens.finite
  obtain ⟨M, hM⟩ := ((isCompact_iUnion fun b =>
    TwoPunctures.isCompact_standardHalfDisc.image
    (hψ b).1.1.continuous).image ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      continuous_subtype_val)).bddAbove
  have h : (1, slideFlow v 1 (bpt (M + 1))) = ((1 : ℝ), bpt (M + 1)) :=
    hf 1 (bpt (M + 1)) fun b hb => by
      have h1 : (bpt (M + 1)).1 1 ≤ M := hM ⟨_, mem_iUnion.2 ⟨b, hb⟩, rfl⟩
      rw [bpt_val_one] at h1
      linarith
  have h1 := congrArg (fun p : ℝ × EuclideanHalfSpace 2 => p.2.1 1) h
  simp only [slideFlow_val_one] at h1
  exact hv (by linarith)

/-- **The U-turn** between the marked points `(0, 0)` and `(0, 1)`, with its ends moved, is the arc
from `(0, -1/2)` to `(0, 1/2)` with the state `+` at both ends, up to isotopy. -/
theorem isotopicB_raised_of_isEndShift
    (h : IsEndShift halfPlaneOrientation ShiftedUTurn.tangle T') :
    T'.IsotopicB (UTurnSlide.raised 0) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨-, hp, Φ, hΦ, he⟩ := h
  exact (movesForward_of_isEndPush hΦ).isotopicB isPunctured_opens movesForward_slideDown
    (StatedTangle.IsotopicB.refl _) hp (UTurnSlide.isPlusStated_raised 0) he image_raised

/-- The arc raised by `10` is not the U-turn with moved ends. -/
theorem not_isEndShift_raised (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ IsEndShift o ShiftedUTurn.tangle (UTurnSlide.raised 10) := fun h => by
  have hmem : (10 : ℝ) ∈ Prod.snd '' (UTurnSlide.raised 10).1.1 := by
    rw [UTurnSlide.raised, arcTangle_bands]
    exact ⟨_, ⟨(0, 0), ⟨by simp, by norm_num⟩, rfl⟩, by simp [verticalBand]⟩
  rw [image_snd_eq_of_isEndShift h, ShiftedUTurn.tangle, uTurnOpens, arcTangle_bands] at hmem
  obtain ⟨-, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, he⟩ := hmem
  simp only [verticalBand] at he
  linarith [ht.2, hs.2]

/-- Neither is the arc with the states `-`. -/
theorem not_isEndShift_lifted (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ IsEndShift o ShiftedUTurn.tangle (ShiftedUTurn.lifted (-1)) := fun h =>
  ShiftedUTurn.not_isPlusStated_lifted h.2.1

/-- **The two directions give different tangles.** -/
theorem not_isEndShift_neg (h : IsEndShift halfPlaneOrientation ShiftedUTurn.tangle T') :
    ¬ IsEndShift (-halfPlaneOrientation) ShiftedUTurn.tangle T' := by
  obtain ⟨-, -, Φ, hΦ, he⟩ := h
  rintro ⟨-, -, Ψ, hΨ, he'⟩
  have hband : ShiftedUTurn.tangle.1.1 =
      verticalBand (arch id) (fun t => 0 + (2 - 0) * t) (1 / 2) '' bandRect := by
    rw [ShiftedUTurn.tangle, uTurnOpens, arcTangle_bands]
  have hmark : ∀ t ∈ ({0, 1} : Set ℝ), arch id t ∈ (opens : Set (EuclideanHalfSpace 2))ᶜ :=
    fun t ht => compl_opens ▸ arch_mem_marks ht ht
  -- the upper end, moved up, is an end moved down
  have hm : verticalBand (arch id) (fun t => 0 + (2 - 0) * t) (1 / 2) (1, 0) ∈
      ShiftedUTurn.tangle.1.1 := hband ▸ mem_image_of_mem _ ⟨by simp, by norm_num⟩
  obtain ⟨p, hp, hpe⟩ := he'.symm.trans he ▸ mem_image_of_mem
    (fun p : EuclideanHalfSpace 2 × ℝ => ((Ψ (1, p.1)).2, p.2)) hm
  have h1 : (Φ (1, p.1)).2 = (Ψ (1, arch id 1)).2 := congrArg Prod.fst hpe
  rw [hband] at hp
  obtain ⟨⟨t, s⟩, ⟨ht, -⟩, rfl⟩ := hp
  have hb : arch id t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (SurfaceDiagram.isBoundaryPoint_homeomorph_iff
      (SurfaceDiagram.timeDiffeo Φ hΦ.1 1).toHomeomorph _).1 <| by
        change (Φ (1, arch id t)).2 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)
        rw [show (Φ (1, arch id t)).2 = (Ψ (1, arch id 1)).2 from h1]
        exact (SurfaceDiagram.isBoundaryPoint_homeomorph_iff
          (SurfaceDiagram.timeDiffeo Ψ hΨ.1 1).toHomeomorph _).2
            ((arch_mem_boundary_iff id (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl))
  have ht' := (arch_mem_boundary_iff id ht).1 hb
  have h2 := snd_lt_of_isEndPush hΦ (hmark t ht') ⟨one_pos, le_rfl⟩
  have h3 := lt_snd_of_isEndPush_neg hΨ (hmark 1 (Or.inr rfl)) ⟨one_pos, le_rfl⟩
  rw [arch_val_one] at h2 h3
  have h4 : (Φ (1, arch id t)).2.1 1 = (Ψ (1, arch id 1)).2.1 1 := by rw [← h1]; rfl
  simp only [id] at h2 h3
  linarith [ht.2]

end HalfPlane

section Hom

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S}
  {U : TopologicalSpace.Opens S} {R : Type*} [CommRing R] {r : Rˣ}

/-- **There is at most one linear map** that moves the ends off the marked points. -/
theorem eq_of_isShiftHom [T2Space S]
    {f g : MullerSkein o P R (r ^ 2) →ₗ[R] plusSubalgebra (o.restrictOpens U) R r}
    (hf : IsShiftHom o f) (hg : IsShiftHom o g) : f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using MullerSkein.induction_on with
  | hmk T =>
    obtain ⟨T', hT'⟩ := exists_isEndShift o hf.1 T
    exact Subtype.ext ((hf.2 T T' hT').trans (hg.2 T T' hT').symm)
  | hzero => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smul, map_smul, hx]

/-- **It is a homomorphism of algebras.** -/
theorem exists_algHom_of_isShiftHom [T2Space S]
    {f : MullerSkein o P R (r ^ 2) →ₗ[R] plusSubalgebra (o.restrictOpens U) R r}
    (hf : IsShiftHom o f) :
    ∃ F : MullerSkein o P R (r ^ 2) →ₐ[R] plusSubalgebra (o.restrictOpens U) R r,
      ∀ x, F x = f x := by
  refine ⟨AlgHom.ofLinearMap f (Subtype.ext ?_) fun x y => ?_, fun _ => rfl⟩
  · obtain ⟨Φ, hΦ, -⟩ := exists_push o (isPunctured_of_isPuncturedSurface hf.1)
    exact hf.2 (StatedTangle.empty _ _ _) (StatedTangle.empty _ _ _)
      ⟨hf.1, rfl, Φ, hΦ, (image_empty _).trans (image_empty _).symm⟩
  · induction x using MullerSkein.induction_on with
    | hmk T₁ =>
      induction y using MullerSkein.induction_on with
      | hmk T₂ =>
        obtain ⟨T₁', T₂', h₁, h₂, h⟩ := exists_isEndShift_stack o hf.1 T₁ T₂
        refine Subtype.ext ?_
        rw [MullerSkein.mk_mul_mk, hf.2 _ _ h, Subalgebra.coe_mul, hf.2 _ _ h₁, hf.2 _ _ h₂,
          StatedSkein.mk_mul_mk]
      | hzero => rw [mul_zero, map_zero, mul_zero]
      | hadd x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
      | hsmul c x hx => rw [mul_smul_comm, map_smul, map_smul, hx, mul_smul_comm]
    | hzero => rw [zero_mul, map_zero, zero_mul]
    | hadd x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
    | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]

/-- **The U-turn** between two marked points of the half-plane goes to the arc with the states `+`
between the two edges after them. -/
theorem map_uTurn_of_isShiftHom
    {f : MullerSkein halfPlaneOrientation ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (r ^ 2) →ₗ[R]
      plusSubalgebra (halfPlaneOrientation.restrictOpens opens) R r}
    (hf : IsShiftHom halfPlaneOrientation f) :
    (f (MullerSkein.mk halfPlaneOrientation _ R (r ^ 2) ShiftedUTurn.tangle) :
      StatedSkein (halfPlaneOrientation.restrictOpens opens) R r) =
      StatedSkein.mk _ R r (UTurnSlide.raised 0) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨T', hT'⟩ := exists_isEndShift halfPlaneOrientation hf.1 ShiftedUTurn.tangle
  rw [hf.2 _ _ hT', StatedSkein.mk_eq_of_isotopic (isotopicB_raised_of_isEndShift hT')]

/-- **A surface without marked points.**  There the map exists; it sends the class of every link to
the class of the same link in the interior of the surface. -/
theorem exists_isShiftHom_empty [T2Space S] (hU : IsPuncturedSurface ∅ U)
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ f : MullerSkein o ∅ R (r ^ 2) →ₗ[R] plusSubalgebra (o.restrictOpens U) R r,
      IsShiftHom o f ∧ ∀ (T : MarkedTangle (𝓡∂ 2) ∅) (T' : StatedSurfaceTangle (𝓡∂ 2) U),
        T.1.1 = (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 →
          (f (MullerSkein.mk o ∅ R (r ^ 2) T) : StatedSkein (o.restrictOpens U) R r) =
            StatedSkein.mk _ R r T' := by
  obtain ⟨f, hf⟩ := MullerSkein.exists_algHom_plusLift (o := o)
    (fun _ => mem_of_isPuncturedSurface hU) (empty_subset _) (empty_subset _)
    (fun x _ hx => hx.elim) R r (fun T T' U' h _ => by
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, h, -⟩ := h
      exact ((h 0 ⟨le_rfl, zero_le_one⟩).2).elim)
  have key : ∀ T T', IsEndShift o T T' → f (MullerSkein.mk o ∅ R (r ^ 2) T) =
      StatedSkein.mk (o.restrictOpens U) R r T' := fun T T' h => by
    obtain ⟨-, hp, Φ, ⟨-, -, ψ, -, -, hf', -⟩, he⟩ := h
    refine hf T T' (isPlusLift_of_isPlusStated hp (he.trans ?_).symm)
    simp only [hf' _ _ fun b => b.2.elim, Prod.mk.eta, image_id']
  have hmem : ∀ x, f x ∈ plusSubalgebra (o.restrictOpens U) R r := fun x => by
    induction x using MullerSkein.induction_on with
    | hmk T =>
      obtain ⟨T', hT'⟩ := exists_isEndShift o hU T
      rw [key T T' hT']
      exact Submodule.subset_span ⟨T', hT'.2.1, rfl⟩
    | hzero => exact map_zero f ▸ zero_mem _
    | hadd x y hx hy => exact map_add f x y ▸ add_mem hx hy
    | hsmul c x hx => exact map_smul f c x ▸ Subalgebra.smul_mem _ hx c
  refine ⟨(f.codRestrict _ hmem).toLinearMap, ⟨hU, key⟩, fun T T' h => ?_⟩
  refine hf T T' (isPlusLift_of_isPlusStated ?_ h)
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨n, m, c, a, σ, hc, hB, -⟩ := T.2
  have h1 : p ∈ T'.1.1 ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (U × ℝ) := by
    rw [← T'.iUnion_ends_eq_inter_boundary]
    exact ⟨_, hp⟩
  have h2 : ((p.1 : S), p.2) ∈ bandSystemSet c a := hB ▸ h ▸ mem_image_of_mem _ h1.1
  obtain ⟨j, t, ht, s, hs, -⟩ := hc.exists_end_of_mem_boundary h2
    (TangleStack.mem_boundary_prod_real_iff.2 (TangleStack.mem_boundary_prod_real_iff.1 h1.2))
  exact (hc.2.1 j t ht s hs).1

end Hom

end Published5.EndShift
