import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.TangleGeneral.Generation.Proofs.Arc.Member
import Canon.TangleGeneral.Generation.Proofs.Arc.ToMarked
import Canon.TangleGeneral.Generation.Proofs.Steps.Centre

/-!
# The marked families of framed arcs in their slots

The marked family of a framed arc has one horizontal point in each member, the point at parameter
zero, a minimum for an upward arc, and its member is one arc through it.  Its slot is the map of
its gaps, so the framed arcs with their gaps map into the new families of that slot, and there
the turns at the centres are the turns of the arcs.

## Main definitions

* `TangleGeneral.Generation.gapSlot`: the slot of a choice of gaps.
* `TangleGeneral.Generation.arcToSlot`: framed arcs as new families of the slot of their gaps.

## Main results

* `TangleGeneral.Generation.FramedArc.isMinimum_toMarked`, `isArcMember_toMarked`.
* `TangleGeneral.Generation.exists_gapSlot`: every slot is that of gaps.
* `TangleGeneral.Generation.arcToSlot_turnReading`: the reading of the arcs is their turn.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

namespace FramedArc

variable {l : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool}
  (A : FramedArc K c up l)

/-- The point of the arc at a parameter is a point of the family. -/
theorem coord_mem_toMarked (v : ℝ) (s : ExtSimplex l) :
    ((0 : Fin 0 → ℝ), A.arc.coord s v, s) ∈ A.toMarked.M := by
  rw [toMarked_M]
  exact ⟨v, rfl⟩

/-- A member consists of the points of the arc. -/
theorem memberSet_toMarked (s : ExtSimplex l) :
    memberSet A.toMarked s = range (A.arc.coord s) := by
  ext y
  rw [memberSet, mem_ofPred_eq, toMarked_M]
  rfl

/-- The arc is a parameter of its members. -/
theorem isCurveAt_coord (s : ExtSimplex l) :
    IsCurveAt A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s 0, s) (A.arc.coord s) :=
  ⟨(A.arc.smooth_coord.contDiff s).contDiffAt, rfl, A.arc.velocity_ne_zero s 0,
    Filter.Eventually.of_forall fun t ↦ A.coord_mem_toMarked t s⟩

/-- **The horizontal points are those at parameter zero.** -/
theorem isHorizontal_toMarked_iff (v : ℝ) (s : ExtSimplex l) :
    IsHorizontal A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s v, s) ↔ v = 0 := by
  let γ := fun t ↦ A.arc.coord s (v + t)
  have hγ : HasDerivAt γ (A.arc.velocity s v) 0 :=
    HasDerivAt.comp_const_add v 0 (by simpa using A.arc.hasDerivAt_coord s v)
  have hc : IsCurveAt A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s v, s) γ :=
    ⟨((A.arc.smooth_coord.contDiff s).comp (contDiff_const.add contDiff_id)).contDiffAt,
      congrArg (A.arc.coord s) (add_zero v), hγ.deriv ▸ A.arc.velocity_ne_zero s v,
      Filter.Eventually.of_forall fun t ↦ A.coord_mem_toMarked (v + t) s⟩
  refine ⟨fun h ↦ (A.arc.velocity_last_eq_zero_iff s v).1 ?_, fun h u hu ↦ ?_⟩
  · rw [← hγ.deriv]
    exact h _ hc.mem_verticalSpace
  · subst h
    rw [verticalSpace_eq_span A.toMarked.toPBordSimplex (A.coord_mem_toMarked 0 s)
      hc.mem_verticalSpace fun e ↦ hc.deriv_ne_zero (congrArg Prod.snd e)] at hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    simp [hγ.deriv, (A.arc.velocity_last_eq_zero_iff s 0).2 rfl]

/-- The second derivative of the height at the extremum. -/
theorem heightDeriv_coord (s : ExtSimplex l) :
    heightDeriv (A.arc.coord s) 2 = 2 * (A.arc.edge s - A.arc.centre s) := by
  have h1 : deriv (fun t ↦ A.arc.coord s t (Fin.last k)) =
      fun t ↦ (A.arc.edge s - A.arc.centre s) * (2 * t / (1 + t ^ 2) ^ 2) := funext fun t ↦ by
    rw [← A.arc.velocity_last s t]
    exact (hasDerivAt_pi.1 (A.arc.hasDerivAt_coord s t) (Fin.last k)).deriv
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t / (1 + t ^ 2) ^ 2) 2 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_mul 2).div
      (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).pow 2) (by norm_num)).congr_deriv ?_
    norm_num
  rw [heightDeriv, iteratedDeriv_succ, iteratedDeriv_one, h1, (h2.const_mul _).deriv]
  ring

/-- **The extremum of an upward arc is a minimum.** -/
theorem isMinimum_toMarked (A : FramedArc K c true l) (s : ExtSimplex l) :
    IsMinimum A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s 0, s) := by
  refine ⟨(A.isHorizontal_toMarked_iff 0 s).2 rfl, _, A.isCurveAt_coord s, ?_⟩
  rw [A.heightDeriv_coord]
  refine mul_pos two_pos (sub_pos.2 ?_)
  exact (A.arc.gap_subset_span (Fin.last k) s (Ioo_subset_Icc_self (A.arc.centre_mem s))).2

/-- A condition which fails at parameter zero has its new points there. -/
theorem isNewPoint_toMarked_iff {P₀ : PointCondition k}
    (h : ∀ s, ¬ P₀ A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s 0, s)
      (A.toMarked.markAt (A.coord_mem_toMarked 0 s))) (x : Total 0 (k + 1) l) :
    IsNewPoint P₀ A.toMarked x ↔ x.2.1 = A.arc.coord x.2.2 0 := by
  obtain ⟨x₀, y, s⟩ := x
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  refine ⟨fun ⟨hx, hh, _⟩ ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨v, rfl⟩ : y ∈ range (A.arc.coord s) := A.memberSet_toMarked s ▸ hx
    obtain rfl := (A.isHorizontal_toMarked_iff v s).1 hh
    rfl
  · obtain rfl : y = A.arc.coord s 0 := e
    exact ⟨A.coord_mem_toMarked 0 s, (A.isHorizontal_toMarked_iff 0 s).2 rfl, h s⟩

/-- The part of a member at heights around that of the extremum is connected. -/
theorem isPreconnected_memberSet (s : ExtSimplex l) {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : A.arc.coord s 0 (Fin.last k) ∈ J) :
    _root_.IsPreconnected {y ∈ memberSet A.toMarked s | y (Fin.last k) ∈ J} := by
  have hT : {v | A.arc.coord s v (Fin.last k) ∈ J}.OrdConnected := by
    refine ordConnected_iff.2 fun v hv w hw _ t ht ↦ ?_
    have key : ∀ u, A.arc.coord s u (Fin.last k) ∈ J → t ^ 2 ≤ u ^ 2 →
        A.arc.coord s t (Fin.last k) ∈ J := fun u hu htu ↦ by
      refine hJ.uIcc_subset h0 hu ?_
      rw [A.arc.coord_last, A.arc.coord_last, A.arc.coord_last,
        show profile 0 = 0 by simp [profile], mul_zero, add_zero]
      have hle : profile t ≤ profile u := by
        rw [profile, profile, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      obtain ⟨ht₀, -⟩ := profile_mem t
      rcases le_total 0 (A.arc.edge s - A.arc.centre s) with hd | hd
      · exact Icc_subset_uIcc ⟨le_add_of_nonneg_right (mul_nonneg hd ht₀), by gcongr⟩
      · refine Icc_subset_uIcc' ⟨?_, add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hd ht₀)⟩
        exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hle hd)
    rcases le_total 0 t with h | h
    · exact key w hw (pow_le_pow_left₀ h ht.2 2)
    · refine key v hv ?_
      nlinarith [ht.1]
  have himage : {y ∈ memberSet A.toMarked s | y (Fin.last k) ∈ J} =
      A.arc.coord s '' {v | A.arc.coord s v (Fin.last k) ∈ J} := by
    ext y
    rw [mem_ofPred_eq, A.memberSet_toMarked]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨v, rfl⟩, h⟩
      exact ⟨v, h, rfl⟩
    · rintro ⟨v, h, rfl⟩
      exact ⟨⟨v, rfl⟩, h⟩
  rw [himage]
  exact hT.isPreconnected.image _ (A.arc.smooth_coord.contDiff s).continuous.continuousOn

/-- **Each member is one arc.** -/
theorem isArcMember_toMarked {P₀ : PointCondition k}
    (h : ∀ s, ¬ P₀ A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s 0, s)
      (A.toMarked.markAt (A.coord_mem_toMarked 0 s))) : IsArcMember P₀ A.toMarked where
  isNewPoint_of_isHorizontal x hx hh := by
    obtain ⟨x₀, y, s⟩ := x
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    obtain ⟨v, rfl⟩ : y ∈ range (A.arc.coord s) := A.memberSet_toMarked s ▸ hx
    obtain rfl := (A.isHorizontal_toMarked_iff v s).1 hh
    exact (A.isNewPoint_toMarked_iff h _).2 rfl
  isPreconnected s J hJ := fun ⟨y, hy, hyJ⟩ ↦ by
    obtain rfl : y = A.arc.coord s 0 := (A.isNewPoint_toMarked_iff h _).1 hy
    exact A.isPreconnected_memberSet s hJ hyJ

/-- Each member has one new point, continuously. -/
theorem hasCentre_toMarked {P₀ : PointCondition k}
    (h : ∀ s, ¬ P₀ A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s 0, s)
      (A.toMarked.markAt (A.coord_mem_toMarked 0 s))) : HasCentre P₀ A.toMarked :=
  ⟨fun s ↦ A.arc.coord s 0,
    A.arc.smooth_coord.continuous.comp (continuous_id.prodMk continuous_const),
    A.isNewPoint_toMarked_iff h⟩

end FramedArc

/-! ### Slots of gaps -/

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}

/-- The two sides of a gap. -/
def gapSide {n : ℕ} (c : Fin n) : Fin (n + 1) →o Fin 2 where
  toFun j := if j ≤ c.castSucc then 0 else 1
  monotone' i j hij := by
    by_cases hj : j ≤ c.castSucc
    · simp [hj, hij.trans hj]
    · simp only [hj, if_false]
      split_ifs <;> decide

/-- **The slot of a choice of gaps.** -/
def gapSlot (c : ∀ i, Fin (K.unop i).len) : K.unop ⟶ HigherCat.cellIndex (k + 1) (k + 1) :=
  fun i ↦ SimplexCategory.Hom.mk
    ((Fin.castOrderIso (two_eq_len i) : Fin 2 →o _).comp (gapSide (c i)))

/-- The slot of gaps is off the boundary. -/
theorem not_isOnBoundary_gapSlot (c : ∀ i, Fin (K.unop i).len) :
    ¬ IsOnBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (gapSlot c) := by
  rw [IsOnBoundary, HigherCat.mem_representableBoundaryPresheaf_iff, not_exists]
  refine fun i ↦ not_not_intro ((Function.Surjective.of_comp_iff'
    (Fin.castOrderIso (two_eq_len i)).bijective (gapSide (c i))).2 fun j ↦ ?_)
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
  · exact ⟨(0 : Fin ((K.unop i).len + 1)),
      if_pos (e := (1 : Fin 2)) (Fin.zero_le (c i).castSucc)⟩
  · exact ⟨Fin.last _, if_neg (Fin.castSucc_lt_last _).not_ge⟩

/-- A map of an interval onto two points is the side of a gap. -/
theorem exists_gapSide {n : ℕ} (φ : Fin (n + 1) →o Fin 2) (h : Surjective φ) :
    ∃ c, φ = gapSide c := by
  obtain ⟨j₀, hj₀⟩ := h 0
  obtain ⟨j₁, hj₁⟩ := h 1
  have hne : (Finset.univ.filter fun j ↦ φ j = 0).Nonempty := ⟨j₀, by simpa using hj₀⟩
  set m := (Finset.univ.filter fun j ↦ φ j = 0).max' hne
  have hm : φ m = 0 := by simpa using Finset.max'_mem _ hne
  have hlast : m ≠ Fin.last n := fun e ↦ by
    have := φ.monotone (Fin.le_last j₁)
    rw [hj₁, ← e, hm] at this
    exact absurd this (by decide)
  refine ⟨m.castPred hlast, OrderHom.ext _ _ (funext fun j ↦ ?_)⟩
  change φ j = if j ≤ (m.castPred hlast).castSucc then 0 else 1
  rw [Fin.castSucc_castPred]
  split_ifs with hj
  · exact le_antisymm ((φ.monotone hj).trans hm.le) (Fin.zero_le _)
  · exact (Fin.exists_fin_two.1 ⟨φ j, rfl⟩).resolve_left fun e ↦
      hj (Finset.le_max' _ j (by simpa using e))

/-- **Every slot is that of gaps.** -/
theorem exists_gapSlot (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K) :
    ∃ c : ∀ i, Fin (K.unop i).len, t.1 = gapSlot c := by
  have h := t.2
  rw [IsOnBoundary, HigherCat.mem_representableBoundaryPresheaf_iff, not_exists] at h
  choose c hc using fun i ↦ exists_gapSide
    (((Fin.castOrderIso (two_eq_len i)).symm.toOrderEmbedding.toOrderHom).comp
      (t.1 i).toOrderHom)
    ((Fin.castOrderIso (two_eq_len i)).symm.surjective.comp (not_not.1 (h i)))
  refine ⟨c, funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))⟩
  change (t.1 i).toOrderHom j = Fin.castOrderIso (two_eq_len i) (gapSide (c i) j)
  rw [← hc i]
  exact ((Fin.castOrderIso (two_eq_len i)).apply_symm_apply _).symm

/-- The extremum of an arc has the slot of the gaps. -/
theorem slotAt_coord_zero {l : ℕ} {c : ∀ i, Fin (K.unop i).len} {up : Bool}
    (A : Arc (fun i ↦ (K.unop i).len) c up l) (s : ExtSimplex l) :
    slotAt A.I s (A.coord s 0) = gapSlot c := by
  funext i
  refine congrArg (fun f : _ →o Fin 2 ↦ SimplexCategory.Hom.mk
    ((Fin.castOrderIso (two_eq_len i) :
      Fin 2 →o Fin ((HigherCat.cellIndex (k + 1) (k + 1) i).len + 1)).comp f)) ?_
  have hmem : A.coord s 0 i ∈ Ioo ((A.I i).b (c i).castSucc s) ((A.I i).a (c i).succ s) := by
    induction i using Fin.lastCases with
    | last => simpa [A.coord_last, profile] using A.centre_mem s
    | cast i => exact A.coord_castSucc_mem s 0 i
  refine OrderHom.ext _ _ (funext fun j ↦ ?_)
  change (if (A.I i).b j s < A.coord s 0 i then 0 else 1) =
    if j ≤ (c i).castSucc then (0 : Fin 2) else 1
  refine if_congr ⟨fun hj ↦ not_lt.1 fun hlt ↦ ?_,
    fun hj ↦ ((A.I i).b_mono _ _ hj s).trans_lt hmem.1⟩ rfl rfl
  exact hj.not_ge ((hmem.2.trans_le ((A.I i).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 hlt) s)).le
    |>.trans ((A.I i).lt j s).le)

/-! ### Framed arcs as new families -/

variable (c : ∀ i, Fin (K.unop i).len) {L : SimplexCategoryᵒᵖ}

/-- An upward framed arc is a family with one minimum in each member. -/
theorem toMarked_mem_oneMinimum (A : FramedArc (fun i ↦ (K.unop i).len) c true L.unop.len) :
    (oneMinimum k).Mem (K := K) (l := L) A.toMarked := by
  refine ⟨fun x hx hh ↦ ?_, Or.inr ⟨A.hasCentre_toMarked fun _ h ↦ h,
    A.isArcMember_toMarked fun _ h ↦ h⟩⟩
  obtain ⟨x₀, y, s⟩ := x
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  obtain rfl : y = A.arc.coord s 0 :=
    (A.isNewPoint_toMarked_iff (P₀ := noPoint) (fun _ h ↦ h) _).1 ⟨hx, hh, fun h ↦ h⟩
  exact A.isMinimum_toMarked s

/-- It is not regular. -/
theorem toMarked_not_mem_regularCurves
    (A : FramedArc (fun i ↦ (K.unop i).len) c true L.unop.len) :
    ¬ (regularCurves k).Mem (K := K) (l := L) A.toMarked := fun h ↦
  h _ (A.coord_mem_toMarked 0 (ExtSimplex.vertex 0))
    ((A.isHorizontal_toMarked_iff 0 _).2 rfl)

/-- Upward framed arcs as new families with one minimum. -/
def arcToNew : arcSet (fun i ↦ (K.unop i).len) c true ⟶
    (newPart (isCentredStep_oneMinimum k).mem_of_simplicial K : SSet.{0}) where
  app _ := ↾fun A ↦ ⟨FramedArc.toMarked A,
    toMarked_mem_oneMinimum c A, toMarked_not_mem_regularCurves c A⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun A ↦
    Subtype.ext (FramedArc.toMarked_spatial A f.unop.toOrderHom)

/-- Their slot is that of their gaps. -/
theorem slotMap_arcToNew (A : (arcSet (fun i ↦ (K.unop i).len) c true).obj L) :
    (isCentredStep_oneMinimum k).slot ((arcToNew c).app L A) =
      ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩ := by
  refine Subtype.ext (((isCentredStep_oneMinimum k).slot_eq _
    ((FramedArc.isNewPoint_toMarked_iff A (fun _ h ↦ h)
      ((0 : Fin 0 → ℝ), (FramedArc.arc A).coord (ExtSimplex.vertex 0) 0,
        ExtSimplex.vertex 0)).2 rfl)).trans ?_)
  exact slotAt_coord_zero (FramedArc.arc A) _

/-- **Upward framed arcs as the new families of the slot of their gaps.** -/
def arcToSlot : arcSet (fun i ↦ (K.unop i).len) c true ⟶
    (slotPart (isCentredStep_oneMinimum k).mem_of_simplicial (isCentredStep_oneMinimum k).slotMap
      ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩ : SSet.{0}) :=
  SSet.Subcomplex.lift (arcToNew c) (by
    rintro L _ ⟨A, rfl⟩
    exact slotMap_arcToNew c A)

/-- **The turns at their centres are the turns of the arcs.** -/
theorem arcToSlot_turnReading :
    arcToSlot c ≫ (slotPart (isCentredStep_oneMinimum k).mem_of_simplicial
      (isCentredStep_oneMinimum k).slotMap ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩).ι ≫
        (isCentredStep_oneMinimum k).turnReading K = arcRead _ c true := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun A ↦ ?_
  refine ContinuousMap.ext fun (s : ExtSimplex L.unop.len) ↦
    Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  let B : FramedArc (fun i ↦ (K.unop i).len) c true L.unop.len := A
  set z := (arcToNew c).app L A
  change tangentLift B.toMarked.toTangSimplex
    (((isCentredStep_oneMinimum k).centrePoint z s).1, t) = B.lift ((0, s), t)
  refine (B.tangentLift_toMarked _ t).trans (congrArg (fun q ↦ B.lift (q, t)) ?_)
  rw [show ((isCentredStep_oneMinimum k).centrePoint z s).1 = B.memberPoint 0 s from
    Subtype.ext (Prod.ext (congrArg (fun y ↦ euclid 0 (k + 1) ((0 : Fin 0 → ℝ), y))
      ((B.isNewPoint_toMarked_iff (fun _ h ↦ h) _).1
        ((isCentredStep_oneMinimum k).isNewPoint_centre z s))) rfl), B.timeOf_memberPoint]

end TangleGeneral.Generation
