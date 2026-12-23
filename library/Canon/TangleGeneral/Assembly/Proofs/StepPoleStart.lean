import Canon.TangleGeneral.Assembly.Proofs.StepBandBoundary
import Canon.TangleGeneral.Assembly.Proofs.StepPoleBoundary
import Canon.TangleGeneral.Assembly.Proofs.StepPoleHomotopy
import Canon.TangleGeneral.Higher.Proofs.Cap.RoundFrame

/-!
# The start of the homotopy of members at a pole

At a vertex whose frames start at a round frame the member of the boundary of a cap is the round
sphere of squared diameter two over standard windows, read through the comparison of the spheres.
This is the start of the homotopy of members at a pole.

## Main definitions

* `TangleGeneral.Values.poleFrame t`: the path of frames at a vertex.
* `TangleGeneral.Values.poleComparison`: the comparison of the slices at a round vertex.

## Main results

* `TangleGeneral.Values.poleMove_zero`: **the homotopy starts at the member at the pole.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Metric HigherCat HigherBord HigherTangle
open TangleGeneral.Labels TangleGeneral.Higher
open TangleGeneral.Glued (vertexSimplex)
open TangleGeneral.Slices (forgetTime spanMiddle sliceBord atTime
  atTime_spanMiddle_mem_boxFamily)
open scoped RealInnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Values

variable {c m : ℕ}

/-- Equal simplices have equal labels at a point. -/
theorem label_eq_of_eq {r e n : ℕ} {P : Type} [TopologicalSpace P]
    {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    {K : Fin (e + n) → ℕ} {l : ℕ} {σ τ : LabelledSimplex a K l} (h : σ = τ)
    (q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l) (hq : q.1 ∈ fibre σ.M q.2)
    (hq' : q.1 ∈ fibre τ.M q.2) : σ.label ⟨q, hq⟩ = τ.label ⟨q, hq'⟩ := by
  subst h
  rfl

/-- The label of a point of a round sphere over selected windows. -/
theorem reindex_roundSimplex_label {l : ℕ} {r : (Fin (l + 1) → ℝ) → ℝ}
    {K K' : Fin (c + 1 + m) → ℕ} {I : ∀ i, IntSimplex (K i) l} (hI : IsOutside r I)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (q : Labels.points ((roundSimplex hI).reindex g).M) :
    ((roundSimplex hI).reindex g).label q = sphereLabel c m
      ⟨(Real.sqrt (r q.1.2.1))⁻¹ • sphereDirection q.1.1,
        inv_sqrt_smul_sphereDirection_mem hI.isCutRound q.2.1⟩ :=
  rfl

section Round

variable {L : SimplexCategoryᵒᵖ} (x : (smoothFrameSet (c + 1) (m + 1) : SSet.{0}).obj L)
  {f : CapFrames (c + 1) (m + 1)}
  {e : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))}
  (hx : ∀ s : ExtSimplex L.unop.len, framesOf x s = f) (he : IsRoundStart f e)

/-- A vector in the plane of the sphere has the squared length of its coordinates there. -/
theorem sum_sq_eq_of_euclidVectorL_eq {y : Fin (c + 1 + (m + 1)) → ℝ}
    {u : EuclideanSpace ℝ (Fin (m + 2))} (hu : euclidVectorL _ y = radiusEmbed c (m + 1) u) :
    ∑ i, y i ^ 2 = ∑ i : Fin (m + 2), y (sphereAxis c i) ^ 2 := by
  have h₁ : ‖euclidVectorL _ y‖ ^ 2 = ∑ i, y i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, euclidVectorL]
  have h₂ : ∀ i, y (sphereAxis c i) = u i := fun i =>
    (congrArg (fun w => w (radiusIndex c (m + 1) i)) hu).trans
      (radiusEmbed_radiusIndex c (m + 1) u i)
  rw [← h₁, hu, LinearIsometry.norm_map, EuclideanSpace.norm_sq_eq]
  simp [h₂]

include he in
/-- The plane at height two of a round start is the round sphere of squared diameter two. -/
theorem exists_startDir_iff (y : Fin (c + 1 + (m + 1)) → ℝ) :
    (∃ τ, y = startDir f τ ∧ 4 * ∑ i, startDir f τ i ^ 2 = 2) ↔
      (∀ a : Fin c, y (fixedAxis a) = 0) ∧
        4 * ∑ i : Fin (m + 2), y (sphereAxis c i) ^ 2 = 2 := by
  constructor
  · rintro ⟨τ, rfl, hτ⟩
    refine ⟨fun a => ?_, (sum_sq_eq_of_euclidVectorL_eq (he τ)) ▸ hτ⟩
    have h := congrArg (fun w => w (Sum.inr (fixedAxis (n := m + 1) a))) (he τ)
    exact h.trans (radiusEmbed_of_lt c (m + 1) _ _ a.is_lt)
  · rintro ⟨h₀, h₁⟩
    have hy : euclidVectorL _ y = radiusEmbed c (m + 1)
        (WithLp.toLp 2 fun i => euclidVectorL _ y (radiusIndex c (m + 1) i)) :=
      (radiusEmbed_coords _ fun j hj => by
        have := h₀ ⟨j, hj⟩
        rwa [show fixedAxis (n := m + 1) ⟨(j : ℕ), hj⟩ = j from Fin.ext rfl] at this).symm
    let τ := (e.symm (WithLp.toLp 2 fun i => euclidVectorL _ y (radiusIndex c (m + 1) i))).ofLp
    have hτ : startDir f τ = y := euclidVectorL_injective _ <| by
      rw [he, WithLp.toLp_ofLp, e.apply_symm_apply, ← hy]
    exact ⟨τ, hτ.symm, by rw [hτ, sum_sq_eq_of_euclidVectorL_eq hy]; exact h₁⟩

variable {d : (Fin (c + 1 + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
  (g : d.unop ⟶ poleCell c m)

/-- The selections of a face of the cell. -/
abbrev poleSelection (i : Fin (c + 1 + (m + 1 + 1))) :
    Fin ((d.unop i).len + 1) →o Fin (capLengths (c + 1) (m + 1) i + 1) :=
  (g i).toOrderHom

/-- The standard windows miss the sphere of squared diameter two. -/
theorem isOutside_standardIntervals {l : ℕ} {K : Fin (c + 1 + m) → ℕ} :
    IsOutside (fun _ : Fin (l + 1) → ℝ => 2) fun i => standardIntervals (K i) l where
  smooth := contDiff_const
  pos _ := two_pos
  miss i t s y ha hb := by
    simp only [standardIntervals] at ha hb
    rcases Nat.eq_zero_or_pos (t : ℕ) with h | h
    · rw [h] at hb
      norm_num at hb
      nlinarith
    · have h' : (1 : ℝ) ≤ ((t : ℕ) : ℝ) := by exact_mod_cast h
      nlinarith

variable (hσ : Slices.IsRegular (capFace x (poleSelection g)).toPBordSimplex)
  (hg : ∃ i, poleSelection g i 0 = poleSelection g i (Fin.last _))

include hx in
/-- The points of the middle level of a face: those of the selected windows in the plane of the
frame, at the height of the middle. -/
theorem atTime_spanMiddle_mem_capFace_iff (y : Total 0 (c + 1 + (m + 1)) L.unop.len) :
    atTime (spanMiddle ((capFace x (poleSelection g)).I (lastBox (c + 1 + (m + 1))))) y ∈
        (capFace x (poleSelection g)).M ↔
      y.2 ∈ boxFamily (fun i : Fin (c + 1 + (m + 1)) =>
          (standardIntervals (capLengths (c + 1) (m + 1) i.castSucc) L.unop.len).reindex
            (poleSelection g i.castSucc)) ∧
        ∃ τ, y.2.1 = startDir f τ ∧
          spanMiddle ((capFace x (poleSelection g)).I (lastBox (c + 1 + (m + 1)))) y.2.2 =
            4 * ∑ i, startDir f τ i ^ 2 := by
  have hd : frameDir x.1 y.2.2.1 = startDir f :=
    (congrArg (fun u => startDir (framesOf x u)) (toSimplex_val y.2.2)).trans (by rw [hx])
  constructor
  · rintro ⟨hm, hb⟩
    refine ⟨(atTime_spanMiddle_mem_boxFamily (d := c + 1 + (m + 1))
      (capFace x (poleSelection g)).I).1 hb, ?_⟩
    obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 hm
    refine ⟨τ, funext fun i => ?_, ?_⟩
    · have := congrFun hτ i.castSucc
      rw [Member.sheet_path_castSucc] at this
      rw [← hd]
      exact (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i).symm.trans this
    · have := congrFun hτ (Fin.last (c + 1 + (m + 1)))
      rw [Member.sheet_path_last] at this
      rw [← hd]
      exact (Fin.snoc_last (α := fun _ => ℝ) _ _).symm.trans this
  · rintro ⟨hb, τ, hτ, hμ⟩
    have hb' := (atTime_spanMiddle_mem_boxFamily (d := c + 1 + (m + 1))
      (capFace x (poleSelection g)).I).2 hb
    refine ⟨(Sheet.mem_carrier_iff _).2
      ⟨boxFamily_reindex_subset _ (poleSelection g) hb', τ, funext fun i => ?_⟩, hb'⟩
    induction i using Fin.lastCases with
    | last =>
      refine Eq.trans ?_ (Member.sheet_path_last _ _).symm
      refine (Fin.snoc_last (α := fun _ => ℝ) _ _).trans (hμ.trans ?_)
      rw [← hd]
      rfl
    | cast i =>
      refine Eq.trans ?_ (Member.sheet_path_castSucc _ _ i).symm
      refine (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i).trans ((congrFun hτ i).trans ?_)
      rw [← hd]
      rfl

include hg in
/-- Where the face meets the round sphere away from the degenerate stage, only its last selection
is constant, and its middle has height two. -/
theorem spanMiddle_eq_two_of_mem (h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) ≠ 0)
    {y : Total 0 (c + 1 + (m + 1)) L.unop.len}
    (hy : y ∈ ((roundSimplex (c := c) (r := fun _ => 2)
      (isOutside_standardIntervals (l := L.unop.len))).reindex (poleSelect g)).M) :
    spanMiddle ((capFace x (poleSelection g)).I (lastBox (c + 1 + (m + 1)))) y.2.2 = 2 := by
  obtain ⟨i, hi⟩ := hg
  induction i using Fin.lastCases with
  | cast i =>
    exact absurd (reindex_roundSimplex_M_eq_empty isOutside_standardIntervals (poleSelect g) i hi)
      (Set.nonempty_iff_ne_empty.1 ⟨y, hy⟩)
  | last =>
    have hone : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) = 1 := by
      refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 h)
      exact (Nat.le_of_lt_succ (Fin.isLt _)).trans
        (capLengths_eq (k := c + 1) (n := m + 1) _).le
    show ((standardIntervals _ _).a (poleSelection g (Fin.last _) 0) y.2.2 +
      (standardIntervals _ _).b (poleSelection g (Fin.last _) (Fin.last _)) y.2.2) / 2 = 2
    rw [hi]
    simp only [standardIntervals]
    exact (congrArg (fun r : ℝ => (4 * r - 3 + (4 * r - 1)) / 2)
      (Nat.cast_eq_one.2 hone)).trans (by norm_num)

include hx he hg in
/-- **The middle level of a face at a round start is the round sphere.** -/
theorem sliceBord_capFace :
    sliceBord (capFace x (poleSelection g)).toPBordSimplex hσ =
      (poleFace g fun _ : Fin (L.unop.len + 1) => 0).toPBordSimplex := by
  by_cases h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [poleFace_of_eq_zero g _ h]
    refine PBordSimplex.ext (funext fun i => IntSimplex.ext (funext₂ fun j s => ?_)
      (funext₂ fun j s => ?_)) (Set.eq_empty_of_forall_notMem fun y hy => ?_)
    · change (standardIntervals _ L.unop.len).a (poleSelect g i j) s =
        (poleWindows _ _).a (poleSelect g i j) s
      simp [poleWindows, poleStage, standardIntervals]
      ring
    · change (standardIntervals _ L.unop.len).b (poleSelect g i j) s =
        (poleWindows _ _).b (poleSelect g i j) s
      simp [poleWindows, poleStage, standardIntervals]
      ring
    · exact absurd (last_eq_one_of_mem hg hy (Fin.last _))
        fun e => Nat.zero_ne_one (h.symm.trans e)
  rw [poleFace_zero g h isOutside_standardIntervals]
  refine PBordSimplex.ext rfl (Set.ext fun y => ?_)
  refine (show y ∈ (sliceBord (capFace x (poleSelection g)).toPBordSimplex hσ).M ↔ _ from
    atTime_spanMiddle_mem_capFace_iff x hx g y).trans ?_
  change _ ↔ IsZero (fun i : Fin (c + 1 + (m + 1)) =>
    standardIntervals (capLengths (c + 1) (m + 1) i.castSucc) L.unop.len)
    (roundEqn c fun _ => 2) y.2 ∧ _
  constructor
  · rintro ⟨hb, τ, hτ, hμ⟩
    have h2 := spanMiddle_capFace hg (v := euclid 0 (c + 1 + (m + 1 + 1))
        ((atTime (spanMiddle ((capFace x (poleSelection g)).I (lastBox _))) y).1,
          (atTime (spanMiddle ((capFace x (poleSelection g)).I (lastBox _))) y).2.1))
      ((atTime_spanMiddle_mem_capFace_iff x hx g y).2 ⟨hb, τ, hτ, hμ⟩)
    obtain ⟨h₀, h₁⟩ := (exists_startDir_iff he y.2.1).1 ⟨τ, hτ, hμ.symm.trans h2⟩
    exact ⟨⟨h₀, by rw [roundEqn_eq]; linarith, boxFamily_reindex_subset _ _ hb⟩, hb⟩
  · intro hy
    obtain ⟨⟨h₀, h₁, -⟩, hb⟩ := id hy
    rw [roundEqn_eq] at h₁
    obtain ⟨τ, hτ, hsq⟩ := (exists_startDir_iff he y.2.1).2 ⟨h₀, by linarith⟩
    exact ⟨hb, τ, hτ, (spanMiddle_eq_two_of_mem x g hg h hy).trans hsq.symm⟩

include hx he in
/-- The direction of a point in the sphere, carried to the round one, is its direction there. -/
theorem roundMap_capDirection
    (q : Labels.points (sliceBord (capFace x (poleSelection g)).toPBordSimplex hσ).M) :
    (roundMap e (capDirection hσ hg q).2).1 =
      (Real.sqrt 2)⁻¹ • sphereDirection (c := c) (m := m + 1) q.1.1 := by
  rw [capDirection_snd]
  let y : Fin (c + 1 + (m + 1)) → ℝ := fun i => q.1.1 (Sum.inr i)
  obtain ⟨τ, hh, ht, -⟩ := exists_of_mem_capFace (Slices.slicePoint hσ q).2
  rw [slicePoint_last hσ hg q, hx] at ht
  have hy : y = startDir f τ := by
    have := (slicePoint_castSucc hσ q).symm.trans hh
    rwa [hx] at this
  have hτ : planeCoords x q.1.2 y = τ := by
    rw [planeCoords, hy, hx]
    exact leftInverse_apply (injective_startDir f) τ
  change e (‖WithLp.toLp 2 (planeCoords x q.1.2 y)‖⁻¹ • WithLp.toLp 2 (planeCoords x q.1.2 y)) = _
  rw [hτ, map_smul]
  have hz : sphereDirection (c := c) (m := m + 1) q.1.1 =
      (2 : ℝ) • e (WithLp.toLp 2 τ) := by
    ext i
    have h := (congrArg (fun w => w (radiusIndex c (m + 1) i)) (he τ)).trans
      (radiusEmbed_radiusIndex c (m + 1) _ i)
    rw [← hy] at h
    simp [sphereDirection, ← h, y, euclidVectorL, radiusIndex]
  have hn : ‖(WithLp.toLp 2 τ : EuclideanSpace ℝ (Fin (m + 2)))‖ = Real.sqrt 2 / 2 := by
    rw [eq_div_iff two_ne_zero, ← e.norm_map, ← (radiusEmbed c (m + 1)).norm_map, ← he]
    refine ((Real.sqrt_eq_iff_eq_sq zero_le_two (by positivity)).2 ?_).symm
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp [euclidVectorL]
    linarith
  rw [hz, hn, inv_div, smul_smul]
  congr 1
  field_simp

include hx he hg in
/-- **The label of a point of the round sphere is its direction, carried to the round one.** -/
theorem poleFace_zero_label
    (q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + (m + 1))) × ExtSimplex L.unop.len)
    (hq : q.1 ∈ fibre (poleFace g fun _ : Fin (L.unop.len + 1) => 0).M q.2)
    (hq' : q.1 ∈ fibre (sliceBord (capFace x (poleSelection g)).toPBordSimplex hσ).M q.2) :
    (poleFace g fun _ : Fin (L.unop.len + 1) => 0).label ⟨q, hq⟩ =
      sphereLabel c (m + 1) (roundMap e (capDirection hσ hg ⟨q, hq'⟩).2) := by
  have hne : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) ≠ 0 := fun h => by
    rw [poleFace_of_eq_zero g _ h] at hq
    exact hq.elim
  have hr := poleFace_zero g hne (isOutside_standardIntervals (l := L.unop.len))
  have hq2 : q.1 ∈ fibre ((roundSimplex (c := c) (r := fun _ => 2)
      (isOutside_standardIntervals (l := L.unop.len))).reindex (poleSelect g)).M q.2 := hr ▸ hq
  exact (label_eq_of_eq hr q hq hq2).trans
    ((reindex_roundSimplex_label _ (poleSelect g) ⟨q, hq2⟩).trans
      (congrArg (sphereLabel c (m + 1))
        (Subtype.ext (roundMap_capDirection x hx he g hσ hg ⟨q, hq'⟩).symm)))

end Round

variable (t : (smoothFrameSet (c + 1) (m + 1) : SSet.{0}) _⦋0⦌)

/-- The path of frames at a vertex. -/
abbrev poleFrame : CapFrames (c + 1) (m + 1) :=
  framesOf t (extPoint 0)

variable {t} {e : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))}
  (he : IsRoundStart (poleFrame t) e)

/-- **The comparison of the slices at a round vertex.** -/
def poleComparison :
    Labelled (pathStart (extSlicePlanes (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes t)) ⟶
      Labelled (pathStart (spherePlane c (m + 1))) :=
  Labelled.map (pathMap (roundMap e) fun w => spherePlane_roundMap he w) fun _ => rfl

/-- The vertex at a simplex of the boundary, through which the member at the pole is read. -/
abbrev poleSimplex (t : (smoothFrameSet (c + 1) (m + 1) : SSet.{0}) _⦋0⦌) (L : SimplexCategoryᵒᵖ) :
    (smoothFrameSet (c + 1) (m + 1) : SSet.{0}).obj L :=
  (smoothFrameSet (c + 1) (m + 1) : SSet.{0}).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
    (vertexSimplex t (op ⦋0⦌))

/-- Its frames are those of the vertex. -/
theorem framesOf_poleSimplex (L : SimplexCategoryᵒᵖ) (s : ExtSimplex L.unop.len) :
    framesOf (poleSimplex t L) s = poleFrame t :=
  congrArg (framesOf t) (Subsingleton.elim (ExtSimplex.map _ (ExtSimplex.map _ s)) (extPoint 0))

/-- The member at the pole is the middle level of the face, labelled on the slice. -/
theorem poleMember_app {d : (Fin (c + 1 + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : ((representableBoundary.{0} (poleCell c m)).obj d).obj L) :
    ((poleMember (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes t
        (capBoundaryMembers (c + 1) (m + 1))).app d).app L z =
      (((Labelled.map (a' := pathStart (extSlicePlanes (smoothFrameSet (c + 1) (m + 1)).ι
            capBandPlanes t))
          (pathMap ContinuousMap.snd fun w =>
            (extBandPlanes_vertexSimplex (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes t ⦋0⦌
              w).symm) fun _ => rfl).app ((forgetTime (c + 1) (m + 1)).obj d)).app L
        (((Labelled.map (a' := pathStart (extBandPlanes (smoothFrameSet (c + 1) (m + 1)).ι
            capBandPlanes (vertexSimplex t (op ⦋0⦌))))
          (pathMap (extBandAffine (CapSphere (m + 1)) (SimplexCategory.const L.unop ⦋0⦌ 0))
            fun w => extBandPlanes_affine (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes
              (SimplexCategory.const L.unop ⦋0⦌ 0).op rfl w) fun _ => rfl).app
            ((forgetTime (c + 1) (m + 1)).obj d)).app L
          (capProduct (poleSimplex t L)
            (isRegular_boundaryFace (k := c + 1) (n := m + 1) (boundaryAt z (poleSimplex t L)))
            (exists_boundarySelection (k := c + 1) (n := m + 1)
              (boundaryAt z (poleSimplex t L)))))) := by
  have hu : ∀ u : (Δ[0] : SSet.{0}).obj L, (SSet.stdSimplex.objEquiv u).op =
      (SimplexCategory.const L.unop ⦋0⦌ 0).op :=
    fun u => congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  exact congrArg (fun w =>
    (((timedSliceProjection (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes t).app ⦋0⦌).app
      d).app L w |>.1)
    (congrArg (Glued.diagonalValue _ (fun _ _ z x => capBandMember z x)
      (vertexSimplex t (op ⦋0⦌)) z) (hu ((SSet.const (X := (representableBoundary.{0}
        (poleCell c m)).obj d) (SSet.stdSimplex.obj₀Equiv.symm 0)).app L z)))

/-- A family of members followed by a map of labels is evaluated in turn. -/
theorem comp_whiskerLeft_app {N N' : ℕ} {A : Local.Diagram N}
    {F : (Fin N → SimplexCategory)ᵒᵖ ⥤ (Fin N' → SimplexCategory)ᵒᵖ} {X Y : Local.Diagram N'}
    (ψ : A ⟶ F ⋙ X) (h : X ⟶ Y) (d : (Fin N → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (z : (A.obj d).obj L) :
    ((ψ ≫ Functor.whiskerLeft F h).app d).app L z =
      (h.app (F.obj d)).app L ((ψ.app d).app L z) :=
  rfl

/-- At a stage zero the sphere is the member at the pole read through the comparison. -/
theorem poleFace_zero_eq_capProduct {d : (Fin (c + 1 + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : ((representableBoundary.{0} (poleCell c m)).obj d).obj L) :
    poleFace (d := d) z.1.down (fun _ : Fin (L.unop.len + 1) => 0) =
      ((poleComparison he).app ((forgetTime (c + 1) (m + 1)).obj d)).app L
        ((((Labelled.map (a' := pathStart (extSlicePlanes (smoothFrameSet (c + 1) (m + 1)).ι
              capBandPlanes t))
            (pathMap ContinuousMap.snd fun w =>
              (extBandPlanes_vertexSimplex (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes t ⦋0⦌
                w).symm) fun _ => rfl).app ((forgetTime (c + 1) (m + 1)).obj d)).app L
          (((Labelled.map (a' := pathStart (extBandPlanes (smoothFrameSet (c + 1) (m + 1)).ι
              capBandPlanes (vertexSimplex t (op ⦋0⦌))))
            (pathMap (extBandAffine (CapSphere (m + 1)) (SimplexCategory.const L.unop ⦋0⦌ 0))
              fun w => extBandPlanes_affine (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes
                (SimplexCategory.const L.unop ⦋0⦌ 0).op rfl w) fun _ => rfl).app
              ((forgetTime (c + 1) (m + 1)).obj d)).app L
            (capProduct (poleSimplex t L)
              (isRegular_boundaryFace (k := c + 1) (n := m + 1) (boundaryAt z (poleSimplex t L)))
              (exists_boundarySelection (k := c + 1) (n := m + 1)
                (boundaryAt z (poleSimplex t L))))))) := by
  let g : d.unop ⟶ poleCell c m := ULift.down (α := d.unop ⟶ poleCell c m) z.1
  let x := poleSimplex t L
  have hx := framesOf_poleSimplex (t := t) L
  let hσ := isRegular_boundaryFace (k := c + 1) (n := m + 1) (boundaryAt z x)
  let hg := exists_boundarySelection (k := c + 1) (n := m + 1) (boundaryAt z x)
  refine LabelledSimplex.ext_label (sliceBord_capFace x hx he g hσ hg).symm fun q hq hq' => ?_
  refine (poleFace_zero_label x hx he g hσ hg q hq hq').trans ?_
  refine Subtype.ext (Prod.ext rfl (congrArg (ContinuousMap.const unitInterval) ?_))
  refine (spherePlane_roundMap he _).trans ?_
  exact congrArg (fun u => capBandPlanes (u, (capDirection hσ hg ⟨q, hq'⟩).2))
    (hx (capDirection hσ hg ⟨q, hq'⟩).1).symm

/-- **The homotopy starts at the member at the pole.** -/
theorem poleMove_zero (d : (Fin (c + 1 + (m + 1 + 1)) → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ (poleMove c m).app d =
      (poleMember (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes t
          (capBoundaryMembers (c + 1) (m + 1)) ≫
        Functor.whiskerLeft (forgetTime (c + 1) (m + 1)) (poleComparison he)).app d := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun z => ?_
  rw [comp_whiskerLeft_app, poleMember_app, ← poleFace_zero_eq_capProduct he z]
  exact congrArg (poleFace (d := d) z.1.down) (funext fun _ => Nat.cast_zero)

end TangleGeneral.Values
