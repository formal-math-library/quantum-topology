import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkStage
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkValues

/-!
# The stage of the move of marks to the end at the top axis

Over graphs chosen with fields at the end and with marks at their source points in the class of
the births, moving these marks to the marks at the end, at the times of the vertices, is a stage.
It is reached from a deformation ending at the graphs and ends at the graphs with the marks at the
end, and it stays in the part at the births and its new middle where the marks start with their
last dual vectors along the axes.

## Main definitions

* `TangleGeneral.Higher.TopMove`: fields at the end with frames, dual framings, factors, slopes and
  signs.
* `TangleGeneral.Higher.IsTopMove G g T`: what is asked of them over graphs.
* `TangleGeneral.Higher.IsTopMove.values`: **the moving values.**

## Main results

* `TangleGeneral.Higher.IsTopMove.isReached`: **the stage is reached.**
* `TangleGeneral.Higher.IsTopMove.values_one`: it ends at the marks at the end.
* `TangleGeneral.Higher.IsTopMove.valuedGraph_mem`: **it keeps the part and its new middle.**
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle Canon.Bordism
open CobordismGeneral
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The data of a move of marks to the end**: fields, frames, dual framings, factors, slopes and
the sign of the end, for each simplex. -/
structure TopMove {Z₀ : SSet} (S : SimplexData Z₀) (k n : ℕ) where
  /-- The fields. -/
  fields : ∀ {L}, S.Data L → TopFields k (n + 1) n L.unop.len
  /-- The frames of the planes. -/
  dir : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)
  /-- The dual framings. -/
  dual : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)
  /-- The factors. -/
  factor : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ
  /-- The slopes. -/
  slope : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ)
  /-- The signs. -/
  side : ∀ {L}, S.Data L → Bool

namespace TopMove

variable {Z₀ : SSet} {S : SimplexData Z₀} (T : TopMove S k n)

/-- The velocities. -/
abbrev velocity {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len) :
    Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ) :=
  topEndVelocity (T.side D) (T.dir D s.1) (T.dual D s.1) (T.factor D s.1) ((T.fields D).axis s.1)
    (T.slope D s)

/-- The fields with the framing at the end. -/
abbrev endFields {L : SimplexCategoryᵒᵖ} (D : S.Data L) : TopFields k (n + 1) n L.unop.len :=
  (T.fields D).withEndFraming (T.side D) (T.dir D) (T.dual D) (T.factor D)

end TopMove

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (n + 1))}

/-- The mark at the source point of a graph at the end. -/
def GraphChoice.sourceMark (G : GraphChoice S ax) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len) : Mark k (n + 1) :=
  ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩).1.1.2

/-- It depends on the label at the source point alone. -/
theorem GraphChoice.sourceMark_eq (G : GraphChoice S ax) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len)
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 2) (pathStart (markProj π (Mark k (n + 1))))
      (fun i ↦ (d.unop i).len) L.unop.len}
    (hρ : G.source (fun _ ↦ 1) D = ρ) {q : TangleGeneral.Labels.points ρ.M}
    (hq : q.1 = (G.point D s, s)) : G.sourceMark D s = (ρ.label q).1.1.2 := by
  subst hρ
  exact congrArg (·.1.1.2) ((G.source (fun _ ↦ 1) D).label_congr
    (q := ⟨(G.point D s, s), G.point_mem _ D s⟩) (q' := q) hq.symm)

/-- It is continuous. -/
theorem GraphChoice.continuous_sourceMark (G : GraphChoice S ax) {L : SimplexCategoryᵒᵖ}
    (D : S.Data L) : Continuous (G.sourceMark D) :=
  (continuous_subtype_val.comp ((G.source (fun _ ↦ 1) D).label.continuous.comp
    (((G.point D).continuous.prodMk continuous_id).subtype_mk fun s ↦
      G.point_mem (fun _ ↦ 1) D s))).fst.snd

variable {ι : Type} [Fintype ι]

/-- **What is asked of a move over graphs**: fields at the end, marks without weights in the class
of the births whose covectors have determinants of the sign at the end, naturally. -/
structure IsTopMove (G : GraphChoice S ax)
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (T : TopMove S k n) :
    Prop where
  /-- The fields are at the end. -/
  isTopEndFields : ∀ {L} (D : S.Data L),
    IsTopEndFields g (T.fields D) (T.dir D) (T.dual D) (T.factor D)
  /-- The marks have no weights. -/
  weights : ∀ {L} (D : S.Data L) s, (G.sourceMark D s).2.2 = 0
  /-- They are in the class. -/
  mark : ∀ {L} (D : S.Data L) s, IsTopBirthMark g (T.velocity D s) (G.sourceMark D s)
  /-- The determinants of their covectors have the signs at the end. -/
  sign : ∀ {L} (D : S.Data L) s,
    0 < (covectorValues (G.sourceMark D s) (T.velocity D s)).det *
      (covectorValues (topEndMark (T.velocity D s) ((T.endFields D).rows s.1)
        (G.sourceMark D s)) (T.velocity D s)).det
  /-- The data depend on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ∀ s : ExtSimplex L.unop.len,
    T.side D = T.side D' ∧ T.dir D s.1 = T.dir D' s.1 ∧ T.dual D s.1 = T.dual D' s.1 ∧
      T.factor D s.1 = T.factor D' s.1 ∧ (T.fields D).axis s.1 = (T.fields D').axis s.1 ∧
        (T.fields D).product s.1 = (T.fields D').product s.1 ∧ T.slope D s = T.slope D' s
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    let s' := ExtSimplex.map φ.unop.toOrderHom s
    T.side (S.comap φ D) = T.side D ∧ T.dir (S.comap φ D) s.1 = T.dir D s'.1 ∧
      T.dual (S.comap φ D) s.1 = T.dual D s'.1 ∧
      T.factor (S.comap φ D) s.1 = T.factor D s'.1 ∧
        (T.fields (S.comap φ D)).axis s.1 = (T.fields D).axis s'.1 ∧
          (T.fields (S.comap φ D)).product s.1 = (T.fields D).product s'.1 ∧
            T.slope (S.comap φ D) s = T.slope D s'

namespace IsTopMove

variable {G : GraphChoice S ax} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {T : TopMove S k n} (h : IsTopMove G g T) (hone : ∃ i, g i = 1)

/-- The mark on the way at a parameter and a time. -/
abbrev path (G : GraphChoice S ax) (T : TopMove S k n) {L : SimplexCategoryᵒᵖ}
    (D : S.Data L) (s : ExtSimplex L.unop.len) (t : ℝ) : Mark k (n + 1) :=
  topEndMove (T.fields D) (T.side D) (T.dir D) (T.dual D) (T.factor D) s.1 (T.slope D s)
    (G.sourceMark D s) t

/-- **The moving values.** -/
def values {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)) :=
  ⟨fun q ↦ path G T D q.1 (StraightFrame.moveTime w q.1.1),
    (h.isTopEndFields D).continuous_topEndMove hone (T.side D)
      (continuous_subtype_val.comp continuous_fst)
      ((T.slope D).continuous.comp continuous_fst)
      ((G.continuous_sourceMark D).comp continuous_fst)
      (continuous_const.sub ((contDiff_acrossScale w).continuous.comp
        (continuous_subtype_val.comp continuous_fst)))
      (fun q ↦ h.weights D q.1) (fun q ↦ h.mark D q.1) fun q ↦ h.sign D q.1⟩

/-- They depend on the simplices alone. -/
theorem values_congr {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L}
    (e : S.toSimplex D = S.toSimplex D') : h.values hone w D = h.values hone w D' := by
  ext1 q
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.congr e q.1
  obtain ⟨-, hρ, hp⟩ := G.congr (fun _ ↦ 1) e
  have hm : G.sourceMark D q.1 = G.sourceMark D' q.1 :=
    G.sourceMark_eq D q.1 hρ (q := ⟨(G.point D' q.1, q.1), G.point_mem _ D' q.1⟩)
      (Prod.ext (hp q.1).1.symm rfl)
  show path G T D q.1 _ = path G T D' q.1 _
  simp only [path, topEndMove, TopFields.rows, TopFields.withEndFraming, hm, h₀, h₁, h₂, h₃, h₄, h₅,
    h₆]

/-- **They commute with maps of vertices.** -/
theorem values_natural {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (s : ExtSimplex L'.unop.len)
    (v : Mark k (n + 1)) : h.values hone (w ∘ φ.unop.toOrderHom) (S.comap φ D) (s, v) =
      h.values hone w D (ExtSimplex.map φ.unop.toOrderHom s, v) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.natural φ D s
  obtain ⟨-, hρ, hp⟩ := G.natural φ (fun _ ↦ 1) D
  simp only [Function.comp_def] at hρ
  have hm : G.sourceMark (S.comap φ D) s =
      G.sourceMark D (ExtSimplex.map φ.unop.toOrderHom s) := by
    refine (G.sourceMark_eq (S.comap φ D) s hρ
      (q := ⟨(G.point (S.comap φ D) s, s), hρ ▸ G.point_mem _ _ s⟩) rfl).trans ?_
    have key : ∀ q : TangleGeneral.Labels.points (G.source (fun _ ↦ 1) D).M,
        q.1 = (G.point D (ExtSimplex.map φ.unop.toOrderHom s),
          ExtSimplex.map φ.unop.toOrderHom s) →
        ((G.source (fun _ ↦ 1) D).label q).1.1.2 =
          G.sourceMark D (ExtSimplex.map φ.unop.toOrderHom s) :=
      fun q hq ↦ (G.sourceMark_eq D _ rfl hq).symm
    exact key _ (Prod.ext (hp s).1 rfl)
  have ht : StraightFrame.moveTime (w ∘ φ.unop.toOrderHom) s.1 =
      StraightFrame.moveTime w (ExtSimplex.map φ.unop.toOrderHom s).1 := by
    simp only [StraightFrame.moveTime, acrossScale_pushforward, Function.comp_apply]
    rfl
  show path G T (S.comap φ D) s _ = path G T D _ _
  simp only [path, topEndMove, TopFields.rows, TopFields.withEndFraming, hm, ht, h₀, h₁, h₂, h₃, h₄,
    h₅, h₆]

/-- They fix the marks at the time zero. -/
theorem values_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    (v : Mark k (n + 1)) : h.values hone (fun _ ↦ 0) D (s, v) = G.sourceMark D s :=
  (h.isTopEndFields D).topEndMove_of_nonpos hone (T.side D) s.1 _ (h.weights D s) (h.mark D s)
    (by simp [StraightFrame.moveTime, acrossScale_zero])

/-- **At the time one they are the marks at the end.** -/
theorem values_one {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    (v : Mark k (n + 1)) : h.values hone (fun _ ↦ 1) D (s, v) =
      topEndMark (T.velocity D s) ((T.endFields D).rows s.1) (G.sourceMark D s) :=
  (h.isTopEndFields D).topEndMove_of_one_le hone (T.side D) s.1 _ (h.weights D s) (h.mark D s)
    (by simp [StraightFrame.moveTime, acrossScale_one])

/-- **The stage is reached** from a deformation ending on the graphs. -/
theorem isReached {g₀ last : S.Stage} (hreach : SimplexData.Stage.IsReached g₀ last)
    (hlast : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (last.deform (fun _ ↦ 1) D) = G.graph (fun _ ↦ 1) D)
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      G.valuedGraph (h.values hone) w D ∈ Z.obj L) :
    SimplexData.Stage.IsReached g₀ (G.valuedChoice (h.values hone) (h.values_congr hone)
      (h.values_natural hone) hmem).stage :=
  hreach.valued G _ _ _ hmem (fun _ D s ↦ h.values_zero hone D s _) hlast

section Keep

variable {B : Sub (markedTangles π (Mark k (n + 1)))}
  {P : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (n + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (n + 1)
    (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hstep : IsCentredStep (newMarking π (filtrationCondition k (n + 1)
      (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)) hP))
include h hone hstep

/-- **Marks moving to the end keep the part at the births and its new middle**, when they start
with their last dual vectors along the axes. -/
theorem valuedGraph_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (haction : G.action = markTwistAction k (n + 1)) (hshare : G.share (fun _ ↦ 1) D = 0)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 2))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (n + 1))).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub
      (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 2)) π)
    (hB : memberwiseSub (HasBirthFormNear (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ))) (fun g _ h ↦ h.restrict g) ≤ B)
    (hG : (G.graph (fun _ ↦ 1) D).1 ∈ (birthPart π (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
      newPart hstep.mem_of_simplicial d).obj L)
    (hax : ax = Fin.last (k + n))
    (hcentre : ∀ s : ExtSimplex L.unop.len,
      G.centre (fun _ ↦ 1) D s.1 = (T.fields D).centre s.1)
    (hplanes : ∀ (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ (T.fields D).plane s.1 y = y)
    (hheight : ∀ y (s : ExtSimplex L.unop.len) z,
      y - (T.fields D).centre s.1 = (T.endFields D).framing s.1 *ᵥ z →
      G.height (fun _ ↦ 1) D (y, s.1) = (T.fields D).profile (y ax, s.1) + 1 / 2 *
        (((T.endFields D).framing s.1 *ᵥ z) ⬝ᵥ
          (T.fields D).hessian s.1 *ᵥ ((T.endFields D).framing s.1 *ᵥ z)))
    (hJ : IsPlanePlaced (T.fields D).centre (T.fields D).plane
      (((T.endFields D).frame fun a ↦ topSlopeMatrix (g a)).timedHeight ax fun _ ↦ 0)
      (G.intervals (fun _ ↦ 1) D))
    (hsrc : ∀ (s : ExtSimplex L.unop.len) v,
      (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, (T.fields D).plane s.1 x = x ∧
        euclidVectorL (k + (n + 2)) (slopeLift ax (T.slope D s) *ᵥ x) = v)
    (hstart : ∀ s, ∃ r : ℝ, T.velocity D s
        ((covectorValues (G.sourceMark D s) (T.velocity D s))⁻¹ *ᵥ
          Pi.single (Fin.last (n + 1)) 1) =
      r • T.velocity D s (Pi.single (Fin.last (n + 1)) 1)) :
    G.valuedGraph (h.values hone) w D ∈ (birthPart π (Fin.last (n + 1))
        (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) B IsStarMember d ⊓
      newPart hstep.mem_of_simplicial d).obj L := by
  have hT := (h.isTopEndFields D).isTopFields hone (T.side D)
  have hspec := fun s ↦
    (h.isTopEndFields D).topEndVelocity_spec hone (T.side D) s.1 (T.slope D s) (h.weights D s)
  obtain ⟨i, hi⟩ := id hone
  refine GraphChoice.valuedGraph_mem_birthPart_inf_newPart (F := T.endFields D)
    (R₀ := fun a ↦ topSlopeMatrix (g a)) (V := T.velocity D)
    (A := fun u ↦ halfForm ((T.fields D).hessian u.1)
      ((horizontal k (n + 1)).comp (T.velocity D u)))
    (m := fun _ ↦ 1) (slope := T.slope D) hstep G (h.values hone) w D haction
    hshare hπ hBP hall hB hG hT (a₀ := i) (fun a r ha hr y ↦ ?_) (by simp [hax]; omega) hcentre
    hplanes hheight hJ hsrc (fun s x y e ↦ (hspec s).1 (congrArg (horizontal k (n + 1)) e))
    (fun s x ↦ topEndVelocity_eq_slopeLift _ _ _ _ _ hax _ x) (fun s x ↦ ?_) (fun s x ↦ ?_)
    (fun s ↦ ⟨1, by rw [one_smul]; exact (hspec s).2.2.1⟩) (fun _ ↦ one_pos) (fun s x y ↦ ?_)
    fun s c ↦ (h.isTopEndFields D).hasAxisValueAt_topEndMove hone (T.side D) s.1 _ (h.weights D s)
      (h.mark D s) (h.sign D s) (hstart s) ?_ ?_ 0 c _
  · obtain ⟨a', rfl⟩ : ∃ a' : Fin (n + 1), a = a'.succ :=
      ⟨⟨(a : ℕ) - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [show topSlopeMatrix (g i) *ᵥ y = topSlopeMatrix 1 *ᵥ y by rw [hi],
      topSlopeMatrix_mulVec_succ, one_mulVec]
    exact congrArg y (Fin.ext (by simp at hr ⊢; omega))
  · obtain ⟨z, hz⟩ := (hspec s).2.1 x
    rw [← hz]
    exact hT.plane_framing s z
  · rw [hax]
    refine (apply_axisDir_eq_horizontal_last _).symm.trans ?_
    exact topEndVelocity_axisDir ((h.isTopEndFields D).injective s.1)
      (fun z hz ↦ hi ▸ (h.isTopEndFields D).isMeetDual s.1 i z hz)
      ((h.isTopEndFields D).factor_pos s.1) ((h.isTopEndFields D).axis_unit s.1) _ x
  · rw [one_mul, halfForm_add_flip ((h.isTopEndFields D).symm s.1)]
    rfl
  · exact ((contDiff_cubeFormHeight (p := Fin.last (n + 1))).comp
      (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
  · rw [← one_smul ℝ (halfForm _ _)]
    refine hT.isAxisFunction_cubeFormHeight (r := 1) s (hspec s).1 (fun x ↦ ?_) ?_ one_pos
    · obtain ⟨z, hz⟩ := (hspec s).2.1 x
      exact hz ▸ hT.plane_framing s z
    · rw [one_smul]
      exact (hspec s).2.2.1

end Keep

end IsTopMove

end TangleGeneral.Higher

end
