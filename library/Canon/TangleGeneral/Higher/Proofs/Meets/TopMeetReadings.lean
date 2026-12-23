import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetMove

/-!
# The sources and products of a move to the end over a zoomed front

Where the source planes of straight frames at the top axis are lifts of the planes along slopes and
the marks there are read as by the frames, after the zoom with scaled weights they are lifts of the
planes of the meet along the slopes of the move, and on these lifts the marks have the product of
its fields.

## Main results

* `TangleGeneral.Higher.FrameChoice.source_topMeetMove`: **the source planes.**
* `TangleGeneral.Higher.FrameChoice.product_topMeetMove`: **the products of the marks.**
-/

open CategoryTheory MonoidalCategory Opposite Matrix Set Function HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.FrameChoice

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ι : Type} [Fintype ι] {ax : Fin (k + (n + 1))}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  (C₁ : FrameChoice S ax R) (K : CoordinateFactors k (n + 1) S) {L : SimplexCategoryᵒᵖ}
  (D : S.Data L)
  (hne : ∀ {L} (D : S.Data L) u,
    (C₁.frame D).lift u (dualRow ((C₁.frame D).rows u) (Fin.last (n + 1))) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C₁.frame D).endSlope u < 0)
  (hone : ∃ a, g a = 1)
  (u : (Z : SSet) ⟶ withSign (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}))
  (a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))
  {base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ}
  {hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D)}
  {hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C₁.point D s = euclidVectorL (k + (n + 1 + 1)) (base D s.1)}
  (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint).labelled w D ∈
      Z.obj L)
  (hrange : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) y,
    zoomedPlane (fun w ↦ (horizontalFactor (K.factor D w))⁻¹) (C₁.frame D).plane s.1 y = y ↔
      ∃ x, startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 x = y)
include hrange

omit hzoom in
include hneg in
/-- The planes of the fields are the zoomed ones. -/
theorem plane_topMeetMove_iff (s : ExtSimplex L.unop.len) (y : Fin (k + (n + 1)) → ℝ) :
    ((C₁.topMeetMove K hne hneg hone u a).fields D).plane s.1 y = y ↔
      zoomedPlane (fun v ↦ (C₁.normalisedFactor K D v)⁻¹) (C₁.frame D).normalised.plane s.1 y =
        y := by
  rw [C₁.zoomedPlane_normalisedFactor K D hneg u hrange s y]
  exact (meetEndPlane_eq_self_iff hone _ s y).trans Iff.rfl

/-- **The source planes are lifts of the planes along the slopes of the move**, when those of the
straight frames are along the given slopes. -/
theorem source_topMeetMove (s : ExtSimplex L.unop.len)
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (n + 1)))
        ((C₁.source D).label ⟨(C₁.point D s, s), C₁.point_mem D s⟩)).1 v = 0 ↔
      ∃ x, (C₁.frame D).plane s.1 x = x ∧
        euclidVectorL (k + (n + 2)) (slopeLift ax (a D s) *ᵥ x) = v)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2)))) :
    let G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom
    let T := C₁.topMeetMove K hne hneg hone u a
    (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, (T.fields D).plane s.1 x = x ∧
        euclidVectorL (k + (n + 2)) (slopeLift ax (T.slope D s) *ᵥ x) = v := by
  intro G T
  set N := C₁.endNumbers hne hneg
  set W := N.weightedZoom K C₁.toGraphChoice base hbase hpoint
  have e : ∀ i, (N.weightedSize K (fun _ ↦ 1) D s.1 i)⁻¹ = C₁.normalisedFactor K D s.1 i :=
    fun i ↦ by
      cases i using Fin.lastCases <;>
        simp [N, normalisedFactor, NormalNumbers.weightedSize, CoordinateFactors.rampFactor,
          NormalNumbers.rampRadius, normalSize, FrameChoice.endNumbers]
  have hsize : W.size (fun _ ↦ 1) D s.1 = (C₁.normalisedFactor K D s.1)⁻¹ :=
    funext fun i ↦ by rw [Pi.inv_apply, ← e i, inv_inv]; rfl
  refine (W.apply_pathStart_source_eq_zero_iff_slopeLift (fun _ ↦ 1) D s hsrc v).trans
    (exists_congr fun x ↦ and_congr ?_ (Iff.of_eq (congrArg (fun c ↦
      euclidVectorL (k + (n + 2)) (slopeLift ax c *ᵥ x) = v) ?_)))
  · refine Iff.trans ?_ (C₁.plane_topMeetMove_iff K D hne hneg hone u a hrange s x).symm
    simp only [zoomedPlane, hsize]
    exact Iff.rfl
  · rw [hsize]
    show a D s * _ / _ = a D s * _ / _
    simp only [Pi.inv_apply]
    have := (C₁.normalisedFactor_pos K D hneg s.1 ax.castSucc).ne'
    have := (C₁.normalisedFactor_pos K D hneg s.1 (Fin.last (k + (n + 1)))).ne'
    field_simp

/-- **The marks have the products of the fields on the lifts**, where those of the straight frames
are read as by them and the factors are those of their weights. -/
theorem product_topMeetMove (s : ExtSimplex L.unop.len) {ε : Fin (n + 1 + 1) → ℝ}
    (hmark : (C₁.frame D).IsEndMark ax s.1 (R D) g (a D s) ε (C₁.toGraphChoice.sourceMark D s))
    (hK : K.factor D s.1 = halfWeightFactor (C₁.toGraphChoice.sourceMark D s).2.2)
    {x y : Fin (k + (n + 1)) → ℝ}
    (hx : ((C₁.topMeetMove K hne hneg hone u a).fields D).plane s.1 x = x)
    (hy : ((C₁.topMeetMove K hne hneg hone u a).fields D).plane s.1 y = y) :
    let G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom
    let T := C₁.topMeetMove K hne hneg hone u a
    weightedDot (G.sourceMark D s).2.1 (slopeLift ax (T.slope D s) *ᵥ x)
      (slopeLift ax (T.slope D s) *ᵥ y) = x ⬝ᵥ (T.fields D).product s.1 *ᵥ y := by
  intro G T
  have hw : (C₁.frame D).normalised.IsEndMark ax s.1 (R D) g (a D s) ε
      (C₁.toGraphChoice.sourceMark D s) :=
    ⟨hmark.factor_pos, hmark.covector, hmark.product, hmark.slope⟩
  exact hw.weightedDot_zoomed (C₁.normalisedFactor_pos K D hneg)
    (div_mul_cancel₀ _ (C₁.normalisedFactor_pos K D hneg _ _).ne')
    (C₁.sourceMark_weightedZoom_one K D hne hneg hzoom s hK).2.1
    ((C₁.plane_topMeetMove_iff K D hne hneg hone u a hrange s x).1 hx)
    ((C₁.plane_topMeetMove_iff K D hne hneg hone u a hrange s y).1 hy)

end TangleGeneral.Higher.FrameChoice

end
