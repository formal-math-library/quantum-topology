import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegDual

/-!
# The readings of the marks at the end of the zoom at inflections

At the end of the normalising zoom of the straight frames of data the source plane is the lift of
the zoomed plane along the slope of the values times the ratio of the sizes.  The marks read these
lifts by the coordinates of the product at the start of a move of framings, with the covectors of
the data carried into them.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.zoomedCovectors`: **the carried covectors.**

## Main results

* `TangleGeneral.Higher.NormalNumbers.readings_source_weightedZoom`: the readings after a zoom.
* `TangleGeneral.Higher.FrameChoice.readings_inflectionZoom`: **the readings.**
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ}

/-- **Covectors over the coordinates of a frame in those of its product at the start** after the
sizes `a`. -/
def StraightFrame.zoomedCovectors {l : ℕ} (F : StraightFrame k n i l)
    (a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ) (s : ExtSimplex l) (c : Fin (n + 1)) :
    Fin (k + n) → ℝ :=
  (F.scaledRead a s.1 * orthoBasis (F.startProduct a s.1))ᵀ *ᵥ ℓ s c

/-- **They read vectors as the covectors read the scaled vectors.** -/
theorem IsStraightFrame.zoomedCovectors_dotProduct {l : ℕ} {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F)
    {a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hpos : ∀ u r, 0 < a u r)
    (ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ) (s : ExtSimplex l) (c : Fin (n + 1))
    (x : Fin (k + n) → ℝ) :
    F.zoomedCovectors a ℓ s c ⬝ᵥ orthoRead (F.startProduct a s.1) x =
      ℓ s c ⬝ᵥ F.read s.1 (fun r ↦ a s.1 r.castSucc * x r) := by
  rw [StraightFrame.zoomedCovectors, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_mulVec]
  show ℓ s c ⬝ᵥ F.scaledRead a s.1 *ᵥ orthoLift _ (orthoRead (F.startProduct a s.1) x) = _
  rw [orthoLift_orthoRead (h.posDef_startProduct hpos s.1), F.scaledRead_mulVec]

/-- **The product at the start reads vectors as the coordinates the scaled vectors.** -/
theorem IsStraightFrame.orthoRead_startProduct_dotProduct_orthoRead {l : ℕ} {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F)
    {a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hpos : ∀ u r, 0 < a u r)
    (u : Fin (l + 1) → ℝ) (x x' : Fin (k + n) → ℝ) :
    orthoRead (F.startProduct a u) x ⬝ᵥ orthoRead (F.startProduct a u) x' =
      F.read u (fun r ↦ a u r.castSucc * x r) ⬝ᵥ F.read u (fun r ↦ a u r.castSucc * x' r) := by
  rw [orthoRead_dotProduct (h.posDef_startProduct hpos _), StraightFrame.startProduct,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, F.scaledRead_mulVec,
    F.scaledRead_mulVec]

/-- **The readings at a source of a zoom with scaled weights**: where the source plane is the lift
along a slope, that of the zoomed source is the lift along the slope times the ratio of the sizes,
and its mark reads these lifts as that of the source the scaled ones. -/
theorem NormalNumbers.readings_source_weightedZoom {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
    {S : SimplexData (Z : SSet)} {ax : Fin (k + n)} (N : NormalNumbers S)
    (K : CoordinateFactors k n S) (C : GraphChoice S ax)
    (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
    (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L.unop.len) {c : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n))
        ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, C.plane (fun _ ↦ 1) D s.1 x = x ∧
        euclidVectorL (k + (n + 1)) (slopeLift ax c *ᵥ x) = v) :
    let G := N.weightedZoom K C base hbase hpoint
    let a := G.size w D
    let q := (G.source w D).label ⟨(C.point D s, s), G.point_mem w D s⟩
    let μ₀ := ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩).1.1.2
    let c' := c * a s.1 ax.castSucc / a s.1 (Fin.last (k + n))
    (∀ v, (pathStart (markProj π (Mark k n)) q).1 v = 0 ↔
        ∃ x, zoomedPlane a (C.plane (fun _ ↦ 1) D) s.1 x = x ∧
          euclidVectorL (k + (n + 1)) (slopeLift ax c' *ᵥ x) = v) ∧
      (∀ x x', weightedDot q.1.1.2.2.1 (slopeLift ax c' *ᵥ x) (slopeLift ax c' *ᵥ x') =
        weightedDot μ₀.2.1 (slopeLift ax c *ᵥ fun r ↦ a s.1 r.castSucc * x r)
          (slopeLift ax c *ᵥ fun r ↦ a s.1 r.castSucc * x' r)) ∧
      ∀ j x, q.1.1.2.1 j ⬝ᵥ (slopeLift ax c' *ᵥ x) =
        μ₀.1 j ⬝ᵥ (slopeLift ax c *ᵥ fun r ↦ a s.1 r.castSucc * x r) := by
  intro G a q μ₀ c'
  have hlab : q.1.1.2 = zoomFollow (N.contDiff_weightedSize K w D) (N.weightedSize_pos K w D)
      (K.contDiff_rampFactor w D) (K.rampFactor_pos w D) ((C.point D s, s), μ₀) := by
    simp only [q]
    rw [G.label_source]
    rfl
  have hread := zoomFollow_readings (N.contDiff_weightedSize K w D) (N.weightedSize_pos K w D)
    (K.contDiff_rampFactor w D) (K.rampFactor_pos w D) ((C.point D s, s), μ₀)
  refine ⟨fun v ↦ G.apply_pathStart_source_eq_zero_iff_slopeLift w D s hsrc v, fun x x' ↦ ?_,
    fun j x ↦ ?_⟩
  · rw [hlab, ← slopeLift_div (G.size_pos w D), ← slopeLift_div (G.size_pos w D)]
    exact (hread _ _).2
  · rw [hlab, ← slopeLift_div (G.size_pos w D)]
    exact (hread 0 _).1 j

namespace FrameChoice

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {p : Fin (n + 1)} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    I ((Z : SSet).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {ax : Fin (k + n)} {hi : i + 1 ≤ n} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + n)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k n) (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ Z.obj L)
  {a₀ : ι} (hA : A a₀ = 1)

/-- **The readings at the end of the zoom**: the plane, the product and the covectors. -/
theorem readings_inflectionZoom {L : SimplexCategoryᵒᵖ} (E : S.Data L) (s : ExtSimplex L.unop.len) :
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
      (D (S.toSimplex E)) (g (S.toSimplex E)) (μ (S.toSimplex E))
    let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    let a := G.size (fun _ ↦ 1) E
    let q := (G.source (fun _ ↦ 1) E).label
      ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
          (h (S.toSimplex E)).exists_inflection s, s), G.point_mem (fun _ ↦ 1) E s⟩
    let σ := LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))
    let c := deriv (fun Y ↦ foldValue σ (Y, s)) (foldInflection σ s) * a s.1 ax.castSucc /
      a s.1 (Fin.last (k + n))
    (∀ v, (pathStart (markProj π (Mark k n)) q).1 v = 0 ↔
        ∃ x, zoomedPlane a F.plane s.1 x = x ∧
          euclidVectorL (k + (n + 1)) (slopeLift ax c *ᵥ x) = v) ∧
      (∀ x x', zoomedPlane a F.plane s.1 x = x → zoomedPlane a F.plane s.1 x' = x' →
        weightedDot q.1.1.2.2.1 (slopeLift ax c *ᵥ x) (slopeLift ax c *ᵥ x') =
          orthoRead (F.startProduct a s.1) x ⬝ᵥ orthoRead (F.startProduct a s.1) x') ∧
      ∀ j x, zoomedPlane a F.plane s.1 x = x →
        q.1.1.2.1 j ⬝ᵥ (slopeLift ax c *ᵥ x) =
          F.zoomedCovectors a (fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) s j ⬝ᵥ
            orthoRead (F.startProduct a s.1) x := by
  intro F G a q σ c
  have hz := h (S.toSimplex E)
  have hF : IsStraightFrame (birthSlopeAt ax hi (D (S.toSimplex E)) A) F := hz.isStraightFrame hn
  have hpos : ∀ u r, 0 < a u r := G.size_pos (fun _ ↦ 1) E
  have hpl : ∀ x, F.plane s.1 x = (D (S.toSimplex E) s).plane *ᵥ x := fun x ↦
    inflectionFrame_plane ax hi A σ (D (S.toSimplex E)) (g (S.toSimplex E)) (μ (S.toSimplex E)) s x
  have hrd : F.read s.1 = orthoRead ((D (S.toSimplex E) s).product ax hi) :=
    congrArg (fun t ↦ orthoRead ((D (S.toSimplex E) t).product ax hi))
      (TangleGeneral.Generation.OpenCurve.simplexPoint_val s)
  let F₀ := FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced hmem
  obtain ⟨hplane, hdot, hcov⟩ := NormalNumbers.readings_source_weightedZoom
    (F₀.endNumbers (fun E u ↦ (FrameChoice.ofFrameData_end S r h hn hax hA E u).1)
      fun E u ↦ (FrameChoice.ofFrameData_end S r h hn hax hA E u).2.1)
    (CoordinateFactors.ofFrameData S r h hnat) F₀.toGraphChoice
    (fun E ↦ inflectionBase (r.app _ (S.toSimplex E)))
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection)
    (fun E s ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection s) (fun _ ↦ 1) E s
    (fun v ↦ hz.toIsInflectionData.source_lift (s := s) hn hax hpl v)
  have hscaled : ∀ x, zoomedPlane a F.plane s.1 x = x →
      (D (S.toSimplex E) s).plane *ᵥ (fun r ↦ a s.1 r.castSucc * x r) =
        fun r ↦ a s.1 r.castSucc * x r := fun x hx ↦ by
    rw [← hpl]
    exact (zoomedPlane_eq_self_iff hpos _ _).1 hx
  have hmark := value_moveSource_one (b (S.toSimplex E)) (r.app L (S.toSimplex E))
    ⟨(inflectionSource hn hz.hasMemberCharts hz.exists_inflection s, s),
      inflectionSource_mem hn hz.hasMemberCharts hz.exists_inflection s⟩
  refine ⟨hplane, fun x x' hx hx' ↦ (hdot x x').trans ?_, fun j x hx ↦ (hcov j x).trans ?_⟩
  · refine (congrArg (fun μ' : Mark k n ↦ weightedDot μ'.2.1 _ _) hmark).trans ?_
    refine ((hz.toIsInflectionData.product_read (hz.isAllowed s).posDef (hscaled x hx)
      (hscaled x' hx')).trans ?_)
    rw [← hrd]
    exact (hF.orthoRead_startProduct_dotProduct_orthoRead hpos s.1 x x').symm
  · refine (congrArg (fun μ' : Mark k n ↦ μ'.1 j ⬝ᵥ _) hmark).trans ?_
    refine (hz.toIsInflectionData.covector_read (hz.isAllowed s).posDef j (hscaled x hx)).trans ?_
    rw [← hrd]
    exact (hF.zoomedCovectors_dotProduct hpos
      (fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi) s j x).symm

end FrameChoice

end TangleGeneral.Higher

end
