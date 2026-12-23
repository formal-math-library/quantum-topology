/-
The values of bent coupons.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Lanes.LabelledLanes
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.RightArc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentFlat
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentLevel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentStack

/-!
# The values of bent coupons

A bent coupon with its two ends on the top face has as value the coevaluation followed by the
coupon on the second strand; with its two ends on the bottom face, the coupon on the second
strand followed by the evaluation on the other side.

## Main results

* `BordismPresentation.ModularFunctor.IsBentCoupon.isLevelBend_flatCurves`: a flattened bent
  coupon is a level bend, separated at its turn.
* `BordismPresentation.ModularFunctor.presentedVal_bentCup`, `presentedVal_bentCap`: the values.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB TensorCat
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

namespace IsBentCoupon

variable {D : Diagram A B} {top : Bool} {c : Fin D.graph.coupons}
  {r₀ r₁ : Fin D.graph.ribbons} {μ : ℝ} (h : IsBentCoupon D top c r₀ r₁ μ)

include h

/-- A flattened bent coupon with its square right of the turn is separated at the turn. -/
theorem isTurnSeparated_flatCurves {d : ℝ}
    (hd : ∀ q ∈ unitSquare, (D.strand r₀ μ).2.1 < (D.plaque c (shrinkAcross d q)).2.1) :
    IsTurnSeparated top c r₀ r₁ μ (flatCurves D d) where
  beside := h.beside
  ribbon s hs := by
    have h1 := h.after₁ s hs
    rw [h.attached₁] at h1
    exact (h.turn_lt_column (level_mem_Icc top)).trans_le h1
  square := hd

/-- **A flattened bent coupon is a level bend.** -/
theorem isLevelBend_flatCurves {d : ℝ} (hd0 : d ∈ Ioc (0 : ℝ) 1)
    (hd : ∀ q ∈ unitSquare, (D.strand r₀ μ).2.1 < (D.plaque c (shrinkAcross d q)).2.1) :
    IsLevelBend D top c r₀ r₁ μ (flatCurves D d) := by
  have hS := h.isTurnSeparated_flatCurves hd
  obtain ⟨hμ0, hμ1⟩ := h.turn_mem
  have hd' : d ∈ Icc (0 : ℝ) 1 := ⟨hd0.1.le, hd0.2⟩
  have hder : ∀ r s, deriv ((flatCurves D d).curve r) s = (deriv (D.strand r) s).2 := fun r s =>
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt).deriv
  have hc : ∀ c', ContDiff ℝ ∞ (fun q => (D.plaque c' (shrinkAcross d q)).2.1) := fun c' =>
    ((D.plaque_contDiff c').comp ((contDiff_const.add (contDiff_const.mul
      (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd)).snd.fst
  have hT : ∀ t, (D.plaque c (1 / 2, level t)).2.2 ∈ Ioo (0 : ℝ) 1 := fun t =>
    (D.plaque_mem_openCube c _ (middle_mem_unitSquare (level_mem_Icc t))).2
  have hlev : ∀ t, (flatCurves D d).square c (1 / 2, level t) =
      (D.plaque c (1 / 2, level t)).2 := fun t => by
    cases t <;> simp [PlanarCurves.square, flatCurves, shrinkAcross, level]
  refine
  { contDiff := fun r => (D.strand_contDiff r).snd
    contDiff_across := hc
    across_increases := fun q hq => ?_
    high_pos := ?_
    square_mem := fun q hq => ?_
    ends := fun r => Prod.ext rfl (h.height_free r)
    vertical := fun r => ?_
    mem := fun r s hs hne => ?_
    attached₀ := by rw [hlev, ← h.attached₀]; rfl
    attached₁ := by rw [hlev, ← h.attached₁]; rfl
    turns := fun s hs hne => by rw [hder]; exact h.turns s hs hne
    across_turn := by rw [hder]; exact h.across_turn
    rises₁ := fun s hs => by rw [hder]; exact h.rises₁ s hs
    sides_order := fun s hs s' hs' hl hr _ => hS.lt_of_sides hs hs' hl hr
    ribbons_order := fun s hs s' hs' hl _ => (hS.le_turn hs hl).trans_lt (hS.ribbon s' hs')
    square_order := fun s hs q hq hl _ => (hS.le_turn hs hl).trans_lt (hd q hq) }
  · have hsh : ContDiff ℝ ∞ fun q => D.plaque c (shrinkAcross d q) :=
      (D.plaque_contDiff c).comp ((contDiff_const.add (contDiff_const.mul
        (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd)
    have hsm : ContDiff ℝ ∞ (flatSquare (D.plaque c) d 0) :=
      contDiff_const.prodMk ((hc c).prodMk ((contDiff_const.mul hsh.snd.snd).add
        (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_snd)))))
    have hf := (hsm.differentiable (by simp) q).hasFDerivAt
    have hy := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp q hf
    show 0 < fderiv ℝ (fun q => (flatSquare (D.plaque c) d 0 q).2.1) q (1, 0)
    rw [show fderiv ℝ (fun q => (flatSquare (D.plaque c) d 0 q).2.1) q = _ from hy.fderiv,
      ContinuousLinearMap.comp_apply, fderiv_flatSquare (D.plaque_contDiff c)]
    simpa using mul_pos hd0.1 (h.square _ (shrinkAcross_mem hd' hq)).1
  · have := flatHeight_lt D (c := c) (v := 0) (left_mem_Icc.2 zero_le_one)
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_lt_one
    simpa [flatHeight, flatCurves] using this
  · refine ⟨(D.plaque_mem_openCube c _ (shrinkAcross_mem hd' hq)).1.2, ?_⟩
    show (D.plaque c (1 / 2, 0)).2.2 + ((D.plaque c (1 / 2, 1)).2.2 -
      (D.plaque c (1 / 2, 0)).2.2) * q.2 ∈ Ioo (0 : ℝ) 1
    exact convex_Ioo (0 : ℝ) 1 (hT false) (hT true) (sub_nonneg.2 hq.2.2) hq.2.1 (by ring) |>
      fun e => by convert e using 1; simp [level]; ring
  · obtain ⟨t, a, ha, -, -, h1, -, h3⟩ := D.free_end (r, top) ((h.isFree_iff _).2 rfl)
    filter_upwards [h3] with s e
    exact e.2.1.trans (congrArg (fun p => p.2.1) h1).symm
  · obtain ⟨⟨-, h2⟩, h3⟩ := D.strand_mem_openCube r s hs fun e hf => by
      obtain rfl : e = top := (h.isFree_iff _).1 hf
      exact hne
    exact ⟨h2, h3⟩

/-- **The two points of the face `top`.** -/
theorem pts_eq (hA : A.IsCentred) (hB : B.IsCentred) :
    (if top then B else A).pts = ⋃ i : Fin 2, {((1 / 2, (D.strand (![r₀, r₁] i) (level top)).2.1),
      (1, 0), D.colouring.ribbon (![r₀, r₁] i), true)} := by
  have hcent : ∀ t : Bool, ∀ a ∈ (if t then B else A).pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := by
    intro t a ha
    cases t
    exacts [hA a ha, hB a ha]
  have key : ∀ r, ∃ a ∈ (if top then B else A).pts, a = ((1 / 2, (D.strand r (level top)).2.1),
      (1, 0), D.colouring.ribbon r, true) := fun r => by
    obtain ⟨t, a, ha, hcol, hdir, h1, -⟩ := D.free_end (r, top) ((h.isFree_iff _).2 rfl)
    obtain rfl : t = top := level_injective
      ((congrArg (fun p => p.2.2) h1).symm.trans (h.height_free r))
    refine ⟨a, ha, Prod.ext (Prod.ext (hcent t a ha).1 ?_) (Prod.ext (hcent t a ha).2
      (Prod.ext hcol.symm ?_))⟩
    · exact (congrArg (fun p => p.2.1) h1).symm
    · rw [hdir, RibbonGraphB.upward, h.dir]
      cases t <;> rfl
  ext a
  simp only [mem_iUnion, mem_singleton_iff]
  constructor
  · intro ha
    obtain ⟨⟨r, e⟩, hb, h1⟩ := D.boundary_covered top a ha
    obtain rfl : e = top := (h.isFree_iff _).1 hb
    obtain ⟨a', ha', e'⟩ := key r
    have hp : a.1 = a'.1 := by
      rw [e']
      exact Prod.ext (hcent e a ha).1 (congrArg (fun p => p.2.1) h1).symm
    rw [(if e then B else A).position_injective a ha a' ha' hp, e']
    rcases h.ribbon_eq r with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨i, rfl⟩
    obtain ⟨a', ha', rfl⟩ := key (![r₀, r₁] i)
    exact ha'

/-- The standard drawing and its value. -/
theorem presentedVal_eq_of_figure [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred) {H : Diagram A B}
    (hH : H.figure = curveFigureOn (Icc (-3) (4 / 3))
        (fun s => (1 / 2, modelLeft top (D.strand r₀ (level top)).2.1 s))
        (fun _ => (1, 0, 0)) (-outward top) (D.colouring.ribbon r₀) ⊔
      curveFigureOn (Icc 0 1) (fun s => (1 / 2, modelRight top (D.strand r₁ (level top)).2.1 s))
        (fun _ => (1, 0, 0)) 1 (D.colouring.ribbon r₁) ⊔
      (∅, {(unitSquare.domRestrict fun q =>
        ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, (if top then (1 : ℝ) / 3 else 7 / 12) + 1 / 12 * q.2),
        Arrow.mk (D.colouring.coupon c))})) :
    D.presentedVal hθ hA hB = H.presentedVal hθ hA hB := by
  obtain ⟨d, hd0, hd, E, hE, hval⟩ := h.exists_flatCurves hθ hA hB
  obtain ⟨ψ, hψ, hψ0, hψ1, hψμ, hψd⟩ := exists_runTime (κ := if top then 5 / 26 else 21 / 26)
    h.turn_mem (by cases top <;> norm_num)
  have hQ := h.isLevelBend_bentModel hψ hψ0 hψ1 hψμ hψd
  obtain ⟨E', hE'⟩ := (h.isGood hQ).exists_diagram hA hB
  rw [← hval, h.presentedVal_eq_of_isLevelBend hθ hA hB (h.isLevelBend_flatCurves hd0 hd)
    (h.isTurnSeparated_flatCurves hd) hQ hE hE']
  exact Diagram.presentedVal_eq_of_figure_eq hθ hA hB
    ((h.figure_of_bentModel hψ hψ0 hψ1 hψd hE').trans hH.symm)

end IsBentCoupon

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- Two points that slide along the centre line between the places of a row and their places on
a face: the points at both ends and the figure. -/
theorem exists_modelSlide (top : Bool) (x x' : C) {y₀ y₁ : ℝ} (h0 : y₀ ∈ Ioo (0 : ℝ) 1)
    (h1 : y₁ ∈ Ioo (0 : ℝ) 1) (hy : y₀ < y₁) :
    ∃ W : MovingPoints (Fin 2) C, (∀ i t, (W.pos i t).1 = 1 / 2 ∧ W.frame i t = (1, 0)) ∧
      (W.boundary (if top then 0 else 1)).pts =
        (boundary ((FreeMonoidalCategory.of (x, true)).tensor
        (FreeMonoidalCategory.of (x', true)))).pts ∧
      (W.boundary (if top then 1 else 0)).pts =
        (⋃ i : Fin 2, {((1 / 2, ![y₀, y₁] i), (1, 0), ![x, x'] i, true)}) ∧
      W.figure = curveFigure (fun t => (1 / 2, modelSlide top (1 / 4) y₀ t, t))
          (fun _ => (1, 0, 0)) 1 x ⊔
        curveFigure (fun t => (1 / 2, modelSlide top (3 / 4) y₁ t, t))
          (fun _ => (1, 0, 0)) 1 x' := by
  set a : Fin 2 → ℝ := if top then ![1 / 4, 3 / 4] else ![y₀, y₁] with ha
  set b : Fin 2 → ℝ := if top then ![y₀, y₁] else ![1 / 4, 3 / 4] with hb
  have hp : ∀ i, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i ∈ Ioo (0 : ℝ) 1 := fun i => by
    fin_cases i <;> norm_num
  have hq : ∀ i, (![y₀, y₁] : Fin 2 → ℝ) i ∈ Ioo (0 : ℝ) 1 := fun i => by
    fin_cases i
    exacts [h0, h1]
  have ha' : ∀ i, a i ∈ Ioo (0 : ℝ) 1 := fun i => by
    rw [ha]; cases top
    exacts [hq i, hp i]
  have hb' : ∀ i, b i ∈ Ioo (0 : ℝ) 1 := fun i => by
    rw [hb]; cases top
    exacts [hp i, hq i]
  have hmq : StrictMono (![y₀, y₁] : Fin 2 → ℝ) := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i; simpa using hy
  have hmp : StrictMono (![1 / 4, 3 / 4] : Fin 2 → ℝ) := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i; norm_num
  have hma : StrictMono a := by rw [ha]; cases top; exacts [hmq, hmp]
  have hmb : StrictMono b := by rw [hb]; cases top; exacts [hmp, hmq]
  set L := Lanes.slide a b ha' hb' hma.injective fun i j hij => hmb (hma.lt_iff_lt.1 hij) with hL
  set W := L.tracks ![x, x'] (fun _ => true) with hW
  refine ⟨W, fun i t => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · ext z
    simp only [MovingPoints.boundary, mem_range, boundary, Boundary.mem_tensor_pts_iff,
      Fin.exists_fin_two, hW, Lanes.tracks]
    cases top <;>
      simp [hL, Lanes.slide_pos_zero, Lanes.slide_pos_one, ha, hb, point, eq_comm] <;>
      norm_num [or_comm]
  · ext z
    simp only [MovingPoints.boundary, mem_range, mem_iUnion, mem_singleton_iff,
      Fin.exists_fin_two, hW, Lanes.tracks]
    cases top <;> simp [hL, Lanes.slide_pos_zero, Lanes.slide_pos_one, ha, hb, eq_comm]
  · rw [MovingPoints.figure_eq_iSup_curveFigure, iSup_fin_two]
    simp only [hW, Lanes.tracks, outward, if_true]
    cases top <;> rfl

/-- **The value of a bent coupon over a cup.** -/
theorem presentedVal_bentCup (hθ : IsRibbon θ) {D : Diagram Boundary.empty B} (hB : B.IsCentred)
    {c : Fin D.graph.coupons} {r₀ r₁ : Fin D.graph.ribbons} {μ : ℝ}
    (h : IsBentCoupon D true c r₀ r₁ μ) {Y Y' : C} (hY : D.colouring.ribbon r₀ = Y)
    (hY' : D.colouring.ribbon r₁ = Y') (g : (Yᘁ : C) ⟶ Y')
    (hg : Arrow.mk (D.colouring.coupon c) = Arrow.mk g)
    (e : B.pointList.map Boundary.ptObj = endObjs ((FreeMonoidalCategory.of (Y, true)).tensor
      (FreeMonoidalCategory.of (Y', true)))) :
    D.presentedVal hθ Boundary.isCentred_empty hB = eqToHom Boundary.evalObj_empty ≫
      (η_ Y (Yᘁ : C) ≫ Y ◁ g) ≫
        (LatticeConjectures.Skein.LabelledLanes.rowComparison B _ e).inv := by
  obtain ⟨Ec, hEc⟩ := isDrawn (RibbonDiagramB.cup Y)
  obtain ⟨ET, hET⟩ := isDrawn ((RibbonDiagramB.id (FreeMonoidalCategory.of (Y, true))).tensor
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (Y, false))
      (FreeMonoidalCategory.of (Y', true)) g))
  obtain ⟨W, hW, hW0, hW1, hWfig⟩ := exists_modelSlide true Y Y' (h.free_mem r₀) (h.free_mem r₁)
    h.free_lt
  obtain ⟨F, hF, hFv⟩ := LatticeConjectures.Skein.exists_slide_diagram hθ W hW (Y := B) hW0.symm
    (by
      rw [show B.pts = _ from h.pts_eq Boundary.isCentred_empty hB]
      refine Eq.trans ?_ hW1.symm
      exact iUnion_congr fun i => by fin_cases i <;> simp [hY, hY'])
    (isCentred_boundary _) hB ((map_ptObj_pointList_boundary _).trans e.symm)
  obtain ⟨H₁, hH₁⟩ := Diagram.exists_isStack Ec ET
  obtain ⟨H, hH⟩ := Diagram.exists_isStack H₁ F
  have hfig : H.figure = H₁.figure.map (squeeze false) ⊔ F.figure.map (squeeze true) :=
    Prod.ext hH.1 hH.2
  rw [show (H₁.figure.map (squeeze false) ⊔ F.figure.map (squeeze true) : Figure C) =
      ((Ec.figure.map (squeeze false) ⊔ ET.figure.map (squeeze true)).map (squeeze false) ⊔
        W.figure.map (squeeze true)) by rw [hF, ← (Prod.ext hH₁.1 hH₁.2 :
          H₁.figure = Ec.figure.map (squeeze false) ⊔ ET.figure.map (squeeze true))],
    hEc, hET.trans (figure_strand_tensor_coupon Y (Y, false) (Y', true) g), hWfig,
    Figure.map_sup] at hfig
  rw [show (RibbonDiagramB.cup Y).figure =
      curveFigure (arc true 0 (1 / 2, 1 / 2)) (fun _ => (1, 0, 0)) (-outward true) Y by
    show Boundary.arcsFigure true 0 (point (Y, true)) = _
    rw [arcsFigure_point, arcFigure_eq_curveFigure, funext arcFraming_one_zero]] at hfig
  have hkey := h.presentedVal_eq_of_figure hθ Boundary.isCentred_empty hB (H := H) (by
    refine hfig.trans ?_
    rw [← figure_bentStack, hg, hY, hY']
    simp only [if_true, Bool.not_true, outward, Bool.false_eq_true, if_false]
    rfl)
  refine hkey.trans ((hH.presentedVal_eq hθ (isCentred_boundary _) (isCentred_boundary _)
    hB).trans ?_)
  rw [hH₁.presentedVal_eq hθ (isCentred_boundary _) (isCentred_boundary _) (isCentred_boundary _),
    hFv, show Ec.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) = _ from
      hasValue_cup hθ Y Ec hEc,
    show ET.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) = _ from
      hasValue_presentedVal hθ _ ET hET]
  have key : ∀ {P Q R S T U W : C} (a : P ⟶ Q) (b : Q ⟶ R) (E : S ≅ R) (k : R ⟶ T) (d : T ⟶ U)
      (l : U ⟶ W), a ≫ (b ≫ E.inv) ≫ E.hom ≫ (k ≫ d) ≫ l = a ≫ (b ≫ k) ≫ (d ≫ l) :=
    fun a b E k d l => by simp
  simp only [RibbonDiagramB.eval, Category.assoc]
  refine (key _ _ _ _ _ _).trans ?_
  congr 2
  · exact Category.comp_id _
  · exact congrArg _ (id_tensorHom _ _)
  · simp [rowEval, LatticeConjectures.Skein.LabelledLanes.rowComparison]


/-- **The value of a bent coupon under a cap.** -/
theorem presentedVal_bentCap (hθ : IsRibbon θ) {D : Diagram A Boundary.empty} (hA : A.IsCentred)
    {c : Fin D.graph.coupons} {r₀ r₁ : Fin D.graph.ribbons} {μ : ℝ}
    (h : IsBentCoupon D false c r₀ r₁ μ) {X X' : C} (hX : D.colouring.ribbon r₀ = X)
    (hX' : D.colouring.ribbon r₁ = X') (f : X' ⟶ (Xᘁ : C))
    (hf : Arrow.mk (D.colouring.coupon c) = Arrow.mk f)
    (e : A.pointList.map Boundary.ptObj = endObjs ((FreeMonoidalCategory.of (X, true)).tensor
      (FreeMonoidalCategory.of (X', true)))) :
    D.presentedVal hθ hA Boundary.isCentred_empty =
      (LatticeConjectures.Skein.LabelledLanes.rowComparison A _ e).hom ≫
        (X ◁ f ≫ rightEval θ X) ≫ eqToHom Boundary.evalObj_empty.symm := by
  set Ec := rightArc X with hEcdef
  have hEc : Ec.figure = curveFigure (arc false 0 (1 / 2, 1 / 2)) (fun _ => (1, 0, 0)) 1 X := by
    rw [hEcdef, figure_rightArc, arcsFigure_point, arcFigure_eq_curveFigure,
      funext arcFraming_one_zero]
    simp [outward]
  have hEcv := presentedVal_rightArc hθ X
  obtain ⟨ET, hET⟩ := isDrawn ((RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).tensor
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (X', true))
      (FreeMonoidalCategory.of (X, false)) f))
  obtain ⟨W, hW, hW1, hW0, hWfig⟩ := exists_modelSlide false X X' (h.free_mem r₀) (h.free_mem r₁)
    h.free_lt
  obtain ⟨F, hF, hFv⟩ := LatticeConjectures.Skein.exists_slide_diagram hθ W hW (X := A)
    (by
      rw [show A.pts = _ from h.pts_eq hA Boundary.isCentred_empty]
      refine Eq.trans ?_ hW0.symm
      exact iUnion_congr fun i => by fin_cases i <;> simp [hX, hX'])
    hW1.symm hA (isCentred_boundary _) (e.trans (map_ptObj_pointList_boundary _).symm)
  obtain ⟨H₁, hH₁⟩ := Diagram.exists_isStack ET Ec
  obtain ⟨H, hH⟩ := Diagram.exists_isStack F H₁
  have hfig : H.figure = F.figure.map (squeeze false) ⊔ H₁.figure.map (squeeze true) :=
    Prod.ext hH.1 hH.2
  rw [show (F.figure.map (squeeze false) ⊔ H₁.figure.map (squeeze true) : Figure C) =
      (W.figure.map (squeeze false) ⊔
        (ET.figure.map (squeeze false) ⊔ Ec.figure.map (squeeze true)).map (squeeze true)) by
          rw [hF, ← (Prod.ext hH₁.1 hH₁.2 :
            H₁.figure = ET.figure.map (squeeze false) ⊔ Ec.figure.map (squeeze true))],
    hEc, hET.trans (figure_strand_tensor_coupon X (X', true) (X, false) f), hWfig,
    Figure.map_sup (squeeze true)] at hfig
  have hkey := h.presentedVal_eq_of_figure hθ hA Boundary.isCentred_empty (H := H) (by
    refine hfig.trans ?_
    rw [← figure_bentStack, hf, hX, hX']
    simp only [if_true, Bool.not_false, outward, Bool.false_eq_true, if_false, neg_neg]
    rw [sup_comm, sup_comm (Figure.map (squeeze true) (Figure.map (squeeze false) _))]
    rfl)
  refine hkey.trans ((hH.presentedVal_eq hθ hA (isCentred_boundary _)
    (isCentred_boundary _)).trans ?_)
  rw [hH₁.presentedVal_eq hθ (isCentred_boundary _) (isCentred_boundary _) (isCentred_boundary _),
    hFv, hEcv,
    show ET.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) = _ from
      hasValue_presentedVal hθ _ ET hET]
  have key : ∀ {P Q R S T U W : C} (a : P ⟶ Q) (b : Q ⟶ R) (k : R ⟶ T) (E : U ≅ T) (d : T ⟶ S)
      (l : S ⟶ W), a ≫ b ≫ (k ≫ E.inv) ≫ E.hom ≫ d ≫ l = (a ≫ b) ≫ (k ≫ d) ≫ l :=
    fun a b k E d l => by simp
  simp only [RibbonDiagramB.eval, Category.assoc]
  refine (key _ _ _ _ _ _).trans ?_
  refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·)
    (congrArg (· ≫ rightEval θ X) (id_tensorHom _ _)) (Category.id_comp _))
  simp [rowEval, LatticeConjectures.Skein.LabelledLanes.rowComparison]


end BordismPresentation.ModularFunctor

end
