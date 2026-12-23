/-
The outer slabs of the sheared picture.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabData
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.StarSlab

/-!
# The outer slabs

The three ribbons of a coupon at an end of the slab, cut at the nearest cut and moved by a shear
which makes them upright there, are data of a slab with one coupon.

## Main results

* `BordismPresentation.ModularFunctor.IsHalfData.isStarData_sheared`: the data.
* `BordismPresentation.ModularFunctor.IsHalfData.exists_bottomStar`,
  `BordismPresentation.ModularFunctor.IsHalfData.exists_topStar`: the two slabs.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open LatticeConjectures.Skein.LabelledLanes (rowComparison)
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞} {δ : ℝ}

variable {top : Bool} {a b : Fin 3 → ℝ} {γ ν : Fin 3 → ℝ → ℝ × ℝ × ℝ}
  {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {x : Fin 3 → ℝ}

/-- **The ribbons up to the nearest cut, sheared**, are data of a slab with one coupon: the
lowest for `top`, the highest otherwise. -/
theorem IsHalfData.isStarData_sheared (h : IsHalfData top a b γ ν κ x) {c : Fin 3 → ℝ}
    (hc : ∀ k, c k ∈ Icc (a k) (b k))
    (hT : ∀ k, (γ k (c k)).2.2 = arcParam (lowCut top) (highCut top) (!top))
    (hΦ : IsLineShear Φ δ) (hs : ∀ k, IsStraightenedAt Φ (γ k) (c k)) :
    IsStarData top (fun k => if top then a k else c k) (fun k => if top then c k else b k)
      (fun k => Φ ∘ γ k) (fun k s => fderiv ℝ Φ (γ k s) (ν k s)) (Φ ∘ κ) x
      (if top then 0 else 3 / 4) (if top then 1 / 8 else 1 / 4) := by
  have hΦc : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hd : Differentiable ℝ Φ := hΦc.differentiable (by simp)
  have hsub : ∀ k, ∀ s ∈ Icc (if top then a k else c k) (if top then c k else b k),
      s ∈ Icc (a k) (b k) := fun k s hs => by
    cases top
    · exact ⟨(hc k).1.trans hs.1, hs.2⟩
    · exact ⟨hs.1, hs.2.trans (hc k).2⟩
  have hγ : ∀ k, ∀ s ∈ Icc (a k) (b k), ContDiffAt ℝ ∞ (γ k) s ∧ ContDiffAt ℝ ∞ (ν k) s :=
    fun k s hs => by
      obtain ⟨U, hU, hsubU, h1, h2⟩ := h.smooth_ribbon k
      exact ⟨h1.contDiffAt (hU.mem_nhds (hsubU hs)), h2.contDiffAt (hU.mem_nhds (hsubU hs))⟩
  have hcut : ∀ k, (γ k (c k)).2.2 ∈ cutLevels := fun k => by
    rw [hT k]
    cases top <;> simp [cutLevels, arcParam, lowCut, highCut]
  have hend : ∀ k, γ k (if top then a k else b k) = κ (x k, level top) := fun k => by
    refine Eq.trans ?_ (h.attached k)
    cases top <;> simp [arcParam]
  have hne : ∀ k, (if top then a k else b k) ≠ c k := fun k e => by
    have h2 := (h.square_outside (x k, level top)
      ⟨Ioo_subset_Icc_self (h.mem k), level_mem_Icc top⟩).2
    rw [← hend k, e, hT k, sub_self, mul_zero] at h2
    exact lt_irrefl _ h2
  have hcd : ∀ q ∈ unitSquare, ∀ w, fderiv ℝ (⇑Φ ∘ κ) q w = fderiv ℝ Φ (κ q) (fderiv ℝ κ q w) :=
    fun q hq w => by
      rw [fderiv_comp q (hd _) ((h.smooth_square q hq).differentiableAt (by simp))]
      rfl
  refine ⟨by cases top <;> norm_num, fun k => ?_, fun k s hs => ?_, fun k s hs => ?_,
    fun q hq => hΦc.contDiffAt.comp q (h.smooth_square q hq), fun k s hs => ?_, fun k s hs => ?_,
    fun k s hs => ?_, fun k s hs => ?_, fun k k' s hs t ht e => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, h.strictMono, h.mem,
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · have := hne k
    cases top <;> simp only [Bool.false_eq_true, if_true, if_false] at this ⊢
    · exact (hc k).2.lt_of_ne' this
    · exact (hc k).1.lt_of_ne this
  · exact hΦc.contDiffAt.comp s (hγ k s (hsub k s hs)).1
  · exact ((hΦc.contDiff_fderiv_apply (by simp)).contDiffAt).comp s
      ((hγ k s (hsub k s hs)).1.prodMk (hγ k s (hsub k s hs)).2)
  · exact ((hΦ.coords _).1).trans (h.centred k s (hsub k s hs))
  · rw [fderiv_comp_deriv s (hd _) ((hγ k s (hsub k s hs)).1.differentiableAt (by simp)),
      (hΦ.fderiv_coords _ _).2]
    exact h.rises k s (hsub k s hs)
  · rw [(hΦ.fderiv_coords _ _).1]
    exact h.framed k s (hsub k s hs)
  · exact hΦ.mem_Ioo (by simp [dividingLines]) (by simp [dividingLines])
      (h.place k s (hsub k s hs))
  · have e' := Φ.injective e
    by_contra hkk
    rcases lt_or_gt_of_ne hkk with hlt | hlt
    · exact (h.order k k' hlt s (hsub k s hs) t (hsub k' t ht) (by rw [e'])).ne (by rw [e'])
    · exact (h.order k' k hlt t (hsub k' t ht) s (hsub k s hs) (by rw [e'])).ne (by rw [e'])
  · exact ((hΦ.coords _).1).trans (h.square_centred q hq)
  · simp only [Function.comp_apply, (hΦ.coords _).2]
    exact h.square_level q hq
  · rw [hcd q hq, (hΦ.fderiv_coords _ _).2]
    exact h.square_rises q hq
  · have hg := h.square_across q hq
    obtain ⟨e1, e3, -⟩ := fderiv_planeSquare hq
      ((h.smooth_square q hq).differentiableAt (by simp)) h.square_centred h.square_level
    have e : fderiv ℝ κ q (1, 0) =
        (fderiv ℝ κ q (1, 0)).2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
      ext <;> simp [e1, e3]
    rw [hcd q hq, e, map_smul]
    exact mul_pos hg (hΦ.fderiv_across_pos _)
  · refine ⟨hΦ.mem_Ioo (by simp [dividingLines]) (by simp [dividingLines]) (h.square_place q hq),
      ?_⟩
    simp only [Function.comp_apply, (hΦ.coords _).2]
    obtain ⟨⟨h0, h1⟩, h2⟩ := h.square_outside q hq
    cases top <;> simp only [outward, arcParam, lowCut, highCut, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_true, if_false] at h2 ⊢ <;> constructor <;> linarith
  · refine (congrArg Φ (?_ : γ k _ = κ (x k, level top)))
    refine Eq.trans ?_ (hend k)
    cases top <;> rfl
  · simp only [Function.comp_apply, (hΦ.coords _).2]
    cases top <;> simp [hT k, arcParam, lowCut, highCut, level]
  · have hfr : ∀ᶠ s in 𝓝[Icc (a k) (b k)] c k, HasFrontFraming (γ k) (ν k) s :=
      h.front k (c k) (hc k) (by rw [hT k]; cases top <;> simp [arcParam])
    have hdiff : ∀ᶠ s in 𝓝 (c k), DifferentiableAt ℝ (γ k) s := by
      obtain ⟨U, hU, hsubU, h1, -⟩ := h.smooth_ribbon k
      filter_upwards [hU.mem_nhds (hsubU (hc k))] with s hs'
      exact (h1.contDiffAt (hU.mem_nhds hs')).differentiableAt (by simp)
    have hup := (hs k).eventually_upright hdiff hfr
    have he : (if top then (if top then c k else b k) else (if top then a k else c k)) = c k := by
      cases top <;> rfl
    simp only [he]
    filter_upwards [hup.filter_mono (nhdsWithin_mono _ (hsub k))] with s hs'
    exact ⟨hs'.1.trans (by rw [Function.comp_apply, hΦ.level _ (hcut k)]), hs'.2.2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The lowest slab of the sheared picture.** -/
theorem IsHalfData.exists_bottomStar (h : IsHalfData true a b γ ν κ x) {c : Fin 3 → ℝ}
    (hc : ∀ k, c k ∈ Icc (a k) (b k)) (hT : ∀ k, (γ k (c k)).2.2 = 1 / 8)
    (hΦ : IsLineShear Φ δ) (hs : ∀ k, IsStraightenedAt Φ (γ k) (c k))
    (hθ : TensorCat.IsRibbon θ) (col : Fin 3 → C) {R : FreeMonoidalCategory (C × Bool)}
    (hR : RibbonDiagramB.endObjs R = List.ofFn col)
    (u : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj R) :
    ∃ (B : Boundary C) (hB : B.IsCentred)
      (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (D : Diagram Boundary.empty B),
      B.pts = range (fun k =>
        (((1 : ℝ) / 2, (γ k (c k)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true)) ∧
      D.figure.map (heightMap (cutHeight 0)) =
        (⨆ k, curveFigureOn (Icc (a k) (c k)) (Φ ∘ γ k)
          (fun s => fderiv ℝ Φ (γ k s) (ν k s)) 1 (col k)) ⊔
          (∅, {(unitSquare.domRestrict (Φ ∘ κ), Arrow.mk ((RibbonDiagramB.rowIso
            FreeMonoidalCategory.unit).hom ≫ u ≫ (RibbonDiagramB.rowIso R).inv))}) ∧
      D.presentedVal hθ Boundary.isCentred_empty hB =
        (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫ u ≫
          (rowComparison B R eB).inv := by
  have hT' : ∀ k, (γ k (c k)).2.2 = arcParam (lowCut true) (highCut true) (!true) := fun k => by
    simp [hT k, arcParam, lowCut]
  have hS := h.isStarData_sheared hc hT' hΦ hs
  simp only [if_true] at hS
  obtain ⟨B, hB, eB, D, hpts, hfig, hval⟩ := exists_starSlab_bottom hS hθ col hR u
  refine ⟨B, hB, eB, D, hpts.trans (congrArg range (funext fun k => ?_)), ?_, hval⟩
  · rw [Function.comp_apply, hΦ.level _ (by simp [cutLevels, hT k])]
  · rw [show cutHeight 0 = fun t : ℝ => 0 + 1 / 8 * t by funext t; simp [cutHeight]]
    exact hfig

/-- **The highest slab of the sheared picture.** -/
theorem IsHalfData.exists_topStar (h : IsHalfData false a b γ ν κ x) {c : Fin 3 → ℝ}
    (hc : ∀ k, c k ∈ Icc (a k) (b k)) (hT : ∀ k, (γ k (c k)).2.2 = 3 / 4)
    (hΦ : IsLineShear Φ δ) (hs : ∀ k, IsStraightenedAt Φ (γ k) (c k))
    (hθ : TensorCat.IsRibbon θ) (col : Fin 3 → C) {R : FreeMonoidalCategory (C × Bool)}
    (hR : RibbonDiagramB.endObjs R = List.ofFn col)
    (φ : RibbonDiagramB.obj R ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    ∃ (A : Boundary C) (hA : A.IsCentred)
      (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (D : Diagram A Boundary.empty),
      A.pts = range (fun k =>
        (((1 : ℝ) / 2, (γ k (c k)).2.1), ((1 : ℝ), (0 : ℝ)), col k, true)) ∧
      D.figure.map (heightMap (cutHeight 4)) =
        (⨆ k, curveFigureOn (Icc (c k) (b k)) (Φ ∘ γ k)
          (fun s => fderiv ℝ Φ (γ k s) (ν k s)) 1 (col k)) ⊔
          (∅, {(unitSquare.domRestrict (Φ ∘ κ), Arrow.mk ((RibbonDiagramB.rowIso R).hom ≫ φ ≫
            (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv))}) ∧
      D.presentedVal hθ hA Boundary.isCentred_empty = (rowComparison A R eA).hom ≫ φ ≫
        (rowComparison Boundary.empty .unit map_ptObj_empty).inv := by
  have hT' : ∀ k, (γ k (c k)).2.2 = arcParam (lowCut false) (highCut false) (!false) :=
    fun k => by simp [hT k, arcParam, highCut]
  have hS := h.isStarData_sheared hc hT' hΦ hs
  simp only [Bool.false_eq_true, if_false] at hS
  obtain ⟨A, hA, eA, D, hpts, hfig, hval⟩ := exists_starSlab_top hS hθ col hR φ
  refine ⟨A, hA, eA, D, hpts.trans (congrArg range (funext fun k => ?_)), ?_, hval⟩
  · rw [Function.comp_apply, hΦ.level _ (by simp [cutLevels, hT k])]
  · rw [show cutHeight 4 = fun t : ℝ => 3 / 4 + 1 / 4 * t by funext t; simp [cutHeight]]
    exact hfig

end BordismPresentation.ModularFunctor

end
