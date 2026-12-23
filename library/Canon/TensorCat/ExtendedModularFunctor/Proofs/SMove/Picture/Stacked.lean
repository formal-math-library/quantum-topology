/-
The five slabs of the picture of the S-move from the data of its ribbons.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentPieces
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Assembly
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Crossings
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.CupSlab
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.HalfSplit
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.HalfStar
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleSheared

/-!
# The stack from the data

Ribbons `L k` from the coupon of the first ball, `R k` to that of the second, satisfying the
conditions of the two halves, of the two pieces with a turn and of the middle, become after one
small shear a closed diagram with the value of the loop between the two coupons, whose figure is
theirs moved by the shear.

## Main results

* `BordismPresentation.ModularFunctor.exists_stack_of_data`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter TensorCat
open LatticeConjectures.Skein
open LatticeConjectures.Skein.LabelledLanes (rowComparison)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The ribbon over the parameters `I`, moved by `Φ`. -/
abbrev movedRibbon (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (X : C) (I : Set ℝ) :
    Figure C :=
  curveFigureOn I (Φ ∘ γ) (fun s => fderiv ℝ Φ (γ s) (ν s)) 1 X

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- The figures of five ribbons. -/
theorem iSup_five (F : Fin 5 → Figure C) : ⨆ i, F i = F 0 ⊔ F 1 ⊔ F 2 ⊔ F 3 ⊔ F 4 := by
  refine le_antisymm (iSup_le fun i => ?_)
    (sup_le (sup_le (sup_le (sup_le (le_iSup F 0) (le_iSup F 1)) (le_iSup F 2)) (le_iSup F 3))
      (le_iSup F 4))
  fin_cases i
  · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
  · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  · exact le_sup_of_le_left le_sup_right
  · exact le_sup_right

/-- The crossings of the middle with the lower cut. -/
def lowEnds (b : Fin 3 → ℝ) (cB : Fin 2 → ℝ) : Fin 5 → ℝ :=
  ![b 0, b 1, cB 0, cB 1, b 2]

/-- The crossings of the middle with the upper cut. -/
def highEnds (a : Fin 3 → ℝ) (cA : Fin 2 → ℝ) : Fin 5 → ℝ :=
  ![a 0, cA 0, a 1, a 2, cA 1]

variable {b a xu xφ : Fin 3 → ℝ} {cA cB : Fin 2 → ℝ} {L νL R νR : Fin 3 → ℝ → ℝ × ℝ × ℝ}
  {κu κf κφ κg : ℝ × ℝ → ℝ × ℝ × ℝ} {η : ℝ} {p : Fin 5 → ℝ → ℝ × ℝ} {w : Fin 5 → ℝ → ℝ}

/-- **The stack from the data of the ribbons.** -/
theorem exists_stack_of_data (hθ : TensorCat.IsRibbon θ) {V X X' Y Y' : C}
    (u : 𝟙_ C ⟶ V ⊗ X ⊗ X' ⊗ 𝟙_ C) (f : X' ⟶ Xᘁ) (g : Yᘁ ⟶ Y')
    (φ : V ⊗ Y ⊗ Y' ⊗ 𝟙_ C ⟶ 𝟙_ C)
    (hd : IsHalfData true (fun _ => 7 / 12) b L νL κu xu)
    (hu : IsHalfData false a (fun _ => 1 / 3) R νR κφ xφ)
    (hcap : IsArcPiece false cA ![25 / 12, 11 / 6] ![L 1, L 2] ![νL 1, νL 2] κf 2)
    (hcup : IsArcPiece true ![-(13 / 12), -(5 / 6)] cB ![R 1, R 2] ![νR 1, νR 2] κg (-1))
    (hm : IsMiddleData η p w) (hb₀ : b 0 ≤ 2) (hb₁ : b 1 ≤ cA 0) (hb₂ : b 2 ≤ cA 1)
    (ha₀ : -1 < a 0) (ha₁ : cB 0 ≤ a 1) (ha₂ : cB 1 ≤ a 2)
    (hdL : ∀ k, ∀ t ∈ Icc (7 / 12 : ℝ) (25 / 12), DifferentiableAt ℝ (L k) t)
    (hdR : ∀ k, ∀ t ∈ Icc (-(13 / 12) : ℝ) (1 / 3), DifferentiableAt ℝ (R k) t)
    (hlow : ∀ i, ∀ᶠ s in 𝓝 (lowEnds b cB i),
      (p i ((![L 0, L 1, R 1, R 2, L 2] : Fin 5 → ℝ → ℝ × ℝ × ℝ) i s).2.2).2 =
        ((![L 0, L 1, R 1, R 2, L 2] : Fin 5 → ℝ → ℝ × ℝ × ℝ) i s).2.1)
    (hhigh : ∀ i, ∀ᶠ s in 𝓝 (highEnds a cA i),
      (p i ((![R 0, L 1, R 1, R 2, L 2] : Fin 5 → ℝ → ℝ × ℝ × ℝ) i s).2.2).2 =
        ((![R 0, L 1, R 1, R 2, L 2] : Fin 5 → ℝ → ℝ × ℝ × ℝ) i s).2.1)
    (hmf : (⨆ i, curveFigureOn (Icc (1 / 4) (1 / 2)) (fun t => ((p i t).1, (p i t).2, t))
        (fun t => (1, w i t, 0)) 1 ((![V, X, Y, Y', X'] : Fin 5 → C) i)) =
      curveFigureOn (Icc (b 0) 2) (L 0) (νL 0) 1 V ⊔
        curveFigureOn (Ioc (-1) (a 0)) (R 0) (νR 0) 1 V ⊔
        curveFigureOn (Icc (b 1) (cA 0)) (L 1) (νL 1) 1 X ⊔
        curveFigureOn (Icc (cB 0) (a 1)) (R 1) (νR 1) 1 Y ⊔
        curveFigureOn (Icc (cB 1) (a 2)) (R 2) (νR 2) 1 Y' ⊔
        curveFigureOn (Icc (b 2) (cA 1)) (L 2) (νL 2) 1 X') :
    ∃ Φ : Diffeomorph (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ))
      (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ)) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞,
      (∀ q, (Φ q).2.2 = q.2.2) ∧
      (∀ q, 0 < det3 (fderiv ℝ Φ q (1, 0, 0)) (fderiv ℝ Φ q (0, 1, 0))
        (fderiv ℝ Φ q (0, 0, 1))) ∧
      ∃ G : Diagram (Boundary.empty : Boundary C) Boundary.empty,
        G.figure = movedRibbon Φ (L 0) (νL 0) V (Icc (7 / 12) 2) ⊔
            movedRibbon Φ (L 1) (νL 1) X (Icc (7 / 12) (25 / 12)) ⊔
            movedRibbon Φ (L 2) (νL 2) X' (Icc (7 / 12) (11 / 6)) ⊔
          (∅, {(unitSquare.domRestrict (Φ ∘ κu),
            Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫ u ≫
              (RibbonDiagramB.rowIso (wordRow [V, X, X'])).inv))}) ⊔
          (∅, {(unitSquare.domRestrict (Φ ∘ κf),
            Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (X', true))).hom ≫ f ≫
              (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (X, false))).inv))}) ⊔
        (movedRibbon Φ (R 0) (νR 0) V (Ioc (-1) (1 / 3)) ⊔
            movedRibbon Φ (R 1) (νR 1) Y (Icc (-(13 / 12)) (1 / 3)) ⊔
            movedRibbon Φ (R 2) (νR 2) Y' (Icc (-(5 / 6)) (1 / 3)) ⊔
          (∅, {(unitSquare.domRestrict (Φ ∘ κφ),
            Arrow.mk ((RibbonDiagramB.rowIso (wordRow [V, Y, Y'])).hom ≫ φ ≫
              (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv))}) ⊔
          (∅, {(unitSquare.domRestrict (Φ ∘ κg),
            Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (Y, false))).hom ≫ g ≫
              (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (Y', true))).inv))})) ∧
        G.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
          (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫
            (u ≫ V ◁ X ◁ (f ▷ 𝟙_ C) ≫ loopWord θ V X Y ≫ V ◁ Y ◁ (g ▷ 𝟙_ C) ≫ φ) ≫
            (rowComparison Boundary.empty .unit map_ptObj_empty).inv := by
  have hη := hm.margin
  have hflat : ∀ t ∈ ({1 / 4, 1 / 2} : Set ℝ), ∀ i, (p i t).1 = 1 / 2 := fun t ht i =>
    (hm.flat i t (by
      rcases ht with rfl | rfl
      · exact Or.inl ⟨by linarith [hη.1], by linarith [hη.1]⟩
      · exact Or.inr ⟨by linarith [hη.1], by linarith [hη.1]⟩)).1
  -- the values of the middle at the cuts
  have hfd := hd.face
  have hfu := hu.face
  have hfA := hcap.face
  have hfB := hcup.face
  simp only [arcParam, lowCut, highCut, if_true, if_false, Bool.false_eq_true, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hfd hfu hfA hfB
  have pl : ∀ i, (p i (1 / 4)).2 =
      (![(L 0 (b 0)).2.1, (L 1 (b 1)).2.1, (R 1 (cB 0)).2.1, (R 2 (cB 1)).2.1,
        (L 2 (b 2)).2.1] : Fin 5 → ℝ) i := fun i => by
    have h := (hlow i).self_of_nhds
    fin_cases i <;> simp [lowEnds, hfd, hfB] at h ⊢ <;> exact h
  have ph : ∀ i, (p i (1 / 2)).2 =
      (![(R 0 (a 0)).2.1, (L 1 (cA 0)).2.1, (R 1 (a 1)).2.1, (R 2 (a 2)).2.1,
        (L 2 (cA 1)).2.1] : Fin 5 → ℝ) i := fun i => by
    have h := (hhigh i).self_of_nhds
    fin_cases i <;> simp [highEnds, hfu, hfA] at h ⊢ <;> exact h
  have hlines : ∀ i, ∀ l ∈ ({1 / 4, 1 / 2} : Set ℝ), (p i l).2 ∉ dividingLines := by
    have hLo : ∀ k, (L k (b k)).2.2 ∈ Icc (lowCut true) (highCut true) := fun k => by
      rw [hfd k]; norm_num [lowCut, highCut]
    have hRo : ∀ k, (R k (a k)).2.2 ∈ Icc (lowCut false) (highCut false) := fun k => by
      rw [hfu k]; norm_num [lowCut, highCut]
    have hLI : ∀ k, b k ∈ Icc (7 / 12 : ℝ) (b k) := fun k => right_mem_Icc.2 (hd.interval k).le
    have hRI : ∀ k, a k ∈ Icc (a k) (1 / 3 : ℝ) := fun k => left_mem_Icc.2 (hu.interval k).le
    have l₁ := hd.left _ (hLI 1) (hLo 1)
    have l₂ := hd.right _ (hLI 2) (hLo 2)
    have r₁ := hu.left _ (hRI 1) (hRo 1)
    have r₂ := hu.right _ (hRI 2) (hRo 2)
    have l01 := hd.order 0 1 (by decide) _ (hLI 0) _ (hLI 1) (by rw [hfd, hfd])
    have r01 := hu.order 0 1 (by decide) _ (hRI 0) _ (hRI 1) (by rw [hfu, hfu])
    have qA := fun i => hcap.place i (cA i) (left_mem_Icc.2 (hcap.interval i).le)
    have qB := fun i => hcup.place i (cB i) (right_mem_Icc.2 (hcup.interval i).le)
    have qA0 := qA 0
    have qA1 := qA 1
    have qB0 := qB 0
    have qB1 := qB 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at qA0 qA1 qB0 qB1
    have hP := fun k => hd.place k _ (hLI k)
    have hQ := fun k => hu.place k _ (hRI k)
    rintro i l (rfl | rfl)
    · rw [pl]
      simp only [dividingLines, Finset.mem_insert, Finset.mem_singleton, not_or]
      fin_cases i <;> simp <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;>
        linarith [qB0.1, qB0.2, qB1.1, qB1.2, (hP 0).1, (hP 1).1, (hP 1).2, (hP 2).1, (hP 2).2,
          l₁, l₂, l01]
    · rw [ph]
      simp only [dividingLines, Finset.mem_insert, Finset.mem_singleton, not_or]
      fin_cases i <;> simp <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;>
        linarith [qA0.1, qA0.2, qA1.1, qA1.2, (hQ 0).1, (hQ 1).1, (hQ 1).2, (hQ 2).1, (hQ 2).2,
          r₁, r₂, r01]
  -- the crossings with the outer cuts and the shear
  obtain ⟨c, hc, hcl, hcy, hcm⟩ := hd.exists_crossing
  obtain ⟨e, he, hel, hey, hem⟩ := hu.exists_crossing
  simp only [arcParam, lowCut, highCut, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at hcl hel
  obtain ⟨δA, hδA, hshA⟩ := hcap.exists_shearBound
  obtain ⟨δB, hδB, hshB⟩ := hcup.exists_shearBound
  obtain ⟨Φ, hΦ, hsm, hsc, hse⟩ := exists_pictureShear hd hu hm hlines hc hcl hcy hcm he hel hey
    hem (show 0 < min η (min δA δB) from lt_min hη.1 (lt_min hδA hδB))
  have hml : ∀ i, IsStraightenedAt Φ (fun t => ((1 / 2 : ℝ), (p i t).2, t)) (1 / 4) :=
    fun i => hsm i _ (Or.inl rfl)
  have hmh : ∀ i, IsStraightenedAt Φ (fun t => ((1 / 2 : ℝ), (p i t).2, t)) (1 / 2) :=
    fun i => hsm i _ (Or.inr rfl)
  have hcont : ∀ (k : Fin 3) (t : ℝ),
      (t ∈ Icc (7 / 12 : ℝ) (25 / 12) → ContinuousAt (L k) t) ∧
        (t ∈ Icc (-(13 / 12) : ℝ) (1 / 3) → ContinuousAt (R k) t) := fun k t =>
    ⟨fun ht => (hdL k t ht).continuousAt, fun ht => (hdR k t ht).continuousAt⟩
  have hA0 := hcap.interval 0
  have hA1 := hcap.interval 1
  have hB0 := hcup.interval 0
  have hB1 := hcup.interval 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hA0 hA1 hB0 hB1
  have hbI : ∀ k, b k ∈ Icc (7 / 12 : ℝ) (25 / 12) := fun k => ⟨(hd.interval k).le, by
    fin_cases k <;> simp <;> linarith⟩
  have haI : ∀ k, a k ∈ Icc (-(13 / 12) : ℝ) (1 / 3) := fun k => ⟨by
    fin_cases k <;> simp <;> linarith, (hu.interval k).le⟩
  have hi0 : 7 / 12 < b 1 := hd.interval 1
  have hi1 : 7 / 12 < b 2 := hd.interval 2
  have hj0 : a 1 < 1 / 3 := hu.interval 1
  have hj1 : a 2 < 1 / 3 := hu.interval 2
  have sb : ∀ k, IsStraightenedAt Φ (L k) (b k) := fun k => by
    fin_cases k
    · exact (hml 0).of_graph ((hcont 0 _).1 (hbI 0)) (hfd 0) (hlow 0)
    · exact (hml 1).of_graph ((hcont 1 _).1 (hbI 1)) (hfd 1) (hlow 1)
    · exact (hml 4).of_graph ((hcont 2 _).1 (hbI 2)) (hfd 2) (hlow 4)
  have sa : ∀ k, IsStraightenedAt Φ (R k) (a k) := fun k => by
    fin_cases k
    · exact (hmh 0).of_graph ((hcont 0 _).2 (haI 0)) (hfu 0) (hhigh 0)
    · exact (hmh 2).of_graph ((hcont 1 _).2 (haI 1)) (hfu 1) (hhigh 2)
    · exact (hmh 3).of_graph ((hcont 2 _).2 (haI 2)) (hfu 2) (hhigh 3)
  have sA : ∀ i, IsStraightenedAt Φ ((![L 1, L 2] : Fin 2 → ℝ → ℝ × ℝ × ℝ) i) (cA i) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (hmh 1).of_graph ((hcont 1 _).1 ⟨by linarith, by linarith⟩) hfA.1 (hhigh 1)
    · exact (hmh 4).of_graph ((hcont 2 _).1 ⟨by linarith, by linarith⟩) hfA.2 (hhigh 4)
  have sB : ∀ i, IsStraightenedAt Φ ((![R 1, R 2] : Fin 2 → ℝ → ℝ × ℝ × ℝ) i) (cB i) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (hml 2).of_graph ((hcont 1 _).2 ⟨by linarith, by linarith⟩) hfB.1 (hlow 2)
    · exact (hml 3).of_graph ((hcont 2 _).2 ⟨by linarith, by linarith⟩) hfB.2 (hlow 3)
  -- the slabs
  obtain ⟨B₁, h₁, e₁, S₀, hp₁, f₀, v₀⟩ := hd.exists_bottomStar
    (fun k => Ioo_subset_Icc_self (hc k)) hcl hΦ hsc hθ ![V, X, X'] (R := wordRow [V, X, X'])
    rfl u
  obtain ⟨B₄, h₄, e₄, S₄, hp₄, f₄, v₄⟩ := hu.exists_topStar
    (fun k => Ioo_subset_Icc_self (he k)) hel hΦ hse hθ ![V, Y, Y'] (R := wordRow [V, Y, Y'])
    rfl φ
  obtain ⟨ηd, yd, μd, hηd, hyd, hμd, hpd, hfrd, hld, hhd, hendd, hvd, hfigd⟩ :=
    hd.exists_split (C := C) (fun k => Ioo_subset_Icc_self (hc k))
      (fun k => by simp [hcl, arcParam, lowCut]) hΦ hsc sb
  obtain ⟨ηu, yu, μu, hηu, hyu, hμu, hpu, hfru, hlu, hhu, hendu, hvu, hfigu⟩ :=
    hu.exists_split (C := C) (fun k => Ioo_subset_Icc_self (he k))
      (fun k => by simp [hel, arcParam, highCut]) hΦ hse sa
  simp only [arcParam, lowCut, highCut, Bool.not_true, if_true, if_false, Bool.false_eq_true]
    at hηd hyd hμd hpd hfrd hld hhd hendd hvd hfigd
  simp only [arcParam, lowCut, highCut, Bool.not_false, if_true, if_false, Bool.false_eq_true]
    at hηu hyu hμu hpu hfru hlu hhu hendu hvu hfigu
  obtain ⟨B₂, h₂, hp₂⟩ := exists_centredRow (C := C) (y := fun i => (p i (1 / 4)).2)
    (fun i => (hm.mem i _ ⟨le_rfl, by norm_num⟩).2)
    (hm.order_low _ ⟨by linarith [hη.1], by linarith [hη.1]⟩).injective ![V, X, Y, Y', X']
  obtain ⟨B₃, h₃, hp₃⟩ := exists_centredRow (C := C)
    (y := fun i => (p ((![0, 2, 1, 4, 3] : Fin 5 → Fin 5) i) (1 / 2)).2)
    (fun i => (hm.mem _ _ ⟨by norm_num, le_rfl⟩).2)
    (hm.order_high _ ⟨by linarith [hη.1], by linarith [hη.1]⟩).injective ![V, Y, X, X', Y']
  have e₂ : B₂.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') lowMiddle) := by
    rw [map_ptObj_of_range (hm.order_low _ ⟨by linarith [hη.1], by linarith [hη.1]⟩) hp₂]
    simp [lowMiddle]
    rfl
  have e₃ : B₃.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') highMiddle) := by
    rw [map_ptObj_of_range (hm.order_high _ ⟨by linarith [hη.1], by linarith [hη.1]⟩) hp₃]
    simp [highMiddle]
    rfl
  obtain ⟨S₂, v₂, f₂⟩ := hm.exists_shearedSlab hθ V X X' Y Y' hΦ (min_le_left _ _)
    (fun i l hl => hsm i l hl) h₂ h₃
    (hp₂.trans (congrArg range (funext fun i => by
      rw [← hflat _ (Or.inl rfl) i, Prod.mk.eta])))
    (hp₃.trans (by
      rw [← (show Function.Surjective (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) by decide).range_comp
        (fun i => (p i (1 / 2), ((1 : ℝ), (0 : ℝ)), (![V, X, Y, Y', X'] : Fin 5 → C) i, true))]
      refine congrArg range (funext fun i => ?_)
      refine Prod.ext (Prod.ext (hflat _ (Or.inr rfl) _).symm rfl) (Prod.ext rfl ?_)
      fin_cases i <;> rfl)) e₂ e₃
  obtain ⟨hSB, hbB, hfixB⟩ := hshB Φ _ ((min_le_right _ _).trans (min_le_right _ _)) hΦ sB
  obtain ⟨hSA, hbA, hfixA⟩ := hshA Φ _ ((min_le_right _ _).trans (min_le_left _ _)) hΦ sA
  obtain ⟨MB, hMB, eMB, KB, hMBp, hKB, hKBf⟩ := hcup.exists_cupPiece hθ hΦ hSB hbB g
  obtain ⟨MA, hMA, eMA, KA, hMAp, hKA, hKAf⟩ := hcap.exists_capPiece hθ hΦ hSA hbA f
  have hQg : unitSquare.domRestrict (⇑Φ ∘ κg) = unitSquare.domRestrict κg :=
    funext fun q => hfixB q.1 q.2
  have hQf : unitSquare.domRestrict (⇑Φ ∘ κf) = unitSquare.domRestrict κf :=
    funext fun q => hfixA q.1 q.2
  obtain ⟨S₁, v₁, f₁⟩ := exists_cupSlab hθ (g := g) hηd.1 hηd.2 yd μd hyd hμd hpd hfrd hld hhd
    hendd hMB hMBp eMB KB hKB h₁ h₂
    (hp₁.trans (congrArg range (funext fun i => by rw [(hvd i).1])))
    (hp₂.trans (congrArg range (funext fun i => by
      have := pl i
      fin_cases i <;> simp [-one_div, (hvd 0).2, (hvd 1).2, (hvd 2).2] at this ⊢ <;> rw [this]
          <;> ring)))
    e₁ e₂
  obtain ⟨S₃, v₃, f₃⟩ := exists_capSlab hθ (f := f) hηu.1 (hηu.2.trans (by norm_num)) yu μu hyu hμu
    hpu hfru hlu hhu hendu hMA hMAp eMA KA hKA h₃ h₄
    (hp₃.trans (congrArg range (funext fun i => by
      have := ph ((![0, 2, 1, 4, 3] : Fin 5 → Fin 5) i)
      fin_cases i <;> simp [-one_div, (hvu 0).2, (hvu 1).2, (hvu 2).2] at this ⊢ <;> rw [this]
          <;> ring)))
    (hp₄.trans (congrArg range (funext fun i => by rw [(hvu i).1]))) e₃ e₄
  have hLf : ∀ (k : Fin 3) (A : C) (I : Set ℝ), I ⊆ Icc (7 / 12 : ℝ) (25 / 12) →
      (curveFigureOn I (L k) (νL k) 1 A).map Φ = movedRibbon Φ (L k) (νL k) A I := fun k A I hI =>
    curveFigureOn_map_of_differentiableAt
      (fun s _ => Φ.contMDiff.contDiff.differentiable (by simp) _) (fun s hs => hdL k s (hI hs))
          _ _ _
  have hRf : ∀ (k : Fin 3) (A : C) (I : Set ℝ), I ⊆ Icc (-(13 / 12) : ℝ) (1 / 3) →
      (curveFigureOn I (R k) (νR k) 1 A).map Φ = movedRibbon Φ (R k) (νR k) A I := fun k A I hI =>
    curveFigureOn_map_of_differentiableAt
      (fun s _ => Φ.contMDiff.contDiff.differentiable (by simp) _) (fun s hs => hdR k s (hI hs))
          _ _ _
  refine ⟨Φ, fun q => (hΦ.coords q).2, hΦ.det, exists_stack_pieces hθ h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄
    S₀ S₁ S₂ S₃ S₄ v₀ v₁ v₂ v₃ v₄
    (L := fun k => movedRibbon Φ (L k) (νL k) ((![V, X, X'] : Fin 3 → C) k))
    (R := fun k => movedRibbon Φ (R k) (νR k) ((![V, Y, Y'] : Fin 3 → C) k))
    (fun _ _ _ => curveFigureOn_union ..) (fun _ _ _ => curveFigureOn_union ..)
    (c := c) (b := b) (a := a) (e := e) (cA := cA) (cB := cB)
    (fun k => ⟨(hc k).1.le, (hc k).2.le⟩) (fun k => ⟨(he k).1.le, (he k).2.le⟩)
    hb₀ hb₁ hA0.le hb₂ hA1.le ha₀ hB0.le ha₁ hB1.le ha₂ f₀ ?_ ?_ ?_ f₄⟩
  · rw [f₁, hKBf, hQg]
    congr 1
    · exact iSup_congr fun k => (hfigd k 1 _).symm
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine congrArg _ ?_
      simp only [RibbonDiagramB.rowIso]
      exact congrArg (fun m => ((∅, {(_, Arrow.mk m)}) : Figure C))
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [f₂, hmf]
    simp only [Figure.map_sup]
    rw [hLf 0 V _ (Icc_subset_Icc (hbI 0).1 (by norm_num)),
      hRf 0 V _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (haI 0).2)),
      hLf 1 X _ (Icc_subset_Icc (hbI 1).1 hA0.le),
      hRf 1 Y _ (Icc_subset_Icc hB0.le (haI 1).2),
      hRf 2 Y' _ (Icc_subset_Icc (by linarith) (haI 2).2),
      hLf 2 X' _ (Icc_subset_Icc (hbI 2).1 (by linarith))]
    rfl
  · rw [f₃, hKAf, hQf]
    congr 1
    · exact iSup_congr fun k => (hfigu k 1 _).symm
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine congrArg _ ?_
      simp only [RibbonDiagramB.rowIso]
      exact congrArg (fun m => ((∅, {(_, Arrow.mk m)}) : Figure C))
        ((Category.id_comp _).trans (Category.comp_id _)).symm

end BordismPresentation.ModularFunctor

end
