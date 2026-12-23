/-
The picture of the S-move as one diagram with the value of the loop.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegsRegular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleData
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Stacked

/-!
# The value of the picture

With the ribbons cut at their crossings of the levels `1/4` and `1/2`, the picture is the image of
a closed diagram under a sheared chart of the slab, and the value of the diagram is that of the
loop between the two coupons.

## Main results

* `BordismPresentation.ModularFunctor.exists_picture_of_pieces`: the picture from its two halves
  and two turns.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory RibbonGraphB TensorCat
open LatticeConjectures.Skein
open LatticeConjectures.Skein.LabelledLanes (rowComparison)
open DGGPR.Spanning (coneSlab)
open Metric (sphere)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The picture from its pieces**: if the ribbons next to the two coupons and the two turning
ribbons satisfy the conditions of the slabs, the picture is shown by one diagram of the slab with
the value of the loop. -/
theorem exists_picture_of_pieces (hθ : TensorCat.IsRibbon θ)
    {b a xu xφ : Fin 3 → ℝ} {cA cB : Fin 2 → ℝ}
    (hd : IsHalfData true (fun _ => 7 / 12) b (fun k => slabLeg k) (fun k => slabLegFraming k)
      firstPlaque xu)
    (hu : IsHalfData false a (fun _ => 1 / 3) (fun k => slabColeg k)
      (fun k => slabColegFraming k) lastPlaque xφ)
    (hcap : IsArcPiece false cA ![25 / 12, 11 / 6] ![slabLeg 1, slabLeg 2]
      ![slabLegFraming 1, slabLegFraming 2] capPlaque 2)
    (hcup : IsArcPiece true ![-(13 / 12), -(5 / 6)] cB ![slabColeg 1, slabColeg 2]
      ![slabColegFraming 1, slabColegFraming 2] cupPlaque (-1))
    (hA : ∀ i, 7 / 12 < cA i) (hB : ∀ i, cB i < 1 / 3)
    {V A A' U U' : C} {B B' : Boundary C} {Da : Diagram (Boundary.empty : Boundary C) B}
    {Db : Diagram B' (Boundary.empty : Boundary C)}
    (u : 𝟙_ C ⟶ tensorWord [V, A, A']) (f : A' ⟶ Aᘁ) (g : Uᘁ ⟶ U')
    (φ : tensorWord [V, U, U'] ⟶ 𝟙_ C)
    (hDa : Da.figure = (ballExpr
      (RibbonDiagramB.coupon FreeMonoidalCategory.unit (wordRow [V, A, A']) u)
      (RibbonDiagramB.id (wordRow [V, A, A']))).figure)
    (hDb : Db.figure =
      (RibbonDiagramB.coupon (wordRow [V, U, U']) FreeMonoidalCategory.unit φ).figure) :
    ∃ χ : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ χ coneSlab ∧ InjOn χ coneSlab ∧
      (∀ x ∈ coneSlab, (Manifold.Orientation.ofModel (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ))
        spaceOrientation).PreservesAt (Manifold.sphereOrientation 3) χ x) ∧
      ∃ H : Diagram (Boundary.empty : Boundary C) Boundary.empty,
        Figure.image (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) χ H.figure =
          hopfFigure holeMotion turnedMotion Da Db V
            ((RibbonDiagramB.coupon (.of (A', true)) (.of (A, false)) f).comp
              (RibbonDiagramB.id _))
            ((RibbonDiagramB.id _).comp
              (RibbonDiagramB.coupon (.of (U, false)) (.of (U', true)) g)) ∧
        ∃ (hA : (Boundary.empty : Boundary C).IsCentred)
          (e : (Boundary.empty : Boundary C).evalObj ≅ 𝟙_ C),
          H.presentedVal hθ hA hA = e.hom ≫
            (u ≫ V ◁ A ◁ (f ▷ 𝟙_ C) ≫ loopWord θ V A U ≫ V ◁ U ◁ (g ▷ 𝟙_ C) ≫ φ) ≫ e.inv := by
  -- the parameters of the cuts
  have hfd := hd.face
  have hfu := hu.face
  have hfA := hcap.face
  have hfB := hcup.face
  simp only [arcParam, lowCut, highCut, if_true, if_false, Bool.false_eq_true, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hfd hfu hfA hfB
  have hTd : ∀ (k : Fin 3), ∀ t ∈ Icc (7 / 12) (b k), (slabLeg k t).2.2 ≤ 1 / 4 := fun k t ht =>
    ((hd.strictMonoOn k).monotoneOn ht (right_mem_Icc.2 (hd.interval k).le) ht.2).trans_eq (hfd k)
  have hTu : ∀ (k : Fin 3), ∀ t ∈ Icc (a k) (1 / 3), 1 / 2 ≤ (slabColeg k t).2.2 := fun k t ht =>
    (hfu k).ge.trans ((hu.strictMonoOn k).monotoneOn (left_mem_Icc.2 (hu.interval k).le) ht ht.1)
  obtain ⟨s1, s2⟩ := straight_seam_level
  have hM : 1 / 4 < 5 / 8 * (crossingHeight + 1 / 4) ∧
      5 / 8 * (crossingHeight + 1 / 4) < 1 / 2 := by
    rw [crossingHeight]
    exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  have mA := hcap.turn_mem
  have mB := hcup.turn_mem
  have iA := hcap.interval 1
  have iB := hcup.interval 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo] at mA mB iA iB
  have hb₀ : b 0 < 2 := by
    by_contra! h
    linarith [show (slabLeg 0 2).2.2 ≤ 1 / 4 from hTd 0 2 ⟨by norm_num, h⟩, s1, hM.1]
  have ha₀ : -1 < a 0 := by
    by_contra! h
    linarith [show 1 / 2 ≤ (slabColeg 0 (-1)).2.2 from hTu 0 (-1) ⟨h, by norm_num⟩, s2, hM.2]
  have hb₁ : b 1 ≤ cA 0 := by
    by_contra! h
    linarith [show (slabLeg 1 (cA 0)).2.2 ≤ 1 / 4 from hTd 1 _ ⟨(hA 0).le, h.le⟩, hfA.1]
  have hb₂ : b 2 ≤ cA 1 := by
    by_contra! h
    linarith [show (slabLeg 2 (cA 1)).2.2 ≤ 1 / 4 from hTd 2 _ ⟨(hA 1).le, h.le⟩, hfA.2]
  have ha₁ : cB 0 ≤ a 1 := by
    by_contra! h
    linarith [show 1 / 2 ≤ (slabColeg 1 (cB 0)).2.2 from hTu 1 _ ⟨h.le, (hB 0).le⟩, hfB.1]
  have ha₂ : cB 1 ≤ a 2 := by
    by_contra! h
    linarith [show 1 / 2 ≤ (slabColeg 2 (cB 1)).2.2 from hTu 2 _ ⟨h.le, (hB 1).le⟩, hfB.2]
  have hb : ∀ k, 7 / 12 < b k := hd.interval
  have ha : ∀ k, a k < 1 / 3 := hu.interval
  have pb0 : b 0 ∈ Icc (7 / 12 : ℝ) 2 := ⟨(hb 0).le, hb₀.le⟩
  have pa0 : a 0 ∈ Ioc (-1 : ℝ) (1 / 3) := ⟨ha₀, (ha 0).le⟩
  have pb1 : b 1 ∈ Ico (7 / 12 : ℝ) 2 := ⟨(hb 1).le, hb₁.trans_lt mA.1⟩
  have pA0 : cA 0 ∈ Ico (7 / 12 : ℝ) 2 := ⟨(hA 0).le, mA.1⟩
  have pb2 : b 2 ∈ Ico (7 / 12 : ℝ) 2 := ⟨(hb 2).le, by linarith⟩
  have pA1 : cA 1 ∈ Ico (7 / 12 : ℝ) 2 := ⟨(hA 1).le, by linarith⟩
  have pB0 : cB 0 ∈ Ioc (-1 : ℝ) (1 / 3) := ⟨mB.2, (hB 0).le⟩
  have pa1 : a 1 ∈ Ioc (-1 : ℝ) (1 / 3) := ⟨mB.2.trans_le ha₁, (ha 1).le⟩
  have pB1 : cB 1 ∈ Ioc (-1 : ℝ) (1 / 3) := ⟨by linarith, (hB 1).le⟩
  have pa2 : a 2 ∈ Ioc (-1 : ℝ) (1 / 3) := ⟨by linarith, (ha 2).le⟩
  -- the middle and its links
  obtain ⟨η, w, hm, hfig⟩ := exists_middleData C (c := lowEnds b cB) (d := highEnds a cA)
    ⟨pb0, hfd 0⟩ ⟨pa0, hfu 0⟩ ⟨pb1, hfd 1⟩ ⟨pA0, hfA.1⟩ ⟨pB0, hfB.1⟩ ⟨pa1, hfu 1⟩
    ⟨pB1, hfB.2⟩ ⟨pa2, hfu 2⟩ ⟨pb2, hfd 2⟩ ⟨pA1, hfA.2⟩
  obtain ⟨z1, z2⟩ := middleGraph_link_zero pb0 (hfd 0) pa0 (hfu 0)
  have lk := fun {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ} (ht : t ∈ Ico (7 / 12 : ℝ) 2)
      (h : (slabLeg k t).2.2 = 1 / 4 ∨ (slabLeg k t).2.2 = 1 / 2) =>
    (middleGraph_link_slabLeg hk ht
      (by rcases h with h | h <;> rw [h] <;> norm_num)).mono fun _ h => congrArg Prod.snd h
  have lk' := fun {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) (1 / 3))
      (h : (slabColeg k t).2.2 = 1 / 4 ∨ (slabColeg k t).2.2 = 1 / 2) =>
    (middleGraph_link_slabColeg hk ht
      (by rcases h with h | h <;> rw [h] <;> norm_num)).mono fun _ h => congrArg Prod.snd h
  have hlow : ∀ i, ∀ᶠ s in 𝓝 (lowEnds b cB i), (middleGraph i
      ((![slabLeg 0, slabLeg 1, slabColeg 1, slabColeg 2, slabLeg 2] :
        Fin 5 → ℝ → ℝ × ℝ × ℝ) i s).2.2).2 =
      ((![slabLeg 0, slabLeg 1, slabColeg 1, slabColeg 2, slabLeg 2] :
        Fin 5 → ℝ → ℝ × ℝ × ℝ) i s).2.1 := fun i => by
    fin_cases i
    · exact z1.mono fun _ h => congrArg Prod.snd h
    · exact lk (k := 1) (Or.inl rfl) pb1 (Or.inl (hfd 1))
    · exact lk' (k := 1) (Or.inl rfl) pB0 (Or.inl hfB.1)
    · exact lk' (k := 2) (Or.inr rfl) pB1 (Or.inl hfB.2)
    · exact lk (k := 2) (Or.inr rfl) pb2 (Or.inl (hfd 2))
  have hhigh : ∀ i, ∀ᶠ s in 𝓝 (highEnds a cA i), (middleGraph i
      ((![slabColeg 0, slabLeg 1, slabColeg 1, slabColeg 2, slabLeg 2] :
        Fin 5 → ℝ → ℝ × ℝ × ℝ) i s).2.2).2 =
      ((![slabColeg 0, slabLeg 1, slabColeg 1, slabColeg 2, slabLeg 2] :
        Fin 5 → ℝ → ℝ × ℝ × ℝ) i s).2.1 := fun i => by
    fin_cases i
    · exact z2.mono fun _ h => congrArg Prod.snd h
    · exact lk (k := 1) (Or.inl rfl) pA0 (Or.inr hfA.1)
    · exact lk' (k := 1) (Or.inl rfl) pa1 (Or.inr (hfu 1))
    · exact lk' (k := 2) (Or.inr rfl) pa2 (Or.inr (hfu 2))
    · exact lk (k := 2) (Or.inr rfl) pA1 (Or.inr hfA.2)
  -- the stack
  obtain ⟨Φ, hT, hdet, G, hG, hval⟩ := exists_stack_of_data hθ u f g φ hd hu hcap hcup hm
    hb₀.le hb₁ hb₂ ha₀ ha₁ ha₂
    (fun k t ht => by
      obtain ⟨W, hW, hWs, hg, -⟩ := exists_isOpen_contDiffOn_slabLeg k.2
      exact (hg.contDiffAt (hW.mem_nhds (hWs ht))).differentiableAt (by simp))
    (fun k t ht => by
      obtain ⟨W, hW, hWs, hg, -⟩ := exists_isOpen_contDiffOn_slabColeg k.2
      exact (hg.contDiffAt (hW.mem_nhds (hWs ht))).differentiableAt (by simp))
    hlow hhigh ((iSup_five _).trans (congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·)
      (congrArg₂ (· ⊔ ·) (hfig 1 V).1.symm (hfig 1 A).2.1.symm) (hfig 1 U).2.2.1.symm)
      (hfig 1 U').2.2.2.1.symm) (hfig 1 A').2.2.2.2.symm))
  obtain ⟨h1, h2, h3⟩ := chart_comp_shear contMDiffOn_pictureChart injOn_pictureChart
    (fun p hp => preservesAt_pictureChart hp) Φ hT hdet
  refine ⟨_, h1, h2, h3, G, ?_, Boundary.isCentred_empty,
    rowComparison Boundary.empty .unit map_ptObj_empty, hval⟩
  rw [← image_pulledPicture_slabCoord Φ u hDa φ hDb f g, hG,
    pulledPicture_eq_curves Φ (fun k t ht => differentiableAt_slabCoord_hopfChart k t ht)
      (fun k t ht => differentiableAt_slabCoord_hopfCochart k t ht) u f φ g]
  rfl

end BordismPresentation.ModularFunctor

end
