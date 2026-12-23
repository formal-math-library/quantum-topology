/-
The pieces of the ribbons between the cuts put together.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Levels

/-!
# The pieces between the cuts

The figures of the five slabs contain the six ribbons cut at the four heights and the four
coupons.  Their stack shows the whole ribbons and has the value of the loop between the coupons.
Only the additivity of a ribbon's figure in the interval is used.

## Main results

* `BordismPresentation.ModularFunctor.Icc_union_three`, `Icc_union_four`: cut intervals.
* `BordismPresentation.ModularFunctor.exists_stack_pieces`: the stack and its figure.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set TensorCat
open LatticeConjectures.Skein.LabelledLanes (rowComparison labelRow)

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- An interval cut twice. -/
theorem Icc_union_three {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Icc a d = Icc a b ∪ Icc b c ∪ Icc c d := by
  rw [Icc_union_Icc_eq_Icc hab hbc, Icc_union_Icc_eq_Icc (hab.trans hbc) hcd]

/-- An interval cut three times. -/
theorem Icc_union_four {a b c d e : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) :
    Icc a e = Icc a b ∪ Icc b c ∪ Icc c d ∪ Icc d e := by
  rw [← Icc_union_three hab hbc hcd, Icc_union_Icc_eq_Icc (hab.trans (hbc.trans hcd)) hde]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The five slabs show the whole picture.**  `L k`, `R k` are the figures of the ribbons of
the first and of the second ball over sets of parameters; `c`, `b` cut the first at the two lower
cuts, `a`, `e` the second at the two upper ones, `cA` and `cB` cut the ribbons of the cap and of
the cup. -/
theorem exists_stack_pieces (hθ : TensorCat.IsRibbon θ) {V X X' Y Y' : C}
    {u : 𝟙_ C ⟶ V ⊗ X ⊗ X' ⊗ 𝟙_ C} {φ : V ⊗ Y ⊗ Y' ⊗ 𝟙_ C ⟶ 𝟙_ C} {f : X' ⟶ Xᘁ} {g : Yᘁ ⟶ Y'}
    {B₁ B₂ B₃ B₄ : Boundary C} (h₁ : B₁.IsCentred) (h₂ : B₂.IsCentred) (h₃ : B₃.IsCentred)
    (h₄ : B₄.IsCentred)
    (e₁ : B₁.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (tripleRow V X X'))
    (e₂ : B₂.pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (middlePoint V X Y Y' X') lowMiddle))
    (e₃ : B₃.pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (middlePoint V X Y Y' X') highMiddle))
    (e₄ : B₄.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (tripleRow V Y Y'))
    (S₀ : Diagram Boundary.empty B₁) (S₁ : Diagram B₁ B₂) (S₂ : Diagram B₂ B₃)
    (S₃ : Diagram B₃ B₄) (S₄ : Diagram B₄ Boundary.empty)
    (v₀ : S₀.presentedVal hθ Boundary.isCentred_empty h₁ =
      (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫ u ≫ (rowComparison _ _ e₁).inv)
    (v₁ : S₁.presentedVal hθ h₁ h₂ =
      (rowComparison _ _ e₁).hom ≫ cupLevel V X X' g ≫ (rowComparison _ _ e₂).inv)
    (v₂ : S₂.presentedVal hθ h₂ h₃ =
      (rowComparison _ _ e₂).hom ≫ crossingLevel V X X' Y Y' ≫ (rowComparison _ _ e₃).inv)
    (v₃ : S₃.presentedVal hθ h₃ h₄ =
      (rowComparison _ _ e₃).hom ≫ capLevel θ V Y Y' f ≫ (rowComparison _ _ e₄).inv)
    (v₄ : S₄.presentedVal hθ h₄ Boundary.isCentred_empty =
      (rowComparison _ _ e₄).hom ≫ φ ≫
        (rowComparison Boundary.empty .unit map_ptObj_empty).inv)
    {L R : Fin 3 → Set ℝ → Figure C} (hL : ∀ k I J, L k (I ∪ J) = L k I ⊔ L k J)
    (hR : ∀ k I J, R k (I ∪ J) = R k I ⊔ R k J) {c b a e : Fin 3 → ℝ} {cA cB : Fin 2 → ℝ}
    (hc : ∀ k, 7 / 12 ≤ c k ∧ c k ≤ b k) (he : ∀ k, a k ≤ e k ∧ e k ≤ 1 / 3)
    (hb₀ : b 0 ≤ 2) (hb₁ : b 1 ≤ cA 0) (hA₁ : cA 0 ≤ 25 / 12) (hb₂ : b 2 ≤ cA 1)
    (hA₂ : cA 1 ≤ 11 / 6) (ha₀ : -1 < a 0) (hB₁ : -(13 / 12) ≤ cB 0) (ha₁ : cB 0 ≤ a 1)
    (hB₂ : -(5 / 6) ≤ cB 1) (ha₂ : cB 1 ≤ a 2) {Pu Pf Pφ Pg : Figure C}
    (f₀ : S₀.figure.map (heightMap (cutHeight 0)) = (⨆ k, L k (Icc (7 / 12) (c k))) ⊔ Pu)
    (f₁ : S₁.figure.map (heightMap (cutHeight 1)) = (⨆ k, L k (Icc (c k) (b k))) ⊔
      (R 1 (Icc (-(13 / 12)) (cB 0)) ⊔ R 2 (Icc (-(5 / 6)) (cB 1)) ⊔ Pg))
    (f₂ : S₂.figure.map (heightMap (cutHeight 2)) =
      L 0 (Icc (b 0) 2) ⊔ R 0 (Ioc (-1) (a 0)) ⊔ L 1 (Icc (b 1) (cA 0)) ⊔
        R 1 (Icc (cB 0) (a 1)) ⊔ R 2 (Icc (cB 1) (a 2)) ⊔ L 2 (Icc (b 2) (cA 1)))
    (f₃ : S₃.figure.map (heightMap (cutHeight 3)) = (⨆ k, R k (Icc (a k) (e k))) ⊔
      (L 1 (Icc (cA 0) (25 / 12)) ⊔ L 2 (Icc (cA 1) (11 / 6)) ⊔ Pf))
    (f₄ : S₄.figure.map (heightMap (cutHeight 4)) = (⨆ k, R k (Icc (e k) (1 / 3))) ⊔ Pφ) :
    ∃ G : Diagram Boundary.empty Boundary.empty,
      G.figure = L 0 (Icc (7 / 12) 2) ⊔ L 1 (Icc (7 / 12) (25 / 12)) ⊔
          L 2 (Icc (7 / 12) (11 / 6)) ⊔ Pu ⊔ Pf ⊔
        (R 0 (Ioc (-1) (1 / 3)) ⊔ R 1 (Icc (-(13 / 12)) (1 / 3)) ⊔
          R 2 (Icc (-(5 / 6)) (1 / 3)) ⊔ Pφ ⊔ Pg) ∧
      G.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
        (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫
          (u ≫ V ◁ X ◁ (f ▷ 𝟙_ C) ≫ loopWord θ V X Y ≫ V ◁ Y ◁ (g ▷ 𝟙_ C) ≫ φ) ≫
          (rowComparison Boundary.empty .unit map_ptObj_empty).inv := by
  obtain ⟨G, hfig, hval⟩ := exists_stack_levels hθ h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ S₀ S₁ S₂ S₃ S₄ v₀ v₁
    v₂ v₃ v₄
  refine ⟨G, ?_, hval⟩
  have hsup : ∀ P : Fin 3 → Figure C, ⨆ k, P k = P 0 ⊔ P 1 ⊔ P 2 := fun P => by
    refine le_antisymm (iSup_le fun k => ?_) (sup_le (sup_le (le_iSup P 0) (le_iSup P 1))
      (le_iSup P 2))
    fin_cases k
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  rw [hfig, f₀, f₁, f₂, f₃, f₄, hsup, hsup, hsup, hsup,
    Icc_union_three (hc 0).1 (hc 0).2 hb₀, hL, hL,
    Icc_union_four (hc 1).1 (hc 1).2 hb₁ hA₁, hL, hL, hL,
    Icc_union_four (hc 2).1 (hc 2).2 hb₂ hA₂, hL, hL, hL,
    ← Ioc_union_Icc_eq_Ioc ha₀ ((he 0).1.trans (he 0).2),
    ← Icc_union_Icc_eq_Icc (he 0).1 (he 0).2, hR, hR,
    Icc_union_four hB₁ ha₁ (he 1).1 (he 1).2, hR, hR, hR,
    Icc_union_four hB₂ ha₂ (he 2).1 (he 2).2, hR, hR, hR]
  ac_rfl

end BordismPresentation.ModularFunctor

end
