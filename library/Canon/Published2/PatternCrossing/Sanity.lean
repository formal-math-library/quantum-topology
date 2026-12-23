import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Sanity
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.SignedHandle
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendCrossing.Sanity
import Canon.Lemmas.CoendAlgebra.Crossing
import Canon.Lemmas.Links2.PatternCrossing.Dual
import Canon.Published2.PatternCrossing

/-!
# Tests of the crossings of a gluing pattern
-/

namespace Published2.PatternCrossing.Sanity

open CategoryTheory MonoidalCategory GluingPatternSanity

section Braids

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The linked braid is `J₁₂⁻¹ J₂₁`: followed by `J₁₂ = id ⊗ σ ⊗ id` it is `J₂₁`, the crossing
`id ⊗ σ ⊗ id` followed by the two crossings `σ ⊗ σ`. -/
theorem linkedBraid_comp_tensorμ (W V : C) [HasRightDual W] [HasRightDual V] :
    (linkedBraid W V).hom ≫ tensorμ (Vᘁ) V (Wᘁ) W =
      tensorμ (Wᘁ) W (Vᘁ) V ≫ ((β_ (Wᘁ) (Vᘁ)).hom ⊗ₘ (β_ W V).hom) := by
  simp [linkedBraid, BraidedCategory.linkedBraid, tensorδ_tensorμ]

/-- The nested braid in steps: `W* ⊗ W` passes `V*` by the braiding, and then `V` comes back past
`W* ⊗ W` by the inverse of the braiding of `V` with `W* ⊗ W`. -/
theorem nestedBraid_comp (W V : C) [HasRightDual W] [HasRightDual V] :
    (nestedBraid W V).hom ≫ (α_ (Vᘁ) V (Wᘁ ⊗ W)).hom ≫ Vᘁ ◁ (β_ V (Wᘁ ⊗ W)).hom =
      (α_ (Wᘁ ⊗ W) (Vᘁ) V).inv ≫ (β_ (Wᘁ ⊗ W) (Vᘁ)).hom ▷ V ≫ (α_ (Vᘁ) (Wᘁ ⊗ W) V).hom := by
  simp [nestedBraid, BraidedCategory.nestedBraid, ← MonoidalCategory.whiskerLeft_comp]

/-- The braids are the diagrams of the crossings: on the image of `(W* ⊗ W) ⊗ (V* ⊗ V)` in `F ⊗ F`
the linked crossing is the linked braid and the nested crossing is the nested braid. -/
theorem ι_comp_crossing (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (W V : C) [HasRightDual W] [HasRightDual V] :
    (A.ι W ⊗ₘ A.ι V) ≫ A.linkedCrossing.hom = (linkedBraid W V).hom ≫ (A.ι V ⊗ₘ A.ι W) ∧
      (A.ι W ⊗ₘ A.ι V) ≫ A.nestedCrossing.hom = (nestedBraid W V).hom ≫ (A.ι V ⊗ₘ A.ι W) :=
  ⟨A.ι_linkedCrossing_hom V W, A.ι_nestedCrossing_hom V W⟩

end Braids

/-- In a symmetric category both braids are the symmetry. -/
theorem braids_eq_of_symmetric {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (W V : C) [HasRightDual W] [HasRightDual V] :
    (linkedBraid W V).hom = (β_ (Wᘁ ⊗ W) (Vᘁ ⊗ V)).hom ∧
      (nestedBraid W V).hom = (β_ (Wᘁ ⊗ W) (Vᘁ ⊗ V)).hom :=
  ⟨BraidedCategory.linkedBraid_hom_of_symmetric _ _ _ _,
    BraidedCategory.nestedBraid_hom_of_symmetric _ _ _ _⟩

section Line

open CategoryTheory.EnrichedSanity BraidLine

/-- In the braided line, where the braiding of `a` and `b` is labelled `a b`, the linked braid of
`w` and `v` is labelled `2 w v`, as the monodromy of `w` and `v` is. -/
theorem lab_linkedBraid (w v : ℤ) :
    lab (@linkedBraid _ _ _ _ ⟨w⟩ ⟨v⟩ (lineDual w) (lineDual v)).hom = 2 * w * v := by
  refine (CoendCrossingSanity.lab_linkedBraid _ _ _ _).trans ?_
  change w * -v + -w * -v + w * v - v * -w = _
  ring

/-- In the braided line the nested braid of `w` and `v` is labelled `0`, since the pair `w* ⊗ w` is
the unit object and crosses every strand trivially. -/
theorem lab_nestedBraid (w v : ℤ) :
    lab (@nestedBraid _ _ _ _ ⟨w⟩ ⟨v⟩ (lineDual w) (lineDual v)).hom = 0 := by
  refine (CoendCrossingSanity.lab_nestedBraid _ _ _ _).trans ?_
  change (-w + w) * -v - v * (-w + w) = _
  ring

end Line

section Crossing

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {n : ℕ} (P : GluingPattern n) {i j : Fin n} (h : i < j)

/-- The crossing of two positively linked, nested or unlinked handles is `L`, `N` or `U`. -/
theorem crossing_of_pos :
    (P.signedHandlePosition i j h = (.linked, 1) → crossing P A h = A.linkedCrossing.hom) ∧
      (P.signedHandlePosition i j h = (.nested, 1) → crossing P A h = A.nestedCrossing.hom) ∧
      (P.signedHandlePosition i j h = (.unlinked, 1) → crossing P A h = (β_ A.X A.X).hom) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    GluingPatternSanity.crossing_table P A.linkedCrossing A.nestedCrossing i j
  have hi := P.lt i
  have hj := P.lt j
  have hne : P.foot (.inr i) ≠ P.foot (.inl j) := by simp
  have hne' : P.foot (.inr i) ≠ P.foot (.inr j) := by simpa using h.ne
  simp only [GluingPattern.signedHandlePosition, GluingPattern.handlePosition, Prod.mk.injEq]
  by_cases hij : P.foot (.inl i) < P.foot (.inl j)
  · simp only [hij, if_true, and_true]
    refine ⟨fun e => h1 ?_, fun e => h3 ?_, fun e => h5 ?_⟩ <;> split_ifs at e <;>
      simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at * <;> omega
  · simp [hij]

/-- The crossing of two negatively linked, nested or unlinked handles is `L⁻¹`, `N⁻¹` or `U⁻¹`. -/
theorem crossing_of_neg :
    (P.signedHandlePosition i j h = (.linked, -1) → crossing P A h = A.linkedCrossing.inv) ∧
      (P.signedHandlePosition i j h = (.nested, -1) → crossing P A h = A.nestedCrossing.inv) ∧
      (P.signedHandlePosition i j h = (.unlinked, -1) → crossing P A h = (β_ A.X A.X).inv) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    GluingPatternSanity.crossing_table P A.linkedCrossing A.nestedCrossing i j
  have hi := P.lt i
  have hj := P.lt j
  have hne : P.foot (.inl i) ≠ P.foot (.inl j) := by simpa using h.ne
  have hne' : P.foot (.inr i) ≠ P.foot (.inr j) := by simpa using h.ne
  have hne'' : P.foot (.inr j) ≠ P.foot (.inl i) := by simp
  simp only [GluingPattern.signedHandlePosition, GluingPattern.handlePosition, Prod.mk.injEq]
  by_cases hij : P.foot (.inl i) < P.foot (.inl j)
  · simp [hij]
  · simp only [hij, if_false, and_true]
    refine ⟨fun e => h2 ?_, fun e => h4 ?_, fun e => h6 ?_⟩ <;> split_ifs at e <;>
      simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at * <;> omega

/-- The relation of the algebra `a_P`: an element of the `j`-th copy of `F` times one of the `i`-th
is the crossing of the two, followed by the product of the `i`-th copy by the `j`-th. -/
theorem incl_comp_mul :
    (tensorPowIncl A.one n j ⊗ₘ tensorPowIncl A.one n i) ≫
        P.algebraMul A =
      crossing P A h ≫
        (tensorPowIncl A.one n i ⊗ₘ tensorPowIncl A.one n j) ≫
          P.algebraMul A :=
  GluingPatternSanity.algebraMul_incl_cross P A i j h

/-- The two handles of the punctured torus cross by `L`. -/
theorem crossing_puncturedTorus :
    crossing GluingPattern.puncturedTorus A (Fin.zero_lt_one : (0 : Fin 2) < 1) =
      A.linkedCrossing.hom := rfl

end Crossing

end Published2.PatternCrossing.Sanity
