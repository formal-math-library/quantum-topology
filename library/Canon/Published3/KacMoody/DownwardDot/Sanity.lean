import Canon.KacMoody.TwoCategory.Sanity
import Canon.Lemmas.Links3.KacMoody.DotMate
import Canon.Published3.KacMoody.DownwardDot

/-!
# Tests for the dot on a downward strand

* It is the mate of the dot on the upward strand, for both dualities between the two strands.
* Dots slide through cups and caps, so a circle with a dot on its downward side is a dotted bubble.
-/

namespace Published3.KacMoody.DownwardDotSanity

universe u v w w'

open CategoryTheory Bicategory PresentedBicategory _root_.KacMoody Links.DotMate

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k}

section Rouquier

variable {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The diagram: a cup, a dot on the strand `E_i` and a cap. -/
theorem downwardDot_eq_cell (i : I) (lam : X) :
    (downwardDot i lam : (Presented.F i lam : (mk (lam + α i) : PresentedBicategory k (act α)
        (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk lam) ⟶ Presented.F i lam) =
      cell _ _ (strandDot k α (lam + α i) (-1) i [] [])
        (by simpa [Presented.F] using strandDot_mem_cells (lam + α i) (-1) i [] []) := by
  simp only [downwardDot, Presented.unit_eq_cell, Presented.counit_eq_cell, Presented.dot_eq_cell,
    associator_inv_eq_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell,
    cell_whiskerRight, cell_comp_cell]
  refine cell_congr ?_
  simp [strandDot, gen, wordAct, act, Presented.F, mul_assoc]

/-- With Rouquier's relations `F_i` is right dual to `E_i`, and the dot on `F_i` is the mate of the
dot on `E_i`. -/
theorem conjugateEquiv_dot (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (lam : X) :
    conjugateEquiv (adjunction hR i lam) (adjunction hR i lam) (Presented.dot i lam) =
      (downwardDot i lam : (Presented.F i lam : (mk (lam + α i) : PresentedBicategory k (act α)
        (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk lam) ⟶ Presented.F i lam) :=
  conjugateEquiv_apply' _ _ _

/-- A dot slides through the cup `1 ⟶ F_i E_i` from one strand to the other. -/
theorem unit_comp_downwardDot (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I)
    (lam : X) :
    (Presented.unit i lam ≫ Presented.E i lam ◁ downwardDot i lam : 𝟙 (mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) =
      Presented.unit i lam ≫ Presented.dot i lam ▷ Presented.F i lam := by
  rw [← conjugateEquiv_dot hR]
  exact unit_comp_conjugateEquiv (adjunction hR i lam) _

end Rouquier

section KhovanovLauda

variable {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- A circle with a dot on its downward side is the counterclockwise bubble with one dot. -/
theorem unit_comp_downwardDot_comp_lcounit (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
    (i : I) (lam : X) :
    (Presented.unit i lam ≫ Presented.E i lam ◁ downwardDot i lam ≫ Presented.lcounit i lam :
      𝟙 (mk lam : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) R) ⟶ 𝟙 _) = (bubblePair i lam 1).2 := by
  rw [← conjugateEquiv_dot hR, ← unit_comp_mate_comp_lcounit hR, pow_one]

/-- With the relations of Khovanov and Lauda `E_i` is also right dual to `F_i`, and the mate of the
dot on `F_i` for this duality is the dot on `E_i`. -/
theorem exists_conjugateEquiv_downwardDot {h : I → X →+ ℤ} {c : X → I → kˣ}
    (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I) (lam : X) :
    ∃ adj : (Presented.F i lam : (mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ mk lam) ⊣ Presented.E i lam,
      conjugateEquiv adj adj (downwardDot i lam) = Presented.dot i lam := by
  refine ⟨⟨Presented.lunit i lam, Presented.lcounit i lam, Sanity.left_triangle' hR i lam,
    Sanity.right_triangle' hR i lam⟩, ?_⟩
  rw [← Equiv.eq_symm_apply, conjugateEquiv_symm_apply']
  refine Eq.trans ?_ ((Sanity.dot_cyclic hR i lam).trans ?_)
  · rw [downwardDot]
    bicategory
  · bicategory

end KhovanovLauda

end Published3.KacMoody.DownwardDotSanity
