/-
Tests for the surgery formula on link diagrams.
-/
import Canon.Lemmas.Links3.QuantumInvariant.SignedSemion
import Canon.Lemmas.Links3.Tangle.IsoColour
import Canon.Lemmas.Links3.Tangle.KnotValue
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Published3.QuantumInvariant.SurgeryFormula
import Canon.Published3.Tangle.Evaluation.Sanity
import Canon.Published3.Tangle.LinkingMatrix.Sanity
import Canon.Published3.Tangle.StandardDiagrams.Sanity
import Canon.ReshetikhinTuraev.Invariant

/-!
# Tests for the surgery formula

* The sum over the colourings is the same for isotopic diagrams, and it does not depend on the
  objects that represent the isomorphism classes.
* For the closure of a braid word the formula has the value that the library uses in its definition
  of the Reshetikhin–Turaev invariant of 3-manifolds.
* The sum is a Gauss sum for a circle with a curl, the sum of all numbers `dim V * dim W * s_{V,W}`
  for the Hopf link, and `(dim C) ^ n` for `n` nested circles.
* In a modular category the links that present the 3-sphere have the value `D⁻¹`: the empty link,
  the unknots with the framings `1` and `-1`, and the Hopf link.  The unknot with the framing `0`,
  which presents the product of a 2-sphere and a circle, has the value `1`.
-/

namespace Published3.SurgeryFormulaSanity

open CategoryTheory MonoidalCategory Limits SlicedTangle SlicedLinkingMatrixSanity TensorCat
open ReshetikhinTuraev

universe u v w

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-! ### Invariance -/

section Invariance

variable {ι K : Type*} [Fintype ι] [IsEmpty K] {bot top : K → List (TangleEnd ι)}

/-- The sum does not depend on the objects that represent the isomorphism classes. -/
theorem colouringSum_eq_of_iso (L : SlicedTangle bot top [] []) (r : TensorCat.SimpleClass C → C)
    (e : ∀ a, a.out ≅ r a) :
    colouringSum k θ L = ∑ᶠ col : ι → TensorCat.SimpleClass C,
      (∏ c, ribbonScalarDim k θ (r (col c))) *
        endScalar k (X := 𝟙_ C) (L.evaluation θ (fun c => r (col c)) isEmptyElim) := by
  refine finsum_congr fun col => ?_
  rw [IsoColour.evaluation_eq θ (fun c => e (col c)) L]
  simp only [ribbonScalarDim_eq_of_iso k θ (e _)]

/-- Isotopic link diagrams have the same sum. -/
theorem colouringSum_eq_of_isotopic (hθ : IsRibbon θ) (L L' : SlicedTangle bot top [] [])
    (h : ∀ F : ι → C, RibbonDiagramB.IsotopicB
      (EvaluationSanity.wordGraph F (bot := bot) (top := top) isEmptyElim L.1 L.2)
      (EvaluationSanity.wordGraph F (bot := bot) (top := top) isEmptyElim L'.1 L'.2)) :
    colouringSum k θ L = colouringSum k θ L' :=
  finsum_congr fun _ => congrArg (_ * endScalar k ·)
    (EvaluationSanity.evaluation_eq_of_isotopic _ _ θ hθ L L' (h _))

end Invariance

/-! ### Closed braids -/

section Braid

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The closure of a braid word whose letters are read from the last to the first. -/
abbrev closure :
    SlicedTangle (Empty.elim : Empty → List (TangleEnd (Component w))) Empty.elim [] [] :=
  closedBraidDiagram Empty.elim Empty.elim w.reverse (fun a => (Component.mk w a, true))
    (braidEnds_component_reverse w)

variable [Fintype (TensorCat.SimpleClass C)] [HasBiproduct fun a : TensorCat.SimpleClass C => a.out]

/-- For closed braids the sum over the colourings is the one of the library. -/
theorem colouringSum_closure (hθ : IsTwist θ) :
    colouringSum k θ (closure w) =
      braidClosureValue.kirbySum k θ (fun a : TensorCat.SimpleClass C => a.out) w := by
  rw [colouringSum, finsum_eq_sum_of_fintype, braidClosureValue.kirbySum]
  refine Finset.sum_congr rfl fun col _ => congrArg (_ * endScalar k ·) ?_
  have h := BraidValue.evaluation_closedBraidDiagram (fun c => (col c).out)
    (fun c => biproduct.ι (fun a : TensorCat.SimpleClass C => a.out) (col c)) θ
    (bot := (Empty.elim : Empty → _)) (top := Empty.elim) isEmptyElim hθ
    (fun c => biproduct.π (fun a : TensorCat.SimpleClass C => a.out) (col c))
    (fun c => biproduct.ι_π_self _ _) w.reverse (Component.mk w) (braidEnds_component_reverse w)
  rw [List.reverse_reverse] at h
  exact h

/-- **For closed braids the formula has the value that the library uses in its definition of the
Reshetikhin–Turaev invariant.** -/
theorem reshetikhinTuraevFormula_closure (hθ : IsPremodular k θ) (D : k) :
    reshetikhinTuraevFormula k θ D (closure w) = braidClosureValue k θ D w := by
  have hΔ : TensorCat.gaussSum k θ (-1) =
      braidClosureValue.gaussSumInv k θ fun a : TensorCat.SimpleClass C => a.out := by
    rw [hθ.gaussSum_eq, gaussSumAux, finsum_eq_sum_of_fintype, braidClosureValue.gaussSumInv]
    simp
  rw [reshetikhinTuraevFormula, linkingMatrix_closedBraidDiagram_reverse, hΔ,
    colouringSum_closure w hθ.2.1]
  rfl

end Braid

/-! ### Values -/

section Values

variable (h : IsPremodular k θ)
include h

/-- The value of `n` nested circles, and in particular of the empty link. -/
theorem colouringSum_circles (n : ℕ) :
    colouringSum k θ (rightClosure (SlicedTangle.id ((List.finRange n).map fun i => (i, true))) :
      SlicedTangle (K := Empty) Empty.elim Empty.elim [] []) = premodularDim k θ ^ n := by
  have := h.1
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [colouringSum, finsum_eq_sum_of_fintype, h.premodularDim_eq_sum, Finset.sum_pow',
    Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun col _ => ?_
  have e := KnotValue.endScalar_circles (bot := (Empty.elim : Empty → _)) (top := Empty.elim)
    (fun c => (col c).out) isEmptyElim h (List.finRange n)
  rw [← Fin.prod_univ_def] at e
  rw [Finset.prod_pow, sq]
  exact congrArg _ e

variable [IsAlgClosed k]

/-- The value of a circle with a curl is a Gauss sum. -/
theorem colouringSum_curledCircle (positive : Bool) :
    colouringSum k θ (curledCircle ((), true) positive :
      SlicedTangle (K := Empty) Empty.elim Empty.elim [] []) =
        TensorCat.gaussSum k θ (if positive then 1 else -1) := by
  rw [colouringSum, h.gaussSum_eq, gaussSumAux,
    ← finsum_comp_equiv (Equiv.funUnique Unit (TensorCat.SimpleClass C))]
  congr 1
  funext col
  have e := KnotValue.endScalar_curledCircle (bot := (Empty.elim : Empty → _)) (top := Empty.elim)
    (fun c => (col c).out) isEmptyElim h () positive
  refine (congrArg _ e).trans ?_
  rw [Fintype.prod_unique, mul_left_comm, ← sq]
  cases positive <;> rfl

omit [IsAlgClosed k] in
/-- The value of the Hopf link is the sum of the entries of the S-matrix, weighted by dimensions. -/
theorem colouringSum_hopfLink :
    colouringSum k θ (hopfLink (0, true) (1, true) true :
      SlicedTangle (I := Fin 2) (K := Empty) Empty.elim Empty.elim [] []) = hopfValue k θ := by
  rw [colouringSum, h.hopfValue_eq, hopfValueAux, ← finsum_comp_equiv (finTwoArrowEquiv _)]
  congr 1
  funext col
  refine (congrArg (_ * endScalar k ·) (StandardDiagramsSanity.evaluation_hopfLink
    θ (fun c => (col c).out) isEmptyElim h.2.1 0 1)).trans ?_
  rw [Fin.prod_univ_two]
  rfl

end Values

/-! ### The 3-sphere and connected sums of copies of the product of a 2-sphere and a circle -/

section Manifolds

/-- Nested circles have linking number and framing `0`. -/
theorem linkingMatrix_circles {I : Type*} [DecidableEq I] (s : List (TangleEnd I)) :
    (rightClosure (SlicedTangle.id s) :
      SlicedTangle (K := Empty) Empty.elim Empty.elim [] []).linkingMatrix = 0 := by
  ext i j
  exact sum_rightClosure (ElementaryTangle.linkingSign i j) (fun _ => rfl) (fun _ => rfl) _

/-- `n` nested circles present the connected sum of `n` copies of the product of a 2-sphere and a
circle.  For `n = 0` this is the 3-sphere. -/
theorem reshetikhinTuraevFormula_circles (h : IsPremodular k θ) {D : k} (hD : D ≠ 0)
    (hD' : D ^ 2 = premodularDim k θ) (n : ℕ) :
    reshetikhinTuraevFormula k θ D
      (rightClosure (SlicedTangle.id ((List.finRange n).map fun i => (i, true))) :
        SlicedTangle (K := Empty) Empty.elim Empty.elim [] []) = D ^ (n - 1 : ℤ) := by
  have hσ : ((0 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).signature = 0 := by
    rw [Matrix.map_zero _ Int.cast_zero, ← Matrix.diagonal_zero, Matrix.signature_diagonal]
    simp
  rw [reshetikhinTuraevFormula, linkingMatrix_circles, hσ, colouringSum_circles h, ← hD',
    Fintype.card_fin, ← pow_mul, ← zpow_natCast, zpow_zero, one_mul, ← zpow_add₀ hD]
  congr 1
  push_cast
  ring

variable [IsAlgClosed k] (h : IsModular k θ) {D : k} (hD : D ^ 2 = premodularDim k θ)
include h hD

theorem ne_zero_of_sq : D ≠ 0 := by
  classical
  obtain ⟨-, _, -⟩ := id h
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have h0 := (h.isUnit_premodularDim k).ne_zero
  rw [← hD] at h0
  exact fun hD => h0 (by rw [hD, sq, zero_mul])

/-- The unknots with the framings `1` and `-1` present the 3-sphere. -/
theorem reshetikhinTuraevFormula_curledCircle (positive : Bool) :
    reshetikhinTuraevFormula k θ D (curledCircle ((), true) positive :
      SlicedTangle (K := Empty) Empty.elim Empty.elim [] []) = D⁻¹ := by
  have hτ := h.gaussSum_mul_gaussSum k
  rw [← hD] at hτ
  have hD' := ne_zero_of_sq h hD
  have hτ' : TensorCat.gaussSum k θ (-1) ≠ 0 :=
    fun h0 => pow_ne_zero 2 hD' (by rw [← hτ, h0, mul_zero])
  rw [reshetikhinTuraevFormula, KnotValue.signature_curledCircle, colouringSum_curledCircle h.1,
    Fintype.card_unit]
  cases positive
  · change _ ^ (-1 : ℤ) * D ^ (-1 : ℤ) * TensorCat.gaussSum k θ (-1) = _
    rw [zpow_neg_one, zpow_neg_one, mul_right_comm, inv_mul_cancel₀ hτ', one_mul]
  · change _ ^ (1 : ℤ) * D ^ (-3 : ℤ) * TensorCat.gaussSum k θ 1 = _
    rw [zpow_one, mul_right_comm, mul_comm (TensorCat.gaussSum k θ (-1)), hτ, ← zpow_natCast,
      ← zpow_add₀ hD', ← zpow_neg_one]
    rfl

/-- The Hopf link presents the 3-sphere. -/
theorem reshetikhinTuraevFormula_hopfLink :
    reshetikhinTuraevFormula k θ D (hopfLink (0, true) (1, true) true :
      SlicedTangle (I := Fin 2) (K := Empty) Empty.elim Empty.elim [] []) = D⁻¹ := by
  have hσ : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map
      (Int.cast : ℤ → ℝ)).signature = 0 := by
    refine (congrArg Matrix.signature ?_).trans Matrix.signature_swap_two
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [reshetikhinTuraevFormula, linkingMatrix_hopfLink.1, hσ, colouringSum_hopfLink h.1,
    h.hopfValue_eq_premodularDim, ← hD, zpow_zero, one_mul, Fintype.card_fin, ← zpow_natCast,
    ← zpow_add₀ (ne_zero_of_sq h hD), ← zpow_neg_one]
  rfl

end Manifolds

/-! ### An example -/

section Semion

open DefectTQFT

/-- In the semion category in which the semion has the dimension `-1`, two circles have the value
`(1 + 1) ^ 2`. -/
theorem colouringSum_circles_semion :
    colouringSum ℂ signedTwist (rightClosure (SlicedTangle.id [(0, true), (1, true)]) :
      SlicedTangle (I := Fin 2) (K := Empty) Empty.elim Empty.elim [] []) = 4 :=
  (colouringSum_circles isModular_signedSemion.1 2).trans (by
    rw [SignedSemion.premodularDim_eq]; norm_num)

/-- In this category the unknots with the framings `1` and `-1` have the value `D⁻¹`. -/
theorem reshetikhinTuraevFormula_curledCircle_semion {D : ℂ} (hD : D ^ 2 = 2) (positive : Bool) :
    reshetikhinTuraevFormula ℂ signedTwist D (curledCircle ((), true) positive :
      SlicedTangle (K := Empty) Empty.elim Empty.elim [] []) = D⁻¹ :=
  reshetikhinTuraevFormula_curledCircle isModular_signedSemion
    (hD.trans SignedSemion.premodularDim_eq.symm) positive

end Semion

end Published3.SurgeryFormulaSanity
