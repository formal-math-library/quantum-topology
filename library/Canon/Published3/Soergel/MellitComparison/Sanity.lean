import Canon.Published3.Soergel.MellitComparison

/-!
# Tests for the comparison of Mellit's triply graded homology with the usual one

Both isomorphisms are described on the classes of cocycles. For the polynomial ring the second one
gives the ranks of the source. It needs the condition on the symmetric polynomials.
-/

namespace Published3.Soergel.MellitComparisonSanity

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The class of an element `x` of Mellit's Hochschild cohomology is represented by every cocycle of
the complex over the polynomial ring in no variables whose only value is `x`. -/
theorem mellitHomology_mk (a j b : ℤ)
    (x : LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl))
    (φ : (M.mellitComplex j).hochschildCocycle a 0 b)
    (hφ : (M.mellitComplex j).hochschildClass a 0 b φ ∈
      LinearMap.ker ((M.mellitComplex j).hochschildMap a 0 b (b + 1) rfl))
    (h : φ.1 ∅ = mellitLof M a j b x) :
    mellitHomology M a j b (Submodule.Quotient.mk x) =
      HHH.mk (M.mellitComplex j) a 0 b ⟨_, hφ⟩ := by
  refine congrArg (HHH.mk (M.mellitComplex j) a 0 b) (Subtype.ext (congrArg
    ((M.mellitComplex j).hochschildClass a 0 b) (Subtype.ext ?_)))
  rw [(M.mellitComplex j).eq_single_empty_of_mem_hochschildCocycle φ.2, h]
  rfl

/-- The class of an alternating map `φ` from `V` is sent to the class of the family whose value at
the set `{x_i}` is the value of `φ` at the class of `e_i`. -/
theorem mellitFirstVariables_mk
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) (a b : ℤ)
    (φ : M.mellitCocycle a 1 b)
    (hφ : (Submodule.Quotient.mk φ : M.mellitHochschildCohomology a 1 b) ∈
      LinearMap.ker (M.mellitHochschildMap a 1 b (b + 1) rfl)) :
    ∃ ψ : (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))).hochschildCocycle a 1 b,
      ∃ hψ, mellitFirstVariables M hM a 1 b
          (mellitHomology M a 1 b (Submodule.Quotient.mk ⟨_, hφ⟩)) =
        HHH.mk _ a 1 b ⟨hochschildClass _ a 1 b ψ, hψ⟩ ∧
          ∀ i, ψ.1 {i} = M.balancedPart.subtype (φ.1 1 fun _ =>
            Submodule.Quotient.mk (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)) := by
  refine ⟨⟨firstValues M φ.1, firstValues_mem_hochschildCocycle M φ.2⟩, ?_, ?_, fun i => ?_⟩
  · have h : ∀ x ∈ LinearMap.ker (M.mellitHochschildMap a 1 b (b + 1) rfl),
        firstValuesMap M a 1 b x ∈
          LinearMap.ker ((firstVariables M).hochschildMap a 1 b (b + 1) rfl) := fun x hx => by
      rw [LinearMap.mem_ker, hochschildMap_firstValuesMap, LinearMap.mem_ker.mp hx, map_zero]
    exact h _ hφ
  · exact congrArg (firstValuesHomology M hM a 1 b)
      ((mellitHomology M a 1 b).symm_apply_apply (Submodule.Quotient.mk ⟨_, hφ⟩))
  · refine congrArg M.balancedPart.subtype (congrArg (φ.1 1) (funext fun q => ?_))
    exact congrArg (firstVector k n) (Finset.orderEmbOfFin_singleton i q)

/-- For the polynomial ring the isomorphism gives the generators of `(1 - a)ⁿ⁻¹ R`: in Hochschild
degree `j` there are `n - 1` over `j` of them. -/
theorem finrank_mellitHHH_regular_generators [Nontrivial k] (j : ℕ) :
    Module.finrank k (mellitHHH (regular k n) (-(2 * j)) j 0) = (n - 1).choose j := by
  let N := (regular k n).restrictVariables (Fin.castLE (Nat.sub_le n 1))
  have h0 : ∀ d : ℤ, d = 0 → Module.Free k (N.piece d 0) ∧ Module.Finite k (N.piece d 0) ∧
      Module.finrank k (N.piece d 0) = 1 := by
    rintro _ rfl
    exact ⟨free_polyPiece k n 0, finite_polyPiece k n 0,
      (finrank_polyPiece k n 0).trans (Nat.multichoose_zero_right n)⟩
  obtain ⟨h1, h2, h3⟩ := h0 (-(2 * (j : ℤ)) + 2 * j) (neg_add_cancel _)
  rw [(mellitFirstVariables (regular k n) (fun _ _ => rfl) (-(2 * j)) j 0).finrank_eq,
    (HHH.equivOfSymmetric N (fun _ => rfl) rfl (-(2 * j)) j 0).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_finset_card_eq, h3,
    smul_eq_mul, mul_one]

/-- The polynomials in two variables over the polynomial ring in one variable, which acts by `x_0`
from the left and by `x_1` from the right. -/
noncomputable def twoActions : BimoduleComplex ℚ 1 :=
  (twistedRegular ℚ 2 (Equiv.swap 0 1)).restrictVariables fun _ => 0

/-- The condition on the symmetric polynomials is needed: without it there may be no nonzero element
on which they act in the same way from both sides, and Mellit's triply graded homology vanishes. -/
theorem isEmpty_equiv_twoActions :
    IsEmpty (mellitHHH twoActions 0 0 0 ≃ₗ[ℚ]
      HHH (twoActions.restrictVariables (Fin.castLE (Nat.sub_le 1 1))) 0 0 0) := by
  have h0 : ∀ m : MvPolynomial (Fin 2) ℚ, MvPolynomial.X 0 * m = MvPolynomial.X 1 * m → m = 0 :=
    fun m hm => (isRegular_X_sub_X (k := ℚ) (zero_ne_one (α := Fin 2))).left
      (by simp only [sub_mul, hm, sub_self, mul_zero])
  have h1 : ∀ m ∈ twoActions.balancedPart, m = 0 := by
    intro m hm
    have h := hm (MvPolynomial.X 0) fun e => by
      rw [MvPolynomial.rename_X, Subsingleton.elim (e 0) 0]
    simp only [lact, ract, polyAct_X] at h
    exact h0 m h
  have h2 : Subsingleton (mellitHHH twoActions 0 0 0) := by
    refine mellitHHH_subsingleton_of_cochain _ (eq_bot_iff.mpr fun φ _ => ?_)
    exact (Submodule.mem_bot ℚ).mpr (funext fun p => AlternatingMap.ext fun v =>
      Subtype.ext (h1 _ (φ p v).2))
  refine ⟨fun e => ?_⟩
  let e' := e.trans (HHH.equivOfSymmetric _ (fun i => i.elim0) rfl 0 0 0)
  let u : {I : Finset (Fin (1 - 1)) // (I.card : ℤ) = 0} → twoActions.piece (0 + 2 * 0) 0 :=
    fun _ => ⟨(1 : MvPolynomial (Fin 2) ℚ), one_mem_polyPiece ℚ 2⟩
  have h3 : e'.symm u = e'.symm 0 := Subsingleton.elim _ _
  have h4 := congrArg Subtype.val (congrFun (e'.symm.injective h3) ⟨∅, rfl⟩)
  exact one_ne_zero (α := MvPolynomial (Fin 2) ℚ) h4

end Published3.Soergel.MellitComparisonSanity
