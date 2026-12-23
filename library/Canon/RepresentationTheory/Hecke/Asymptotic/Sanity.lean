import Canon.RepresentationTheory.Hecke.Asymptotic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

noncomputable section

open LaurentPolynomial

namespace HeckeAsymptoticSanity

section Ring

variable {W H : Type*} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
  (A : Type*) [CommRing A]

/-- The coordinate of `t_z` in `t_x t_y` is `γ_{x,y,z⁻¹}`: `t_x t_y = Σ_z γ_{x,y,z⁻¹} t_z`. -/
theorem asymptoticBasis_mul_repr (x y z : W) :
    (c.asymptoticBasis A).repr (c.asymptoticBasis A x * c.asymptoticBasis A y) z =
      (c.lusztigGamma x y z⁻¹ : A) := by
  show c.asymptoticMul A (Finsupp.basisSingleOne x) (Finsupp.basisSingleOne y) z = _
  simp only [Module.Basis.asymptoticMul, Module.Basis.constr_basis,
    Module.Basis.asymptoticMulBasis, Finsupp.onFinset_apply]

/-- `t_x ∈ J_A^X` if and only if `x ∈ X` (for `A ≠ 0`). -/
theorem asymptoticBasis_mem_asymptoticSubmodule [Nontrivial A] (X : Set W) (x : W) :
    c.asymptoticBasis A x ∈ c.asymptoticSubmodule A X ↔ x ∈ X := by
  rw [Module.Basis.asymptoticSubmodule, Module.Basis.mem_span_image, Module.Basis.repr_self,
    Finsupp.support_single x one_ne_zero]
  simp only [Finset.coe_singleton, Set.singleton_subset_iff]

/-- `J_A^X` is, on the underlying `W →₀ A`, Mathlib's `Finsupp.supported A A X`. -/
theorem asymptoticSubmodule_eq_supported (X : Set W) :
    (c.asymptoticSubmodule A X : Set (c.AsymptoticRing A)) =
      (Finsupp.supported A A X : Set (W →₀ A)) := by
  rw [Finsupp.supported_eq_span_single, Module.Basis.asymptoticSubmodule]
  rfl

/-- The inclusion `J_A ⊂ J̃_A` is injective. -/
theorem asymptoticToFormalSum_injective : Function.Injective (c.asymptoticToFormalSum A) :=
  fun _ _ h ↦ Finsupp.ext fun w ↦ congrFun h w

/-- The transported action on `H`: the `b_z`-coordinate of `t_x ∗ b_w` is `γ_{x,w,z⁻¹}`. -/
theorem heckeAsymptoticAction_repr (b : Module.Basis W ℤ[T;T⁻¹] H) (x w z : W) :
    b.repr (c.heckeAsymptoticAction b (c.asymptoticBasis _ x) (b w)) z =
      (c.lusztigGamma x w z⁻¹ : ℤ[T;T⁻¹]) := by
  show b.repr (b.repr.symm ((c.asymptoticBasis ℤ[T;T⁻¹]).repr (c.asymptoticBasis ℤ[T;T⁻¹] x *
    (c.asymptoticBasis ℤ[T;T⁻¹]).repr.symm (b.repr (b w))))) z = _
  rw [LinearEquiv.apply_symm_apply, Module.Basis.repr_self, Module.Basis.repr_symm_single_one]
  exact asymptoticBasis_mul_repr c ℤ[T;T⁻¹] x w z

variable [DecidableEq W]

/-- The inclusion `J_A ⊂ J̃_A` sends `t_w` to the indicator function `δ_w`. -/
theorem asymptoticToFormalSum_basis (w : W) :
    c.asymptoticToFormalSum A (c.asymptoticBasis A w) = Pi.single w 1 :=
  Finsupp.single_eq_pi_single w (1 : A)

/-- The convolution of `δ_x` and `δ_y` is `z ↦ γ_{x,y,z⁻¹}`. -/
theorem asymptoticConvolution_single (x y z : W) :
    c.asymptoticConvolution A (Pi.single x 1) (Pi.single y 1) z = (c.lusztigGamma x y z⁻¹ : A) := by
  simp only [Module.Basis.asymptoticConvolution]
  rw [finsum_eq_single _ (x, y)]
  · simp only [Pi.single_eq_same, mul_one, one_mul]
  · rintro ⟨x', y'⟩ h
    by_cases hx : x' = x
    · have hy : y' ≠ y := fun hy ↦ h (by rw [hx, hy])
      simp only [Pi.single_apply, hy, if_false, mul_zero, zero_mul]
    · simp only [ne_eq, hx, not_false_eq_true, Pi.single_eq_of_ne, Pi.single_apply, mul_ite,
        mul_one, mul_zero, ite_self, zero_mul]

/-- On basis elements the convolution of formal sums restricts to the product of `J_A`. -/
theorem asymptoticConvolution_toFormalSum_basis (x y : W) :
    c.asymptoticConvolution A (c.asymptoticToFormalSum A (c.asymptoticBasis A x))
        (c.asymptoticToFormalSum A (c.asymptoticBasis A y)) =
      c.asymptoticToFormalSum A (c.asymptoticBasis A x * c.asymptoticBasis A y) := by
  funext z
  rw [asymptoticToFormalSum_basis, asymptoticToFormalSum_basis, asymptoticConvolution_single]
  exact (asymptoticBasis_mul_repr c A x y z).symm

end Ring

section GroupAlgebra

variable {W : Type*} [Group W] [DecidableEq W] (A : Type*) [CommRing A]

/-- For the standard basis of `ℤ[v, v⁻¹][W]`, `a = 0` and `γ_{x,y,z⁻¹} = δ_{xy,z}`. -/
private theorem groupAlgebra_lusztigGamma (x y z : W) :
    (MonoidAlgebra.basis W ℤ[T;T⁻¹]).lusztigGamma x y z⁻¹ = if x * y = z then 1 else 0 := by
  have h1 : (1 : ℤ[T;T⁻¹]).degree = 0 := by simpa using degree_T (R := ℤ) 0
  have hc : ∀ x y z : W, (MonoidAlgebra.basis W ℤ[T;T⁻¹]).structureConst x y z =
      if x * y = z then 1 else 0 := by
    intro x y z
    show (MonoidAlgebra.basis W ℤ[T;T⁻¹] x * MonoidAlgebra.basis W ℤ[T;T⁻¹] y).coeff z = _
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single,
      one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have ha : (MonoidAlgebra.basis W ℤ[T;T⁻¹]).lusztigA z = 0 := by
    have hs : {n : ℤ | ∀ x y : W,
        ((MonoidAlgebra.basis W ℤ[T;T⁻¹]).structureConst x y z).degree ≤ n} = Set.Ici 0 := by
      ext n
      simp only [hc, Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · intro h
        have h' := h z 1
        rw [if_pos (mul_one z), h1] at h'
        exact_mod_cast h'
      · intro hn x y
        split_ifs
        · rw [h1]; exact_mod_cast hn
        · rw [degree_zero]; exact bot_le
    rw [Module.Basis.lusztigA, hs, csInf_Ici]
  rw [Module.Basis.lusztigGamma, inv_inv, ha, hc]
  split_ifs
  · simp only [AddMonoidAlgebra.coeff_one_zero]
  · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- For the group-algebra basis of `ℤ[v, v⁻¹][W]`, `J_A` is the group algebra:
`t_x t_y = t_{xy}`. -/
theorem groupAlgebra_asymptoticBasis_mul (x y : W) :
    (MonoidAlgebra.basis W ℤ[T;T⁻¹]).asymptoticBasis A x *
        (MonoidAlgebra.basis W ℤ[T;T⁻¹]).asymptoticBasis A y =
      (MonoidAlgebra.basis W ℤ[T;T⁻¹]).asymptoticBasis A (x * y) := by
  apply ((MonoidAlgebra.basis W ℤ[T;T⁻¹]).asymptoticBasis A).repr.injective
  ext z
  rw [asymptoticBasis_mul_repr, Module.Basis.repr_self, groupAlgebra_lusztigGamma,
    Finsupp.single_apply]
  split_ifs <;> simp only [Int.cast_one, Int.cast_zero]

/-- For the group-algebra basis (`b = c`), `t_x ∗ e_w = e_{xw}`: the left regular action. -/
theorem groupAlgebra_heckeAsymptoticAction (x w : W) :
    (MonoidAlgebra.basis W ℤ[T;T⁻¹]).heckeAsymptoticAction (MonoidAlgebra.basis W ℤ[T;T⁻¹])
        ((MonoidAlgebra.basis W ℤ[T;T⁻¹]).asymptoticBasis _ x) (MonoidAlgebra.basis W ℤ[T;T⁻¹] w) =
      MonoidAlgebra.basis W ℤ[T;T⁻¹] (x * w) := by
  apply (MonoidAlgebra.basis W ℤ[T;T⁻¹]).repr.injective
  ext z
  rw [heckeAsymptoticAction_repr, Module.Basis.repr_self, groupAlgebra_lusztigGamma,
    Finsupp.single_apply]
  split_ifs <;> simp only [Int.cast_one, Int.cast_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply]

end GroupAlgebra

section Admissible

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H) (A : Type*) [CommRing A]

/-- A finitely supported function is both left and right admissible. -/
theorem isAdmissible_of_finite_support (f : W → A) (hf : (Function.support f).Finite) :
    cs.IsLeftAdmissible c f ∧ cs.IsRightAdmissible c f :=
  ⟨fun _ _ ↦ hf.subset Set.inter_subset_left, fun _ _ ↦ hf.subset Set.inter_subset_left⟩

/-- If every left cell is finite, every function `W → A` is left admissible. -/
theorem isLeftAdmissible_of_leftCells_finite (h : ∀ Γ ∈ cs.klLeftCells c, Γ.Finite) (f : W → A) :
    cs.IsLeftAdmissible c f :=
  fun Γ hΓ ↦ (h Γ hΓ).subset Set.inter_subset_right

/-- If every right cell is finite, every function `W → A` is right admissible. -/
theorem isRightAdmissible_of_rightCells_finite (h : ∀ Γ ∈ cs.klRightCells c, Γ.Finite)
    (f : W → A) : cs.IsRightAdmissible c f :=
  fun Γ hΓ ↦ (h Γ hΓ).subset Set.inter_subset_right

/-- If some left cell is infinite, the constant function `1` is not left admissible. -/
theorem not_isLeftAdmissible_one [Nontrivial A] {Γ : Set W} (hΓ : Γ ∈ cs.klLeftCells c)
    (hinf : Γ.Infinite) : ¬cs.IsLeftAdmissible c (fun _ : W ↦ (1 : A)) := by
  intro h
  have h' := h Γ hΓ
  rw [Function.support_const one_ne_zero, Set.univ_inter] at h'
  exact hinf h'

/-- `J_A ⊆ J̌A`: every finite formal sum is left and right admissible. -/
theorem asymptoticToFormalSum_mem_twoSidedAdmissible (j : c.AsymptoticRing A) :
    c.asymptoticToFormalSum A j ∈ cs.twoSidedAdmissible c A := by
  have hfin : (Function.support (c.asymptoticToFormalSum A j)).Finite :=
    Finsupp.hasFiniteSupport (show W →₀ A from j)
  rw [CoxeterSystem.twoSidedAdmissible, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · show cs.IsLeftAdmissible c _
    exact fun _ _ ↦ hfin.subset Set.inter_subset_left
  · show cs.IsRightAdmissible c _
    exact fun _ _ ↦ hfin.subset Set.inter_subset_left

/-- If every left cell is finite, `ˇJ_A` is all of `J̃_A`. -/
theorem leftAdmissible_eq_top (h : ∀ Γ ∈ cs.klLeftCells c, Γ.Finite) :
    cs.leftAdmissible c A = ⊤ :=
  eq_top_iff.2 fun f _ ↦ show cs.IsLeftAdmissible c f from fun Γ hΓ ↦
    (h Γ hΓ).subset Set.inter_subset_right

/-- If every left cell is finite, `J̌A = ˇJ_A ∩ J̌_A` is `J̌_A`. -/
theorem twoSidedAdmissible_eq_right (h : ∀ Γ ∈ cs.klLeftCells c, Γ.Finite) :
    cs.twoSidedAdmissible c A = cs.rightAdmissible c A := by
  rw [CoxeterSystem.twoSidedAdmissible, inf_eq_right]
  exact fun f _ ↦ show cs.IsLeftAdmissible c f from fun Γ hΓ ↦
    (h Γ hΓ).subset Set.inter_subset_right

end Admissible

end HeckeAsymptoticSanity
