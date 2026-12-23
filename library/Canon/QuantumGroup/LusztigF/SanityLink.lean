/-
Lusztig's form on the free algebra: the recursion and the twisted coproduct.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic.Widening.RadicalKernel

/-!
# Lusztig's form by its recursion and by the twisted coproduct

The library holds two constructions of Lusztig's form on the free algebra `'f` over `ℚ(q)`.
`QuantumGroup.LusztigFree.form C`, for a Cartan datum `C`, is given by the recursion
`(θ_i x, y) = (θ_i, θ_i) (x, _i r (y))`; `QuantumGroup.lusztigBilinForm β q`, for a bilinear form
`β` on `ℤ[I]` and a unit `q`, is given through the twisted coproduct `r`. When `β` takes the
values `i · j` of the datum on the basis and `q` is the indeterminate, the two forms are equal.

## Main results

* `QuantumGroup.LusztigFSanity.lusztigBilinForm_eq_form`: the two forms are equal.
* `QuantumGroup.LusztigFSanity.mem_lusztigRadical_iff_mem_formRadical`: so are their radicals.
-/

namespace QuantumGroup.LusztigFSanity

open FreeAlgebra

variable {I : Type*} (C : CartanDatum I) (β : LinearMap.BilinForm ℤ (I →₀ ℤ))

/-- A bilinear form on `ℤ[I]` with the values `i · j` of a Cartan datum on the basis is
symmetric. -/
theorem isSymm_of_pairing
    (hβ : ∀ i j, β (Finsupp.single i 1) (Finsupp.single j 1) = C.pairing i j) : β.IsSymm := by
  have hs : ∀ i j (a b : ℤ),
      β (Finsupp.single i a) (Finsupp.single j b) = a * b * C.pairing i j := by
    intro i j a b
    have ha : Finsupp.single i a = a • Finsupp.single i (1 : ℤ) := by simp
    have hb : Finsupp.single j b = b • Finsupp.single j (1 : ℤ) := by simp
    rw [ha, hb, map_smul, map_smul, LinearMap.smul_apply, hβ]
    simp only [smul_eq_mul]
    ring
  have hc : ∀ i j, C.pairing i j = C.pairing j i := fun i j => C.symm i j
  refine ⟨fun x y => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | single j b =>
      rw [hs, hs, hc i j]
      ring

variable [DecidableEq I]

/-- The coefficient of `θ_i ⊗ -` in the twisted coproduct is the skew derivation `_i r`. -/
theorem lid_rTensor_coeffGen_lusztigComul
    (hβ : ∀ i j, β (Finsupp.single i 1) (Finsupp.single j 1) = C.pairing i j) (i : I)
    (y : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        ((coeffGen i).rTensor (FreeAlgebra (RatFunc ℚ) I)
          (lusztigComul β (Units.mk0 RatFunc.X RatFunc.X_ne_zero) y)) =
      LusztigFree.der C i y := by
  induction y using freeAlgebra_induction_left with
  | h1 => rw [lusztigRho_one, LusztigFree.der_one]
  | hθ j y ih =>
    rw [lusztigRho_ι_mul, ih, LusztigFree.der_ι_mul, hβ,
      show C.pairing j i = C.pairing i j from C.symm j i]
    congr 1
    · split_ifs <;> simp
    · simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- The form built from the twisted coproduct, for a bilinear form with the values `i · j` of
the Cartan datum and for `q` the indeterminate, is the form given by the recursion. -/
theorem lusztigBilinForm_eq_form
    (hβ : ∀ i j, β (Finsupp.single i 1) (Finsupp.single j 1) = C.pairing i j)
    (x y : FreeAlgebra (RatFunc ℚ) I) :
    lusztigBilinForm β (Units.mk0 RatFunc.X RatFunc.X_ne_zero) x y = LusztigFree.form C x y := by
  have hsymm := isSymm_of_pairing C β hβ
  induction x using freeAlgebra_induction_left generalizing y with
  | h1 => rw [lusztigBilinForm_one_left, LusztigFree.form_one]
  | hθ j x ih =>
    rw [lusztigBilinForm_ι_mul_left β _ hsymm, ih, lid_rTensor_coeffGen_lusztigComul C β hβ,
      LusztigFree.form_ι_mul, hβ, smul_eq_mul]
    have h2 : C.pairing j j = 2 * (C.d j : ℤ) := by
      unfold CartanDatum.pairing
      rw [C.cartan_diag]
      ring
    congr 3
    rw [h2, Units.val_zpow_eq_zpow_val, mul_comm, zpow_mul, zpow_natCast, zpow_ofNat]
    rfl
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- The two forms have the same radical. -/
theorem mem_lusztigRadical_iff_mem_formRadical
    (hβ : ∀ i j, β (Finsupp.single i 1) (Finsupp.single j 1) = C.pairing i j)
    (x : FreeAlgebra (RatFunc ℚ) I) :
    x ∈ lusztigRadical β (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ↔
      x ∈ LusztigFree.formRadical C := by
  rw [mem_lusztigRadical_iff]
  exact forall_congr' fun y => by rw [lusztigBilinForm_eq_form C β hβ]

end QuantumGroup.LusztigFSanity
