import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic.Widening.Agreement
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

noncomputable section

namespace QuantumGroup

open scoped TensorProduct

open FreeAlgebra GradedAlgebra

section Unique

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Kˣ)

/-- Uniqueness of Lusztig's form (Lusztig 1.2.3, as recalled by Khovanov–Lauda): a bilinear form
`B'` on `′f` with `(1, 1) = 1`, `(θ_i, θ_j) = δ_ij (1 - q^{β(i,i)})⁻¹`,
`(x, yy') = (r x, y ⊗ y')` and `(xx', y) = (x ⊗ x', r y)`, where `(x₁ ⊗ x₂, y₁ ⊗ y₂)` is
`(x₁, y₁)(x₂, y₂)`, equals `lusztigBilinForm β q`. It holds for every bilinear `β` and every
unit `q` (at `q^{β(i,i)} = 1` the constant `(1 - q^{β(i,i)})⁻¹` is the junk value `0`).
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_unique (B' : LinearMap.BilinForm K (FreeAlgebra K I))
    (h_one : B' 1 1 = 1)
    (h_ι : ∀ i j, B' (ι K i) (ι K j) = if i = j then
      (1 - ((q ^ β (Finsupp.single i 1) (Finsupp.single i 1) : Kˣ) : K))⁻¹ else 0)
    (h_mul_right : ∀ x y y', B' x (y * y') =
      LinearMap.BilinForm.tmul B' B' (lusztigComul β q x) (y ⊗ₜ y'))
    (h_mul_left : ∀ x x' y, B' (x * x') y =
      LinearMap.BilinForm.tmul B' B' (x ⊗ₜ x') (lusztigComul β q y)) :
    B' = lusztigBilinForm β q := by
  have hε : ∀ x, B' x 1 = algebraMapInv (R := K) (X := I) x := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, h_one, map_smul,
        map_one, smul_eq_mul]
    | grade1 i =>
      have h := h_mul_right (ι K i) 1 1
      rw [mul_one, lusztigComul_ι] at h
      simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.tensorDistrib_tmul,
        h_one, smul_eq_mul, one_mul, mul_one] at h
      simp only [algebraMapInv, lift_ι_apply, Pi.zero_apply]
      linear_combination -h
    | mul a b ha hb =>
      rw [h_mul_left, lusztigComul_one, LinearMap.BilinForm.tensorDistrib_tmul, ha, hb,
        map_mul, smul_eq_mul, mul_comm]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add]
  have hθ : ∀ i x, B' x (ι K i) =
      (1 - ((q ^ β (Finsupp.single i 1) (Finsupp.single i 1) : Kˣ) : K))⁻¹ * coeffGen i x := by
    intro i x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      have h := h_mul_left 1 1 (ι K i)
      rw [mul_one, lusztigComul_ι] at h
      simp only [map_add, LinearMap.BilinForm.tensorDistrib_tmul, h_one, smul_eq_mul,
        one_mul, mul_one] at h
      rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, map_smul,
        coeffGen_one, smul_eq_mul, smul_eq_mul]
      linear_combination -r * h
    | grade1 j =>
      rw [h_ι, coeffGen_ι]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    | mul a b ha hb =>
      rw [h_mul_left, lusztigComul_ι]
      simp only [map_add, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, ha, hb, hε,
        coeffGen_mul]
      ring
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, mul_add]
  have hρ : ∀ i x y, B' x (ι K i * y) =
      (1 - ((q ^ β (Finsupp.single i 1) (Finsupp.single i 1) : Kˣ) : K))⁻¹ •
        B' (TensorProduct.lid K (FreeAlgebra K I)
          ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q x))) y := by
    intro i x y
    rw [h_mul_right]
    induction lusztigComul β q x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.BilinForm.tensorDistrib_tmul, hθ, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, smul_add]
  have hε' : ∀ x, lusztigBilinForm β q x 1 = algebraMapInv (R := K) (X := I) x := by
    intro x
    simp [lusztigBilinForm]
  have key : ∀ y z, (∀ x, B' x z = lusztigBilinForm β q x z) →
      ∀ x, B' x (y * z) = lusztigBilinForm β q x (y * z) := by
    intro y
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      intro z hz x
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul, hz]
    | grade1 i =>
      intro z hz x
      rw [hρ, lusztigBilinForm_ι_mul, hz]
    | mul a b ha hb =>
      intro z hz x
      rw [mul_assoc, ha (b * z) (hb z hz)]
    | add a b ha hb =>
      intro z hz x
      rw [add_mul, map_add, map_add, ha z hz, hb z hz]
  ext x y
  have h := key y 1 (fun x => by rw [hε, hε']) x
  rwa [mul_one] at h

end Unique

section General

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I]
  (β : LinearMap.BilinForm ℤ (I →₀ ℤ)) (q : Kˣ)

/-- `ρ_i`, the `θ_i ⊗ –` component of Lusztig's `r`, as a linear map `′f → ′f`. -/
local notation "ρL[" i "]" => (LinearEquiv.toLinearMap (TensorProduct.lid K (FreeAlgebra K I)) ∘ₗ
  LinearMap.rTensor (FreeAlgebra K I) (coeffGen i) ∘ₗ lusztigComul β q)

omit [DecidableEq I] in
/-- Left induction on `′f`: a property that holds at `1`, passes from `y` to `θ_j y` and is closed
under sums and scalar multiples holds on all of `′f`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem freeAlgebra_induction_left {p : FreeAlgebra K I → Prop} (h1 : p 1)
    (hθ : ∀ j x, p x → p (ι K j * x)) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (r : K) x, p x → p (r • x)) (x : FreeAlgebra K I) : p x := by
  have key : ∀ y, p y → p (x * y) := by
    induction x using FreeAlgebra.induction with
    | grade0 r => intro y hy; rw [← Algebra.smul_def]; exact hsmul r y hy
    | grade1 j => intro y hy; exact hθ j y hy
    | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
    | add a b ha hb => intro y hy; rw [add_mul]; exact hadd _ _ (ha y hy) (hb y hy)
  simpa using key 1 h1

omit [DecidableEq I] in
/-- `θ_i` lies in the weight space `′f_i`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem ι_mem_weightSpace (i : I) : ι K i ∈ weightSpace K I (Finsupp.single i 1) :=
  Submodule.subset_span ⟨[i], by simp, by simp⟩

omit [DecidableEq I] in
/-- The constant term vanishes on `′f_ν` for `ν ≠ 0`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem algebraMapInv_eq_zero_of_mem_weightSpace {ν : I →₀ ℤ} {a : FreeAlgebra K I}
    (ha : a ∈ weightSpace K I ν) (hν : ν ≠ 0) : algebraMapInv (R := K) (X := I) a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rcases w with _ | ⟨j, u⟩
    · simp at hw; exact absurd hw.symm hν
    · simp [algebraMapInv]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- The coefficient of `θ_i` in `θ_j x` is `δ_ji` times the constant term of `x`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem coeffGen_ι_mul (i j : I) (x : FreeAlgebra K I) :
    coeffGen i (ι K j * x) = (if j = i then 1 else 0) * algebraMapInv (R := K) (X := I) x := by
  rw [coeffGen_mul, coeffGen_ι]
  simp [algebraMapInv]

/-- The coefficient of `θ_i` vanishes on `′f_ν` for `ν ≠ i`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem coeffGen_eq_zero_of_mem_weightSpace {i : I} {ν : I →₀ ℤ} {a : FreeAlgebra K I}
    (ha : a ∈ weightSpace K I ν) (hν : ν ≠ Finsupp.single i 1) : coeffGen i a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rcases w with _ | ⟨j, u⟩
    · simp [coeffGen_one]
    · rw [List.map_cons, List.prod_cons, coeffGen_ι_mul]
      rcases u with _ | ⟨k, u⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
        subst hw
        by_cases h : j = i
        · subst h; exact absurd rfl hν
        · simp [h]
      · simp [algebraMapInv]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- `r(θ_j x) = (θ_j ⊗ 1 + 1 ⊗ θ_j) r(x)` in the twisted product.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigComul_ι_mul (j : I) (x : FreeAlgebra K I) :
    lusztigComul β q (ι K j * x) =
      twistedMul β q (weightSpace K I) (weightSpace K I) (ι K j ⊗ₜ 1 + 1 ⊗ₜ ι K j)
        (lusztigComul β q x) := by
  rw [lusztigComul_mul, lusztigComul_ι]

/-- A functional `f` on the first factor, after left twisted multiplication by `r(θ_j)`: if
`f(θ_j a) = g(a)` and `f` sees the twist `q^{-j·ν}` on `′f_ν` as the scalar `c`, then
`(f ⊗ 1)(r(θ_j) t) = (g ⊗ 1) t + c θ_j (f ⊗ 1) t`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lid_rTensor_twistedMul_ι (j : I) (f g : FreeAlgebra K I →ₗ[K] K) (c : K)
    (hfg : ∀ a, f (ι K j * a) = g a)
    (hc : ∀ ν (a : FreeAlgebra K I), a ∈ weightSpace K I ν →
      ((q ^ (-β (Finsupp.single j 1) ν) : Kˣ) : K) * f a = c * f a)
    (t : FreeAlgebra K I ⊗[K] FreeAlgebra K I) :
    TensorProduct.lid K (FreeAlgebra K I) (f.rTensor (FreeAlgebra K I)
      (twistedMul β q (weightSpace K I) (weightSpace K I) (ι K j ⊗ₜ 1 + 1 ⊗ₜ ι K j) t)) =
      TensorProduct.lid K (FreeAlgebra K I) (g.rTensor (FreeAlgebra K I) t) +
        c • (ι K j * TensorProduct.lid K (FreeAlgebra K I) (f.rTensor (FreeAlgebra K I) t)) := by
  set T := twistedMul β q (weightSpace K I) (weightSpace K I) (ι K j ⊗ₜ[K] 1 + 1 ⊗ₜ[K] ι K j)
    with hT
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, smul_add]; abel
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn (weightSpace K I) with
    | zero => simp
    | add a a' ha ha' =>
      simp only [TensorProduct.add_tmul, map_add, ha, ha', mul_add, smul_add]; abel
    | homogeneous a =>
      rw [hT, map_add, LinearMap.add_apply,
        twistedMul_tmul_of_mem β q _ _
          (SetLike.GradedOne.one_mem : (1 : FreeAlgebra K I) ∈ weightSpace K I 0) a.2,
        twistedMul_tmul_of_mem β q _ _ (ι_mem_weightSpace j) a.2]
      simp only [map_zero, LinearMap.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul,
        one_mul, map_add, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hfg]
      rw [smul_smul, hc _ _ a.2, mul_smul_comm, ← smul_smul]

/-- The counit: `(ε ⊗ 1) r(x) = x`, `ε` the constant term.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lid_rTensor_algebraMapInv_lusztigComul (x : FreeAlgebra K I) :
    TensorProduct.lid K (FreeAlgebra K I)
      ((algebraMapInv (R := K) (X := I)).toLinearMap.rTensor (FreeAlgebra K I)
        (lusztigComul β q x)) = x := by
  induction x using freeAlgebra_induction_left with
  | h1 => simp [lusztigComul_one]
  | hθ j x ih =>
    rw [lusztigComul_ι_mul, lid_rTensor_twistedMul_ι β q j
      (algebraMapInv (R := K) (X := I)).toLinearMap 0 1 (fun a => by simp [algebraMapInv])
      (fun ν a ha => by
        by_cases hν : ν = 0
        · subst hν; simp
        · simp [algebraMapInv_eq_zero_of_mem_weightSpace ha hν]), ih]
    simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- `ρ_i(θ_j x) = δ_ji x + q^{-j·i} θ_j ρ_i(x)`: `ρ_i` is a twisted derivation.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigRho_ι_mul (i j : I) (x : FreeAlgebra K I) :
    TensorProduct.lid K (FreeAlgebra K I)
      ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q (ι K j * x))) =
      (if j = i then (1 : K) else 0) • x +
        ((q ^ (-β (Finsupp.single j 1) (Finsupp.single i 1)) : Kˣ) : K) •
          (ι K j * TensorProduct.lid K (FreeAlgebra K I)
            ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q x))) := by
  rw [lusztigComul_ι_mul, lid_rTensor_twistedMul_ι β q j (coeffGen i)
    ((if j = i then (1 : K) else 0) • (algebraMapInv (R := K) (X := I)).toLinearMap)
    ((q ^ (-β (Finsupp.single j 1) (Finsupp.single i 1)) : Kˣ) : K)
    (fun a => by rw [coeffGen_ι_mul]; split_ifs <;> simp)
    (fun ν a ha => by
      by_cases hν : ν = Finsupp.single i 1
      · subst hν; rfl
      · simp [coeffGen_eq_zero_of_mem_weightSpace ha hν])]
  rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
    lid_rTensor_algebraMapInv_lusztigComul]

/-- `ρ_i(1) = 0`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigRho_one (i : I) :
    TensorProduct.lid K (FreeAlgebra K I)
      ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q 1)) = 0 := by
  simp [lusztigComul_one, coeffGen_one]

/-- `ρ_i` lowers the weight by `i`: `ρ_i(′f_μ) ⊆ ′f_{μ - i}`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigRho_mem_weightSpace (i : I) {μ : I →₀ ℤ} {a : FreeAlgebra K I}
    (ha : a ∈ weightSpace K I μ) :
    TensorProduct.lid K (FreeAlgebra K I)
      ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q a)) ∈
        weightSpace K I (μ - Finsupp.single i 1) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp only [List.map_nil, List.prod_nil, lusztigRho_one]; exact Submodule.zero_mem _
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [lusztigRho_ι_mul]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · by_cases h : j = i
        · subst h
          simp only [↓reduceIte, one_smul, add_sub_cancel_left]
          exact Submodule.subset_span ⟨w, rfl, rfl⟩
        · simp [h]
      · rw [add_sub_assoc]
        exact SetLike.mul_mem_graded (ι_mem_weightSpace j) ih
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul, map_smul, map_smul]; exact Submodule.smul_mem _ r hx

/-- `(ρ_i ⊗ 1)(r(θ_j) t) = δ_ji t + q^{-j·i} r(θ_j) (ρ_i ⊗ 1) t` in the twisted product, for all
`t ∈ ′f ⊗ ′f`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem rTensor_lusztigRho_twistedMul (i j : I) (t : FreeAlgebra K I ⊗[K] FreeAlgebra K I) :
    (ρL[i]).rTensor (FreeAlgebra K I)
      (twistedMul β q (weightSpace K I) (weightSpace K I) (ι K j ⊗ₜ 1 + 1 ⊗ₜ ι K j) t) =
      (if j = i then (1 : K) else 0) • t +
        ((q ^ (-β (Finsupp.single j 1) (Finsupp.single i 1)) : Kˣ) : K) •
          twistedMul β q (weightSpace K I) (weightSpace K I) (ι K j ⊗ₜ 1 + 1 ⊗ₜ ι K j)
            ((ρL[i]).rTensor (FreeAlgebra K I) t) := by
  set T := twistedMul β q (weightSpace K I) (weightSpace K I) (ι K j ⊗ₜ[K] 1 + 1 ⊗ₜ[K] ι K j)
    with hT
  set P := (ρL[i]).rTensor (FreeAlgebra K I) with hP
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn (weightSpace K I) with
    | zero => simp
    | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, ha, ha', smul_add]; abel
    | @homogeneous ν a =>
      have ha := a.2
      have hρa := lusztigRho_mem_weightSpace β q i ha
      have hs : ((q ^ (-β (Finsupp.single j 1) ν) : Kˣ) : K) =
          ((q ^ (-β (Finsupp.single j 1) (Finsupp.single i 1)) : Kˣ) : K) *
            ((q ^ (-β (Finsupp.single j 1) (ν - Finsupp.single i 1)) : Kˣ) : K) := by
        rw [← Units.val_mul, ← zpow_add, map_sub]
        congr 2
        ring
      rw [hP, hT, LinearMap.rTensor_tmul, map_add, LinearMap.add_apply, map_add,
        LinearMap.add_apply,
        twistedMul_tmul_of_mem β q _ _
          (SetLike.GradedOne.one_mem : (1 : FreeAlgebra K I) ∈ weightSpace K I 0) ha,
        twistedMul_tmul_of_mem β q _ _ (ι_mem_weightSpace j) ha]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      rw [twistedMul_tmul_of_mem β q _ _
          (SetLike.GradedOne.one_mem : (1 : FreeAlgebra K I) ∈ weightSpace K I 0) hρa,
        twistedMul_tmul_of_mem β q _ _ (ι_mem_weightSpace j) hρa]
      simp only [map_zero, LinearMap.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul,
        one_mul, map_smul, LinearMap.rTensor_tmul, LinearMap.coe_comp,
        Function.comp_apply, LinearEquiv.coe_coe, lusztigRho_ι_mul, TensorProduct.add_tmul,
        ← TensorProduct.smul_tmul', smul_add, hs, mul_smul]
      abel

/-- `r(ρ_i x) = (ρ_i ⊗ 1) r(x)`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigComul_lusztigRho (i : I) (x : FreeAlgebra K I) :
    lusztigComul β q (TensorProduct.lid K (FreeAlgebra K I)
      ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q x))) =
      (ρL[i]).rTensor (FreeAlgebra K I) (lusztigComul β q x) := by
  induction x using freeAlgebra_induction_left with
  | h1 =>
    rw [lusztigRho_one, map_zero, lusztigComul_one, LinearMap.rTensor_tmul]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, lusztigComul_one,
      LinearMap.rTensor_tmul, coeffGen_one, map_zero, TensorProduct.zero_tmul]
  | hθ j x ih =>
    rw [lusztigRho_ι_mul, map_add, map_smul, map_smul, lusztigComul_ι_mul, ih,
      lusztigComul_ι_mul, rTensor_lusztigRho_twistedMul]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- `(x, 1) = ε(x)`, the constant term.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_one_right (x : FreeAlgebra K I) :
    lusztigBilinForm β q x 1 = algebraMapInv (R := K) (X := I) x := by
  simp [lusztigBilinForm]

/-- `(1, y) = ε(y)`, the constant term.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_one_left (y : FreeAlgebra K I) :
    lusztigBilinForm β q 1 y = algebraMapInv (R := K) (X := I) y := by
  induction y using freeAlgebra_induction_left with
  | h1 => simp [lusztigBilinForm_one_right]
  | hθ j y ih =>
    rw [lusztigBilinForm_ι_mul, lusztigRho_one]
    simp [algebraMapInv]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- Lusztig's rule `(x, yy') = (r(x), y ⊗ y')` for all `x`, `y`, `y'`, the form on `′f ⊗ ′f`
being `(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁)(x₂, y₂)`. No hypothesis on `β` or `q`. This is one of the
defining conditions of the form in the source.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_mul_right (x y y' : FreeAlgebra K I) :
    lusztigBilinForm β q x (y * y') =
      LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q)
        (lusztigComul β q x) (y ⊗ₜ y') := by
  induction y using freeAlgebra_induction_left generalizing x with
  | h1 =>
    have h : ∀ t, LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q) t
        (1 ⊗ₜ y') = lusztigBilinForm β q (TensorProduct.lid K (FreeAlgebra K I)
          ((algebraMapInv (R := K) (X := I)).toLinearMap.rTensor (FreeAlgebra K I) t)) y' := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.BilinForm.tensorDistrib_tmul, lusztigBilinForm_one_right,
          LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, map_smul,
          LinearMap.smul_apply, smul_eq_mul, mul_comm]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    rw [one_mul, h, lid_rTensor_algebraMapInv_lusztigComul]
  | hθ i y ih =>
    have h : ∀ t, LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q) t
        ((ι K i * y) ⊗ₜ y') =
          (1 - ((q ^ β (Finsupp.single i 1) (Finsupp.single i 1) : Kˣ) : K))⁻¹ •
            LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q)
              ((ρL[i]).rTensor (FreeAlgebra K I) t) (y ⊗ₜ y') := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.BilinForm.tensorDistrib_tmul, lusztigBilinForm_ι_mul,
          LinearMap.rTensor_tmul, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          smul_eq_mul]
        ring
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, smul_add]
    rw [mul_assoc, lusztigBilinForm_ι_mul, ih, lusztigComul_lusztigRho, h]
  | hadd y z hy hz =>
    simp only [add_mul, map_add, TensorProduct.add_tmul, hy, hz]
  | hsmul r y hy =>
    simp only [smul_mul_assoc, map_smul, ← TensorProduct.smul_tmul', hy]

/-- The adjunction `(θ_i x, y) = (1 - q^{i·i})⁻¹ (x, ρ_i y)` for symmetric `β`.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_ι_mul_left (hβ : β.IsSymm) (i : I) (x y : FreeAlgebra K I) :
    lusztigBilinForm β q (ι K i * x) y =
      (1 - ((q ^ β (Finsupp.single i 1) (Finsupp.single i 1) : Kˣ) : K))⁻¹ •
        lusztigBilinForm β q x (TensorProduct.lid K (FreeAlgebra K I)
          ((coeffGen i).rTensor (FreeAlgebra K I) (lusztigComul β q y))) := by
  induction y using freeAlgebra_induction_left generalizing x with
  | h1 =>
    rw [lusztigBilinForm_one_right, lusztigRho_one]
    simp [algebraMapInv]
  | hθ j y ih =>
    simp only [lusztigBilinForm_ι_mul, lusztigRho_ι_mul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, ih, smul_eq_mul]
    rw [hβ.eq (Finsupp.single i 1) (Finsupp.single j 1)]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
    · simp only [h, Ne.symm h, ↓reduceIte]; ring
  | hadd y z hy hz => simp only [map_add, hy, hz, smul_add]
  | hsmul r y hy => simp only [map_smul, hy, smul_eq_mul]; ring

/-- Lusztig's form is symmetric for symmetric `β`: `(x, y) = (y, x)`. No hypothesis on `q`.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_comm (hβ : β.IsSymm) (x y : FreeAlgebra K I) :
    lusztigBilinForm β q x y = lusztigBilinForm β q y x := by
  induction y using freeAlgebra_induction_left generalizing x with
  | h1 => rw [lusztigBilinForm_one_right, lusztigBilinForm_one_left]
  | hθ j y ih => rw [lusztigBilinForm_ι_mul, ih, ← lusztigBilinForm_ι_mul_left β q hβ]
  | hadd y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
  | hsmul r y hy => simp only [map_smul, LinearMap.smul_apply, hy]

/-- Lusztig's form is a symmetric bilinear form for symmetric `β`.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_isSymm (hβ : β.IsSymm) :
    LinearMap.BilinForm.IsSymm (lusztigBilinForm β q) :=
  ⟨lusztigBilinForm_comm β q hβ⟩

/-- The mirror rule `(xx', y) = (x ⊗ x', r(y))` for symmetric `β`, the form on `′f ⊗ ′f` being
`(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁)(x₂, y₂)`. This is one of the defining conditions of the form in
the source.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_mul_left (hβ : β.IsSymm) (x x' y : FreeAlgebra K I) :
    lusztigBilinForm β q (x * x') y =
      LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q)
        (x ⊗ₜ x') (lusztigComul β q y) := by
  have hs : ∀ s t : FreeAlgebra K I ⊗[K] FreeAlgebra K I,
      LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q) s t =
        LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q) t s := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul c d =>
        simp only [LinearMap.BilinForm.tensorDistrib_tmul, lusztigBilinForm_comm β q hβ a c,
          lusztigBilinForm_comm β q hβ b d]
  rw [lusztigBilinForm_comm β q hβ, lusztigBilinForm_mul_right, hs]

/-- For symmetric `β`, Lusztig's form satisfies all four defining conditions of the source:
`(1, 1) = 1`; `(θ_i, θ_j)` is `(1 - q^{β(i,i)})⁻¹` if `i = j` and `0` otherwise;
`(x, yy') = (r(x), y ⊗ y')`; and `(xx', y) = (x ⊗ x', r(y))`. The form on `′f ⊗ ′f` is
`(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁)(x₂, y₂)`. No hypothesis on `q`: at `q^{β(i,i)} = 1` the value
`(θ_i, θ_i)` is the junk value `0`.
See more: Khovanov–Lauda III, §2.1.1, unnumbered.
See more: Khovanov–Lauda I, §3.1, unnumbered.
Catalogue: qt-def-lusztig-s-bilinear-form-on-f. -/
theorem lusztigBilinForm_conditions (hβ : β.IsSymm) :
    lusztigBilinForm β q 1 1 = 1 ∧
    (∀ i j, lusztigBilinForm β q (ι K i) (ι K j) = if i = j then
      (1 - ((q ^ β (Finsupp.single i 1) (Finsupp.single i 1) : Kˣ) : K))⁻¹ else 0) ∧
    (∀ x y y', lusztigBilinForm β q x (y * y') =
      LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q)
        (lusztigComul β q x) (y ⊗ₜ y')) ∧
    (∀ x x' y, lusztigBilinForm β q (x * x') y =
      LinearMap.BilinForm.tmul (lusztigBilinForm β q) (lusztigBilinForm β q)
        (x ⊗ₜ x') (lusztigComul β q y)) := by
  refine ⟨by simp [lusztigBilinForm_one_right], fun i j => ?_,
    lusztigBilinForm_mul_right β q, lusztigBilinForm_mul_left β q hβ⟩
  have h1 := lusztigBilinForm_ι_mul β q j (ι K i) 1
  have h2 := lusztigRho_ι_mul β q j i 1
  rw [mul_one] at h1 h2
  rw [h1, h2, lusztigRho_one, mul_zero, smul_zero, add_zero, map_smul, LinearMap.smul_apply,
    lusztigBilinForm_one_right, map_one]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end General

end QuantumGroup
