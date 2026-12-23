import Canon.CategoryTheory.Presentable.DGCategory.Monadic
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Preadditive.SingleObj

noncomputable section

open CategoryTheory DGCategory

namespace RT.Witnesses.CategoryTheory.Presentable.DGCategory.Monadic

/-- `ℚ`-linear structure on a one-object category of a `ℚ`-algebra. -/
instance singleObjLinear {R : Type} [Ring R] [Algebra ℚ R] : Linear ℚ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℚ R)
  smul_comp _ _ _ r f g := mul_smul_comm r g f
  comp_smul _ _ _ f r g := smul_mul_assoc r g f

/-- The ring `ℚ[ℕ]` of polynomials in `x`, graded by degree. -/
abbrev Pol := AddMonoidAlgebra ℚ ℕ

/-- The differential `d(xⁿ) = xⁿ⁺¹` for `n` odd, `0` for `n` even (so `dx = x²`). -/
def kd : Pol →ₗ[ℚ] Pol :=
  Finsupp.linearCombination ℚ (fun n : ℕ => if Odd n then AddMonoidAlgebra.single (n + 1) (1 : ℚ)
    else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- `kd` on monomials. -/
theorem kd_single (n : ℕ) (c : ℚ) :
    kd (AddMonoidAlgebra.single n c) = if Odd n then AddMonoidAlgebra.single (n + 1) c else 0 := by
  split_ifs with h <;>
    simp [kd, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single, h]

/-- A homogeneous polynomial of degree `i` is a monomial. -/
theorem mem_grade_single {i : ℕ} {f : Pol} (hf : f ∈ AddMonoidAlgebra.grade ℚ i) :
    ∃ c : ℚ, f = AddMonoidAlgebra.single i c := by
  obtain ⟨c, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' (R := ℚ) (m := i) (a := f)).1 hf
  exact ⟨c, rfl⟩

/-- The graded Leibniz rule for `kd`. -/
theorem kd_mul {i : ℕ} (f : Pol) {g : Pol} (hg : g ∈ AddMonoidAlgebra.grade ℚ i) :
    kd (g * f) = kd g * f + (-1 : ℚ) ^ i • (g * kd f) := by
  obtain ⟨c, rfl⟩ := mem_grade_single hg
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_add]; abel
  | single j e =>
    have e1 : i + 1 + j = i + j + 1 := by omega
    have e2 : i + (j + 1) = i + j + 1 := by omega
    rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj | hj <;>
      simp [AddMonoidAlgebra.single_mul_single, kd_single, e1, e2, Nat.odd_add, hi, hj,
        Nat.not_odd_iff_even.2, Odd.neg_one_pow]

/-- The dga `ℚ[x]`, `|x| = 1`, `dx = x²`, as a one-object d.g.c. -/
instance koszulDG : DGCategory ℚ (SingleObj Pol) where
  homDeg _ _ i := AddMonoidAlgebra.grade ℚ i
  isInternal _ _ := AddMonoidAlgebra.grade.isInternal
  id_mem _ := by
    change AddMonoidAlgebra.single 0 (1 : ℚ) ∈ _
    exact AddMonoidAlgebra.single_mem_grade _ _
  comp_mem := by
    intro X Y Z i j f g hf hg
    obtain ⟨c, rfl⟩ := mem_grade_single hf
    obtain ⟨e, rfl⟩ := mem_grade_single hg
    change AddMonoidAlgebra.single j e * AddMonoidAlgebra.single i c ∈ AddMonoidAlgebra.grade ℚ _
    rw [AddMonoidAlgebra.single_mul_single, add_comm]
    exact AddMonoidAlgebra.single_mem_grade _ _
  d _ _ := kd
  d_mem := by
    intro X Y i f hf
    obtain ⟨c, rfl⟩ := mem_grade_single hf
    change kd _ ∈ _
    rw [kd_single]; split_ifs
    · exact AddMonoidAlgebra.single_mem_grade _ _
    · exact Submodule.zero_mem _
  d_d f := by
    change kd (kd f) = 0
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
    | single n c =>
      rw [kd_single]; split_ifs with h
      · rw [kd_single, if_neg (by simpa [Nat.odd_add_one] using h)]
      · simp
  d_id _ := by
    change kd (AddMonoidAlgebra.single 0 1) = 0
    simp [kd_single]
  d_comp f _ hg := kd_mul f hg

/-- In `ℚ[x]`, `d x = x²` (the differential is not zero). -/
theorem koszul_d_x : d (SingleObj.star Pol) (SingleObj.star Pol)
    (AddMonoidAlgebra.single 1 (1 : ℚ) : Pol) = AddMonoidAlgebra.single 2 1 := by
  change kd _ = _
  simp [kd_single]

/-- `E⁰` of the Koszul dga `ℚ[x]`, `|x| = 1`, `dx = x²` (Simpson, *Higgs bundles and local
systems*, §3: `E⁰ ℰ'` of a d.g.c. `ℰ'`): its object, the unique object of the d.g.c. `ℚ[x]`. -/
def koszulE0 : CategoryTheory.DGCategory.E0 (SingleObj Pol) := ⟨SingleObj.star Pol⟩

/-- Every `kd y` has constant coefficient `0`. -/
theorem kd_coeff_zero (y : Pol) : (kd y).coeff 0 = 0 := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single n c =>
    rw [kd_single]; split_ifs <;> simp [AddMonoidAlgebra.coeff_single]

/-- Test (model): `E⁰ ℚ[x]` is not the zero category: the identity class `[1] ∈ Ext⁰` is
non-zero, since `1` is not a boundary (`d` lands in `x ℚ[x]`). -/
theorem koszulE0_id_ne_zero : (𝟙 koszulE0 : koszulE0 ⟶ koszulE0) ≠ 0 := by
  change (Submodule.Quotient.mk (idCycle (SingleObj.star Pol)) :
    Ext 0 (SingleObj.star Pol) (SingleObj.star Pol)) ≠ 0
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_inf.1 (Submodule.mem_comap.1 h)).2
  have := kd_coeff_zero y
  change kd y = (1 : Pol) at hy
  rw [hy, AddMonoidAlgebra.one_def] at this
  simp [AddMonoidAlgebra.coeff_single] at this

end RT.Witnesses.CategoryTheory.Presentable.DGCategory.Monadic
