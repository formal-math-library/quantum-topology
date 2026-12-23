import Canon.Topology.Knot.Khovanov.Lee
import Canon.Topology.Knot.Khovanov.Lee.Widening.Agreement
import Canon.Topology.Knot.Khovanov.Lee.Widening.FurtherChecks2
import Canon.Topology.Knot.Khovanov.Lee.Widening.FurtherChecks3
import Canon.Lemmas.Khovanov.OneCrossingCube
import Canon.Topology.Knot.Khovanov.Lee.Models.Curl
import Canon.Topology.Knot.Khovanov.Basic.Widening.FurtherChecks
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Lee's deformation of Khovanov's Frobenius algebra

Here `V` is the algebra of dual numbers `R[ε]` with `v₊ = 1` and `v₋ = x = ε`. The tests cover

* Lee's maps `m^Φ` and `Δ^Φ` (`Khovanov.Lee.mulPhi`, `Khovanov.Lee.comulPhi`): their values on the
  basis `1`, `x` and on every vector;
* the deformed comultiplication `Δ′` (`Khovanov.Lee.comul`): its values, the counit law,
  cocommutativity, coassociativity and the Frobenius relation with `m′`;
* Lee's vectors `a`, `b` (`Khovanov.Lee.a`, `Khovanov.Lee.b`) and the basis they form
  (`Khovanov.Lee.basis`): coordinates, the printed table of `m′` and `Δ′`, and the fact that they
  form a basis exactly when `2` is a unit;
* the Frobenius algebra `A′` (`Khovanov.Lee.frobeniusAlgebra`): the values of its form, its
  product `m′` with `x² = 1`, its unit, its pairing and the comultiplication `Δ′` that the pairing
  determines, and that it is not Khovanov's algebra;
* Lee's cubes (`Khovanov.Lee.LeeCube`): their edge maps `Lee.mulAlong` and `Lee.comulAlong` are
  `m′` and `Δ′` along the map of two circles to one; where two circles become one, every Lee cube
  sends `x ⊗ x` to `1`, and where one becomes two, it adds `1 ⊗ 1` to Khovanov's `Δ(x)`; the cube
  of the diagram of the unknot with one crossing (`curlCube`, `curlLee`: two circles merging into
  one, the edge carrying a sign `ε`) carries exactly one Lee cube, with edge map Lee's merge `m′`;
* cycles and boundaries of Lee's complex `V ⊗ V → V` of the curl: its differential is `m′` of the
  factors of the two circles times `ε`; the tensors `a ⊗ b` and `b ⊗ a` are cycles of it; it is
  onto, so that every chain of degree `1` is a boundary and the homology of degree `1`
  (`Khovanov.Lee.LeeCube.homology`) is zero.

The two cubes with one crossing are built in `Canon.Topology.Knot.Khovanov.Lee.Models.Curl`.
-/

namespace Khovanov.Lee.Sanity

open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R]

section MulPhi

/-- Value: on all of `V ⊗ V`, `m^Φ(u ⊗ w)` is the product of the `x`-coefficients of `u` and `w`,
as a multiple of `1`. -/
theorem mulPhi_tmul (u w : DualNumber R) :
    mulPhi R (u ⊗ₜ w) = (u.snd * w.snd) • (1 : DualNumber R) := by
  ext <;> simp [mulPhi, TrivSqZeroExt.algebraMap_eq_inl]

/-- Value: `m^Φ(1 ⊗ 1) = 0`. -/
theorem mulPhi_one_one : mulPhi R ((1 : DualNumber R) ⊗ₜ 1) = 0 := by
  rw [mulPhi_tmul]
  simp

/-- Value: `m^Φ(1 ⊗ x) = 0`. -/
theorem mulPhi_one_eps : mulPhi R ((1 : DualNumber R) ⊗ₜ DualNumber.eps) = 0 := by
  rw [mulPhi_tmul]
  simp

/-- Value: `m^Φ(x ⊗ 1) = 0`. -/
theorem mulPhi_eps_one : mulPhi R ((DualNumber.eps : DualNumber R) ⊗ₜ 1) = 0 := by
  rw [mulPhi_tmul]
  simp

/-- Value: `m^Φ(x ⊗ x) = 1`. -/
theorem mulPhi_eps_eps :
    mulPhi R ((DualNumber.eps : DualNumber R) ⊗ₜ DualNumber.eps) = 1 := by
  rw [mulPhi_tmul]
  simp

/-- Property: `m^Φ` is symmetric. -/
theorem mulPhi_comm (u w : DualNumber R) : mulPhi R (u ⊗ₜ w) = mulPhi R (w ⊗ₜ u) := by
  rw [mulPhi_tmul, mulPhi_tmul, mul_comm]

/-- Non-example: over `ℚ` the map `m^Φ` is neither zero nor the multiplication `m` of `ℚ[x]/(x²)`:
the two differ on `x ⊗ x`, where `m` gives `0`. -/
theorem mulPhi_ne_mul' :
    mulPhi ℚ ≠ 0 ∧ mulPhi ℚ ≠ LinearMap.mul' ℚ (DualNumber ℚ) := by
  have h1 : mulPhi ℚ ((DualNumber.eps : DualNumber ℚ) ⊗ₜ DualNumber.eps) = 1 := mulPhi_eps_eps ℚ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, LinearMap.zero_apply] at h1
    exact zero_ne_one (congrArg TrivSqZeroExt.fst h1)
  · rw [h, LinearMap.mul'_apply, DualNumber.eps_mul_eps] at h1
    exact zero_ne_one (congrArg TrivSqZeroExt.fst h1)

end MulPhi

section ComulPhi

/-- Value: on all of `V`, `Δ^Φ(u)` is the `x`-coefficient of `u` times `1 ⊗ 1`. -/
theorem comulPhi_apply (u : DualNumber R) :
    comulPhi R u = u.snd • ((1 : DualNumber R) ⊗ₜ[R] (1 : DualNumber R)) := by
  simp [comulPhi]

/-- Value: `Δ^Φ(1) = 0`. -/
theorem comulPhi_one : comulPhi R 1 = 0 := by
  rw [comulPhi_apply]
  simp

/-- Value: `Δ^Φ(x) = 1 ⊗ 1`. -/
theorem comulPhi_eps :
    comulPhi R DualNumber.eps = (1 : DualNumber R) ⊗ₜ[R] (1 : DualNumber R) := by
  rw [comulPhi_apply]
  simp

/-- Property: `m^Φ ∘ Δ^Φ = 0`, while `m ∘ Δ^Φ` sends `u` to its `x`-coefficient. -/
theorem mulPhi_comulPhi (u : DualNumber R) :
    mulPhi R (comulPhi R u) = 0 ∧
      LinearMap.mul' R (DualNumber R) (comulPhi R u) = u.snd • (1 : DualNumber R) := by
  rw [comulPhi_apply, map_smul, map_smul, mulPhi_tmul, LinearMap.mul'_apply]
  simp

/-- Non-example: over `ℚ` the map `Δ^Φ` is not zero, and it is not Khovanov's `Δ`: they differ
at `1`, where `Δ` gives `1 ⊗ x + x ⊗ 1`, which `m` sends to `2x`. -/
theorem comulPhi_ne_comul : comulPhi ℚ ≠ 0 ∧ comulPhi ℚ ≠ Khovanov.comul ℚ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := comulPhi_eps ℚ
    rw [h, LinearMap.zero_apply] at h1
    have h2 := congrArg (LinearMap.mul' ℚ (DualNumber ℚ)) h1
    rw [map_zero, LinearMap.mul'_apply, mul_one] at h2
    exact zero_ne_one (congrArg TrivSqZeroExt.fst h2)
  · have h1 := comulPhi_one ℚ
    rw [h] at h1
    have h2 := congrArg (LinearMap.mul' ℚ (DualNumber ℚ)) h1
    simp [Khovanov.comul] at h2
    have h3 := congrArg TrivSqZeroExt.snd h2
    simp at h3

end ComulPhi

section Mul

/-- Value of the helper `m′ = m + m^Φ`: the product of `R[x]/(x²)` plus the product of the
`x`-coefficients, so that `x` squares to `1`. -/
theorem mul_tmul (u w : DualNumber R) :
    mul R (u ⊗ₜ w) = u * w + (u.snd * w.snd) • (1 : DualNumber R) := by
  rw [mul, LinearMap.add_apply, mulPhi_tmul, LinearMap.mul'_apply]

/-- Value: `m′(v₊ ⊗ u) = u`. -/
theorem mul_one_left (u : DualNumber R) : mul R ((1 : DualNumber R) ⊗ₜ u) = u := by
  rw [mul_tmul]
  ext <;> simp

/-- Value: `m′(v₋ ⊗ v₋) = v₊`. -/
theorem mul_eps_eps : mul R ((DualNumber.eps : DualNumber R) ⊗ₜ DualNumber.eps) = 1 := by
  rw [mul_tmul]
  ext <;> simp

/-- Property: `m′` is associative, which is what makes `(d + Φ)² = 0` possible. -/
theorem mul_assoc_tmul (u v w : DualNumber R) :
    mul R (mul R (u ⊗ₜ v) ⊗ₜ w) = mul R (u ⊗ₜ mul R (v ⊗ₜ w)) := by
  simp only [mul_tmul]
  ext <;> simp <;> ring

/-- The helper `Lee.equiv` carries `m′` to the product of `A′ = R[x]/(x² - 1)`. -/
theorem equiv_mul (u w : DualNumber R) :
    equiv R (mul R (u ⊗ₜ w)) = equiv R u * equiv R w := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  rw [mul_tmul]
  ext <;> simp [ea]

/-- The helper `Lee.equiv` sends `v₊ = 1` to `1` and `v₋ = x` to the generator `ω` of `A′`. -/
theorem equiv_one_eps :
    equiv R 1 = 1 ∧ equiv R DualNumber.eps = QuadraticAlgebra.omega := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  constructor <;> ext <;> simp [ea, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

end Mul

section Comul

/-- Value: `Δ′(v₊) = v₊ ⊗ v₋ + v₋ ⊗ v₊`. -/
theorem comul_one :
    comul R 1 =
      (1 : DualNumber R) ⊗ₜ[R] DualNumber.eps + DualNumber.eps ⊗ₜ[R] (1 : DualNumber R) := by
  simp [comul, Khovanov.comul, comulPhi]

/-- Value: `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`. -/
theorem comul_eps :
    comul R DualNumber.eps =
      (DualNumber.eps : DualNumber R) ⊗ₜ[R] DualNumber.eps + (1 : DualNumber R) ⊗ₜ[R] 1 := by
  simp [comul, Khovanov.comul, comulPhi]

/-- Every dual number is `r v₊ + s v₋` for its two coordinates. -/
theorem eq_smul_one_add_smul_eps (u : DualNumber R) :
    u = u.fst • (1 : DualNumber R) + u.snd • (DualNumber.eps : DualNumber R) := by
  ext <;> simp

/-- Value: `Δ′` on every vector `r v₊ + s v₋`. -/
theorem comul_apply (u : DualNumber R) :
    comul R u = u.fst • ((1 : DualNumber R) ⊗ₜ[R] DualNumber.eps + DualNumber.eps ⊗ₜ[R] 1) +
      u.snd • ((DualNumber.eps : DualNumber R) ⊗ₜ[R] DualNumber.eps + 1 ⊗ₜ[R] 1) := by
  conv_lhs => rw [eq_smul_one_add_smul_eps R u]
  rw [map_add, map_smul, map_smul, comul_one, comul_eps]

/-- Property: `Δ′` is cocommutative. -/
theorem comul_comm (u : DualNumber R) : TensorProduct.comm R _ _ (comul R u) = comul R u := by
  rw [comul_apply]
  simp only [map_add, map_smul, TensorProduct.comm_tmul]
  congr 2
  rw [add_comm]

/-- Property: the counit of Khovanov's algebra, `ε(v₊) = 0` and `ε(v₋) = 1`, is a counit for
`Δ′` as well: `(ε ⊗ id) ∘ Δ′ = id`. -/
theorem counit_comul (u : DualNumber R) :
    TensorProduct.lid R _
      (TensorProduct.map (TrivSqZeroExt.sndHom R R) LinearMap.id (comul R u)) = u := by
  rw [comul_apply]
  simp only [map_add, map_smul, TensorProduct.map_tmul, TensorProduct.lid_tmul]
  ext <;> simp

/-- Property: `Δ′` is coassociative. -/
theorem comul_coassoc (u : DualNumber R) :
    TensorProduct.assoc R _ _ _ (TensorProduct.map (comul R) LinearMap.id (comul R u)) =
      TensorProduct.map LinearMap.id (comul R) (comul R u) := by
  rw [comul_apply]
  simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.id_apply, comul_one, comul_eps,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
  module

/-- Property: the Frobenius relation `Δ′ ∘ m′ = (m′ ⊗ id) ∘ (id ⊗ Δ′)`. -/
theorem comul_mul (u w : DualNumber R) :
    comul R (mul R (u ⊗ₜ w)) =
      TensorProduct.map (mul R) LinearMap.id
        ((TensorProduct.assoc R _ _ _).symm (u ⊗ₜ comul R w)) := by
  have hu1 : mul R (u ⊗ₜ (1 : DualNumber R)) =
      u.fst • (1 : DualNumber R) + u.snd • (DualNumber.eps : DualNumber R) := by
    rw [mul_tmul]
    ext <;> simp
  have hue : mul R (u ⊗ₜ (DualNumber.eps : DualNumber R)) =
      u.snd • (1 : DualNumber R) + u.fst • (DualNumber.eps : DualNumber R) := by
    rw [mul_tmul]
    ext <;> simp
  have h1 : (mul R (u ⊗ₜ w)).fst = u.fst * w.fst + u.snd * w.snd := by
    rw [mul_tmul]
    simp
  have h2 : (mul R (u ⊗ₜ w)).snd = u.fst * w.snd + u.snd * w.fst := by
    rw [mul_tmul]
    simp
  rw [comul_apply R w, comul_apply, h1, h2]
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply, hu1, hue,
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
  module

/-- Non-example: over `ℚ`, Lee's `Δ′` is not Khovanov's `Δ`: at `v₋ = x` the two differ by
`1 ⊗ 1`, which is not zero. -/
theorem comul_ne_khovanov_comul : comul ℚ ≠ Khovanov.comul ℚ := by
  intro h
  have h1 := comul_eps ℚ
  rw [h] at h1
  have h2 := congrArg (LinearMap.mul' ℚ (DualNumber ℚ)) h1
  simp [Khovanov.comul] at h2

end Comul

section AB

/-- Value: in the basis `(v₊, v₋)` the vector `a = v₋ + v₊` has coordinates `(1, 1)`. -/
theorem a_fst_snd : (a R).fst = 1 ∧ (a R).snd = 1 := by
  simp [a]

/-- Value: in the basis `(v₊, v₋)` the vector `b = v₋ - v₊` has coordinates `(-1, 1)`. -/
theorem b_fst_snd : (b R).fst = -1 ∧ (b R).snd = 1 := by
  simp [b]

/-- Value: `a + b = 2 v₋`. -/
theorem a_add_b : a R + b R = (2 : R) • (DualNumber.eps : DualNumber R) := by
  ext <;> simp [a, b]
  ring

/-- Value: `a - b = 2 v₊`. -/
theorem a_sub_b : a R - b R = (2 : R) • (1 : DualNumber R) := by
  ext <;> simp [a, b]
  ring

/-- The printed table: `m′(a ⊗ a) = 2a`. -/
theorem mul_a_a : mul R (a R ⊗ₜ a R) = (2 : R) • a R := by
  rw [mul_tmul]
  ext <;> simp [a] <;> ring

/-- The printed table: `m′(a ⊗ b) = 0`. -/
theorem mul_a_b : mul R (a R ⊗ₜ b R) = 0 := by
  rw [mul_tmul]
  ext <;> simp [a, b]

/-- The printed table: `m′(b ⊗ a) = 0`. -/
theorem mul_b_a : mul R (b R ⊗ₜ a R) = 0 := by
  rw [mul_tmul]
  ext <;> simp [a, b]

/-- The printed table: `m′(b ⊗ b) = -2b`. -/
theorem mul_b_b : mul R (b R ⊗ₜ b R) = (-2 : R) • b R := by
  rw [mul_tmul]
  ext <;> simp [b] <;> ring

/-- The printed table: `Δ′(a) = a ⊗ a`. -/
theorem comul_a : comul R (a R) = a R ⊗ₜ a R := by
  simp [comul, Khovanov.comul, comulPhi, a, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

/-- The printed table: `Δ′(b) = b ⊗ b`. -/
theorem comul_b : comul R (b R) = b R ⊗ₜ b R := by
  simp [comul, Khovanov.comul, comulPhi, b, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- Property telling `a` from `b`: for `m′`, multiplication by `v₋ = x` fixes `a`. -/
theorem mul_eps_a : mul R (DualNumber.eps ⊗ₜ a R) = a R := by
  rw [mul_tmul]
  ext <;> simp [a]

/-- Property telling `a` from `b`: for `m′`, multiplication by `v₋ = x` negates `b`. -/
theorem mul_eps_b : mul R (DualNumber.eps ⊗ₜ b R) = -b R := by
  rw [mul_tmul]
  ext <;> simp [b]

/-- Degenerate case: if `2 = 0` in `R` then `a = b`. -/
theorem a_eq_b_of_two_eq_zero (h : (2 : R) = 0) : a R = b R := by
  ext
  · simp only [a, b, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
    linear_combination h
  · simp [a, b]

/-- Over `ℚ` the vectors `a` and `b` are different, and neither is zero. -/
theorem a_ne_b : a ℚ ≠ b ℚ ∧ a ℚ ≠ 0 ∧ b ℚ ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg TrivSqZeroExt.fst h
    simp [a, b] at h1
    linarith
  · have h1 := congrArg TrivSqZeroExt.snd h
    simp [a] at h1
  · have h1 := congrArg TrivSqZeroExt.snd h
    simp [b] at h1

/-- Non-example: Khovanov's unperturbed `m` and `Δ` do not satisfy the printed table over `ℚ`:
`m(a ⊗ b) = -1` and `Δ(a) ≠ a ⊗ a`. -/
theorem khovanov_mul_a_b :
    LinearMap.mul' ℚ (DualNumber ℚ) (a ℚ ⊗ₜ b ℚ) = -1 ∧ Khovanov.comul ℚ (a ℚ) ≠ a ℚ ⊗ₜ a ℚ := by
  refine ⟨?_, fun h => ?_⟩
  · rw [LinearMap.mul'_apply]
    ext <;> simp [a, b]
  · have h2 := congrArg (LinearMap.mul' ℚ (DualNumber ℚ)) h
    simp [Khovanov.comul, a] at h2
    have h3 := congrArg TrivSqZeroExt.fst h2
    simp at h3

end AB

section Basis

/-- Value: the first vector of Lee's basis is `a`. -/
theorem basis_zero (h : IsUnit (2 : R)) : basis R h 0 = a R := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  simp only [basis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq]
  funext j
  fin_cases j <;> simp [ea, a, Matrix.toLinearEquiv', Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Value: the second vector of Lee's basis is `b`. -/
theorem basis_one (h : IsUnit (2 : R)) : basis R h 1 = b R := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  simp only [basis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq]
  funext j
  fin_cases j <;> simp [ea, b, Matrix.toLinearEquiv', Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Value: the coordinates of `u = r v₊ + s v₋` in Lee's basis are `(s + r) / 2` and
`(s - r) / 2`; in particular `v₊ = (a - b) / 2` and `v₋ = (a + b) / 2`. -/
theorem two_mul_basis_repr (h : IsUnit (2 : R)) (u : DualNumber R) :
    2 * (basis R h).repr u 0 = u.snd + u.fst ∧ 2 * (basis R h).repr u 1 = u.snd - u.fst := by
  have hu : (2 : R) • u = (u.snd + u.fst) • basis R h 0 + (u.snd - u.fst) • basis R h 1 := by
    rw [basis_zero, basis_one]
    ext <;> simp [a, b] <;> ring
  have hr := congrArg (basis R h).repr hu
  simp only [map_smul, map_add, Module.Basis.repr_self] at hr
  constructor
  · simpa using DFunLike.congr_fun hr 0
  · simpa using DFunLike.congr_fun hr 1

/-- The vectors `a`, `b` are the two vectors of some basis of `V` exactly when `2` is a unit of
`R`. -/
theorem exists_basis_iff_isUnit_two :
    (∃ B : Module.Basis (Fin 2) R (DualNumber R), B 0 = a R ∧ B 1 = b R) ↔ IsUnit (2 : R) := by
  constructor
  · rintro ⟨B, h0, h1⟩
    have h := B.sum_repr (1 : DualNumber R)
    rw [Fin.sum_univ_two, h0, h1] at h
    have hf := congrArg TrivSqZeroExt.fst h
    have hs := congrArg TrivSqZeroExt.snd h
    simp only [a, b, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
      TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one, DualNumber.fst_eps, DualNumber.snd_eps,
      smul_eq_mul] at hf hs
    exact IsUnit.of_mul_eq_one (B.repr 1 0) (by linear_combination hf + hs)
  · exact fun h => ⟨basis R h, basis_zero R h, basis_one R h⟩

/-- Non-example: over `ℤ` the vectors `a`, `b` do not form a basis of `V`. -/
theorem not_exists_basis_int :
    ¬ ∃ B : Module.Basis (Fin 2) ℤ (DualNumber ℤ), B 0 = a ℤ ∧ B 1 = b ℤ := by
  rw [exists_basis_iff_isUnit_two, Int.isUnit_iff]
  omega

/-- The source's case: over `ℚ`, where `2` is a unit, `{a, b}` is a basis with `a = x + 1` and
`b = x - 1`. -/
theorem basis_rat (h : IsUnit (2 : ℚ)) :
    basis ℚ h 0 = DualNumber.eps + 1 ∧ basis ℚ h 1 = DualNumber.eps - 1 :=
  ⟨basis_zero ℚ h, basis_one ℚ h⟩

end Basis

section Frobenius

variable (K : Type u) [Field K]

/-- Value: the form of `A′` vanishes at `v₊ = 1`. -/
theorem frobeniusAlgebra_form_one : (frobeniusAlgebra K).form 1 = 0 :=
  (QuadraticAlgebra.im_one : (1 : LeeAlgebra K).im = 0)

/-- Value: the form of `A′` is `1` at `v₋ = x`. -/
theorem frobeniusAlgebra_form_omega :
    (frobeniusAlgebra K).form (QuadraticAlgebra.omega : LeeAlgebra K) = 1 :=
  (QuadraticAlgebra.omega_im : (QuadraticAlgebra.omega : LeeAlgebra K).im = 1)

/-- Value: `A′` has dimension `2`. -/
theorem frobeniusAlgebra_finrank : Module.finrank K (frobeniusAlgebra K) = 2 := by
  rw [show Module.finrank K (frobeniusAlgebra K) = Module.finrank K (LeeAlgebra K) from rfl,
    QuadraticAlgebra.finrank_eq_two]

/-- Along `Lee.equiv` the form of `A′` is the counit of Khovanov's algebra: the
`x`-coefficient. -/
theorem frobeniusAlgebra_form_equiv (u : DualNumber K) :
    (frobeniusAlgebra K).form (equiv K u) = u.snd :=
  rfl

/-- Value: the pairing `⟨u, w⟩ = ε′(m′(u ⊗ w))` of `A′` has matrix `!![0, 1; 1, 0]` in the basis
`(v₊, v₋)`. -/
theorem frobeniusAlgebra_form_mul (u w : DualNumber K) :
    (frobeniusAlgebra K).form (equiv K u * equiv K w) = u.fst * w.snd + u.snd * w.fst := by
  rw [← equiv_mul, frobeniusAlgebra_form_equiv, mul_tmul]
  simp

/-- The form of `A′` is a counit for `Δ′`, carried to `V` along `Lee.equiv`. -/
theorem frobeniusAlgebra_form_comul (u : DualNumber K) :
    TensorProduct.lid K _ (TensorProduct.map
      ((frobeniusAlgebra K).form ∘ₗ (equiv K).toLinearMap) LinearMap.id (comul K u)) = u :=
  counit_comul K u

/-- The product of `A′` is `m′`, carried along `Lee.equiv`. -/
theorem frobeniusAlgebra_mul (z w : frobeniusAlgebra K) :
    z * w = equiv K (mul K ((equiv K).symm z ⊗ₜ (equiv K).symm w)) := by
  have h : ∀ z w : LeeAlgebra K,
      z * w = equiv K (mul K ((equiv K).symm z ⊗ₜ (equiv K).symm w)) := fun z w => by
    rw [equiv_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact h z w

/-- Value, equation (3): `m′(v₋ ⊗ v₋) = v₊` in `A′`: the image `x` of `v₋` squares to the
identity of `A′`, which is the image of `v₊`. -/
theorem frobeniusAlgebra_mul_self_eq_one (x : frobeniusAlgebra K)
    (hx : x = equiv K DualNumber.eps) : x * x = 1 ∧ (1 : frobeniusAlgebra K) = equiv K 1 := by
  subst hx
  have h : equiv K DualNumber.eps * equiv K DualNumber.eps = 1 := by
    rw [← equiv_mul, mul_eps_eps, (equiv_one_eps K).1]
  exact ⟨h, (equiv_one_eps K).1.symm⟩

/-- Value: `ε′(x · x · x) = 1`, since `x² = 1` in `A′`. With `x² = 0` the value would be `0`,
and with `x² = -1` it would be `-1`. -/
theorem frobeniusAlgebra_form_omega_mul_omega_mul_omega :
    (frobeniusAlgebra K).form
      (QuadraticAlgebra.omega * QuadraticAlgebra.omega * QuadraticAlgebra.omega) = 1 := by
  change (QuadraticAlgebra.omega * QuadraticAlgebra.omega * QuadraticAlgebra.omega :
    LeeAlgebra K).im = 1
  simp

/-- The same relation in terms of the Frobenius algebra alone: `A′` has an element `x` (the
vector `v₋`) with `ε′(x) = 1` and `x · x = 1`. Over `ℚ` neither `ℚ[x]/(x²)` nor `ℚ[x]/(x² + 1)`,
with the form reading the coefficient of `x`, has one. -/
theorem frobeniusAlgebra_exists_mul_self_eq_one :
    ∃ x : frobeniusAlgebra K, (frobeniusAlgebra K).form x = 1 ∧ x * x = 1 :=
  ⟨equiv K DualNumber.eps, frobeniusAlgebra_form_equiv K DualNumber.eps,
    (frobeniusAlgebra_mul_self_eq_one K _ rfl).1⟩

/-- Value: the unit `ι′(1) = v₊` of `A′`. -/
theorem frobeniusAlgebra_algebraMap (r : K) :
    algebraMap K (frobeniusAlgebra K) r = equiv K (r • 1) := by
  have h : algebraMap K (LeeAlgebra K) r = equiv K (r • 1) := by
    rw [map_smul, (equiv_one_eps K).1, Algebra.algebraMap_eq_smul_one]
  exact h

/-- `Δ′` is the comultiplication that the form of `A′` determines: pairing the second factor of
`Δ′(u)` with `w`, by `⟨z, w⟩ = ε′(z w)`, gives `m′(u ⊗ w)`. -/
theorem frobeniusAlgebra_form_comul_mul (u w : DualNumber K) :
    TensorProduct.rid K _ (TensorProduct.map LinearMap.id
      ((frobeniusAlgebra K).form ∘ₗ LinearMap.mulRight K (equiv K w) ∘ₗ (equiv K).toLinearMap)
      (comul K u)) = mul K (u ⊗ₜ w) := by
  have h : ∀ z : DualNumber K,
      ((frobeniusAlgebra K).form ∘ₗ LinearMap.mulRight K (equiv K w) ∘ₗ
        (equiv K).toLinearMap) z = z.fst * w.snd + z.snd * w.fst :=
    fun z => frobeniusAlgebra_form_mul K z w
  rw [comul_apply, mul_tmul]
  simp only [map_add, map_smul, TensorProduct.map_tmul, TensorProduct.rid_tmul, h,
    LinearMap.id_apply]
  ext <;> simp

/-- Non-example: over `ℚ`, Lee's algebra `A′` is not isomorphic to Khovanov's algebra
`ℚ[x]/(x²)`: the latter has the nonzero nilpotent `x`, and `A′` has none. -/
theorem isEmpty_algEquiv_dualNumber : IsEmpty (DualNumber ℚ ≃ₐ[ℚ] frobeniusAlgebra ℚ) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : LeeAlgebra ℚ, z = f DualNumber.eps := ⟨_, rfl⟩
  have h0 : z * z = 0 := by
    have h := map_mul f DualNumber.eps DualNumber.eps
    rw [DualNumber.eps_mul_eps, map_zero] at h
    rw [hz]
    exact h.symm
  have hre := congrArg QuadraticAlgebra.re h0
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero, one_mul] at hre
  have hr : z.re * z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have hi : z.im * z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have hz0 : z = 0 := QuadraticAlgebra.ext (mul_self_eq_zero.1 hr) (mul_self_eq_zero.1 hi)
  have h1 : (DualNumber.eps : DualNumber ℚ) = 0 :=
    f.injective ((hz.symm.trans hz0).trans (map_zero f).symm)
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2

end Frobenius

section Along

/-- The helper `Lee.mulAlong` is Lee's `m′ = m + m^Φ`: along the map of two circles to one it
sends `u ⊗ w` to `u w + m^Φ(u ⊗ w)`. -/
theorem mulAlong_pair (u w : DualNumber R) :
    mulAlong (R := R) (fun _ : Fin 2 => ()) (⨂ₜ[R] i, ![u, w] i) =
      ⨂ₜ[R] _ : Unit, (u * w + mulPhi R (u ⊗ₜ w)) :=
  Agreement.mulAlong_pair R u w

/-- The helper `Lee.comulAlong` is Lee's `Δ′`: along the map of two circles to one, with the
section choosing the circle `0`, it sends `u` to `Δ′(u)`, for `P` the linear map that places
`u ⊗ w` on the circles `0` and `1`. -/
theorem comulAlong_split
    (P : DualNumber R ⊗[R] DualNumber R →ₗ[R] ⨂[R] _ : Fin 2, DualNumber R)
    (hP : ∀ u w, P (u ⊗ₜ w) = ⨂ₜ[R] i, ![u, w] i) (u : DualNumber R) :
    comulAlong (R := R) (fun _ : Fin 2 => ()) (fun _ => 0) (⨂ₜ[R] _ : Unit, u) =
      P (comul R u) :=
  Agreement.comulAlong_split R P hP u

end Along

section Edges

/-- Value: at an edge of a Lee cube where two circles become one, the tensor `x ⊗ x` goes to `1`;
Khovanov's `m` sends it to `0`. -/
theorem leeCube_edge'_merge : ∀ (S X : Type) [CommRing S] [Fintype X] [DecidableEq X]
    (res : (X → Bool) → Set (ℝ × ℝ)) [∀ J, Fintype (ConnectedComponents (res J))]
    (edge : ∀ J x, J x = false →
      CubeModule S res J →ₗ[S] CubeModule S res (Function.update J x true))
    (C : CubeComplex S res edge) (L : LeeCube C) (J : X → Bool) (x : X) (h : J x = false),
    Fintype.card (ConnectedComponents (res J)) = 2 →
    Fintype.card (ConnectedComponents (res (Function.update J x true))) = 1 →
    L.edge' J x h (⨂ₜ[S] _, DualNumber.eps) = ⨂ₜ[S] _, 1 := by
  classical
  intro S X _ _ _ res _ edge C L J x h h2 h1
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Subsingleton (CubeModule S res (Function.update J x true)) :=
      Module.subsingleton S _
    exact Subsingleton.elim _ _
  have hsub : ∀ k k' : ConnectedComponents (res (Function.update J x true)), k = k' :=
    Fintype.card_le_one_iff.1 h1.le
  rcases L.isSaddlePair J x h with ⟨f, -, hE'⟩ | ⟨f, σ, hE, -⟩
  · rw [hE']
    refine (EdgeDifference.mulAlong_tprod f fun _ => DualNumber.eps).trans ?_
    congr 1
    funext k
    rw [Finset.filter_true_of_mem fun i _ => hsub _ _, Finset.prod_const,
      Finset.card_univ, h2, pow_two, EdgeDifference.equiv_symm_mul, mul_eps_eps]
  · exfalso
    have h0 : edge J x h = 0 := by
      rw [hE, Khovanov.comulAlong, Finset.filter_false_of_mem fun k _ =>
        not_not.2 (hsub _ _), Finset.sum_empty, map_zero, LinearMap.zero_comp]
    rcases C.isSaddleMap J x h with ⟨g, -, -, hg⟩ | ⟨g, τ, -, hc, -⟩
    · have h3 : edge J x h (⨂ₜ[S] _, 1) = ⨂ₜ[S] _, 1 := by
        rw [hg]
        refine (EdgeDifference.khovanov_mulAlong_tprod g fun _ => 1).trans ?_
        simp
      rw [h0, LinearMap.zero_apply] at h3
      exact tprod_one_ne_zero_of_nontrivial S _ h3.symm
    · omega

/-- Value: at an edge of a Lee cube where one circle becomes two, Lee's map sends `x` to what
Khovanov's `Δ` gives plus `1 ⊗ 1`. -/
theorem leeCube_edge'_split : ∀ (S X : Type) [CommRing S] [Fintype X] [DecidableEq X]
    (res : (X → Bool) → Set (ℝ × ℝ)) [∀ J, Fintype (ConnectedComponents (res J))]
    (edge : ∀ J x, J x = false →
      CubeModule S res J →ₗ[S] CubeModule S res (Function.update J x true))
    (C : CubeComplex S res edge) (L : LeeCube C) (J : X → Bool) (x : X) (h : J x = false),
    Fintype.card (ConnectedComponents (res J)) = 1 →
    Fintype.card (ConnectedComponents (res (Function.update J x true))) = 2 →
    L.edge' J x h (⨂ₜ[S] _, DualNumber.eps) =
      edge J x h (⨂ₜ[S] _, DualNumber.eps) + ⨂ₜ[S] _, 1 := by
  classical
  intro S X _ _ _ res _ edge C L J x h h1 h2
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Subsingleton (CubeModule S res (Function.update J x true)) :=
      Module.subsingleton S _
    exact Subsingleton.elim _ _
  have hsub : ∀ i i' : ConnectedComponents (res J), i = i' := Fintype.card_le_one_iff.1 h1.le
  rcases L.isSaddlePair J x h with ⟨f, hE, -⟩ | ⟨f, σ, hE, hE'⟩
  · exfalso
    rcases C.isSaddleMap J x h with ⟨g, -, hc, -⟩ | ⟨g, τ, -, -, hg⟩
    · omega
    · let φ := PiTensorProduct.liftAlgHom (R := S)
        ((MultilinearMap.mkPiAlgebra S (ConnectedComponents (res (Function.update J x true)))
          S).compLinearMap fun _ => (TrivSqZeroExt.fstHom S S S).toLinearMap)
        (by simp) (by intro x y; simp [Finset.prod_mul_distrib])
      have hφ : ∀ v : ConnectedComponents (res (Function.update J x true)) → DualNumber S,
          φ (⨂ₜ[S] k, v k) = ∏ k, (v k).fst := fun v => by
        simp [φ, PiTensorProduct.liftAlgHom]
      have hε : ∀ k, φ (PiTensorProduct.singleAlgHom (R := S) (A := fun _ => DualNumber S) k
          DualNumber.eps) = 0 := fun k => by
        rw [PiTensorProduct.singleAlgHom_apply, hφ]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      have h3 := congrArg φ (DFunLike.congr_fun (hE.symm.trans hg) (⨂ₜ[S] _, 1))
      have h4 : Khovanov.mulAlong S f (⨂ₜ[S] _, 1) = ⨂ₜ[S] _, 1 :=
        (EdgeDifference.khovanov_mulAlong_tprod f fun _ => 1).trans (by simp)
      rw [h4, hφ, Khovanov.comulAlong, LinearMap.comp_apply, ← PiTensorProduct.mul_def, map_mul,
        map_sum, Finset.sum_eq_zero fun k _ => ?_] at h3
      · simp at h3
      · rw [Khovanov.comul_one, map_add, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, ← PiTensorProduct.mul_def,
          map_mul, hε, mul_zero, zero_mul, add_zero]
  · let i₀ := Classical.choice (Fintype.card_pos_iff.1 (h1.symm ▸ Nat.one_pos))
    have hσ : Function.LeftInverse f σ := fun i => hsub _ _
    obtain ⟨k₂, hk₂⟩ : ∃ k₂, σ i₀ ≠ k₂ := by
      by_contra hne
      push Not at hne
      have := Fintype.card_le_one_iff.2 fun k k' => (hne k).symm.trans (hne k')
      omega
    have hall : ∀ k, k = σ i₀ ∨ k = k₂ := fun k => by
      by_contra hne
      push Not at hne
      have := Finset.card_le_univ {k, σ i₀, k₂}
      rw [Finset.card_eq_three.2 ⟨k, σ i₀, k₂, hne.1, hne.2, hk₂, rfl⟩] at this
      omega
    rw [hE', hE, ← sub_eq_iff_eq_add', ← LinearMap.sub_apply]
    refine (EdgeDifference.comulAlong_sub_tprod f σ hσ k₂ (fun k => ?_) (fun _ => DualNumber.eps)
      (TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (PiTensorProduct.singleAlgHom (R := S) (A := fun _ => DualNumber S) (σ i₀)).toLinearMap
        (PiTensorProduct.singleAlgHom (R := S) (A := fun _ => DualNumber S) k₂).toLinearMap))
      fun u w => ?_).trans ?_
    · rw [hsub (f k) i₀]
      rcases hall k with rfl | rfl
      · simp [hk₂]
      · simp [hk₂]
    · rw [hsub (f k₂) i₀, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.singleAlgHom_apply, PiTensorProduct.mul_tprod_tprod]
      congr 1
      funext k
      rcases hall k with rfl | rfl
      · simp [hk₂]
      · simp [hk₂.symm]
    · rw [comulPhi_eps, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ← PiTensorProduct.mul_def, map_one,
        map_one, one_mul, PiTensorProduct.one_def]
      rfl

end Edges

section Curl

variable (S : Type) [CommRing S]

/-- The Lee cube over the cube of the curl is unique: the edge map of every Lee cube over it is
Lee's merge `m′` of the two circles. -/
theorem edge'_eq_of_leeCube_curl (ε : ℤˣ) (L : LeeCube (curlCube S ε)) :
    L.edge' = (curlLee S ε).edge' := by
  classical
  funext J x h
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Subsingleton (CubeModule S curlRes (Function.update J x true)) :=
      Module.subsingleton S _
    exact LinearMap.ext fun w => Subsingleton.elim _ _
  rcases L.isSaddlePair J x h with ⟨f, -, hE'⟩ | ⟨f, σ, hE, -⟩
  · rw [hE']
    have hf : f = fun _ => leftCircle (Function.update J x true) :=
      funext fun c => eq_leftCircle rfl (f c)
    rw [hf]
    rfl
  · exfalso
    have h0 : Khovanov.comulAlong S f σ = 0 := by
      have he : (Finset.univ.filter fun k => σ (f k) ≠ k) = ∅ :=
        Finset.filter_false_of_mem fun k _ =>
          not_not.2 ((eq_leftCircle rfl _).trans (eq_leftCircle rfl k).symm)
      rw [Khovanov.comulAlong, he, Finset.sum_empty, map_zero, LinearMap.zero_comp]
    have h1 : curlEdge S J x h (⨂ₜ[S] _, 1) = ⨂ₜ[S] _, 1 := by
      rw [curlEdge, Khovanov.mulAlong, PiTensorProduct.lift.tprod,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
      simp only [AlgHom.toLinearMap_apply, map_one, Finset.prod_const_one]
      exact PiTensorProduct.one_def
    rw [hE, h0, LinearMap.zero_apply] at h1
    exact tprod_one_ne_zero_of_nontrivial S _ h1.symm

end Curl

section Cycles

variable (S : Type) [CommRing S]

/-- Lee's differential on the cube of the curl: on the summand `V ⊗ V` of the vertex `0` it is
Lee's merge `m′` of the factors of the two circles, with the sign `ε` of the edge, in the summand
`V` of the vertex `1`. -/
theorem differential_curl_tprod (ε : ℤˣ)
    (v : ConnectedComponents (curlRes curlZero.1) → DualNumber S) :
    differential S (curlLee S ε).edge' (curlCube S ε).sign 0 0
        (DirectSum.lof S _ (fun J : Vertex Unit 0 0 => CubeModule S curlRes J.1)
          curlZero (⨂ₜ[S] c, v c)) =
      (ε : ℤ) • DirectSum.lof S _ (fun J : Vertex Unit 0 (0 + 1) => CubeModule S curlRes J.1)
        curlOne (⨂ₜ[S] _, mul S (v (leftCircle _) ⊗ₜ v (rightCircle _))) := by
  classical
  have huniv : (Finset.univ : Finset (ConnectedComponents (curlRes curlZero.1))) =
      {leftCircle _, rightCircle _} := by
    ext c
    simpa using eq_leftCircle_or_eq_rightCircle rfl c
  have key : (curlLee S ε).edge' curlZero.1 () rfl (⨂ₜ[S] c, v c) =
      ⨂ₜ[S] _, mul S (v (leftCircle _) ⊗ₜ v (rightCircle _)) := by
    refine (EdgeDifference.mulAlong_tprod (fun _ => leftCircle _) v).trans ?_
    congr 1
    funext k
    rw [Finset.filter_true_of_mem fun i _ => (eq_leftCircle rfl k).symm, huniv,
      Finset.prod_pair (leftCircle_ne_rightCircle rfl), EdgeDifference.equiv_symm_mul]
  rw [differential_lof, Fintype.sum_unique, dif_pos (show curlZero.1 default = false from rfl)]
  exact congrArg (fun t => (ε : ℤ) • DirectSum.lof S _
    (fun J : Vertex Unit 0 (0 + 1) => CubeModule S curlRes J.1) curlOne t) key

/-- Value: Lee's two vectors `a`, `b`, placed on the two circles of the `0`-smoothing of the curl
in either order, give cycles of Lee's complex `V ⊗ V → V`: `d′(a ⊗ b) = 0` and `d′(b ⊗ a) = 0`,
since `m′(a ⊗ b) = m′(b ⊗ a) = 0`. -/
theorem differential_curl_a_b (ε : ℤˣ)
    (v : ConnectedComponents (curlRes curlZero.1) → DualNumber S)
    (h : v (leftCircle _) = a S ∧ v (rightCircle _) = b S ∨
      v (leftCircle _) = b S ∧ v (rightCircle _) = a S) :
    differential S (curlLee S ε).edge' (curlCube S ε).sign 0 0
        (DirectSum.lof S _ (fun J : Vertex Unit 0 0 => CubeModule S curlRes J.1)
          curlZero (⨂ₜ[S] c, v c)) = 0 := by
  have h0 : mul S (v (leftCircle _) ⊗ₜ v (rightCircle _)) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, mul_a_b]
    · rw [h1, h2, mul_b_a]
  rw [differential_curl_tprod, h0,
    MultilinearMap.map_coord_zero _ (leftCircle curlOne.1) rfl, map_zero, zsmul_zero]

/-- Value: Lee's differential `V ⊗ V → V` of the cube of the curl is onto: every chain of
degree `1` is a boundary. -/
theorem differential_curl_surjective (ε : ℤˣ) :
    Function.Surjective (differential S (curlLee S ε).edge' (curlCube S ε).sign 0 0) := by
  classical
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add y z hy hz =>
    obtain ⟨y', rfl⟩ := hy
    obtain ⟨z', rfl⟩ := hz
    exact ⟨y' + z', map_add _ _ _⟩
  | of J w =>
    have hJ : J = curlOne := by
      have hc := J.2
      apply Subtype.ext
      funext u
      cases u
      by_contra hne
      have hf : J.1 () = false := Bool.eq_false_iff.2 hne
      have he : (Finset.univ.filter fun y : Unit => J.1 y = true) = ∅ :=
        Finset.filter_false_of_mem fun y _ => by cases y; simp [hf]
      rw [he] at hc
      simp at hc
    subst hJ
    induction w using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      refine ⟨r • (ε : ℤ) • DirectSum.lof S _
        (fun J : Vertex Unit 0 0 => CubeModule S curlRes J.1) curlZero
        (⨂ₜ[S] c, if c = leftCircle _ then 1 else f (leftCircle _)), ?_⟩
      have hf : (fun _ : ConnectedComponents (curlRes curlOne.1) => f (leftCircle _)) = f :=
        funext fun c => by rw [eq_leftCircle rfl c]
      have hε : ∀ z : ChainGroup S curlRes 0 (0 + 1), (ε : ℤ) • (ε : ℤ) • z = z := fun z => by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · simp
        · simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul]
          exact neg_neg z
      rw [map_smul, map_zsmul, differential_curl_tprod, if_pos rfl,
        if_neg (leftCircle_ne_rightCircle rfl).symm, mul_one_left, hf, hε, ← map_smul,
        DirectSum.lof_eq_of]
    | add y z hy hz =>
      obtain ⟨y', hy'⟩ := hy
      obtain ⟨z', hz'⟩ := hz
      exact ⟨y' + z', by rw [map_add, hy', hz', map_add]⟩

/-- Value: Lee's complex of the curl has no homology in degree `1`. -/
theorem isZero_homology_curl (ε : ℤˣ) :
    CategoryTheory.Limits.IsZero ((curlLee S ε).homology (fun _ => 1) 1) := by
  have hs : ∀ n : ℤ, n = 0 → Function.Surjective
      (differential S (curlLee S ε).edge' (curlCube S ε).sign n 0) := by
    rintro _ rfl
    exact differential_curl_surjective S ε
  have hd : CategoryTheory.Epi (((curlLee S ε).orientedComplex fun _ => 1).d 0 (0 + 1)) := by
    rw [ModuleCat.epi_iff_surjective, LeeCube.orientedComplex]
    dsimp only
    erw [CochainComplex.of_d]
    exact hs _ (by simp)
  have h0 : ((curlLee S ε).orientedComplex fun _ => 1).d (0 + 1) 2 = 0 := by
    rw [← CategoryTheory.cancel_epi (((curlLee S ε).orientedComplex fun _ => 1).d 0 (0 + 1)),
      HomologicalComplex.d_comp_d, CategoryTheory.Limits.comp_zero]
  refine HomologicalComplex.ExactAt.isZero_homology ?_
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
  exact (CategoryTheory.ShortComplex.exact_iff_epi _ h0).2 hd

end Cycles

end Khovanov.Lee.Sanity
