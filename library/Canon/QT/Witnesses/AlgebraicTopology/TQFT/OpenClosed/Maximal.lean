import Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal
import Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal.Sanity
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Matrix

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Maximal

/-- Graded commutativity of exterior algebras, one generator: `y ι v = (-1)^j ι v y`. -/
theorem mul_ι_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (v : M) {j : ℕ}
    {y : ExteriorAlgebra R M} (hy : y ∈ ⋀[R]^j M) :
    y * ExteriorAlgebra.ι R v = (-1 : R) ^ j • (ExteriorAlgebra.ι R v * y) := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add x y i _ _ hx hy => rw [add_mul, hx, hy, mul_add, smul_add]
  | mem_mul m hm i x _ hx =>
    obtain ⟨w, rfl⟩ := hm
    rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) w v), neg_mul,
      pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- Graded commutativity of exterior algebras: `y x = (-1)^{ij} x y` on `⋀^i × ⋀^j`. -/
theorem mul_comm_of_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {i j : ℕ}
    {x y : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^i M) (hy : y ∈ ⋀[R]^j M) :
    y * x = (-1 : R) ^ (i * j) • (x * y) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add a b i _ _ ha hb => rw [mul_add, ha, hb, add_mul, smul_add]
  | mem_mul m hm i a _ ha =>
    obtain ⟨w, rfl⟩ := hm
    rw [← mul_assoc, mul_ι_comm w hy, smul_mul_assoc, mul_assoc, ha, mul_smul_comm, smul_smul,
      ← mul_assoc, Nat.succ_mul, pow_add, mul_comm ((-1 : R) ^ j)]

/-- The cohomology ring of the 2-torus, `H^*(T²; ℚ) = Λ(ℚ²)`, graded by degree. -/
abbrev Torus : Type := ExteriorAlgebra ℚ (Fin 2 → ℚ)

/-- Left multiplication by `c₀ + c₁e₀ + c₂e₁ + c₃e₀e₁` in the basis `1, e₀, e₁, e₀e₁`. -/
def lmat (c : Fin 4 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![c 0, 0, 0, 0; c 1, c 0, 0, 0; c 2, 0, c 0, 0; c 3, -c 2, c 1, c 0]

theorem lmat_mul (c d : Fin 4 → ℚ) : lmat c * lmat d = lmat (lmat c *ᵥ d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem lmat_apply_zero (c : Fin 4 → ℚ) (k : Fin 4) : lmat c k 0 = c k := by
  fin_cases k <;> simp [lmat]

/-- Left multiplication by `v₀e₀ + v₁e₁`. -/
def gen : (Fin 2 → ℚ) →ₗ[ℚ] Matrix (Fin 4) (Fin 4) ℚ where
  toFun v := lmat ![0, v 0, v 1, 0]
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lmat] <;> ring
  map_smul' r v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lmat]

theorem gen_sq (v : Fin 2 → ℚ) : gen v * gen v = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gen, lmat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The regular representation of `Λ(ℚ²)` on itself, in the basis `1, e₀, e₁, e₀e₁`. -/
def rep : Torus →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ := ExteriorAlgebra.lift ℚ ⟨gen, gen_sq⟩

/-- The coordinates of `x` in the basis `1, e₀, e₁, e₀e₁`: the first column of `rep x`. -/
def col : Torus →ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearMap.pi fun k => Matrix.entryLinearMap ℚ ℚ k (0 : Fin 4) ∘ₗ rep.toLinearMap

theorem col_apply (x : Torus) (k : Fin 4) : col x k = rep x k 0 := rfl

theorem rep_eq (x : Torus) : rep x = lmat (col x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [col_apply, lmat, Algebra.algebraMap_eq_smul_one]
  | ι v =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [col_apply, rep, gen, lmat]
  | mul a b ha hb =>
    rw [map_mul, ha, hb, lmat_mul]
    congr 1
    ext k
    rw [col_apply, map_mul, ha, hb, lmat_mul, lmat_apply_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb, map_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lmat] <;> ring

theorem col_mul (x y : Torus) : col (x * y) = lmat (col x) *ᵥ col y := by
  ext k
  rw [col_apply, map_mul, rep_eq x, rep_eq y, lmat_mul, lmat_apply_zero]

/-- The generators `e₀, e₁` of `H^1(T²; ℚ)`. -/
abbrev e (i : Fin 2) : Torus := ExteriorAlgebra.ι ℚ (Pi.single i 1)

theorem col_ι (v : Fin 2 → ℚ) : col (ExteriorAlgebra.ι ℚ v) = ![0, v 0, v 1, 0] := by
  ext k; fin_cases k <;> simp [col_apply, rep, gen, lmat]

theorem col_one : col 1 = ![1, 0, 0, 0] := by
  ext k; fin_cases k <;> simp [col_apply]

theorem col_e0 : col (e 0) = ![0, 1, 0, 0] := by
  ext k; fin_cases k <;> simp [col_apply, rep, gen, lmat]

theorem col_e1 : col (e 1) = ![0, 0, 1, 0] := by
  ext k; fin_cases k <;> simp [col_apply, rep, gen, lmat]

theorem col_e01 : col (e 0 * e 1) = ![0, 0, 0, 1] := by
  rw [col_mul, col_e0, col_e1]
  ext k; fin_cases k <;> simp [lmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem col_surjective : Function.Surjective col := fun c =>
  ⟨c 0 • 1 + c 1 • e 0 + c 2 • e 1 + c 3 • (e 0 * e 1), by
    simp only [map_add, map_smul, col_one, col_e0, col_e1, col_e01]
    ext k; fin_cases k <;> simp⟩

instance : Module.Finite ℚ Torus :=
  Module.Finite.of_basis (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra

theorem finrank_torus : Module.finrank ℚ Torus = 4 := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra]
  simp

theorem col_injective : Function.Injective col :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_torus])).2
    col_surjective

/-- The degrees of `1, e₀, e₁, e₀e₁`. -/
def deg : Fin 4 → ℕ := ![0, 1, 1, 2]

theorem col_of_mem {i : ℕ} {x : Torus} (hx : x ∈ ⋀[ℚ]^i (Fin 2 → ℚ)) :
    ∀ k, deg k ≠ i → col x k = 0 := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro k hk
    fin_cases k <;> simp_all [deg, col_apply, Algebra.algebraMap_eq_smul_one]
  | add a b i _ _ ha hb =>
    intro k hk
    rw [map_add, Pi.add_apply, ha k hk, hb k hk, add_zero]
  | mem_mul m hm i a _ ha =>
    obtain ⟨v, rfl⟩ := hm
    intro k hk
    have h0 : i ≠ 0 → col a 0 = 0 := fun h => ha 0 (by simp [deg]; omega)
    have h1 : i ≠ 1 → col a 1 = 0 := fun h => ha 1 (by simp [deg]; omega)
    have h2 : i ≠ 1 → col a 2 = 0 := fun h => ha 2 (by simp [deg]; omega)
    rw [col_mul, col_ι]
    fin_cases k <;> simp [deg] at hk
    · simp [lmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [lmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0 hk]
    · simp [lmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0 hk]
    · simp [lmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1 hk, h2 hk]

/-- Integration over `T²`: the coefficient of `e₀e₁ ∈ H^2(T²; ℚ)`. -/
def trace : Torus →ₗ[ℚ] ℚ := LinearMap.proj (3 : Fin 4) ∘ₗ col

theorem pairing_apply (x y : Torus) : ((LinearMap.mul ℚ Torus).compr₂ trace) x y =
    col x 3 * col y 0 - col x 2 * col y 1 + col x 1 * col y 2 + col x 0 * col y 3 := by
  simp [trace, col_mul, lmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem koszulSign_nat (i j : ℕ) :
    DirectSum.koszulSign ℚ (Nat.castAddMonoidHom (ZMod 2)) i j = (-1) ^ (i * j) := by
  change (-1 : ℚ) ^ ((i : ZMod 2).val * (j : ZMod 2).val) = _
  rw [ZMod.val_natCast, ZMod.val_natCast]
  rw [neg_one_pow_eq_pow_mod_two, ← Nat.mul_mod, ← neg_one_pow_eq_pow_mod_two]

/-- `H^*(T²; ℚ) = Λ(ℚ²)`, graded by degree, with integration over `T²` as trace of degree `-2`,
is a graded-commutative closed string algebra (the `B`-model/σ-model on `T²`). -/
def torusAlgebra : GradedClosedStringAlgebra ℚ (Nat.castAddMonoidHom (ZMod 2))
    (fun n : ℕ => ⋀[ℚ]^n (Fin 2 → ℚ)) where
  anomaly := 2
  trace := trace
  mul_comm hx hy := by rw [koszulSign_nat]; exact mul_comm_of_mem hx hy
  trace_eq_zero {i x} hi hx := col_of_mem hx 3 (by simpa [deg] using Ne.symm hi)
  finite := inferInstance
  nondegenerate := by
    refine ⟨fun x hx => col_injective ?_, fun y hy => col_injective ?_⟩
    · have h0 := hx 1
      have h1 := hx (e 0)
      have h2 := hx (e 1)
      have h3 := hx (e 0 * e 1)
      simp only [pairing_apply, col_one, col_e0, col_e1, col_e01] at h0 h1 h2 h3
      simp at h0 h1 h2 h3
      ext k; fin_cases k <;> simp [h0, h1, h2, h3]
    · have h0 := hy 1
      have h1 := hy (e 0)
      have h2 := hy (e 1)
      have h3 := hy (e 0 * e 1)
      simp only [pairing_apply, col_one, col_e0, col_e1, col_e01] at h0 h1 h2 h3
      simp at h0 h1 h2 h3
      ext k; fin_cases k <;> simp [h0, h1, h2, h3]

/-- Inhabitant: `H^*(T²; ℚ)` with integration over `T²` is a graded closed string algebra. -/
theorem torusAlgebra_nonempty : Nonempty (GradedClosedStringAlgebra ℚ
    (Nat.castAddMonoidHom (ZMod 2)) (fun n : ℕ => ⋀[ℚ]^n (Fin 2 → ℚ))) :=
  ⟨torusAlgebra⟩

/-- The finite-dimensional complex representations of the symmetric group `S₃`, with
`θ_M(φ) = |S₃|⁻¹ tr φ = tr φ / 6`, form a Calabi–Yau (Frobenius) category: the concrete case
`G = S₃` of `MaximalSanity.fdRepCalabiYau`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, p. 12.
Catalogue: qt-def-calabi-yau-category-3. -/
def fdRepSymThreeCalabiYau : CategoryTheory.CalabiYauTrace ℂ (FDRep ℂ (Equiv.Perm (Fin 3))) :=
  MaximalSanity.fdRepCalabiYau

end QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Maximal

