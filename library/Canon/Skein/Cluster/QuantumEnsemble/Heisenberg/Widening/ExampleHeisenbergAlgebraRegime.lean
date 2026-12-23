import Canon.Skein.Cluster.QuantumEnsemble.Heisenberg

noncomputable section

open LinearMap.BilinForm

namespace ClusterAlgebra.HeisenbergRegime

variable {Λ : Type} [AddCommGroup Λ] (B : LinearMap.BilinForm ℤ Λ) (ħ : ℝ) (D : ℤ)

/-- Outside FG's skew regime: suppose `B(u,v) + B(v,u) ≠ 0`
for some `u, v`, with `ħ ≠ 0` and `D ≠ 0`. Then `H_T` is the zero ring, because the
commutators `[x_u, x_v]` and `[x_v, x_u]` add up to a nonzero scalar.
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_subsingleton_of_not_skew (hħ : ħ ≠ 0) (hD : D ≠ 0) (u v : Λ)
    (huv : B u v + B v u ≠ 0) : Subsingleton (HeisenbergAlgebra B ħ D) := by
  have rel : ∀ a b : Λ, HeisenbergAlgebra.x B ħ D a * HeisenbergAlgebra.x B ħ D b =
      HeisenbergAlgebra.x B ħ D b * HeisenbergAlgebra.x B ħ D a +
        algebraMap ℂ _ (((2 * Real.pi * ħ * B a b / D : ℝ) : ℂ) * Complex.I) := fun a b => by
    simpa only [HeisenbergAlgebra.x, map_add, map_mul, AlgHom.commutes] using
      RingQuot.mkAlgHom_rel ℂ (s := HeisenbergAlgebra.Rel B ħ D) (Or.inr ⟨a, b, rfl, rfl⟩)
  have h0 : algebraMap ℂ (HeisenbergAlgebra B ħ D)
      (((2 * Real.pi * ħ * B u v / D : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * ħ * B v u / D : ℝ) : ℂ) * Complex.I) = 0 := by
    have h1 := rel u v
    rw [rel v u, add_assoc] at h1
    rw [map_add, add_comm]
    exact left_eq_add.mp h1
  have hc0 : ((2 * Real.pi * ħ * B u v / D : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi * ħ * B v u / D : ℝ) : ℂ) * Complex.I ≠ 0 := by
    rw [← add_mul, ← Complex.ofReal_add, ← add_div, ← mul_add, ← Int.cast_add]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) Complex.I_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ)
      (Int.cast_ne_zero.2 huv)) (Int.cast_ne_zero.2 hD)
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_one (algebraMap ℂ (HeisenbergAlgebra B ħ D)), ← inv_mul_cancel₀ hc0, map_mul, h0,
    mul_zero]

/-- The form `B(u,v) = uv` on `ℤ` is symmetric, not skew, since `B(1,1) = 1`. With it, at `ħ = 1`
and `D = 1`, `H_T` is the zero ring. By contrast, the skew form `ad − bc` on `ℤ²` gives a nonzero
`H_T` is the zero ring.
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_subsingleton_mul :
    Subsingleton (HeisenbergAlgebra (LinearMap.mul ℤ ℤ) 1 1) :=
  heisenbergAlgebra_subsingleton_of_not_skew _ _ _ one_ne_zero one_ne_zero 1 1 (by simp)

/-- Outside FG's lattice regime: let `v` be a torsion vector,
with `n • v = 0` and `n ≠ 0` (a free abelian group has none but `0`). Then `x_v = 0`.
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_x_eq_zero_of_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {v : Λ}
    (hv : n • v = 0) : HeisenbergAlgebra.x B ħ D v = 0 := by
  let φ : Λ →+ HeisenbergAlgebra B ħ D :=
    AddMonoidHom.mk' (HeisenbergAlgebra.x B ħ D) fun u w => by
      have h := RingQuot.mkAlgHom_rel ℂ (s := HeisenbergAlgebra.Rel B ħ D)
        (Or.inl ⟨u, w, rfl, rfl⟩)
      simpa only [HeisenbergAlgebra.x, map_add] using h
  have h : (n : ℂ) • HeisenbergAlgebra.x B ħ D v = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    show n • φ v = 0
    rw [← map_nsmul, hv, map_zero]
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.2 hn)

/-- A value off FG's regime, where the form is `B / D` with `D ≠ 0`. At `D = 0` the real division
gives `B/0 = 0`, so `x_u x_v = x_v x_u` for every form
`B`, skew or not.
Catalogue: qt-def-heisenberg-algebra. -/
theorem heisenbergAlgebra_x_comm_D_zero (u v : Λ) :
    HeisenbergAlgebra.x B ħ 0 u * HeisenbergAlgebra.x B ħ 0 v =
      HeisenbergAlgebra.x B ħ 0 v * HeisenbergAlgebra.x B ħ 0 u := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := HeisenbergAlgebra.Rel B ħ 0) (Or.inr ⟨u, v, rfl, rfl⟩)
  simpa only [HeisenbergAlgebra.x, map_add, map_mul, AlgHom.commutes, Int.cast_zero, div_zero,
    Complex.ofReal_zero, zero_mul, map_zero, add_zero] using h

end ClusterAlgebra.HeisenbergRegime
