/-
Tests for the quantum symmetric powers of the vector representation.
-/
import Canon.Lemmas.Links2.QuantumSymmetricPower.Intertwiners
import Canon.Lemmas.Links2.QuantumSymmetricPower.Irreducible
import Canon.Published2.QuantumSymmetricPower
import Canon.QuantumGroup.GlHighestWeight
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Sym.Card

/-!
# Tests for the quantum symmetric powers of the vector representation

* The generators on the monomials, and the dimension, which is the number of monomials.
* For `q` not a root of unity the representation is the simple module of highest weight
  `(n, 0, …, 0)`; at `q = i` the square is reducible.
* Degree `1` is the vector representation, and the product of polynomials in variables with
  `x_j x_i = q x_i x_j` for `i < j` is an intertwiner, on which Jimbo's R-matrix is the scalar `q`.
-/

namespace Published2.QuantumSymmetricPower.Sanity

open QuantumGroup

section Values

variable {k : Type*} [Field k] (q : kˣ) {N n : ℕ} (hq : q ^ 2 ≠ 1)

/-- Property. `K_μ` scales a monomial by `q ^ (μ, a)`. -/
theorem rep_K_single (μ : Fin N → ℤ) (a : Finset.finAntidiagonal N n) :
    rep q N n hq (Uq.K k q (glLattice N) μ) (Finsupp.single a 1) =
      ((q ^ ∑ i, μ i * a.1 i : kˣ) : k) • Finsupp.single a 1 := by
  rw [rep_K, torus_single, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul]

/-- A monomial in which a variable is exchanged, by its exponents. -/
theorem exchange_eq (i j : Fin N) (hij : i ≠ j) (a b : Finset.finAntidiagonal N n)
    (h : b.1 + Pi.single j 1 = a.1 + Pi.single i 1) :
    exchange q i j (Finsupp.single a 1) = qInt q (a.1 j) • Finsupp.single b 1 := by
  have hj : a.1 j ≠ 0 := by
    have := congrFun h j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at this
    omega
  rw [exchange_single q _ _ hj, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  refine Subtype.ext (funext fun l => ?_)
  have := congrFun h l
  have := single_le hj l
  simp only [replace, Pi.add_apply, Pi.sub_apply] at *
  omega

/-- Property. `E_i x^a = [a_(i+1)] x^b` for the exponents `b` with `x_(i+1) x^b = x_i x^a`. -/
theorem rep_E_single (i : Fin (N - 1)) (a b : Finset.finAntidiagonal N n)
    (h : b.1 + Pi.single ⟨i + 1, by have := i.isLt; omega⟩ 1 =
      a.1 + Pi.single ⟨i, by have := i.isLt; omega⟩ 1) :
    rep q N n hq (Uq.E k q (glLattice N) i) (Finsupp.single a 1) =
      qInt q (a.1 ⟨i + 1, by have := i.isLt; omega⟩) • Finsupp.single b 1 := by
  rw [rep_E]
  exact exchange_eq q _ _ (by simp [Fin.ext_iff]) a b h

/-- Property. `F_i x^a = [a_i] x^b` for the exponents `b` with `x_i x^b = x_(i+1) x^a`. -/
theorem rep_F_single (i : Fin (N - 1)) (a b : Finset.finAntidiagonal N n)
    (h : b.1 + Pi.single ⟨i, by have := i.isLt; omega⟩ 1 =
      a.1 + Pi.single ⟨i + 1, by have := i.isLt; omega⟩ 1) :
    rep q N n hq (Uq.F k q (glLattice N) i) (Finsupp.single a 1) =
      qInt q (a.1 ⟨i, by have := i.isLt; omega⟩) • Finsupp.single b 1 := by
  rw [rep_F]
  exact exchange_eq q _ _ (by simp [Fin.ext_iff]) a b h

/-- Property. Over `U_q(sl_N)` the generator `K_i` scales `x^a` by `q ^ (a_i - a_(i+1))`. -/
theorem slRep_K_single (i : Fin (N - 1)) (a : Finset.finAntidiagonal N n) :
    slRep q N n hq (Uq.K k q (RootDatum.rootLattice (glCartan N)) (Finsupp.single i 1))
        (Finsupp.single a 1) =
      ((q ^ ((a.1 ⟨i, by have := i.isLt; omega⟩ : ℤ) - a.1 ⟨i + 1, by have := i.isLt; omega⟩) :
        kˣ) : k) • Finsupp.single a 1 := by
  rw [slRep_K, torus_single, sum_single_sub_single _ _ fun l => (a.1 l : ℤ), Finsupp.smul_single,
    smul_eq_mul, mul_one, one_mul]

/-- Property. The dimension is the number of monomials of degree `n` in `N` variables. -/
theorem finrank_eq :
    Module.finrank k (Finset.finAntidiagonal N n →₀ k) = (N + n - 1).choose n := by
  have h : Finset.finAntidiagonal N n = Finset.piAntidiag Finset.univ n := by
    ext
    simp
  have h' := congrArg Finset.card (Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin N)) n)
  rw [Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin] at h'
  rw [Module.finrank_finsupp_self, Fintype.card_coe, h, ← h']

end Values

/-- Property. For `q` not a root of unity it is the simple highest weight module of weight
`(n, 0, …, 0)`. -/
theorem isGlHighestWeightModule {k : Type*} [Field k] (q : kˣ) (N n : ℕ) (hN : 0 < N)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    IsGlHighestWeightModule q (Pi.single ⟨0, hN⟩ (n : ℤ))
      { V := Finset.finAntidiagonal N n →₀ k, ρ := rep q N n (hq 2 two_pos) } where
  irreducible := isIrreducible hq hN
  exists_highest := by
    refine ⟨Finsupp.single (top hN n) 1, by simp, fun i => ?_, fun j => ?_⟩
    · rw [rep_E]
      exact exchange_single_of_eq_zero q _ _ (by simp [top, Fin.ext_iff]) 1
    · rw [rep_K, torus_single, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul,
        ← Units.val_zpow_eq_zpow_val]
      congr 3
      simp [top, Pi.single_apply, eq_comm]

/-- The exponents of the product of the two variables. -/
def mixed : Finset.finAntidiagonal 2 2 :=
  ⟨![1, 1], by simp⟩

/-- If `[2] = 0`, the product of the two variables is no term of an exchange. -/
theorem exchange_apply_mixed {k : Type*} [Field k] {q : kˣ} (h2 : qInt q 2 = 0) {i j : Fin 2}
    (hij : i ≠ j) (x : Finset.finAntidiagonal 2 2 →₀ k) : exchange q i j x mixed = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | single a c =>
    by_cases h : a.1 j = 0
    · rw [exchange_single_of_eq_zero q i j h, Finsupp.zero_apply]
    · rw [exchange_single q i j h, Finsupp.single_apply]
      split_ifs with e
      · have := replace_add i j a h j
        have hm : mixed.1 j = 1 := by fin_cases j <;> rfl
        rw [e, hm, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at this
        rw [show a.1 j = 2 from this.symm, Nat.cast_ofNat, h2, mul_zero]
      · rfl

/-- Example. At `q = i`, where `[2] = 0`, the square of the vector representation of `U_q(gl_2)` is
reducible: the squares of the two variables span an invariant subspace. -/
theorem not_isIrreducible_at_I (hq : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 2 ≠ 1) :
    ¬ Hopf.IsIrreducibleRep (rep (Units.mk0 Complex.I Complex.I_ne_zero) 2 2 hq) := by
  have h2 : qInt (Units.mk0 Complex.I Complex.I_ne_zero) 2 = 0 := by
    rw [qInt_two]
    simp
  have h : ∀ u, ∃ c : ℂ, ∀ x,
      rep (Units.mk0 Complex.I Complex.I_ne_zero) 2 2 hq u x mixed = c * x mixed := fun u => by
    induction u using Uq.induction_on with
    | algebraMap r => exact ⟨r, fun x => by simp [Module.algebraMap_end_apply]⟩
    | E i =>
      exact ⟨0, fun x => by
        rw [rep_E, exchange_apply_mixed h2 (by simp), zero_mul]⟩
    | F i =>
      exact ⟨0, fun x => by
        rw [rep_F, exchange_apply_mixed h2 (by simp), zero_mul]⟩
    | K μ => exact ⟨_, fun x => by rw [rep_K, torus_apply]⟩
    | add u v hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨d, hd⟩ := hv
      exact ⟨c + d, fun x => by
        rw [map_add, LinearMap.add_apply, Finsupp.add_apply, hc, hd, add_mul]⟩
    | mul u v hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨d, hd⟩ := hv
      exact ⟨c * d, fun x => by rw [map_mul, Module.End.mul_apply, hc, hd, mul_assoc]⟩
  rintro ⟨-, hW⟩
  rcases hW (LinearMap.ker (Finsupp.lapply mixed)) fun u w hw => by
      obtain ⟨c, hc⟩ := h u
      rw [LinearMap.mem_ker, Finsupp.lapply_apply] at hw ⊢
      rw [hc, hw, mul_zero] with e | e
  · have : Finsupp.single (top two_pos 2) 1 ∈ LinearMap.ker
        (Finsupp.lapply (R := ℂ) (M := ℂ) mixed) := by
      rw [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_apply, if_neg]
      exact fun h => absurd (congrFun (congrArg Subtype.val h) 1) (by decide)
    rw [e, Submodule.mem_bot, Finsupp.single_eq_zero] at this
    exact one_ne_zero this
  · have : Finsupp.single mixed 1 ∈ LinearMap.ker (Finsupp.lapply (R := ℂ) (M := ℂ) mixed) :=
      e ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_eq_same] at this
    exact one_ne_zero this

section Product

variable {k : Type*} [Field k] (q : kˣ) {N : ℕ} (m n : ℕ) (hq : q ^ 2 ≠ 1)

/-- Property. Degree `1` is the vector representation: the basis vectors are the variables. -/
theorem vector_rep : Hopf.IsRepHom (glVectorRep q N hq) (rep q N 1 hq)
    (vectorEquiv : (Fin N → k) ≃ₗ[k] (Finset.finAntidiagonal N 1 →₀ k)) :=
  isRepHom_vectorEquiv q hq

/-- Property. The product of polynomials in variables with `x_j x_i = q x_i x_j` for `i < j` is a
homomorphism of representations. -/
theorem product_rep : Hopf.IsRepHom (Hopf.tensorRep (rep q N m hq) (rep q N n hq))
    (rep q N (m + n) hq) (TensorProduct.lift (product (N := N) (m := m) (n := n) q)) :=
  isRepHom_product q m n hq

/-- Property. On the products of two variables Jimbo's R-matrix is the scalar `q`. -/
theorem product_jimboRMatrix :
    TensorProduct.lift (product (N := N) (m := 1) (n := 1) q) ∘ₗ
        TensorProduct.map vectorEquiv.toLinearMap vectorEquiv.toLinearMap ∘ₗ jimboRMatrix q N =
      (q : k) • TensorProduct.lift (product (N := N) (m := 1) (n := 1) q) ∘ₗ
        TensorProduct.map vectorEquiv.toLinearMap vectorEquiv.toLinearMap :=
  product_comp_jimboRMatrix q

end Product

end Published2.QuantumSymmetricPower.Sanity
