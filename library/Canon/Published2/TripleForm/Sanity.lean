import Canon.Published2.JohnsonQuotient
import Canon.Published2.TripleForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Tests for the invariant form on the third exterior power

The form vanishes on the subgroup `ω ∧ H` and is preserved by the isometries.  It is not zero: it
has the value `8` at `a₁ ∧ a₂ ∧ a₃` and `b₁ ∧ b₂ ∧ b₃` in genus three.
-/

namespace Published2.TripleFormTests

open Module exteriorPower JohnsonQuotient

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

/-- The formula for the form on products of vectors. -/
theorem tripleForm_ιMulti (Q : LinearMap.BilinForm R M) (g : ℕ) (u v : Fin 3 → M) :
    tripleForm Q g (ιMulti R 3 u) (ιMulti R 3 v) =
      4 * ((g : R) - 1) * Matrix.det (.of fun i j => Q (u i) (v j)) -
        Q (tripleContraction Q (ιMulti R 3 u)) (tripleContraction Q (ιMulti R 3 v)) := by
  simp only [tripleForm, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_apply_ιMulti, pairingDual_ιMulti_ιMulti, smul_eq_mul, LinearMap.compl₁₂_apply]
  rw [← Matrix.det_transpose]
  rfl

/-- In genus three the value at `a₁ ∧ a₂ ∧ a₃` and `b₁ ∧ b₂ ∧ b₃` is `8`. -/
theorem tripleForm_genus_three :
    tripleForm (Matrix.toBilin' (-Matrix.J (Fin 3) ℤ)) 3
      (ιMulti ℤ 3 fun i => Pi.single (.inl i) 1) (ιMulti ℤ 3 fun i => Pi.single (.inr i) 1) =
        8 := by
  rw [tripleForm_ιMulti, tripleContraction, alternatingMapLinearEquiv_apply_ιMulti,
    alternatingMapLinearEquiv_apply_ιMulti]
  decide

/-- In genus two the value at `a₁ ∧ a₂ ∧ b₂` and `b₁ ∧ a₂ ∧ b₂` is zero. -/
theorem tripleForm_genus_two :
    tripleForm (Matrix.toBilin' (-Matrix.J (Fin 2) ℤ)) 2
      (ιMulti ℤ 3 ![Pi.single (.inl 0) 1, Pi.single (.inl 1) 1, Pi.single (.inr 1) 1])
      (ιMulti ℤ 3 ![Pi.single (.inr 0) 1, Pi.single (.inl 1) 1, Pi.single (.inr 1) 1]) = 0 := by
  rw [tripleForm_ιMulti, tripleContraction, alternatingMapLinearEquiv_apply_ιMulti,
    alternatingMapLinearEquiv_apply_ιMulti]
  decide

/-- The contraction of a product of three vectors. -/
private theorem tripleContraction_ιMulti {Q : LinearMap.BilinForm R M} (hQ : Q.IsAlt) (x y z : M) :
    tripleContraction Q (ιMulti R 3 ![x, y, z]) =
      (2 * Q x y) • z + (2 * Q y z) • x + (2 * Q z x) • y := by
  rw [tripleContraction, alternatingMapLinearEquiv_apply_ιMulti]
  change (Q x y - Q y x) • z + (Q y z - Q z y) • x + (Q z x - Q x z) • y = _
  rw [← LinearMap.IsAlt.neg hQ x y, ← LinearMap.IsAlt.neg hQ y z, ← LinearMap.IsAlt.neg hQ z x]
  simp only [sub_neg_eq_add, two_mul]

/-- The basis `b` is symplectic for the form `Q`. -/
def IsSymplectic (Q : LinearMap.BilinForm R M) (b : Basis (ι ⊕ ι) R M) [DecidableEq ι] : Prop :=
  Q.IsAlt ∧ ∀ i j, Q (b (.inl i)) (b (.inl j)) = 0 ∧ Q (b (.inr i)) (b (.inr j)) = 0 ∧
    Q (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0

variable [DecidableEq ι] {Q : LinearMap.BilinForm R M} {b : Basis (ι ⊕ ι) R M}

/-- A vector in terms of its products with a symplectic basis. -/
private theorem sum_eq (hb : IsSymplectic Q b) (x : M) :
    ∑ i, (Q x (b (.inr i)) • b (.inl i) - Q x (b (.inl i)) • b (.inr i)) = x := by
  have h (y : ι ⊕ ι) : ∑ i, (Q (b y) (b (.inr i)) • b (.inl i) -
      Q (b y) (b (.inl i)) • b (.inr i)) = b y := by
    rcases y with j | j
    · simp [hb.2]
    · have h' (i : ι) : Q (b (.inr j)) (b (.inl i)) = -if i = j then 1 else 0 := by
        rw [← LinearMap.IsAlt.neg hb.1, (hb.2 i j).2.2]
      simp [hb.2, h']
  let f : M →ₗ[R] M := ∑ i, ((Q.flip (b (.inr i))).smulRight (b (.inl i)) -
    (Q.flip (b (.inl i))).smulRight (b (.inr i)))
  have hf : f = LinearMap.id := b.ext fun y => by simpa [f] using h y
  simpa [f] using LinearMap.congr_fun hf x

/-- The product of two vectors in terms of their products with a symplectic basis. -/
private theorem sum_mul_eq (hb : IsSymplectic Q b) (x y : M) :
    ∑ i, (Q (b (.inl i)) x * Q (b (.inr i)) y - Q (b (.inl i)) y * Q (b (.inr i)) x) = Q x y := by
  conv_rhs => rw [← sum_eq hb x]
  simp only [map_sum, map_sub, map_smul, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.IsAlt.neg hb.1 x (b (.inl i)), ← LinearMap.IsAlt.neg hb.1 x (b (.inr i))]
  ring

omit [DecidableEq ι] in
/-- The map `h ↦ h ∧ ω` in terms of products of vectors. -/
private theorem wedgeOmega_eq (h : M) :
    wedgeOmega b h = ∑ i, ιMulti R 3 ![h, b (.inl i), b (.inr i)] := by
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  change ExteriorAlgebra.ι R h * (omega b : ExteriorAlgebra R M) = _
  rw [omega, Submodule.coe_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ExteriorAlgebra.ιMulti_apply]

/-- The form **vanishes on the subgroup** `ω ∧ H`, so that it is a form on the quotient of `Λ³H`. -/
theorem tripleForm_wedgeOmega (hb : IsSymplectic Q b) (h : M) (η : ⋀[R]^3 M) :
    tripleForm Q (Fintype.card ι) (wedgeOmega b h) η = 0 := by
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext
    (f := tripleForm Q (Fintype.card ι) (wedgeOmega b h)) (g := 0) ?_) η
  ext v
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, v = ![x, y, z] :=
    ⟨v 0, v 1, v 2, by ext i; fin_cases i <;> rfl⟩
  have hC : ∑ i, tripleContraction Q (ιMulti R 3 ![h, b (.inl i), b (.inr i)]) =
      (2 * ((Fintype.card ι : R) - 1)) • h := by
    have h2 (i : ι) : tripleContraction Q (ιMulti R 3 ![h, b (.inl i), b (.inr i)]) =
        (2 : R) • h - (2 : R) • (Q h (b (.inr i)) • b (.inl i) - Q h (b (.inl i)) • b (.inr i)) := by
      rw [tripleContraction_ιMulti hb.1, (hb.2 i i).2.2, if_pos rfl,
        ← LinearMap.IsAlt.neg hb.1 h (b (.inr i))]
      module
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, sum_eq hb, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
    module
  have hd : ∑ i, Matrix.det (.of fun j k => Q (![h, b (.inl i), b (.inr i)] j) (![x, y, z] k)) =
      Q h x * Q y z - Q h y * Q x z + Q h z * Q x y := by
    rw [← sum_mul_eq hb x y, ← sum_mul_eq hb x z, ← sum_mul_eq hb y z]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.det_fin_three]
    ring
  simp only [LinearMap.compAlternatingMap_apply, wedgeOmega_eq, map_sum, LinearMap.sum_apply,
    tripleForm_ιMulti, Finset.sum_sub_distrib, ← Finset.mul_sum, hd]
  rw [← LinearMap.sum_apply, ← map_sum, hC, tripleContraction_ιMulti hb.1]
  simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
  rw [← LinearMap.IsAlt.neg hb.1 x z]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The form is **preserved by the isometries**. -/
theorem tripleForm_map (g : ℕ) {f : M →ₗ[R] M} (hf : ∀ x y, Q (f x) (f y) = Q x y)
    (ξ η : ⋀[R]^3 M) :
    tripleForm Q g (exteriorPower.map 3 f ξ) (exteriorPower.map 3 f η) = tripleForm Q g ξ η := by
  have hC (u : Fin 3 → M) : tripleContraction Q (ιMulti R 3 (f ∘ u)) =
      f (tripleContraction Q (ιMulti R 3 u)) := by
    rw [tripleContraction, alternatingMapLinearEquiv_apply_ιMulti,
      alternatingMapLinearEquiv_apply_ιMulti]
    simp [tripleContractionMap, hf]
  have h : (tripleForm Q g).compl₁₂ (exteriorPower.map 3 f) (exteriorPower.map 3 f) =
      tripleForm Q g := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun u =>
      exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_))
    simp [tripleForm_ιMulti, map_apply_ιMulti, hC, hf]
  exact LinearMap.congr_fun₂ h ξ η

end Published2.TripleFormTests
