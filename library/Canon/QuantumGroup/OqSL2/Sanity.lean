import Canon.QuantumGroup.OqSL2
import Canon.QuantumGroup.OqSL.Sanity
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the quantum coordinate ring `O_q(SL(2))`

The defining relations of `QuantumGroup.OqSL2 R q`, its universal property, its basis of ordered
monomials, the distinctness of its generators, its characters, and the classical limit `q = 1`,
where it is the coordinate ring of the group `SL(2)`.  Kashiwara's canonical basis: it is a basis,
its elements and non-elements, its description by sorted words, and its positivity for the
product.  The Hopf algebra structure: the values of the comultiplication, the counit and the
antipode on the generators, the positivity of the canonical basis for the coproduct, the duality
between the comultiplication and the multiplication of matrices, and the square of the antipode.
The transposition `r`, which exchanges `b` and `c`: it is an involution of the algebra and an
anti-morphism of coalgebras.  The values of the co-R-matrix on the generators: they satisfy the
relation of a co-R-matrix with the product.  The algebra is `O_q(SL(n))` for `n = 2`, and the
algebra `QuantumSLTwo` presented by the same relations.
-/

namespace QuantumGroup

namespace OqSL2Test

open OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-! ### The defining relations -/

/-- The relation `c a = q a c`. -/
theorem c_mul_a_eq : (c * a : OqSL2 R q) = q • (a * c) := c_mul_a

/-- The relation `d b = q b d`. -/
theorem d_mul_b_eq : (d * b : OqSL2 R q) = q • (b * d) := d_mul_b

/-- The relation `b a = q a b`. -/
theorem b_mul_a_eq : (b * a : OqSL2 R q) = q • (a * b) := b_mul_a

/-- The relation `d c = q c d`. -/
theorem d_mul_c_eq : (d * c : OqSL2 R q) = q • (c * d) := d_mul_c

/-- The relation `b c = c b`. -/
theorem b_mul_c_eq : (b * c : OqSL2 R q) = c * b := b_mul_c

/-- The quantum determinant relation `a d - q⁻¹ b c = 1`. -/
theorem a_mul_d_sub_eq : (a * d - q⁻¹ • (b * c) : OqSL2 R q) = 1 := a_mul_d_sub

/-- The quantum determinant relation `d a - q c b = 1`. -/
theorem d_mul_a_sub_eq : (d * a - q • (c * b) : OqSL2 R q) = 1 := d_mul_a_sub

/-- The generators `a` and `d` do not commute in general: `a d - d a = (q⁻¹ - q) b c`. -/
theorem a_mul_d_sub_d_mul_a :
    (a * d - d * a : OqSL2 R q) = ((q⁻¹ : Rˣ) - (q : R)) • (b * c) := by
  rw [a_mul_d, d_mul_a, b_mul_c, sub_smul, Units.smul_def, Units.smul_def]
  abel

/-- The relations in the form of the source, whose algebra `O_{q²}(SL(2))` has the square of a
unit `s` as parameter: `c a = s² a c`, `b a = s² a b`, `a d - s⁻² b c = 1`, `d a - s² c b = 1`. -/
theorem relations_sq (s : Rˣ) :
    (c * a : OqSL2 R (s ^ 2)) = (s : R) ^ 2 • (a * c) ∧
      (b * a : OqSL2 R (s ^ 2)) = (s : R) ^ 2 • (a * b) ∧
      (a * d - ((s⁻¹ : Rˣ) : R) ^ 2 • (b * c) : OqSL2 R (s ^ 2)) = 1 ∧
      (d * a - (s : R) ^ 2 • (c * b) : OqSL2 R (s ^ 2)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [c_mul_a, Units.smul_def, Units.val_pow_eq_pow_val]
  · rw [b_mul_a, Units.smul_def, Units.val_pow_eq_pow_val]
  · rw [← a_mul_d_sub (q := s ^ 2), Units.smul_def, ← inv_pow, Units.val_pow_eq_pow_val]
  · rw [← d_mul_a_sub (q := s ^ 2), Units.smul_def, Units.val_pow_eq_pow_val]

/-! ### The universal property -/

/-- The universal property: four elements of an algebra that satisfy the seven relations are the
images of the generators under exactly one algebra map. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra R B] (a' b' c' d' : B)
    (hca : c' * a' = q • (a' * c')) (hdb : d' * b' = q • (b' * d'))
    (hba : b' * a' = q • (a' * b')) (hdc : d' * c' = q • (c' * d')) (hbc : b' * c' = c' * b')
    (had : a' * d' - q⁻¹ • (b' * c') = 1) (hda : d' * a' - q • (c' * b') = 1) :
    ∃! f : OqSL2 R q →ₐ[R] B, f a = a' ∧ f b = b' ∧ f c = c' ∧ f d = d' := by
  refine ⟨lift q a' b' c' d' hca hdb hba hdc hbc had hda, by simp, ?_⟩
  rintro f ⟨ha, hb, hc, hd⟩
  exact algHom_ext (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd])

/-! ### The basis of ordered monomials -/

/-- The monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ (m + 1) b ^ n` are linearly independent. -/
theorem linearIndependent_monomials :
    LinearIndependent R (Sum.elim
      (fun p : ℕ × ℕ × ℕ => (c ^ p.1 * a ^ p.2.1 * b ^ p.2.2 : OqSL2 R q))
      (fun p : ℕ × ℕ × ℕ => c ^ p.1 * d ^ (p.2.1 + 1) * b ^ p.2.2)) :=
  linearIndependent_monomial

/-- The monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ (m + 1) b ^ n` span `O_q(SL(2))`. -/
theorem span_monomials :
    Submodule.span R (Set.range (Sum.elim
      (fun p : ℕ × ℕ × ℕ => (c ^ p.1 * a ^ p.2.1 * b ^ p.2.2 : OqSL2 R q))
      (fun p : ℕ × ℕ × ℕ => c ^ p.1 * d ^ (p.2.1 + 1) * b ^ p.2.2))) = ⊤ :=
  span_monomial

/-! ### Nondegeneracy -/

/-- Over a nontrivial ring the algebra `O_q(SL(2))` is nontrivial. -/
theorem one_ne_zero_of_nontrivial [Nontrivial R] : (1 : OqSL2 R q) ≠ 0 := by
  have h := (monomialBasis R q).ne_zero (Sum.inl (0, 0, 0))
  rwa [monomialBasis_inl, pow_zero, pow_zero, pow_zero, mul_one, mul_one] at h

/-- The scalars embed in `O_q(SL(2))`. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (OqSL2 R q)) := by
  intro r s h
  have h1 : (monomialBasis R q).repr (r • monomialBasis R q (Sum.inl (0, 0, 0))) =
      (monomialBasis R q).repr (s • monomialBasis R q (Sum.inl (0, 0, 0))) := by
    rw [monomialBasis_inl, pow_zero, pow_zero, pow_zero, mul_one, mul_one,
      ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, h]
  have h2 := congrArg (fun f => f (Sum.inl (0, 0, 0))) h1
  simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] using h2

/-- Over a nontrivial ring the four generators are pairwise distinct. -/
theorem generators_pairwise_ne [Nontrivial R] :
    (a : OqSL2 R q) ≠ b ∧ (a : OqSL2 R q) ≠ c ∧ (a : OqSL2 R q) ≠ d ∧ (b : OqSL2 R q) ≠ c ∧
      (b : OqSL2 R q) ≠ d ∧ (c : OqSL2 R q) ≠ d := by
  have ha : monomialBasis R q (Sum.inl (0, 1, 0)) = a := by simp [monomialBasis_inl]
  have hb : monomialBasis R q (Sum.inl (0, 0, 1)) = b := by simp [monomialBasis_inl]
  have hc : monomialBasis R q (Sum.inl (1, 0, 0)) = c := by simp [monomialBasis_inl]
  have hd : monomialBasis R q (Sum.inr (0, 0, 0)) = d := by simp [monomialBasis_inr]
  have hinj := (monomialBasis R q).injective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ha, ← hb]; exact fun h => by simpa using hinj h
  · rw [← ha, ← hc]; exact fun h => by simpa using hinj h
  · rw [← ha, ← hd]; exact fun h => by simpa using hinj h
  · rw [← hb, ← hc]; exact fun h => by simpa using hinj h
  · rw [← hb, ← hd]; exact fun h => by simpa using hinj h
  · rw [← hc, ← hd]; exact fun h => by simpa using hinj h

/-- The generators `a` and `b` commute exactly when `q = 1`. -/
theorem b_mul_a_eq_a_mul_b_iff : (b * a : OqSL2 R q) = a * b ↔ q = 1 := by
  constructor
  · intro h
    rw [b_mul_a] at h
    have hv : monomialBasis R q (Sum.inl (0, 1, 1)) = a * b := by simp [monomialBasis_inl]
    rw [← hv, Units.smul_def] at h
    have h1 := congrArg (fun x => (monomialBasis R q).repr x (Sum.inl (0, 1, 1))) h
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at h1
    exact Units.ext h1
  · rintro rfl
    rw [b_mul_a, one_smul]

/-! ### Characters -/

/-- Every unit `t` of the ground ring gives a character `a ↦ t`, `b, c ↦ 0`, `d ↦ t⁻¹`: the
diagonal torus of the quantum group. -/
theorem exists_diagonal_character (t : Rˣ) :
    ∃ φ : OqSL2 R q →ₐ[R] R, φ a = t ∧ φ b = 0 ∧ φ c = 0 ∧ φ d = (t⁻¹ : Rˣ) :=
  ⟨lift q (t : R) 0 0 ((t⁻¹ : Rˣ) : R) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp), by simp⟩

/-- Over a field with `q² ≠ 1` the algebra is far from commutative: every character kills `b`
and `c`, so the characters are exactly the points of the diagonal torus. -/
theorem character_diagonal {K : Type*} [Field K] {q : Kˣ} (hq : (q : K) ^ 2 ≠ 1)
    (φ : OqSL2 K q →ₐ[K] K) : φ b = 0 ∧ φ c = 0 ∧ φ a * φ d = 1 := by
  have h1 := congrArg φ (c_mul_a (R := K) (q := q))
  have h3 := congrArg φ (b_mul_a (R := K) (q := q))
  have h6 := congrArg φ (a_mul_d_sub (R := K) (q := q))
  have h7 := congrArg φ (d_mul_a_sub (R := K) (q := q))
  simp only [map_mul, map_sub, map_smul, map_one, Units.smul_def, smul_eq_mul] at h1 h3 h6 h7
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hq1 : (q : K) ≠ 1 := fun h => hq (by rw [h, one_pow])
  have hinv : ((q⁻¹ : Kˣ) : K) = (q : K)⁻¹ := Units.val_inv_eq_inv_val q
  rw [hinv] at h6
  have hbc : φ b * φ c = 0 := by
    have e : ((q : K) ^ 2 - 1) * (φ b * φ c) = 0 := by
      have e6 : (q : K) * (φ a * φ d) - φ b * φ c = q := by
        have := congrArg (fun x => (q : K) * x) h6
        simp only [mul_sub, mul_one] at this
        rwa [← mul_assoc (q : K) (q : K)⁻¹, mul_inv_cancel₀ hq0, one_mul] at this
      linear_combination e6 - (q : K) * h7
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (sub_eq_zero.mp h) hq
    · exact h
  have had : φ a * φ d = 1 := by rw [hbc, mul_zero, sub_zero] at h6; exact h6
  have ha : φ a ≠ 0 := fun h => by rw [h, zero_mul] at had; exact zero_ne_one had
  have hab : φ a * φ b = 0 := by
    have e : ((q : K) - 1) * (φ a * φ b) = 0 := by linear_combination -h3
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (sub_eq_zero.mp h) hq1
    · exact h
  have hac : φ a * φ c = 0 := by
    have e : ((q : K) - 1) * (φ a * φ c) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (sub_eq_zero.mp h) hq1
    · exact h
  exact ⟨(mul_eq_zero.mp hab).resolve_left ha, (mul_eq_zero.mp hac).resolve_left ha, had⟩

/-! ### The classical limit -/

/-- At `q = 1` the algebra is commutative. -/
theorem mul_comm_of_one (x y : OqSL2 R 1) : x * y = y * x := by
  have gen : ∀ g : OqSL2 R 1, g * a = a * g → g * b = b * g → g * c = c * g → g * d = d * g →
      ∀ y, g * y = y * g := by
    intro g ha hb hc hd y
    induction y using induction_on with
    | algebraMap r => exact (Algebra.commutes r g).symm
    | a => exact ha
    | b => exact hb
    | c => exact hc
    | d => exact hd
    | add y z hy hz => rw [mul_add, add_mul, hy, hz]
    | mul y z hy hz => rw [← mul_assoc, hy, mul_assoc, hz, mul_assoc]
  have hca : (c * a : OqSL2 R 1) = a * c := by rw [c_mul_a, one_smul]
  have hdb : (d * b : OqSL2 R 1) = b * d := by rw [d_mul_b, one_smul]
  have hba : (b * a : OqSL2 R 1) = a * b := by rw [b_mul_a, one_smul]
  have hdc : (d * c : OqSL2 R 1) = c * d := by rw [d_mul_c, one_smul]
  have hbc : (b * c : OqSL2 R 1) = c * b := b_mul_c
  have had : (a * d : OqSL2 R 1) = d * a := by
    rw [a_mul_d, d_mul_a, inv_one, one_smul]
  induction x using induction_on generalizing y with
  | algebraMap r => exact Algebra.commutes r y
  | a => exact gen a rfl hba.symm hca.symm had y
  | b => exact gen b hba rfl hbc hdb.symm y
  | c => exact gen c hca hbc.symm rfl hdc.symm y
  | d => exact gen d had.symm hdb hdc rfl y
  | add x z hx hz => rw [add_mul, mul_add, hx, hz]
  | mul x z hx hz => rw [mul_assoc, hz, ← mul_assoc, hx, mul_assoc]

/-- At `q = 1` the characters are the points of the group `SL(2)`: every matrix of determinant
one is the matrix of values of exactly one character. -/
theorem existsUnique_point (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    ∃! φ : OqSL2 R 1 →ₐ[R] R, φ a = M 0 0 ∧ φ b = M 0 1 ∧ φ c = M 1 0 ∧ φ d = M 1 1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.det_coe
  refine ⟨lift 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) (by rw [one_smul, mul_comm])
    (by rw [one_smul, mul_comm]) (by rw [one_smul, mul_comm]) (by rw [one_smul, mul_comm])
    (mul_comm _ _) (by rw [inv_one, one_smul]; exact hdet)
    (by rw [one_smul, mul_comm (M 1 1), mul_comm (M 1 0)]; exact hdet), by simp, ?_⟩
  rintro φ ⟨ha, hb, hc, hd⟩
  exact algHom_ext (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd])

/-- At `q = 1` the matrix of values of a character has determinant one. -/
theorem det_point (φ : OqSL2 R 1 →ₐ[R] R) : Matrix.det !![φ a, φ b; φ c, φ d] = 1 := by
  have h := congrArg φ (a_mul_d_sub (R := R) (q := 1))
  rw [Matrix.det_fin_two_of]
  simpa using h

/-! ### Kashiwara's canonical basis -/

/-- The canonical basis is the family of the ordered monomials `c ^ l a ^ m b ^ n` and
`c ^ l d ^ (m + 1) b ^ n`, which is a basis by the two tests on these monomials above. -/
theorem kashiwaraBasis_eq_range :
    kashiwaraBasis R q = Set.range (Sum.elim
      (fun p : ℕ × ℕ × ℕ => (c ^ p.1 * a ^ p.2.1 * b ^ p.2.2 : OqSL2 R q))
      (fun p : ℕ × ℕ × ℕ => c ^ p.1 * d ^ (p.2.1 + 1) * b ^ p.2.2)) := by
  ext x
  constructor
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · exact ⟨Sum.inl (l, m, n), rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact ⟨Sum.inr (l, k, n), rfl⟩
  · rintro ⟨⟨l, m, n⟩ | ⟨l, m, n⟩, rfl⟩
    · exact Or.inl ⟨l, m, n, rfl⟩
    · exact Or.inr ⟨l, m + 1, n, Nat.le_add_left 1 m, rfl⟩

/-- The elements of the canonical basis are linearly independent. -/
theorem linearIndependent_kashiwaraBasis :
    LinearIndependent R (fun x : kashiwaraBasis R q => (x : OqSL2 R q)) := by
  rw [kashiwaraBasis_eq_range]
  exact linearIndependent_monomials.linearIndepOn_id

/-- The canonical basis spans `O_q(SL(2))`. -/
theorem span_kashiwaraBasis : Submodule.span R (kashiwaraBasis R q) = ⊤ := by
  rw [kashiwaraBasis_eq_range]
  exact span_monomials

/-- The unit is an element of the canonical basis. -/
theorem one_mem_kashiwaraBasis : (1 : OqSL2 R q) ∈ kashiwaraBasis R q :=
  Or.inl ⟨0, 0, 0, by simp⟩

/-- The four generators are elements of the canonical basis. -/
theorem generators_mem_kashiwaraBasis :
    (a : OqSL2 R q) ∈ kashiwaraBasis R q ∧ (b : OqSL2 R q) ∈ kashiwaraBasis R q ∧
      (c : OqSL2 R q) ∈ kashiwaraBasis R q ∧ (d : OqSL2 R q) ∈ kashiwaraBasis R q :=
  ⟨Or.inl ⟨0, 1, 0, by simp⟩, Or.inl ⟨0, 0, 1, by simp⟩, Or.inl ⟨1, 0, 0, by simp⟩,
    Or.inr ⟨0, 1, 0, le_rfl, by simp⟩⟩

/-- Every power of `d` is an element of the canonical basis. -/
theorem d_pow_mem_kashiwaraBasis (m : ℕ) : (d ^ m : OqSL2 R q) ∈ kashiwaraBasis R q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl ⟨0, 0, 0, by simp⟩
  · exact Or.inr ⟨0, m, 0, hm, by simp⟩

/-- The products `c b` and `b c`, which are equal, are an element of the canonical basis. -/
theorem c_mul_b_mem_kashiwaraBasis :
    (c * b : OqSL2 R q) ∈ kashiwaraBasis R q ∧ (b * c : OqSL2 R q) ∈ kashiwaraBasis R q := by
  have h : (c * b : OqSL2 R q) ∈ kashiwaraBasis R q := Or.inl ⟨1, 0, 1, by simp⟩
  exact ⟨h, by rw [b_mul_c]; exact h⟩

/-- A scalar multiple `r x` of an element `x` of the canonical basis is again an element of the
canonical basis only if `r = 1`, over a nontrivial ring. -/
theorem eq_one_of_smul_mem_kashiwaraBasis [Nontrivial R] {r : R} {x : OqSL2 R q}
    (hx : x ∈ kashiwaraBasis R q) (h : r • x ∈ kashiwaraBasis R q) : r = 1 := by
  rw [kashiwaraBasis_eq_range] at hx h
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, hj⟩ := h
  have hi : ∀ k, Sum.elim (fun p : ℕ × ℕ × ℕ => (c ^ p.1 * a ^ p.2.1 * b ^ p.2.2 : OqSL2 R q))
      (fun p : ℕ × ℕ × ℕ => c ^ p.1 * d ^ (p.2.1 + 1) * b ^ p.2.2) k = monomialBasis R q k := by
    intro k
    rw [coe_monomialBasis]
    rfl
  rw [hi, hi] at hj
  have h1 := congrArg (fun y => (monomialBasis R q).repr y j) hj
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at h1
  by_cases hij : i = j
  · subst hij
    simpa using h1.symm
  · rw [Finsupp.single_eq_of_ne (Ne.symm hij)] at h1
    exact absurd h1 one_ne_zero

/-- Zero is not an element of the canonical basis, over a nontrivial ring. -/
theorem zero_notMem_kashiwaraBasis [Nontrivial R] : (0 : OqSL2 R q) ∉ kashiwaraBasis R q := by
  intro h
  have h1 : (0 : R) • (1 : OqSL2 R q) ∈ kashiwaraBasis R q := by rwa [zero_smul]
  exact zero_ne_one (eq_one_of_smul_mem_kashiwaraBasis one_mem_kashiwaraBasis h1)

/-- The order of the factors matters: `a c = q⁻¹ c a` is an element of the canonical basis
only for `q = 1`, over a nontrivial ring. -/
theorem a_mul_c_mem_kashiwaraBasis_iff [Nontrivial R] :
    (a * c : OqSL2 R q) ∈ kashiwaraBasis R q ↔ q = 1 := by
  have hca : (c * a : OqSL2 R q) ∈ kashiwaraBasis R q := Or.inl ⟨1, 1, 0, by simp⟩
  constructor
  · intro h
    rw [a_mul_c, Units.smul_def] at h
    have h1 := eq_one_of_smul_mem_kashiwaraBasis hca h
    exact inv_eq_one.mp (Units.ext h1)
  · rintro rfl
    rw [a_mul_c, inv_one, one_smul]
    exact hca

/-- The product `a d = 1 + q⁻¹ c b` of two elements of the canonical basis is not an element of
the canonical basis, over a nontrivial ring. -/
theorem a_mul_d_notMem_kashiwaraBasis [Nontrivial R] :
    (a * d : OqSL2 R q) ∉ kashiwaraBasis R q := by
  intro h
  rw [kashiwaraBasis_eq_range] at h
  obtain ⟨j, hj⟩ := h
  have hi : ∀ k, Sum.elim (fun p : ℕ × ℕ × ℕ => (c ^ p.1 * a ^ p.2.1 * b ^ p.2.2 : OqSL2 R q))
      (fun p : ℕ × ℕ × ℕ => c ^ p.1 * d ^ (p.2.1 + 1) * b ^ p.2.2) k = monomialBasis R q k := by
    intro k
    rw [coe_monomialBasis]
    rfl
  have h1 : (1 : OqSL2 R q) = monomialBasis R q (Sum.inl (0, 0, 0)) := by
    simp [monomialBasis_inl]
  have hcb : (c * b : OqSL2 R q) = monomialBasis R q (Sum.inl (1, 0, 1)) := by
    simp [monomialBasis_inl]
  rw [hi, a_mul_d, h1, hcb, Units.smul_def] at hj
  have e0 := congrArg (fun y => (monomialBasis R q).repr y (Sum.inl (0, 0, 0))) hj
  have e1 := congrArg (fun y => (monomialBasis R q).repr y (Sum.inl (1, 0, 1))) hj
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.add_apply, Finsupp.single_eq_same] at e0 e1
  have hne : (Sum.inl (1, 0, 1) : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) ≠ Sum.inl (0, 0, 0) := by simp
  rw [Finsupp.single_eq_of_ne hne.symm, add_zero] at e0
  rw [Finsupp.single_eq_of_ne hne, zero_add] at e1
  by_cases hj0 : j = Sum.inl (0, 0, 0)
  · rw [hj0, Finsupp.single_eq_of_ne hne] at e1
    exact (q⁻¹).ne_zero e1.symm
  · rw [Finsupp.single_eq_of_ne (Ne.symm hj0)] at e0
    exact one_ne_zero e0.symm

/-- Positivity for the product: the product of two elements of the canonical basis is a
combination of elements of the basis with coefficients in the subsemiring of `R` generated by
`q` and `q⁻¹`, the image of the Laurent polynomials in `q` with natural coefficients. -/
theorem mul_mem_span_kashiwaraBasis {x y : OqSL2 R q} (hx : x ∈ kashiwaraBasis R q)
    (hy : y ∈ kashiwaraBasis R q) :
    x * y ∈ Submodule.span (Subsemiring.closure {(q : R), ((q⁻¹ : Rˣ) : R)})
      (kashiwaraBasis R q) :=
  OqSL2.mul_mem_span_kashiwaraBasis _ (Subsemiring.subset_closure (by simp))
    (Subsemiring.subset_closure (by simp)) hx (Submodule.subset_span hy)

/-- Examples of positive expansions: `a d = 1 + q⁻¹ c b`, `d a = 1 + q c b` and
`a c = q⁻¹ c a`, where `1`, `c b` and `c a` are elements of the canonical basis. -/
theorem a_mul_d_eq_and_d_mul_a_eq_and_a_mul_c_eq :
    (a * d : OqSL2 R q) = 1 + q⁻¹ • (c * b) ∧ (d * a : OqSL2 R q) = 1 + q • (c * b) ∧
      (a * c : OqSL2 R q) = q⁻¹ • (c * a) :=
  ⟨a_mul_d, d_mul_a, a_mul_c⟩

/-- The canonical basis consists of the words of sorted sequences of signs: the products, with
the larger indices first, of the generators `a`, `b`, `c`, `d` attached to the pairs `(1, 1)`,
`(1, -1)`, `(-1, 1)`, `(-1, -1)` of signs `(η j, μ j)`, for a decreasing sequence `η` and an
increasing sequence `μ` of signs of the same length. -/
theorem mem_kashiwaraBasis_iff_exists_sorted (x : OqSL2 R q) :
    x ∈ kashiwaraBasis R q ↔ ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧
      (List.ofFn fun j => if η j = 1 then (if μ j = 1 then (a : OqSL2 R q) else b)
        else if μ j = 1 then c else d).reverse.prod = x := by
  constructor
  · intro hx
    obtain ⟨n, η, μ, hη, hμ, rfl⟩ := exists_signWord_eq_of_mem_kashiwaraBasis hx
    exact ⟨n, η, μ, hη, hμ, (signWord_eq_prod_ite η μ).symm⟩
  · rintro ⟨n, η, μ, hη, hμ, rfl⟩
    rw [← signWord_eq_prod_ite]
    exact signWord_mem_kashiwaraBasis hη hμ

/-! ### The Hopf algebra structure -/

section Hopf

open scoped TensorProduct

open MulOpposite

/-- The comultiplication of the four generators: the matrix of generators goes to the product
of two copies of itself. -/
theorem comul_generators :
    Coalgebra.comul (R := R) (a : OqSL2 R q) = a ⊗ₜ a + b ⊗ₜ c ∧
      Coalgebra.comul (R := R) (b : OqSL2 R q) = a ⊗ₜ b + b ⊗ₜ d ∧
      Coalgebra.comul (R := R) (c : OqSL2 R q) = c ⊗ₜ a + d ⊗ₜ c ∧
      Coalgebra.comul (R := R) (d : OqSL2 R q) = c ⊗ₜ b + d ⊗ₜ d :=
  ⟨comul_a, comul_b, comul_c, comul_d⟩

/-- The counit of the four generators: the identity matrix. -/
theorem counit_generators :
    Coalgebra.counit (R := R) (a : OqSL2 R q) = 1 ∧
      Coalgebra.counit (R := R) (b : OqSL2 R q) = 0 ∧
      Coalgebra.counit (R := R) (c : OqSL2 R q) = 0 ∧
      Coalgebra.counit (R := R) (d : OqSL2 R q) = 1 :=
  ⟨counit_a, counit_b, counit_c, counit_d⟩

/-- The antipode of the four generators: `S a = d`, `S b = -q b`, `S c = -q⁻¹ c`, `S d = a`. -/
theorem antipode_generators :
    HopfAlgebra.antipode R (a : OqSL2 R q) = d ∧
      HopfAlgebra.antipode R (b : OqSL2 R q) = -(q • b) ∧
      HopfAlgebra.antipode R (c : OqSL2 R q) = -(q⁻¹ • c) ∧
      HopfAlgebra.antipode R (d : OqSL2 R q) = a :=
  ⟨congrArg unop antipode_a, congrArg unop antipode_b, congrArg unop antipode_c,
    congrArg unop antipode_d⟩

/-- The antipode in the form of the source, whose algebra `O_{q²}(SL(2))` has the square of a
unit `s` as parameter: `S b = -s² b` and `S c = -s⁻² c`. -/
theorem antipode_sq (s : Rˣ) :
    HopfAlgebra.antipode R (b : OqSL2 R (s ^ 2)) = -((s : R) ^ 2 • b) ∧
      HopfAlgebra.antipode R (c : OqSL2 R (s ^ 2)) = -(((s⁻¹ : Rˣ) : R) ^ 2 • c) := by
  refine ⟨antipode_generators.2.1.trans ?_, antipode_generators.2.2.1.trans ?_⟩
  · rw [Units.smul_def, Units.val_pow_eq_pow_val]
  · rw [Units.smul_def, ← inv_pow, Units.val_pow_eq_pow_val]

/-- The comultiplication is multiplicative. -/
theorem comul_mul (x y : OqSL2 R q) :
    Coalgebra.comul (R := R) (x * y) = Coalgebra.comul (R := R) x * Coalgebra.comul (R := R) y :=
  map_mul comul x y

/-- The counit is multiplicative. -/
theorem counit_mul (x y : OqSL2 R q) :
    Coalgebra.counit (R := R) (x * y) = Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y :=
  map_mul counit x y

/-- The antipode reverses products. -/
theorem antipode_mul (x y : OqSL2 R q) :
    HopfAlgebra.antipode R (x * y) = HopfAlgebra.antipode R y * HopfAlgebra.antipode R x := by
  rw [hopfAlgebra_antipode, hopfAlgebra_antipode, hopfAlgebra_antipode, map_mul, unop_mul]

/-- Positivity for the coproduct: the coproduct of an element of the canonical basis is a
combination of tensor products of two elements of the basis with coefficients in the subsemiring
of `R` generated by `q` and `q⁻¹`, the image of the Laurent polynomials in `q` with natural
coefficients. -/
theorem comul_mem_span_kashiwaraBasis {x : OqSL2 R q} (hx : x ∈ kashiwaraBasis R q) :
    Coalgebra.comul (R := R) x ∈ Submodule.span (Subsemiring.closure {(q : R), ((q⁻¹ : Rˣ) : R)})
      (Set.image2 (fun y z => y ⊗ₜ[R] z) (kashiwaraBasis R q) (kashiwaraBasis R q)) :=
  OqSL2.comul_mem_span_kashiwaraBasis _ (Subsemiring.subset_closure (by simp))
    (Subsemiring.subset_closure (by simp)) hx

/-- An example of a positive expansion of a coproduct:
`Δ (c b) = c a ⊗ a b + c b ⊗ 1 + 1 ⊗ c b + (q + q⁻¹) c b ⊗ c b + d b ⊗ c d`, where `c a`, `a b`,
`c b`, `1`, `d b` and `c d` are elements of the canonical basis. -/
theorem comul_c_mul_b :
    Coalgebra.comul (R := R) (c * b : OqSL2 R q) =
      (c * a) ⊗ₜ (a * b) + (c * b) ⊗ₜ 1 + 1 ⊗ₜ (c * b) +
        ((q : R) + ((q⁻¹ : Rˣ) : R)) • ((c * b) ⊗ₜ[R] (c * b)) + (d * b) ⊗ₜ (c * d) := by
  have h : Coalgebra.comul (R := R) (c * b : OqSL2 R q) = comul (c * b) := rfl
  rw [h, map_mul, comul_c, comul_b, add_mul, mul_add, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, a_mul_d, d_mul_a,
    TensorProduct.tmul_add, TensorProduct.add_tmul, Units.smul_def, Units.smul_def,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', add_smul]
  abel

/-- The comultiplication is dual to the multiplication of matrices: the convolution product of
two characters has as matrix of values the product of their matrices of values. -/
theorem convolution_matrix (φ ψ χ : OqSL2 R q →ₐ[R] R)
    (hχ : χ = (Algebra.TensorProduct.lift φ ψ fun _ _ => Commute.all _ _).comp
      (Bialgebra.comulAlgHom R (OqSL2 R q))) :
    !![χ a, χ b; χ c, χ d] = !![φ a, φ b; φ c, φ d] * !![ψ a, ψ b; ψ c, ψ d] := by
  subst hχ
  have h : ∀ x : OqSL2 R q, Bialgebra.comulAlgHom R (OqSL2 R q) x = comul x := fun _ => rfl
  simp [h]

/-- The antipode axiom on the generator `a`: `S a * a + S b * c = d a - q b c = 1`. -/
theorem antipode_mul_a :
    HopfAlgebra.antipode R (a : OqSL2 R q) * a + HopfAlgebra.antipode R (b : OqSL2 R q) * c =
      1 := by
  rw [antipode_generators.1, antipode_generators.2.1, neg_mul, smul_mul_assoc, b_mul_c,
    ← sub_eq_add_neg, d_mul_a_sub]

/-- The square of the antipode is not the identity: it rescales `b` by `q²` and `c` by `q⁻²`,
and fixes `a` and `d`. -/
theorem antipode_antipode_generators :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (a : OqSL2 R q)) = a ∧
      HopfAlgebra.antipode R (HopfAlgebra.antipode R (b : OqSL2 R q)) = (q ^ 2) • b ∧
      HopfAlgebra.antipode R (HopfAlgebra.antipode R (c : OqSL2 R q)) = (q⁻¹ ^ 2) • c ∧
      HopfAlgebra.antipode R (HopfAlgebra.antipode R (d : OqSL2 R q)) = d := by
  obtain ⟨ha, hb, hc, hd⟩ := antipode_generators (R := R) (q := q)
  refine ⟨by rw [ha, hd], ?_, ?_, by rw [hd, ha]⟩
  · rw [hb, map_neg, Units.smul_def, map_smul, hb, Units.smul_def, Units.smul_def, smul_neg,
      neg_neg, smul_smul, Units.val_pow_eq_pow_val, pow_two]
  · rw [hc, map_neg, Units.smul_def, map_smul, hc, Units.smul_def, Units.smul_def, smul_neg,
      neg_neg, smul_smul, Units.val_pow_eq_pow_val, pow_two]

/-- The counit is invariant under the antipode. -/
theorem counit_antipode (x : OqSL2 R q) :
    Coalgebra.counit (R := R) (HopfAlgebra.antipode R x) = Coalgebra.counit (R := R) x := by
  simp only [coalgebra_counit, hopfAlgebra_antipode]
  induction x using induction_on with
  | algebraMap r => simp
  | a => simp
  | b => simp [Units.smul_def]
  | c => simp [Units.smul_def]
  | d => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => rw [map_mul, unop_mul, map_mul, map_mul, hx, hy, mul_comm]

/-! ### The transposition -/

/-- **The transposition.**  There is exactly one algebra map `r` of `O_q(SL(2))` to itself with
`r a = a`, `r b = c`, `r c = b` and `r d = d`: the relations are stable under the exchange of
`b` and `c`. -/
theorem existsUnique_transpose :
    ∃! r : OqSL2 R q →ₐ[R] OqSL2 R q, r a = a ∧ r b = c ∧ r c = b ∧ r d = d :=
  existsUnique_algHom a c b d b_mul_a d_mul_c c_mul_a d_mul_b b_mul_c.symm
    (by rw [← b_mul_c]; exact a_mul_d_sub) (by rw [b_mul_c]; exact d_mul_a_sub)

/-- The transposition is an involution. -/
theorem transpose_transpose (r : OqSL2 R q →ₐ[R] OqSL2 R q)
    (hr : r a = a ∧ r b = c ∧ r c = b ∧ r d = d) (x : OqSL2 R q) : r (r x) = x := by
  have key : r.comp r = AlgHom.id R (OqSL2 R q) :=
    algHom_ext (by simp [hr.1]) (by simp [hr.2.1, hr.2.2.1]) (by simp [hr.2.1, hr.2.2.1])
      (by simp [hr.2.2.2])
  exact DFunLike.congr_fun key x

/-- **The transposition is an anti-morphism of coalgebras.**  The comultiplication of `r x` is
the comultiplication of `x` with its two tensor factors exchanged and `r` applied to both:
`(r ⊗ r) ∘ Δᵒᵖ = Δ ∘ r`. -/
theorem comul_transpose (r : OqSL2 R q →ₐ[R] OqSL2 R q)
    (hr : r a = a ∧ r b = c ∧ r c = b ∧ r d = d) (x : OqSL2 R q) :
    Coalgebra.comul (R := R) (r x) =
      Algebra.TensorProduct.map r r
        (Algebra.TensorProduct.comm R (OqSL2 R q) (OqSL2 R q) (Coalgebra.comul (R := R) x)) := by
  have key : comul.comp r = ((Algebra.TensorProduct.map r r).comp
      (Algebra.TensorProduct.comm R (OqSL2 R q) (OqSL2 R q)).toAlgHom).comp comul := by
    obtain ⟨ha, hb, hc, hd⟩ := hr
    apply algHom_ext
    · simp [ha, hb, hc]
    · simp [ha, hb, hd]
    · simp [ha, hc, hd]
    · simp [hb, hc, hd]
  exact DFunLike.congr_fun key x

end Hopf

/-! ### The co-R-matrix -/

/-- **The values of the co-R-matrix on the generators.**  Let `s` be a unit, the `q` of the
source, so that the algebra is the source's `O_{q²}(SL(2))`, and write `t` for the matrix of the
generators, `t 0 0 = a`, `t 0 1 = b`, `t 1 0 = c`, `t 1 1 = d`.  The function `ρ` on pairs of
generators with the values (63) of the source, `ρ (a ⊗ a) = ρ (d ⊗ d) = s`,
`ρ (a ⊗ d) = ρ (d ⊗ a) = s⁻¹`, `ρ (b ⊗ c) = s - s⁻³` and `0` on the eleven other pairs,
satisfies the relation (60) of a co-R-matrix, `∑ ρ (x'' ⊗ y'') y' x' = ∑ ρ (x' ⊗ y') x'' y''`, on
all pairs of generators `x = t i j`, `y = t k l`; here `ρ (i, j) (k, l)` stands for
`ρ (t i j ⊗ t k l)`. -/
theorem exists_coRMatrix_generators (s : Rˣ) :
    ∃ ρ : Fin 2 × Fin 2 → Fin 2 × Fin 2 → R,
      ρ (0, 0) (0, 0) = s ∧ ρ (1, 1) (1, 1) = s ∧ ρ (0, 0) (1, 1) = ((s⁻¹ : Rˣ) : R) ∧
        ρ (1, 1) (0, 0) = ((s⁻¹ : Rˣ) : R) ∧ ρ (0, 1) (1, 0) = s - ((s⁻¹ : Rˣ) : R) ^ 3 ∧
        (∀ p p', ¬(p.1 = p.2 ∧ p'.1 = p'.2) → ¬(p = (0, 1) ∧ p' = (1, 0)) → ρ p p' = 0) ∧
        ∀ i j k l : Fin 2,
          ∑ m, ∑ n, ρ (m, j) (n, l) •
              (!![a, b; c, d] k n * !![a, b; c, d] i m : OqSL2 R (s ^ 2)) =
            ∑ m, ∑ n, ρ (i, m) (k, n) • (!![a, b; c, d] m j * !![a, b; c, d] n l) := by
  set u : R := (s : R) with hu
  set v : R := ((s⁻¹ : Rˣ) : R) with hv
  have huv : u * v = 1 := Units.mul_inv s
  -- the relations with scalars in `R`
  have hca : (c * a : OqSL2 R (s ^ 2)) = u ^ 2 • (a * c) := by
    rw [c_mul_a, Units.smul_def, Units.val_pow_eq_pow_val]
  have hdb : (d * b : OqSL2 R (s ^ 2)) = u ^ 2 • (b * d) := by
    rw [d_mul_b, Units.smul_def, Units.val_pow_eq_pow_val]
  have hba : (b * a : OqSL2 R (s ^ 2)) = u ^ 2 • (a * b) := by
    rw [b_mul_a, Units.smul_def, Units.val_pow_eq_pow_val]
  have hdc : (d * c : OqSL2 R (s ^ 2)) = u ^ 2 • (c * d) := by
    rw [d_mul_c, Units.smul_def, Units.val_pow_eq_pow_val]
  have hbc : (b * c : OqSL2 R (s ^ 2)) = c * b := b_mul_c
  have had : (a * d : OqSL2 R (s ^ 2)) = 1 + v ^ 2 • (c * b) := by
    rw [a_mul_d, Units.smul_def, ← inv_pow, Units.val_pow_eq_pow_val]
  have hda : (d * a : OqSL2 R (s ^ 2)) = 1 + u ^ 2 • (c * b) := by
    rw [d_mul_a, Units.smul_def, Units.val_pow_eq_pow_val]
  let T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → R :=
    ![![![![u, 0], ![0, v]], ![![0, 0], ![u - v ^ 3, 0]]],
      ![![![0, 0], ![0, 0]], ![![v, 0], ![0, u]]]]
  refine ⟨fun p p' => T p.1 p.2 p'.1 p'.2, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨k, l⟩ h1 h2
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [T] at h1 h2 ⊢
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [Fin.sum_univ_two, T, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply, zero_smul, add_zero,
        zero_add, Fin.isValue]
    all_goals simp only [hca, hdb, hba, hdc, hbc, had, hda]
    all_goals match_scalars
    all_goals first
      | ring1
      | linear_combination u * huv
      | linear_combination (-u) * huv
      | linear_combination (v * (u * v + 1)) * huv
      | linear_combination (-(v * (u * v + 1))) * huv

/-! ### The same algebra in other presentations -/

/-- The algebra is `O_q(SL(n))` for `n = 2`, with `a`, `b`, `c`, `d` the entries of its quantum
matrix. -/
theorem exists_algEquiv_oqSL :
    ∃ e : OqSL2 R q ≃ₐ[R] (OqSL R q 2).1,
      e a = OqSL.x 0 0 ∧ e b = OqSL.x 0 1 ∧ e c = OqSL.x 1 0 ∧ e d = OqSL.x 1 1 := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := OqSL.Sanity.exists_algEquiv_oqSL2 q
  exact ⟨e.symm, by rw [← h₁, e.symm_apply_apply], by rw [← h₂, e.symm_apply_apply],
    by rw [← h₃, e.symm_apply_apply], by rw [← h₄, e.symm_apply_apply]⟩

/-- The algebra is `QuantumSLTwo R q`, presented by the same relations on the free algebra: an
isomorphism matches the generators. -/
theorem exists_algEquiv_quantumSLTwo :
    ∃ e : OqSL2 R q ≃ₐ[R] QuantumSLTwo R q,
      e a = QuantumSLTwo.gen 0 0 ∧ e b = QuantumSLTwo.gen 0 1 ∧ e c = QuantumSLTwo.gen 1 0 ∧
        e d = QuantumSLTwo.gen 1 1 := by
  have rba : (QuantumSLTwo.gen 0 1 : QuantumSLTwo R q) * QuantumSLTwo.gen 0 0 =
      (q : R) • (QuantumSLTwo.gen 0 0 * QuantumSLTwo.gen 0 1) := by
    simpa only [map_mul, map_smul] using
      RingQuot.mkAlgHom_rel R (QuantumSLTwo.Rel.ba (k := R) (q := q))
  have rca : (QuantumSLTwo.gen 1 0 : QuantumSLTwo R q) * QuantumSLTwo.gen 0 0 =
      (q : R) • (QuantumSLTwo.gen 0 0 * QuantumSLTwo.gen 1 0) := by
    simpa only [map_mul, map_smul] using
      RingQuot.mkAlgHom_rel R (QuantumSLTwo.Rel.ca (k := R) (q := q))
  have rdb : (QuantumSLTwo.gen 1 1 : QuantumSLTwo R q) * QuantumSLTwo.gen 0 1 =
      (q : R) • (QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 1) := by
    simpa only [map_mul, map_smul] using
      RingQuot.mkAlgHom_rel R (QuantumSLTwo.Rel.db (k := R) (q := q))
  have rdc : (QuantumSLTwo.gen 1 1 : QuantumSLTwo R q) * QuantumSLTwo.gen 1 0 =
      (q : R) • (QuantumSLTwo.gen 1 0 * QuantumSLTwo.gen 1 1) := by
    simpa only [map_mul, map_smul] using
      RingQuot.mkAlgHom_rel R (QuantumSLTwo.Rel.dc (k := R) (q := q))
  have rcb : (QuantumSLTwo.gen 1 0 : QuantumSLTwo R q) * QuantumSLTwo.gen 0 1 =
      QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 0 := by
    simpa only [map_mul] using RingQuot.mkAlgHom_rel R (QuantumSLTwo.Rel.cb (k := R) (q := q))
  have rad : (QuantumSLTwo.gen 0 0 : QuantumSLTwo R q) * QuantumSLTwo.gen 1 1 =
      1 + ((q⁻¹ : Rˣ) : R) • (QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 0) := by
    simpa only [map_mul, map_smul, map_add, map_one] using
      RingQuot.mkAlgHom_rel R (QuantumSLTwo.Rel.ad (k := R) (q := q))
  have rda : (QuantumSLTwo.gen 1 1 : QuantumSLTwo R q) * QuantumSLTwo.gen 0 0 =
      1 + (q : R) • (QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 0) := by
    simpa only [map_mul, map_smul, map_add, map_one] using
      RingQuot.mkAlgHom_rel R (QuantumSLTwo.Rel.da (k := R) (q := q))
  let f : OqSL2 R q →ₐ[R] QuantumSLTwo R q :=
    OqSL2.lift q (QuantumSLTwo.gen 0 0) (QuantumSLTwo.gen 0 1) (QuantumSLTwo.gen 1 0)
      (QuantumSLTwo.gen 1 1) (by rw [Units.smul_def, rca]) (by rw [Units.smul_def, rdb])
      (by rw [Units.smul_def, rba]) (by rw [Units.smul_def, rdc]) rcb.symm
      (by rw [Units.smul_def, rad, add_sub_cancel_right])
      (by rw [Units.smul_def, rda, rcb, add_sub_cancel_right])
  let g : QuantumSLTwo R q →ₐ[R] OqSL2 R q :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun ij => OqSL2.gen ij.1 ij.2, by
      rintro _ _ ⟨⟩ <;>
        simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply]
      · exact (OqSL2.b_mul_a (q := q)).trans (Units.smul_def _ _)
      · exact (OqSL2.c_mul_a (q := q)).trans (Units.smul_def _ _)
      · exact (OqSL2.d_mul_b (q := q)).trans (Units.smul_def _ _)
      · exact (OqSL2.d_mul_c (q := q)).trans (Units.smul_def _ _)
      · exact (OqSL2.b_mul_c (q := q)).symm
      · exact (OqSL2.a_mul_d (q := q)).trans
          (by rw [← OqSL2.b_mul_c (q := q), Units.smul_def]; rfl)
      · exact (OqSL2.d_mul_a (q := q)).trans
          (by rw [← OqSL2.b_mul_c (q := q), Units.smul_def]; rfl)⟩
  have hga : g (QuantumSLTwo.gen 0 0) = OqSL2.a := by
    simp only [g, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl
  have hgb : g (QuantumSLTwo.gen 0 1) = OqSL2.b := by
    simp only [g, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl
  have hgc : g (QuantumSLTwo.gen 1 0) = OqSL2.c := by
    simp only [g, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl
  have hgd : g (QuantumSLTwo.gen 1 1) = OqSL2.d := by
    simp only [g, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl
  have hfg : f.comp g = AlgHom.id R _ := by
    apply RingQuot.ringQuot_ext'
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · change f (g (QuantumSLTwo.gen 0 0)) = QuantumSLTwo.gen 0 0
      rw [hga]; exact OqSL2.lift_a ..
    · change f (g (QuantumSLTwo.gen 0 1)) = QuantumSLTwo.gen 0 1
      rw [hgb]; exact OqSL2.lift_b ..
    · change f (g (QuantumSLTwo.gen 1 0)) = QuantumSLTwo.gen 1 0
      rw [hgc]; exact OqSL2.lift_c ..
    · change f (g (QuantumSLTwo.gen 1 1)) = QuantumSLTwo.gen 1 1
      rw [hgd]; exact OqSL2.lift_d ..
  have hgf : g.comp f = AlgHom.id R _ :=
    OqSL2.algHom_ext (by simp [f, hga]) (by simp [f, hgb]) (by simp [f, hgc]) (by simp [f, hgd])
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, OqSL2.lift_a .., OqSL2.lift_b .., OqSL2.lift_c ..,
    OqSL2.lift_d ..⟩

end OqSL2Test


end QuantumGroup
