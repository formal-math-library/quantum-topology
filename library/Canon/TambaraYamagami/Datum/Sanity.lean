/-
Tests for the parameters `(χ, τ)` of the Tambara–Yamagami categories.
-/
import Canon.TambaraYamagami.Datum
import Canon.Lemmas.TambaraYamagami.Bicharacter
import Canon.Lemmas.TambaraYamagami.Standard
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Linarith

/-!
# Tests for the parameters of the Tambara–Yamagami categories

* Non-degeneracy: `a ↦ χ(a, ·)` is injective, and bijective onto the character group over an
  algebraically closed field of characteristic zero; the trivial bicharacter of a non-trivial
  group is excluded; the characters `χ(a, ·)` are orthogonal.
* Symmetry: `a ↦ χ(a, a)` is a quadratic form with polar form `χ²`.
* The scalar: `τ` is non-zero, `τ² = 1 / |A|`, `-τ` is again admissible and there is no further
  choice; the matrix `(τ χ(a, b)⁻¹)` has the inverse `(τ χ(a, b))`.
* Existence and count over an algebraically closed field of characteristic zero: every finite
  abelian group has a datum, and the data correspond to the pairs of a symmetric isomorphism of
  the group onto its character group and a sign.
* Examples and values: the data of a cyclic group given by a primitive root of unity, in
  particular the cyclic group of order four over the complex numbers with `χ(g, g) = i` and
  `τ = 1 / 2`; every datum of the group of order two has `χ(g, g) = -1`, every datum of the
  cyclic group of order four has `χ(g, g)² = -1`; there is no datum over the rational numbers
  for the groups of order two and four.
* Gauss sums: for a map `ρ : A → kˣ` with `ρ(a) ρ(b) = χ(a, b) ρ(ab)` the scalar `τ ∑ₓ ρ(x)`
  is invertible, with inverse `τ ∑ₓ ρ(x)⁻¹`; on the group of order two these maps are given by
  `ρ(g) = r` for the square roots `r` of `-1`, and `τ ∑ₓ ρ(x)` has square `ρ(g)` and fourth
  power `-1`.
-/

namespace TambaraYamagami

namespace Datum

section General

variable {k : Type*} [Field k] {A : Type*} [CommGroup A] [Fintype A] (d : Datum k A)

/-- The map `a ↦ χ(a, ·)` from the group to its characters is injective. -/
theorem chi_injective : Function.Injective d.χ :=
  (injective_iff_forall_eq_one d.χ).mpr d.nondegenerate

/-- Non-degeneracy in the second variable. -/
theorem eq_one_of_chi_right {b : A} (h : ∀ a, d.χ a b = 1) : b = 1 :=
  d.nondegenerate b fun a => by rw [d.symm b a, h a]

/-- The trivial bicharacter of a non-trivial group is not part of a datum. -/
theorem chi_ne_one [Nontrivial A] : d.χ ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  exact ha (d.nondegenerate a fun b => by rw [h]; rfl)

/-- Orthogonality of the characters `χ(a, ·)`: their values sum to `|A|` for `a = 1` and to `0`
otherwise. -/
theorem sum_chi [DecidableEq A] (a : A) :
    ∑ b, ((d.χ a b : kˣ) : k) = if a = 1 then (Fintype.card A : k) else 0 := by
  rw [← sum_bicharacter d.χ d.symm d.chi_injective a]
  exact Finset.sum_congr rfl fun b _ => by rw [d.symm a b]

/-- The map `a ↦ χ(a, a)` is a quadratic form whose polar form is `χ²`. -/
theorem chi_mul_self (a b : A) :
    d.χ (a * b) (a * b) = d.χ a a * d.χ b b * d.χ a b ^ 2 := by
  simp only [map_mul, MonoidHom.mul_apply, d.symm b a, pow_two, mul_comm, mul_left_comm]

include d in
/-- The order of the group is not zero in the field. -/
theorem card_ne_zero : (Fintype.card A : k) ≠ 0 :=
  right_ne_zero_of_mul_eq_one d.tau_sq

/-- The scalar `τ` is not zero. -/
theorem tau_ne_zero : d.τ ≠ 0 := by
  intro h
  have h1 := d.tau_sq
  rw [h] at h1
  simp at h1

/-- The scalar `τ` is a square root of the inverse of the order of the group. -/
theorem tau_sq_eq_inv : d.τ ^ 2 = (Fintype.card A : k)⁻¹ :=
  eq_inv_of_mul_eq_one_left d.tau_sq

/-- The matrix `(τ χ(a, b)⁻¹)` is inverse to the matrix `(τ χ(a, b))`. -/
theorem sum_tau_chi_inv_mul_tau_chi [DecidableEq A] (a c : A) :
    ∑ b, (d.τ * (((d.χ a b)⁻¹ : kˣ) : k)) * (d.τ * ((d.χ b c : kˣ) : k)) =
      if a = c then 1 else 0 := by
  have h : ∀ b, (d.τ * (((d.χ a b)⁻¹ : kˣ) : k)) * (d.τ * ((d.χ b c : kˣ) : k)) =
      d.τ ^ 2 * ((d.χ b (a⁻¹ * c) : kˣ) : k) := by
    intro b
    rw [d.symm a b, map_mul, map_inv, Units.val_mul]
    ring
  simp_rw [h, ← Finset.mul_sum, sum_bicharacter d.χ d.symm d.chi_injective]
  by_cases hac : a = c
  · subst hac
    simp [d.tau_sq]
  · have h1 : a⁻¹ * c ≠ 1 := fun h1 => hac (inv_mul_eq_one.mp h1)
    simp [h1, hac]

/-- Changing the sign of `τ` gives a datum again. -/
theorem exists_neg_tau : ∃ d' : Datum k A, d'.χ = d.χ ∧ d'.τ = -d.τ :=
  ⟨{ d with τ := -d.τ, tau_sq := by rw [neg_sq]; exact d.tau_sq }, rfl, rfl⟩

/-- The scalars of two data on the same group agree up to sign. -/
theorem tau_eq_or_eq_neg (d' : Datum k A) : d'.τ = d.τ ∨ d'.τ = -d.τ := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, d.tau_sq_eq_inv, d'.tau_sq_eq_inv]

/-- A datum is determined by its bicharacter and its scalar. -/
theorem eq_of_chi_eq_of_tau_eq (d' : Datum k A) (hχ : d.χ = d'.χ) (hτ : d.τ = d'.τ) :
    d = d' := by
  cases d
  cases d'
  cases hχ
  cases hτ
  rfl

/-- On the trivial group the only data are `τ = 1` and `τ = -1`. -/
theorem tau_eq_one_or_eq_neg_one [Subsingleton A] : d.τ = 1 ∨ d.τ = -1 := by
  have h := d.tau_sq
  rw [Fintype.card_eq_one_iff.mpr ⟨1, fun a => Subsingleton.elim a 1⟩, Nat.cast_one,
    mul_one] at h
  exact sq_eq_one_iff.mp h

/-- Over an algebraically closed field of characteristic zero, `a ↦ χ(a, ·)` is a bijection of
the group onto its character group. -/
theorem chi_bijective [IsAlgClosed k] [CharZero k] : Function.Bijective d.χ :=
  bijective_of_injective_bicharacter d.χ d.chi_injective

end General

section Existence

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (A : Type*) [CommGroup A]
  [Fintype A]

/-- Over an algebraically closed field of characteristic zero every finite abelian group has a
datum. -/
theorem nonempty_datum : Nonempty (Datum k A) := by
  obtain ⟨χ, hs, hi⟩ := exists_symm_injective_bicharacter A k
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq ((Fintype.card A : k)⁻¹) (n := 2) (by norm_num)
  have hc : (Fintype.card A : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨⟨χ, hs, (injective_iff_forall_eq_one χ).mp hi, τ, by rw [hτ, inv_mul_cancel₀ hc]⟩⟩

/-- Over an algebraically closed field of characteristic zero the data on a finite abelian group
correspond to the pairs of a symmetric isomorphism of the group onto its character group and a
sign. -/
theorem nonempty_equiv_pairs :
    Nonempty (Datum k A ≃ {φ : A ≃* (A →* kˣ) // ∀ a b, φ a b = φ b a} × ℤˣ) := by
  have hc : (Fintype.card A : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨e⟩ := nonempty_parameters_equiv (A := A) hc
  refine ⟨Equiv.trans ?_ e⟩
  exact
    { toFun := fun d => ⟨(d.χ, d.τ), d.symm, d.nondegenerate, d.tau_sq⟩
      invFun := fun p => ⟨p.1.1, p.2.1, p.2.2.1, p.1.2, p.2.2.2⟩
      left_inv := fun d => by cases d; rfl
      right_inv := fun p => by cases p; rfl }

end Existence

section Cyclic

variable {k : Type*} [Field k]

/-- The datum of the cyclic group of order `n` given by a primitive `n`-th root of unity `ζ` and
a scalar `τ` with `τ² n = 1`: its bicharacter is `χ(a, b) = ζ ^ (a b)`. -/
def cyclic (n : ℕ) [NeZero n] (ζ : kˣ) (hζ : IsPrimitiveRoot ζ n) (τ : k)
    (hτ : τ ^ 2 * (n : k) = 1) : Datum k (Multiplicative (ZMod n)) where
  χ := MonoidHom.mk'
    (fun a => MonoidHom.mk'
      (fun b => AddChar.zmodChar n hζ.pow_eq_one (a.toAdd * b.toAdd))
      (fun b c => by rw [toAdd_mul, mul_add, AddChar.map_add_eq_mul]))
    (fun a a' => MonoidHom.ext fun b => by
      change AddChar.zmodChar n hζ.pow_eq_one ((a * a').toAdd * b.toAdd) =
        AddChar.zmodChar n hζ.pow_eq_one (a.toAdd * b.toAdd) *
          AddChar.zmodChar n hζ.pow_eq_one (a'.toAdd * b.toAdd)
      rw [toAdd_mul, add_mul, AddChar.map_add_eq_mul])
  symm a b := by
    change AddChar.zmodChar n hζ.pow_eq_one (a.toAdd * b.toAdd) =
      AddChar.zmodChar n hζ.pow_eq_one (b.toAdd * a.toAdd)
    rw [mul_comm]
  nondegenerate a ha := by
    have h1 : AddChar.zmodChar n hζ.pow_eq_one (a.toAdd * 1) = 1 := ha (Multiplicative.ofAdd 1)
    rw [mul_one] at h1
    have h2 := (AddChar.zmodChar_primitive_of_primitive_root n hζ).zmod_char_eq_one_iff n
      a.toAdd
    exact Multiplicative.toAdd.injective (h2.mp h1)
  τ := τ
  tau_sq := by rw [Fintype.card_multiplicative, ZMod.card]; exact hτ

/-- The bicharacter of the cyclic datum takes the value `ζ` on the pair of generators. -/
theorem cyclic_chi_ofAdd_one (n : ℕ) [NeZero n] (ζ : kˣ) (hζ : IsPrimitiveRoot ζ n) (τ : k)
    (hτ : τ ^ 2 * (n : k) = 1) (hn : 1 < n) :
    (cyclic n ζ hζ τ hτ).χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = ζ := by
  have : Fact (1 < n) := ⟨hn⟩
  change AddChar.zmodChar n hζ.pow_eq_one (1 * 1) = ζ
  rw [mul_one, AddChar.zmodChar_apply, ZMod.val_one, pow_one]

/-- The scalar of the cyclic datum. -/
theorem cyclic_tau (n : ℕ) [NeZero n] (ζ : kˣ) (hζ : IsPrimitiveRoot ζ n) (τ : k)
    (hτ : τ ^ 2 * (n : k) = 1) : (cyclic n ζ hζ τ hτ).τ = τ :=
  rfl

/-- The imaginary unit is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_I : IsPrimitiveRoot (Units.mk0 Complex.I Complex.I_ne_zero) 4 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (Units.ext (by simp [Complex.I_pow_four])) ?_
  intro l h0 h4 h
  have h' : Complex.I ^ l = 1 := by simpa using congrArg Units.val h
  interval_cases l
  · rw [pow_one] at h'
    exact absurd (congrArg Complex.im h') (by simp)
  · rw [Complex.I_sq] at h'
    exact absurd (congrArg Complex.re h') (by norm_num)
  · rw [pow_succ, Complex.I_sq] at h'
    exact absurd (congrArg Complex.im h') (by simp)

/-- A datum of the cyclic group of order four over the complex numbers: `χ(g, g) = i` and
`τ = 1 / 2`. -/
noncomputable def complexFour : Datum ℂ (Multiplicative (ZMod 4)) :=
  cyclic 4 (Units.mk0 Complex.I Complex.I_ne_zero) isPrimitiveRoot_I (1 / 2) (by norm_num)

/-- The bicharacter of `complexFour` takes the value `i` on the pair of generators. -/
theorem complexFour_chi (d : Datum ℂ (Multiplicative (ZMod 4))) (h : d = complexFour) :
    ((d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) = Complex.I := by
  subst h
  rw [complexFour, cyclic_chi_ofAdd_one _ _ _ _ _ (by norm_num)]
  rfl

/-- Every datum of the group of order two has `χ(g, g) = -1` for the generator `g`. -/
theorem chi_zmod_two (d : Datum k (Multiplicative (ZMod 2))) :
    ((d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : kˣ) : k) = -1 := by
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have hsq : ((d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : kˣ) : k) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_two, ← MonoidHom.mul_apply, ← map_mul, hg, map_one]
    rfl
  rcases sq_eq_one_iff.mp hsq with h | h
  · exfalso
    have h1 : d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = 1 := Units.ext h
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      refine d.nondegenerate _ fun b => ?_
      have hb : b = 1 ∨ b = Multiplicative.ofAdd 1 := by revert b; decide
      rcases hb with rfl | rfl
      · exact map_one _
      · exact h1
    exact absurd h2 (by decide)
  · exact h

/-- Every datum of the cyclic group of order four has `χ(g, g)² = -1` for the generator `g`. -/
theorem chi_zmod_four_sq (d : Datum k (Multiplicative (ZMod 4))) :
    ((d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : kˣ) : k) ^ 2 = -1 := by
  have hpow : ∀ b : Multiplicative (ZMod 4),
      b = Multiplicative.ofAdd (1 : ZMod 4) ^ (Multiplicative.toAdd b).val := by decide
  have hg4 : Multiplicative.ofAdd (1 : ZMod 4) ^ 4 = 1 := by decide
  have h4 : (d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) ^ 4 = 1 := by
    rw [← MonoidHom.pow_apply, ← map_pow, hg4, map_one]
    rfl
  have hsq : (((d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : kˣ) : k) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, h4]
    rfl
  rcases sq_eq_one_iff.mp hsq with h | h
  · exfalso
    have h1 : (d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) ^ 2 = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, h]; rfl)
    have h2 : Multiplicative.ofAdd (1 : ZMod 4) ^ 2 = 1 := by
      refine d.nondegenerate _ fun b => ?_
      rw [hpow b, map_pow, map_pow, MonoidHom.pow_apply, h1, one_pow]
    exact absurd h2 (by decide)
  · exact h

/-- There is no datum over the rational numbers on the cyclic group of order four: the field has
no primitive fourth root of unity. -/
theorem isEmpty_rat_zmod_four : IsEmpty (Datum ℚ (Multiplicative (ZMod 4))) :=
  ⟨fun d => by
    have h := chi_zmod_four_sq d
    nlinarith [sq_nonneg ((d.χ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℚˣ) : ℚ)]⟩

/-- There is no datum over the rational numbers on the group of order two: the number `1 / 2`
has no rational square root. -/
theorem isEmpty_rat_zmod_two : IsEmpty (Datum ℚ (Multiplicative (ZMod 2))) :=
  ⟨fun d => by
    have h := d.tau_sq
    rw [Fintype.card_multiplicative, ZMod.card] at h
    have h2 : IsSquare (2 : ℚ) := ⟨2 * d.τ, by push_cast at h; linear_combination (-2 : ℚ) * h⟩
    exact absurd h2 (by norm_num)⟩

end Cyclic

section GaussSum

variable {k : Type*} [Field k] {A : Type*} [CommGroup A] [Fintype A] (d : Datum k A)

/-- A map `ρ : A → kˣ` with `ρ(a) ρ(b) = χ(a, b) ρ(ab)` takes the value `1` at the unit
element. -/
theorem chiCharacter_one (ρ : A → kˣ) (hρ : ∀ a b, ρ a * ρ b = d.χ a b * ρ (a * b)) :
    ρ 1 = 1 := by
  have h := hρ 1 1
  rw [map_one, one_mul, mul_one] at h
  exact mul_eq_left.mp h

/-- For a map `ρ : A → kˣ` with `ρ(a) ρ(b) = χ(a, b) ρ(ab)`, the scalars `τ ∑ₓ ρ(x)` and
`τ ∑ₓ ρ(x)⁻¹` are inverse to each other. The inverse map satisfies
`ρ⁻¹(ab) = χ(a, b) ρ⁻¹(a) ρ⁻¹(b)`, and the conclusion is the same for `ρ` and `ρ⁻¹`. -/
theorem tau_sum_mul_tau_sum_inv (ρ : A → kˣ) (hρ : ∀ a b, ρ a * ρ b = d.χ a b * ρ (a * b)) :
    (d.τ * ∑ x, ((ρ x : kˣ) : k)) * (d.τ * ∑ x, (((ρ x)⁻¹ : kˣ) : k)) = 1 := by
  classical
  have h3 : ∀ y z : A, ((ρ (y * z) : kˣ) : k) * (((ρ y)⁻¹ : kˣ) : k) =
      ((ρ z : kˣ) : k) * ((d.χ z⁻¹ y : kˣ) : k) := by
    intro y z
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [map_inv, MonoidHom.inv_apply, d.symm z y, mul_inv_eq_iff_eq_mul, mul_comm (ρ z),
      mul_assoc, eq_inv_mul_iff_mul_eq, ← hρ y z, mul_comm]
  have key : (∑ x, ((ρ x : kˣ) : k)) * ∑ y, (((ρ y)⁻¹ : kˣ) : k) = (Fintype.card A : k) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    have h2 : ∀ y : A, ∑ x, ((ρ x : kˣ) : k) * (((ρ y)⁻¹ : kˣ) : k) =
        ∑ z, ((ρ z : kˣ) : k) * ((d.χ z⁻¹ y : kˣ) : k) := by
      intro y
      rw [← Equiv.sum_comp (Equiv.mulLeft y)]
      exact Finset.sum_congr rfl fun z _ => h3 y z
    simp_rw [h2]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, d.sum_chi, inv_eq_one]
    rw [Finset.sum_eq_single 1 (fun z _ hz => by rw [if_neg hz, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, d.chiCharacter_one ρ hρ,
      Units.val_one, one_mul]
  calc (d.τ * ∑ x, ((ρ x : kˣ) : k)) * (d.τ * ∑ x, (((ρ x)⁻¹ : kˣ) : k))
      = d.τ ^ 2 * ((∑ x, ((ρ x : kˣ) : k)) * ∑ y, (((ρ y)⁻¹ : kˣ) : k)) := by ring
    _ = 1 := by rw [key, d.tau_sq]

/-- For a map `ρ : A → kˣ` with `ρ(a) ρ(b) = χ(a, b) ρ(ab)` the scalar `τ ∑ₓ ρ(x)` is not
zero. -/
theorem tau_sum_ne_zero (ρ : A → kˣ) (hρ : ∀ a b, ρ a * ρ b = d.χ a b * ρ (a * b)) :
    d.τ * ∑ x, ((ρ x : kˣ) : k) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (d.tau_sum_mul_tau_sum_inv ρ hρ)

/-- On the group of order two with generator `g`, a map `ρ` with `ρ(a) ρ(b) = χ(a, b) ρ(ab)`
has `ρ(g)² = -1`. -/
theorem chiCharacter_zmod_two_sq (d : Datum k (Multiplicative (ZMod 2)))
    (ρ : Multiplicative (ZMod 2) → kˣ) (hρ : ∀ a b, ρ a * ρ b = d.χ a b * ρ (a * b)) :
    ((ρ (Multiplicative.ofAdd 1) : kˣ) : k) ^ 2 = -1 := by
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have h := congrArg Units.val (hρ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
  rw [Units.val_mul, Units.val_mul, hg, d.chiCharacter_one ρ hρ, Units.val_one, mul_one,
    chi_zmod_two d] at h
  rw [pow_two, h]

/-- On the group of order two with generator `g`, for a map `ρ` with
`ρ(a) ρ(b) = χ(a, b) ρ(ab)` the square of `τ ∑ₓ ρ(x) = τ (1 + ρ(g))` is `ρ(g)`. -/
theorem tau_sum_sq_zmod_two (d : Datum k (Multiplicative (ZMod 2)))
    (ρ : Multiplicative (ZMod 2) → kˣ) (hρ : ∀ a b, ρ a * ρ b = d.χ a b * ρ (a * b)) :
    (d.τ * ∑ x, ((ρ x : kˣ) : k)) ^ 2 = ((ρ (Multiplicative.ofAdd 1) : kˣ) : k) := by
  have hr := chiCharacter_zmod_two_sq d ρ hρ
  have hτ : d.τ ^ 2 * 2 = 1 := by
    have h := d.tau_sq
    rwa [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat] at h
  have hsum : ∑ x, ((ρ x : kˣ) : k) = 1 + ((ρ (Multiplicative.ofAdd 1) : kˣ) : k) := by
    have hu : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by
      decide
    rw [hu, Finset.sum_pair (by decide), d.chiCharacter_one ρ hρ, Units.val_one]
  rw [hsum]
  linear_combination ((ρ (Multiplicative.ofAdd 1) : kˣ) : k) * hτ + d.τ ^ 2 * hr

/-- On the group of order two, for a map `ρ` with `ρ(a) ρ(b) = χ(a, b) ρ(ab)` the fourth power
of `τ ∑ₓ ρ(x)` is `-1`. -/
theorem tau_sum_pow_four_zmod_two (d : Datum k (Multiplicative (ZMod 2)))
    (ρ : Multiplicative (ZMod 2) → kˣ) (hρ : ∀ a b, ρ a * ρ b = d.χ a b * ρ (a * b)) :
    (d.τ * ∑ x, ((ρ x : kˣ) : k)) ^ 4 = -1 := by
  calc (d.τ * ∑ x, ((ρ x : kˣ) : k)) ^ 4 = ((d.τ * ∑ x, ((ρ x : kˣ) : k)) ^ 2) ^ 2 := by ring
    _ = -1 := by rw [tau_sum_sq_zmod_two d ρ hρ, chiCharacter_zmod_two_sq d ρ hρ]

/-- On the group of order two with generator `g`, every square root `r` of `-1` in the field
gives a map `ρ` with `ρ(a) ρ(b) = χ(a, b) ρ(ab)` and `ρ(g) = r`. -/
theorem exists_chiCharacter_zmod_two (d : Datum k (Multiplicative (ZMod 2))) (r : k)
    (hr : r ^ 2 = -1) :
    ∃ ρ : Multiplicative (ZMod 2) → kˣ, (∀ a b, ρ a * ρ b = d.χ a b * ρ (a * b)) ∧
      ((ρ (Multiplicative.ofAdd 1) : kˣ) : k) = r := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h : (1 : k) = 0 := by linear_combination hr
    exact one_ne_zero h
  have hcases : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  refine ⟨fun a => if a = 1 then 1 else Units.mk0 r hr0, fun a b => ?_, ?_⟩
  · rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · simp
    · simp
    · simp
    · apply Units.ext
      beta_reduce
      rw [hg, if_neg hne, if_pos rfl, Units.val_mul, Units.val_mul, chi_zmod_two d,
        Units.val_mk0, Units.val_one]
      linear_combination hr
  · beta_reduce
    rw [if_neg hne, Units.val_mk0]

end GaussSum

end Datum

end TambaraYamagami
