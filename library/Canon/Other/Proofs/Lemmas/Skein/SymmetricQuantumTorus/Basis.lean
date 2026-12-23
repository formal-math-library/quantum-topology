import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.Linarith
import Canon.Other.Proofs.Lemmas.LinearAlgebra.TriangularBasis
import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus

/-!
# Bases of the symmetric part of the quantum torus

The unit together with the symmetric elements `e(x) + e(-x)`, one for each pair of opposite
non-zero exponents, is a basis of the symmetric subalgebra. Replacing the symmetric element of
`k • v`, `v` primitive, by the `k`-th power of that of `v` gives a second, triangular, basis.
-/

noncomputable section

namespace Canon.QuantumTorus

open Module Submodule

/-- The exponents in the closed upper half plane: one from each pair of opposite exponents. -/
abbrev UpperExponent : Type := {x : ℤ × ℤ // 0 < x.1 ∨ x.1 = 0 ∧ 0 ≤ x.2}

namespace UpperExponent

/-- The origin. -/
def zero : UpperExponent := ⟨0, Or.inr ⟨rfl, le_rfl⟩⟩

/-- Every exponent or its opposite lies in the upper half plane. -/
lemma exists_eq_or_eq_neg (x : ℤ × ℤ) : ∃ y : UpperExponent, y.1 = x ∨ y.1 = -x := by
  by_cases hx : 0 < x.1 ∨ x.1 = 0 ∧ 0 ≤ x.2
  · exact ⟨⟨x, hx⟩, Or.inl rfl⟩
  · exact ⟨⟨-x, by simp only [Prod.fst_neg, Prod.snd_neg]; omega⟩, Or.inr rfl⟩

/-- Only the origin lies in the upper half plane with its opposite. -/
lemma eq_zero_of_val_eq_neg {y y' : UpperExponent} (h : y'.1 = -y.1) : y = zero ∧ y' = zero := by
  obtain ⟨⟨a, b⟩, hy⟩ := y
  obtain ⟨⟨c, d⟩, hy'⟩ := y'
  simp only [zero, Prod.neg_mk, Prod.mk.injEq, Subtype.mk.injEq, Prod.mk_eq_zero] at *
  omega

/-- The number of times which an exponent runs around its primitive exponent. -/
def content (x : UpperExponent) : ℕ := Int.gcd x.1.1 x.1.2

/-- Only the origin has content `0`. -/
lemma content_eq_zero {x : UpperExponent} : x.content = 0 ↔ x = zero := by
  simp [content, Int.gcd_eq_zero_iff, zero, Subtype.ext_iff, Prod.ext_iff]

end UpperExponent

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The basis of normalised monomials, indexed with the exponent of the longitude first. -/
def weylBasis : Basis (ℤ × ℤ) R (QuantumTorus R (A ^ 2)) :=
  ((monomialBasis (A ^ 2)).reindex (Equiv.prodComm ℤ ℤ)).unitsSMul fun x => A ^ (x.1 * x.2)

/-- The vectors of the basis of normalised monomials. -/
@[simp] lemma weylBasis_apply (x : ℤ × ℤ) : weylBasis A x = weylMonomial A x.1 x.2 := by
  rw [weylMonomial_eq, weylBasis, Basis.unitsSMul_apply, Basis.reindex_apply, Units.smul_def]
  simp [Prod.swap, ← monomialBasis_apply]

/-- The coordinates of a normalised monomial. -/
lemma repr_weylMonomial_apply (p q : ℤ) :
    (weylBasis A).repr (weylMonomial A p q) = Finsupp.single (p, q) 1 := by
  rw [← weylBasis_apply A (p, q), Basis.repr_self]

/-- The inversion negates the exponents of the coordinates. -/
lemma repr_inversion (x : QuantumTorus R (A ^ 2)) (z : ℤ × ℤ) :
    (weylBasis A).repr (inversion (A ^ 2) x) z = (weylBasis A).repr x (-z) := by
  have h : (Finsupp.lapply z ∘ₗ (weylBasis A).repr.toLinearMap) ∘ₗ
      (inversion (A ^ 2)).toLinearMap =
      Finsupp.lapply (-z) ∘ₗ (weylBasis A).repr.toLinearMap := by
    refine (weylBasis A).ext fun w => ?_
    simp [inversion_weylMonomial, repr_weylMonomial_apply, Finsupp.single_apply,
      Prod.ext_iff, neg_eq_iff_eq_neg]
  exact LinearMap.congr_fun h x

/-- The vectors of the basis: the unit at the origin, the symmetric element elsewhere. -/
def symmetricVector (x : UpperExponent) : symmetricSubalgebra (A ^ 2) :=
  if x = .zero then 1 else ⟨symmetricMonomial A x.1.1 x.1.2, symmetricMonomial_mem A _ _⟩

/-- The coordinates of a symmetric element at the exponents of the upper half plane. -/
def symmetricCoord : symmetricSubalgebra (A ^ 2) →ₗ[R] UpperExponent →₀ R :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ
    (weylBasis A).repr.toLinearMap ∘ₗ (symmetricSubalgebra (A ^ 2)).val.toLinearMap

/-- The coordinates of a vector of the symmetric basis. -/
lemma symmetricCoord_symmetricVector (x : UpperExponent) :
    symmetricCoord A (symmetricVector A x) = Finsupp.single x 1 := by
  ext y
  show (weylBasis A).repr (symmetricVector A x : QuantumTorus R (A ^ 2)) y.1 = _
  unfold symmetricVector
  split_ifs with hx
  · subst hx
    rw [OneMemClass.coe_one, ← weylMonomial_zero A, repr_weylMonomial_apply]
    simp [Finsupp.single_apply, UpperExponent.zero, Subtype.ext_iff, Prod.ext_iff]
  · have hne : ¬(-x.1.1, -x.1.2) = y.1 := fun h =>
      hx (UpperExponent.eq_zero_of_val_eq_neg (y := x) (y' := y) (h.symm.trans rfl)).1
    simp [symmetricMonomial, repr_weylMonomial_apply, Finsupp.single_apply, hne,
      Subtype.ext_iff]

/-- A symmetric element is determined by its upper coordinates. -/
lemma symmetricCoord_injective : Function.Injective (symmetricCoord A) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
  refine (weylBasis A).repr.injective ?_
  rw [ZeroMemClass.coe_zero, map_zero]
  ext z
  obtain ⟨y, hy⟩ := UpperExponent.exists_eq_or_eq_neg z
  have h0 : (weylBasis A).repr (x : QuantumTorus R (A ^ 2)) y.1 = 0 :=
    DFunLike.congr_fun hx y
  rcases hy with hy | hy <;> rw [hy] at h0
  · exact h0
  · rw [← repr_inversion, mem_symmetricSubalgebra.1 x.2] at h0
    exact h0

/-- The basis of the symmetric subalgebra formed by the unit and the symmetric elements. -/
def symmetricBasis : Basis UpperExponent R (symmetricSubalgebra (A ^ 2)) :=
  .ofRepr <| LinearEquiv.ofBijective (symmetricCoord A) ⟨symmetricCoord_injective A, fun f =>
    ⟨Finsupp.linearCombination R (symmetricVector A) f, by
      rw [← LinearMap.comp_apply, show symmetricCoord A ∘ₗ
        Finsupp.linearCombination R (symmetricVector A) = LinearMap.id from
        Finsupp.lhom_ext fun x c => by simp [symmetricCoord_symmetricVector]]
      rfl⟩⟩

/-- The vectors of the symmetric basis. -/
lemma symmetricBasis_eq_vector (x : UpperExponent) :
    symmetricBasis A x = symmetricVector A x := by
  apply (symmetricBasis A).repr.injective
  rw [Basis.repr_self]
  exact (symmetricCoord_symmetricVector A x).symm

/-- The symmetric basis contains the unit. -/
@[simp] lemma symmetricBasis_zero : symmetricBasis A UpperExponent.zero = 1 := by
  simp [symmetricBasis_eq_vector, symmetricVector]

/-- Away from the origin the symmetric basis consists of the symmetric elements. -/
lemma coe_symmetricBasis {x : UpperExponent} (hx : x ≠ .zero) :
    (symmetricBasis A x : QuantumTorus R (A ^ 2)) = symmetricMonomial A x.1.1 x.1.2 := by
  simp [symmetricBasis_eq_vector, symmetricVector, hx]

/-- The symmetric element of an arbitrary exponent, in the symmetric subalgebra. -/
def symmetricElement (x : ℤ × ℤ) : symmetricSubalgebra (A ^ 2) :=
  ⟨symmetricMonomial A x.1 x.2, symmetricMonomial_mem A _ _⟩

/-- Opposite exponents have the same symmetric element. -/
lemma symmetricElement_neg (x : ℤ × ℤ) : symmetricElement A (-x) = symmetricElement A x :=
  Subtype.ext <| by simp [symmetricElement, symmetricMonomial, add_comm]

/-- The symmetric element of the origin is twice the unit. -/
lemma symmetricElement_zero : symmetricElement A 0 = (2 : R) • symmetricBasis A .zero := by
  rw [symmetricBasis_zero, two_smul]
  exact Subtype.ext <| by simp [symmetricElement, symmetricMonomial, weylMonomial_zero]

/-- The symmetric element of a non-zero upper exponent is a basis vector. -/
lemma symmetricElement_upper {x : UpperExponent} (hx : x ≠ .zero) :
    symmetricElement A x.1 = symmetricBasis A x :=
  Subtype.ext (coe_symmetricBasis A hx).symm

/-- The product-to-sum formula in the symmetric subalgebra. -/
lemma symmetricElement_mul (x y : ℤ × ℤ) :
    symmetricElement A x * symmetricElement A y =
      ((A ^ (x.1 * y.2 - x.2 * y.1) : Rˣ) : R) • symmetricElement A (x + y) +
        ((A ^ (-(x.1 * y.2 - x.2 * y.1)) : Rˣ) : R) • symmetricElement A (x - y) :=
  Subtype.ext <| symmetricMonomial_mul A _ _ _ _

/-- Any symmetric element is a basis vector, or twice the unit. -/
lemma symmetricElement_cases (x : ℤ × ℤ) :
    ∃ y : UpperExponent, y.content = Int.gcd x.1 x.2 ∧
      (symmetricElement A x = symmetricBasis A y ∨
        symmetricElement A x = (2 : R) • symmetricBasis A y) := by
  obtain ⟨y, hy⟩ := UpperExponent.exists_eq_or_eq_neg x
  refine ⟨y, ?_, ?_⟩
  · rcases hy with hy | hy <;> simp [UpperExponent.content, hy]
  · have he : symmetricElement A x = symmetricElement A y.1 := by
      rcases hy with hy | hy <;> simp [hy, symmetricElement_neg]
    rw [he]
    by_cases h0 : y = .zero
    · subst h0
      exact Or.inr (symmetricElement_zero A)
    · exact Or.inl (symmetricElement_upper A h0)

/-- The structure constants of the symmetric basis lie in any additive monoid of scalars which
contains the powers of the parameter. -/
theorem repr_symmetricBasis_mul_mem (P : AddSubmonoid R) (hP : ∀ n : ℤ, ((A ^ n : Rˣ) : R) ∈ P)
    (i j k : UpperExponent) :
    (symmetricBasis A).repr (symmetricBasis A i * symmetricBasis A j) k ∈ P := by
  have h1 : (1 : R) ∈ P := by simpa using hP 0
  have hb : ∀ y : UpperExponent, (symmetricBasis A).repr (symmetricBasis A y) k ∈ P := fun y => by
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs
    exacts [h1, P.zero_mem]
  have hs : ∀ (n : ℤ) (x : ℤ × ℤ),
      (symmetricBasis A).repr (((A ^ n : Rˣ) : R) • symmetricElement A x) k ∈ P := fun n x => by
    obtain ⟨y, -, hy | hy⟩ := symmetricElement_cases A x <;>
      rw [hy] <;> simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply] <;> split_ifs
    · simpa using hP n
    · simp
    · simpa [mul_two] using P.add_mem (hP n) (hP n)
    · simp
  rcases eq_or_ne i .zero with rfl | hi
  · simpa using hb j
  rcases eq_or_ne j .zero with rfl | hj
  · simpa using hb i
  rw [← symmetricElement_upper A hi, ← symmetricElement_upper A hj, symmetricElement_mul, map_add,
    Finsupp.add_apply]
  exact P.add_mem (hs _ _) (hs _ _)

/-- The `k`-th power of the symmetric element of the primitive exponent below `x = k • v`. -/
def powerVector (x : UpperExponent) : symmetricSubalgebra (A ^ 2) :=
  symmetricElement A (x.1.1 / x.content, x.1.2 / x.content) ^ x.content

/-- The span of the unit and of the symmetric elements of the multiples of `v` by numbers smaller
than `n` in absolute value. -/
def lowerMultiples (v : ℤ × ℤ) (n : ℕ) : Submodule R (symmetricSubalgebra (A ^ 2)) :=
  span R (insert 1 ((fun m : ℤ => symmetricElement A (m • v)) '' {m | m.natAbs < n}))

/-- A power of a symmetric element is its multiple's plus a combination of smaller multiples'. -/
lemma exists_symmetricElement_pow (v : ℤ × ℤ) : ∀ k : ℕ, ∃ w ∈ lowerMultiples A v (k + 1),
    symmetricElement A v ^ (k + 1) = symmetricElement A ((k + 1 : ℤ) • v) + w
  | 0 => ⟨0, zero_mem _, by simp⟩
  | k + 1 => by
    set s := symmetricElement A v with hs
    have step : ∀ m : ℤ, symmetricElement A (m • v) * s =
        symmetricElement A ((m + 1) • v) + symmetricElement A ((m - 1) • v) := fun m => by
      have h0 : (m • v).1 * v.2 - (m • v).2 * v.1 = 0 := by simp; ring
      rw [hs, symmetricElement_mul, h0, neg_zero, zpow_zero, Units.val_one, one_smul, one_smul,
        add_smul, sub_smul, one_smul]
    have mem : ∀ m : ℤ, m.natAbs < k + 2 →
        symmetricElement A (m • v) ∈ lowerMultiples A v (k + 2) := fun m hm =>
      subset_span (Or.inr ⟨m, hm, rfl⟩)
    have hmul : ∀ w ∈ lowerMultiples A v (k + 1), w * s ∈ lowerMultiples A v (k + 2) := by
      intro w hw
      refine span_induction (fun u hu => ?_) (by simp) (fun u u' _ _ hu hu' => ?_)
        (fun c u _ hu => ?_) hw
      · rcases hu with rfl | ⟨m, hm, rfl⟩
        · simpa [hs] using mem 1 (by simp)
        · simp only [Set.mem_ofPred_eq] at hm
          rw [step]
          exact add_mem (mem _ (by omega)) (mem _ (by omega))
      · rw [add_mul]; exact add_mem hu hu'
      · rw [smul_mul_assoc]; exact smul_mem _ _ hu
    obtain ⟨w, hw, he⟩ := exists_symmetricElement_pow v k
    refine ⟨symmetricElement A (((k + 1 : ℤ) - 1) • v) + w * s,
      add_mem (mem _ (by omega)) (hmul w hw), ?_⟩
    rw [← hs] at he
    rw [pow_succ s, he, add_mul, step, add_assoc]
    push_cast
    rfl

/-- A power of a primitive symmetric element differs from its multiple's by smaller ones. -/
lemma exists_powerVector_eq_add (x : UpperExponent) :
    ∃ w ∈ span R (symmetricBasis A '' {y | y.content < x.content}),
      powerVector A x = symmetricBasis A x + w := by
  rcases eq_or_ne x .zero with rfl | hx
  · have e : powerVector A .zero = symmetricBasis A .zero := by
      simp [powerVector, UpperExponent.content_eq_zero.2 rfl]
    exact ⟨0, zero_mem _, e.trans (add_zero _).symm⟩
  obtain ⟨k, hk⟩ : ∃ k, x.content = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hx (UpperExponent.content_eq_zero.1 h)
  set v : ℤ × ℤ := (x.1.1 / x.content, x.1.2 / x.content) with hv
  have hk' : (x.content : ℤ) = k + 1 := by omega
  have hgcd : (x.content : ℤ) = Int.gcd x.1.1 x.1.2 := rfl
  have hxv : ((k + 1 : ℤ) • v) = x.1 := by
    rw [← hk', hv, hgcd]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, smul_eq_mul]
    exacts [Int.mul_ediv_cancel' (Int.gcd_dvd_left ..), Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)]
  have hg : Int.gcd v.1 v.2 = 1 := by
    have := congrArg (fun z : ℤ × ℤ => Int.gcd z.1 z.2) hxv
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left] at this
    have e : Int.natAbs (k + 1 : ℤ) = k + 1 := by omega
    rw [e, show Int.gcd x.1.1 x.1.2 = k + 1 from hk] at this
    nlinarith
  have hp : powerVector A x = symmetricElement A v ^ (k + 1) := by rw [powerVector, hk, hv, hk]
  rw [hp, ← symmetricElement_upper A hx, ← hxv]
  obtain ⟨w, hw, he⟩ := exists_symmetricElement_pow A v k
  refine ⟨w, span_le.2 ?_ hw, he⟩
  rintro _ (rfl | ⟨m, hm, rfl⟩)
  · rw [← symmetricBasis_zero A]
    exact subset_span ⟨_, show UpperExponent.content _ < x.content by
      rw [UpperExponent.content_eq_zero.2 rfl]; omega, rfl⟩
  · obtain ⟨y, hy, h⟩ := symmetricElement_cases A (m • v)
    have hmem : symmetricBasis A y ∈ span R (symmetricBasis A '' {y | y.content < x.content}) := by
      refine subset_span ⟨y, ?_, rfl⟩
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left, hg, mul_one] at hy
      simp only [Set.mem_ofPred_eq] at hm ⊢
      omega
    rcases h with h | h <;> simp only [SetLike.mem_coe] <;> rw [h]
    exacts [hmem, smul_mem _ _ hmem]

/-- There is a basis formed by the powers of the primitive symmetric elements. -/
lemma exists_basis_powerVector : ∃ c : Basis UpperExponent R (symmetricSubalgebra (A ^ 2)),
    ∀ x, c x = powerVector A x :=
  Basis.exists_eq_of_sub_mem_span (R := R) (M := symmetricSubalgebra (A ^ 2))
      (w := powerVector A) (symmetricBasis A) UpperExponent.content <| by
    intro x
    obtain ⟨w, hw, he⟩ := exists_powerVector_eq_add A x
    rw [he]
    convert hw using 1
    exact add_sub_cancel_left _ w

/-- The basis formed by the powers of the primitive symmetric elements. -/
def powerBasis : Basis UpperExponent R (symmetricSubalgebra (A ^ 2)) :=
  (exists_basis_powerVector A).choose

/-- The vectors of the basis of powers. -/
@[simp] lemma powerBasis_apply (x : UpperExponent) : powerBasis A x = powerVector A x :=
  (exists_basis_powerVector A).choose_spec x

end Canon.QuantumTorus
