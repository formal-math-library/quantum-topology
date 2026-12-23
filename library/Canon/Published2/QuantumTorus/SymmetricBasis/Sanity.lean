import Canon.Published2.QuantumTorus.SymmetricBasis
import Canon.Lemmas.Links2.QuantumTorus.SymmetricBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests of the two bases of the symmetric part of the quantum torus

* Both sets are bases, over every commutative ring and at every unit.
* Members: the unit, `l + l⁻¹`, `l ^ 2 + l⁻²` and the terms of the product
  `(l + l⁻¹) (m + m⁻¹)` in the first basis, `(l + l⁻¹) ^ 2` and not `l ^ 2 + l⁻²` in the second.
* What fails: with `e (0, 0) + e (0, 0) = 2` in the place of the unit the symmetrised monomials do
  not span over the field with two elements.
* The elements of the links of parallel copies: powers of the elements of primitive vectors, and the
  images of the classes of these links under the isomorphism of Frohman and Gelca.
-/

namespace Published2.QuantumTorus.SymmetricBasisSanity

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R] (t : Rˣ)

/-! ### The basis of symmetrised monomials -/

/-- The set is linearly independent and spans the symmetric part: it is a basis. -/
theorem symmetricBasis_basis : LinearIndepOn R id (symmetricBasis (R := R) t) ∧
    Submodule.span R (symmetricBasis (R := R) t) = ⊤ := by
  obtain ⟨b, -, -, hb⟩ := exists_basis_threaded (R := R) t
  exact hb ▸ ⟨b.linearIndependent.linearIndepOn_id, b.span_eq⟩

/-- The unit belongs to the basis. -/
theorem one_mem_symmetricBasis : 1 ∈ symmetricBasis (R := R) t :=
  Or.inl rfl

/-- The element `e (0, 0) + e (0, 0) = 2` does not belong to the basis, over the rational
numbers. -/
theorem two_notMem_symmetricBasis (t : ℚˣ) : 2 ∉ symmetricBasis t := by
  obtain ⟨b, h0, -, hb⟩ := exists_basis_threaded (R := ℚ) t
  rw [← hb]
  rintro ⟨o, ho⟩
  have h2 : b o = (2 : ℚ) • b none := by
    rw [ho, h0, ofNat_smul_eq_nsmul, two_nsmul, one_add_one_eq_two]
  have h3 := congrArg (fun x => b.repr x none) h2
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_apply, smul_eq_mul, mul_one] at h3
  split_ifs at h3 <;> norm_num at h3

/-- The elements `l + l⁻¹` and `l ^ 2 + l⁻²` belong to the basis, where `l = e (1, 0)`. -/
theorem zpow_add_zpow_mem_symmetricBasis : ∀ k ∈ ({1, 2} : Set ℤ), ∃ x ∈ symmetricBasis (R := R) t,
    (x : Skein.QuantumTorus R t detForm) =
      ((eUnit t detForm (1, 0) ^ k : (Skein.QuantumTorus R t detForm)ˣ) :
          Skein.QuantumTorus R t detForm) +
        ((eUnit t detForm (1, 0) ^ (-k) : (Skein.QuantumTorus R t detForm)ˣ) :
          Skein.QuantumTorus R t detForm) := by
  intro k hk
  refine ⟨threaded t detForm (k • (1, 0)), Or.inr ⟨_, ?_, rfl⟩, ?_⟩
  · rcases hk with rfl | rfl <;> decide
  · rw [coe_threaded, eUnit_zpow _ rfl, eUnit_zpow _ rfl, coe_eUnit, coe_eUnit, neg_smul]

/-- The product of `l + l⁻¹` and `m + m⁻¹` in the basis: `t` times the element of `(1, 1)` plus
`t⁻¹` times the element of `(1, -1)`. -/
theorem exists_mul_eq : ∃ x ∈ symmetricBasis (R := R) t, ∃ y ∈ symmetricBasis (R := R) t,
    threaded t detForm (1, 0) * threaded t detForm (0, 1) =
      (t : R) • x + ((t⁻¹ : Rˣ) : R) • y := by
  refine ⟨threaded t detForm (1, 1), Or.inr ⟨_, by decide, rfl⟩, threaded t detForm (1, -1),
    Or.inr ⟨_, by decide, rfl⟩, ?_⟩
  rw [threaded_mul_threaded, show detForm (1, 0) (0, 1) = 1 from rfl, zpow_one, zpow_neg_one]
  rfl

/-- With `2` in the place of the unit the symmetrised monomials do not span over the field with two
elements: the constant coefficient of a combination of the elements `e v + e (-v)` vanishes. -/
theorem span_threaded_ne_top (t : (ZMod 2)ˣ) :
    Submodule.span (ZMod 2) (Set.range (threaded t detForm)) ≠ ⊤ := by
  intro h
  have h1 : (1 : symmetricSubalgebra t detForm) ∈
      Submodule.span (ZMod 2) (Set.range (threaded t detForm)) := h ▸ Submodule.mem_top
  have h2 : ∀ x ∈ Submodule.span (ZMod 2) (Set.range (threaded t detForm)),
      (basis t detForm).repr (x : Skein.QuantumTorus (ZMod 2) t detForm) 0 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [coe_threaded, map_add, repr_e, repr_e, Finsupp.add_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases hv : v = 0
      · subst hv
        rw [if_pos rfl, if_pos neg_zero]
        rfl
      · rw [if_neg hv, if_neg (by simpa using hv), add_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add, Finsupp.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [Subalgebra.coe_smul, map_smul, Finsupp.smul_apply, hx, smul_zero]
  have h3 := h2 1 h1
  rw [OneMemClass.coe_one, ← e_zero (q := t) (ω := detForm), repr_e, Finsupp.single_eq_same] at h3
  exact one_ne_zero h3

/-! ### The elements of the links of parallel copies -/

/-- The empty link gives the unit. -/
theorem curvePower_zero : curvePower (R := R) t (0, 0) = 1 :=
  pow_zero _

/-- A simple closed curve of slope `(p, q)` gives `e (p, q) + e (-p, -q)`. -/
theorem curvePower_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    curvePower (R := R) t (p, q) = threaded t detForm (p, q) := by
  have hg : Int.gcd p q = 1 := Int.isCoprime_iff_gcd_eq_one.1 h
  rw [curvePower, hg, pow_one, Nat.cast_one, Int.ediv_one, Int.ediv_one]

/-- The link of `k` parallel copies of the curve of slope `(p, q)` gives the power `k` of the
element of the curve. -/
theorem curvePower_mul {p q : ℤ} (h : IsCoprime p q) (k : ℕ) :
    curvePower (R := R) t (k * p, k * q) = threaded t detForm (p, q) ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [Nat.cast_zero, zero_mul, zero_mul, pow_zero, curvePower_zero]
  · have hg : Int.gcd (k * p) (k * q) = k := by
      rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 h, Int.natAbs_natCast, mul_one]
    have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [curvePower, hg, Int.mul_ediv_cancel_left _ hk', Int.mul_ediv_cancel_left _ hk']

/-- The labels `v` and `-v` give the same element. -/
theorem curvePower_neg (v : ℤ × ℤ) : curvePower (R := R) t (-v) = curvePower t v :=
  QuantumTorus.curvePower_neg t v

/-- Two parallel copies of the curve of slope `(1, 0)`: the square `(l + l⁻¹) ^ 2` is
`l ^ 2 + l⁻² + 2`, so the element of the link is not the symmetrised monomial of its label. -/
theorem curvePower_two_zero :
    curvePower (R := R) t (2, 0) = threaded t detForm (2, 0) + 2 := by
  have h := curvePower_mul (R := R) t (p := 1) (q := 0) isCoprime_one_left 2
  rw [Nat.cast_ofNat, mul_one, mul_zero] at h
  rw [h, sq, threaded_mul_threaded, show detForm (1, 0) (1, 0) = 0 from rfl, neg_zero, zpow_zero,
    Units.val_one, one_smul, one_smul, sub_self, threaded_zero]
  rfl

/-- The isomorphism of Frohman and Gelca sends the class of the link labelled by `v`, in the skein
algebra of the torus, to the element of `v`: the link is made of `g` parallel copies of a simple
closed curve, and its class is the power `g` of the class of the curve. -/
theorem exists_algEquiv_skeinAlgebra :
    ∃ Υ : SkeinModule (thickenedOrientation Surface.torusOrientation) R t ≃ₐ[R]
        symmetricSubalgebra (R := R) t detForm,
      ∀ v : ℤ × ℤ, v ≠ 0 → Υ (curveClass Surface.torusOrientation R t
        (torusCurve (v.1 / Int.gcd v.1 v.2) (v.2 / Int.gcd v.1 v.2)) ^ Int.gcd v.1 v.2) =
        curvePower t v := by
  obtain ⟨Υ, -, hΥ⟩ := QuantumTorus.exists_algEquiv_skeinAlgebra (R := R) t
  exact ⟨Υ, hΥ⟩

/-! ### The basis of parallel copies -/

/-- The set is linearly independent and spans the symmetric part: it is a basis. -/
theorem powerBasis_basis : LinearIndepOn R id (powerBasis (R := R) t) ∧
    Submodule.span R (powerBasis (R := R) t) = ⊤ := by
  obtain ⟨b, -, -, hb⟩ := exists_basis_curvePower (R := R) t
  exact hb ▸ ⟨b.linearIndependent.linearIndepOn_id, b.span_eq⟩

/-- The powers `(l + l⁻¹) ^ k` belong to the basis, the unit among them. -/
theorem pow_mem_powerBasis (k : ℕ) : threaded (R := R) t detForm (1, 0) ^ k ∈ powerBasis t :=
  ⟨(k * 1, k * 0), curvePower_mul t isCoprime_one_left k⟩

/-- The element `l ^ 2 + l⁻²` of the other basis does not belong to this one, over the rational
numbers: it is the combination `(l + l⁻¹) ^ 2 - 2` of two members. -/
theorem threaded_notMem_powerBasis (t : ℚˣ) : threaded t detForm (2, 0) ∉ powerBasis t := by
  obtain ⟨b, h0, h1, hb⟩ := exists_basis_curvePower (R := ℚ) t
  rw [← hb]
  rintro ⟨o, ho⟩
  have h2 : b o + (2 : ℚ) • b none = b (some ⟨(2, 0), Or.inl two_pos⟩) := by
    rw [ho, h0, h1, ofNat_smul_eq_nsmul, two_nsmul, one_add_one_eq_two]
    exact (curvePower_two_zero t).symm
  have h3 := congrArg (fun x => b.repr x none) h2
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_apply, smul_eq_mul, mul_one, reduceCtorEq,
    if_false] at h3
  split_ifs at h3 <;> norm_num at h3

end Published2.QuantumTorus.SymmetricBasisSanity
