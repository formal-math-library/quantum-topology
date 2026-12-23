/-
Tests for the basis of a quantum torus over its centre.
-/
import Canon.Published2.QuantumTorus.CenterBasis
import Canon.Published3.QuantumTorus.CenterBasis
import Canon.Published3.QuantumTorus.CentralExponents.Sanity
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.FiniteType

/-!
# Tests for `Published3.QuantumTorus.centerBasis`

The basis vectors are the generators of the chosen representatives, every generator is a central
multiple of one of them, and the rank of the quantum torus over its centre is the index of the
subgroup of central exponents.  In rank two, at `q ^ 2` of order `N`, it is `N ^ 2`, and the `N ^ 2`
generators `e (i, j)` with `0 ≤ i, j < N` form such a basis.
-/

namespace Published3.QuantumTorus.CenterBasisSanity

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  {ω : Λ →+ Λ →+ ℤ}

/-- Value. The basis vector of the class `c` is the generator of its representative. -/
theorem centerBasis_apply (s : Λ ⧸ centralExponents q ω → Λ)
    (hs : ∀ c, (s c : Λ ⧸ centralExponents q ω) = c) (c : Λ ⧸ centralExponents q ω) :
    centerBasis s hs c = e q ω (s c) :=
  Module.Basis.mk_apply _ _ _

/-- Property of the source. Every generator is a central multiple of one basis vector: the
coordinate of `e a` at the class of `a` is the central element `q ^ (-ω (a - r) r) e (a - r)`, for
the representative `r` of the class, and the other coordinates are `0`. -/
theorem repr_generator (s : Λ ⧸ centralExponents q ω → Λ)
    (hs : ∀ c, (s c : Λ ⧸ centralExponents q ω) = c) (a : Λ) :
    ((centerBasis s hs).repr (e q ω a) a : Skein.QuantumTorus R q ω) =
        (q ^ (-ω (a - s a) (s a)) : Rˣ) • e q ω (a - s a) ∧
      ∀ c, c ≠ (a : Λ ⧸ centralExponents q ω) → (centerBasis s hs).repr (e q ω a) c = 0 := by
  have ha : a - s a ∈ centralExponents q ω := by
    have h := QuotientAddGroup.eq.1 (hs a)
    rwa [← sub_eq_neg_add] at h
  let z : Subalgebra.center R (Skein.QuantumTorus R q ω) :=
    ⟨(q ^ (-ω (a - s a) (s a)) : Rˣ) • e q ω (a - s a),
      Subalgebra.smul_mem _ (e_mem_center ha) _⟩
  have hz : (z : Skein.QuantumTorus R q ω) =
    (q ^ (-ω (a - s a) (s a)) : Rˣ) • e q ω (a - s a) := rfl
  have h : (centerBasis s hs).repr (e q ω a) = Finsupp.single (a : Λ ⧸ centralExponents q ω) z := by
    rw [← (centerBasis s hs).repr.apply_symm_apply (Finsupp.single _ z),
      Module.Basis.repr_symm_single, centerBasis_apply]
    congr 1
    rw [Subalgebra.smul_def, hz, smul_eq_mul, Units.smul_def, smul_mul_assoc, e_mul_e, smul_smul,
      ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
      sub_add_cancel]
  rw [h, Finsupp.single_eq_same]
  exact ⟨rfl, fun c hc => Finsupp.single_eq_of_ne hc⟩

/-- Value. In rank two at `q = i`, with `(1, 1)` for the representative of the class of `(3, 1)`,
the coordinate of `e (3, 1)` is `-e (2, 0)`. -/
theorem repr_I {q : ℂˣ} (hq : (q : ℂ) = Complex.I)
    (s : (ℤ × ℤ) ⧸ centralExponents q detForm → ℤ × ℤ)
    (hs : ∀ c, (s c : (ℤ × ℤ) ⧸ centralExponents q detForm) = c) (h : s ((3, 1) : ℤ × ℤ) = (1, 1)) :
    ((centerBasis s hs).repr (e q detForm (3, 1)) ((3, 1) : ℤ × ℤ) :
      Skein.QuantumTorus ℂ q detForm) = -e q detForm (2, 0) := by
  have hd : detForm (2, 0) (1, 1) = 2 := by decide
  rw [(repr_generator s hs (3, 1)).1, h, Prod.mk_sub_mk]
  norm_num [hd, Units.smul_def, hq, zpow_neg]

/-- Property of the source. The rank of the quantum torus over its centre is the index of the
subgroup of central exponents. -/
theorem finrank_center :
    Module.finrank (Subalgebra.center R (Skein.QuantumTorus R q ω)) (Skein.QuantumTorus R q ω) =
      (centralExponents q ω).index := by
  have : Nontrivial (Skein.QuantumTorus R q ω) := ⟨⟨_, _, e_ne_zero (0 : Λ)⟩⟩
  exact Module.finrank_eq_nat_card_basis (centerBasis Quotient.out fun c => Quotient.out_eq' c)

/-- Example. In rank two, with `q ^ 2` of order `N`, the rank over the centre is `N ^ 2`. -/
theorem finrank_center_detForm :
    Module.finrank (Subalgebra.center R (Skein.QuantumTorus R q detForm))
      (Skein.QuantumTorus R q detForm) = orderOf (q ^ 2) ^ 2 := by
  have h : centralExponents q detForm =
      (AddSubgroup.zmultiples (orderOf (q ^ 2) : ℤ)).prod
        (AddSubgroup.zmultiples (orderOf (q ^ 2) : ℤ)) := by
    ext a
    rw [CentralExponentsSanity.mem_detForm_iff, AddSubgroup.mem_prod, Int.mem_zmultiples_iff,
      Int.mem_zmultiples_iff]
  rw [finrank_center, h, AddSubgroup.index_prod, Int.index_zmultiples, Int.natAbs_natCast,
    ← pow_two]

/-- Link. In rank two, with `q ^ 2` of order `N`, the representatives with coordinates from `0` to
`N - 1` give the basis `Published2.QuantumTorus.centerBasis`. -/
theorem exists_centerBasis_eq {N : ℕ} [NeZero N] (hq : orderOf (q ^ 2) = N) :
    ∃ (s : (ℤ × ℤ) ⧸ centralExponents q detForm → ℤ × ℤ)
      (hs : ∀ c, (s c : (ℤ × ℤ) ⧸ centralExponents q detForm) = c), ∀ i j : Fin N,
        centerBasis s hs (((i : ℤ), (j : ℤ)) : ℤ × ℤ) =
          Published2.QuantumTorus.centerBasis hq (i, j) := by
  have h (a b : ℤ × ℤ) : (a : (ℤ × ℤ) ⧸ centralExponents q detForm) = b ↔
      a.1 ≡ b.1 [ZMOD N] ∧ a.2 ≡ b.2 [ZMOD N] := by
    rw [QuotientAddGroup.eq, CentralExponentsSanity.mem_detForm_iff, hq, neg_add_eq_sub,
      Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    rfl
  refine ⟨fun c => (c.out.1 % N, c.out.2 % N), fun c =>
    ((h _ _).2 ⟨Int.mod_modEq _ _, Int.mod_modEq _ _⟩).trans (Quotient.out_eq' c), fun i j => ?_⟩
  have hv (k : Fin N) : ((k : ℕ) : ℤ) % N = k :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 k.2)
  have h' := (h (QuotientAddGroup.mk ((i : ℤ), (j : ℤ))).out ((i : ℤ), (j : ℤ))).1
    (Quotient.out_eq' _)
  rw [centerBasis_apply, Published2.QuantumTorus.centerBasis, Module.Basis.mk_apply]
  exact congrArg (e q detForm) (Prod.ext (Eq.trans h'.1 (hv i)) (Eq.trans h'.2 (hv j)))

end Published3.QuantumTorus.CenterBasisSanity
