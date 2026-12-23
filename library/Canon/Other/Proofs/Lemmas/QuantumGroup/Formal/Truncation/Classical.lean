import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalHom
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalPrimitive
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GenericImage
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TopologicalSpanning
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Hopf
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Central group-like elements of the truncated quantum group

The constant term maps the quantum group modulo a positive power of `ℏ` to the classical limit,
compatibly with the comultiplications. For standard data a central group-like element of the
truncation which has constant term one is one, as a first non-zero coefficient would be a central
element of the classical limit doubled by the comultiplication followed by the multiplication.

## Main definitions

* `Canon.FormalQuantumGroup.truncClassical`: the constant term.

## Main statements

* `Canon.FormalQuantumGroup.eq_one_of_isGroupLikeElem_of_central`
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {N : ℕ}

variable (a d N) in
/-- The constant term of the class of a series modulo a positive power of `ℏ`. -/
def truncClassical : Truncation a d (N + 1) →ₐ[k] Classical a k where
  toFun := Quotient.lift (classicalConst a) fun x y hxy ↦ by
    rw [← sub_eq_zero, ← map_sub, ← TwoSidedIdeal.mem_ker]
    refine TwoSidedIdeal.span_le.2 ?_ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
    rintro z (hz | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    · exact Classical.mk_constantCoeff_rel d hz
    · simp
  map_one' := map_one (classicalConst a)
  map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact map_mul (classicalConst a) x y
  map_zero' := map_zero (classicalConst a)
  map_add' := by rintro ⟨x⟩ ⟨y⟩; exact map_add (classicalConst a) x y
  commutes' c := (classicalConst a).commutes c

@[simp]
theorem truncClassical_truncMk (u : PowerSeries (Free I k)) :
    truncClassical a d N (truncMk a d (N + 1) u) = Classical.mk a k (constantCoeff u) := rfl

@[simp]
theorem truncClassical_truncSym (x : Free I k) :
    truncClassical a d N (truncSym a d (N + 1) x) = Classical.mk a k x := by
  simp [truncSym, constSeries]

theorem truncClassical_algebraMap (r : PowerSeries k) :
    truncClassical a d N (algebraMap (TruncScalar k (N + 1)) (Truncation a d (N + 1))
        (Ideal.Quotient.mk _ r)) = algebraMap k (Classical a k) (constantCoeff r) := by
  rw [algebraMap_truncation, truncClassical_truncMk, scalarSeries,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, AlgHom.commutes,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The constant term is semilinear for the constant term of the scalars. -/
theorem truncClassical_smul (r : PowerSeries k) (x : Truncation a d (N + 1)) :
    truncClassical a d N ((Ideal.Quotient.mk _ r : TruncScalar k (N + 1)) • x) =
      constantCoeff r • truncClassical a d N x := by
  rw [Algebra.smul_def, map_mul, truncClassical_algebraMap, ← Algebra.smul_def]

theorem truncClassical_param_pow_mul {m : ℕ} (hm : m ≠ 0) (x : Truncation a d (N + 1)) :
    truncClassical a d N
      (algebraMap (TruncScalar k (N + 1)) (Truncation a d (N + 1)) (truncParam k (N + 1)) ^ m *
        x) = 0 := by
  rw [truncParam, map_mul, map_pow, truncClassical_algebraMap, constantCoeff_X, map_zero,
    zero_pow hm, zero_mul]

/-- The projection takes multiples by series to multiples by their classes. -/
theorem truncProj_smul (s : PowerSeries k) (x : FormalQuantumGroup a d) :
    truncProj a d N (s • x) = (Ideal.Quotient.mk _ s : TruncScalar k N) • truncProj a d N x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  rfl

theorem truncProj_surjective : Function.Surjective (truncProj a d N) := fun z ↦ by
  obtain ⟨u, rfl⟩ := truncMk_surjective z
  exact ⟨mk a d u, rfl⟩

/-- The constant term commutes with the comultiplication followed by the multiplication. -/
theorem truncClassical_mul'_comul [IsSymmetrisedCartan a d] (x : Truncation a d (N + 1)) :
    truncClassical a d N
        (LinearMap.mul' (TruncScalar k (N + 1)) _
          (Coalgebra.comul (R := TruncScalar k (N + 1)) x)) =
      LinearMap.mul' k _ (Classical.comul a k (truncClassical a d N x)) := by
  let φ := truncClassical a d N
  let Φ : Truncation a d (N + 1) ⊗[TruncScalar k (N + 1)] Truncation a d (N + 1) →+
      Classical a k ⊗[k] Classical a k :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun p ↦ AddMonoidHom.mk' (fun q ↦ φ p ⊗ₜ[k] φ q)
          fun q q' ↦ by rw [map_add, TensorProduct.tmul_add])
        fun p p' ↦ AddMonoidHom.ext fun q ↦ by simp [TensorProduct.add_tmul])
      fun r p q ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp [φ, truncClassical_smul, TensorProduct.smul_tmul]
  have hΦ : ∀ p q, Φ (p ⊗ₜ q) = φ p ⊗ₜ φ q := fun _ _ ↦ rfl
  have hΦmul : ∀ s t, Φ (s * t) = Φ s * Φ t := fun s t ↦ by
    induction s with
    | zero => simp
    | tmul p q =>
      induction t with
      | zero => simp
      | tmul p' q' => simp [hΦ]
      | add t t' ht ht' => rw [mul_add, map_add, map_add, mul_add, ht, ht']
    | add s s' hs hs' => rw [add_mul, map_add, map_add, add_mul, hs, hs']
  have hmul : ∀ t, φ (LinearMap.mul' (TruncScalar k (N + 1)) _ t) = LinearMap.mul' k _ (Φ t) :=
    fun t ↦ by
      induction t with
      | zero => simp
      | tmul p q => simp [hΦ]
      | add t t' ht ht' => simp [ht, ht']
  refine (hmul _).trans (congrArg _ ?_)
  change Φ (truncComul a d (N + 1) x) = Classical.comul a k (φ x)
  have hx : x ∈ Algebra.adjoin (TruncScalar k (N + 1))
      (Set.range fun z ↦ truncSym a d (N + 1) (FreeAlgebra.ι k z)) :=
    adjoin_truncSym a d (N + 1) ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    have hK : ∀ i e, φ (truncK a d (N + 1) i e) = 1 := fun i e ↦ by
      simp [φ, truncK, kSeries, expSeries, ← coeff_zero_eq_constantCoeff_apply]
    have hd : ∀ y, y ∈ Classical.lieAlgebra a k → Classical.comul a k y = y ⊗ₜ 1 + 1 ⊗ₜ y :=
      fun y hy ↦ Classical.comul_of_mem_lieAlgebra hy
    rcases z with i | i | i
    · change Φ (truncComul a d (N + 1) (truncSym a d (N + 1) (freeH i))) =
        Classical.comul a k (φ (truncSym a d (N + 1) (freeH i)))
      rw [truncComul_H, map_add, hΦ, hΦ,
        map_one]
      simp only [φ, truncClassical_truncSym, Classical.mk_freeH]
      exact (hd _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩))).symm
    · change Φ (truncComul a d (N + 1) (truncSym a d (N + 1) (freeE i))) =
        Classical.comul a k (φ (truncSym a d (N + 1) (freeE i)))
      rw [truncComul_E, map_add, hΦ,
        hΦ, map_one, hK]
      simp only [φ, truncClassical_truncSym, Classical.mk_freeE]
      exact (hd _ (LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨i, rfl⟩)))).symm
    · change Φ (truncComul a d (N + 1) (truncSym a d (N + 1) (freeF i))) =
        Classical.comul a k (φ (truncSym a d (N + 1) (freeF i)))
      rw [truncComul_F, map_add, hΦ,
        hΦ, map_one, hK]
      simp only [φ, truncClassical_truncSym, Classical.mk_freeF]
      exact (hd _ (LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩)))).symm
  | algebraMap r =>
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, hΦ, map_one,
      truncClassical_algebraMap, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | mul y z _ _ hy hz => rw [map_mul, hΦmul, hy, hz, map_mul, map_mul]

section Standard

variable [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- An element with constant term zero is a multiple of `ℏ`. -/
theorem exists_eq_param_mul_of_truncClassical {z : Truncation D.a d (N + 1)}
    (hz : truncClassical D.a d N z = 0) :
    ∃ y, z = algebraMap (TruncScalar k (N + 1)) (Truncation D.a d (N + 1))
      (truncParam k (N + 1)) * y := by
  obtain ⟨u, rfl⟩ := truncMk_surjective z
  obtain ⟨y, hy⟩ := exists_eq_X_smul_of_classicalHom_eq_zero d (x := mk D.a d u) hz
  exact ⟨truncProj D.a d (N + 1) y,
    by rw [truncParam, ← Algebra.smul_def, ← truncProj_smul, ← hy, truncProj_mk]⟩

include h

/-- An element of the truncation killed by `ℏ ^ m` is a multiple of `ℏ ^ (N - m)`. -/
theorem exists_eq_param_pow_mul {m : ℕ} (hm : m ≤ N) {z : Truncation D.a d N}
    (hz : algebraMap (TruncScalar k N) (Truncation D.a d N) (truncParam k N) ^ m * z = 0) :
    ∃ y, z = algebraMap (TruncScalar k N) (Truncation D.a d N) (truncParam k N) ^ (N - m) * y := by
  obtain ⟨x, rfl⟩ := truncProj_surjective z
  rw [truncParam, ← map_pow, ← map_pow, ← Algebra.smul_def, ← truncProj_smul] at hz
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon)
    ((X : PowerSeries k) ^ m • x)
  rw [← hu, show (definingIdeal D.a d).ringCon.mk' u = mk D.a d u from rfl] at hz
  rw [truncProj_mk, ← map_zero (truncMk D.a d N), truncMk_eq_iff, sub_zero] at hz
  obtain ⟨y, hy⟩ := exists_smul_eq_of_mem_truncIdeal hz
  refine ⟨truncProj D.a d N y, ?_⟩
  rw [truncParam, ← map_pow, ← map_pow, ← Algebra.smul_def, ← truncProj_smul]
  refine congrArg _ (sub_eq_zero.1 (h.isTopologicalBasis.eq_zero_of_smul_eq_zero
    (pow_ne_zero m X_ne_zero) ?_))
  rw [smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' hm, sub_eq_zero, ← hy]
  exact hu.symm

variable [IsSymmetrisedCartan D.a d]

/-- A central group-like element with constant term one is one. -/
theorem eq_one_of_isGroupLikeElem_of_central {c : Truncation D.a d (N + 1)}
    (hc : IsGroupLikeElem (TruncScalar k (N + 1)) c) (hcen : ∀ x, Commute c x)
    (h₁ : truncClassical D.a d N c = 1) : c = 1 := by
  set t := algebraMap (TruncScalar k (N + 1)) (Truncation D.a d (N + 1))
    (truncParam k (N + 1)) with ht
  have htc : ∀ i x, Commute (t ^ i) x := fun i x ↦ (Algebra.commute_algebraMap_left _ x).pow_left i
  have hstep : ∀ m ≤ N, ∃ x, c = 1 + t ^ (m + 1) * x := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨x, hx⟩ := exists_eq_param_mul_of_truncClassical (z := c - 1)
        (by rw [map_sub, h₁, map_one, sub_self])
      exact ⟨x, by rw [zero_add, pow_one, ht, ← hx, add_sub_cancel]⟩
    | succ m ih =>
      intro hm
      obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hm)
      let ψ := (LinearMap.mul' (TruncScalar k (N + 1)) (Truncation D.a d (N + 1))).comp
        (Coalgebra.comul (R := TruncScalar k (N + 1)))
      have hψ1 : ψ 1 = 1 := by simp [ψ, Algebra.TensorProduct.one_def]
      have hψt : ψ (t ^ (m + 1) * x) = t ^ (m + 1) * ψ x := by
        simp only [t, ← map_pow, ← Algebra.smul_def, map_smul]
      have hψ : ψ c = c * c := by simp [ψ, hc.comul_eq_tmul_self]
      have hkill : ∀ z, t ^ (m + 1) * z = 0 → truncClassical D.a d N z = 0 := fun z hz ↦ by
        obtain ⟨y, hy⟩ := exists_eq_param_pow_mul h (by omega) hz
        rw [hy]
        exact truncClassical_param_pow_mul (by omega) y
      have h₂ : t ^ (m + 1) * (ψ x - (x + x) - t ^ (m + 1) * (x * x)) = 0 := by
        rw [hx, map_add, hψt, hψ1, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
          ← mul_assoc (t ^ (m + 1) * x), mul_assoc (t ^ (m + 1)) x (t ^ (m + 1)),
          ← (htc (m + 1) x).eq] at hψ
        rw [mul_sub, mul_sub, mul_add]
        linear_combination (norm := noncomm_ring) hψ
      have hcl : ∀ y, truncClassical D.a d N x * truncClassical D.a d N y =
          truncClassical D.a d N y * truncClassical D.a d N x := fun y ↦ by
        rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
        refine hkill _ ?_
        have e := (hcen y).eq
        rw [hx, add_mul, mul_add, one_mul, mul_one, add_right_inj, mul_assoc, ← mul_assoc y,
          ← (htc (m + 1) y).eq, mul_assoc] at e
        rw [mul_sub, e, sub_self]
      have h0 : truncClassical D.a d N x = 0 := by
        refine Classical.eq_zero_of_doubling_of_central h.isFiniteType ?_ fun y ↦ ?_
        · have e := hkill _ h₂
          rw [map_sub, map_sub, ht, truncClassical_param_pow_mul (by omega), sub_zero,
            map_add, sub_eq_zero, ← two_smul k] at e
          rw [← e]
          exact (truncClassical_mul'_comul x).symm
        · obtain ⟨u, rfl⟩ := Classical.mk_surjective D.a k y
          rw [← truncClassical_truncSym (d := d) (N := N) u]
          exact hcl _
      obtain ⟨y, hy⟩ := exists_eq_param_mul_of_truncClassical h0
      exact ⟨y, by rw [hx, hy, pow_succ t (m + 1), mul_assoc]⟩
  obtain ⟨x, hx⟩ := hstep N le_rfl
  rw [hx, ht, ← map_pow, truncParam_pow, map_zero, zero_mul, add_zero]

end Standard

end Canon.FormalQuantumGroup

end
