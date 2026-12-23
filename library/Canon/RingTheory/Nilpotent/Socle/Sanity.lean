import Canon.RingTheory.Nilpotent.Socle
import Mathlib.RingTheory.DualNumber

universe u

namespace NilpotentSocleSanity

open Polynomial DualNumber AlgebraicGeometry Pointwise

/-- The nilradical of a field, and of a product of two fields, is zero. -/
theorem nilradical_field_and_prod_eq_bot (K L : Type*) [Field K] [Field L] :
    nilradical K = ⊥ ∧ nilradical (K × L) = ⊥ :=
  ⟨nilradical_eq_bot_iff.mpr inferInstance, nilradical_eq_bot_iff.mpr inferInstance⟩

instance dualNumber_finite (K : Type*) [Field K] : Module.Finite K K[ε] :=
  inferInstanceAs (Module.Finite K (K × K))

instance dualNumber_isArtinianRing (K : Type*) [Field K] : IsArtinianRing K[ε] :=
  IsArtinianRing.of_finite K K[ε]

/-- In a local ring the only idempotent elements are `0` and `1`. -/
theorem idempotent_trivial_of_isLocalRing {A : Type*} [CommRing A] [IsLocalRing A] (e : A)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · exact Or.inr (h.mul_left_cancel (he.trans (mul_one e).symm))
  · exact Or.inl (h.mul_left_cancel (by rw [sub_mul, one_mul, he, sub_self, mul_zero]))

/-- The nilradical of `K[ε]` is `(ε)`. -/
theorem nilradical_dualNumber (K : Type*) [Field K] : nilradical K[ε] = Ideal.span {ε} := by
  ext x
  rw [mem_nilradical, DualNumber.isNilpotent_iff_eps_dvd, Ideal.mem_span_singleton]

/-- Test (case `n = 2`): `K[x]/(x²) = K[ε]` is an indecomposable annihilator algebra. -/
theorem isAnnihilatorAlgebra_dualNumber (K : Type*) [Field K] :
    Algebra.IsAnnihilatorAlgebra K K[ε] := by
  refine ⟨inferInstance, idempotent_trivial_of_isLocalRing, ?_⟩
  rw [nilradical_dualNumber, Ne, Ideal.span_singleton_eq_bot]
  intro h
  simpa using congrArg TrivSqZeroExt.snd h

/-- Non-instance: a field is not an annihilator algebra over itself (its nilradical is zero). -/
theorem not_isAnnihilatorAlgebra_field (K : Type*) [Field K] :
    ¬ Algebra.IsAnnihilatorAlgebra K K := fun h =>
  h.2.2 (nilradical_eq_bot_iff.mpr inferInstance)

/-- Non-instance: `K[ε] × K` has a nonzero nilradical but is decomposable (the idempotent
`(0, 1)`), so it is not an annihilator algebra. -/
theorem not_isAnnihilatorAlgebra_prod (K : Type*) [Field K] :
    ¬ Algebra.IsAnnihilatorAlgebra K (K[ε] × K) := by
  rintro ⟨-, hidem, -⟩
  rcases hidem (0, 1) (by simp [IsIdempotentElem]) with h | h <;> simp [Prod.ext_iff] at h

/-- Degenerate case: the socle of a field is the whole field (its nilradical is zero). -/
theorem socle_field (K : Type*) [Field K] : Ring.socle K = ⊤ := by
  rw [Ring.socle, nilradical_eq_bot_iff.mpr inferInstance, Submodule.annihilator_bot]

/-- Test (case `n = 2`): the socle of `K[x]/(x²) = K[ε]` is `(ε)`. -/
theorem socle_dualNumber (K : Type*) [Field K] : Ring.socle K[ε] = Ideal.span {ε} := by
  ext y
  rw [Ring.socle, nilradical_dualNumber, Ideal.span, Submodule.mem_annihilator_span_singleton,
    ← Ideal.span, Ideal.mem_span_singleton, ← DualNumber.fst_eq_zero_iff_eps_dvd, smul_eq_mul]
  constructor
  · intro h
    simpa using congrArg TrivSqZeroExt.snd h
  · intro h
    ext <;> simp [h]

/-- The reduction has the same underlying points: `X_red → X` is surjective. -/
theorem range_reduction_hom (X : Scheme.{u}) : Set.range X.reduction.hom = Set.univ := by
  change Set.range X.nilradical.subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
  rfl

/-- The ideal sheaf cut out by `X_red → X` is the nilradical of `X`. -/
theorem ker_reduction_hom (X : Scheme.{u}) : X.reduction.hom.ker = X.nilradical :=
  X.nilradical.ker_subschemeι

/-- A reduced scheme is its own reduction: `X_red → X` is an isomorphism. -/
theorem isIso_reduction_hom (X : Scheme.{u}) [IsReduced X] : CategoryTheory.IsIso X.reduction.hom :=
  (Scheme.isIso_subschemeι_iff_eq_bot _).mpr X.nilradical_eq_bot

variable (p : ℕ) [Fact p.Prime]

/-- `π_p(q) = 1`. -/
theorem cyclotomicReductionHom_root :
    AdjoinRoot.cyclotomicReductionHom p (AdjoinRoot.root (cyclotomic p ℤ)) = 1 :=
  AdjoinRoot.lift_root _

/-- `π_p : ℤ[q] → ℤ/pℤ` is surjective. -/
theorem cyclotomicReductionHom_surjective :
    Function.Surjective (AdjoinRoot.cyclotomicReductionHom p) := by
  intro x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨n, map_intCast _ n⟩

omit [Fact p.Prime] in
/-- `q` acts as the identity on `π_p(M)`. -/
theorem root_smul_cyclotomicReduction (M : Type*) [AddCommGroup M]
    [Module (AdjoinRoot (cyclotomic p ℤ)) M] (m : AdjoinRoot.CyclotomicReduction p M) :
    AdjoinRoot.root (cyclotomic p ℤ) • m = m := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have hx : AdjoinRoot.root (cyclotomic p ℤ) • x - x =
      (1 - AdjoinRoot.root (cyclotomic p ℤ)) • (-x) := by
    rw [smul_neg, sub_smul, one_smul, neg_sub]
  rw [hx]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- `π_p(ℤ[q]) = ℤ[q]/(1 - q)` is not zero: `1 - q` is not a unit. -/
theorem nontrivial_cyclotomicReduction_self :
    Nontrivial (AdjoinRoot.CyclotomicReduction p (AdjoinRoot (cyclotomic p ℤ))) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro h
  have h1 : (1 : AdjoinRoot (cyclotomic p ℤ)) ∈
      (1 - AdjoinRoot.root (cyclotomic p ℤ)) • (⊤ : Submodule _ (AdjoinRoot (cyclotomic p ℤ))) :=
    h ▸ Submodule.mem_top
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
  have := congrArg (AdjoinRoot.cyclotomicReductionHom p) hy
  simp [smul_eq_mul, cyclotomicReductionHom_root] at this

end NilpotentSocleSanity
