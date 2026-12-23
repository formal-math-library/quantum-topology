import Canon.Lemmas.RingTheory.BooleanQuotientFlat
import Canon.Lemmas.RingTheory.CompleteLocalRing
import Canon.Lemmas.RingTheory.PowerSeriesIdealGenerators
import Canon.RingTheory.CompleteIntersection.NumericalCriterion
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.MvPowerSeries.Equiv

noncomputable section

universe u

open CategoryTheory IsLocalRing Algebra

namespace Algebra.NumericalCriterionSanity

section Objects

variable (O : Type u) [CommRing O]

/-- The zero ring is not an object of `C_O`: a local ring is nontrivial.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem not_isCompleteLocalNoetherian_punit : ¬ IsCompleteLocalNoetherian O PUnit.{u + 1} :=
  fun h ↦ haveI := h.isLocalRing.toNontrivial; false_of_nontrivial_of_subsingleton PUnit.{u + 1}

/-- `ℂ` is not an object of `C_ℝ`: it is a complete noetherian local ring, but its residue
field `ℂ` is not the image of `ℝ`.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem not_isCompleteLocalNoetherian_complex : ¬ IsCompleteLocalNoetherian ℝ ℂ := by
  rintro ⟨hl, -, -, hs⟩
  obtain ⟨x, hx⟩ := hs (Ideal.Quotient.mk _ Complex.I)
  have hbot : @maximalIdeal ℂ _ hl = ⊥ := maximalIdeal_eq_bot
  rw [Ideal.Quotient.eq, hbot, Ideal.mem_bot, sub_eq_zero] at hx
  simpa [Complex.coe_algebraMap] using congrArg Complex.im hx

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- A complete noetherian local ring `O` (for instance a complete discrete valuation ring) is an
object of `C_O` over itself.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem isCompleteLocalNoetherian_self : IsCompleteLocalNoetherian O O where
  isLocalRing := inferInstance
  isNoetherianRing := inferInstance
  isAdicComplete := inferInstance
  surjective_residue y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, rfl⟩

/-- The augmented ring `(O, id)`. -/
def base : AugmentedCompleteLocalAlgCat O :=
  ⟨Over.mk (𝟙 (CommAlgCat.of O O)), isCompleteLocalNoetherian_self O⟩

/-- Each augmented ring `(A, π_A)` has exactly one morphism to `(O, id)`, namely `π_A`:
morphisms of `C_O^•` commute with the augmentations.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem unique_hom_base (X : AugmentedCompleteLocalAlgCat O) :
    Nonempty (X ⟶ base O) ∧ Subsingleton (X ⟶ base O) := by
  refine ⟨⟨ObjectProperty.homMk (Over.homMk X.obj.hom (by simp [base]))⟩, ⟨fun f g ↦ ?_⟩⟩
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (cancel_mono (𝟙 _)).1 ((Over.w f.hom).trans (Over.w g.hom).symm)

/-- `O` is a finite flat object of `C_O`.
Catalogue: nt-def-finite-flat-object-of-c-o. -/
theorem isFiniteFlat_self : IsFiniteFlat O O where
  toIsCompleteLocalNoetherian := isCompleteLocalNoetherian_self O
  finite := inferInstance
  flat := inferInstance

end Objects

section FiniteFlat

variable (O : Type u) [CommRing O]

/-- The zero ring is not finite flat, although it is finite and torsion-free over `O`: it is
not an object of `C_O`.
Catalogue: nt-def-finite-flat-object-of-c-o. -/
theorem not_isFiniteFlat_punit : ¬ IsFiniteFlat O PUnit.{u + 1} :=
  fun h ↦ not_isCompleteLocalNoetherian_punit O h.toIsCompleteLocalNoetherian

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- The residue field `k = O/𝔪_O` of a discrete valuation ring is not finite flat: a
uniformiser kills it.
Catalogue: nt-def-finite-flat-object-of-c-o. -/
theorem not_isFiniteFlat_residueField : ¬ IsFiniteFlat O (ResidueField O) := by
  rintro ⟨-, -, hflat⟩
  have htf : Module.IsTorsionFree O (ResidueField O) := inferInstance
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hreg : IsRegular ϖ := isRegular_iff_ne_zero.2 hϖ.ne_zero
  have h : ϖ • (1 : ResidueField O) = ϖ • (0 : ResidueField O) := by
    rw [smul_zero, Algebra.smul_def, mul_one, ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact (mem_maximalIdeal _).2 hϖ.not_isUnit
  exact one_ne_zero (htf.isSMulRegular hreg h)

/-- Over a Dedekind domain `O`, such as the discrete valuation ring of the source, a finitely
generated module is flat exactly when it has no torsion: the finite flat objects are the objects
of `C_O` that are finitely generated and torsion-free as `O`-modules.
Catalogue: nt-def-finite-flat-object-of-c-o. -/
theorem isFiniteFlat_iff_torsionFree (O : Type u) [CommRing O] [IsDedekindDomain O] (A : Type*)
    [CommRing A] [Algebra O A] :
    IsFiniteFlat O A ↔
      IsCompleteLocalNoetherian O A ∧ Module.Finite O A ∧ Module.IsTorsionFree O A :=
  ⟨fun h ↦ ⟨h.toIsCompleteLocalNoetherian, h.finite, have := h.flat; inferInstance⟩,
    fun h ↦ { h.1 with finite := h.2.1, flat := have := h.2.2; inferInstance }⟩

/-- The power series ring `k⟦X⟧` over a field `k` is an object of `C_k`: a discrete valuation
ring with maximal ideal `(X)`, complete for it, and `k → k⟦X⟧/(X)` is surjective.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem isCompleteLocalNoetherian_powerSeries (k : Type u) [Field k] :
    IsCompleteLocalNoetherian k (PowerSeries k) where
  isLocalRing := inferInstance
  isNoetherianRing := inferInstance
  isAdicComplete := PowerSeries.isAdicComplete_maximalIdeal k
  surjective_residue := PowerSeries.surjective_mk_maximalIdeal_algebraMap k

/-- Finiteness is a condition: `k⟦X⟧` is torsion-free over the field `k`, and an object of `C_k`
(`isCompleteLocalNoetherian_powerSeries`), but the powers of `X` are linearly independent over
`k`, so it is not finite flat.
Catalogue: nt-def-finite-flat-object-of-c-o. -/
theorem not_isFiniteFlat_powerSeries (k : Type u) [Field k] :
    Module.IsTorsionFree k (PowerSeries k) ∧ ¬ IsFiniteFlat k (PowerSeries k) :=
  ⟨inferInstance, fun h ↦ PowerSeries.not_finite k h.finite⟩

/-- Flatness is more than having no torsion when `O` has zero divisors: `ℤ/2` is a complete
noetherian local `ℤ/4`-algebra, finite and torsion-free, as the regular elements of `ℤ/4` are
units, and it is not flat.
Catalogue: nt-def-finite-flat-object-of-c-o. -/
theorem not_isFiniteFlat_zmod_two :
    letI := (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAlgebra
    IsCompleteLocalNoetherian (ZMod 4) (ZMod 2) ∧ Module.Finite (ZMod 4) (ZMod 2) ∧
      Module.IsTorsionFree (ZMod 4) (ZMod 2) ∧ ¬ IsFiniteFlat (ZMod 4) (ZMod 2) := by
  let _ := (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAlgebra
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨inferInstance, inferInstance, ?_, ?_⟩, inferInstance, ?_, fun h ↦ ?_⟩
  · rw [maximalIdeal_eq_bot]
    infer_instance
  · exact Ideal.Quotient.mk_surjective.comp (ZMod.ringHom_surjective _)
  · refine ⟨fun r hr x y h ↦ ?_⟩
    have hu : IsUnit r := by
      by_contra hu
      have h2 : r = 0 ∨ r = 2 := by
        clear hr h
        revert hu
        revert r
        decide
      rcases h2 with rfl | rfl
      · exact absurd (hr.1 (show (0 : ZMod 4) * 0 = 0 * 1 by decide)) (by decide)
      · exact absurd (hr.1 (show (2 : ZMod 4) * 0 = 2 * 2 by decide)) (by decide)
    exact hu.smul_left_cancel.1 h
  · have := h.flat
    obtain ⟨n, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (R := ZMod 4) (M := ZMod 2) (f := fun _ : Fin 1 ↦ (2 : ZMod 4)) (x := fun _ ↦ (1 : ZMod 2))
      (by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]; exact ZMod.natCast_self 2)
    have hzero : ∀ r : ZMod 4, 2 * r = 0 → algebraMap (ZMod 4) (ZMod 2) r = 0 := by
      intro r hr
      rw [RingHom.algebraMap_toAlgebra]
      fin_cases r <;> first | exact absurd hr (by decide) | (simp; try rfl)
    refine one_ne_zero (α := ZMod 2) ((hy 0).trans (Finset.sum_eq_zero fun j _ ↦ ?_))
    rw [Algebra.smul_def, hzero _ (by simpa using ha j), zero_mul]

end FiniteFlat

section CompleteIntersection

variable (O : Type u) [CommRing O]

/-- The zero ring `O[[X]]/(1)` is not a complete intersection: it is not an object of `C_O`.
Catalogue: nt-def-complete-intersection. -/
theorem not_isCompleteIntersection_punit : ¬ IsCompleteIntersection O PUnit.{u + 1} :=
  fun h ↦ not_isFiniteFlat_punit O h.toIsFiniteFlat

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- `O ≅ O[[X_1,…,X_0]]/()` is a complete intersection, with `n = 0`.
Catalogue: nt-def-complete-intersection. -/
theorem isCompleteIntersection_self : IsCompleteIntersection O O := by
  refine ⟨isFiniteFlat_self O, 0, Fin.elim0, ⟨AlgEquiv.ofBijective (Algebra.ofId O _) ⟨?_, ?_⟩⟩⟩
  · intro a b h
    rw [Algebra.ofId_apply, Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap,
      ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq] at h
    simp only [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot, sub_eq_zero] at h
    simpa using congrArg (MvPowerSeries.isEmptyEquiv (Fin 0) O) h
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := MvPowerSeries.C_surjective (σ := Fin 0) p
    refine ⟨r, ?_⟩
    rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, MvPowerSeries.algebraMap_apply]
    rfl

/-- As many relations as variables is a condition: `𝔽₂ = (ℤ/4)/(2)` is a finite object of
`C_{ℤ/4}` on which the regular elements `1`, `3` of `ℤ/4` act injectively, and it is cut out of
`ℤ/4` by one relation in no variable; but `2, X_1, …, X_n` do not lie in a proper ideal of
`(ℤ/4)[[X_1, …, X_n]]` with `n` generators, so it is not a complete intersection.
Catalogue: nt-def-complete-intersection. -/
theorem not_isCompleteIntersection_zmod_four_quotient :
    ¬ IsCompleteIntersection (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) := by
  rintro ⟨-, n, f, ⟨φ⟩⟩
  have hdvd : ∀ c : ZMod 4, 1 ≠ 2 * c := by decide
  have : Nontrivial (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) :=
    Ideal.Quotient.nontrivial_iff.2 fun h ↦ by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (h ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
      exact hdvd c hc
  have halg : ∀ a : ZMod 4, algebraMap (ZMod 4) _ a = φ (Ideal.Quotient.mk _ a) :=
    fun a ↦ (φ.commutes a).symm
  have h2 : MvPowerSeries.C (2 : ZMod 4) ∈ Ideal.span (Set.range f) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (halg 2).trans (by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self 2), map_zero])
  have h1 := MvPowerSeries.one_mem_span_of_two_mem_of_surjective_algebraMap f h2 fun y ↦ by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φ.symm y)
    exact ⟨a, by rw [halg, ha, φ.apply_symm_apply]⟩
  have h0 : φ 1 = φ 0 := by
    rw [map_one, map_zero, ← map_one (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  exact one_ne_zero (φ.injective h0)

/-- The presentation is a condition beyond finite flatness: some finite flat object is no
complete intersection.
Catalogue: nt-def-complete-intersection. -/
theorem exists_isFiniteFlat_and_not_isCompleteIntersection :
    ∃ (O A : Type) (_ : CommRing O) (_ : CommRing A) (_ : Algebra O A),
      IsFiniteFlat O A ∧ ¬ IsCompleteIntersection O A :=
  exists_isFiniteFlat_not_isCompleteIntersection

end CompleteIntersection

section Gorenstein

variable (O : Type u) [CommRing O]

/-- The zero ring is not Gorenstein, although `Hom_O(0, O) = 0` is free on `0` over it: it is
not an object of `C_O`.
Catalogue: nt-def-gorenstein-ring. -/
theorem not_isGorenstein_punit : ¬ IsGorenstein O PUnit.{u + 1} :=
  fun h ↦ not_isFiniteFlat_punit O h.toIsFiniteFlat

/-- `O[x, y]/(x, y)^2 = TrivSqZeroExt O (O × O)` is not Gorenstein: no `φ ∈ Hom_O(A, O)`
generates `Hom_O(A, O)` freely as an `A`-module. It is nevertheless free of rank `3`, so
`Hom_O(A, O) ≅ A` as `O`-modules.
Catalogue: nt-def-gorenstein-ring. -/
theorem not_isGorenstein_trivSqZeroExt_prod [Nontrivial O] :
    ¬ IsGorenstein O (TrivSqZeroExt O (O × O)) := by
  rintro ⟨-, φ, hinj, -⟩
  have hmul : ∀ (m : O × O) (b : TrivSqZeroExt O (O × O)),
      TrivSqZeroExt.inr m * b = b.fst • TrivSqZeroExt.inr m := by
    intro m b
    ext <;> simp [mul_comm]
  have hz : ∀ m : O × O, φ (TrivSqZeroExt.inr m) = 0 →
      TrivSqZeroExt.inr m = (0 : TrivSqZeroExt O (O × O)) := by
    intro m hm
    apply hinj
    refine LinearMap.ext fun b ↦ ?_
    simp [hmul, hm]
  have hlin : ∀ u v : O, (TrivSqZeroExt.inr (u, v) : TrivSqZeroExt O (O × O)) =
      u • TrivSqZeroExt.inr ((1 : O), (0 : O)) + v • TrivSqZeroExt.inr ((0 : O), (1 : O)) := by
    intro u v
    ext <;> simp
  set c := φ (TrivSqZeroExt.inr ((1 : O), (0 : O)))
  set d := φ (TrivSqZeroExt.inr ((0 : O), (1 : O)))
  have h1 := hz (d, -c) (by
    rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring)
  have hc : c = 0 := by simpa using congrArg (fun x ↦ x.snd.2) h1
  have h2 := hz (1, 0) hc
  simpa using congrArg (fun x ↦ x.snd.1) h2

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- `O` is Gorenstein: `Hom_O(O, O) ≅ O`, with free generator the identity.
Catalogue: nt-def-gorenstein-ring. -/
theorem isGorenstein_self : IsGorenstein O O := by
  refine ⟨isFiniteFlat_self O, LinearMap.id, fun a b h ↦ by simpa using LinearMap.congr_fun h 1,
    fun φ ↦ ⟨φ 1, ?_⟩⟩
  ext
  simp

end Gorenstein

section Congruence

variable {O : Type u} [CommRing O]

/-- `A_ϖ = {(a, b) ∈ O × O : a ≡ b mod ϖ}`. This is Example 1 of
Darmon–Diamond–Taylor §5.1, with `λ^n` replaced by any `ϖ`. -/
def congruentPairs (ϖ : O) : Subalgebra O (O × O) where
  carrier := {p | ϖ ∣ p.1 - p.2}
  mul_mem' {p q} hp hq := by
    have e : p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + (p.1 - p.2) * q.2 := by ring
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, e]
    exact dvd_add (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_left hp _)
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_sub_add_comm]
    exact dvd_add hp hq
  algebraMap_mem' r := by simp

/-- Membership in `A_ϖ`. -/
theorem mem_congruentPairs {ϖ : O} {p : O × O} : p ∈ congruentPairs ϖ ↔ ϖ ∣ p.1 - p.2 :=
  Iff.rfl

/-- The augmentation `(a, b) ↦ a` of `A_ϖ`. -/
def congruentPairsAug (ϖ : O) : congruentPairs ϖ →ₐ[O] O :=
  (AlgHom.fst O O O).comp (congruentPairs ϖ).val

/-- Example 1: for `A = {(a, b) ∈ O × O : a ≡ b mod ϖ}` with `π(a, b) = a` over a domain `O`
and `ϖ ≠ 0`, `η_A = (ϖ)`.
Catalogue: nt-def-congruence-ideal. -/
theorem congruenceIdeal_congruentPairs [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0) :
    (congruentPairsAug ϖ).congruenceIdeal = Ideal.span {ϖ} := by
  apply le_antisymm
  · rw [AlgHom.congruenceIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Submodule.mem_annihilator] at hx
    have hk : (⟨(0, ϖ), mem_congruentPairs.2 (by simp)⟩ : congruentPairs ϖ) ∈
        RingHom.ker (congruentPairsAug ϖ) := by
      simp [RingHom.mem_ker, congruentPairsAug]
    have h := congrArg (fun y : congruentPairs ϖ ↦ (y : O × O).2) (hx _ hk)
    simp only [smul_eq_mul, Subalgebra.coe_mul, Prod.snd_mul, ZeroMemClass.coe_zero,
      Prod.snd_zero] at h
    have hx2 : (x : O × O).2 = 0 := (mul_eq_zero.mp h).resolve_right hϖ
    have hmem : ϖ ∣ (x : O × O).1 - (x : O × O).2 := x.2
    rw [hx2, sub_zero] at hmem
    simpa [Ideal.mem_span_singleton, congruentPairsAug] using hmem
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hmem : (⟨(ϖ, 0), mem_congruentPairs.2 (by simp)⟩ : congruentPairs ϖ) ∈
        Submodule.annihilator (RingHom.ker (congruentPairsAug ϖ)) := by
      rw [Submodule.mem_annihilator]
      intro y hy
      simp only [RingHom.mem_ker, congruentPairsAug, AlgHom.coe_comp, Function.comp_apply,
        Subalgebra.coe_val, AlgHom.fst_apply] at hy
      apply Subtype.ext
      ext <;> simp [hy]
    simpa [congruentPairsAug, AlgHom.congruenceIdeal] using
      Ideal.mem_map_of_mem (congruentPairsAug ϖ) hmem

/-- Example 3: for `A = O[ε] = O[[X]]/(X^2)` with `π(a + bε) = a`, `η_A = 0`.
Catalogue: nt-def-congruence-ideal. -/
theorem congruenceIdeal_dualNumbers :
    (TrivSqZeroExt.fstHom O O O).congruenceIdeal = ⊥ := by
  rw [eq_bot_iff, AlgHom.congruenceIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_annihilator] at hx
  have h := congrArg TrivSqZeroExt.snd
    (hx (TrivSqZeroExt.inr 1) (by simp [RingHom.mem_ker]))
  simp at h
  simpa [Ideal.mem_comap] using h

/-- For the trivially augmented ring `(O, id)`, `ker π = 0`, so `η = O`.
Catalogue: nt-def-congruence-ideal. -/
theorem congruenceIdeal_id : (AlgHom.id O O).congruenceIdeal = ⊤ := by
  have h1 : (1 : O) ∈ Submodule.annihilator (RingHom.ker (AlgHom.id O O)) := by
    rw [Submodule.mem_annihilator]
    intro y hy
    simpa [RingHom.mem_ker] using hy
  rw [AlgHom.congruenceIdeal, Ideal.eq_top_iff_one]
  simpa using Ideal.mem_map_of_mem (AlgHom.id O O) h1

/-- Example 3 for `Φ_A = ker π/(ker π)^2` (Mathlib's `Ideal.Cotangent`): for `A = O[ε]` with
`π(a + bε) = a`, `Φ_A ≅ O` although `A` is not reduced.
Catalogue: nt-def-tangent-space-invariant-a-of-an-augmented-ring. -/
theorem nonempty_cotangent_dualNumbers_equiv :
    Nonempty ((RingHom.ker (TrivSqZeroExt.fstHom O O O)).Cotangent ≃ₗ[O] O) := by
  set I := RingHom.ker (TrivSqZeroExt.fstHom O O O)
  have hI : ∀ x : TrivSqZeroExt O O, x ∈ I ↔ x.fst = 0 := fun x ↦ by simp [I, RingHom.mem_ker]
  have hsq : I ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro r hr s hs
    rw [hI] at hr hs
    rw [Ideal.mem_bot]
    ext <;> simp [hr, hs]
  let e : I ≃ₗ[O] O :=
    { toFun := fun x ↦ (x : TrivSqZeroExt O O).snd
      invFun := fun r ↦ ⟨TrivSqZeroExt.inr r, (hI _).2 rfl⟩
      map_add' := fun x y ↦ rfl
      map_smul' := fun r x ↦ by simp
      left_inv := fun x ↦ Subtype.ext (by ext <;> simp [((hI _).1 x.2)])
      right_inv := fun r ↦ rfl }
  let g : I →ₗ[O] I.Cotangent :=
    { toFun := I.toCotangent
      map_add' := map_add _
      map_smul' := fun r x ↦ Submodule.Quotient.mk_smul _ r x }
  have hbij : Function.Bijective g := by
    refine ⟨fun x y h ↦ ?_, fun z ↦ I.toCotangent_surjective z⟩
    have h' := (I.toCotangent_eq).1 h
    rw [hsq, Ideal.mem_bot, sub_eq_zero] at h'
    exact Subtype.ext h'
  exact ⟨(LinearEquiv.ofBijective _ hbij).symm.trans e⟩

/-- Degenerate case `(O, id)`: `ker π = 0`, so `Φ_O = 0`.
Catalogue: nt-def-tangent-space-invariant-a-of-an-augmented-ring. -/
theorem cotangent_id_subsingleton : Subsingleton (RingHom.ker (AlgHom.id O O)).Cotangent := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ y
  have hx : x = 0 := Subtype.ext (RingHom.mem_ker.mp x.2)
  have hy : y = 0 := Subtype.ext (RingHom.mem_ker.mp y.2)
  rw [hx, hy]

/-- For the first projection `π : O × O → O`, `ker π = 0 × O` is idempotent, so `Φ = 0` although
`ker π ≠ 0`: `Φ_A` is `I/I^2`, not `I`.
Catalogue: nt-def-tangent-space-invariant-a-of-an-augmented-ring. -/
theorem cotangent_prod_subsingleton :
    Subsingleton (RingHom.ker (AlgHom.fst O O O)).Cotangent := by
  set I := RingHom.ker (AlgHom.fst O O O)
  refine ⟨fun x y ↦ ?_⟩
  suffices h : ∀ z : I.Cotangent, z = 0 by rw [h x, h y]
  intro z
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective I z
  rw [Ideal.toCotangent_eq_zero]
  have hx : (x : O × O) = ((0 : O), (1 : O)) * (x : O × O) := by
    have := x.2
    rw [RingHom.mem_ker] at this
    ext
    · simpa using this
    · simp
  rw [hx, pow_two]
  refine Ideal.mul_mem_mul ?_ x.2
  rw [RingHom.mem_ker]
  rfl

end Congruence

section Reduction

variable (O : Type u) [CommRing O] [IsLocalRing O]

/-- The reduction of `O` is `k`: the structure map `k → O/𝔪_O O` is bijective.
Catalogue: nt-con-reduction-functor-from-c-o-to-c-k. -/
theorem bijective_algebraMap_reduction_self :
    Function.Bijective (algebraMap (ResidueField O) (CommAlgCat.SpecialFibre O O)) := by
  have : Nontrivial (CommAlgCat.SpecialFibre O O) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [Algebra.algebraMap_self, Ideal.map_id]
    exact (maximalIdeal.isMaximal O).ne_top)
  refine ⟨(algebraMap (ResidueField O) _).injective, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨residue O x, rfl⟩

/-- The reduction of `O[ε]` is `k[ε]`, not its residue field: the class of `ε` is not zero.
Catalogue: nt-con-reduction-functor-from-c-o-to-c-k. -/
theorem reduction_dualNumbers_eps_ne_zero :
    (Ideal.Quotient.mk _ (TrivSqZeroExt.inr 1) :
      (CommAlgCat.reduction O).obj (CommAlgCat.of O (TrivSqZeroExt O O))) ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem] at h
  have key : ∀ x ∈ (maximalIdeal O).map (algebraMap O (TrivSqZeroExt O O)),
      x.fst ∈ maximalIdeal O ∧ x.snd ∈ maximalIdeal O := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ ↦ x.fst ∈ maximalIdeal O ∧ x.snd ∈ maximalIdeal O) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r, hr, rfl⟩
      rw [TrivSqZeroExt.algebraMap_eq_inl]
      exact ⟨hr, zero_mem _⟩
    · simp
    · rintro x y - - hx hy
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    · rintro a x - hx
      simp only [smul_eq_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
      refine ⟨Ideal.mul_mem_left _ _ hx.1, add_mem (Ideal.mul_mem_left _ _ hx.2) ?_⟩
      simpa [op_smul_eq_mul] using Ideal.mul_mem_left _ a.snd hx.1
  exact (maximalIdeal.isMaximal O).ne_top
    ((Ideal.eq_top_iff_one _).2 (by simpa using (key _ h).2))

end Reduction

section DualNumbers

open TrivSqZeroExt MvPowerSeries

variable (O : Type u) [CommRing O]

/-- The `O`-algebra map `O[ε] → O[[X]]/(X^2)` with `ε ↦ X`. -/
def dualNumbersToQuot :
    TrivSqZeroExt O O →ₐ[O]
      MvPowerSeries (Fin 1) O ⧸ Ideal.span {(X 0 : MvPowerSeries (Fin 1) O) ^ 2} :=
  liftEquivOfComm ⟨LinearMap.toSpanSingleton O _ (Ideal.Quotient.mk _ (X 0)), fun x y ↦ by
    simp only [LinearMap.toSpanSingleton_apply, smul_mul_smul_comm, ← pow_two]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      smul_zero]⟩

/-- `a + bε ↦ a + bX`. -/
theorem dualNumbersToQuot_apply (x : TrivSqZeroExt O O) :
    dualNumbersToQuot O x = Ideal.Quotient.mk _ (C x.fst + C x.snd * X 0) := by
  rw [← inl_fst_add_inr_snd_eq x]
  simp [dualNumbersToQuot, liftEquivOfComm_apply, lift_apply_inl, lift_apply_inr,
    Algebra.ofId_apply, Algebra.smul_def]
  rfl

/-- `X^2 ∣ p` in `O[[X]]` iff the coefficients of `1` and `X` in `p` vanish. -/
theorem X_sq_dvd_iff {p : MvPowerSeries (Fin 1) O} :
    (X 0 : MvPowerSeries (Fin 1) O) ^ 2 ∣ p ↔
      coeff 0 p = 0 ∧ coeff (Finsupp.single 0 1) p = 0 := by
  rw [X_pow_dvd_iff]
  refine ⟨fun h ↦ ⟨h 0 (by simp), h _ (by simp)⟩, fun h m hm ↦ ?_⟩
  have hm' : m = Finsupp.single 0 (m 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  interval_cases h0 : m 0 <;> rw [hm'] <;> simp [h.1, h.2]

/-- `O[ε] → O[[X]]/(X^2)` is bijective. -/
theorem bijective_dualNumbersToQuot : Function.Bijective (dualNumbersToQuot O) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun q ↦ ?_⟩
  · rw [dualNumbersToQuot_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      X_sq_dvd_iff] at hx
    exact ext (by simpa using hx.1) (by simpa [coeff_X, coeff_C] using hx.2)
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨inl (constantCoeff p) + inr (coeff (Finsupp.single 0 1) p), ?_⟩
    rw [dualNumbersToQuot_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_sq_dvd_iff]
    constructor <;> simp [coeff_X, coeff_C]

variable [IsLocalRing O]

/-- `O[ε]` is local when `O` is. -/
theorem isLocalRing_dualNumbers : IsLocalRing (TrivSqZeroExt O O) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    simpa only [isUnit_iff_isUnit_fst, fst_sub, fst_one] using
      IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst

attribute [local instance] isLocalRing_dualNumbers

/-- `𝔪_{O[ε]} = 𝔪_O ⊕ Oε`. -/
theorem mem_maximalIdeal_dualNumbers {x : TrivSqZeroExt O O} :
    x ∈ maximalIdeal (TrivSqZeroExt O O) ↔ x.fst ∈ maximalIdeal O := by
  simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]

/-- `𝔪_{O[ε]}^n ⊆ 𝔪_O^n ⊕ 𝔪_O^(n-1) ε`. -/
theorem mem_maximalIdeal_pow_dualNumbers {n : ℕ} {x : TrivSqZeroExt O O}
    (hx : x ∈ maximalIdeal (TrivSqZeroExt O O) ^ n) :
    x.fst ∈ maximalIdeal O ^ n ∧ x.snd ∈ maximalIdeal O ^ (n - 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz ↦ ?_) (fun y z hy hz ↦ ?_)
    · obtain ⟨h1, h2⟩ := ih hy
      have hz' := (mem_maximalIdeal_dualNumbers O).1 hz
      refine ⟨by rw [fst_mul, pow_succ]; exact Ideal.mul_mem_mul h1 hz', ?_⟩
      rw [snd_mul, smul_eq_mul, op_smul_eq_mul, Nat.add_sub_cancel]
      refine add_mem (Ideal.mul_mem_right _ _ h1) ?_
      exact Ideal.pow_le_pow_right (by omega : n ≤ n - 1 + 1)
        (by rw [pow_succ]; exact Ideal.mul_mem_mul h2 hz')
    · exact ⟨add_mem hy.1 hz.1, add_mem hy.2 hz.2⟩

/-- `𝔪_O^n ⊕ 𝔪_O^(n-1) ε ⊆ 𝔪_{O[ε]}^n`. -/
theorem mem_maximalIdeal_pow_dualNumbers_of {n : ℕ} {x : TrivSqZeroExt O O}
    (h1 : x.fst ∈ maximalIdeal O ^ n) (h2 : x.snd ∈ maximalIdeal O ^ (n - 1)) :
    x ∈ maximalIdeal (TrivSqZeroExt O O) ^ n := by
  have hle : (maximalIdeal O).map (algebraMap O (TrivSqZeroExt O O)) ≤ maximalIdeal _ := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simpa [Ideal.mem_comap, mem_maximalIdeal_dualNumbers, algebraMap_eq_inl] using hr
  have hmap : ∀ k, ∀ r ∈ maximalIdeal O ^ k,
      (inl r : TrivSqZeroExt O O) ∈ maximalIdeal (TrivSqZeroExt O O) ^ k := by
    intro k r hr
    have := Ideal.mem_map_of_mem (algebraMap O (TrivSqZeroExt O O)) hr
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hle k (by simpa [algebraMap_eq_inl] using this)
  rcases n with _ | n
  · simp
  · rw [← inl_fst_add_inr_snd_eq x]
    refine add_mem (hmap _ _ h1) ?_
    have : (inr x.snd : TrivSqZeroExt O O) = inl x.snd * inr 1 := by simp [inl_mul_inr]
    rw [this, pow_succ]
    exact Ideal.mul_mem_mul (hmap n _ (by simpa using h2))
      ((mem_maximalIdeal_dualNumbers O).2 (by simp))

/-- `O[ε]` is `𝔪`-adically Hausdorff when `O` is. -/
theorem isHausdorff_dualNumbers [IsHausdorff (maximalIdeal O) O] :
    IsHausdorff (maximalIdeal (TrivSqZeroExt O O)) (TrivSqZeroExt O O) := by
  refine ⟨fun x hx ↦ ?_⟩
  simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hx
  have h1 : x.fst = 0 :=
    IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal O) O) x.fst fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact (mem_maximalIdeal_pow_dualNumbers O (hx n)).1
  have h2 : x.snd = 0 :=
    IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal O) O) x.snd fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      simpa using (mem_maximalIdeal_pow_dualNumbers O (hx (n + 1))).2
  exact ext (by simp [h1]) (by simp [h2])

/-- `O[ε]` is `𝔪`-adically precomplete when `O` is. -/
theorem isPrecomplete_dualNumbers [IsPrecomplete (maximalIdeal O) O] :
    IsPrecomplete (maximalIdeal (TrivSqZeroExt O O)) (TrivSqZeroExt O O) := by
  refine ⟨fun f hf ↦ ?_⟩
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf
  have ha : ∀ {m n}, m ≤ n →
      (f m).fst ≡ (f n).fst [SMOD (maximalIdeal O ^ m • ⊤ : Submodule O O)] := by
    intro m n h
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    simpa using (mem_maximalIdeal_pow_dualNumbers O (hf h)).1
  have hb : ∀ {m n}, m ≤ n →
      (f (m + 1)).snd ≡ (f (n + 1)).snd [SMOD (maximalIdeal O ^ m • ⊤ : Submodule O O)] := by
    intro m n h
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    simpa using (mem_maximalIdeal_pow_dualNumbers O (hf (Nat.succ_le_succ h))).2
  obtain ⟨L₁, hL₁⟩ := IsPrecomplete.prec inferInstance ha
  obtain ⟨L₂, hL₂⟩ := IsPrecomplete.prec inferInstance hb
  refine ⟨inl L₁ + inr L₂, fun n ↦ ?_⟩
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hL₁ hL₂ ⊢
  apply mem_maximalIdeal_pow_dualNumbers_of O
  · simpa using hL₁ n
  · rcases n with _ | n
    · simp
    · simpa using hL₂ n

variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- `O[ε]` is an object of `C_O` for a complete noetherian local `O`. -/
theorem isCompleteLocalNoetherian_dualNumbers :
    IsCompleteLocalNoetherian O (TrivSqZeroExt O O) where
  isLocalRing := isLocalRing_dualNumbers O
  isNoetherianRing := by
    have : Module.Finite O (TrivSqZeroExt O O) := inferInstanceAs (Module.Finite O (O × O))
    exact isNoetherian_of_tower O inferInstance
  isAdicComplete :=
    { toIsHausdorff := isHausdorff_dualNumbers O
      toIsPrecomplete := isPrecomplete_dualNumbers O }
  surjective_residue y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x.fst, Ideal.Quotient.eq.2 ((mem_maximalIdeal_dualNumbers O).2 ?_)⟩
    simp [algebraMap_eq_inl]

/-- `O[ε] ≅ O ⊕ Oε` is finite flat over `O`. -/
theorem isFiniteFlat_dualNumbers : IsFiniteFlat O (TrivSqZeroExt O O) where
  toIsCompleteLocalNoetherian := isCompleteLocalNoetherian_dualNumbers O
  finite := inferInstanceAs (Module.Finite O (O × O))
  flat := inferInstanceAs (Module.Flat O (O × O))

/-- `O[ε] ≅ O[[X]]/(X^2)` is a complete intersection (`n = 1`, `f_1 = X^2`). -/
theorem isCompleteIntersection_dualNumbers :
    IsCompleteIntersection O (TrivSqZeroExt O O) := by
  refine ⟨isFiniteFlat_dualNumbers O, 1, fun _ ↦ X 0 ^ 2, ⟨?_⟩⟩
  rw [Set.range_const]
  exact AlgEquiv.ofBijective _ (bijective_dualNumbersToQuot O)

/-- `O[ε]` is Gorenstein; `a + bε ↦ b` generates `Hom_O(O[ε], O)` freely. -/
theorem isGorenstein_dualNumbers : IsGorenstein O (TrivSqZeroExt O O) := by
  refine ⟨isFiniteFlat_dualNumbers O, sndHom O O, fun a b h ↦ ?_, fun ψ ↦ ?_⟩
  · have h1 := LinearMap.congr_fun h 1
    have h2 := LinearMap.congr_fun h (inr 1)
    simp at h1 h2
    exact ext (by simpa using h2) (by simpa using h1)
  · refine ⟨inl (ψ (inr 1)) + inr (ψ 1), LinearMap.ext fun x ↦ ?_⟩
    have hx : x = x.fst • (1 : TrivSqZeroExt O O) + x.snd • inr 1 := ext (by simp) (by simp)
    conv_rhs => rw [hx]
    simp [mul_comm]

end DualNumbers

section PadicDualNumbers

/-- The dual numbers `ℤ₂[ε]` are an object of `C_O` for `O = ℤ_[2]`: local with maximal ideal
`(2, ε)`, noetherian, `(2, ε)`-adically complete, residue field `𝔽₂`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, Example 3 (`O[ε]`).
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem isCompleteLocalNoetherian_padicDualNumbers :
    IsCompleteLocalNoetherian ℤ_[2] (TrivSqZeroExt ℤ_[2] ℤ_[2]) :=
  isCompleteLocalNoetherian_dualNumbers ℤ_[2]

/-- `ℤ₂[ε] = ℤ₂ ⊕ ℤ₂ε` is a finite flat object of `C_O` for `O = ℤ_[2]`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, Example 3 (`O[ε]`).
Catalogue: nt-def-finite-flat-object-of-c-o. -/
theorem isFiniteFlat_padicDualNumbers : IsFiniteFlat ℤ_[2] (TrivSqZeroExt ℤ_[2] ℤ_[2]) :=
  isFiniteFlat_dualNumbers ℤ_[2]

/-- `ℤ₂[ε] ≅ ℤ₂[[X]]/(X^2)` is a complete intersection over `O = ℤ_[2]`: one variable, one
relation.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, Example 3 (`O[[X]]/(X^2)`).
Catalogue: nt-def-complete-intersection. -/
theorem isCompleteIntersection_padicDualNumbers :
    IsCompleteIntersection ℤ_[2] (TrivSqZeroExt ℤ_[2] ℤ_[2]) :=
  isCompleteIntersection_dualNumbers ℤ_[2]

/-- `ℤ₂[ε]` is Gorenstein over `O = ℤ_[2]`: `a + bε ↦ b` generates `Hom_O(ℤ₂[ε], O)` freely.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, Example 3 and Definition 5.8.
Catalogue: nt-def-gorenstein-ring. -/
theorem isGorenstein_padicDualNumbers : IsGorenstein ℤ_[2] (TrivSqZeroExt ℤ_[2] ℤ_[2]) :=
  isGorenstein_dualNumbers ℤ_[2]

end PadicDualNumbers

section Source

variable (O : Type u) [CommRing O]

/-- Over a local ring `O` with residue field `k`, the objects of `C_O` are those of the source:
the complete noetherian local `O`-algebras `A` whose structure map is local and induces a
bijection `k → A/𝔪_A`.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem isCompleteLocalNoetherian_iff_bijective_residueField_map [IsLocalRing O] (A : Type*)
    [CommRing A] [Algebra O A] :
    IsCompleteLocalNoetherian O A ↔
      ∃ _ : IsLocalRing A, IsNoetherianRing A ∧ IsAdicComplete (maximalIdeal A) A ∧
        ∃ _ : IsLocalHom (algebraMap O A),
          Function.Bijective (ResidueField.map (algebraMap O A)) := by
  constructor
  · rintro ⟨hl, hn, hc, hs⟩
    exact ⟨hl, hn, hc, (surjective_mk_algebraMap_iff O A).1 hs⟩
  · rintro ⟨hl, hn, hc, h⟩
    exact ⟨hl, hn, hc, (surjective_mk_algebraMap_iff O A).2 h⟩

/-- Noetherian is a condition: for a field `k` the square-zero extension `A = k ⊕ k^(ℕ)` is a
local ring with `𝔪_A = k^(ℕ)` and `𝔪_A^2 = 0`, so it is complete and its residue field is `k`; but
`𝔪_A` is not finitely generated, and `A` is not an object of `C_k`.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem not_isCompleteLocalNoetherian_trivSqZeroExt_finsupp (k : Type u) [Field k] :
    maximalIdeal (TrivSqZeroExt k (ℕ →₀ k)) ^ 2 = ⊥ ∧
      ¬ IsCompleteLocalNoetherian k (TrivSqZeroExt k (ℕ →₀ k)) := by
  refine ⟨TrivSqZeroExt.maximalIdeal_pow_succ_eq_bot (by rw [pow_one, maximalIdeal_eq_bot]),
    fun h ↦ ?_⟩
  have := h.isNoetherianRing
  have : Module.Finite k (ℕ →₀ k) := TrivSqZeroExt.finite_of_isNoetherianRing
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k))
  exact not_finite ℕ

/-- Completeness is a condition: the localisation `ℤ_(2)` of `ℤ` at the prime `2` is a noetherian
local ring, and its residue field is the image of `ℤ_(2)`, but it is not complete for its maximal
ideal (`X² + X + 2` has the simple root `0` modulo `2` and no root in `ℚ`); so `ℤ_(2)` is not an
object of `C_O` for `O = ℤ_(2)`.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem not_isCompleteLocalNoetherian_localization_two :
    IsNoetherianRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      ¬ IsCompleteLocalNoetherian (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  ⟨inferInstance, fun h ↦ Int.not_isAdicComplete_localization_span_two h.isAdicComplete⟩

variable {O}

/-- The augmentation `π_A` of an object of `C_O^•` is surjective, being a retraction of the
structure map `O → A`.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem surjective_augmentation (X : AugmentedCompleteLocalAlgCat O) :
    Function.Surjective X.obj.hom.hom :=
  fun r ↦ ⟨algebraMap O X.obj.left r, X.obj.hom.hom.commutes r⟩

/-- `C_O^•` is empty unless `O` is a local ring: an augmentation maps the local ring `A` onto
`O`.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem isEmpty_augmentedCompleteLocalAlgCat (h : ¬ IsLocalRing O) :
    IsEmpty (AugmentedCompleteLocalAlgCat O) :=
  ⟨fun X ↦ h <| by
    have := X.property.isLocalRing
    have : Nontrivial O := (algebraMap O X.obj.left).domain_nontrivial
    exact .of_surjective' (X.obj.hom.hom : X.obj.left →+* O) (surjective_augmentation X)⟩

/-- There is no augmented ring over `ℤ`: neither `3` nor `1 - 3` is a unit of `ℤ`. Rings `A` of
`C_ℤ` do exist, for instance `ℤ₂`, but none of them maps onto `ℤ`.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem isEmpty_augmentedCompleteLocalAlgCat_int : IsEmpty (AugmentedCompleteLocalAlgCat ℤ) :=
  isEmpty_augmentedCompleteLocalAlgCat fun h ↦ by
    rcases h.isUnit_or_isUnit_one_sub_self 3 with h3 | h3 <;>
      exact absurd (Int.isUnit_iff.1 h3) (by decide)

/-- Every morphism of `C_O^•` is a local ring homomorphism, as the source asks of its morphisms:
taking all `O`-algebra maps over `O` loses nothing.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem isLocalHom_hom {X Y : AugmentedCompleteLocalAlgCat O} (f : X ⟶ Y) :
    IsLocalHom (f.hom.left.hom : X.obj.left →+* Y.obj.left) := by
  have := X.property.isLocalRing
  have : Nontrivial O := (algebraMap O X.obj.left).domain_nontrivial
  have hX : IsLocalHom (X.obj.hom.hom : X.obj.left →+* O) :=
    .of_surjective _ (surjective_augmentation X)
  have h : (Y.obj.hom.hom : Y.obj.left →+* O).comp
      (f.hom.left.hom : X.obj.left →+* Y.obj.left) = (X.obj.hom.hom : X.obj.left →+* O) :=
    RingHom.ext fun x ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Over.w f.hom)) x
  have : IsLocalHom ((Y.obj.hom.hom : Y.obj.left →+* O).comp
      (f.hom.left.hom : X.obj.left →+* Y.obj.left)) := h ▸ hX
  exact isLocalHom_of_comp _ (Y.obj.hom.hom : Y.obj.left →+* O)

end Source

section AugmentedDualNumbers

open TrivSqZeroExt

/-- The augmented ring `(ℤ₂[ε], π)` of Example 3 over `O = ℤ_[2]`: the dual numbers
`ℤ₂[ε] = ℤ₂ ⊕ ℤ₂ε`, `ε² = 0`, augmented by `π(a + bε) = a`. -/
def padicDualNumbersObj : AugmentedCompleteLocalAlgCat ℤ_[2] :=
  ⟨Over.mk (CommAlgCat.ofHom (fstHom ℤ_[2] ℤ_[2] ℤ_[2]) :
      CommAlgCat.of ℤ_[2] (TrivSqZeroExt ℤ_[2] ℤ_[2]) ⟶ CommAlgCat.of ℤ_[2] ℤ_[2]),
    isCompleteLocalNoetherian_padicDualNumbers⟩

/-- The augmentation of `(ℤ₂[ε], π)` sends `a + bε` to `a`.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem padicDualNumbersObj_augmentation_apply (x : TrivSqZeroExt ℤ_[2] ℤ_[2]) :
    padicDualNumbersObj.obj.hom.hom x = x.fst :=
  rfl

/-- The augmentation of `(ℤ₂[ε], π)` is not injective: it kills `ε ≠ 0`. So the object is not
`(O, id)`, whose augmentation is the identity.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem padicDualNumbersObj_augmentation_not_injective :
    ¬ Function.Injective padicDualNumbersObj.obj.hom.hom := by
  intro h
  have h1 : padicDualNumbersObj.obj.hom.hom (inr 1 : TrivSqZeroExt ℤ_[2] ℤ_[2]) =
      padicDualNumbersObj.obj.hom.hom 0 := by
    rw [map_zero, padicDualNumbersObj_augmentation_apply, fst_inr]
  have h2 : (inr 1 : TrivSqZeroExt ℤ_[2] ℤ_[2]) = 0 := h h1
  simpa using congrArg snd h2

/-- `(ℤ₂[ε], π)` is not isomorphic to `(ℤ₂, id)` in `C_O^•`: an isomorphism would commute with
the augmentations, so `π` would be injective.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem isEmpty_padicDualNumbersObj_iso_base : IsEmpty (padicDualNumbersObj ≅ base ℤ_[2]) := by
  refine ⟨fun e ↦ padicDualNumbersObj_augmentation_not_injective ?_⟩
  have hw : ∀ x, e.hom.hom.left.hom x = padicDualNumbersObj.obj.hom.hom x := fun x ↦
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Over.w e.hom.hom)) x
  have hinv : ∀ x, e.inv.hom.left.hom (e.hom.hom.left.hom x) = x := fun x ↦
    congrArg (fun f ↦ f.hom.left.hom x) e.hom_inv_id
  intro x y hxy
  rw [← hinv x, ← hinv y, hw, hw, hxy]

/-- The endomorphism `a + bε ↦ a` of `(ℤ₂[ε], π)`, the augmentation followed by the
structure map `ℤ₂ → ℤ₂[ε]`. It commutes with `π`, since `π(a) = a`. -/
def padicDualNumbersCollapse : padicDualNumbersObj ⟶ padicDualNumbersObj :=
  ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom
    ((Algebra.ofId ℤ_[2] (TrivSqZeroExt ℤ_[2] ℤ_[2])).comp (fstHom ℤ_[2] ℤ_[2] ℤ_[2]))) (by
      ext x
      rfl))

/-- `(ℤ₂[ε], π)` has two endomorphisms in `C_O^•`, the identity and `a + bε ↦ a`, whereas
`(ℤ₂, id)` has one.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
theorem padicDualNumbersCollapse_ne_id : padicDualNumbersCollapse ≠ 𝟙 padicDualNumbersObj := by
  intro h
  have h1 := congrArg (fun f ↦ (f.hom.left.hom (inr 1 : TrivSqZeroExt ℤ_[2] ℤ_[2]) :
    TrivSqZeroExt ℤ_[2] ℤ_[2]).snd) h
  have h2 : (0 : ℤ_[2]) = 1 := h1
  exact zero_ne_one h2

end AugmentedDualNumbers

end Algebra.NumericalCriterionSanity
