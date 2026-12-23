/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Independence.SchurEmbedding
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Canon.PlaneCurve.OblomkovShende.Proofs.Germ.Nested
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinkLaw
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The field in which the series are read

Let `F` be the field of fractions of `ℤ[v, v⁻¹]` and `K` the field of Laurent series over `F` in
`s⁻¹`.  Here `s` is transcendental and `v` is transcendental over the series with rational
coefficients, so the symmetric functions embed in the skein of the solid torus; a series in `Q`
and `A` is read at `Q = s ^ (-2)`, `A = v ^ 2`, and the series of the nested Hilbert schemes goes
to that of the germ.

## Main results

* `SkeinStructure.PlaneCurve.exists_skeinReading`
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

open Homfly Homfly.FramedAnnulus
open SymmetricFunction (schur)
open _root_.PlaneCurve (nestedHilbertSeries)

/-- A ring map on coefficients gives one on Laurent series. -/
private theorem exists_ringHom_coeff {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) :
    ∃ F : LaurentSeries A →+* LaurentSeries B, ∀ x d, (F x).coeff d = f (x.coeff d) :=
  ⟨{ toFun := fun x => x.map f
     map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
     map_mul' := fun _ _ => HahnSeries.map_mul f.toNonUnitalRingHom
     map_zero' := HahnSeries.map_zero (f.toAddMonoidHom : ZeroHom A B)
     map_add' := fun _ _ => HahnSeries.map_add f.toAddMonoidHom }, fun _ _ => rfl⟩

/-- The closed braids on `n` strands are spanned by the images of the Schur functions of `n`
cells. -/
theorem closure_mem_span_schur {K : Type} [Field K] [CharZero K] {v s : Kˣ}
    (hst : Transcendental ℤ (s : K))
    (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s)
    (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      τ n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
    (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
      τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
    (emb : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s)
    (hemb : ∀ μ, IsIdempotentClosure v s μ (emb (schur K μ)))
    (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    closure _ _ _ w ∈ Submodule.span K
      ((fun μ => emb (schur K μ)) '' {μ : YoungDiagram | μ.cells.card = n}) := by
  set S := Submodule.span K ((fun μ => emb (schur K μ)) '' {μ : YoungDiagram | μ.cells.card = n})
  have h := apply_mem_of_trace hst (fun m => if m = n then τ m else 0)
    (fun m a b => by split_ifs with hm <;> [exact apply_mul_comm τ htr m a b; rfl]) S (fun μ => ?_)
    n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w)))
  · rwa [if_pos rfl, hτ] at h
  · split_ifs with hμ
    · obtain ⟨α, -, -, hα⟩ :=
        exists_smul_eq_apply_of_isIdempotentClosure (τ _) (hτ _) (hemb μ)
      rw [aistonMortonElement, mkAlgHom_eq_skeinClass] at hα
      exact hα ▸ S.smul_mem α (Submodule.subset_span ⟨μ, hμ, rfl⟩)
    · exact S.zero_mem

/-- An element at which no integral polynomial other than zero vanishes is transcendental. -/
private theorem transcendental_int {K : Type*} [Field K] {x : K}
    (h : ∀ p : Polynomial ℤ, p.eval₂ (Int.castRingHom K) x = 0 → p = 0) : Transcendental ℤ x := by
  rintro ⟨p, hp, hp'⟩
  rw [Polynomial.aeval_def, algebraMap_int_eq] at hp'
  exact hp (h p hp')

/-- An element transcendental over `ℤ` is transcendental over `ℚ`. -/
private theorem transcendental_rat {K : Type*} [Field K] [CharZero K] {x : K}
    (h : Transcendental ℤ x) : Transcendental ℚ x := by
  have : IsScalarTower ℤ ℚ K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  rwa [Transcendental, ← IsFractionRing.isAlgebraic_iff ℤ ℚ K]

/-- The variable of `ℤ[T, T⁻¹]` is transcendental in the field of fractions. -/
private theorem transcendental_variable {F : Type*} [Field F] [CharZero F]
    [Algebra (LaurentPolynomial ℤ) F] [IsFractionRing (LaurentPolynomial ℤ) F] :
    Transcendental ℚ (algebraMap (LaurentPolynomial ℤ) F (LaurentPolynomial.T 1)) := by
  refine transcendental_rat (transcendental_int fun p hp =>
    Polynomial.toLaurent_injective (IsFractionRing.injective (LaurentPolynomial ℤ) F ?_))
  rw [map_zero, map_zero, ← hp, ← Polynomial.toLaurent_X]
  exact RingHom.congr_fun (Polynomial.ringHom_ext'
    (f := (algebraMap (LaurentPolynomial ℤ) F).comp Polynomial.toLaurent)
    (g := Polynomial.eval₂RingHom (Int.castRingHom F) _) (RingHom.ext_int _ _)
    (Polynomial.eval₂_X _ _).symm) p

/-- No integral polynomial other than zero vanishes at the inverse of the variable. -/
private theorem eq_zero_of_eval₂_single {F : Type*} [Field F] [CharZero F] {p : Polynomial ℤ}
    (hp : p.eval₂ (Int.castRingHom (LaurentSeries F)) (HahnSeries.single (-1) 1) = 0) :
    p = 0 := by
  classical
  refine Polynomial.ext fun i => ?_
  have h := congrArg (fun x : LaurentSeries F => x.coeff (-(i : ℤ))) hp
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, HahnSeries.coeff_sum, eq_intCast,
    ← HahnSeries.single_zero_intCast, HahnSeries.single_pow, one_pow,
    HahnSeries.single_mul_single, HahnSeries.coeff_single, HahnSeries.coeff_zero, zero_add,
    mul_one, nsmul_eq_mul, mul_neg, neg_inj, Nat.cast_inj, Finset.sum_ite_eq] at h
  by_contra hne
  exact hne (by simpa [Polynomial.mem_support_iff.2 (by simpa using hne)] using h)

/-- A constant transcendental over `ℚ` is transcendental over the series with rational
coefficients. -/
private theorem exists_subfield {F : Type*} [Field F] [CharZero F] {v₀ : F}
    (hv : Transcendental ℚ v₀) :
    ∃ k : Subfield (LaurentSeries F), HahnSeries.single (-1) 1 ∈ k ∧
      Transcendental k (HahnSeries.C v₀ : LaurentSeries F) := by
  classical
  obtain ⟨e, he⟩ := exists_ringHom_coeff (Rat.castHom F)
  refine ⟨e.fieldRange, ⟨HahnSeries.single (-1) 1, HahnSeries.ext (funext fun d => ?_)⟩, ?_⟩
  · rw [he, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  rintro ⟨p, hp, hp'⟩
  choose c hc using fun i => (p.coeff i).2
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hp'
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hp
  refine Polynomial.mem_support_iff.1 hi (Subtype.ext ?_)
  rw [← hc i, ZeroMemClass.coe_zero]
  refine HahnSeries.ext (funext fun d => ?_)
  rw [he, HahnSeries.coeff_zero]
  by_contra hne
  refine hv ⟨∑ j ∈ p.support, Polynomial.monomial j ((c j).coeff d), fun h => hne ?_, ?_⟩
  · have h' := congrArg (fun r => Polynomial.coeff r i) h
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Polynomial.coeff_zero, if_pos hi] at h'
    rw [h', map_zero]
  · have h' := congrArg (fun x : LaurentSeries F => x.coeff d) hp'
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero, ← map_pow] at h'
    rw [map_sum, ← h']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap e.fieldRange (LaurentSeries F) (p.coeff j) = e (c j) from (hc j).symm,
      mul_comm (e _), HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, he, smul_eq_mul,
      Polynomial.aeval_monomial, mul_comm]
    rfl

/-- The series in `Q` and `A` embed in the Laurent series by `Q = q²`, `A = T²`, and those of the
germs go to those of the nested Hilbert schemes. -/
private theorem exists_substitution :
    ∃ ψ : PowerSeries (Polynomial ℤ) →+* LaurentSeries (LaurentPolynomial ℤ),
      Function.Injective ψ ∧ ψ PowerSeries.X = HahnSeries.single 1 1 ^ 2 ∧
      ψ (PowerSeries.C Polynomial.X) = HahnSeries.C (LaurentPolynomial.T 1) ^ 2 ∧
      ∀ f, nestedHilbertSeries f = ψ (germSeries f) := by
  set a : Polynomial ℤ →+* LaurentPolynomial ℤ :=
    (Polynomial.aeval (LaurentPolynomial.T 2)).toRingHom with ha
  refine ⟨(HahnSeries.ofPowerSeries ℤ _).comp
    ((PowerSeries.expand 2 two_ne_zero).toRingHom.comp (PowerSeries.map a)), ?_, ?_, ?_,
    fun f => HahnSeries.ext (funext fun d => ?_)⟩
  · have hai : Function.Injective a := by
      refine fun p q h => Polynomial.expand_injective two_pos (Polynomial.toLaurent_injective ?_)
      have e : a = Polynomial.toLaurent.comp (Polynomial.expand ℤ 2 :
          Polynomial ℤ →+* Polynomial ℤ) :=
        Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [ha])
      rwa [e] at h
    intro x y h
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    refine PowerSeries.ext fun n => hai ?_
    have h2 := congrArg (PowerSeries.coeff (2 * n)) (HahnSeries.ofPowerSeries_injective h)
    rwa [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map,
      PowerSeries.coeff_map] at h2
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.map_X,
      PowerSeries.expand_X, map_pow, HahnSeries.ofPowerSeries_X]
  · rw [← map_pow, LaurentPolynomial.T_pow]
    simp [ha, PowerSeries.expand_C]
  · rcases le_or_gt 0 d with hd | hd
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      simp only [RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coeff_expand, PowerSeries.coeff_map]
      split_ifs with hn
      · obtain ⟨l, rfl⟩ := hn
        rw [Nat.mul_div_cancel_left l two_pos, Nat.cast_mul, Nat.cast_two,
          coeff_nestedHilbertSeries]
        rfl
      · rw [nestedHilbertSeries, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
          if_neg (by rwa [even_iff_two_dvd])]
    · simp [nestedHilbertSeries, PowerSeries.coeff_coe, hd]

/-- **A field with a reading** to which the two-variable Laurent series map injectively, with the
series of the nested Hilbert schemes going to that of the germ. -/
theorem exists_skeinReading :
    ∃ (K : Type) (_ : Field K) (v s : Kˣ) (R : SkeinReading K v s)
      (φ : LaurentSeries (LaurentPolynomial ℤ) →+* K), Function.Injective φ ∧
      φ (HahnSeries.C (LaurentPolynomial.T 1)) = (v : K) ∧
      φ (HahnSeries.single 1 1) = (s : K)⁻¹ ∧
      ∀ f, φ (nestedHilbertSeries f) = R.read (germSeries f) := by
  let F := FractionRing (LaurentPolynomial ℤ)
  have hι : Function.Injective (algebraMap (LaurentPolynomial ℤ) F) := IsFractionRing.injective _ _
  set v₀ : F := algebraMap (LaurentPolynomial ℤ) F (LaurentPolynomial.T 1) with hv₀
  have : CharZero (LaurentPolynomial ℤ) := charZero_of_injective_ringHom
    (f := (Polynomial.toLaurent : Polynomial ℤ →+* _).comp Polynomial.C)
    (Polynomial.toLaurent_injective.comp Polynomial.C_injective)
  have : CharZero F := charZero_of_injective_ringHom hι
  have : CharZero (LaurentSeries F) :=
    charZero_of_injective_ringHom (f := (HahnSeries.C : F →+* LaurentSeries F))
      HahnSeries.C_injective
  obtain ⟨k, hsk, hvk⟩ := exists_subfield (transcendental_variable (F := F))
  have hv₀0 : (HahnSeries.C v₀ : LaurentSeries F) ≠ 0 := fun h => hvk (h ▸ isAlgebraic_zero)
  set v : (LaurentSeries F)ˣ := Units.mk0 _ hv₀0 with hv
  set s : (LaurentSeries F)ˣ := Units.mk0 (HahnSeries.single (-1 : ℤ) (1 : F))
    (HahnSeries.single_ne_zero one_ne_zero) with hs
  have hsinv : (HahnSeries.single (1 : ℤ) (1 : F)) = (s : LaurentSeries F)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [hs, Units.val_mk0, HahnSeries.single_mul_single, mul_one, add_neg_cancel,
        HahnSeries.single_zero_one])
  have hst := transcendental_int (x := (s : LaurentSeries F)) fun p hp =>
    eq_zero_of_eval₂_single hp
  have hv2 : (v : LaurentSeries F) ^ 2 ≠ 1 := fun h =>
    hvk ⟨Polynomial.X ^ 2 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero two_pos _, by
      rw [hv, Units.val_mk0, hv₀] at h
      rw [map_sub, map_pow, Polynomial.aeval_X, h, map_one, map_one, sub_self]⟩
  have hsp : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn h =>
    hst ⟨Polynomial.X ^ n.natAbs - Polynomial.C 1,
      Polynomial.X_pow_sub_C_ne_zero (Int.natAbs_pos.2 hn) _, by
        simp [← Units.val_pow_eq_pow_val, pow_natAbs_eq_one.2 h]⟩
  have hz : (s : LaurentSeries F) - ↑s⁻¹ ≠ 0 := fun h => hsp 2 two_ne_zero (by
    rw [zpow_ofNat, pow_two]
    nth_rewrite 2 [Units.ext (sub_eq_zero.1 h)]
    exact mul_inv_cancel s)
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨L, hL⟩ := BandBridge.exists_annulusMap (v := v) hz
  obtain ⟨emb, -, -, hemb⟩ := exists_schurEmbedding τ hτ htr hblock L hL hst hsk hvk
  obtain ⟨⟨ev, hev, -⟩, -⟩ := UnknotEvaluation.existsUnique_isUnknotEvaluation hz hv2
  obtain ⟨φ, hφ⟩ := exists_ringHom_coeff (algebraMap (LaurentPolynomial ℤ) F)
  have hφi : Function.Injective φ := fun x y h => HahnSeries.ext (funext fun d => hι (by
    rw [← hφ, ← hφ, h]))
  have hφT : φ (HahnSeries.C (LaurentPolynomial.T 1)) = (v : LaurentSeries F) := by
    refine HahnSeries.ext (funext fun d => ?_)
    rw [hφ, hv, Units.val_mk0, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single, hv₀]
    split_ifs <;> simp
  have hφq : φ (HahnSeries.single 1 1) = (s : LaurentSeries F)⁻¹ := by
    refine HahnSeries.ext (funext fun d => ?_)
    rw [← hsinv, hφ, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  obtain ⟨ψ, hψi, hψX, hψA, hψf⟩ := exists_substitution
  refine ⟨LaurentSeries F, inferInstance, v, s,
    ⟨hv2, hsp, ev, hev, emb, hemb, closure_mem_span_schur hst τ hτ htr emb hemb, φ.comp ψ,
      hφi.comp hψi, ?_, ?_⟩, φ, hφi, hφT, hφq, fun f => congrArg φ (hψf f)⟩
  · rw [RingHom.comp_apply, hψX, map_pow, hφq]
    simp [zpow_neg]
  · rw [RingHom.comp_apply, hψA, map_pow, hφT]

end SkeinStructure.PlaneCurve

end
