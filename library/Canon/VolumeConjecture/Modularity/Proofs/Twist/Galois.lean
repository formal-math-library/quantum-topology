/-
The conjugates of the twist sum of a cusp.
-/
import Canon.Lemmas.NumberTheory.CyclotomicIrreducible
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Shift
import Mathlib.FieldTheory.Extension

/-!
# Conjugate twist sums

The exponentials `u` of a saddle are rational functions, with integral coefficients, of a root
`α` of a monic irreducible integral polynomial `f`.  If `f` has a simple root modulo every prime,
the cyclotomic polynomials are irreducible over the field of `α`; so any two points `(α, ζ, θ)`
with `f α = 0`, `ζ` a primitive `c`-th root and `θ i ^ c = u i` are conjugate up to a shift of the
roots `θ`, and the twist sum vanishes at all of them or at none.

## Main definitions

* `VolumeConjecture.ModularityAux.IsSaddleTuple`: a point `(α, ζ, θ)` over the saddle.

## Main results

* `VolumeConjecture.ModularityAux.cuspTwist_ne_zero_transfer`: the non-vanishing at one point
  gives it at every other.
-/

noncomputable section

open Finset Polynomial VolumeConjecture.Expansion IntermediateField

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {R S : Type*} [Field R] [Field S] {D : DilogData n}

/-- Field homomorphisms keep and reflect the saddle equations. -/
theorem IsCriticalPower.map_iff (φ : R →+* S) {u : Fin n → R} :
    IsCriticalPower D (fun i => φ (u i)) ↔ IsCriticalPower D u := by
  have h1 : ∀ j, ∏ l, φ (u l) ^ (D.term j).coeff l = φ (∏ l, u l ^ (D.term j).coeff l) :=
    fun j => by simp
  constructor
  · intro h
    refine ⟨fun i h0 => h.ne_zero i (by simp [h0]), fun j h0 => h.monomial_ne_one j ?_,
      fun i => φ.injective (by simpa using h.equation i)⟩
    rw [h1, h0, map_one]
  · intro h
    refine ⟨fun i => by simpa using h.ne_zero i, fun j => ?_,
      fun i => by simpa using congrArg φ (h.equation i)⟩
    rw [h1]
    exact fun h0 => h.monomial_ne_one j (φ.injective (h0.trans (map_one φ).symm))

variable (f : ℤ[X]) (P Q : Fin n → ℤ[X])

/-- A root `α` of the saddle polynomial, a primitive `c`-th root of unity and `c`-th roots of the
values at `α` of the fractions `P i / Q i`. -/
structure IsSaddleTuple (c : ℕ) (α ζ : R) (θ : Fin n → R) : Prop where
  root : aeval α f = 0
  pos : 0 < c
  primitive : IsPrimitiveRoot ζ c
  den_ne_zero : ∀ i, aeval α (Q i) ≠ 0
  pow_eq : ∀ i, θ i ^ c = aeval α (P i) / aeval α (Q i)

variable {f P Q}

/-- The saddle equations at one point over the saddle give them at every point in an
algebraically closed field, and a twist sum that is not zero there is not zero at the first. -/
theorem cuspTwist_ne_zero_transfer {L L' : Type*} [Field L] [CharZero L] [Field L'] [CharZero L']
    [IsAlgClosed L'] (hD : HasRootPhase D) (hlin : ∀ i, D.lin i = -D.linN i) (hf : f.Monic)
    (hirr : Irreducible f)
    (hp : ∀ p : ℕ, ∀ _ : Fact p.Prime, ∃ r : AlgebraicClosure (ZMod p),
      aeval r f = 0 ∧ aeval r (derivative f) ≠ 0)
    {c : ℕ} {α ζ : L} {θ : Fin n → L} (h : IsSaddleTuple f P Q c α ζ θ)
    (hcrit : IsCriticalPower D fun i => θ i ^ c)
    {α' ζ' : L'} {θ' : Fin n → L'} (h' : IsSaddleTuple f P Q c α' ζ' θ')
    (hne : cuspTwist D c ζ' θ' ≠ 0) : cuspTwist D c ζ θ ≠ 0 := by
  have hint : IsIntegral ℚ α :=
    ⟨f.map (algebraMap ℤ ℚ), hf.map _, by rw [← aeval_def, aeval_map_algebraMap, h.root]⟩
  have hmin : minpoly ℚ α = f.map (algebraMap ℤ ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_
      (by rw [aeval_map_algebraMap, h.root]) (hf.map _)).symm
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).1 hirr
  let τ₀ : ℚ⟮α⟯ →ₐ[ℚ] L' := (algHomAdjoinIntegralEquiv ℚ hint).symm
    ⟨α', by rw [hmin, mem_aroots, aeval_map_algebraMap]; exact ⟨(hf.map _).ne_zero, h'.root⟩⟩
  have hτ₀ : τ₀ (AdjoinSimple.gen ℚ α) = α' := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  let : Algebra ℚ ℚ⟮α⟯ := ℚ⟮α⟯.algebra'
  have hA : Irreducible (cyclotomic c ℚ⟮α⟯) := by
    refine irreducible_cyclotomic_of_simpleRoots hf hirr (α := AdjoinSimple.gen ℚ α) ?_ ?_ hp h.pos
    · apply (algebraMap ℚ⟮α⟯ L).injective
      rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, h.root]
    · apply IntermediateField.lift_injective ℚ⟮α⟯
      rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]
  let algA : Algebra ℚ⟮α⟯ L' := τ₀.toRingHom.toAlgebra
  have hζmin : cyclotomic c ℚ⟮α⟯ = minpoly ℚ⟮α⟯ ζ := by
    refine minpoly.eq_of_irreducible_of_monic hA ?_ (cyclotomic.monic c _)
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (h.primitive.isRoot_cyclotomic h.pos).eq_zero
  have hθint : ∀ i, IsIntegral ℚ⟮α⟯ (θ i) := fun i => by
    refine IsIntegral.of_pow h.pos ?_
    rw [h.pow_eq i]
    obtain ⟨a, ha⟩ : ∃ a : ℚ⟮α⟯, (a : L) = aeval α (P i) / aeval α (Q i) :=
      ⟨aeval (AdjoinSimple.gen ℚ α) (P i) / aeval (AdjoinSimple.gen ℚ α) (Q i), by
        simp [← IntermediateField.aeval_coe, AdjoinSimple.coe_gen]⟩
    rw [← ha]
    exact isIntegral_algebraMap
  let T : Set L := insert ζ (Set.range θ)
  have hK : ∀ s ∈ T, IsIntegral ℚ⟮α⟯ s ∧ ((minpoly ℚ⟮α⟯ s).map (algebraMap ℚ⟮α⟯ L')).Splits := by
    rintro s (rfl | ⟨i, rfl⟩)
    · exact ⟨(h.primitive.isIntegral h.pos).tower_top, IsAlgClosed.splits _⟩
    · exact ⟨hθint i, IsAlgClosed.splits _⟩
  obtain ⟨τ, hτ⟩ := exists_algHom_adjoin_of_splits_of_aeval (K := L') hK
    (subset_adjoin ℚ⟮α⟯ T (Set.mem_insert ζ _)) (y := ζ') (by
      rw [← hζmin, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact (h'.primitive.isRoot_cyclotomic h.pos).eq_zero)
  let ζB : adjoin ℚ⟮α⟯ T := ⟨ζ, subset_adjoin ℚ⟮α⟯ T (Set.mem_insert ζ _)⟩
  let θB : Fin n → adjoin ℚ⟮α⟯ T := fun i =>
    ⟨θ i, subset_adjoin ℚ⟮α⟯ T (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  have hval : ∀ g : ℤ[X], τ (algebraMap ℚ⟮α⟯ _ (aeval (AdjoinSimple.gen ℚ α) g)) = aeval α' g :=
    fun g => by
      rw [AlgHom.commutes, show algebraMap ℚ⟮α⟯ L' (aeval (AdjoinSimple.gen ℚ α) g) =
        τ₀ (aeval (AdjoinSimple.gen ℚ α) g) from rfl,
        ← AlgHom.restrictScalars_apply ℤ τ₀, ← aeval_algHom_apply,
        AlgHom.restrictScalars_apply, hτ₀]
  have hpowB : ∀ i, θB i ^ c = algebraMap ℚ⟮α⟯ _ (aeval (AdjoinSimple.gen ℚ α) (P i)) /
      algebraMap ℚ⟮α⟯ _ (aeval (AdjoinSimple.gen ℚ α) (Q i)) := fun i => by
    apply Subtype.val_injective
    simp [θB, h.pow_eq i, ← IntermediateField.aeval_coe, AdjoinSimple.coe_gen]
  have hpow : ∀ i, τ (θB i) ^ c = θ' i ^ c := fun i => by
    rw [← map_pow, hpowB, map_div₀, hval, hval, h'.pow_eq]
  have hcritB : IsCriticalPower D fun i => θB i ^ c :=
    (IsCriticalPower.map_iff (adjoin _ T).val.toRingHom).1 (by simpa [θB] using hcrit)
  have hcrit' : IsCriticalPower D fun i => θ' i ^ c := by
    simp_rw [← hpow, ← map_pow]
    exact (IsCriticalPower.map_iff τ.toRingHom).2 hcritB
  have hB : cuspTwist D c ζB θB ≠ 0 :=
    cuspTwist_ne_zero_of_ringHom τ.toRingHom hD hlin h'.primitive h.pos hcrit' hτ hpow hne
  intro hzero
  refine hB ((adjoin _ T).val.toRingHom.injective ?_)
  rw [map_cuspTwist, map_zero]
  exact hzero

end VolumeConjecture.ModularityAux

end
