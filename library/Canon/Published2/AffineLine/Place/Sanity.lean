import Canon.Published2.AffineLine.Place
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Tests for the places of the field of rational functions at the points of the line

Over an algebraically closed field the places at the points of the line are all places but one, the
place at infinity, where the coordinate has a pole.
-/

namespace Published2.AffineLine.PlaceSanity

open Polynomial IsDedekindDomain
open scoped RatFunc

variable {k : Type*} [Field k]

/-- A valuation that is less than one exactly for the polynomials vanishing at `a` is at most one
exactly for the functions without a pole at `a`. -/
private theorem valuation_le_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation k⟮X⟯ Γ} {a : k} (h : ∀ p : k[X], v (algebraMap _ _ p) ≤ 1)
    (h1 : ∀ p : k[X], v (algebraMap _ _ p) < 1 ↔ p.eval a = 0) (f : k⟮X⟯) :
    v f ≤ 1 ↔ f.denom.eval a ≠ 0 := by
  have h2 : v f = _ := congrArg v f.num_div_denom.symm
  rw [h2, map_div₀, div_le_one₀ (by simp [zero_lt_iff, f.denom_ne_zero])]
  constructor
  · intro h3 h4
    have h5 : f.num.eval a ≠ 0 := fun h5 => by
      obtain ⟨u, w, h6⟩ := f.isCoprime_num_denom
      simpa [h4, h5] using congrArg (eval a) h6
    exact h5 ((h1 _).1 (h3.trans_lt ((h1 _).2 h4)))
  · intro h3
    rw [(h _).eq_of_not_lt fun h4 => h3 ((h1 f.denom).1 h4)]
    exact h _

/-- The valuation of the place at `a`. -/
private theorem exists_valuation (a : k) : ∃ v : HeightOneSpectrum k[X],
    v.asIdeal = .span {X - C a} ∧ (place a).ring = (v.valuation k⟮X⟯).valuationSubring :=
  ⟨_, rfl, rfl⟩

/-- The valuation ring of the place at `a` consists of the functions without a pole at `a`. -/
theorem mem_ring_iff (a : k) (f : k⟮X⟯) : f ∈ (place a).ring ↔ f.denom.eval a ≠ 0 := by
  obtain ⟨v, hv, h⟩ := exists_valuation a
  rw [h, Valuation.mem_valuationSubring_iff, valuation_le_one_iff v.valuation_le_one]
  intro p
  rw [v.valuation_lt_one_iff_mem, hv, Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def]

/-- The function `X - a` is a uniformiser at `a`. -/
theorem maximalIdeal_eq (a : k) : ∃ h : RatFunc.X - RatFunc.C a ∈ (place a).ring,
    IsLocalRing.maximalIdeal (place a).ring = Ideal.span {⟨RatFunc.X - RatFunc.C a, h⟩} := by
  obtain ⟨v, hv, h⟩ := exists_valuation a
  have h1 : v.valuation k⟮X⟯ (RatFunc.X - RatFunc.C a) = WithZero.exp (-1) := by
    rw [← v.intValuation_singleton (X_sub_C_ne_zero a) hv, ← v.valuation_of_algebraMap (K := k⟮X⟯)]
    simp
  rw [h]
  have h2 : RatFunc.X - RatFunc.C a ∈ (v.valuation k⟮X⟯).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, h1]
    decide
  refine ⟨h2, Valuation.IsUniformizer.is_generator (π := ⟨_, h2⟩) ?_⟩
  rw [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
    (v.valuation_surjective _)]
  exact h1

/-- The valuation of a place is trivial on the constants. -/
private theorem isTrivialOn (P : AlgebraicSet.Place k k⟮X⟯) : P.ring.valuation.IsTrivialOn k where
  eq_one c hc := by
    refine ((P.ring.valuation_le_one_iff _).2 (P.algebraMap_mem c)).antisymm ?_
    have h := (P.ring.valuation_le_one_iff _).2 (P.algebraMap_mem c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using hc)] at h

/-- At a place without a pole of the coordinate, over an algebraically closed field, some function
`X - a` vanishes. -/
private theorem exists_valuation_lt_one [IsAlgClosed k] (P : AlgebraicSet.Place k k⟮X⟯)
    (hX : P.ring.valuation RatFunc.X ≤ 1) :
    ∃ a : k, P.ring.valuation (algebraMap k[X] k⟮X⟯ (X - C a)) < 1 := by
  have := isTrivialOn P
  by_contra! h
  have hp (p : k[X]) (hp : p ≠ 0) : P.ring.valuation (algebraMap k[X] k⟮X⟯ p) = 1 := by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, map_mul, map_multiset_prod,
      map_multiset_prod, Multiset.prod_eq_one, mul_one]
    · exact this.eq_one _ (leadingCoeff_ne_zero.2 hp)
    · simp only [Multiset.mem_map, exists_exists_and_eq_and]
      rintro _ ⟨a, -, rfl⟩
      exact (valuation_le_one_of_valuation_X_le_one _ hX _).antisymm (h a)
  obtain ⟨f, hf⟩ := IsDiscreteValuationRing.exists_irreducible P.ring
  have h1 := (P.ring.valuation_lt_one_iff f).1 ((IsLocalRing.mem_maximalIdeal f).2 hf.not_isUnit)
  have h2 : (f : k⟮X⟯) ≠ 0 := by simpa using hf.ne_zero
  rw [← RatFunc.num_div_denom (f : k⟮X⟯), map_div₀, hp _ (by simpa using h2),
    hp _ (RatFunc.denom_ne_zero _)] at h1
  simp at h1

/-- A place is determined by its valuation ring. -/
private theorem ext_ring {P Q : AlgebraicSet.Place k k⟮X⟯} (h : P.ring = Q.ring) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- Over an algebraically closed field the places without a pole of the coordinate are those at the
points of the line. -/
theorem existsUnique_iff [IsAlgClosed k] (P : AlgebraicSet.Place k k⟮X⟯) :
    (∃! a, P = place a) ↔ RatFunc.X ∈ P.ring := by
  constructor
  · rintro ⟨a, rfl, -⟩
    simp [mem_ring_iff]
  · intro hX
    rw [← P.ring.valuation_le_one_iff] at hX
    obtain ⟨a, ha⟩ := exists_valuation_lt_one P hX
    have := isTrivialOn P
    have h (p : k[X]) := valuation_le_one_of_valuation_X_le_one _ hX p
    have h1 (p : k[X]) : P.ring.valuation (algebraMap _ _ p) < 1 ↔ p.eval a = 0 := by
      have h2 : P.ring.valuation (algebraMap _ _ (p - C (p.eval a))) < 1 := by
        obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
        rw [hq, map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le ha (h q)
      constructor
      · intro h3
        by_contra h4
        have h5 := P.ring.valuation.map_sub_lt h3 h2
        rw [← map_sub, sub_sub_cancel] at h5
        exact h5.ne (this.eq_one _ h4)
      · intro h3
        simpa [h3] using h2
    refine ⟨a, ext_ring (SetLike.ext fun f => ?_), fun b hb => ?_⟩
    · rw [mem_ring_iff, ← P.ring.valuation_le_one_iff, valuation_le_one_iff h h1]
    · subst hb
      obtain ⟨h3, h4⟩ := maximalIdeal_eq b
      have h5 := ((place b).ring.valuation_lt_one_iff ⟨_, h3⟩).1
        (h4 ▸ Ideal.mem_span_singleton_self _)
      have h6 := (h1 (X - C b)).1 (by simpa using h5)
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h6
      exact h6.symm

end Published2.AffineLine.PlaceSanity
