import Canon.Published3.CharacterVariety.GenericPoint
import Canon.Published3.CharacterVariety.RepresentationIdeal.Sanity
import Canon.Lemmas.Links3.CharacterVariety.FieldExtension
import Canon.Lemmas.Links3.CharacterVariety.GenericMatrix
import Canon.Lemmas.Links3.CharacterVariety.GenericRepresentation
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Nullstellensatz

/-!
# Tests for generic points in the sense of Weil

* A point is generic for the whole affine space exactly when its coordinates are algebraically
  independent. Over an algebraically closed field a point of a variety is generic exactly when all
  points of the variety are specialisations of it, and every variety has generic points in a
  universal domain. The imaginary unit is not a generic point over the real numbers of any variety.
* If the representation variety is irreducible and reduced, then a representation is generic over
  `k` exactly when the algebra map from the universal representation ring is injective.
* A generic representation that is a specialisation of another one specialises to that one. Over an
  algebraically closed field every representation is a specialisation of a generic one.
* The group of order two has two representations, and both are generic. A representation of the
  infinite cyclic group by a matrix with three algebraically independent entries is generic, and the
  trivial representation of this group is not.
-/

namespace Published3.GenericPoint.Sanity

open MvPolynomial

open scoped MatrixGroups

open _root_.CharacterVariety (RepRing)

universe u v w

section Points

variable {k : Type u} {Ω : Type v} {σ : Type w} [Field k] [Field Ω] [Algebra k Ω]
  {P : Ideal (MvPolynomial σ k)} {x : σ → Ω}

/-- A point is generic for the whole affine space exactly when its coordinates are algebraically
independent. -/
theorem isGenericPoint_bot_iff (x : σ → Ω) :
    IsGenericPoint (⊥ : Ideal (MvPolynomial σ k)) x ↔ AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff, IsGenericPoint, Ideal.map_bot]
  exact ⟨fun h f hf => Ideal.mem_bot.1 ((h.2 f).1 hf), fun h => ⟨Ideal.isPrime_bot, fun f =>
    ⟨fun hf => Ideal.mem_bot.2 (h f hf), fun hf => by rw [Ideal.mem_bot.1 hf, map_zero]⟩⟩⟩

/-- A point is a generic point of at most one variety over `k`: its ideal consists of all
polynomials over `k` that vanish at the point. -/
theorem eq_vanishingIdeal_of_isGenericPoint (h : IsGenericPoint P x) :
    P = vanishingIdeal k {x} := by
  ext f
  rw [mem_vanishingIdeal_singleton_iff]
  exact (h.2 f).symm

/-- A point is a generic point of a variety `V` in the sense of Weil exactly when, in the spectrum
of the ring of polynomials over `k`, the prime ideal of the polynomials that vanish at it is the
generic point of the closed set that belongs to `V`. -/
theorem isGenericPoint_iff_isGenericPoint [P.IsPrime]
    (hP : (P.map (MvPolynomial.map (algebraMap k Ω))).IsPrime) : IsGenericPoint P x ↔
      _root_.IsGenericPoint (pointToPoint x : PrimeSpectrum (MvPolynomial σ k))
        (PrimeSpectrum.zeroLocus P) := by
  rw [_root_.IsGenericPoint, PrimeSpectrum.closure_singleton]
  constructor
  · intro h
    rw [eq_vanishingIdeal_of_isGenericPoint h]
    rfl
  · intro h
    have h1 := congrArg PrimeSpectrum.vanishingIdeal h
    rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, Ideal.IsPrime.radical inferInstance,
      Ideal.IsPrime.radical inferInstance] at h1
    refine ⟨hP, fun f => ?_⟩
    rw [← mem_vanishingIdeal_singleton_iff, ← h1]
    rfl

/-- The definition by specialisations: over an algebraically closed field `Ω`, a point of a variety
`V` in a space of finite dimension is a generic point of `V` over `k` exactly when all points of `V`
are specialisations of it, that is, satisfy all its polynomial relations over `k`. -/
theorem isGenericPoint_iff_specialisation [IsAlgClosed Ω] [Finite σ] [P.IsPrime]
    (hP : (P.map (MvPolynomial.map (algebraMap k Ω))).IsPrime) : IsGenericPoint P x ↔
      x ∈ zeroLocus Ω P ∧
        ∀ y ∈ zeroLocus Ω P, ∀ f : MvPolynomial σ k, aeval x f = 0 → aeval y f = 0 := by
  refine ⟨fun h => ⟨fun f hf => (h.2 f).2 hf, fun y hy f hf => hy f ((h.2 f).1 hf)⟩,
    fun h => ⟨hP, fun f => ⟨fun hf => ?_, fun hf => h.1 f hf⟩⟩⟩
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := Ω) P]
  exact fun y hy => h.2 y hy f hf

/-- Every variety over `k` has a generic point over `k` with coordinates in a universal domain: an
algebraically closed field whose transcendence degree over `k` is at least the number of the
coordinates. -/
theorem exists_isGenericPoint [IsAlgClosed Ω]
    (h : Cardinal.lift.{v} (Cardinal.mk σ) ≤ Cardinal.lift.{w} (Algebra.trdeg k Ω)) [P.IsPrime]
    (hP : (P.map (MvPolynomial.map (algebraMap k Ω))).IsPrime) :
    ∃ x : σ → Ω, IsGenericPoint P x := by
  have h1 : Algebra.trdeg k (MvPolynomial σ k ⧸ P) ≤ Cardinal.lift.{u} (Cardinal.mk σ) :=
    (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)).trans
      MvPolynomial.trdeg_of_isDomain.le
  obtain ⟨φ, hφ⟩ := CharacterVariety.exists_algHom_injective (k := k) (Ω := Ω)
    (A := MvPolynomial σ k ⧸ P) (by
      have h2 := Cardinal.lift_le.{v}.2 h1
      have h3 := Cardinal.lift_le.{u}.2 h
      simp only [Cardinal.lift_lift] at h2 h3
      exact h2.trans h3)
  refine ⟨fun i => φ (Ideal.Quotient.mk P (X i)), hP, fun f => ?_⟩
  have h2 : aeval (fun i => φ (Ideal.Quotient.mk P (X i))) =
      φ.comp (Ideal.Quotient.mkₐ k P) := by
    ext i
    simp
  rw [h2, AlgHom.comp_apply, map_eq_zero_iff φ hφ]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Example: a point of the line `y = 0` in the plane with a transcendental first coordinate is a
generic point of the line over the rational numbers. -/
theorem isGenericPoint_line {t : ℂ} (ht : Transcendental ℚ t) :
    IsGenericPoint (Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)}) ![t, 0] := by
  refine ⟨?_, fun f => ?_⟩
  · rw [Ideal.map_span, Set.image_singleton, map_X,
      Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)]
    exact MvPolynomial.X_prime
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hf
    have h1 : Polynomial.aeval t (aeval ![(Polynomial.X : Polynomial ℚ), 0] f) = 0 := by
      rw [← hf, ← AlgHom.comp_apply]
      congr 1
      ext i
      fin_cases i <;> simp
    have h2 := (transcendental_iff.1 ht) _ h1
    have h3 : aeval (fun j => if j = 1 then 0 else (X j : MvPolynomial (Fin 2) ℚ)) f = 0 := by
      have h4 : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ)).comp
          (aeval ![(Polynomial.X : Polynomial ℚ), 0]) =
            aeval fun j => if j = 1 then 0 else (X j : MvPolynomial (Fin 2) ℚ) :=
        MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp
      rw [← h4, AlgHom.comp_apply, h2, map_zero]
    have h5 := CharacterVariety.X_dvd_sub_aeval (k := ℚ) (1 : Fin 2) f
    rwa [h3, sub_zero] at h5
  · rintro ⟨g, rfl⟩
    simp

/-- Non-example: the imaginary unit is not a generic point over the real numbers of any variety.
The real polynomials that vanish at it define two points. -/
theorem not_isGenericPoint_I (P : Ideal (MvPolynomial Unit ℝ)) :
    ¬ IsGenericPoint P fun _ => Complex.I := by
  rintro ⟨h, hP⟩
  have h1 : (X () ^ 2 + 1 : MvPolynomial Unit ℝ) ∈ P := (hP _).1 (by simp)
  have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℝ ℂ)) h1
  have h3 : (MvPolynomial.map (algebraMap ℝ ℂ) (X () ^ 2 + 1) : MvPolynomial Unit ℂ) =
      (X () - C Complex.I) * (X () + C Complex.I) := by
    have h4 : (C Complex.I * C Complex.I : MvPolynomial Unit ℂ) = -1 := by
      rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
    simp only [map_add, map_pow, map_X, map_one]
    linear_combination h4
  have h5 : ∀ c : ℂ, (∀ f ∈ P, aeval (fun _ => c) f = 0) →
      ∀ g ∈ P.map (MvPolynomial.map (algebraMap ℝ ℂ)), eval (fun _ => c) g = 0 :=
    fun c hc => Ideal.map_le_iff_le_comap (K := RingHom.ker (eval fun _ => c)).2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, eval_map]
      exact hc f hf
  have h6 : ∀ f ∈ P, aeval (fun _ => -Complex.I) f = 0 := fun f hf => by
    have h7 : aeval (fun _ => -Complex.I) = Complex.conjAe.toAlgHom.comp
        (aeval fun _ => Complex.I : MvPolynomial Unit ℝ →ₐ[ℝ] ℂ) := by
      ext
      simp
    rw [h7, AlgHom.comp_apply, (hP f).2 hf, map_zero]
  rw [h3] at h2
  rcases h.mem_or_mem h2 with h7 | h7
  · have h8 := h5 _ h6 _ h7
    rw [map_sub, eval_X, eval_C] at h8
    exact Complex.I_ne_zero (by linear_combination -h8 / 2)
  · have h8 := h5 _ (fun f hf => (hP f).2 hf) _ h7
    rw [map_add, eval_X, eval_C] at h8
    exact Complex.I_ne_zero (by linear_combination h8 / 2)

/-- A point with coordinates in `k` is a generic point over `k`: it is a variety by itself. -/
theorem isGenericPoint_algebraMap (a : σ → k) :
    IsGenericPoint (RingHom.ker (eval a)) fun i => algebraMap k Ω (a i) := by
  refine ⟨CharacterVariety.map_ker_eval (Ω := Ω) a ▸ RingHom.ker_isPrime _, fun f => ?_⟩
  have h : aeval (fun i => algebraMap k Ω (a i)) f = algebraMap k Ω (eval a f) := by
    rw [← coe_aeval_eq_eval]
    exact aeval_algebraMap_apply Ω a f
  rw [h, map_eq_zero, RingHom.mem_ker]

end Points

section Representations

variable {k : Type u} {Ω : Type v} {Γ : Type w} [Field k] [Field Ω] [Algebra k Ω] [Group Γ]

/-- The case of an irreducible variety: if the representation ring over `Ω` has no zero divisors,
then a representation is generic over `k` exactly when the algebra map from the representation ring
over `k` that belongs to it is injective. -/
theorem isGenericRepresentation_iff_injective [IsDomain (RepRing Ω Γ)] (ρ : Γ →* SL(2, Ω)) :
    IsGenericRepresentation k ρ ↔ Function.Injective (RepRing.liftHom (k := k) ρ) :=
  CharacterVariety.isGenericRepresentation_iff_injective ρ

/-- Generic representations are those with the largest sets of specialisations: if a generic
representation `ρ` is a specialisation of a representation `η`, then `η` is one of `ρ`. -/
theorem aeval_eq_zero_of_specialisation {ρ : Γ →* SL(2, Ω)} (hρ : IsGenericRepresentation k ρ)
    {K : Type*} [Field K] [Algebra k K] (η : Γ →* SL(2, K))
    (h : ∀ f : MvPolynomial (Γ × Fin 2 × Fin 2) k,
      aeval (fun x : Γ × Fin 2 × Fin 2 => (η x.1).1 x.2.1 x.2.2) f = 0 →
        aeval (fun x : Γ × Fin 2 × Fin 2 => (ρ x.1).1 x.2.1 x.2.2) f = 0)
    {f : MvPolynomial (Γ × Fin 2 × Fin 2) k}
    (hf : aeval (fun x : Γ × Fin 2 × Fin 2 => (ρ x.1).1 x.2.1 x.2.2) f = 0) :
    aeval (fun x : Γ × Fin 2 × Fin 2 => (η x.1).1 x.2.1 x.2.2) f = 0 := by
  obtain ⟨P, hP, -, hP'⟩ := hρ
  exact hP.2 (y := RingHom.ker (RepRing.evalPoly (k := k) η))
    ⟨RingHom.ker_isPrime _, fun f hf => RepRing.evalPoly_eq_zero η f hf⟩
      (fun f hf => (hP' f).1 (h f hf)) ((hP' f).1 hf)

/-- Generic representations exist: over an algebraically closed field `k`, every representation in
`SL₂` of a universal domain is a specialisation of a generic one. -/
theorem exists_isGenericRepresentation [IsAlgClosed k] [IsAlgClosed Ω]
    (h : Cardinal.lift.{v} (Cardinal.mk (Γ × Fin 2 × Fin 2)) ≤
      Cardinal.lift.{w} (Algebra.trdeg k Ω)) (η : Γ →* SL(2, Ω)) : ∃ ρ : Γ →* SL(2, Ω), IsGenericRepresentation k ρ ∧
      ∀ f : MvPolynomial (Γ × Fin 2 × Fin 2) k,
        aeval (fun x : Γ × Fin 2 × Fin 2 => (ρ x.1).1 x.2.1 x.2.2) f = 0 →
          aeval (fun x : Γ × Fin 2 × Fin 2 => (η x.1).1 x.2.1 x.2.2) f = 0 := by
  have := RingHom.ker_isPrime (RepRing.evalPoly (k := k) η)
  obtain ⟨P, hP, hPη⟩ := Ideal.exists_minimalPrimes_le
    (J := RingHom.ker (RepRing.evalPoly (k := k) η)) fun f hf => RepRing.evalPoly_eq_zero η f hf
  have := hP.1.1
  obtain ⟨x, hx⟩ := exists_isGenericPoint h (CharacterVariety.isPrime_map_of_isAlgClosed (Ω := Ω) P)
  let π : RepRing k Γ →ₐ[k] Ω := Ideal.Quotient.liftₐ _ (aeval x) fun f hf => (hx.2 f).2 (hP.1.2 hf)
  let ρ : Γ →* SL(2, Ω) := (Matrix.SpecialLinearGroup.map π.toRingHom).comp (RepRing.univRep k Γ)
  have hρ : (fun x : Γ × Fin 2 × Fin 2 => (ρ x.1).1 x.2.1 x.2.2) = x := by
    funext y
    exact aeval_X x y
  exact ⟨ρ, ⟨P, hP, hρ ▸ hx⟩, fun f hf => hPη ((hx.2 f).1 (hρ ▸ hf))⟩

end Representations

section OrderTwo

/-- In a domain with `2 ≠ 0` a matrix of determinant one with square one is `1` or `-1`. -/
theorem exists_eq_smul_one {k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (h2 : (2 : k) ≠ 0) {A : SL(2, R)} (hA : A * A = 1) :
    ∃ ε : k, A.1 = algebraMap k R ε • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have h3 : (2 : R) ≠ 0 := by
    rw [← map_ofNat (algebraMap k R)]
    exact (map_ne_zero_iff _ (algebraMap k R).injective).2 h2
  have h4 : A.1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := by
    rw [← Matrix.adjugate_fin_two, ← Matrix.SpecialLinearGroup.coe_inv,
      ← eq_inv_of_mul_eq_one_left hA]
  have h5 : A.1 0 0 = A.1 1 1 := congrFun₂ h4 0 0
  have h6 : A.1 0 1 = -A.1 0 1 := congrFun₂ h4 0 1
  have h7 : A.1 1 0 = -A.1 1 0 := congrFun₂ h4 1 0
  replace h6 := (mul_eq_zero.1 (by linear_combination h6 : 2 * A.1 0 1 = 0)).resolve_left h3
  replace h7 := (mul_eq_zero.1 (by linear_combination h7 : 2 * A.1 1 0 = 0)).resolve_left h3
  have h8 := A.2
  rw [Matrix.det_fin_two, h6, zero_mul, sub_zero, h5] at h8
  rcases mul_self_eq_one_iff.1 h8 with h | h
  · refine ⟨1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h5, h6, h7, h]
  · refine ⟨-1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h5, h6, h7, h]

/-- The case of two points: the group of order two has two representations in `SL₂`, the trivial one
and the one by `-1`, and both are generic: each of them is an irreducible component of the
representation variety. -/
theorem isGenericRepresentation_orderTwo {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (h2 : (2 : k) ≠ 0) (ρ : Multiplicative (ZMod 2) →* SL(2, Ω)) : IsGenericRepresentation k ρ := by
  have hg : ∀ γ : Multiplicative (ZMod 2), γ * γ = 1 := by decide
  choose ε hε using fun γ => exists_eq_smul_one h2 (A := ρ γ) (by rw [← map_mul, hg, map_one])
  let a : Multiplicative (ZMod 2) × Fin 2 × Fin 2 → k :=
    fun x => (ε x.1 • (1 : Matrix (Fin 2) (Fin 2) k)) x.2.1 x.2.2
  have ha : (fun x : Multiplicative (ZMod 2) × Fin 2 × Fin 2 => (ρ x.1).1 x.2.1 x.2.2) =
      fun x => algebraMap k Ω (a x) := by
    funext x
    simp [hε, a, Matrix.one_apply, apply_ite (algebraMap k Ω)]
  have h3 := isGenericPoint_algebraMap (Ω := Ω) a
  rw [← ha] at h3
  refine ⟨_, ⟨⟨RingHom.ker_isPrime _,
    fun f hf => (h3.2 f).1 (RepRing.evalPoly_eq_zero ρ f hf)⟩, fun Q hQ hQ' f hf => ?_⟩, h3⟩
  have := hQ.1
  let η : Multiplicative (ZMod 2) →* SL(2, MvPolynomial _ k ⧸ Q) :=
    (Matrix.SpecialLinearGroup.map (Ideal.Quotient.factor hQ.2)).comp (RepRing.univRep k _)
  have hη : ∀ γ i j, (η γ).1 i j = Ideal.Quotient.mk Q (X (γ, i, j)) := fun _ _ _ => rfl
  have h4 : ∀ x, X x - C (a x) ∈ Q := by
    intro x
    obtain ⟨δ, hδ⟩ := exists_eq_smul_one h2 (A := η x.1) (by rw [← map_mul, hg, map_one])
    have h5 : ∀ i j, X (x.1, i, j) - C ((δ • (1 : Matrix (Fin 2) (Fin 2) k)) i j) ∈ Q := by
      intro i j
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hη, hδ, sub_eq_zero]
      by_cases h : i = j
      · simp [h]
        rfl
      · simp [h]
    have h6 : ε x.1 = δ := by
      simpa [a, sub_eq_zero] using hQ' (h5 0 0)
    change X x - C ((ε x.1 • (1 : Matrix (Fin 2) (Fin 2) k)) x.2.1 x.2.2) ∈ Q
    exact h6 ▸ h5 x.2.1 x.2.2
  have h5 := CharacterVariety.sub_C_eval_mem h4 f
  rwa [RingHom.mem_ker.1 hf, C_0, sub_zero] at h5

end OrderTwo

section Cyclic

/-- The algebra map that belongs to a representation of the infinite cyclic group, given by one
generator and no relators, is injective if the generator goes to a matrix of determinant one whose
first three entries are algebraically independent. -/
theorem injective_of_algebraicIndependent {k Ω : Type*} [CommRing k] [IsDomain k] [CommRing Ω]
    [Algebra k Ω] {a b c d : Ω} (h : AlgebraicIndependent k ![a, b, c])
    (ρ : PresentedGroup (∅ : Set (FreeGroup Unit)) →* SL(2, Ω))
    (hρ : (ρ (PresentedGroup.of ())).1 = !![a, b; c, d]) :
    Function.Injective (RepRing.liftHom (k := k) ρ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨e, he⟩ := CharacterVariety.RepresentationIdeal.Sanity.exists_algEquiv_repRing k
    (∅ : Set (FreeGroup Unit))
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (e.symm x)
  have h1 : ((RepRing.liftHom (k := k) ρ).comp e.toAlgHom).comp
      (Ideal.Quotient.mkₐ k (CharacterVariety.representationIdeal k 2 ∅)) =
        aeval fun x : Unit × Fin 2 × Fin 2 => !![a, b; c, d] x.2.1 x.2.2 := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [aeval_X, ← hρ]
    refine (congrArg (RepRing.liftHom (k := k) ρ) (he y.1 y.2.1 y.2.2)).trans ?_
    exact congrFun (congrFun (RepRing.map_liftHom_univMatrix (k := k) ρ (PresentedGroup.of y.1))
      y.2.1) y.2.2
  have hd : a * d - b * c = 1 := by
    have h2 := (ρ (PresentedGroup.of ())).2
    rwa [hρ, Matrix.det_fin_two_of] at h2
  have h3 : aeval (fun x : Unit × Fin 2 × Fin 2 => !![a, b; c, d] x.2.1 x.2.2) f = 0 := by
    rw [← h1, ← hx]
    exact congrArg (RepRing.liftHom (k := k) ρ) (e.symm_apply_eq.1 hf.symm).symm
  obtain ⟨g, hg⟩ := CharacterVariety.detRelation_dvd_of_aeval_eq_zero h hd f h3
  have h4 : f ∈ CharacterVariety.representationIdeal k 2 (∅ : Set (FreeGroup Unit)) := by
    rw [CharacterVariety.RepresentationIdeal.Sanity.representationIdeal_empty, hg]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), ?_⟩)
    simp [Matrix.det_fin_two, CharacterVariety.detRelation]
  exact e.symm.injective (by rw [map_zero, ← hf, Ideal.Quotient.eq_zero_iff_mem]; exact h4)

/-- A field with three algebraically independent elements contains the entries of a generic matrix:
the infinite cyclic group has a representation with three algebraically independent entries. -/
theorem exists_algebraicIndependent {k Ω : Type*} [CommRing k] [Nontrivial k] [Field Ω]
    [Algebra k Ω] {x : Fin 3 → Ω} (h : AlgebraicIndependent k x) :
    ∃ (ρ : PresentedGroup (∅ : Set (FreeGroup Unit)) →* SL(2, Ω)) (a b c d : Ω),
      AlgebraicIndependent k ![a, b, c] ∧ (ρ (PresentedGroup.of ())).1 = !![a, b; c, d] := by
  have h0 : x = ![x 0, x 1, x 2] := by
    funext i
    fin_cases i <;> rfl
  have h1 : x 0 ≠ 0 := h.ne_zero 0
  let M : SL(2, Ω) := ⟨!![x 0, x 1; x 2, (1 + x 1 * x 2) / x 0], by
    rw [Matrix.det_fin_two_of]
    field_simp
    ring⟩
  exact ⟨PresentedGroup.toGroup (f := fun _ => M) (by simp), _, _, _, _, h0 ▸ h,
    by rw [PresentedGroup.toGroup.of]⟩

/-- The representation ring of the infinite cyclic group over a field has no zero divisors. -/
theorem isDomain_repRing (K : Type*) [Field K] :
    IsDomain (RepRing K (PresentedGroup (∅ : Set (FreeGroup Unit)))) := by
  obtain ⟨ρ, a, b, c, d, h, hρ⟩ := exists_algebraicIndependent
    ((MvPolynomial.algebraicIndependent_X (Fin 3) K).map' (f := IsScalarTower.toAlgHom K
      (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)))
        (IsFractionRing.injective _ _))
  exact (injective_of_algebraicIndependent h ρ hρ).isDomain (RepRing.liftHom (k := K) ρ).toRingHom

/-- Example: a representation of the infinite cyclic group is generic if the generator goes to a
matrix of determinant one whose first three entries are algebraically independent. -/
theorem isGenericRepresentation_of_algebraicIndependent {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {a b c d : Ω} (h : AlgebraicIndependent k ![a, b, c])
    (ρ : PresentedGroup (∅ : Set (FreeGroup Unit)) →* SL(2, Ω))
    (hρ : (ρ (PresentedGroup.of ())).1 = !![a, b; c, d]) : IsGenericRepresentation k ρ := by
  have := isDomain_repRing Ω
  exact (isGenericRepresentation_iff_injective ρ).2 (injective_of_algebraicIndependent h ρ hρ)

/-- Example: the infinite cyclic group has a representation in `SL₂(ℂ)` that is generic over the
rational numbers. -/
theorem exists_isGenericRepresentation_complex :
    ∃ ρ : PresentedGroup (∅ : Set (FreeGroup Unit)) →* SL(2, ℂ), IsGenericRepresentation ℚ ρ := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have h1 : Cardinal.mk ℂ = Cardinal.mk ι :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' v hv
      Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have h2 : Infinite ι := by
    rw [Cardinal.infinite_iff, ← h1, Cardinal.mk_complex]
    exact Cardinal.aleph0_le_continuum
  have h3 : AlgebraicIndependent ℚ fun i : Fin 3 => v (Infinite.natEmbedding ι i) :=
    hv.1.comp _ ((Infinite.natEmbedding ι).injective.comp Fin.val_injective)
  obtain ⟨ρ, a, b, c, d, h4, hρ⟩ := exists_algebraicIndependent h3
  exact ⟨ρ, isGenericRepresentation_of_algebraicIndependent h4 ρ hρ⟩

/-- Non-example: the trivial representation of the infinite cyclic group is not generic, since its
off-diagonal entries vanish and those of a unipotent representation do not. -/
theorem not_isGenericRepresentation_one :
    ¬ IsGenericRepresentation ℚ (1 : PresentedGroup (∅ : Set (FreeGroup Unit)) →* SL(2, ℂ)) := by
  intro h
  have := isDomain_repRing ℂ
  have h1 := (isGenericRepresentation_iff_injective _).1 h
  have h2 := congrFun₂ (RepRing.map_liftHom_univMatrix (k := ℚ)
    (1 : PresentedGroup (∅ : Set (FreeGroup Unit)) →* SL(2, ℂ)) (PresentedGroup.of ())) 0 1
  let u : SL(2, ℚ) := ⟨!![1, 1; 0, 1], by simp⟩
  have h3 := congrFun₂ (RepRing.map_liftHom_univMatrix (k := ℚ)
    (PresentedGroup.toGroup (rels := ∅) (f := fun _ : Unit => u) (by simp))
      (PresentedGroup.of ())) 0 1
  rw [Matrix.map_apply] at h2 h3
  rw [h1 (h2.trans (map_zero _).symm), map_zero, PresentedGroup.toGroup.of] at h3
  exact zero_ne_one h3

end Cyclic

end Published3.GenericPoint.Sanity
