import Canon.Published3.Algebra.PointSpecialization
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Tests for specializations of points

A specialization of points is one of their ideals in the Zariski topology (`isSpecialization_iff`),
and is the same as a homomorphism of the coordinate rings (`isSpecialization_iff_exists_algHom`).
Every point is a specialization of a generic one, a point with coordinates in the ground field has
no specialization but itself, and the specializations of an algebraic number are its conjugates.
-/

namespace Published3.IsSpecializationSanity

open MvPolynomial

variable {k : Type*} [Field k] {σ K : Type*} [Field K] [Algebra k K] {x y z : σ → K}

/-- Specialization is reflexive and transitive. -/
theorem isSpecialization_refl_trans : IsSpecialization k x x ∧
    (IsSpecialization k x y → IsSpecialization k y z → IsSpecialization k x z) :=
  ⟨fun _ h => h, fun h h' f hf => h' f (h f hf)⟩

/-- The point `y` is a specialization of `x` if and only if the prime ideal of the polynomials that
vanish at `x` specializes to that of `y` in the Zariski topology. -/
theorem isSpecialization_iff : IsSpecialization k x y ↔
    (⟨RingHom.ker (aeval (R := k) x), RingHom.ker_isPrime _⟩ : PrimeSpectrum (MvPolynomial σ k)) ⤳
      ⟨RingHom.ker (aeval (R := k) y), RingHom.ker_isPrime _⟩ :=
  Iff.trans ⟨fun h _ hf => h _ hf, fun h _ hf => h hf⟩ (PrimeSpectrum.le_iff_specializes _ _)

/-- The point `y` is a specialization of `x` if and only if some homomorphism of algebras on the
ring `k[x]` takes the coordinates of `x` to those of `y`. -/
theorem isSpecialization_iff_exists_algHom : IsSpecialization k x y ↔
    ∃ φ : (aeval (R := k) x).range →ₐ[k] K, ∀ i, φ ⟨x i, X i, aeval_X x i⟩ = y i := by
  constructor
  · intro h
    have hs := (aeval (R := k) x).rangeRestrict_surjective
    have hk : RingHom.ker (aeval (R := k) x).rangeRestrict.toRingHom ≤
        RingHom.ker (aeval (R := k) y).toRingHom := fun f hf => h f (congrArg Subtype.val hf)
    refine ⟨AlgHom.liftOfSurjective _ hs _ hk, fun i => ?_⟩
    exact (congrArg _ (Subtype.ext (aeval_X x i).symm)).trans
      ((AlgHom.liftOfSurjective_apply _ hs _ hk (X i)).trans (aeval_X y i))
  · rintro ⟨φ, hφ⟩ f hf
    have h : φ.comp (aeval (R := k) x).rangeRestrict = aeval y := algHom_ext fun i => by
      rw [aeval_X, ← hφ i]
      exact congrArg φ (Subtype.ext (aeval_X x i))
    rw [← h]
    exact (congrArg φ (Subtype.ext hf)).trans φ.map_zero

/-- Example: every point is a specialization of a point with algebraically independent
coordinates. -/
theorem isSpecialization_of_algebraicIndependent (hx : AlgebraicIndependent k x) :
    IsSpecialization k x y := fun f hf => by
  rw [(injective_iff_map_eq_zero _).1 hx f hf, map_zero]

/-- A point with coordinates in the ground field is the only specialization of itself. -/
theorem isSpecialization_algebraMap_iff {a : σ → k} :
    IsSpecialization k (fun i => algebraMap k K (a i)) y ↔ y = fun i => algebraMap k K (a i) := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ fun _ h => h⟩
  have := h (X i - C (a i)) (by simp)
  simpa [sub_eq_zero] using this

/-- The specializations of an algebraic number are its conjugates.  Every number is a specialization
of a transcendental one, for which `minpoly` is zero. -/
theorem isSpecialization_iff_aeval_minpoly {a b : K} :
    IsSpecialization k (fun _ : Unit => a) (fun _ => b) ↔ Polynomial.aeval b (minpoly k a) = 0 := by
  have key : ∀ (c : K) (f : MvPolynomial Unit k),
      aeval (fun _ => c) f = Polynomial.aeval c (uniqueAlgEquiv k Unit f) := fun c f =>
    (eval₂_uniqueAlgEquiv (φ := algebraMap k K) (a := fun _ => c)).symm
  constructor
  · intro h
    have := h ((uniqueAlgEquiv k Unit).symm (minpoly k a)) (by
      rw [key, AlgEquiv.apply_symm_apply, minpoly.aeval])
    rwa [key, AlgEquiv.apply_symm_apply] at this
  · intro h f hf
    rw [key] at hf ⊢
    obtain ⟨g, hg⟩ := minpoly.dvd k a hf
    rw [hg, map_mul, h, zero_mul]

end Published3.IsSpecializationSanity
