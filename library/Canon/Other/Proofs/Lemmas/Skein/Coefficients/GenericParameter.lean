import Canon.Other.Proofs.Lemmas.Skein.Coefficients.Kernel
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The generic skein algebra and its specialisations

Over `ℂ[T, T⁻¹]` with parameter `T` the skein algebra specialises at every non-zero complex
number `a`; the kernel of the specialisation is the multiples of `T - a`. When the generic
algebra is free, every non-zero element is a power of `T - a` times an element that survives at
`a`.
-/

noncomputable section

open scoped Manifold ContDiff Pointwise LaurentPolynomial

namespace Canon.SkeinAlgebra

open LaurentPolynomial

/-- The generic parameter `T` of `ℂ[T, T⁻¹]`. -/
def genericParameter : ℂ[T;T⁻¹]ˣ := (isUnit_T 1).unit

/-- A specialisation sends the generic parameter to the number where it is evaluated. -/
lemma map_eval₂_genericParameter {S : Type*} [CommRing S] (g : ℂ →+* S) (a : Sˣ) :
    Units.map (LaurentPolynomial.eval₂ g a : ℂ[T;T⁻¹] →* S) genericParameter = a := by
  ext
  simp [genericParameter]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- The specialisation of the generic skein algebra at a parameter of a complex algebra. -/
def specialize {S : Type*} [CommRing S] (g : ℂ →+* S) (a : Sˣ) :
    SkeinAlgebra o ℂ[T;T⁻¹] genericParameter →ₛₗ[LaurentPolynomial.eval₂ g a]
      SkeinAlgebra o S a :=
  coeffMap _ (map_eval₂_genericParameter g a)

@[simp] lemma specialize_mk {S : Type*} [CommRing S] (g : ℂ →+* S) (a : Sˣ)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    specialize g a (mk o ℂ[T;T⁻¹] genericParameter L) = mk o S a L :=
  coeffMap_mk ..

/-- Evaluation of complex Laurent polynomials at `a` is onto. -/
lemma eval₂_surjective (a : ℂˣ) :
    Function.Surjective (LaurentPolynomial.eval₂ (RingHom.id ℂ) a) :=
  fun z => ⟨C z, (LaurentPolynomial.eval₂_C _ _ z).trans rfl⟩

/-- The Laurent polynomials that vanish at `a` are the multiples of `T - a`. -/
lemma dvd_of_eval₂_eq_zero {p : ℂ[T;T⁻¹]} (a : ℂˣ)
    (hp : LaurentPolynomial.eval₂ (RingHom.id ℂ) a p = 0) : (T 1 - C (a : ℂ)) ∣ p := by
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hq0 : q.eval (a : ℂ) = 0 := by
    have : LaurentPolynomial.eval₂ (RingHom.id ℂ) a (Polynomial.toLaurent q) = 0 := by
      rw [hq, map_mul, hp, zero_mul]
    rw [LaurentPolynomial.eval₂_toLaurent] at this
    exact this
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 (show q.IsRoot (a : ℂ) from hq0)
  refine ⟨Polynomial.toLaurent r * T (-(n : ℤ)), ?_⟩
  rw [← mul_assoc, show (T 1 - C (a : ℂ)) * Polynomial.toLaurent r =
    Polynomial.toLaurent q by
      rw [hr, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C],
    hq, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]

/-- An element of the generic skein algebra that vanishes at `a` is a multiple of `T - a`. -/
theorem exists_eq_smul_of_specialize_eq_zero (a : ℂˣ)
    {x : SkeinAlgebra o ℂ[T;T⁻¹] genericParameter}
    (hx : specialize (RingHom.id ℂ) a x = 0) : ∃ y, x = (T 1 - C (a : ℂ)) • y := by
  have h := mem_ker_smul_top_of_coeffMap_eq_zero _ (map_eval₂_genericParameter _ a)
    (eval₂_surjective a) hx
  refine Submodule.smul_induction_on h (fun r hr y _ => ?_) (fun u v ⟨y, hy⟩ ⟨z, hz⟩ => ?_)
  · obtain ⟨c, rfl⟩ := dvd_of_eval₂_eq_zero a (RingHom.mem_ker.1 hr)
    exact ⟨c • y, mul_smul _ _ _⟩
  · exact ⟨y + z, by rw [hy, hz, smul_add]⟩

/-- In a free generic skein algebra a non-zero element is a power of `T - a` times an element
that does not vanish at `a`. -/
theorem exists_eq_pow_smul_specialize_ne_zero
    [Module.Free ℂ[T;T⁻¹] (SkeinAlgebra o ℂ[T;T⁻¹] genericParameter)] (a : ℂˣ)
    {x : SkeinAlgebra o ℂ[T;T⁻¹] genericParameter} (hx : x ≠ 0) :
    ∃ (j : ℕ) (y : SkeinAlgebra o ℂ[T;T⁻¹] genericParameter),
      x = (T 1 - C (a : ℂ)) ^ j • y ∧ specialize (RingHom.id ℂ) a y ≠ 0 := by
  let d : ℂ[T;T⁻¹] := T 1 - C (a : ℂ)
  let b := Module.Free.chooseBasis ℂ[T;T⁻¹] (SkeinAlgebra o ℂ[T;T⁻¹] genericParameter)
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (b.repr.injective (Finsupp.ext fun i => by simp [h]))
  have hu : ¬ IsUnit d := fun h => by
    have := h.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) a)
    simp [d] at this
  have hbound : ∃ j, ¬ ∃ y, x = d ^ j • y := by
    have : IsNoetherianRing ℂ[T;T⁻¹] :=
      IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℂ)) _
        inferInstance
    obtain ⟨j, hj⟩ := FiniteMultiplicity.of_not_isUnit hu hi
    exact ⟨j + 1, fun ⟨y, hy⟩ => hj ⟨b.repr y i, by rw [hy, map_smul]; rfl⟩⟩
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hbound = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    exact Nat.find_spec hbound ⟨x, by rw [h, pow_zero, one_smul]⟩
  obtain ⟨y, hy⟩ := not_not.1 (Nat.find_min hbound (by omega : k < Nat.find hbound))
  refine ⟨k, y, hy, fun h => ?_⟩
  obtain ⟨z, rfl⟩ := exists_eq_smul_of_specialize_eq_zero a h
  exact Nat.find_spec hbound ⟨z, by rw [hk, pow_succ, mul_smul]; exact hy⟩

end Canon.SkeinAlgebra

end
