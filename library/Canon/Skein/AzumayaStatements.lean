import Canon.Skein.Azumaya
import Canon.Skein.PITheory
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.Set.Card

open scoped TensorProduct

namespace Canon.Skein

universe u

/-- [FKL unicity p. 8, prose, eq. (2.8); INPUT, cited from [31, Proposition 13.7.9]] If `R` is an
Azumaya algebra, then `I ↦ I ∩ Z(R)` and `H ↦ HR` give mutually inverse bijections between the
two-sided ideals of `R` and the ideals of `Z(R)`. `I ∩ Z(R)` is read off as
`Ideal.comap (algebraMap (Subring.center R) R) I.asIdeal`, the pullback of `I` along the inclusion
`Z(R) ↪ R` (which identifies with `I ∩ Z(R)` since that inclusion is injective); `HR` is
`centralIdealExtension H`. -/
theorem centralIdealExtension_comap_eq_and_comap_centralIdealExtension_eq_of_isAzumayaAlgebra
    {R : Type u} [Ring R] (hR : IsAzumayaAlgebra R) :
    (∀ I : TwoSidedIdeal R,
        centralIdealExtension (Ideal.comap (algebraMap (Subring.center R) R) I.asIdeal)
          = I.asIdeal) ∧
    (∀ m : Ideal (Subring.center R),
        Ideal.comap (algebraMap (Subring.center R) R) (centralIdealExtension m) = m) := sorry

/-- [FKL unicity p. 8, prose; INPUT, cited from [31, Proposition 13.7.9]] If `R` is an Azumaya
algebra and `m ⊆ Z(R)` is a maximal ideal, then `R/mR` is a central simple algebra with centre
`Z(R)/m`. -/
theorem isCentralSimpleAlgebra_quotient_centralIdealExtension_of_isAzumayaAlgebra
    {R : Type u} [Ring R] (hR : IsAzumayaAlgebra R)
    (m : Ideal (Subring.center R)) (hm : m.IsMaximal) :
    letI := hm
    letI := centralQuotientAlgebra m
    letI := Ideal.Quotient.field m
    IsCentralSimpleAlgebra (Subring.center R ⧸ m) (R ⧸ centralIdealExtension m) := sorry

/-- [FKL unicity Theorem 2.5; INPUT, cited from [31, Theorem 13.7.14], the Artin-Procesi theorem]
Let `R` be a prime ring. Then `R` is an Azumaya algebra of rank `n²` if and only if `g_n(R)R = R`,
where `g_n` is the `n`-th Razmyslov polynomial: `g_n(R)R` is the two-sided ideal of `R` generated
by the set of values of `g_n` on all substitutions of elements of `R`. -/
theorem isAzumayaOfRankN2_iff_span_range_polyEval_razmyslovPolynomial_eq_top_of_isPrimeRing
    {R : Type u} [Ring R] (hR : IsPrimeRing R) (n : ℕ)
    {g : NCPoly (2 * n ^ 2 + 2)} (hg : IsRazmyslovPolynomial n g) :
    IsAzumayaOfRankN2 (R := R) n ↔
      TwoSidedIdeal.span (Set.range (fun r : Fin (2 * n ^ 2 + 2) → R => polyEval g r)) = ⊤ := sorry

/-- [FKL unicity Theorem 2.6] If `R` is a prime ring that is finitely generated as a module
over its centre `Z(R)`, then `R` is almost Azumaya. -/
theorem isAlmostAzumaya_of_isPrimeRing_of_finite_center
    {R : Type u} [Ring R] (hR : IsPrimeRing R) [Module.Finite (Subring.center R) R] :
    IsAlmostAzumaya R := sorry

/-- [FKL unicity Proposition 2.4] Suppose `R` is an Azumaya algebra of rank `n²` and `Z(R)` is an
affine `k`-algebra, `k` algebraically closed. Then (i) the central character map `χ`, defined on
`Irrep k R`, is a bijection; (ii) every irreducible representation of `R` over `k` has
dimension `n`. The map `χ` is exhibited as a function `f` on `Irrep k R` agreeing with
`KRepresentation.centralCharacter` on representatives, since `centralCharacter` itself is only
defined representation-by-representation. -/
theorem bijective_centralCharacter_and_dim_eq_of_isAzumayaOfRankN2_isAffineAlgebra_center
    {k R : Type u} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    [Algebra k (Subring.center R)] [IsScalarTower k (Subring.center R) R]
    {n : ℕ} (hR : IsAzumayaOfRankN2 (R := R) n) (hZ : IsAffineAlgebra k (Subring.center R)) :
    (∃ f : Irrep k R → (Subring.center R →ₐ[k] k), Function.Bijective f ∧
      ∀ (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible) (z : Subring.center R),
        f (Quot.mk _ ⟨ρ, hρ⟩) z = KRepresentation.centralCharacter ρ hρ z) ∧
    (∀ ρ : KRepresentation k R, ρ.IsIrreducible → ρ.dim = n) := sorry

/-- [FKL unicity Theorem 2.7, p. 9] Let `k` be algebraically closed and `R` a prime affine
`k`-algebra, generated as a module over its centre `Z(R)` by a finite set of `r` elements. The
theorem gives: (i) a bound by `r` on the number of pairwise non-equivalent irreducible
representations of `R` over `k` with a given central character, and every irreducible
representation of `R` over `k` has dimension `≤ N`, where `N` is the PI degree of `R` (read off,
via Theorem 2.3(a), as the PI degree of the central localisation `S⁻¹R`, `S = Z(R) \ {0}`);
(ii) a relation between `N` and the rank of `R` over `Z(R)`; (iii) a set `V_c` of
`Hom_{k-Alg}(Z(R), k)`, for some `0 ≠ c ∈ Z(R)`, such that every `τ ∈ V_c` is the central
character of a unique irreducible representation `ρ_τ` of `R` over `k`, and all such `ρ_τ`
have dimension `N`.

(No topology on `Hom_{k-Alg}(Z(R), k)` is available in the imported vocabulary: only the
basic-open sets `V_c = algHomBasicOpen c` themselves are recorded, not a `TopologicalSpace`
instance making them open, nor the density of a nonempty such set; so clause (iii) below asserts
membership in `algHomBasicOpen c` for a nonzero `c` without separately asserting that this set
is open and dense.) -/
theorem exists_fiber_bounds_piDegree_denseOpen_of_isPrimeRing_isAffineAlgebra
    {k R : Type u} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    [Algebra k (Subring.center R)] [IsScalarTower k (Subring.center R) R]
    [IsDomain (Subring.center R)]
    (hR : IsPrimeRing R) (hRk : IsAffineAlgebra k R)
    (r : ℕ) (hr : ∃ s : Finset R, s.card = r ∧
      Submodule.span (Subring.center R) (s : Set R) = ⊤) :
    letI S := nonZeroDivisors (Subring.center R)
    letI : Ring (centralLocalization S) := by unfold centralLocalization; infer_instance
    letI : Algebra (FractionRing (Subring.center R)) (centralLocalization S) := by
      unfold centralLocalization; infer_instance
    ∃ f : Irrep k R → (Subring.center R →ₐ[k] k),
      (∀ (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible) (z : Subring.center R),
        f (Quot.mk _ ⟨ρ, hρ⟩) z = KRepresentation.centralCharacter ρ hρ z) ∧
      (∀ τ : Subring.center R →ₐ[k] k,
        (f ⁻¹' {τ}).Finite ∧ 1 ≤ (f ⁻¹' {τ}).ncard ∧ (f ⁻¹' {τ}).ncard ≤ r) ∧
      ∃ N : ℕ,
        IsPIDegree (FractionRing (Subring.center R)) (centralLocalization S) N ∧
        N ^ 2 = rankOverCenter R ∧
        (∀ ρ : KRepresentation k R, ρ.IsIrreducible → ρ.dim ≤ N) ∧
        ∃ c : Subring.center R, c ≠ 0 ∧ ∀ τ ∈ algHomBasicOpen c,
          (∃! x : Irrep k R, f x = τ) ∧
          ∀ (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible), f (Quot.mk _ ⟨ρ, hρ⟩) = τ →
            ρ.dim = N := sorry

/-- [FKL unicity Theorem 1, §1] Let `k` be an algebraically closed field and `R` a prime affine
`k`-algebra that is generated as a module over its centre `Z(R)` by a finite set of `r` elements.
Then: (a) the central character map `χ : Irrep(R) → Hom_{k-Alg}(Z(R), k)` is surjective. (b)
There is a dense open subset `V` of `Hom_{k-Alg}(Z(R), k)` such that every `τ ∈ V` is the
central character of a unique irreducible representation `ρ_τ`, and all such `ρ_τ` have the
same dimension `N`, which is related to the rank of `R` over `Z(R)`. If `τ ∉ V`, then `τ` is
the central character of at most `r` pairwise non-equivalent irreducible representations, each
of dimension `≤ N`.

(As on `Canon.Skein.exists_fiber_bounds_piDegree_denseOpen_of_isPrimeRing_isAffineAlgebra`, no
topology on `Hom_{k-Alg}(Z(R), k)` is available in the imported vocabulary, so `V` is exhibited
below as `algHomBasicOpen c` for some nonzero `c`, without separately asserting that this set is
open and dense.) -/
theorem surjective_centralCharacter_exists_denseOpen_unique_of_isPrimeRing_isAffineAlgebra
    {k R : Type u} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    [Algebra k (Subring.center R)] [IsScalarTower k (Subring.center R) R]
    [IsDomain (Subring.center R)]
    (hR : IsPrimeRing R) (hRk : IsAffineAlgebra k R)
    (r : ℕ) (hr : ∃ s : Finset R, s.card = r ∧
      Submodule.span (Subring.center R) (s : Set R) = ⊤) :
    ∃ f : Irrep k R → (Subring.center R →ₐ[k] k),
      (∀ (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible) (z : Subring.center R),
        f (Quot.mk _ ⟨ρ, hρ⟩) z = KRepresentation.centralCharacter ρ hρ z) ∧
      Function.Surjective f ∧
      ∃ N : ℕ, N ^ 2 = rankOverCenter R ∧
        ∃ c : Subring.center R, c ≠ 0 ∧
          (∀ τ ∈ algHomBasicOpen c,
            (∃! x : Irrep k R, f x = τ) ∧
            ∀ (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible), f (Quot.mk _ ⟨ρ, hρ⟩) = τ →
              ρ.dim = N) ∧
          (∀ τ : Subring.center R →ₐ[k] k, τ ∉ algHomBasicOpen c →
            (f ⁻¹' {τ}).Finite ∧ (f ⁻¹' {τ}).ncard ≤ r ∧
            ∀ (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible), f (Quot.mk _ ⟨ρ, hρ⟩) = τ →
              ρ.dim ≤ N) := sorry

end Canon.Skein
