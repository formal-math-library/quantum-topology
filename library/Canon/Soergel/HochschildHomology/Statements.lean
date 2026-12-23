import Canon.Soergel.HochschildHomology
import Canon.Soergel.Rouquier
import Canon.Braid.Closure
import Canon.FurtherTheorems.TriplyGraded

/-!
# Link invariance of triply graded homology

Statement of Khovanov's theorem that the triply graded homology of a braid word, computed from
the Hochschild homology of its Rouquier complex, is an invariant of the closure of the braid up
to a shift of the three gradings.
-/

namespace Soergel

open scoped Manifold

/-- **Link invariance of triply graded homology.**  Let `w` be a braid word on `n` strands and
`w'` a braid word on `n'` strands, and let `L` and `L'` be closures of the braids of `w` and
`w'`, oriented links in `ℝ³`.  If `L` and `L'` are equivalent as oriented links, then the triply
graded homology of the Rouquier complex of `w` over `ℚ` is the triply graded homology of the
Rouquier complex of `w'` with its three gradings shifted: there are integers `a`, `b`, `c`
such that, for all `i`, `p`, `k`, the part of Hochschild degree `i`, polynomial degree `p` and
cohomological degree `k` of the first is isomorphic to the part of degrees
`(i + a, p + b, k + c)` of the second.

This holds for the complexes of bimodules over the polynomial ring in `x₁, …, xₙ`, and also for
those over its subring of polynomials in the differences `x₁ - x₂, …, xₙ₋₁ - xₙ`.  Khovanov's
paper takes the second ring, which gives the reduced theory: for the unknot it is `ℚ` in one
tridegree, and over the first ring it is `ℚ[x]` tensored with an exterior algebra on one
generator.

Catalogue: qt-thm-newst-077
Convention: the first complex is in the normalisation of Elias and Hogancamp, the second in Khovanov's; another normalisation changes the shifts only, and the exchange of generators and inverses, by which the two differ, replaces the closures by their mirror images.
First proved or stated (we believe): Khovanov, Rozansky (2005), Matrix factorizations and link homology II; Khovanov (2005), Triply-graded link homology and Hochschild homology of Soergel bimodules. -/
theorem exists_shift_tripleHomology_rouquierEH_linearEquiv {n n' m : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L') (h : L.Equivalent L') :
    (∃ a b c : ℤ, ∀ i p k : ℤ,
      Nonempty (tripleHomology (rouquierEH ℚ n w) i p k ≃ₗ[ℚ]
        tripleHomology (rouquierEH ℚ n' w') (i + a) (p + b) (k + c))) ∧
    ∃ a b c : ℤ, ∀ i p k : ℤ,
      Nonempty (tripleHomology (FurtherTheorems.TriplyGraded.rouquierComplex n w) i p k ≃ₗ[ℚ]
        tripleHomology (FurtherTheorems.TriplyGraded.rouquierComplex n' w')
          (i + a) (p + b) (k + c)) := sorry

end Soergel
