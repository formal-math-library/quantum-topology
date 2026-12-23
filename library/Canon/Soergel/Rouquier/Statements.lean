import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import Canon.Braid.Positive
import Canon.Braid.Torus
import Canon.Braid.BlockCrossing
import Canon.Braid.Closure
import Canon.Soergel.Rouquier
import Canon.Soergel.Homotopy
import Canon.Soergel.Hochschild
import Canon.Soergel.LinkHomology
import Canon.TorusLinkHomology.EliasHogancamp
import Canon.TorusLinkHomology.HogancampMellit
import Canon.TorusLinkHomology.Expansion

/-!
# Triply graded homology of Rouquier complexes: statements

* Rouquier complexes of two words of the same braid are homotopy equivalent, and their triply
  graded homologies have the same dimensions (Rouquier; Khovanov).
* The triply graded homology of the full twist (Elias and Hogancamp).
* The triply graded homology of the torus braids and of the braids `X_{m,n}` (Hogancamp and
  Mellit).
-/

namespace Soergel

open scoped Manifold

/-- **Rouquier; Khovanov, Proposition 1.** If two words in the Artin generators and their inverses
represent the same braid on `n ≥ 1` strands, then their Rouquier complexes over `ℚ` are homotopy
equivalent as complexes of graded bimodules, and in every tridegree the triply graded homologies
of the two complexes have the same dimension over `ℚ`.

Catalogue: qt-lem-hhh-depends-only-on-the-braid
First proved or stated (we believe): Rouquier (2004), Categorification of the braid groups. -/
theorem rouquierEH_homotopyEquivalent_of_mk_eq (n : ℕ) (hn : 1 ≤ n)
    (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (rouquierEH ℚ n w).HomotopyEquivalent (rouquierEH ℚ n w') ∧
      ∀ a j b : ℤ, Module.rank ℚ (HHH (rouquierEH ℚ n w) a j b) =
        Module.rank ℚ (HHH (rouquierEH ℚ n w') a j b) :=
  sorry

/-- **Elias–Hogancamp, Theorems 1.6 and 4.22.** Let `w` be any braid word representing the full
twist `Δ_n²` on `n` strands. The Rouquier complex of `w` over `ℚ`, in the normalisation of Elias
and Hogancamp, is homotopy equivalent to that of any other word of the full twist. Its triply
graded homology is finite-dimensional in every tridegree; its dimension in the tridegree
`Q^i A^j T^k` is the coefficient of that monomial in the expansion of the rational function
`f_{0ⁿ}(q, a, t)` with `q = Q²`, `a = Q⁻²A`, `t = T²Q⁻²` and `(1 - q)⁻¹ = ∑ q^k`; and it vanishes
in every odd homological degree. Moreover the full twist is the torus braid on `n` strands with
`n` twists, the braid whose closure is the `(n, n)` torus link; and this homology is the triply
graded homology with rational coefficients, defined up to a shift of the three gradings, of every
link that is a closure of this torus braid.

Catalogue: qt-thm-elias-hogancamp-triply-graded-homology-of-the-full-twist
First proved or stated (we believe): Rouquier (2004), Categorification of the braid groups [independence of the braid word]; Elias, Hogancamp (2016), On the computation of torus link homology [computation]. -/
theorem finrank_HHH_rouquierEH_fullTwist (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.garside n ^ 2) :
    (∀ w' : List (Fin (n - 1) × Bool),
        Braid.BraidGroup.mk n (FreeGroup.mk w') = Braid.garside n ^ 2 →
        (rouquierEH ℚ n w).HomotopyEquivalent (rouquierEH ℚ n w')) ∧
      (∀ i j k : ℤ, Module.Finite ℚ (HHH (rouquierEH ℚ n w) i j k) ∧
        (Module.finrank ℚ (HHH (rouquierEH ℚ n w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff (EliasHogancamp.family (List.replicate n false)) i j k) ∧
      (∀ i j k : ℤ, Odd k → Subsingleton (HHH (rouquierEH ℚ n w) i j k)) ∧
      Braid.garside n ^ 2 = Braid.torusBraid n n ∧
      ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
        Braid.IsClosure (Braid.torusBraid n n) L → IsLinkHomology ℚ L (HHH (rouquierEH ℚ n w)) :=
  sorry

/-- **Hogancamp–Mellit, Theorem 1.2, for the braid `(σ_1 ⋯ σ_{m-1})ⁿ`.** Let `m ≥ 1` and let `w`
be any braid word representing the torus braid on `m` strands with `n` twists. The triply graded
homology of its Rouquier complex over `ℤ`, in the normalisation of Hogancamp and Mellit and
without any further shift, is in every tridegree a free `ℤ`-module of finite rank, and its rank
in the tridegree `Q^i A^j T^k` is the coefficient of that monomial in the expansion of
`p(0ᵐ, 0ⁿ)` with `q = Q²`, `a = AQ⁻²`, `t = T²Q⁻²` and `(1 - q)⁻¹ = ∑ q^k`. Moreover, for
`n ≥ 1`, `p(0ᵐ, 0ⁿ) = (1 - q)⁻¹ p(10ᵐ⁻¹, 10ⁿ⁻¹)`, where `q` is the image of the variable `X 0`
in the field of rational functions.

Catalogue: qt-cor-hogancamp-mellit-formula-on-the-standard-torus-braid
First proved or stated (we believe): Hogancamp, Mellit (2019), Torus link homology. -/
theorem finrank_HHH_rouquierHM_torusBraid (m n : ℕ) (hm : 1 ≤ m)
    (w : List (Fin (m - 1) × Bool))
    (hw : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n) :
    (∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ m w) i j k) ∧
        Module.Finite ℤ (HHH (rouquierHM ℤ m w) i j k) ∧
        (Module.finrank ℤ (HHH (rouquierHM ℤ m w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff
            (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k) ∧
      (1 ≤ n → HogancampMellit.poly (List.replicate m false) (List.replicate n false) =
        (1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
          (MvPolynomial.X 0))⁻¹ *
          HogancampMellit.poly (true :: List.replicate (m - 1) false)
            (true :: List.replicate (n - 1) false)) :=
  sorry

/-- **Hogancamp–Mellit, Theorem 1.2 and Corollary 1.4** (Theorem 1.6 for the pair `(0ᵐ, 0ⁿ)`).
Let `w` be any braid word representing the braid `X_{m,n}` on `m + n` strands, whose closure is
the torus link `T(m, n)`. The triply graded homology of its Rouquier complex over `ℤ`, in the
normalisation of Hogancamp and Mellit, is in every tridegree a free `ℤ`-module of finite rank; its
rank in the tridegree `Q^i A^j T^k` is the coefficient of that monomial in the expansion of
`p(0ᵐ, 0ⁿ)` with `q = Q²`, `a = AQ⁻²`, `t = T²Q⁻²` and `(1 - q)⁻¹ = ∑ q^k`; it vanishes in every
odd homological degree; for `m, n ≥ 1`, `p(0ᵐ, 0ⁿ) = (1 - q)⁻¹ p(10ᵐ⁻¹, 10ⁿ⁻¹)`, where `q` is the
image of the variable `X 0` in the field of rational functions; and this homology is the triply
graded homology with integer coefficients, defined up to a shift of the three gradings, of every
link that is a closure of the braid `X_{m,n}`.

Catalogue: qt-thm-hogancamp-mellit-triply-graded-homology-of-torus-links
First proved or stated (we believe): Hogancamp, Mellit (2019), Torus link homology. -/
theorem finrank_HHH_rouquierHM_blockCrossing (m n : ℕ) (w : List (Fin (m + n - 1) × Bool))
    (hw : Braid.BraidGroup.mk (m + n) (FreeGroup.mk w) = Braid.blockCrossing m n) :
    (∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) ∧
        Module.Finite ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) ∧
        (Module.finrank ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff
            (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k) ∧
      (∀ i j k : ℤ, Odd k → Subsingleton (HHH (rouquierHM ℤ (m + n) w) i j k)) ∧
      (1 ≤ m → 1 ≤ n → HogancampMellit.poly (List.replicate m false) (List.replicate n false) =
        (1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
          (MvPolynomial.X 0))⁻¹ *
          HogancampMellit.poly (true :: List.replicate (m - 1) false)
            (true :: List.replicate (n - 1) false)) ∧
      ∀ (c : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
        Braid.IsClosure (Braid.blockCrossing m n) L →
          IsLinkHomology ℤ L (HHH (rouquierHM ℤ (m + n) w)) :=
  sorry

end Soergel
