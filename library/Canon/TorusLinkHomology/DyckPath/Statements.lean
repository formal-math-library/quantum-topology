/-
Statement of Mellit's formula for the triply graded homology of torus knots as a sum over
rational Dyck paths.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs
import Canon.Braid.Basic
import Canon.Soergel.MellitHomology
import Canon.Soergel.Rouquier
import Canon.TorusLinkHomology.DyckPath
import Canon.TorusLinkHomology.Expansion

namespace Soergel

/-- **Mellit, Theorem 3.1.**  Let `m` and `n` be coprime positive integers and let `w` be a word
in the Artin generators and their inverses that represents the braid `(σ_{n-1} ⋯ σ_1) ^ m` on `n`
strands, the composite of `m` rotations.  Every graded piece of the triply graded homology, in
Mellit's normalisation, of the Rouquier complex of `w`, in which the crossing `σ_i` has the
complex `B_i(-1) → R`, has finite dimension, and its dimension in degree `(i, j, k)` is the
coefficient of `Q ^ i * A ^ j * T ^ k` in
`1 / (1 - q) * ∑ π, q ^ area π * t ^ (h₊ π - χ) * ∏ v, (1 + a * t ^ (-k v))`,
where `χ = (m - 1) (n - 1) / 2`, `π` runs over the `(m, n)`-Dyck paths and `v` over the set
`v*(π)` of the outer vertices of `π` other than the one farthest from the diagonal.

Moreover the number `k(v)` of a vertex `v` in `v*(π)`, which counts vertical steps, is also the
number of horizontal steps of `π` that the line through `v` parallel to the diagonal crosses at
an interior point: the steps `(1, 0)` for which the value of `m * y - n * x` at `v` lies strictly
between its values at the end and at the start of the step.

Mellit writes `t`, `q`, `-a` for the variables `q`, `t`, `a` used here.  Multiplying the series
of the braid by the monomial `(a q^{1/2} t^{-1/2}) ^ ((m - 1) (n - 1) / 2)` in his variables gives
his invariant `P_{m,n}` of the torus knot.

Catalogue: qt-thm-mellit-dyck-path-formula-for-torus-knot-homology
First proved or stated (we believe): Mellit (2017), Homology of torus knots.
See more: mellit-homology-of-torus-knots p.8
Convention: q, t, a are the variables of Hogancamp and Mellit, the polynomial variables 0, 1, 2, and are Mellit's t, q, −a. -/
theorem finrank_mellitHHH_rotation_pow (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : Nat.Coprime m n) (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) =
      ((List.finRange (n - 1)).reverse.map Braid.BraidGroup.σ).prod ^ m)
    (i j k : ℤ) :
    (Module.Finite ℚ (mellitHHH (rouquierHM ℚ n w) i j k) ∧
      (Module.finrank ℚ (mellitHHH (rouquierHM ℚ n w) i j k) : ℚ) =
        HogancampMellit.expansionCoeff
          ((1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                (MvPolynomial.X 0))⁻¹ *
            ∑ π ∈ RationalDyck.dyckPaths m n,
              algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                  (MvPolynomial.X 0) ^ RationalDyck.area m n π *
                algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                  (MvPolynomial.X 1) ^
                    ((RationalDyck.hPlus m n π : ℤ) - (((m - 1) * (n - 1) / 2 : ℕ) : ℤ)) *
                ∏ v ∈ RationalDyck.vStar m n π,
                  (1 + algebraMap (MvPolynomial (Fin 3) ℚ)
                        (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 2) *
                      algebraMap (MvPolynomial (Fin 3) ℚ)
                        (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 1) ^
                          (-(RationalDyck.kLine m n π v : ℤ))))
          i j k) ∧
      ∀ π ∈ RationalDyck.dyckPaths m n, ∀ v ∈ RationalDyck.vStar m n π,
        RationalDyck.kLine m n π v =
          ((Finset.range π.length).filter fun s =>
            π[s]? = some (1, 0) ∧
              (m : ℤ) * ((π.take (s + 1)).sum.2 : ℤ) - (n : ℤ) * ((π.take (s + 1)).sum.1 : ℤ) <
                  (m : ℤ) * (v.2 : ℤ) - (n : ℤ) * (v.1 : ℤ) ∧
                (m : ℤ) * (v.2 : ℤ) - (n : ℤ) * (v.1 : ℤ) <
                  (m : ℤ) * ((π.take s).sum.2 : ℤ) - (n : ℤ) * ((π.take s).sum.1 : ℤ)).card :=
  sorry

end Soergel
