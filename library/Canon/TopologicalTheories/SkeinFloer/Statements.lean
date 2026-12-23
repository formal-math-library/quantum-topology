/-
Skein modules and framed sheaf-theoretic SL₂(ℂ) Floer cohomology: statements.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.CharacterVariety.CharRing
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology.FramedSheaf
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Knot.Torus
import Canon.Knot.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Skein.Module
import Canon.Skein.Tame
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Skein modules and Abouzaid–Manolescu cohomology: statements

The conjecture of Gunningham, Jordan and Safronov, the degree zero part of `HP_#` of homology
spheres with finite reduced character scheme, and the cases of the conjecture settled by
Detcherry, Kalfagianni and Sikora.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace FarTopology.SkeinFloer

universe u

/-- **The conjecture of Gunningham, Jordan and Safronov.**  For a closed connected oriented
three-manifold `M`, the Kauffman bracket skein module over `ℚ(A)` and the degree zero part of
`HP_#(M)` are finite dimensional of the same dimension; every graded part of `HP_#(M)` is finite
dimensional.

First proved or stated (we believe): Gunningham, Jordan, Safronov (2019), The finiteness conjecture for skein modules [suggested]; Gunningham, Safronov (2023), Deformation quantization and perverse sheaves [stated as a conjecture].
See more: detcherry-kalfagianni-sikora-small-manifolds p.40
Catalogue: qt-thm-w-gunninghamjordansafronov-conjecture-skein-module -/
theorem skeinModule_rank_eq_framedFloerRank {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M) :
    (∀ i : ℤ, ∃ N : ℕ, HasFramedFloerRank ℂ M i N) ∧
      ∃ N : ℕ, HasFramedFloerRank ℂ M 0 N ∧
        Module.rank (RatFunc ℚ)
            (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
          (N : Cardinal) :=
  sorry

/-- **Degree zero counts characters** (Detcherry–Kalfagianni–Sikora, Proposition 10.1).  Let `M`
be a closed oriented three-manifold with the integral homology of the three-sphere whose
`SL₂(ℂ)`-character scheme is finite and reduced.  Over every field of characteristic zero the
degree zero part of `HP_#(M)` has as dimension the number of characters.

First proved or stated (we believe): Abouzaid, Manolescu (2020), A sheaf-theoretic model for SL(2,C) Floer homology (local computations); Detcherry, Kalfagianni, Sikora (2023), Kauffman bracket skein modules of small 3-manifolds (character count).
See more: detcherry-kalfagianni-sikora-small-manifolds p.40
Catalogue: qt-thm-w-degree-zero-framed-abouzaidmanolescu-cohomology -/
theorem framedFloerRank_zero_eq_characterCount (k : Type) [Field k] [CharZero k] {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (_oM : Manifold.Orientation (𝓡 3) M) (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M)
    (x : M) (hfin : Finite (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ))
    (hred : IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup M x))) :
    HasFramedFloerRank k M 0
      (Nat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ)) :=
  sorry

/-- **The conjecture in the cases of Detcherry, Kalfagianni and Sikora** (§10.1).  The degree zero
part of `HP_#(M)` is finite dimensional, and its dimension is that of the skein module of `M` over
`ℚ(A)`, in these cases.
(i) `M` is an integral homology sphere with finite reduced character scheme and tame skein module
over `ℚ[A, A⁻¹]`.  Both dimensions are the number of characters.
(ii) `M` is a filling of the figure-eight knot, off a finite set of slopes which contains no `1/q`.
(iii) `M` is the filling `p/q` of `T(2,2n+1)`, where `p/q` is neither `0` nor `4n+2`, and `4` does
not divide `p` or `p` is prime to `2n+1`.

Convention: tame is the notion the paper defines on p. 2, `Skein.IsTame`: besides splitting into cyclic modules, some odd `N` has no submodule of the form `ℚ[A, A⁻¹]/(φ_{2N})`; without this second clause Theorem 1.1 of the paper, on which (i) rests, would, as we read it, fail for `S² × S¹`.

First proved or stated (we believe): Neithalath (2020), SL(2,C) Floer cohomology for surgeries on some knots (Floer side for fillings); Detcherry, Kalfagianni, Sikora (2023), Kauffman bracket skein modules of small 3-manifolds.
See more: detcherry-kalfagianni-sikora-small-manifolds p.2
See more: detcherry-kalfagianni-sikora-small-manifolds p.40
Catalogue: qt-thm-w-skein-dimension-equals-degree-zero-abouzaidmanol -/
theorem satisfiesGJSConjecture_of_detcherryKalfagianniSikora :
    (∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (oM : Manifold.Orientation (𝓡 3) M),
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M → ∀ x : M,
      Finite (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) →
      IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup M x)) →
      Skein.IsTame (Skein.SkeinModule oM ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) →
      HasFramedFloerRank ℂ M 0
          (Nat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ)) ∧
        Module.rank (RatFunc ℚ)
            (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
          (Nat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) : Cardinal)) ∧
    (∃ F : Set (ℤ × ℤ), F.Finite ∧ (∀ q : ℤ, (1, q) ∉ F ∧ (-1, q) ∉ F) ∧
      ∀ p q : ℤ, IsCoprime p q → (p, q) ∉ F → (-p, -q) ∉ F →
        ∀ (T : Knot.Tube Knot.figureEight.toSphere), T.IsZeroFramed →
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (oM : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM →
            ∃ N : ℕ, HasFramedFloerRank ℂ M 0 N ∧
              Module.rank (RatFunc ℚ)
                  (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
                (N : Cardinal)) ∧
    (∀ n p q : ℤ, IsCoprime p q → p ≠ 0 → p ≠ (4 * n + 2) * q →
      (¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1) →
        ∀ (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h)),
          T.IsZeroFramed →
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (oM : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM →
            ∃ N : ℕ, HasFramedFloerRank ℂ M 0 N ∧
              Module.rank (RatFunc ℚ)
                  (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
                (N : Cardinal)) :=
  sorry

end FarTopology.SkeinFloer
