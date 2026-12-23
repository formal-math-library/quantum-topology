/-
Unicity theorems for representations of the Kauffman bracket skein algebra of a surface at a
root of unity, and the structure results on which they rest.
-/
import Canon.RepresentationTheory.ClassicalShadow
import Canon.RingTheory.AlmostAzumaya
import Canon.RingTheory.PIDegree
import Canon.RingTheory.RankOverCenter
import Canon.Skein.Algebra
import Canon.Skein.ChekhovFock
import Canon.Surface.Basic
import Canon.Surface.IdealTriangulation
import Canon.Surface.PuncturedBordered
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# Unicity for representations of the Kauffman bracket skein algebra

Statements about the skein algebra of a surface of finite type at a complex root of unity `ζ`,
after Frohman, Kania-Bartoszynska and Lê.  The skein algebra of an oriented surface `F` is the
skein module of the thickened surface, `Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ`,
with its stacking product.

A surface of finite type is a space of type `(g, 0, p)` in the sense of `Surface.IsOfType`, a
closed orientable surface of genus `g` with `p` points removed, with a smooth structure and an
orientation.

## Main statements

* `Skein.SkeinAlgebra.isDomain_and_finite_center`: at a root of unity the skein algebra is a
  domain and a finitely generated module over its centre.
* `Skein.SkeinAlgebra.finiteType_complex`: the complex skein algebra is a finitely generated
  algebra.
* `Skein.SkeinAlgebra.unicity`: the unicity theorem for skein algebras, in terms of classical
  shadows, the points of the maximal spectrum of the centre.
* `Skein.SkeinAlgebra.unicity_of_isAffineAlmostAzumaya`: the unicity theorem for affine almost
  Azumaya algebras, and the skein algebra of a triangulated closed punctured surface as such an
  algebra, with its PI-degree.
-/

open scoped Manifold ContDiff

universe u v w

namespace Skein

/-- **Frohman–Kania-Bartoszynska–Lê, *Dimension and trace*, Theorem 3.2.**  Take a surface `F`
of finite type with an orientation, that is a closed orientable surface of genus `g` with `p`
points removed, and a complex root of unity `ζ`.  Then the skein algebra of `F` over `ℂ` at `ζ`
is a domain, and it is finitely generated as a module over its centre.

Catalogue: qt-thm-skein-algebra-is-a-domain-finitely-generated-over-its-center
First proved or stated (we believe): Przytycki, Sikora (2019), Skein algebras of surfaces (domain); Frohman, Kania-Bartoszynska, Lê (2019), Unicity for representations of the Kauffman bracket skein algebra (finite generation over the center). -/
theorem SkeinAlgebra.isDomain_and_finite_center {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) {g p : ℕ} (hF : Surface.IsOfType F g 0 p)
    (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    IsDomain (SkeinModule (thickenedOrientation o) ℂ ζ) ∧
      Module.Finite (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ))
        (SkeinModule (thickenedOrientation o) ℂ ζ) :=
  sorry

/-- **The skein algebra is affine.**  Take a surface `F` of finite type with an orientation, that
is a closed orientable surface of genus `g` with `p` points removed, and a nonzero complex
number `ζ`.  Then the skein algebra of `F` over `ℂ` at `ζ` is affine: it is finitely generated as
an algebra over `ℂ`.

Catalogue: qt-thm-finite-generation-of-the-kauffman-bracket-skein-algebra-2
First proved or stated (we believe): Bullock (1999), A finite set of generators for the Kauffman bracket skein algebra. -/
theorem SkeinAlgebra.finiteType_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) {g p : ℕ} (hF : Surface.IsOfType F g 0 p) (ζ : ℂˣ) :
    Algebra.FiniteType ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) :=
  sorry

/-- **Unicity theorem for skein algebras** (Frohman, Kania-Bartoszynska and Lê, Theorem 2; the
unicity conjecture of Bonahon and Wong).  Take a surface `F` of finite type with an orientation,
a complex root of unity `ζ`, the skein algebra `K` of `F` over `ℂ` at `ζ`, and the maximal
spectrum `Y` of the centre of `K`, the variety of classical shadows.  There are a Zariski open dense
subset `U` of `Y` and numbers `r` and `N` such that: every point of `U` is the classical shadow
of exactly one irreducible representation of `K` up to equivalence; every irreducible
representation with classical shadow in `U` has dimension `N`, and `N ^ 2` is the rank of `K`
over its centre; and every point outside `U` is the classical shadow of at most `r` irreducible
representations up to equivalence, each of dimension at most `N`.

Catalogue: qt-thm-unicity-conjecture-of-bonahon-and-wong
First proved or stated (we believe): Frohman, Kania-Bartoszynska, Lê (2019), Unicity for representations of the Kauffman bracket skein algebra. -/
theorem SkeinAlgebra.unicity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) {g p : ℕ} (hF : Surface.IsOfType F g 0 p) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) :
    ∃ (U : Set (MaximalSpectrum
        (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)))) (r N : ℕ),
      IsOpen U ∧ Dense U ∧
      (∀ y ∈ U, ∃! ρ : MatrixRep.Irrep ℂ (SkeinModule (thickenedOrientation o) ℂ ζ),
        ρ.classicalShadow = y) ∧
      (∀ ρ : MatrixRep.Irrep ℂ (SkeinModule (thickenedOrientation o) ℂ ζ),
        ρ.classicalShadow ∈ U → ρ.dim = N) ∧
      Ring.rankOverCenterB (SkeinModule (thickenedOrientation o) ℂ ζ) = ((N ^ 2 : ℕ) : Cardinal) ∧
      ∀ y ∉ U, (MatrixRep.Irrep.classicalShadow ⁻¹' {y}).encard ≤ r ∧
        ∀ ρ : MatrixRep.Irrep ℂ (SkeinModule (thickenedOrientation o) ℂ ζ),
          ρ.classicalShadow = y → ρ.dim ≤ N :=
  sorry

/-- **Unicity theorem for representations** (Frohman, Kania-Bartoszynska and Lê, as stated by
Korinman, Theorem 1.1).

(1) Let `A` be an affine almost Azumaya algebra over an algebraically closed field `k`, with
centre `Z` and PI-degree `D`, and let `χ` send the class of an irreducible representation of `A`
to the point of the maximal spectrum of `Z` given by its central character.  Then `Z` is a
domain, and `D` is a positive integer whose square is the rank of `A` over `Z`, the dimension of
`A ⊗ Q(Z)` over the field of fractions `Q(Z)`.  Moreover (a) `χ` is onto; (b) no irreducible
representation of `A` has dimension more than `D`; (c) there is a Zariski open dense set `U` of
maximal ideals of `Z` such that two irreducible representations with the same image under `χ`,
lying in `U`, are equivalent and of dimension `D`, and such that every representation of `A` on
which `Z` acts by scalars, through a character whose point lies in `U`, is semisimple.

(2) Let `S` be a closed punctured surface, smooth and oriented, with an ideal triangulation `Δ`,
and let `ξ` be a complex root of unity of order `N > 1`.  Then the skein algebra of `S` with
parameter `ξ`, the Kauffman bracket skein algebra of `S` at `A = ξ⁻²`, is affine almost Azumaya
over `ℂ`; the balanced Chekhov–Fock algebra of `Δ` with parameter `ξ` has irreducible
representations, and the dimension of every one of them is the PI-degree of the skein algebra.

Catalogue: qt-thm-unicity-representations-theorem-frohman-kania-bartoszynska-l

Convention: `S` is the closed surface minus its punctures, without boundary; its stated skein algebra with parameter `ξ` (the source's ω) is the Kauffman bracket skein algebra at `A = ξ⁻²`; the triangulation need not match the orientation, which does not change the dimension of a representation.
First proved or stated (we believe): Frohman, Kania-Bartoszynska, Lê (2019), Unicity for representations of the Kauffman bracket skein algebra [first explicit statement of part 1]; Brown, Goodearl (2002), Lectures on Algebraic Quantum Groups [underlying PI-ring theory]; Frohman, Kania-Bartoszynska, Lê (2021), Dimension and trace of the Kauffman bracket skein algebra [rank over the centre, part 2]. -/
theorem SkeinAlgebra.unicity_of_isAffineAlmostAzumaya :
    (∀ (k : Type u) (A : Type v) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A],
      IsAffineAlmostAzumaya k A →
      (IsDomain (Subalgebra.center k A) ∧ 0 < Ring.piDegreeB A ∧
        Ring.rankOverCenterB A = ((Ring.piDegreeB A ^ 2 : ℕ) : Cardinal)) ∧
      Function.Surjective (MatrixRep.Irrep.classicalShadow (k := k) (R := A)) ∧
      (∀ x : MatrixRep.Irrep k A, x.dim ≤ Ring.piDegreeB A) ∧
      ∃ U : Set (MaximalSpectrum (Subalgebra.center k A)), IsOpen U ∧ Dense U ∧
        (∀ x₁ x₂ : MatrixRep.Irrep k A, x₁.classicalShadow = x₂.classicalShadow →
          x₁.classicalShadow ∈ U → x₁ = x₂ ∧ x₁.dim = Ring.piDegreeB A) ∧
        ∀ (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
          (τ : Subalgebra.center k A →ₐ[k] k),
          (∀ (z : Subalgebra.center k A) (m : M), (z : A) • m = τ z • m) →
          (∃ y ∈ U, y.asIdeal = RingHom.ker (τ : Subalgebra.center k A →+* k)) →
          IsSemisimpleModule A M) ∧
    ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v)
      [Fintype F]
      (E : Type w) (Δ : Surface.IdealTriangulation S F E) (N : ℕ) (ξ : ℂˣ)
      (hS : Surface.IsPuncturedBordered o) (hS' : (𝓡∂ 2).boundary S = ∅) (hN : 1 < N)
      (hξ : orderOf ξ = N),
      IsAffineAlmostAzumaya ℂ (SkeinModule (thickenedOrientation o) ℂ (ξ ^ 2)⁻¹) ∧
      Nonempty (MatrixRep.Irrep ℂ (ChekhovFock.balanced ξ Δ.side)) ∧
      ∀ x : MatrixRep.Irrep ℂ (ChekhovFock.balanced ξ Δ.side),
        x.dim = Ring.piDegreeB (SkeinModule (thickenedOrientation o) ℂ (ξ ^ 2)⁻¹) :=
  sorry

end Skein
