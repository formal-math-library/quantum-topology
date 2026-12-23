/-
The Gauss sum invariant of Murakami, Ohtsuki and Okada: statements.
-/
import Canon.Bordism.Basic
import Canon.Kirby.Moves
import Canon.Kirby.Surgery
import Canon.Knot.LinkingNumber
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.LinkingPairing
import Canon.Manifold3.RationalHomologySphere
import Canon.QuantumInvariant.MOO
import Canon.ReshetikhinTuraev.ColourSum
import Canon.TensorCat.Invertible

/-!
# The invariant of Murakami, Ohtsuki and Okada

For a framed link `L` in the 3-sphere with linking matrix `A`, the normalised Gauss sum
`MurakamiOhtsukiOkada.normalisedGaussSum N q A` is an invariant of the manifold obtained by
surgery on `L`.

* Murakami, Ohtsuki and Okada: it is invariant under reversal of components and Kirby moves.
* It is determined by the first homology group and the linking pairing.
* Deloup: it is the Reshetikhin–Turaev invariant of the pointed modular category of the
  quadratic form `x ↦ ζ ^ (x²)` on `ℤ/N`, up to a power of `√N` that is `1` for rational
  homology spheres.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory MonoidalCategory AlgebraicTopology

noncomputable section

universe v u

namespace MurakamiOhtsukiOkada

/-- The theorem of Murakami, Ohtsuki and Okada.  Let `N ≥ 2`, and let `q : ℂ` have exact
multiplicative order `N` when `N` is odd and `2 N` when `N` is even; `root N`, which is
`exp (2πi / N)` in the first case and `exp (πi / N)` in the second, is such a number.  For an
integer symmetric matrix `A` the terms `q ^ (xᵀ A x)` depend only on `x` modulo `N`; the Gauss sums
`γ₊`, `γ₋` of `(1)` and `(-1)` are not zero; and the value
`Z_N(L) = G_N(A) / (γ₊ ^ σ₊ * γ₋ ^ σ₋)` of a framed link `L` in the 3-sphere, with linking matrix
`A`,

* does not change when components are reversed;
* is the same for Kirby equivalent links;
* is the same for links whose surgery manifolds are orientation-preservingly homeomorphic;
* so gives every closed connected oriented 3-manifold exactly one value.

Catalogue: qt-thm-w-murakamiohtsukiokada-gauss-sum-invariant-of-surg
First proved or stated (we believe): Murakami, Ohtsuki, Okada (1992), Invariants of three-manifolds derived from linking matrices of framed links.
See more: bbc-spin-modular-categories p.28
Convention: the text has `q = root N`; here `q` is any number of the same exact order, as on the cited page. Manifolds are smooth, and the surgered manifold is any one in the relation `Kirby.IsSurgery` with the link; that to be given a value is connected, as surgery on links in the 3-sphere gives exactly those. -/
theorem normalisedGaussSum_invariant (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    IsPrimitiveRoot (root N) (if Odd N then N else 2 * N) ∧
    ∀ q : ℂ, IsPrimitiveRoot q (if Odd N then N else 2 * N) →
    let Z := fun {m : ℕ} (L : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) =>
      normalisedGaussSum N q (L.toLink.linkingMatrix L.framing)
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → ∀ x y : Fin m → ℤ,
      (∀ i, (x i : ZMod N) = y i) →
        q ^ dotProduct x (A.mulVec x) = q ^ dotProduct y (A.mulVec y)) ∧
    gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (ε : Fin m → Bool), Z ⟨L.toLink.reorient ε, L.framing⟩ = Z L) ∧
    (∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.Equivalent L L' → Z L = Z L') ∧
    (∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
      (M' : Type) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
      [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
      [BoundarylessManifold (𝓡∂ 3) M'] (o' : Manifold.Orientation (𝓡∂ 3) M'),
      Kirby.IsSurgery L M o → Kirby.IsSurgery L' M' o' →
        (∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) → Z L = Z L') ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
      ∃! z : ℂ, ∃ (m : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        Kirby.IsSurgery L M o ∧ z = Z L :=
  sorry

/-- The invariant of Murakami, Ohtsuki and Okada is determined by the first homology group and
the linking pairing.  Let `N ≥ 2` with `N ≢ 2` modulo `4`, and let `q = exp (2πi d / N)` where `d`
is prime to `N`, so that `d = 1` gives `exp (2πi / N)` and every primitive `N`-th root of unity
occurs.  The terms `q ^ (xᵀ A x)` depend only on `x` modulo `N`, the Gauss sums of `(1)` and `(-1)`
are not zero, the empty link has value `1`, and every closed oriented 3-manifold, connected or not,
has a linking pairing, which is symmetric and nondegenerate.  If an isomorphism `φ` of the first
homology groups of the surgery manifolds of two framed links carries one linking pairing to the
other, the links have the same value; in particular the value depends only on the oriented
homeomorphism type.

Catalogue: qt-thm-w-gauss-sum-moo-invariants-are-determined-by-homol
Convention: the text is the case `d = 1`; the values at other `d` are its Galois conjugates. The linking pairing is `Manifold3.IsLinkingPairing`, bilinear by its type; closed oriented 3-manifolds are smooth; the surgery manifold is any manifold in the relation `Kirby.IsSurgery` with the link.
First proved or stated (we believe): Murakami, Ohtsuki, Okada (1992), Invariants of three-manifolds derived from linking matrices of framed links. -/
theorem normalisedGaussSum_determined_by_linkingPairing (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (hN' : N % 4 ≠ 2) (d : ℕ) (hd : d.Coprime N) :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d / N))
    let Z := fun {m : ℕ} (L : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) =>
      normalisedGaussSum N q (L.toLink.linkingMatrix L.framing)
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → ∀ x y : Fin m → ℤ,
      (∀ i, (x i : ZMod N) = y i) →
        q ^ dotProduct x (A.mulVec x) = q ^ dotProduct y (A.mulVec y)) ∧
    gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    (∀ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0, Z L = 1) ∧
    (∀ M : BordismB.ClosedOrientedManifold 3,
      ∃ l, Manifold3.IsLinkingPairing M.orientation l ∧ (∀ a b, l a b = l b a) ∧
        ∀ a, (∀ b, l a b = 0) → a = 0) ∧
    ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (M M' : BordismB.ClosedOrientedManifold 3),
      Kirby.IsSurgery L M.carrier M.orientation → Kirby.IsSurgery L' M'.carrier M'.orientation →
        (∀ (φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) ≃+
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier)))
            (l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) →+
              AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) →+
              AddCircle (1 : ℚ))
            (l' : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier)) →+
              AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier)) →+
              AddCircle (1 : ℚ)),
          Manifold3.IsLinkingPairing M.orientation l →
          Manifold3.IsLinkingPairing M'.orientation l' →
          (∀ (a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)))
              (a' b' : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier))),
            φ a = a' → φ b = b' → l' a' b' = l a b) →
          Z L = Z L') ∧
        ((∃ h : M.carrier ≃ₜ M'.carrier,
          M.orientation.HomeomorphPreserves M'.orientation h) → Z L = Z L') :=
  sorry

/-- Deloup's theorem.  Let `N ≥ 2`, let `ζ = root N` and let `g₊`, `g₋` be the Gauss sums of
`(1)` and `(-1)`.  The terms `ζ ^ (xᵀ A x)` depend only on `x` modulo `N`, `g₊` and `g₋` are
not zero and `g₊ * g₋ = N`.  There is a ribbon fusion category over `ℂ` whose simple objects
are invertible of dimension `1` and form the group `ℤ/N` by `x ↦ V x`, the twist of `V x` being
`ζ ^ (x²)`; every such category is modular of dimension `N`.  For such a category every framed
link `L` in the 3-sphere has exactly one sum `F = ∑_x F(L; V x₁, …, V x_m)` over its colourings
(its colour sum, the weights of which are `1` as all the dimensions are), and with
`p± = ∑_y θ_{V y} ^ (±1)`, `ν = m - σ₊ - σ₋`, `D = √N` and
`τ = F / (p₊ ^ σ₊ * p₋ ^ σ₋ * D ^ ν)`,

`Z_N(L) = D ^ ν * τ`,

and the power of `D` drops out when the linking matrix is nonsingular, that is, when the
surgery manifold is a rational homology sphere.  Here `τ` is the Reshetikhin–Turaev invariant of
the surgery manifold, in the normalisation with the value `1` on the 3-sphere.

Catalogue: qt-thm-w-deloup-the-murakamiohtsukiokada-gauss-sum-invari
Convention: `τ`, `1` on the 3-sphere, is `D` times `IsInvariant`; the sum of the scalars of the Reshetikhin–Turaev functor is the relation `ReshetikhinTuraev.IsColourSum`, which reads the functor on framed closures of braids; its weights, the products of the dimensions of the colours, are `1` here.
First proved or stated (we believe): Murakami, Ohtsuki, Okada (1992), Invariants of three-manifolds derived from linking matrices of framed links; Deloup (1999), Linking forms, reciprocity for Gauss sums and invariants of 3-manifolds. -/
theorem normalisedGaussSum_eq_reshetikhinTuraev (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → ∀ x y : Fin m → ℤ,
      (∀ i, (x i : ZMod N) = y i) →
        root N ^ dotProduct x (A.mulVec x) = root N ^ dotProduct y (A.mulVec y)) ∧
    gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ) *
      gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) = N ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (_ : Limits.HasFiniteBiproducts C) (θ : 𝟭 C ≅ 𝟭 C) (V : ZMod N → C),
      TensorCat.IsPremodular ℂ θ ∧
        (∀ S : C, Simple S →
          TensorCat.IsInvertible S ∧ TensorCat.ribbonScalarDim ℂ θ S = 1) ∧
        (∀ x, Simple (V x)) ∧ (∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x)) ∧
        (∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y))) ∧
        ∀ x, TensorCat.twistScalar ℂ θ (V x) = root N ^ (x.val ^ 2)) ∧
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [Limits.HasFiniteBiproducts C]
      (θ : 𝟭 C ≅ 𝟭 C) (V : ZMod N → C),
      TensorCat.IsPremodular ℂ θ →
      (∀ S : C, Simple S →
        TensorCat.IsInvertible S ∧ TensorCat.ribbonScalarDim ℂ θ S = 1) →
      (∀ x, Simple (V x)) → (∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x)) →
      (∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y))) →
      (∀ x, TensorCat.twistScalar ℂ θ (V x) = root N ^ (x.val ^ 2)) →
      TensorCat.IsModular ℂ θ ∧ TensorCat.premodularDim ℂ θ = N ∧
      ∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        let A := L.toLink.linkingMatrix L.framing
        let σp := (A.map (Int.cast : ℤ → ℝ)).posInertia
        let σm := (A.map (Int.cast : ℤ → ℝ)).negInertia
        let D : ℂ := (Real.sqrt N : ℂ)
        (∃! F : ℂ, ReshetikhinTuraev.IsColourSum ℂ θ V L F) ∧
        ∀ F : ℂ, ReshetikhinTuraev.IsColourSum ℂ θ V L F →
          let τ : ℂ := F /
            ((∑ y, TensorCat.twistScalar ℂ θ (V y)) ^ σp *
              (∑ y, (TensorCat.twistScalar ℂ θ (V y))⁻¹) ^ σm * D ^ (m - σp - σm))
          normalisedGaussSum N (root N) A = D ^ (m - σp - σm) * τ ∧
          (A.det ≠ 0 → normalisedGaussSum N (root N) A = τ) ∧
          ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
            [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
            [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M),
            Kirby.IsSurgery L M o →
              (∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θ D M o z ↔ D * z = τ) ∧
              (A.det ≠ 0 ↔ Manifold3.IsRationalHomologySphere (𝓡∂ 3) M) :=
  sorry

end MurakamiOhtsukiOkada
