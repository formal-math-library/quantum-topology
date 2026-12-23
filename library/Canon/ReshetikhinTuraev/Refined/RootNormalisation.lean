/-
Refined surgery values normalised by a square root of the global dimension.
-/
import Canon.ReshetikhinTuraev.Refined
import Canon.TensorCat.FusionGrading
import Canon.TensorCat.Invertible

/-!
# Refined invariants in the normalisation of Turaev

For a modular category the invariant of Reshetikhin and Turaev multiplies the evaluation of a
surgery link with `m` components and signature `σ` by `Δ₋ ^ σ * D ^ (-σ - m - 1)`, where `D` is
the chosen square root of the global dimension and `Δ₋ = ∑_a θ_a⁻¹ (dim X_a)²`.  If the category
is graded by a group, and the characters of the group are the monodromies with invertible objects
of trivial degree, then with the same factor the parts of the Kirby colour of prescribed degrees
give invariants whose sum is the invariant of the manifold.

## Main definitions

* `FurtherTheory.IsTuraevNormalisedSpinRefinement`: `τ(M, σ)` for a generalised spin structure.
* `FurtherTheory.IsTuraevNormalisedCohomologyRefinement`: `τ(M, h)` for a class in `H¹(M; G)`.
-/

universe w v u

namespace FurtherTheory

open CategoryTheory MonoidalCategory
open ReshetikhinTuraev
open scoped Manifold ContDiff

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- Turaev's normalisation `Δ₋ ^ s * D ^ (-s - m - 1) * F` of an evaluation `F` of the framed
link `L` with `m` components, `s` the signature of its linking matrix and
`Δ₋ = ∑_a θ_a⁻¹ (dim X_a)²`. -/
noncomputable def rootNormalisedEvaluation (θ : 𝟭 C ≅ 𝟭 C) (D : k) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (F : k) :
    k :=
  TensorCat.gaussSum k θ (-1) ^
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature *
    D ^ (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature - (m : ℤ) - 1) * F

/-- The scalar `z` is a value of the refined invariant `τ(M, σ)` of the connected oriented
3-manifold `(M, o)` with the `(G, c)`-spin structure `σ`, for the modular category with twist `θ`,
graded by `G` with the degrees `deg`, and with the chosen square root `D` of its global dimension.

This means: `deg` is the degree function of a grading of the modular category by `G`; `c` squares to
the unit and the characters of `G` separate its elements; for every character `χ` of `G` there is an
invertible simple object of trivial degree whose double braiding with each simple object `b` is
`χ (deg b)` and whose twist is `χ c`; `D ≠ 0`, `D ^ 2 = dim C` and `Δ₋ ≠ 0`, as for every modular
category; a map `g` exhibits `(M, o)` as the result of surgery on a framed link `L` in the
3-sphere along a tube `T`; `d i` is the value of `σ` on the meridian of the `i`-th of the `m`
components; `F` is a value of `F(L; ω_(d 1), …, ω_(d m))`; and
`z = Δ₋ ^ s * D ^ (-s - m - 1) * F`, with `s` the signature of the linking matrix of `L` and
`Δ₋ = ∑_a θ_a⁻¹ (dim X_a)²`.

A category that is refinable for a group `H` of invertible objects, graded by the characters of `H`,
is of this kind, with the character that the twists give on `H` as `c`.

See more: bbc-spin-modular-categories p.4
See more: cmrss-reshetikhin-turaev-tqfts p.13
See more: bbc-spin-modular-categories p.3
See more: bbc-spin-modular-categories p.21
See more: blanchet-hecke-algebras-modular p.20
Convention: scaled as the unrefined `τ(M)` of cmrss p.13, Turaev's `δ^(-s) D^(-m-1)` with `δ = D/Δ₋`, so `D⁻¹` at S³. Sources differ: bbc p.19 divides `F` by unknots only, for modular `C` this times `D^(b₁(M)+1)`; Blanchet omits one `D⁻¹`. No value if `D` or `Δ₋` is `0`, else the formula; invariance: theorem. -/
def IsTuraevNormalisedSpinRefinement [ConnectedSpace M] {G : Type*} [CommGroup G] (θ : 𝟭 C ≅ 𝟭 C)
    (deg : TensorCat.SimpleClass C → G) (D : k) {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} {c : G}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c) (z : k) : Prop :=
  (∃ (_ : TensorCat.IsFusion k C) (γ : TensorCat.FusionGrading k G C), γ.deg = deg ∧
      TensorCat.IsModular k θ ∧ (c * c = 1 ∧ ∀ g : G, (∀ χ : G →* kˣ, χ g = 1) → g = 1) ∧
      ∀ χ : G →* kˣ, ∃ a : TensorCat.SimpleClass C,
        (TensorCat.IsInvertible a.out ∧ ∀ b : TensorCat.SimpleClass C,
          (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
            ((χ (γ.deg b) : kˣ) : k) • 𝟙 (a.out ⊗ b.out)) ∧
          γ.deg a = 1 ∧ TensorCat.twistScalar k θ a.out = χ c) ∧
    (D ≠ 0 ∧ D ^ 2 = TensorCat.premodularDim k θ) ∧ TensorCat.gaussSum k θ (-1) ≠ 0 ∧
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (d : Fin m → G) (F : k),
      Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, σ.IsMeridianValue g T i (d i)) ∧
        IsGradedEvaluation k θ deg L d F ∧
        z = rootNormalisedEvaluation k θ D L F

/-- The scalar `z` is a value of the refined invariant `τ(M, h)` of the connected oriented
3-manifold `(M, o)` with the class `h ∈ H¹(M; G)`, a homomorphism from the fundamental group of
`M` to the abelian group `G`, for the modular category with twist `θ`, graded by `G` with the
degrees `deg`, and with the chosen square root `D` of its global dimension.

This means: `deg` is the degree function of a grading of the modular category by `G`; the characters
of `G` separate its elements; for every character `χ` of `G` there is an invertible simple object of
trivial degree and twist one whose double braiding with each simple object `b` is `χ (deg b)`;
`D ≠ 0`, `D ^ 2 = dim C` and `Δ₋ ≠ 0`, as for every modular category; a map
`g` exhibits `(M, o)` as the result of surgery on a framed link `L` in the 3-sphere along a tube
`T`; `d i` is the value of `h` on the meridian of the `i`-th of the `m` components; `F` is a value
of `F(L; ω_(h μ_1), …, ω_(h μ_m))`; and `z = Δ₋ ^ s * D ^ (-s - m - 1) * F`, with `s` the signature
of the linking matrix of `L` and `Δ₋ = ∑_a θ_a⁻¹ (dim X_a)²`.

A category that is refinable and not spin for a group `H` of invertible objects, graded by the
characters of `H`, is of this kind.

See more: bbc-spin-modular-categories p.3
See more: cmrss-reshetikhin-turaev-tqfts p.13
See more: bbc-spin-modular-categories p.4
See more: bbc-spin-modular-categories p.20
See more: blanchet-hecke-algebras-modular p.22
Convention: scaled as the unrefined `τ(M)` of cmrss p.13, Turaev's `δ^(-s) D^(-m-1)` with `δ = D/Δ₋`, so `D⁻¹` at S³. Sources differ: bbc p.19 divides `F` by unknots only, for modular `C` this times `D^(b₁(M)+1)`; Blanchet omits one `D⁻¹`. No value if `D` or `Δ₋` is `0`, else the formula; invariance: theorem. -/
def IsTuraevNormalisedCohomologyRefinement {G : Type*} [CommGroup G] (θ : 𝟭 C ≅ 𝟭 C)
    (deg : TensorCat.SimpleClass C → G) (D : k) (o : Manifold.Orientation (𝓡 3) M) {x₀ : M}
    (h : FundamentalGroup M x₀ →* G) (z : k) : Prop :=
  (∃ (_ : TensorCat.IsFusion k C) (γ : TensorCat.FusionGrading k G C), γ.deg = deg ∧
      TensorCat.IsModular k θ ∧ (∀ g : G, (∀ χ : G →* kˣ, χ g = 1) → g = 1) ∧
      ∀ χ : G →* kˣ, ∃ a : TensorCat.SimpleClass C,
        (TensorCat.IsInvertible a.out ∧ ∀ b : TensorCat.SimpleClass C,
          (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
            ((χ (γ.deg b) : kˣ) : k) • 𝟙 (a.out ⊗ b.out)) ∧
          γ.deg a = 1 ∧ TensorCat.twistScalar k θ a.out = 1) ∧
    (D ≠ 0 ∧ D ^ 2 = TensorCat.premodularDim k θ) ∧ TensorCat.gaussSum k θ (-1) ≠ 0 ∧
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (d : Fin m → G) (F : k),
      Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, Kirby.IsMeridianClassValue h g T i (d i)) ∧
        IsGradedEvaluation k θ deg L d F ∧
        z = rootNormalisedEvaluation k θ D L F

end FurtherTheory
