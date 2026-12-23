import Canon.NumberTheory.Automorphic.Adelic.Basic
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.RepresentationTheory.Rep.Basic

open MeasureTheory CategoryTheory
open scoped ENNReal

universe u v

namespace Representation

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action of `G × G` on `C_c^∞(G)` by left and right translation,
`((g₁, g₂) · f)(x) = f(g₁⁻¹ x g₂)`, through which `G × G` acts on distributions.
See more: getz-hahn, Definition 8.7.
Catalogue: nt-def-distributions-on-a-totally-disconnected-group. -/
def biRegular : Representation ℂ (G × G) (smoothCompactSupport G) where
  toFun g := (LinearMap.funLeft ℂ ℂ fun x => g.1⁻¹ * x * g.2).restrict fun _ hf =>
    ⟨hf.1.comp_continuous ((continuous_const_mul _).mul continuous_const),
      hf.2.comp_homeomorph ((Homeomorph.mulLeft g.1⁻¹).trans (Homeomorph.mulRight g.2))⟩
  map_one' := by ext; simp
  map_mul' a b := by ext f x; exact congrArg f.1 (by simp [mul_assoc])

/-- The space of distributions `D'(G)`: all linear forms on `C_c^∞(G)` (no continuity condition),
with `G × G` acting by `((g₁, g₂) · T)(f) = T(x ↦ f(g₁ x g₂⁻¹))`, the contragredient of
`biRegular`.
See more: getz-hahn, Definition 8.7.
Catalogue: nt-def-distributions-on-a-totally-disconnected-group. -/
def distributions : Representation ℂ (G × G) (Module.Dual ℂ (smoothCompactSupport G)) :=
  (biRegular G).dual

end Representation

namespace MeasureTheory.ComplexMeasure

variable {K : Type u} [MeasurableSpace K] [Mul K]

/-- The convolution `μ * ν` of complex measures on `K`, the image of the product measure
`μ ⊗ ν` under `(x, y) ↦ x y`: `(μ * ν)(E) = ∫∫ 1_E(x y) dμ(x) dν(y)`. With it the complex
(finite signed or complex) measures on `K` form the convolution algebra `H_K`.
See more: getz-hahn, §5.4, unnumbered (p. 28, prose).
Catalogue: nt-def-convolution-algebra-of-finite-measures-on-k. -/
noncomputable def mconv (μ ν : ComplexMeasure K) : ComplexMeasure K :=
  (μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).map fun p : K × K => p.1 * p.2

end MeasureTheory.ComplexMeasure

namespace MeasureTheory

variable {G : Type u} [Group G] [MeasurableSpace G] (Z : Subgroup G) (η : Z →* Circle)
  (μ : Measure (Quotient (QuotientGroup.rightRel Z)))

/-- A subspace `B` of `L¹(η)` is an ample subalgebra: closed under the convolution of `L¹(η)`,
closed under the involution `f ↦ f*`, and dense in `L¹(η)` (every `f ∈ L¹(η)` is approximated
in the norm `∫_{Z\G} |f|` by elements of `B`).
See more: jacquet-langlands-gl2, p. 261, prose.
Catalogue: nt-def-ample-subalgebra-of-l-1. -/
def IsAmpleSubalgebra (B : Submodule ℂ (G → ℂ)) : Prop :=
  B ≤ centralCharL1 Z η μ ∧
    (∀ f₁ ∈ B, ∀ f₂ ∈ B, centralCharConvolution Z μ f₁ f₂ ∈ B) ∧
    (∀ f ∈ B, centralCharInvolution f ∈ B) ∧
    ∀ f ∈ centralCharL1 Z η μ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ b ∈ B,
      ∃ Φ : Quotient (QuotientGroup.rightRel Z) → ℝ≥0∞,
        (∀ g, ‖f g - b g‖ₑ ≤ Φ (Quotient.mk _ g)) ∧ ∫⁻ q, Φ q ∂μ < ε

end MeasureTheory

namespace Rep

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The smooth irreducible complex representations of `G`: irreducible, and every vector has an
open stabiliser.
Original citation: Milne (2020), Class Field Theory, p. 15.
See more: Herzig, Smooth representations of p-adic reductive groups, Definition 2.1; Wedhorn, The
local Langlands correspondence for GL(n) over p-adic fields, arXiv:math/0011210, 2.1.3; Booher,
Viewing modular forms as automorphic representations.
Catalogue: nt-def-smooth-admissible-representation. -/
def IsSmoothIrreducible : ObjectProperty (Rep.{v} ℂ G) :=
  fun V => V.ρ.IsSmooth ∧ V.ρ.IsIrreducible

/-- `A(G)`: the equivalence classes of smooth irreducible complex representations of `G`; for
`G = GL_n(K)`, `K` a local field, this is `A_n(K)`.
Original citation: Milne (2020), Class Field Theory, p. 15.
See more: Herzig, Smooth representations of p-adic reductive groups, Definition 2.1.
Catalogue: nt-def-smooth-admissible-representation. -/
def SmoothIrreducibleClasses : Type (max u (v + 1)) :=
  Quotient (isIsomorphicSetoid (IsSmoothIrreducible.{u, v} G).FullSubcategory)

end Rep

namespace Representation

variable {G : Type u} [Group G] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The matrix coefficient `m(g) = (π(g) φ₁, φ₂)` of `π` on an inner product space, the
inner product `( , )` linear in its first variable: Mathlib's `⟪φ₂, π(g) φ₁⟫`.
See more: getz-hahn, Definition 5.7.
Catalogue: nt-def-matrix-coefficient-3. -/
def innerMatrixCoeff (ρ : Representation ℂ G V) (φ₁ φ₂ : V) : G → ℂ :=
  fun g => inner ℂ φ₂ (ρ g φ₁)

end Representation
