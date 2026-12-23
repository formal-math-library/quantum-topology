import Canon.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Topology.Category.TopCat.Monoidal

universe w u v u₁ v₁

open CategoryTheory MonoidalCategory Limits unitInterval
open scoped MonoidalLeftAction

namespace ContinuousMap

variable {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]

/-- A map `f : A → X` of topological spaces (`A : Type u`, `X : Type v`; no separation and no
compact generation is assumed) is an *h-cofibration* (Hurewicz cofibration) if it has the
homotopy extension property: for every map `φ : X → Y` and homotopy `H : A × I → Y` with
`H(a, 0) = φ(f a)` there is a homotopy `H' : X × I → Y` with `H'(x, 0) = φ x` and
`H'(f a, t) = H(a, t)`. Test spaces `Y` live in `Type (max u v)`. Nothing is assumed or
concluded about `f` being injective, an embedding or closed.
Schwede and May state the definition for compactly generated spaces; that restriction is not
imposed.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 421, prose).
Original citation: Hatcher, Algebraic Topology, §4.H.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, definition of
cofibration; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 3.1.5.
See more: Nikolaus–Scholze, On topological cyclic homology, Appendix C, unnumbered (before
Lemma C.2).
See more: Schwede, Global homotopy theory, §1.1, unnumbered (p. 5, prose, within Remark 1.1.4).
See more: May, A concise course in algebraic topology, Definition, §6.1, unnumbered (p. 43).
Original citation: May, Ponto, More Concise Algebraic Topology, §17.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, opening definition;
Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 3.1.5.
Original citation: Riehl, Categorical Homotopy Theory, Example 11.1.3.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 3.1.5 and
prose after Lemma 3.1.6; Cohen, Bundles, Homotopy, and Manifolds, Definition 7.6; Mandell–May,
Equivariant orthogonal spectra and S-modules.
Catalogue: ht-def-hurewicz-cofibration. -/
def IsHCofibration (f : C(A, X)) : Prop :=
  ∀ (Y : Type (max u v)) [TopologicalSpace Y] (φ : C(X, Y)) (H : C(A × I, Y)),
    (∀ a, H (a, 0) = φ (f a)) →
      ∃ H' : C(X × I, Y), (∀ x, H' (x, 0) = φ x) ∧ ∀ a t, H' (f a, t) = H (a, t)

end ContinuousMap

namespace CategoryTheory

section Tensored

variable {C : Type u₁} [Category.{v₁} C] [MonoidalLeftAction TopCat.{w} C]

/-- A morphism `i : A → X` of a category `C` tensored over spaces (a left action `K ⊙ₗ X` of
`TopCat`) is an *h-cofibration* if it has the homotopy extension property in `C`: for every
`f : X → Y` and homotopy `h : I ⊙ₗ A → Y` with `h₀ = f ∘ i` there is a homotopy
`h̃ : I ⊙ₗ X → Y` with `h̃₀ = f` and `h̃ ∘ (I ⊙ₗ i) = h`. Here `g₀` is the restriction of `g`
along `X ≅ 𝟙 ⊙ₗ X → I ⊙ₗ X` induced by `0 : 𝟙 → I`. Universes: `C : Type u₁` with morphisms in
`Type v₁`; `w` is the universe of the acting `TopCat.{w}`. It is not determined by `i` and is
found by instance search, so the property is relative to the action instance in scope.
Not assumed: MMSS's standing hypotheses (`C` topologically complete and cocomplete, the tensors
part of an enrichment). Not claimed here: the mapping cylinder criterion (`h̃` a retraction
`I ⊙ₗ X → Mi`), and that an h-cofibration of `D`-spaces is a level h-cofibration and a level
closed inclusion. The action `X ∧ K₊` on based spaces and on `D`-spaces is not constructed here.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, p. 16, prose.
Catalogue: ht-def-hurewicz-cofibration-2. -/
def IsHCofibration {A X : C} (i : A ⟶ X) : Prop :=
  ∀ ⦃Y : C⦄ (f : X ⟶ Y) (h : TopCat.I.{w} ⊙ₗ A ⟶ Y),
    (λₗ[TopCat.{w}] A).inv ≫ (TopCat.const 0 : 𝟙_ TopCat.{w} ⟶ TopCat.I) ⊵ₗ A ≫ h = i ≫ f →
      ∃ h' : TopCat.I.{w} ⊙ₗ X ⟶ Y, TopCat.I ⊴ₗ i ≫ h' = h ∧
        (λₗ[TopCat.{w}] X).inv ≫ (TopCat.const 0 : 𝟙_ TopCat.{w} ⟶ TopCat.I) ⊵ₗ X ≫ h' = f

end Tensored

end CategoryTheory

/-- A based space `(X, x₀)` is *nondegenerately based* (well-pointed) if the inclusion
`{x₀} → X` of the basepoint is an h-cofibration of unbased spaces. Here `X : Type u` is any
topological space, the one-point space is `PUnit.{u + 1}`, and test spaces live in `Type u`.
Not assumed: that `X` is compactly generated (MMSS's standing convention) or that `{x₀}` is
closed.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §6, prose before
Definition 6.4 (p. 19), and Definition 6.4.
Catalogue: ht-def-nondegenerate-basepoint-2. -/
def IsWellPointed {X : Type u} [TopologicalSpace X] (x₀ : X) : Prop :=
  (ContinuousMap.const PUnit.{u + 1} x₀).IsHCofibration

namespace CategoryTheory

variable (D : Type u₁) [Category.{v₁} D]

/-- A based topological category `D` (basepoints the zero morphisms `0 ∈ D(a, b)`) is
*nondegenerately based* if each morphism space `D(a, b)` is nondegenerately based at `0`.
Here `D : Type u₁` is any category with zero morphisms, morphisms in `Type v₁`, with any
topology on each `a ⟶ b`; test spaces live in `Type v₁`. Not assumed: MMSS's base object `∗`
(initial and terminal, with `a → ∗ → b` the zero morphism), continuity of composition, or
compactly generated morphism spaces. Not claimed here: that MMSS's categories `N`, `Σ`, `I`,
`W`, `F` are nondegenerately based.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.4.
Catalogue: ht-def-nondegenerate-basepoint-2. -/
def IsNondegeneratelyBased [HasZeroMorphisms D] [∀ a b : D, TopologicalSpace (a ⟶ b)] :
    Prop :=
  ∀ a b : D, IsWellPointed (0 : a ⟶ b)

variable {D}

/-- A `D`-space `X : D ⥤ T` is *nondegenerately based* if each based space `X(d)` is
nondegenerately based. Here `D : Type u₁` is any category (morphisms in `Type v₁`) and `X` is
any functor to `PointedTopCat.{u}`, the based spaces in `Type u`; test spaces live in `Type u`.
Not assumed: a topology or basepoints on `D`, continuity of `X`, or compactly generated values
(MMSS's `D`-spaces are continuous functors into compactly generated based spaces). Not claimed
here: any relation to `IsNondegeneratelyBased D`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.4.
Catalogue: ht-def-nondegenerate-basepoint-2. -/
def Functor.IsNondegeneratelyBased (X : D ⥤ PointedTopCat.{u}) : Prop :=
  ∀ d, IsWellPointed (X.obj d).pt

end CategoryTheory
