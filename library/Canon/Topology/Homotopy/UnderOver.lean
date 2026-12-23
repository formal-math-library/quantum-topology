import Canon.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Category.Pointed

universe u

open CategoryTheory

namespace PointedTopCat

/-- `[X, Y]`: the based homotopy classes of based maps `X → Y`, i.e. the hom-set
`hT(X, Y)` of the homotopy category of based spaces, with its natural basepoint, the class of the
constant map from `X` to the basepoint of `Y`.

See more: May, A concise course in algebraic topology, Ch. 8 §1, unnumbered, prose (p. 57).
See more: Turaev, HQFTs in dimension 2 and group algebras, §2.1, unnumbered.
Catalogue: ht-not-based-homotopy-classes-of-maps. -/
def homotopyClasses (X Y : PointedTopCat.{u}) : Pointed.{u} :=
  Pointed.of ((Quotient.functor homotopic).map
    (Under.homMk (TopCat.ofHom (ContinuousMap.const X.right Y.pt)) (by ext; rfl) : X ⟶ Y))

end PointedTopCat

namespace TopCat

/-- Homotopy under `A`: maps `f, g : X → Y` of spaces under `A` (`i : A → X`, `j : A → Y`) are
homotopic under `A` if there is a homotopy `h_t` from `f` to `g` with `h_t ∘ i = j` for every
time `t`, i.e. a homotopy relative to the image of `i` (homotopy rel `A` when `i` is an
inclusion).

See more: May, A concise course in algebraic topology, Ch. 6 §5, unnumbered (p. 46).
Catalogue: ht-def-cofiber-homotopy-equivalence. -/
def homotopicUnder (A : TopCat.{u}) : HomRel (Under A) := fun ⦃X _⦄ f g ↦
  f.right.hom.HomotopicRel g.right.hom (Set.range X.hom.hom)

/-- A map `f : X → Y` of spaces under `A` is a *cofiber homotopy equivalence* if it is a homotopy
equivalence under `A`: there is a map `g : Y → X` under `A` with
`g ∘ f ≃ 1` and `f ∘ g ≃ 1` by homotopies under `A`.

See more: May, A concise course in algebraic topology, Ch. 6 §5, unnumbered (p. 46).
Catalogue: ht-def-cofiber-homotopy-equivalence. -/
def IsCofiberHomotopyEquiv {A : TopCat.{u}} {X Y : Under A} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, homotopicUnder A (f ≫ g) (𝟙 X) ∧ homotopicUnder A (g ≫ f) (𝟙 Y)

/-- Homotopy over `B`: maps `f, f' : D → E` of spaces over `B` (`p : D → B`, `q : E → B`) are
homotopic over `B` if there is a homotopy `h_t` from `f` to `f'` that is a map over `B` at each
time `t`, i.e. `q ∘ h_t = p`.

See more: May, A concise course in algebraic topology, Ch. 7 §5, unnumbered (p. 52).
Catalogue: ht-def-homotopy-over-b. -/
def homotopicOver (B : TopCat.{u}) : HomRel (Over B) := fun ⦃D E⦄ f g ↦
  f.left.hom.HomotopicWith g.left.hom fun h ↦ E.hom.hom.comp h = D.hom.hom

/-- A map `f : D → E` of spaces over `B` is a *homotopy equivalence over `B`* (fiber homotopy
equivalence) if there is a map `g : E → D` over `B` with `g ∘ f ≃ 1` and `f ∘ g ≃ 1` by homotopies
over `B`.

See more: May, A concise course in algebraic topology, Ch. 7 §5, unnumbered (p. 52).
Catalogue: ht-def-homotopy-over-b. -/
def IsHomotopyEquivOver {B : TopCat.{u}} {D E : Over B} (f : D ⟶ E) : Prop :=
  ∃ g : E ⟶ D, homotopicOver B (f ≫ g) (𝟙 D) ∧ homotopicOver B (g ≫ f) (𝟙 E)

end TopCat
