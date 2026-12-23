import Canon.CategoryTheory.Limits.Basic
import Canon.CategoryTheory.Limits.Final
import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.Combinatorics.Quiver.Prefunctor
import Mathlib.Topology.Category.TopCat.Limits.Basic

universe u u₁ v₁ u₂ v₂

open CategoryTheory Limits

namespace TopCat

variable {Γ : Type u₁} [Quiver.{v₁} Γ]

/-- The *amalgamation* `⊔X` of a diagram of spaces `X : Γ ⥤q TopCat` over an oriented graph
`Γ`: the disjoint union `Σ v, X v` of the vertex spaces modulo the equivalence relation generated
by `x ∼ f_e(x)` for every edge `e : v ⟶ w` and `x ∈ X v`. Its topology is the quotient topology
(the instance below). Degenerate cases: the empty graph has empty amalgamation, and a graph
without edges has the disjoint union of its vertex spaces as amalgamation.

Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Stacks Project, Tag 0B1X, definition of ⊔X; Sutherland, 18.785 Number theory I, Lecture 25;
Telen, Introduction to Toric Geometry, arXiv:2203.01690.
Catalogue: ht-con-colimit-of-a-diagram-of-spaces. -/
def Amalgamation (X : Γ ⥤q TopCat.{u}) : Type (max u₁ u) :=
  Quot fun a b : Σ v, X.obj v => ∃ e : a.1 ⟶ b.1, (X.map e).hom a.2 = b.2

namespace Amalgamation

variable (X : Γ ⥤q TopCat.{u})

/-- The topology of the amalgamation `⊔X`: the quotient topology from the disjoint-union
topology on `Σ v, X v`. A set is open iff its preimage in every `X v` is open.

Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Stacks Project, Tag 0B1X, definition of ⊔X; Sutherland, 18.785 Number theory I, Lecture 25;
Telen, Introduction to Toric Geometry, arXiv:2203.01690.
Catalogue: ht-con-colimit-of-a-diagram-of-spaces. -/
instance : TopologicalSpace (Amalgamation X) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The canonical map `X v → ⊔X`: a point `x` of the vertex space `X v` goes to its class.

Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Stacks Project, Tag 0B1X, definition of ⊔X; Sutherland, 18.785 Number theory I, Lecture 25;
Telen, Introduction to Toric Geometry, arXiv:2203.01690.
Catalogue: ht-con-colimit-of-a-diagram-of-spaces. -/
def ι (v : Γ) (x : X.obj v) : Amalgamation X :=
  Quot.mk _ ⟨v, x⟩

end Amalgamation

/-- The *colimit (direct limit)* `colim_n X n` of a sequence of spaces and maps
`X 0 → X 1 → X 2 → ⋯`, given by `f n : X n ⟶ X (n + 1)`. It is the colimit in `TopCat` of the
diagram `Functor.ofSequence f : ℕ ⥤ TopCat`, whose value on `i ≤ j` is the composite
`f i ≫ ⋯ ≫ f (j - 1)`. Its legs are `colimit.ι (Functor.ofSequence f) n`. The maps `f n` are
arbitrary; for closed inclusions this is the union with the direct-limit topology.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §5.5.2.
See more: Malkiewich, Spectra and stable homotopy theory (draft), §1.1, Figure 1.1.2, (1.1.3)–(1.1.4);
Sutherland, 18.785 Number theory I, Lecture 25.
Catalogue: ht-def-colimit-direct-limit-of-a-sequence-of-spaces. -/
noncomputable abbrev sequentialColimit {X : ℕ → TopCat.{u}} (f : ∀ n, X n ⟶ X (n + 1)) :
    TopCat.{u} :=
  colimit (Functor.ofSequence f)

/-- The *limit (inverse limit)* `lim_n X n` of a tower of spaces and maps
`⋯ → X 2 → X 1 → X 0`, given by `f n : X (n + 1) ⟶ X n`. It is the limit in `TopCat` of the
diagram `Functor.ofOpSequence f : ℕᵒᵖ ⥤ TopCat`. Its projections are
`limit.π (Functor.ofOpSequence f) (op n)`. It is homeomorphic to the subspace of compatible
sequences in the product (a characterisation).

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §5.5.2.
See more: Malkiewich, Spectra and stable homotopy theory (draft), §1.1, Figure 1.1.2, (1.1.3)–(1.1.4);
Sutherland, 18.785 Number theory I, Lecture 25.
Original citation: Hatcher, Algebraic Topology, p. 410.
See more: Stacks Project, Tag 08ZT; Lurie, Kerodon, Definition 7.6.6.1.
Catalogue: ht-def-limit-inverse-limit-of-a-sequence-of-spaces. -/
noncomputable abbrev sequentialLimit {X : ℕ → TopCat.{u}} (f : ∀ n, X (n + 1) ⟶ X n) :
    TopCat.{u} :=
  limit (Functor.ofOpSequence f)

end TopCat

namespace CategoryTheory.Functor

variable {N : Type u₁} [Category.{v₁} N] {M : Type u₂} [Category.{v₂} M]

/-- A functor `U : N ⥤ M` *reflects* a property of maps, given as `P` on `N` and `Q` on `M` (for
instance the weak equivalences of both): a map `f` of `N` has `P` whenever `U f` has `Q`. The
two categories carry their own instances of the property, so both are arguments.

Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.5.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. I §3, before Lemma 3.3;
Guillou–May, Enriched model categories and presheaf categories, arXiv:1110.3567, Definition 1.25.
Catalogue: ht-def-a-functor-reflects-or-creates-a-property-of-maps. -/
def ReflectsMorphismProperty (U : N ⥤ M) (P : MorphismProperty N) (Q : MorphismProperty M) :
    Prop :=
  Q.inverseImage U ≤ P

/-- A functor `U : N ⥤ M` *creates* a property of maps (`P` on `N`, `Q` on `M`) if a map `f` of
`N` has `P` if and only if `U f` has `Q`, i.e. `U` both preserves and reflects it. This is not
Mathlib's `CreatesLimit`, which is about lifting limits.

Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.5.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. I §3, before Lemma 3.3;
Druţu–Kapovich, Geometric Group Theory, Ch. I §3, before Lemma 3.3.
Catalogue: ht-def-a-functor-reflects-or-creates-a-property-of-maps. -/
def CreatesMorphismProperty (U : N ⥤ M) (P : MorphismProperty N) (Q : MorphismProperty M) :
    Prop :=
  Q.inverseImage U = P

end CategoryTheory.Functor
