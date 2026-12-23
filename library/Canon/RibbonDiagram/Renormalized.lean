import Canon.RibbonDiagram.Basic
import Canon.ModifiedTrace

/-!
# The renormalised invariant of closed coloured ribbon graphs

Let `t` be a trace on an ideal `I` of a linear ribbon category: a family of linear forms on the
endomorphism algebras of the objects of `I` (in use: the modified trace).  A closed coloured
ribbon graph `L` with an edge coloured by an object `V` of `I` is cut open at a point of that
edge into a graph `T` with one incoming and one outgoing end, whose closure is `L`, and the
renormalised invariant of `L` is `F'(L) = t_V (F(T))`, where `F` is the Reshetikhin–Turaev
functor.  Since this depends a priori on the cut, `F'` is defined as a relation between closed
diagrams and scalars; that it is the graph of an isotopy invariant is the theorem of Geer,
Kujawa, Patureau-Mirand and Virelizier stated in `Canon.RibbonDiagram.Renormalized.Statements`.

## Main definitions

* `RibbonDiagramB.IsRenormalizedValue θ I t L x`: the scalar `x` is a value of `F'` on the closed
  diagram `L`, for the right trace `t` on the ideal `I`.
* `RibbonDiagramB.IsRenormalizedValueAt θ V d L x`: the same for a simple object `V`, with a
  scalar `d` in place of `t`: `F'(L) = d ⟨T⟩`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The scalar `x` is a value of the renormalised invariant `F_t` (also written `F'`) of the
trace `t` on the ideal `I` on the closed diagram `L` of a ribbon category with twist `θ`.  The
family `t` of linear forms `t_V : End(V) → k` on the objects `V` of `I` is a trace on `I`, and
there are an object `V` of `I` and a cutting presentation `T` of `L` with section `(V, +)`, that
is, a diagram `T` with one incoming and one outgoing end, both `(V, +)`, whose closure is
isotopic to `L`, such that `x = t_V (F(T))`, where `F` is the Reshetikhin–Turaev functor for the
twist `θ`.  The invariant is defined on the `I`-admissible diagrams, those with an edge coloured
by an object of `I`; the other diagrams have no value.

Convention: the source's pivotal category is ribbon here, pivotal through its twist `θ`: right traces are traces and spherical graphs are ribbon graphs in space (diagrams with crossings up to isotopy); `F_t` is given as the relation of a graph to its values on cutting presentations (uniqueness: the theorem).

See more: geer-patureau-virelizier-traces-ideals p.12 -/
def IsRenormalizedValue (θ : 𝟭 C ≅ 𝟭 C) (I : ObjectProperty C)
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (x : k) : Prop :=
  ModifiedTrace.IsRightTrace θ I t ∧
    ∃ (V : C) (hV : I V) (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true))),
      IsotopicB (closure T) L ∧ t ⟨V, hV⟩ (eval θ T) = x

/-- The scalar `x` is the value `d ⟨T⟩` of the renormalised invariant `F'` on the closed diagram
`L` of a ribbon category with twist `θ`, computed by cutting an edge coloured by the simple object
`V`, where `d` is the scalar attached to `V` (in the sources its modified dimension): `θ` is a
ribbon structure, every endomorphism of `V` is the multiple `c • id_V` for exactly one scalar `c`,
and there are a diagram `T` with one incoming and one outgoing end, both `(V, +)`, whose closure
is isotopic to `L`, and the scalar `c = ⟨T⟩` with `F(T) = c • id_V`, such that `x = d * c`, where
`F` is the Reshetikhin–Turaev functor for the twist `θ`.  Thus `T` determines `x`, and an object
that is not simple, for instance a zero object over a nonzero ring, gives no value.

A family `(A, d)` of simple objects with scalars is ambidextrous when the values so computed at
all the objects of `A`, each with its scalar, agree on every closed diagram; for such a family
this is the invariant `F'`.

Convention: a relation, in a ribbon category with twist `θ`, for one simple colour `V` and one scalar `d` at a time (in the sources `V = V_α`, `d = d(α)`): independence of the cut edge is the sources' condition on the pair `(A, d)` and a theorem for the modified dimension, so it is not part of this relation; there is no value unless `V` is simple.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.23 -/
def IsRenormalizedValueAt (θ : 𝟭 C ≅ 𝟭 C) (V : C) (d : k)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (x : k) : Prop :=
  TensorCat.IsRibbon θ ∧ ModifiedTrace.IsSimple k V ∧
    ∃ (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true))) (c : k),
      IsotopicB (closure T) L ∧ eval θ T = c • 𝟙 V ∧ x = d * c

end RibbonDiagramB
