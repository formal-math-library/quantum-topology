import Canon.RibbonDiagram.Renormalized

/-!
# The renormalised invariant of closed coloured ribbon graphs is well defined

Statement of the theorem of Geer, Kujawa, Patureau-Mirand and Virelizier: for a trace on an
ideal of a linear ribbon category, the value `t_V (F(T))` on a cutting presentation `T` of a
closed coloured ribbon graph depends neither on the cut nor on the graph within its isotopy
class.
-/

universe w v u

namespace RibbonDiagramB

open CategoryTheory MonoidalCategory

/-- Let `C` be a `k`-linear ribbon category over a commutative ring `k`, with twist `θ`, let `I`
be an ideal of `C` and `t` a trace on `I`.  Let `L` and `L'` be isotopic closed `C`-coloured
ribbon graphs.  Cut `L` at a point of an edge coloured by an object `V` of `I`: this gives a
graph `T` with one incoming and one outgoing end, both coloured `V`, whose closure is `L`, and
the Reshetikhin–Turaev functor `F = RibbonDiagramB.eval θ` sends `T` to an endomorphism of `V`.
Then `t_V (F(T)) = x'` for every value `x'` of the renormalised invariant `F'` on `L'`, that
is, for every number obtained in the same way from a cut of `L'` at a point of an edge coloured
in `I`.  For `L' = L` this says that `F'(L) = t_V (F(T))` depends neither on the edge that is
cut nor on the point of the cut, and in general that `F'` is an isotopy invariant.

Convention: closed ribbon graphs and their isotopies are taken as diagrams modulo `RibbonDiagramB.IsotopicB`, and cutting `L` at a point of an edge coloured `V` as the choice of a diagram `T` with two ends `(V, +)` whose closure `RibbonDiagramB.closure T` is isotopic to `L`.

Catalogue: qt-thm-newst-099
First proved or stated (we believe): Geer, Patureau-Mirand, Turaev (2009), Modified quantum dimensions and re-normalized link invariants; Geer, Kujawa, Patureau-Mirand (2011), Generalized trace and modified dimension functions on ribbon categories; Geer, Patureau-Mirand, Virelizier (2013), Traces on ideals in pivotal categories. -/
theorem isRenormalizedValue_unique {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
    (I : ObjectProperty C) (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ModifiedTrace.IsRightTrace θ I t)
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hL : IsotopicB L L') {V : C} (hV : I V)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))
    (hT : IsotopicB (closure T) L) {x' : k} (hx' : IsRenormalizedValue θ I t L' x') :
    t ⟨V, hV⟩ (eval θ T) = x' := sorry

end RibbonDiagramB
