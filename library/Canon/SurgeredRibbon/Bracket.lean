/-
The bracket of an extended surgered ribbon graph, after Walker, On Witten's 3-manifold
invariants.
-/
import Canon.RibbonDiagram.Figure
import Canon.SurgeredRibbon.Labelled
import Canon.TensorCat.Modular
import Mathlib.Data.Fintype.BigOperators

/-!
# The bracket of an extended surgered ribbon graph

Let `C` be a ribbon category that is linear over a field `k`, with ribbon structure `θ`, let `L`
be a finite set of objects of `C`, the labels, and let `X` be a non-zero scalar whose square is
the sum of the squares of the quantum dimensions of the labels. The weight of a label `a` is `s(a)
= dim a / X`. The bracket of an extended surgered ribbon graph `t` is the sum

`[t] = ∑_l s(l) [(t; l)]`

over the assignments `l` of a label to every surgery ribbon of `t`, where `(t; l)` is the
labelled ribbon graph of `Canon.SurgeredRibbon.Labelled`, for directions chosen on the surgery
ribbons, `[(t; l)]` is its image under the functor of Reshetikhin and Turaev, and `s(l)` is
the product of the weights of the labels.

The functor of Reshetikhin and Turaev is `RibbonDiagramB.eval`, defined on expressions in
elementary graphs; a ribbon graph of the cube is evaluated through an expression whose drawing
`RibbonDiagramB.figure` is a ribbon diagram of its isotopy class.  The bracket is therefore
given as a relation between a ribbon diagram with surgery ribbons, directions on its surgery
ribbons, and a morphism.

## Main definitions

* `RibbonGraphB.ESRG.Rep.IsBracket.IsValue θ q f`: `f` is a value of the functor of
  Reshetikhin and Turaev on the isotopy class `q` of ribbon diagrams.
* `RibbonGraphB.ESRG.Rep.IsBracket.IsLabelling Λ c l`: the directions and labels `l` are the
  directions of the closed ribbons `Λ` with the label `c r` on the ribbon `r`.
* `RibbonGraphB.ESRG.Rep.IsBracket k θ L X R Λ f`: `f` is a value of the bracket.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

namespace RibbonGraphB

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {P : Set C}
  {S T : FreeMonoidalCategory (C × Bool)}

namespace ESRG.Rep

/-- The morphism `f` is a value of the functor of Reshetikhin and Turaev, with `θ` for twist, on
the isotopy class `q` of ribbon diagrams from the row `S` of signed colours to the row `T`:
some expression `D` in elementary graphs draws a ribbon diagram of the class `q`, and `f` is
the image of `D` under the functor. -/
def IsBracket.IsValue (θ : 𝟭 C ≅ 𝟭 C)
    (q : Quot (Diagram.Isomorphic (A := RibbonDiagramB.boundary S)
      (B := RibbonDiagramB.boundary T)))
    (f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) : Prop :=
  ∃ (D : RibbonDiagramB C S T)
    (E : Diagram (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)),
    E.figure = D.figure ∧ Quot.mk _ E = q ∧ RibbonDiagramB.eval θ D = f

omit [BraidedCategory C] [Preadditive C] in
/-- The directions and labels `l` on the surgery ribbons of `R` are the directions of the
family of closed ribbons `Λ`, with the label `c r` on the ribbon `r` of `Λ`: the points of the
closed ribbons of `l` are the points of the ribbons of `Λ`, with the same tangent and framing
directions, and a point of the ribbon `r` of `Λ` has the colour `c r`. -/
def IsBracket.IsLabelling {A B : Boundary C} {R : ESRG.Rep P A B} {L : Set C}
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (c : Fin Λ.graph.ribbons → C)
    (l : R.Labelling L) : Prop :=
  l.link.figure.1 = {z | ∃ (Y : C) (r : Fin Λ.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
    (z.1, z.2.1, z.2.2.1, Y) ∈ Λ.figure.1 ∧ z.1 = Λ.strand r s ∧ z.2.2.2 = c r}

/-- The morphism `f` is a value of the bracket `[t] = ∑_l s(l) [(t; l)]` of the extended
surgered ribbon graph `t` represented by the ribbon diagram with surgery ribbons `R`, from the
row `S` of signed colours to the row `T`, for the directions on the surgery ribbons given by
the closed ribbons `Λ`.

Here `C` is a braided category with duals, linear over the field `k`; `L` is the finite set
of the labels; the quantum dimension `dim a` is the trace of the identity of `a` with respect
to `θ`, as a scalar (`TensorCat.ribbonScalarDim`).

* `θ` is a ribbon structure (`TensorCat.IsRibbon`), so that the functor of Reshetikhin and
  Turaev takes equal values on isotopic diagrams; there is no bracket for any other `θ`.
* `X` is not zero and `X ^ 2 = ∑_{a ∈ L} (dim a) ^ 2`. The weight of a label is
  `s(a) = dim a / X`.
* `Λ` puts directions, and colours that play no role, on the surgery ribbons of `R`.
* The sum is over the assignments `c` of a label of `L` to every ribbon of `Λ`. For each,
  `(t; l)` is the labelled ribbon graph of `R` for the directions of `Λ` and the labels `c`,
  `[(t; l)]` is a value on it of the functor of Reshetikhin and Turaev, and `s(l)` is the
  product of the weights `s(c r)` over the ribbons `r` of `Λ`.

See more: standard textbooks
Convention: a relation on a representative `R` of `t` with directions `Λ` on its surgery ribbons; `[(t; l)]` is the image of an expression drawing `(t; l)` up to isotopy. Any `k`-linear ribbon category, any finite set `L` of labels with such an `X`; `dim a` is `0` when not a scalar. -/
def IsBracket (θ : 𝟭 C ≅ 𝟭 C) (L : Finset C) (X : k)
    (R : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T))
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T) : Prop :=
  TensorCat.IsRibbon θ ∧ X ≠ 0 ∧ X ^ 2 = ∑ a ∈ L, TensorCat.ribbonScalarDim k θ a ^ 2 ∧
    R.graph.IsSurgeryLink R.ribbons Λ ∧
    ∃ v : (Fin Λ.graph.ribbons → C) → (RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T),
      (∀ c ∈ Fintype.piFinset fun _ : Fin Λ.graph.ribbons => L,
        ∃ l : R.Labelling (L : Set C),
          IsBracket.IsLabelling Λ c l ∧ IsBracket.IsValue θ (R.labelled l) (v c)) ∧
      f = ∑ c ∈ Fintype.piFinset fun _ : Fin Λ.graph.ribbons => L,
        (∏ r, TensorCat.ribbonScalarDim k θ (c r) / X) • v c

end ESRG.Rep

end RibbonGraphB
