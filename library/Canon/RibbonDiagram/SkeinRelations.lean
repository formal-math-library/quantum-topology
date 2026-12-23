import Canon.Lemmas.RibbonDiagram.Eval
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The skein relations of a linear ribbon category

Let `k` be a commutative ring and `C` a `k`-linear ribbon category: a `k`-linear braided
monoidal category with duals and a ribbon structure `θ`.  The coloured ribbon graphs between two
rows of signed colours, taken up to isotopy, are a basis of a free `k`-module.  The
Reshetikhin–Turaev evaluation of a graph depends on its isotopy class alone, and it extends to a
linear map `F` from this module to the morphisms between the objects of the two rows.  The skein
relations between the two rows are the kernel of `F`.

Graphs are given by their diagrams (`RibbonDiagramB`) and isotopy is
`RibbonDiagramB.IsotopicB`, as in `Canon.RibbonDiagram.Basic`.

## Main definitions

* `RibbonDiagramB.GraphClass X Y`: the isotopy classes of graphs from the row `X` to the row
  `Y`.
* `RibbonDiagramB.GraphSpan k X Y`: the free `k`-module on them.
* `RibbonDiagramB.GraphClass.eval hθ`: the evaluation of an isotopy class.
* `RibbonDiagramB.evalGraphSpan k hθ X Y`: its linear extension `F`.
* `RibbonDiagramB.skeinRelations k hθ X Y`: the skein relations between `X` and `Y`.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace RibbonDiagramB

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The isotopy classes of `C`-coloured ribbon graphs from the row `X` to the row `Y`: the
diagrams from `X` to `Y` modulo `RibbonDiagramB.IsotopicB`. -/
def GraphClass (X Y : FreeMonoidalCategory (C × Bool)) : Type (max u v) :=
  Quot (IsotopicB (C := C) (X := X) (Y := Y))

/-- The isotopy class of a diagram. -/
def GraphClass.mk {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    GraphClass X Y :=
  Quot.mk _ T

/-- The formal linear combinations, with coefficients in `k`, of `C`-coloured ribbon graphs from
the row `X` to the row `Y` up to isotopy: the free `k`-module on the isotopy classes of the
diagrams from `X` to `Y`. -/
abbrev GraphSpan (X Y : FreeMonoidalCategory (C × Bool)) : Type (max u v w) :=
  GraphClass X Y →₀ k

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The Reshetikhin–Turaev evaluation of an isotopy class of graphs from the row `X` to the row
`Y`, for a ribbon structure `θ`: the morphism `RibbonDiagramB.eval θ T` from the object of `X`
to the object of `Y`, for any diagram `T` of the class.  It does not depend on the diagram,
because isotopic diagrams have the same evaluation when `θ` is a ribbon structure. -/
def GraphClass.eval (hθ : TensorCat.IsRibbon θ) {X Y : FreeMonoidalCategory (C × Bool)} :
    GraphClass X Y → (obj X ⟶ obj Y) :=
  Quot.lift (RibbonDiagramB.eval θ) fun _ _ h => eval_eq_of_isotopic hθ h

variable [Preadditive C] [Linear k C]

/-- The linear extension `F` of the Reshetikhin–Turaev evaluation, for a ribbon structure `θ`:
the linear map from the free `k`-module on the isotopy classes of graphs from `X` to `Y` to the
morphisms from the object of `X` to the object of `Y` that sends the combination `∑ cᵢ [Tᵢ]` of
classes to `∑ cᵢ • F(Tᵢ)`. -/
def evalGraphSpan (hθ : TensorCat.IsRibbon θ) (X Y : FreeMonoidalCategory (C × Bool)) :
    GraphSpan k X Y →ₗ[k] (obj X ⟶ obj Y) :=
  Finsupp.linearCombination k (GraphClass.eval hθ)

/-- The skein relations between the rows of signed colours `X` and `Y`, for a `k`-linear ribbon
category: a `k`-linear braided monoidal category `C` with duals, with a tensor product that is
linear in each variable, and with a ribbon structure `θ`.

They form a submodule of the free `k`-module on the isotopy classes of `C`-coloured ribbon
graphs from `X` to `Y`: the kernel of the linear extension `F` of the Reshetikhin–Turaev
evaluation (`RibbonDiagramB.evalGraphSpan`).  So a combination `∑ cᵢ [Tᵢ]` of classes of graphs
is a skein relation exactly when `∑ cᵢ • F(Tᵢ) = 0` among the morphisms from the object of `X`
to the object of `Y`; the object of a row is the tensor product of its colours, with the dual
for every entry of sign `-`.

See more: gjs-finiteness-skein-modules p.15
See more: gjs-finiteness-skein-modules p.15
Convention: a ribbon graph in the cylinder over the disc is given by a diagram (`RibbonDiagramB`, drawn in the cube by `RibbonDiagramB.figure`) and isotopy by `RibbonDiagramB.IsotopicB`; rows are bracketed. -/
def skeinRelations [MonoidalPreadditive C] [MonoidalLinear k C] (hθ : TensorCat.IsRibbon θ)
    (X Y : FreeMonoidalCategory (C × Bool)) : Submodule k (GraphSpan k X Y) :=
  LinearMap.ker (evalGraphSpan k hθ X Y)

end RibbonDiagramB

end
