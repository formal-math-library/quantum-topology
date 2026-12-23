/-
The projector on the state space of a triangulated extended surface.
-/
import Canon.Lemmas.StringNet.ExtendedCylinderCells
import Canon.TuraevViro.Extended.StateVector

/-!
# The state space of a triangulated surface with coloured boundary circles

For a triangulated surface with marked boundary circles, closed by discs, and a colour of every
circle in the Drinfeld centre: the space `H` of the cell decomposition, the operator of the
cylinder over it, whose image is the space of the theory, and the maps induced by morphisms of
colours.

## Main definitions

* `TuraevViro.DiscClosure.space`: the state space `H`.
* `TuraevViro.cylinderOperator`, `TuraevViro.DiscClosure.projector`: the operator of the
  cylinder over an extended surface, and over a triangulated one.
* `TuraevViro.DiscClosure.colourMap`: the map induced by morphisms of colours.
-/

universe w v u t

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

open Classical in
/-- The operator `A` that the state sum of an extended manifold assigns to the cylinder `N × I` over
an extended surface `N`, in the product decomposition, with tubes over the discs and longitudes over
the marked points.  Its image is the space of the theory.

A vector with the labelling `l` goes to the state sum over the labellings `l'` of the top edges and
`κ` of the vertical edges: the contractions, along the vertical 2-cells, of the vectors `Z_RT(Γ̂)`
of the prisms and tubes, with the weights `(dim C)⁻¹` of a vertex, the dimension of `κ x` and the
square roots `r (l e)`, `r (l' e)` of the dimensions for the edges of the boundary
(`TuraevViro.Cylinder.cylinderOperator_tprod_eq_stateSum`).  There `dualGraph` is the graph `Γ̂`
dual to the boundary of a prism or tube (`TuraevViro.Cylinder.hasVertices_dualGraph`), and the dual
bases, for the value of two vertices joined by parallel strands (`verticalGraph`), are those of
`TuraevViro.Cylinder.exists_dualBases_verticalGraph`.

The surface is the combinatorial map `M`; a face `f` with `Y f = some y` is a disc coloured by `y`,
marked at the start of its first side.

See more: kirillov-balsam-turaev-viro-extended-tqft p.30
See more: standard textbooks
Convention: the field may have any characteristic; `Y f = none` is an ordinary 2-cell; the square roots `r` of the dimensions are an argument; the source's `dim C` is nonzero, and where it vanishes the operator is the default zero on a surface with a vertex. -/
noncomputable def cylinderOperator (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y :=
  (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
    (DirectSum.toModule k (E → SimpleClass C) (extendedStateSpace k C M o base Y) fun l =>
      ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
        ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
          (DirectSum.lof k (E → SimpleClass C)
              (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l' ∘ₗ
            discProject k M o base.1 Y (loopColour o (fun v => (κ v).out) fun e => (l e).out)
              (fun e => (l' e).out) ∘ₗ
            discLoopsTensor k M o base.1 Y (fun v => (κ v).out) fun e => (l e).out) :
      extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y)

end TuraevViro

namespace TuraevViro.DiscClosure

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v)

/-- The colours of the 2-cells: none on the triangles and `Y j` on the disc `j`. -/
abbrev colours (_S : DiscClosure K P v) (Y : ι → Center C) :
    K.OrdTriangle ⊕ ι → Option (Center C) :=
  Sum.elim (fun _ => none) fun j => some (Y j)

/-- The state space of the closed surface with discs coloured by `Y`. -/
noncomputable abbrev space (Y : ι → Center C) : ModuleCat.{max w v u} k :=
  extendedStateSpace k C S.toMap S.orientation S.base (S.colours Y)

open Classical in
/-- The summand of a labelling in the state space. -/
noncomputable abbrev include_ (Y : ι → Center C) (l : K.OrdEdge → SimpleClass C) :
    extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
        (fun e => (l e).out) →ₗ[k] S.space k Y :=
  DirectSum.lof k (K.OrdEdge → SimpleClass C)
    (fun l => extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
      fun e => (l e).out) l

/-- The operator of the cylinder over the surface with discs coloured by `Y`, whose image is the
space of the theory. -/
noncomputable abbrev projector (Y : ι → Center C)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    S.space k Y →ₗ[k] S.space k Y :=
  cylinderOperator k S.toMap S.orientation S.base (S.colours Y) r

open Classical in
/-- The map of state spaces induced by morphisms `g j : Y j ⟶ Y' j` of the colours: composition
at the leg of every disc.

See more: kirillov-balsam-turaev-viro-extended-tqft p.25
Convention: covariant in the colours: the morphism of `C` under a morphism of the centre is composed after a vector at the first factor of the word of a disc. -/
noncomputable def colourMap {Y Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j) :
    S.space k Y →ₗ[k] S.space k Y' :=
  DirectSum.toModule k (K.OrdEdge → SimpleClass C) (S.space k Y') fun l =>
    S.include_ k Y' l ∘ₗ
      discWordMapTensor k S.toMap S.orientation S.base.1 (Y := S.colours Y)
        (Y' := S.colours Y') (fun f => match f with | .inl _ => PUnit.unit | .inr j => g j)
        fun e => (l e).out

end TuraevViro.DiscClosure
