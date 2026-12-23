import Canon.Other.Proofs.QuantumInvariant.StateSum.Contraction
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.CylinderDecomposition

/-!
# The Turaev–Viro state sum of a cylinder between two cell decompositions

A cylinder over a surface, with any cell decomposition that is one given decomposition at the
bottom and another at the top, gives a map between the two state spaces: each 3-cell gives the
number of its flattened boundary, the interior 2-cells are summed over dual bases, and the labels
of the interior edges are summed with the weights of the vertices and edges. The formula only
uses the incidences of the cells, so it is first written for those alone.
-/

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Canon.TuraevViro

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ι : Type} (J : ι → C)

/-- The product of a relabelled word is the product of the word under the composite labelling. -/
theorem endsObject_map {α β : Type} (F : β → C) (g : α → β) :
    ∀ L : List (TangleEnd α), endsObject F (L.map fun a => (g a.1, a.2)) = endsObject (F ∘ g) L
  | [] => rfl
  | a :: L => congrArg (endObject (F ∘ g) a ⊗ ·) (endsObject_map F g L)

variable [PivotalCategory C] [Preadditive C] {G G' : PolygonGluing}

omit [PivotalCategory C] [Preadditive C] in
/-- Without discs the object of a polygon is the product of its sides. -/
theorem polygonObject_empty (Y : Empty → DrinfeldCenter C) (l : G.Edge → ι) (p : G.Face) :
    polygonObject J (default : DiscMarking G Empty) Y l p = endsObject (J ∘ l) (polygonSides G p) := by
  have h : (default : DiscMarking G Empty).colour Y p = none := by
    unfold DiscMarking.colour
    cases Function.partialInv (fun a => ((default : DiscMarking G Empty).start a).1) p with
    | none => rfl
    | some a => exact a.elim
  unfold polygonObject
  rw [h]
  rfl

namespace CylinderStateSum

variable {E F Cell : Type} (inner : F → List (TangleEnd ((E ⊕ G.Edge) ⊕ G'.Edge)))

variable (G G') in
/-- The sides of a 2-cell in its own orientation: a bottom, interior or top one. -/
def sides : (G.Face ⊕ F) ⊕ G'.Face → List (TangleEnd ((E ⊕ G.Edge) ⊕ G'.Edge)) :=
  Sum.elim (Sum.elim (bottomSides G G' E) inner) (topSides G G' E)

variable {J}

/-- The labelling of all edges made of a labelling of the bottom, the interior and the top. -/
abbrev label (l : G.Edge → ι) (m : E → ι) (l' : G'.Edge → ι) : (E ⊕ G.Edge) ⊕ G'.Edge → C :=
  J ∘ Sum.elim (Sum.elim m l) l'

variable {l : G.Edge → ι} {m : E → ι} {l' : G'.Edge → ι}

/-- The states of the 2-cells in both orientations, read as states of the oriented 2-cells of
the boundaries of the 3-cells. -/
def boundaryStates (x : ∀ s, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner s))
    (y : ∀ s, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (reverseEnds (sides G G' inner s))) :
    ∀ o, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (boundaryWord G G' inner o)
  | .inl (.inl p) => x (.inl (.inl p))
  | .inl (.inr f) => x (.inl (.inr f))
  | .inr (.inl f) => y (.inl (.inr f))
  | .inr (.inr p) => y (.inr p)

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleSpherical k C] (Y : Empty → DrinfeldCenter C)

/-- A state of a bottom polygon read with the labels of all edges. -/
def bottomState (p : G.Face) :
    (𝟙_ C ⟶ polygonObject J (default : DiscMarking G Empty) Y l p) →ₗ[k]
      (𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner (.inl (.inl p)))) :=
  Linear.rightComp k (𝟙_ C) (eqToHom ((polygonObject_empty J Y l p).trans
    (endsObject_map (label (J := J) l m l') (fun e => Sum.inl (Sum.inr e)) _).symm))

/-- A state of a top polygon read with the labels of the top alone. -/
def topState (p : G'.Face) :
    (𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner (.inr p))) →ₗ[k]
      (𝟙_ C ⟶ polygonObject J (default : DiscMarking G' Empty) Y l' p) :=
  Linear.rightComp k (𝟙_ C) (eqToHom ((endsObject_map (label (J := J) l m l') Sum.inr _).trans
    (polygonObject_empty J Y l' p).symm))

variable [Fintype Cell] (boundary : Cell → SphereFlattening (boundaryWord G G' inner) [])

variable (J) in
/-- The summand at given states `x` and dual states `y` of the 2-cells: the product of the numbers
of the 3-cells, times the pairings of the given states of the bottom with the dual states there,
times the states of the top. -/
def summand (l : G.Edge → ι) (m : E → ι) (l' : G'.Edge → ι)
    (x : ∀ s, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner s))
    (y : ∀ s, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (reverseEnds (sides G G' inner s))) :
    LabelledStateSpace k J (default : DiscMarking G Empty) Y l →ₗ[k]
      LabelledStateSpace k J (default : DiscMarking G' Empty) Y l' :=
  (∏ c, (boundary c).number (label (J := J) l m l') k (boundaryStates inner x y)) •
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k G.Face k).compLinearMap fun p =>
        ((statePairing (label (J := J) l m l') k (sides G G' inner (.inl (.inl p)))).flip
          (y (.inl (.inl p)))).comp (bottomState inner k Y p))).smulRight
      (PiTensorProduct.tprod k fun p => topState inner k Y p (x (.inr p)))

variable [Fintype F]

variable (J) in
/-- The term of the state sum of the cylinder at given labels of all edges: over dual bases at
every 2-cell, the product of the numbers of the 3-cells, times the bottom states paired with the
given ones, times the top states. -/
def labelledTerm (l : G.Edge → ι) (m : E → ι) (l' : G'.Edge → ι) :
    LabelledStateSpace k J (default : DiscMarking G Empty) Y l →ₗ[k]
      LabelledStateSpace k J (default : DiscMarking G' Empty) Y l' :=
  pairingContraction
    (fun s => statePairing (label (J := J) l m l') k (sides G G' inner s))
    (fun _ => statePairing_flip_bijective _ k _)
    (summand J inner k Y boundary l m l')

variable [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

variable (J) in
/-- The state sum of cells with given incidences and `n` interior vertices: the sum over the
labels of the interior edges of the contraction of the numbers of the 3-cells over dual bases at
the 2-cells, weighted by `D⁻²` for each interior vertex and `D⁻¹` for each boundary one, by `d`
for each interior edge and by `d^(1/2)` for each boundary one. -/
def stateSum (n : ℕ) (hJ : IsCompleteSimpleFamily k J)
    (D : {D : k // D ^ 2 = StateSum.categoryDimension k J hJ})
    (s : {s : ι → k // ∀ i, s i ^ 2 = qdim k (J i)}) :
    StateSpace k J (default : DiscMarking G Empty) Y hJ →ₗ[k]
      StateSpace k J (default : DiscMarking G' Empty) Y hJ :=
  LinearMap.pi fun l' => ∑ l, ∑ m : E → ι,
    ((StateSum.categoryDimension k J hJ)⁻¹ ^ n *
        D.1⁻¹ ^ (Fintype.card G.Vertex + Fintype.card G'.Vertex) *
        (∏ e, qdim k (J (m e))) * ((∏ e, s.1 (l e)) * ∏ e, s.1 (l' e))) •
      (labelledTerm J inner k Y boundary l m l').comp (LinearMap.proj l)

end CylinderStateSum

variable {S : Type t} [TopologicalSpace S] {o : SurfaceOrientation S} {Δ Δ' : CellDecomposition o}

/-- The Turaev–Viro operator of a decomposed cylinder between the state spaces of its two ends:
the state sum of its cells, weighted by `D⁻²` for each interior vertex and `D⁻¹` for each boundary
one, by `d` for each interior edge and by `d^(1/2)` for each boundary one.


-/
def CylinderDecomposition.operator (W : CylinderDecomposition Δ Δ')
    (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteSemisimpleSpherical k C] (Y : Empty → DrinfeldCenter C) [Fintype ι] [DecidableEq ι]
    (hJ : IsCompleteSimpleFamily k J)
    (D : {D : k // D ^ 2 = StateSum.categoryDimension k J hJ})
    (s : {s : ι → k // ∀ i, s i ^ 2 = qdim k (J i)}) :
    StateSpace k J (default : DiscMarking Δ.gluing Empty) Y hJ →ₗ[k]
      StateSpace k J (default : DiscMarking Δ'.gluing Empty) Y hJ :=
  CylinderStateSum.stateSum J W.innerSides k Y W.boundary (Fintype.card W.InnerVertex) hJ D s

end Canon.TuraevViro
