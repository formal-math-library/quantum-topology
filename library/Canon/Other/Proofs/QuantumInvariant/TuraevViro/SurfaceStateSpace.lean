import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Manifold.Surface.PolygonGluing
import Canon.Other.Proofs.QuantumInvariant.SignedObject
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Prism
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The Turaev–Viro state space of a surface with labelled discs

For a surface glued from polygons, some of which are embedded discs with a marked corner and a
colour in the Drinfeld centre, the state space is the sum, over the labellings of the edges by
simple objects, of the tensor products over the polygons of the multiplicity spaces of their
sides. The state sum of the cylinder over the surface with the product decomposition is an
endomorphism of it; its image is the Turaev–Viro space of the extended theory.
-/

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Canon.TuraevViro

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C]
  {ι : Type} [DecidableEq ι] (J : ι → C) (G : PolygonGluing)

/-- Embedded discs in a glued surface: polygons, one for each member of `δ`, each with the side
that starts at its marked corner. All corners of all these polygons are different vertices and all
their sides lie on different edges, so the closed discs are embedded and disjoint.

-/
structure DiscMarking (δ : Type) where
  /-- The polygon of a disc and its side that starts at the marked corner. -/
  start : δ → Σ p : G.Face, Fin (G.numSides p)
  corners_injective : Function.Injective
    fun x : Σ a : δ, Fin (G.numSides (start a).1) => G.origin (G.side ⟨(start x.1).1, x.2⟩)
  edges_injective : Function.Injective
    fun x : Σ a : δ, Fin (G.numSides (start a).1) => (G.side ⟨(start x.1).1, x.2⟩).1

variable {G} {δ : Type} (D : DiscMarking G δ) (Y : δ → DrinfeldCenter C)

/-- The colour of a polygon, if it is one of the discs. -/
def DiscMarking.colour (p : G.Face) : Option (DrinfeldCenter C) :=
  (Function.partialInv (fun a => (D.start a).1) p).map Y

/-- The side at which the sides of a polygon begin to be listed: the marked one for a disc. -/
def DiscMarking.firstSide (p : G.Face) : G.Edge × Bool :=
  match Function.partialInv (fun a => (D.start a).1) p with
  | some a => G.side (D.start a)
  | none => G.side ⟨p, ⟨0, G.numSides_pos p⟩⟩

/-- The sides of a polygon, listed counterclockwise from the first one. -/
def DiscMarking.sides (p : G.Face) : List (G.Edge × Bool) :=
  (List.range (G.numSides p)).map fun j => (⇑G.next)^[j] (D.firstSide p)

omit [Preadditive C] [MonoidalCategory C] in
/-- Different discs are different polygons. -/
theorem DiscMarking.face_injective : Function.Injective fun a => (D.start a).1 := by
  intro a a' (h : (D.start a).1 = (D.start a').1)
  have key := @D.corners_injective ⟨a, ⟨0, G.numSides_pos _⟩⟩ ⟨a', ⟨0, G.numSides_pos _⟩⟩
    (by simp only; congr 2; exact Sigma.ext h ((Fin.heq_ext_iff (congrArg G.numSides h)).2 rfl))
  exact congrArg Sigma.fst key

omit [Preadditive C] [RightRigidCategory C] [PivotalCategory C] in
/-- The colour of a disc is the one given for it. -/
@[simp]
theorem DiscMarking.colour_start (a : δ) : D.colour Y (D.start a).1 = some (Y a) := by
  simp [DiscMarking.colour, Function.partialInv_left D.face_injective a]

omit [Preadditive C] [RightRigidCategory C] [PivotalCategory C] in
/-- A polygon that is not a disc has no colour. -/
theorem DiscMarking.colour_of_forall_ne {p : G.Face} (h : ∀ a, (D.start a).1 ≠ p) :
    D.colour Y p = none := by
  simp [DiscMarking.colour, Function.partialInv, dif_neg (not_exists.2 h)]

omit [Preadditive C] [MonoidalCategory C] in
/-- The sides of a disc begin at its marked one. -/
theorem DiscMarking.firstSide_start (a : δ) : D.firstSide (D.start a).1 = G.side (D.start a) := by
  rw [DiscMarking.firstSide, Function.partialInv_left D.face_injective a]

omit [Preadditive C] [MonoidalCategory C] in
/-- The first side listed is a side of the polygon. -/
theorem DiscMarking.exists_firstSide (p : G.Face) : ∃ i, D.firstSide p = G.side ⟨p, i⟩ := by
  by_cases h : ∃ a, (D.start a).1 = p
  · obtain ⟨a, rfl⟩ := h
    exact ⟨_, D.firstSide_start a⟩
  · exact ⟨⟨0, G.numSides_pos p⟩, by simp [DiscMarking.firstSide, Function.partialInv, dif_neg h]⟩

/-- The object on an oriented edge under a labelling: the label, or its dual if the orientation is
reversed. -/
abbrev sideObject (l : G.Edge → ι) (d : G.Edge × Bool) : C :=
  signedObject (J (l d.1), d.2)

/-- The object whose invariants are the states of a polygon: the colour, for a disc, followed by
the objects on the sides counterclockwise, for a disc from the marked corner.


-/
abbrev polygonObject (l : G.Edge → ι) (p : G.Face) : C :=
  withTube (D.colour Y p) (tensorList (sideObject J l) (D.sides p))

/-- The states of a labelled surface: the tensor product over the polygons of the invariants of
their objects.

-/
abbrev LabelledStateSpace (l : G.Edge → ι) : Type _ :=
  PiTensorProduct k fun p : G.Face => 𝟙_ C ⟶ polygonObject J D Y l p

/-- The Turaev–Viro state space of a surface glued from polygons with discs coloured by objects
of the Drinfeld centre: over all labellings of the edges by simple objects, the tensor product
over the polygons of the morphisms from the unit to the colour, for a disc, times the tensor
product of the labels of the sides read counterclockwise, for a disc from the marked corner.


-/
@[nolint unusedArguments]
abbrev StateSpace [Finite ι] (_hJ : IsCompleteSimpleFamily k J) : Type _ :=
  ∀ l : G.Edge → ι, LabelledStateSpace k J D Y l

/-- The crossing of a side by the strand of a vertical edge, given the states of the rectangles
over the edges. -/
def sideCrossing (l l' : G.Edge → ι) (c : G.Vertex → ι)
    (a : ∀ e, J (l e) ⊗ J (c (G.origin (e, false))) ⟶ J (c (G.origin (e, true))) ⊗ J (l' e))
    (b : ∀ e, J (c (G.origin (e, true))) ⊗ J (l' e) ⟶ J (l e) ⊗ J (c (G.origin (e, false)))) :
    ∀ d : G.Edge × Bool, sideObject J l d ⊗ J (c (G.origin (G.reverse d))) ⟶
      J (c (G.origin d)) ⊗ sideObject J l' d
  | (e, true) => a e
  | (e, false) => turnCrossing (b e)

/-- The map of the prism over a polygon, for given labels of the vertical edges and states of the
rectangles. -/
def prismMap (l l' : G.Edge → ι) (c : G.Vertex → ι)
    (a : ∀ e, J (l e) ⊗ J (c (G.origin (e, false))) ⟶ J (c (G.origin (e, true))) ⊗ J (l' e))
    (b : ∀ e, J (c (G.origin (e, true))) ⊗ J (l' e) ⟶ J (l e) ⊗ J (c (G.origin (e, false))))
    (p : G.Face) :
    (𝟙_ C ⟶ polygonObject J D Y l p) →ₗ[k] (𝟙_ C ⟶ polygonObject J D Y l' p) :=
  let i := c (G.origin (D.firstSide p))
  closeLoop k (J i) (crossTube (D.colour Y p)
    (crossSides J (fun d => c (G.origin d)) (fun d => c (G.origin (G.reverse d)))
        (sideObject J l) (sideObject J l') (sideCrossing J l l' c a b) i (D.sides p) ≫
      labelHom J _ i ▷ tensorList (sideObject J l') (D.sides p)))

variable [IsFiniteSemisimpleSpherical k C]

/-- The sum of the product decomposition of the cylinder over the states of the interior
rectangles, for given labels of the bottom, the top and the vertical edges. -/
def cylinderTerm (l l' : G.Edge → ι) (c : G.Vertex → ι) :
    LabelledStateSpace k J D Y l →ₗ[k] LabelledStateSpace k J D Y l' :=
  pairingContraction
    (fun e : G.Edge => StateSum.homTracePairing k
      (J (l e) ⊗ J (c (G.origin (e, false)))) (J (c (G.origin (e, true))) ⊗ J (l' e)))
    (fun _ => StateSum.homTracePairing_flip_bijective k _ _)
    (fun a b => PiTensorProduct.map (prismMap k J D Y l l' c a b))

variable [Fintype ι] (hJ : IsCompleteSimpleFamily k J)

/-- The Turaev–Viro operator of the cylinder `Σ × [0, 1]` with the product cell decomposition on
the state space: the sum over the labels of the vertical edges of the contraction of the prisms,
with weight `D⁻²` for each vertex, `d` for each vertical edge and `d^(1/2)` for each edge of
either end.


-/
def cylinderOperator (s : {s : ι → k // ∀ i, s i ^ 2 = qdim k (J i)}) :
    StateSpace k J D Y hJ →ₗ[k] StateSpace k J D Y hJ :=
  LinearMap.pi fun l' => ∑ l, ∑ c : G.Vertex → ι,
    ((StateSum.categoryDimension k J hJ)⁻¹ ^ Fintype.card G.Vertex *
        (∏ v, qdim k (J (c v))) * ∏ e, (s.1 (l e) * s.1 (l' e))) •
      (cylinderTerm k J D Y l l' c).comp (LinearMap.proj l)

/-- The Turaev–Viro space of a surface with coloured embedded discs: the image of the operator
of the cylinder over it.


-/
def space (s : {s : ι → k // ∀ i, s i ^ 2 = qdim k (J i)}) :
    Submodule k (StateSpace k J D Y hJ) :=
  LinearMap.range (cylinderOperator k J D Y hJ s)

end Canon.TuraevViro
