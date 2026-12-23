import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.LoopGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.VertexColour
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Invariants

/-!
# The components of a string net of the annulus

The colours of a boundary value, read by increasing angle, form a line of ends. A morphism from
this line beside a colour `X` to `X` beside the line of a second value is bent to a colour of the
vertex with a loop round the annulus, and the class of that net depends linearly on it.

## Main definitions

* `Canon.StringNet.LoopNet.valueEnds`: the line of ends of a boundary value.
* `Canon.StringNet.bendEnds`: morphisms between lines as vectors of the bent line.
* `Canon.StringNet.LoopNet.loopColour`: components as colours of the vertex with a loop.
* `Canon.StringNet.LoopNet.componentNet`: components as classes of string nets.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

open TuraevViro

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Lines whose ends stand entry by entry for the same objects stand for the same object. -/
theorem endsObject_eq_of_map_eq : ∀ {L L' : List (TangleEnd C)},
    L.map (endObject id) = L'.map (endObject id) → endsObject id L = endsObject id L'
  | [], [], _ => rfl
  | a :: L, [], h => by simp at h
  | [], a :: L, h => by simp at h
  | a :: L, b :: L', h => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    exact congrArg₂ (· ⊗ ·) h₁ (endsObject_eq_of_map_eq h₂)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The reversed word, entry by entry. -/
theorem reverseEnds_eq_reverse_map {κ : Type*} : ∀ L : List (TangleEnd κ),
    reverseEnds L = L.reverse.map TangleEnd.flip
  | [] => rfl
  | a :: L => by simp [reverseEnds, reverseEnds_eq_reverse_map L]

variable [PivotalCategory C]

/-- A line is a dual of the reversed line, on either side. -/
@[implicit_reducible]
def endsPairingReverse (L : List (TangleEnd C)) :
    ExactPairing (endsObject id L) (endsObject id (reverseEnds L)) :=
  letI := endsPairing id (reverseEnds L)
  exactPairingCongrLeft (eqToIso (congrArg (endsObject id)
    (by simp [reverseEnds_eq_reverse_map, List.map_reverse, Function.comp_def] :
      L = reverseEnds (reverseEnds L))))

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Morphisms between two lines are the vectors of the second line followed by the reversed
first. -/
def bendEnds (L M : List (TangleEnd C)) :
    (endsObject id L ⟶ endsObject id M) ≃ₗ[k] (𝟙_ C ⟶ endsObject id (M ++ reverseEnds L)) :=
  letI := endsPairingReverse L
  ((Linear.homCongr k (λ_ (endsObject id L)).symm (Iso.refl (endsObject id M))).trans
    (HomFinrank.tensorRightLinearEquiv k (𝟙_ C) (endsObject id L)
      (endsObject id (reverseEnds L)) (endsObject id M))).trans
    (Linear.homCongr k (Iso.refl (𝟙_ C))
      (tensorListAppendIso (endObject id) M (reverseEnds L)).symm)

namespace LoopNet

variable (V W : BoundaryValue Circle C)

/-- The colours of a boundary value by increasing angle, as ends. -/
def valueEnds : List (TangleEnd C) := List.ofFn fun i => (V.colour (angleOrder V i), true)

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The colours round the vertex stand for the bent line of a component. -/
theorem endsObject_loopEnds (X : C) :
    endsObject id ((((X, true) : TangleEnd C) :: valueEnds W) ++
        reverseEnds (valueEnds V ++ [(X, true)])) = endsObject id (loopEnds V W X) :=
  endsObject_eq_of_map_eq (by
    simp [reverseEnds_eq_reverse_map, valueEnds, loopEnds, halfList, List.map_ofFn,
      Function.comp_def, TangleEnd.flip, endObject, signedObject, arcColour]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    refine congrArg (fun j => (V.colour (angleOrder V j))ᘁ) (Fin.ext ?_)
    simp only [Fin.val_rev]
    omega)

/-- A component as the colour of the vertex of the net with a loop. -/
def loopColour (X : C) :
    (endsObject id (valueEnds V) ⊗ X ⟶ X ⊗ endsObject id (valueEnds W)) ≃ₗ[k]
      (𝟙_ C ⟶ endsObject id (loopEnds V W X)) :=
  ((Linear.homCongr k
      (whiskerLeftIso _ (tensorListSingletonIso (endObject id) ((X, true) : TangleEnd C)).symm ≪≫
        (tensorListAppendIso (endObject id) (valueEnds V) [((X, true) : TangleEnd C)]).symm)
      (Iso.refl (endsObject id (((X, true) : TangleEnd C) :: valueEnds W)))).trans
    (bendEnds k (valueEnds V ++ [(X, true)]) ((X, true) :: valueEnds W))).trans
    (Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (endsObject_loopEnds V W X)))

/-- The class of the net with a loop is linear in the colour of its vertex. -/
theorem toSpace_loopGraph_linear (X : C) (a b : k)
    (φ ψ : 𝟙_ C ⟶ endsObject id (loopEnds V W X)) :
    toSpace k _ annulus _ (loopGraph V W X (a • φ + b • ψ)) =
      a • toSpace k _ annulus _ (loopGraph V W X φ) + b • toSpace k _ annulus _
          (loopGraph V W X ψ) :=
  toSpace_withColours_linear k (loopGraph V W X 0)
    (φ := (loopGraph V W X (a • φ + b • ψ)).vertexColour)
    (ψ := (loopGraph V W X φ).vertexColour) (χ := (loopGraph V W X ψ).vertexColour)
    (node X 0) a b (by simp [loopGraph, loopData, GraphData.ofFintype]; rfl)
    (fun u hu => absurd (eq_node X 0 u) hu) (fun u hu => absurd (eq_node X 0 u) hu)

/-- A component as a string net of the annulus. -/
def componentNet (X : C) :
    (endsObject id (valueEnds V) ⊗ X ⟶ X ⊗ endsObject id (valueEnds W)) →ₗ[k]
      AnnulusSpace k V W where
  toFun G := toSpace k _ annulus _ (loopGraph V W X (loopColour k V W X G))
  map_add' G H := by
    have := toSpace_loopGraph_linear k V W X 1 1 (loopColour k V W X G) (loopColour k V W X H)
    simp only [one_smul] at this
    rw [map_add, this]
  map_smul' c G := by
    have := toSpace_loopGraph_linear k V W X c 0 (loopColour k V W X G) (loopColour k V W X G)
    simp only [zero_smul, add_zero] at this
    rw [map_smul, this, RingHom.id_apply]

end LoopNet

end Canon.StringNet
