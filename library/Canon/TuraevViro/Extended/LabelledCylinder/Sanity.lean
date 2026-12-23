import Canon.Lemmas.FurtherNotions.TuraevViro.LabelledCylinder
import Canon.Lemmas.StringNet.ExtendedCylinderColour
import Canon.Lemmas.StringNet.ExtendedCylinderDualPair
import Canon.Lemmas.StringNet.ExtendedCylinderIdempotent
import Canon.Lemmas.StringNet.ExtendedCylinderUnit
import Canon.TuraevViro.Extended.LabelledCylinder
import Canon.TuraevViro.Extended.Projector

/-!
# Tests for the labelled cylinder over an extended surface

* Any dual pairs on the vertical 2-cells give the same vector.
* The sum of the vectors over all labellings, with the factors of vertices and edges, is the
  operator of the cylinder, and every such sum is a projector.
* Morphisms of the colours of the discs slide along the tubes.
* Over the empty surface it is the identity.
* On the sphere with one vertex, one edge and two faces or discs it is a number: the loop around
  the vertex gives its dimension and the crossings with the legs of the discs.
-/

namespace TuraevViro.LabelledCylinderSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB StringNet
open Autonomous TensorNetwork StateSum
open scoped TensorProduct

universe w v u t

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- **The cylinder.**  The operator of the cylinder over an extended surface is the state sum: over
all labellings of the top and of the vertical edges, the sum of the vectors of the labelled
cylinder, with the factors of the vertices and edges. -/
theorem cylinderOperator_comp_discLabelIncl (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}) (l : E → SimpleClass C) :
    cylinderOperator k M o base Y r ∘ₗ discLabelIncl k M o base Y l =
      (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
          ((∏ᶠ v, scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
            (discLabelIncl k M o base Y l' ∘ₗ labelledCylinder k M o base Y
              (fun e => (l e).out) (fun v => (κ v).out) fun e => (l' e).out) := by
  classical
  exact LinearMap.ext fun y => congrArg
    (fun z : extendedStateSpace k C M o base Y =>
      (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V • z)
    (DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
      ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) k l y)

/-- **The gluing of two cylinders.**  An operator that is on every labelling of the bottom the state
sum of the labelled cylinders, over the labellings of the top and of the vertical edges, is a
projector: a cylinder on top of a cylinder is a cylinder. -/
theorem comp_self_of_eq_sum_labelledCylinder [CharZero k] (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out})
    (P : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y)
    (hP : ∀ l : E → SimpleClass C, P ∘ₗ discLabelIncl k M o base Y l =
      (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
          ((∏ᶠ v, scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
            (discLabelIncl k M o base Y l' ∘ₗ labelledCylinder k M o base Y
              (fun e => (l e).out) (fun v => (κ v).out) fun e => (l' e).out)) :
    P ∘ₗ P = P := by
  have h : P = cylinderOperator k M o base Y r := discLabelIncl_hom_ext k M o base Y fun l y =>
    LinearMap.congr_fun
      ((hP l).trans (cylinderOperator_comp_discLabelIncl k M o base Y r l).symm) y
  rw [h]
  exact StringNet.cylinderOperator_comp_self k M o base Y r

/-- **The dual pairs.**  The contraction along the vertical 2-cells may be made with any dual pairs
`b e`, `b' e` of families of morphisms for the trace pairings. -/
theorem labelledCylinder_eq_sum [Fintype E] [DecidableEq E] (Y : F → Option (Center C))
    (X : E → C) (a : V → C) (X' : E → C) {ι : E → Type*} [∀ e, Fintype (ι e)]
    (b : ∀ e, ι e → (loopColour o a X e ⟶ X' e)) (b' : ∀ e, ι e → (X' e ⟶ loopColour o a X e))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k) (loopColour o a X e) (X' e))
      (b e) (b' e)) :
    labelledCylinder k M o base Y X a X' =
      (∑ s : ∀ e, ι e, PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
        (discMap (Y f) (listMap (fun d => signedMap (o.1 d) (b (M.edge d) (s (M.edge d)))
          (b' (M.edge d) (s (M.edge d)))) (walk M (base.1 f))))) ∘ₗ
        discLoopsTensor k M o base.1 Y a X :=
  congrArg (· ∘ₗ discLoopsTensor k M o base.1 Y a X)
    (discProject_eq_sum k M o base.1 base.2 Y (loopColour o a X) X' b b' hb)

/-- **The tubes.**  Morphisms of the colours slide along the tubes: the maps that they induce on the
spaces of the bottom and of the top commute with the vector of the cylinder. -/
theorem discWordMapTensor_comp_labelledCylinder {Y Y' : F → Option (Center C)}
    (h : ∀ f, DiscHom (Y f) (Y' f)) (X : E → C) (a : V → C) (X' : E → C) :
    discWordMapTensor k M o base.1 h X' ∘ₗ labelledCylinder k M o base Y X a X' =
      labelledCylinder k M o base Y' X a X' ∘ₗ discWordMapTensor k M o base.1 h X :=
  LinearMap.ext fun y =>
    (LinearMap.congr_fun (discWordMapTensor_comp_discProject k M o base.1 h _ _) _).trans
      (congrArg _ (LinearMap.congr_fun
        (discWordMapTensor_comp_discLoopsTensor k M o base.1 h _ _) y))

/-- **The empty surface.**  Over a surface without cells the cylinder is the identity. -/
theorem labelledCylinder_tprod_of_isEmpty [IsEmpty E] [IsEmpty F] (Y : F → Option (Center C))
    (X : E → C) (a : V → C) (X' : E → C) : ∀ x y, labelledCylinder k M o base Y X a X'
      (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k y := by
  intro x y
  unfold labelledCylinder discLoopsTensor discProject
  refine (congrArg _ (PiTensorProduct.map_tprod _ _)).trans ?_
  rw [finsum_unique]
  exact (PiTensorProduct.map_tprod _ _).trans
    (congrArg (PiTensorProduct.tprod k) (funext isEmptyElim))

open CombinatorialMapB in
/-- **A value.**  On the sphere with one vertex, one edge and two faces, let each face `f` be an
ordinary 2-cell, with `c f i = 1`, or a disc coloured by the unit object with a half-braiding whose
inverse at the dual of the object of every class `i` is `c f i` times the unit isomorphisms.  With
the label `l` at the bottom and the top and `κ` over the vertex, the cylinder is the multiplication
by `c 0 κ * c 1 κ * dim κ / dim l`. -/
theorem labelledCylinder_loopSphere (Y : Fin 2 → Option (Center C)) (c : Fin 2 → SimpleClass C → k)
    (hY : ∀ f, (Y f = none ∧ ∀ i, c f i = 1) ∨
      ∃ β : HalfBraiding (𝟙_ C), Y f = some ⟨𝟙_ C, β⟩ ∧ ∀ i : SimpleClass C,
        (β.β ((i.out)ᘁ)).inv = c f i • ((ρ_ ((i.out)ᘁ)).hom ≫ (λ_ ((i.out)ᘁ)).inv))
    (l κ : Fin 1 → SimpleClass C) :
    labelledCylinder k loopSphere loopSphereOrientation loopSphereBase Y (fun e => (l e).out)
        (fun v => (κ v).out) (fun e => (l e).out) =
      (c 0 (κ 0) * c 1 (κ 0) * scalarDim k (κ 0).out / scalarDim k (l 0).out) • LinearMap.id :=
  FurtherNotions.TuraevViro.discProject_comp_discLoopsTensor_loopSphere k Y c hY l κ

end TuraevViro.LabelledCylinderSanity
