import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Braided
import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# Lyubashenko's link invariant of the modules over a ribbon Hopf algebra

The coend of the category of finite-dimensional modules is the dual space of the algebra, with
matrix coefficients as the universal maps. The morphism of a bottom tangle in the ribbon category
factors through it, and at an invariant element it gives a number of the link that is the closure.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

namespace FinDimModule

/-- The matrix coefficient `h ↦ (h • η) x` of the dual of `X` at a functional and a vector. -/
def dualCoefficient (X : FinDimModule k H) (η : Module.Dual k X) (x : X) : H →ₗ[k] k :=
  η ∘ₗ X.action.toLinearMap.flip x ∘ₗ HopfAlgebra.antipode k

/-- The element `η₁ ⊗ x₁ ⊗ … ⊗ ηₙ ⊗ xₙ` at the bottom line of a bottom tangle coloured by `X`. -/
def pairsVector (X : FinDimModule k H) : ∀ {n : ℕ}, (Fin n → Module.Dual k X) → (Fin n → X) →
    (endsObject (fun _ : Unit => X) (BottomTangleDiagram.bottomEnds n) : FinDimModule k H)
  | 0, _, _ => (1 : k)
  | _ + 1, η, x => η 0 ⊗ₜ[k] (x 0 ⊗ₜ[k] pairsVector X (fun i => η i.succ) fun i => x i.succ)

end FinDimModule

/-- An element of the coend is invariant, a morphism from the unit to it, when its functional `σ`
has `σ (x y) = σ (y S² x)`. -/
def IsInvariantCoendElement (σ : H →ₗ[k] k) : Prop :=
  ∀ x y : H, σ (x * y) = σ (y * HopfAlgebra.antipode k (HopfAlgebra.antipode k x))

/-- The braided antipode of the coend, transposed to the algebra:
`x ↦ v⁻¹ G⁻¹ ∑ S (x b) a` for `R = ∑ a ⊗ b` and the balanced element `G`. -/
def coendAntipodeDual {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) : H →ₗ[k] H :=
  LinearMap.mulLeft k ((hv.isUnit.unit⁻¹ : Hˣ) * HopfAlgebra.antipode k (balancedElement hv)) ∘ₗ
    LinearMap.mul' k H ∘ₗ TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id ∘ₗ
    LinearMap.mulRight k (tensorFlip k R) ∘ₗ (TensorProduct.mk k H H).flip 1

open FinDimModule in
/-- `z` is the number of the bottom tangle diagram `T` at `σ`: the morphism of `T` in the ribbon
category of modules factors, on matrix coefficients, through a multilinear form on the coend, the
space of functionals on the finite-dimensional `H`, and `z` is the value of that form at `σ, …, σ`
for the invariant element `σ`.


-/
def IsTangleCoendValue [FiniteDimensional k H] {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)
    (σ : H →ₗ[k] k) {n : ℕ} (T : BottomTangleDiagram n) (z : k) : Prop :=
  letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
  letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  letI := FinDimModule.ribbonCategory hv
  IsInvariantCoendElement σ ∧ ∃ Φ : MultilinearMap k (fun _ : Fin n => H →ₗ[k] k) k,
    (∀ (X : FinDimModule k H) (η : Fin n → Module.Dual k X) (x : Fin n → X),
      Φ (fun i => dualCoefficient X (η i) (x i)) =
        (T.diagram.eval (fun _ : Unit => X) (SlicedTangle.noCouponMap _)).hom.hom.hom
          (pairsVector X η x)) ∧
    Φ (fun _ => σ) = z

/-- Lyubashenko's invariant `τ (L, σ)` of a framed link, as a relation: `σ` is an invariant element
of the coend fixed by its antipode, and some bottom tangle whose closure draws `L` with the
blackboard framing has the number `z` at `σ`.


-/
def IsLyubashenkoLinkValue [FiniteDimensional k H] {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement R v) (σ : H →ₗ[k] k) (L : SpatialFramedLink) (z : k) : Prop :=
  σ ∘ₗ coendAntipodeDual hv = σ ∧ ∃ (n : ℕ) (T : BottomTangleDiagram n),
    (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L ∧
      IsTangleCoendValue hv σ T z

end Canon

end
