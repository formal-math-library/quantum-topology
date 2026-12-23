import Canon.Topology.ThreeManifold.HomologySphere.FiniteType
import Canon.Topology.ThreeManifold.HomologySphere.TwistSystem
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space
import Canon.NumberTheory.HabiroRing.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.PowerSeries.Exp

open TensorProduct CompletedTensorProduct

noncomputable section

namespace JacobiDiagram

open Classical in
def tensorWeight {ι R : Type*} [Fintype ι] [CommRing R] (f : ι → ι → ι → R) (Ω : ι → ι → R)
    (D : JacobiDiagram (.twist 0) Empty) : R :=
  ∑ c : D.ends → ι,
    let col : HalfEdge (.twist 0) Empty → Option ι := fun e =>
      if h : e ∈ D.ends then some (c ⟨e, h⟩) else none
    let idx : HalfEdge (.twist 0) Empty → ℕ := fun
      | .inner v k => 3 * v + k
      | _ => 0
    ∏ e ∈ D.ends,
      (match e with
        | .inner v k => if k = 0 then
            (match col (.inner v 0), col (.inner v 1), col (.inner v 2) with
              | some a, some b, some d => f a b d
              | _, _, _ => 0)
          else 1
        | _ => 1) *
      (if idx e < idx (D.pair e) then
        (match col e, col (D.pair e) with
          | some a, some b => Ω a b
          | _, _ => 0)
      else 1)

end JacobiDiagram

structure LieAlgebra.WeightMap (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L)
    (B : LinearMap.BilinForm K L) where
  nondegenerate : B.Nondegenerate
  toAlgHom : VacuumJacobiAlgebra K →ₐ[K] PowerSeries K
  map_diagram (D : JacobiDiagram (.twist 0) Empty) :
    toAlgHom (JacobiAlgebra.toCompletion K Empty
      (RingQuot.mkAlgHom K (JacobiDiagram.AlgRel K Empty) (FreeAlgebra.ι K D))) =
      PowerSeries.C (JacobiDiagram.tensorWeight (fun i j l => B ⁅b i, b j⁆ (b l))
        (LinearMap.BilinForm.toMatrix b B)⁻¹ D) * PowerSeries.X ^ D.degree
  coeff_congr (x y : VacuumJacobiAlgebra K) (n : ℕ) (h : x.1 (n + 1) = y.1 (n + 1)) :
    PowerSeries.coeff n (toAlgHom x) = PowerSeries.coeff n (toAlgHom y)

end
