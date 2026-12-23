import Canon.Topology.VectorBundle.Trivialization
import Mathlib.LinearAlgebra.Projectivization.Basic

open Bundle Topology
open scoped LinearAlgebra.Projectivization

namespace Bundle

section OrthogonalComplement

variable {B : Type*} {E : B → Type*} [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)]

noncomputable def orthogonalComplement (S : ∀ b, Submodule ℝ (E b)) (b : B) : Submodule ℝ (E b) :=
  (S b)ᗮ

@[nolint unusedArguments]
def OrthogonalComplement (F : Type*) (S : ∀ b, Submodule ℝ (E b)) (b : B) : Type _ :=
  orthogonalComplement S b

variable {F : Type*} {S : ∀ b, Submodule ℝ (E b)} {F' : Type*}

noncomputable instance OrthogonalComplement.instNormedAddCommGroup (b : B) :
    NormedAddCommGroup (OrthogonalComplement F S b) := by
  unfold OrthogonalComplement; infer_instance

noncomputable instance OrthogonalComplement.instInnerProductSpace (b : B) :
    InnerProductSpace ℝ (OrthogonalComplement F S b) := by
  unfold OrthogonalComplement; infer_instance

def OrthogonalComplement.inclusion (x : TotalSpace F' (OrthogonalComplement F S)) :
    TotalSpace F E :=
  ⟨x.proj, by have v := x.snd; unfold OrthogonalComplement at v; exact v.1⟩

instance OrthogonalComplement.TotalSpace.topologicalSpace [TopologicalSpace (TotalSpace F E)] :
    TopologicalSpace (TotalSpace F' (OrthogonalComplement F S)) :=
  TopologicalSpace.induced OrthogonalComplement.inclusion inferInstance

end OrthogonalComplement

end Bundle

namespace Projectivization

variable (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]

instance quotientTopologicalSpace [TopologicalSpace V] : TopologicalSpace (ℙ K V) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid K V)))

abbrev Tautological (x : ℙ K V) : Type _ := x.submodule

def Tautological.inclusion (p : TotalSpace K (Tautological K V)) : ℙ K V × V :=
  (p.proj, (p.snd : V))

instance Tautological.TotalSpace.topologicalSpace [TopologicalSpace V] :
    TopologicalSpace (TotalSpace K (Tautological K V)) :=
  TopologicalSpace.induced (Tautological.inclusion K V) inferInstance

end Projectivization
