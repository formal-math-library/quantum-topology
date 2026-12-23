import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.Geometry.Manifold.Teichmuller.Basic
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.RingTheory.FilteredAlgebra.AssociatedGraded
import Mathlib.Combinatorics.Graph.Basic
import Canon.Skein.CharacterVariety.Reduced
import Canon.Skein.CharacterVariety.Trace
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Subpath
import Mathlib.Topology.VectorBundle.Riemannian
import Canon.Skein.Cluster.Ensemble.ModularGroup
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Ribbon

noncomputable section

open Set unitInterval Filter Topology

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

universe u

structure CombinatorialMap where
  H : Type
  [fintype : Fintype H]
  [decEq : DecidableEq H]
  rot : Equiv.Perm H
  opp : Equiv.Perm H
  opp_opp : ∀ h, opp (opp h) = h
  opp_ne : ∀ h, opp h ≠ h

attribute [instance] CombinatorialMap.fintype CombinatorialMap.decEq

namespace CombinatorialMap

variable (Γ : CombinatorialMap) {S : Type u} [TopologicalSpace S] (o : DiscOrientation S)

def facePerm : Equiv.Perm Γ.H := Γ.opp.trans Γ.rot.symm

def Edge : Type := Quotient (Equiv.Perm.SameCycle.setoid Γ.opp)

def edge (h : Γ.H) : Γ.Edge := Quotient.mk _ h

abbrev Marking : Type := Γ.Edge ≃ Fin (Nat.card Γ.Edge)

inductive StripRel : (Σ _ : Γ.H, I × Ico (0 : ℝ) 1) → (Σ _ : Γ.H, I × Ico (0 : ℝ) 1) → Prop
  | edge (h : Γ.H) (x : I) : StripRel ⟨h, x, 0⟩ ⟨Γ.opp h, σ x, 0⟩
  | face (h : Γ.H) (y : Ico (0 : ℝ) 1) : StripRel ⟨h, 1, y⟩ ⟨Γ.facePerm h, 0, y⟩

def surface : Type := Quot Γ.StripRel

instance : TopologicalSpace Γ.surface := inferInstanceAs (TopologicalSpace (Quot Γ.StripRel))

def stripPoint (h : Γ.H) (x : I) (y : Ico (0 : ℝ) 1) : Γ.surface := Quot.mk _ ⟨h, x, y⟩

def IsOrientedEmbedding (e : Γ.surface ≃ₜ S) : Prop :=
  ∀ h, (⟨fun p => e (Γ.stripPoint h ⟨(1 + p.1) / 3, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
    ⟨(1 + p.2) / 3, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩), e.continuous.comp
      (continuous_quot_mk.comp (continuous_sigmaMk.comp (by fun_prop)))⟩ : C(I × I, S)) ∈ o.discs

abbrev dual : CombinatorialMap := { Γ with rot := Γ.facePerm }

abbrev triangleRefine : CombinatorialMap :=
  have hinv : Function.Involutive fun p : Γ.H × Fin 3 =>
      ![(Γ.opp p.1, 0), (Γ.rot p.1, 2), (Γ.rot.symm p.1, 1)] p.2 := fun ⟨h, k⟩ => by
    fin_cases k <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply, Γ.opp_opp]
  { H := Γ.H × Fin 3, rot := Equiv.prodCongrRight fun _ => Equiv.addRight 1, opp := hinv.toPerm,
    opp_opp := hinv, opp_ne := fun ⟨h, k⟩ => by
      fin_cases k <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Function.Involutive.coe_toPerm, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, ne_eq, Prod.mk.injEq, Γ.opp_ne, Fin.reduceEq,
          and_true, and_false, not_false_eq_true] }

def triangleArrow (h : Γ.H) : Γ.triangleRefine.H := (Γ.rot h, 2)

end CombinatorialMap

namespace RiemannSurface

def holeModel (r : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨{z | r < ‖z‖ ∧ ‖z‖ < 1},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

def IsHoleNbhd (r : Ico (0 : ℝ) 1) (U : TopologicalSpace.Opens X) : Prop :=
  ∃ φ : Biholomorph U (holeModel r), Tendsto (fun z => (φ.toEquiv.symm z : X))
    (comap (fun z : holeModel r => ‖(z : ℂ)‖) (𝓝 (r : ℝ))) (cocompact X)

def IsPunctureNbhd (U : TopologicalSpace.Opens X) : Prop := IsHoleNbhd 0 U

end RiemannSurface
