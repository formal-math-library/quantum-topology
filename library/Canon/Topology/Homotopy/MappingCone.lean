import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.UnitInterval


universe u v

open Set Metric unitInterval

inductive AdjunctionSpace.Rel {A X₀ X₁ : Type*} (i : A → X₁) (f : A → X₀) :
    X₀ ⊕ X₁ → X₀ ⊕ X₁ → Prop
  | glue (a : A) : AdjunctionSpace.Rel i f (.inr (i a)) (.inl (f a))

variable {A X₀ X₁ : Type*} [TopologicalSpace A] [TopologicalSpace X₀] [TopologicalSpace X₁]

abbrev AdjunctionSpace (i : C(A, X₁)) (f : C(A, X₀)) : Type _ :=
  Quot (AdjunctionSpace.Rel i f)

namespace AdjunctionSpace
variable {i : C(A, X₁)} {f : C(A, X₀)}

def inl : C(X₀, AdjunctionSpace i f) := ⟨fun x ↦ Quot.mk _ (.inl x), by fun_prop⟩

def inr : C(X₁, AdjunctionSpace i f) := ⟨fun x ↦ Quot.mk _ (.inr x), by fun_prop⟩

def desc {Z : Type*} [TopologicalSpace Z] (g₀ : C(X₀, Z)) (g₁ : C(X₁, Z))
    (h : ∀ a, g₁ (i a) = g₀ (f a)) : C(AdjunctionSpace i f, Z) :=
  ⟨Quot.lift (Sum.elim g₀ g₁) (by rintro _ _ ⟨a⟩; simp only [Sum.elim_inl, Sum.elim_inr, h]),
    continuous_quot_lift _ (by fun_prop)⟩

end AdjunctionSpace

namespace Topology
variable (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
  [CWSpace X] [CWSpace Y]

def CWProd.Cell (k : ℕ) : Type (max u v) :=
  Σ m : Fin (k + 1), RelCWComplex.cell (univ : Set X) m × RelCWComplex.cell (univ : Set Y) (k - m)

variable {X Y} in
def CWProd.cellMap {k : ℕ} (c : CWProd.Cell X Y k) (x : Fin k → ℝ) : X × Y :=
  (RelCWComplex.map c.1 c.2.1 fun a ↦ x ⟨a, by have := a.isLt; have := c.1.isLt; omega⟩,
    RelCWComplex.map (k - c.1) c.2.2 fun b ↦
      x ⟨c.1 + b, by have := b.isLt; have := c.1.isLt; omega⟩)

def CWProd : Type (max u v) := X × Y

instance CWProd.instTopologicalSpace : TopologicalSpace (CWProd X Y) :=
  ⨆ (k : ℕ) (c : CWProd.Cell X Y k),
    TopologicalSpace.coinduced
      (fun x : closedBall (0 : Fin k → ℝ) 1 ↦ (CWProd.cellMap c x : CWProd X Y)) inferInstance

end Topology

abbrev UnreducedCone (X : Type u) [TopologicalSpace X] : Type u :=
  AdjunctionSpace (⟨fun x ↦ (x, 0), by fun_prop⟩ : C(X, X × I))
    (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1}))

namespace UnreducedCone
variable (X : Type u) [TopologicalSpace X]

def vertex : UnreducedCone X := (AdjunctionSpace.inl : C(PUnit.{u + 1}, UnreducedCone X)) .unit

def mk : C(X × I, UnreducedCone X) := AdjunctionSpace.inr

end UnreducedCone

abbrev UnreducedSuspension (X : Type u) [TopologicalSpace X] : Type u :=
  AdjunctionSpace (⟨Sum.elim (fun x ↦ (x, 0)) (fun x ↦ (x, 1)), by fun_prop⟩ : C(X ⊕ X, X × I))
    (⟨Sum.map (fun _ ↦ .unit) (fun _ ↦ .unit), by fun_prop⟩ :
      C(X ⊕ X, PUnit.{u + 1} ⊕ PUnit.{u + 1}))

namespace UnreducedSuspension
variable (X : Type u) [TopologicalSpace X]

def south : UnreducedSuspension X := AdjunctionSpace.inl (.inl .unit)

def north : UnreducedSuspension X := AdjunctionSpace.inl (.inr .unit)

end UnreducedSuspension

namespace ContinuousMap
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

abbrev AttachingMappingCylinder (f : C(X, Y)) : Type (max u v) :=
  AdjunctionSpace (⟨fun x ↦ (x, 1), by fun_prop⟩ : C(X, X × I)) f

def AttachingMappingCylinder.proj (f : C(X, Y)) : C(f.AttachingMappingCylinder, Y) :=
  AdjunctionSpace.desc (.id Y) (f.comp ⟨Prod.fst, continuous_fst⟩) fun _ ↦ rfl

abbrev AttachingMappingCone (f : C(X, Y)) : Type (max u v) :=
  AdjunctionSpace ((UnreducedCone.mk X).comp ⟨fun x ↦ (x, 1), by fun_prop⟩) f

def AttachingMappingCone.incl (f : C(X, Y)) : C(Y, f.AttachingMappingCone) := AdjunctionSpace.inl

end ContinuousMap
