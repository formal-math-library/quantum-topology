import Canon.Topology.Homotopy.MappingCone
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Category.TopCat.Sphere


universe u v

open Set CategoryTheory unitInterval AlgebraicTopology

namespace ContinuousMap
variable {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X]

abbrev MappingCylinderRel (f : C(Z, X)) (A : Set Z) : Type u :=
  Quot fun p q : f.AttachingMappingCylinder ↦
    ∃ a ∈ A, ∃ t : I, p = AdjunctionSpace.inr (a, t) ∧ q = AdjunctionSpace.inl (f a)

def MappingCylinderRel.proj (f : C(Z, X)) (A : Set Z) :
    C(f.AttachingMappingCylinder, f.MappingCylinderRel A) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

end ContinuousMap

structure Set.MappingCylinderNeighborhood {X : Type u} [TopologicalSpace X] (A : Set X) where
  N : Set X
  B : Set X
  B_subset : B ⊆ N
  isClosed : IsClosed N
  isOpen_diff : IsOpen (N \ B)
  subset_diff : A ⊆ N \ B
  f : C(B, A)
  homeo : f.AttachingMappingCylinder ≃ₜ N
  homeo_inl : ∀ a : A, (homeo (AdjunctionSpace.inl a) : X) = a
  homeo_inr : ∀ b : B, (homeo (AdjunctionSpace.inr (b, 0)) : X) = b

def UnreducedSuspension.map {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(UnreducedSuspension X, UnreducedSuspension Y) :=
  AdjunctionSpace.desc ⟨Sum.elim (fun _ ↦ south Y) (fun _ ↦ north Y),
      continuous_const.sumElim continuous_const⟩
    (AdjunctionSpace.inr.comp (f.prodMap (.id I))) fun a ↦ by
      rcases a with x | x
      exacts [Quot.sound (.glue (Sum.inl (f x))), Quot.sound (.glue (Sum.inr (f x)))]

abbrev JoinSpace (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    Type (max u v) :=
  AdjunctionSpace (⟨Sum.elim (fun p ↦ (p, 0)) (fun p ↦ (p, 1)), by fun_prop⟩ :
      C((X × Y) ⊕ (X × Y), (X × Y) × I))
    (⟨Sum.map Prod.fst Prod.snd, by fun_prop⟩ : C((X × Y) ⊕ (X × Y), X ⊕ Y))

namespace JoinSpace
variable (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]

def mk : C((X × Y) × I, JoinSpace X Y) := AdjunctionSpace.inr

def inl : C(X, JoinSpace X Y) := AdjunctionSpace.inl.comp ⟨Sum.inl, continuous_inl⟩

def inr : C(Y, JoinSpace X Y) := AdjunctionSpace.inl.comp ⟨Sum.inr, continuous_inr⟩

end JoinSpace

def TopCat.iteratedJoin : {n : ℕ} → (Fin n → TopCat.{u}) → TopCat.{u}
  | 0, _ => TopCat.of PEmpty
  | _ + 1, X => TopCat.of (JoinSpace (X 0) (iteratedJoin fun i ↦ X i.succ))

namespace ContinuousMap
variable {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]

def puppeStages (f : C(A, X)) : ℕ → Σ P Q : TopCat.{u}, C(P, Q)
  | 0 => ⟨TopCat.of A, TopCat.of X, f⟩
  | k + 1 => ⟨(puppeStages f k).2.1, TopCat.of (puppeStages f k).2.2.AttachingMappingCone,
      AttachingMappingCone.incl _⟩

def puppeSequence (f : C(A, X)) : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence fun k ↦ (TopCat.ofHom (puppeStages f k).2.2 :
    (puppeStages f k).1 ⟶ (puppeStages f (k + 1)).1)

end ContinuousMap
