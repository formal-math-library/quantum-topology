import Canon.Topology.FiberBundle.Principal
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.Matrix


open Bundle MulOpposite

universe u

namespace Bundle

section Orthogonal

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (E : B → Type*) [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)]

structure OrthogonalStructure [FiniteDimensional ℝ F] where
  atlas : Set (Trivialization F (π F E))
  exists_mem (b : B) : ∃ e ∈ atlas, b ∈ e.baseSet
  isLinear : ∀ e ∈ atlas, ∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : E x => (e ⟨x, v⟩).2
  inner_eq : ∀ e ∈ atlas, ∀ e' ∈ atlas, ∀ x ∈ e.baseSet, x ∈ e'.baseSet → ∀ v w : E x,
    inner ℝ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℝ (e' ⟨x, v⟩).2 (e' ⟨x, w⟩).2
  maximal : ∀ e : Trivialization F (π F E),
    (∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : E x => (e ⟨x, v⟩).2) →
    (∀ e' ∈ atlas, ∀ x ∈ e.baseSet, x ∈ e'.baseSet → ∀ v w : E x,
      inner ℝ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℝ (e' ⟨x, v⟩).2 (e' ⟨x, w⟩).2) → e ∈ atlas

end Orthogonal

section Hermitian

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] (E : B → Type*) [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace F E)]

structure HermitianStructure [FiniteDimensional ℂ F] where
  atlas : Set (Trivialization F (π F E))
  exists_mem (b : B) : ∃ e ∈ atlas, b ∈ e.baseSet
  isLinear : ∀ e ∈ atlas, ∀ x ∈ e.baseSet, IsLinearMap ℂ fun v : E x => (e ⟨x, v⟩).2
  inner_eq : ∀ e ∈ atlas, ∀ e' ∈ atlas, ∀ x ∈ e.baseSet, x ∈ e'.baseSet → ∀ v w : E x,
    inner ℂ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℂ (e' ⟨x, v⟩).2 (e' ⟨x, w⟩).2
  maximal : ∀ e : Trivialization F (π F E),
    (∀ x ∈ e.baseSet, IsLinearMap ℂ fun v : E x => (e ⟨x, v⟩).2) →
    (∀ e' ∈ atlas, ∀ x ∈ e.baseSet, x ∈ e'.baseSet → ∀ v w : E x,
      inner ℂ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℂ (e' ⟨x, v⟩).2 (e' ⟨x, w⟩).2) → e ∈ atlas

end Hermitian

noncomputable abbrev stableOrthogonalGroupMonoid : Monoid StableOrthogonalGroup := inferInstance

noncomputable abbrev stableOrthogonalGroupTopology : TopologicalSpace StableOrthogonalGroup :=
  inferInstance

noncomputable def emptyStructure :
    @ContinuousMonoidHom StableOrthogonalGroup StableOrthogonalGroup stableOrthogonalGroupMonoid
      stableOrthogonalGroupMonoid stableOrthogonalGroupTopology stableOrthogonalGroupTopology :=
  ContinuousMonoidHom.id _

end Bundle

namespace PrincipalBundle

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] {B : Type*}
  [TopologicalSpace B]

structure Reduction (ρ : H →ₜ* G) (P : PrincipalBundle.{u} G B) where
  Q : PrincipalBundle.{u} H B
  toFun : Q.E → P.E
  continuous_toFun : Continuous toFun
  proj_toFun (q : Q.E) : P.proj (toFun q) = Q.proj q
  toFun_smul (q : Q.E) (h : H) : toFun (op h • q) = op (ρ h) • toFun q

end PrincipalBundle
