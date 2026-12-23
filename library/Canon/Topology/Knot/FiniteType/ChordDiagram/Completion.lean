import Canon.RingTheory.GradedAlgebra.Completion
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

noncomputable section

open scoped TensorProduct

namespace GradedAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)

/-- A graded algebra of finite type: every homogeneous component is a finite module
(finite-dimensional over a field). This is not Mathlib's finite-type notion for algebras,
which is `Algebra.FiniteType (𝒜 0) A`.
See more: bar-natan-vassiliev-invariants, §4.1, unnumbered.
Catalogue: qt-def-completion-of-a-graded-algebra-of-finite-type. -/
def IsLocallyFinite : Prop := ∀ n, Module.Finite R (𝒜 n)

variable [GradedAlgebra 𝒜]

/-- `A_{≥ n}`: the elements with no homogeneous component of degree `< n`, a two-sided ideal.
See more: bar-natan-vassiliev-invariants, §4.1, unnumbered.
Catalogue: qt-def-completion-of-a-graded-algebra-of-finite-type. -/
def degreeIdeal (n : ℕ) : Ideal A where
  carrier := {x | ∀ k < n, GradedRing.proj 𝒜 k x = 0}
  add_mem' hx hy k hk := by rw [map_add, hx k hk, hy k hk, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c x hx k hk := by
    classical
    rw [smul_eq_mul, ← DirectSum.sum_support_decompose 𝒜 x, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 (SetLike.coe_mem _) fun h =>
      (GradedRing.mem_support_iff 𝒜 x i).1 hi (hx i (lt_of_le_of_lt h hk))

/-- `A_{≥ n}` is two-sided.
See more: bar-natan-vassiliev-invariants, §4.1, unnumbered.
Catalogue: qt-def-completion-of-a-graded-algebra-of-finite-type. -/
instance (n : ℕ) : (degreeIdeal 𝒜 n).IsTwoSided where
  mul_mem_of_left {x} b hx k hk := by
    classical
    change GradedRing.proj 𝒜 k _ = 0
    rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 (SetLike.coe_mem _) fun h =>
      (GradedRing.mem_support_iff 𝒜 x i).1 hi (hx i (lt_of_le_of_lt h hk))

namespace Completion

variable {𝒜} [TopologicalSpace R]

/-- The topology of the completion `Â = ∏ₙ 𝒜 n` over a topological ring `R`: the product of the
module topologies of the components `𝒜 n` (for finite-dimensional components over `ℂ`, their
Euclidean topologies). A scoped instance: `open scoped GradedAlgebra.Completion`.
See more: bar-natan-vassiliev-invariants, §4.1, unnumbered.
Catalogue: qt-def-completion-of-a-graded-algebra-of-finite-type. -/
scoped instance productTopology : TopologicalSpace (Completion 𝒜) :=
  @Pi.topologicalSpace ℕ (fun n => 𝒜 n) fun n => moduleTopology R (𝒜 n)

end Completion

end GradedAlgebra

namespace JacobiAlgebra

open JacobiDiagram

variable (R : Type*) [CommRing R]

/-- `Δ̂(D) = ∑_S D_S ⊗ D_{I ∖ S}` in `A(φ) ⊗ A(φ)`, over the unions `S` of components of `D`.
See more: le-murakami-ohtsuki, §4.1, unnumbered.
Catalogue: qt-def-the-map-n1-n2. -/
def vacuumDiagramComul (D : JacobiDiagram (.twist 0) Empty) :
    JacobiAlgebra R Empty ⊗[R] JacobiAlgebra R Empty :=
  let φ := Finsupp.linearCombination R fun E =>
    RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R E)
  TensorProduct.map φ φ (JacobiDiagram.coproduct R D)

/-- `Δ̂ : A(φ) → A(φ) ⊗ A(φ)`, given that `vacuumDiagramComul` respects the relations.
See more: le-murakami-ohtsuki, §4.1, unnumbered.
Catalogue: qt-def-the-map-n1-n2. -/
def vacuumComul (h : ∀ ⦃x y⦄, AlgRel R Empty x y →
    FreeAlgebra.lift R (vacuumDiagramComul R) x = FreeAlgebra.lift R (vacuumDiagramComul R) y) :
    JacobiAlgebra R Empty →ₐ[R] JacobiAlgebra R Empty ⊗[R] JacobiAlgebra R Empty :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (vacuumDiagramComul R), h⟩

/-- `Δ̂_{n₁,n₂} : A(φ)/D_{>n₁+n₂} → A(φ)/D_{>n₁} ⊗ A(φ)/D_{>n₂}`, induced by `Δ̂`, given that
`Δ̂` kills the diagrams of degree `> n₁ + n₂` modulo `D_{>n₁} ⊗ A(φ) + A(φ) ⊗ D_{>n₂}`.
See more: le-murakami-ohtsuki, §4.1, unnumbered.
Catalogue: qt-def-the-map-n1-n2. -/
def truncatedComul (h : ∀ ⦃x y⦄, AlgRel R Empty x y →
    FreeAlgebra.lift R (vacuumDiagramComul R) x = FreeAlgebra.lift R (vacuumDiagramComul R) y)
    (n₁ n₂ : ℕ) (hdeg : ∀ D : JacobiDiagram (.twist 0) Empty, n₁ + n₂ + 1 ≤ D.degree →
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (degreeIdeal R Empty (n₁ + 1)))
        (Ideal.Quotient.mkₐ R (degreeIdeal R Empty (n₂ + 1))) (vacuumDiagramComul R D) = 0) :
    JacobiAlgebra R Empty ⧸ degreeIdeal R Empty (n₁ + n₂ + 1) →ₐ[R]
      (JacobiAlgebra R Empty ⧸ degreeIdeal R Empty (n₁ + 1)) ⊗[R]
        (JacobiAlgebra R Empty ⧸ degreeIdeal R Empty (n₂ + 1)) :=
  Ideal.Quotient.liftₐ _ ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R _)
    (Ideal.Quotient.mkₐ R _)).comp (vacuumComul R h)) fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      simpa only [AlgHom.coe_comp, Function.comp_apply, vacuumComul,
        RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply] using hdeg D hD
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

end JacobiAlgebra
