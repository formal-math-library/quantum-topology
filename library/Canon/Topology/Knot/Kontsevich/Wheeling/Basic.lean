import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations
import Canon.Topology.Knot.Kontsevich.Basic
import Canon.Topology.Knot.FiniteType.LieWeightSystem
import Canon.Algebra.Lie.Duflo
import Canon.Topology.Knot.Kontsevich.Integral
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Universal
import Mathlib.NumberTheory.Bernoulli

noncomputable section

open JacobiDiagram (HalfEdge)

local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1


abbrev JacobiAlgebra.Enlarged (R : Type*) [CommRing R] (L : Type*) : Type _ :=
  Polynomial (JacobiAlgebra R L)

namespace JacobiAlgebra.Enlarged

variable (R : Type*) [CommRing R] {L : Type*}

def mk (D : JacobiDiagram (.twist 0) L) (k : ℕ) : Enlarged R L :=
  Polynomial.C (RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D)) *
    Polynomial.X ^ k

variable (L) in
/-- The subalgebra `B` of the algebra of open diagrams, spanned by the diagrams in which every
component has a leg. -/
def leggedSubalgebra : Subalgebra R (JacobiAlgebra R L) :=
  Algebra.adjoin R {x | ∃ D : JacobiDiagram (.twist 0) L, D.IsBoundaryConnected ∧
    x = RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D)}

variable (L) in
open Classical in
/-- Setting the circles to zero and then killing the diagrams with a component without legs
lands in `B`. -/
theorem kill_legless_mem (x : Enlarged R L) :
    (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun D => if D.IsBoundaryConnected then
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D) else 0,
    lift_univalent_eq_of_algRel R L⟩).comp
      ((Polynomial.aeval (0 : JacobiAlgebra R L)).restrictScalars R) x ∈
      leggedSubalgebra R L := by
  rw [AlgHom.comp_apply]
  generalize ((Polynomial.aeval (0 : JacobiAlgebra R L)).restrictScalars R) x = a
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R _ a
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 D =>
    show (FreeAlgebra.lift R _) (FreeAlgebra.ι R D) ∈ _
    rw [FreeAlgebra.lift_ι_apply]
    split_ifs with h
    · exact Algebra.subset_adjoin ⟨D, h, rfl⟩
    · exact zero_mem _
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

variable (L) in
open Classical in
def legProjection : Enlarged R L →ₐ[R] leggedSubalgebra R L :=
  ((RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun D => if D.IsBoundaryConnected then
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L) (FreeAlgebra.ι R D) else 0,
    lift_univalent_eq_of_algRel R L⟩).comp
      ((Polynomial.aeval (0 : JacobiAlgebra R L)).restrictScalars R)).codRestrict
    (leggedSubalgebra R L) (kill_legless_mem R L)

end JacobiAlgebra.Enlarged

abbrev EnlargedClosedJacobiSpace (R : Type*) [CommRing R] : Type _ :=
  ℕ →₀ JacobiSpace R 𝕎 Empty

def EnlargedClosedJacobiSpace.mk {R : Type*} [CommRing R] (D : JacobiDiagram 𝕎 Empty) (k : ℕ) :
    EnlargedClosedJacobiSpace R :=
  Finsupp.single k (Submodule.Quotient.mk (Finsupp.single D 1))

namespace EnlargedClosedJacobiSpace

variable (R : Type*) [CommRing R]

def one : EnlargedClosedJacobiSpace R :=
  mk (JacobiDiagram.empty 𝕎 Empty) 0

end EnlargedClosedJacobiSpace

namespace JacobiDiagram

variable (R : Type*) [CommRing R]

def enlargedOpenLieWeight {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι]
    [DecidableEq ι] (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm)
    (b : Module.Basis ι K L) :
    (JacobiDiagram (.twist 0) Unit × ℕ →₀ K) →ₗ[K] SymmetricAlgebra K L :=
  Finsupp.linearCombination K fun p =>
    (Module.finrank K L : K) ^ p.2 • openLieWeight B hB hBs b p.1

end JacobiDiagram
