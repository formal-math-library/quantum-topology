import Canon.Topology.Knot.FiniteType.LieWeightSystem.Classical
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Mixed
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.List.Cycle
import Mathlib.RingTheory.PiTensorProduct

/-!
# Coloured open Jacobi diagrams, their Lie algebra weights and necklaces

The space spanned by open Jacobi diagrams with coloured legs, the weight of such a diagram in the
tensor power of a symmetric algebra of a metrised Lie algebra, and the words up to rotation
(necklaces) through which this weight factors for the general linear Lie algebra.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An open Jacobi diagram whose legs are coloured by `Fin n`. Every component reaches a leg. -/
abbrev ColouredOpenJacobiDiagram (n : ℕ) : Type :=
  ColouredJacobiDiagram n

/-- The space `B(n)` of coloured open Jacobi diagrams over `R`: the free module on the diagrams
with `n` colours of legs, modulo isomorphism (a renaming of half-edges that keeps the colours and
the cyclic order at each vertex), the antisymmetry relations and the IHX relations.

See more: cdm-vassiliev-book p.195
See more: cdm-vassiliev-book p.157 -/
abbrev ColouredOpenJacobiSpace (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  (ColouredOpenJacobiDiagram n →₀ R) ⧸ Submodule.span R {r : ColouredOpenJacobiDiagram n →₀ R |
    JacobiDiagram.Relator R true (r.mapDomain Subtype.val)}

namespace JacobiDiagram

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]
  {n : ℕ}

def colouredOpenLieWeight (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm)
    (b : Module.Basis ι K L) (O : JacobiDiagram (.twist 0) (Fin n)) :
    PiTensorProduct K fun _ : Fin n => SymmetricAlgebra K L :=
  ∑ f : O.ends → ι, stateWeight B hB hBs b O f • PiTensorProduct.tprod K fun c =>
    ∏ m ∈ O.legIndices c, SymmetricAlgebra.ι K L (stateVector b O f (.leg c m))

def glColouredOpenLieWeight (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K]
    (O : JacobiDiagram (.twist 0) (Fin n)) :
    PiTensorProduct K fun _ : Fin n => SymmetricAlgebra K (Matrix ι ι K) :=
  O.colouredOpenLieWeight (LieModule.traceForm K (Matrix ι ι K) (ι → K))
    ⟨fun x hx => Matrix.ext fun i j => by
      simpa only [Matrix.zero_apply, LieModule.traceForm_apply_apply, LieModule.toEnd_matrix,
        LieEquiv.coe_coe, lieEquivMatrix'_symm_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
        Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using hx (Matrix.single j i 1),
     fun y hy => Matrix.ext fun i j => by
      simpa only [Matrix.zero_apply, LieModule.traceForm_apply_apply, LieModule.toEnd_matrix,
        LieEquiv.coe_coe, lieEquivMatrix'_symm_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
        Matrix.trace_single_mul, smul_eq_mul, one_mul] using hy (Matrix.single j i 1)⟩
    ⟨LieModule.traceForm_comm K (Matrix ι ι K) (ι → K)⟩ (Matrix.stdBasis K ι ι)

end JacobiDiagram

abbrev Necklace (n : ℕ) : Type := Cycle (Fin n)

namespace Necklace

variable (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K] {n : ℕ}

def colourMatrix (c : Fin n) :
    Matrix ι ι (PiTensorProduct K fun _ : Fin n => SymmetricAlgebra K (Matrix ι ι K)) :=
  Matrix.of fun i j => PiTensorProduct.singleAlgHom (R := K)
    (A := fun _ : Fin n => SymmetricAlgebra K (Matrix ι ι K)) c
    (SymmetricAlgebra.ι K _ (Matrix.single i j 1))

def element :
    Cycle (Fin n) → PiTensorProduct K fun _ : Fin n => SymmetricAlgebra K (Matrix ι ι K) :=
  Quotient.lift (fun l : List (Fin n) => ((l.map (colourMatrix ι K)).prod).trace) fun l l' h => by
    obtain ⟨k, rfl⟩ := h
    rw [List.rotate_eq_drop_append_take_mod, List.map_append, List.prod_append,
      Matrix.trace_mul_comm, ← List.prod_append, ← List.map_append, List.take_append_drop]

end Necklace

namespace JacobiDiagram

variable {n : ℕ}

def innerVertices {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) : Finset ℕ :=
  (D.ends.filter (·.isInner)).image fun h => match h with | .inner v _ => v | _ => 0

def resolutionStep (D : JacobiDiagram (.twist 0) (Fin n)) (S : Finset ℕ) :
    HalfEdge (.twist 0) (Fin n) × Bool → HalfEdge (.twist 0) (Fin n) × Bool
  | (h, true) => (D.pair h, false)
  | (.inner v k, false) => (.inner v (k + if v ∈ S then 2 else 1), true)
  | (h, false) => (h, true)

def resolutionCurves (D : JacobiDiagram (.twist 0) (Fin n)) (S : Finset ℕ) :
    Finset (Finset (HalfEdge (.twist 0) (Fin n) × Bool) × Necklace n) :=
  (D.ends ×ˢ Finset.univ).image fun p =>
    let orbit := (Finset.range (2 * D.ends.card)).image fun k => (D.resolutionStep S)^[k] p
    (orbit, ((List.range orbit.card).filterMap fun k =>
      match (D.resolutionStep S)^[k] p with | (.leg c _, false) => some c | _ => none : List _))

def necklaceWeight (R : Type*) [CommRing R] (D : JacobiDiagram (.twist 0) (Fin n)) :
    MvPolynomial (Necklace n) R :=
  ∑ S ∈ D.innerVertices.powerset, (-1) ^ S.card * ∏ c ∈ D.resolutionCurves S, MvPolynomial.X c.2

end JacobiDiagram
