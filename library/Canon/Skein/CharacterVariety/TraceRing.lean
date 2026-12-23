import Canon.LinearAlgebra.Matrix.TraceIdentity
import Canon.Skein.CharacterVariety.GIT
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous


open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace TraceAlgebra

variable {R I : Type*} [CommRing R] {n : ℕ}

def substitution (M : I → Matrix (Fin n) (Fin n) R) :
    FreeAlgebra (TraceAlgebra R I) I →ₐ[R] Matrix (Fin n) (Fin n) R :=
  lift M fun c => ⟨Matrix.scalar (Fin n) (cyclicLift (fun w => ((w.map M).prod).trace)
    (fun u v => by rw [List.map_append, List.map_append, List.prod_append, List.prod_append,
      Matrix.trace_mul_comm]) c), Subalgebra.mem_center_iff.mpr fun b =>
      (Matrix.scalar_commute _ (fun _ => Commute.all _ _) b).symm⟩

end TraceAlgebra

namespace Matrix

def adjugateInvolution {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

def entryRowMatrix {R : Type*} (A : Fin 4 → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i => ![A i 0 0, A i 0 1, A i 1 0, A i 1 1]

def bullockJ {R : Type*} [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

def bullockJStar {R : Type*} [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 1; 0, -1, 0, 0; 0, 0, -1, 0; 1, 0, 0, 0]

end Matrix

namespace Skein

variable (R : Type*) [CommRing R] (n : ℕ) {I : Type*} [DecidableEq I] (G : Type*) [Group G]

def indexGrading (i₀ : I) (m : ℕ) : Submodule R (MvPolynomial (I × Fin n × Fin n) R) :=
  weightedHomogeneousSubmodule R (fun x : I × Fin n × Fin n => if x.1 = i₀ then 1 else 0) m

def matrixIndexGrading (i₀ : I) (m : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) R)) :=
  (indexGrading R n i₀ m).matrix

def shearDiagonal (X : ℝ) (hX : 0 < X) : SL(2, ℝ) :=
  ⟨Matrix.diagonal ![√X, (√X)⁻¹], by simp [Fin.prod_univ_two, (Real.sqrt_pos.2 hX).ne']⟩

def brumfielHildenRel (x y : MonoidAlgebra R G) : Prop :=
  ∃ g h : G, x = .of R G g * (.of R G h + .of R G h⁻¹) ∧ y = (.of R G h + .of R G h⁻¹) * .of R G g

abbrev BrumfielHilden : Type _ := RingQuot (brumfielHildenRel R G)

namespace BrumfielHilden

def of : G →* BrumfielHilden R G :=
  (RingQuot.mkAlgHom R (brumfielHildenRel R G)).toRingHom.toMonoidHom.comp (MonoidAlgebra.of R G)

def involution : BrumfielHilden R G →ₐ[R] (BrumfielHilden R G)ᵐᵒᵖ :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ G
    { toFun := fun g => MulOpposite.op (of R G g⁻¹)
      map_one' := by rw [inv_one, map_one, MulOpposite.op_one]
      map_mul' := fun g h => by rw [_root_.mul_inv_rev, map_mul, MulOpposite.op_mul] }, by
    rintro _ _ ⟨g, h, rfl, rfl⟩
    have key := RingQuot.mkAlgHom_rel R (s := brumfielHildenRel R G) ⟨g⁻¹, h, rfl, rfl⟩
    simp only [map_mul, map_add, MonoidAlgebra.lift_of, MonoidHom.coe_mk, OneHom.coe_mk,
      inv_inv] at key ⊢
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_op]
    rw [add_comm]
    exact key.symm⟩

def plusSubmodule : Submodule R (BrumfielHilden R G) :=
  LinearMap.eqLocus ((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ
    (involution R G).toLinearMap) LinearMap.id

def traceSubalgebra : Subalgebra R (BrumfielHilden R G) :=
  Algebra.adjoin R (Set.range fun g => of R G g + of R G g⁻¹)

end BrumfielHilden

def sikoraIdeal : Ideal (MvPolynomial (ConjClasses G) R) :=
  Ideal.span (insert (X (ConjClasses.mk 1) + 2) {p | ∃ a b : G, p = X (ConjClasses.mk (a * b)) +
    X (ConjClasses.mk (a⁻¹ * b)) + X (ConjClasses.mk a) * X (ConjClasses.mk b)})

end Skein

def AlgebraicGeometry.Scheme.IsReducedAt (X : Scheme) (x : X) : Prop :=
  _root_.IsReduced (X.presheaf.stalk x)

def AlgebraicGeometry.Scheme.IsReducedClosedPoint (X : Scheme) (x : X) : Prop :=
  IsClosed ({x} : Set X) ∧ X.IsReducedAt x

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]
  (Γ : Type*) [Group Γ] (G : Subgroup (GL n k))

def RepresentationAlgebra.conj (g : G) :
    RepresentationAlgebra Γ G →ₐ[k] RepresentationAlgebra Γ G :=
  RepresentationAlgebra.lift ((MulAut.conj (⟨map (algebraMap k (RepresentationAlgebra Γ G))
    (g : GL n k), fun q hq => by
      change aeval (algebraMap k (RepresentationAlgebra Γ G) ∘
        fun ij : n × n => ((g : GL n k) : Matrix n n k) ij.1 ij.2) q = 0
      rw [aeval_algebraMap_apply, hq _ ⟨g, g.2, rfl⟩, map_zero]⟩ :
    points G (RepresentationAlgebra Γ G))).toMonoidHom.comp RepresentationAlgebra.universalRep)

def RepresentationAlgebra.invariants : Subalgebra k (RepresentationAlgebra Γ G) :=
  ⨅ g : G, AlgHom.equalizer (RepresentationAlgebra.conj Γ G g) (AlgHom.id k _)

/-- The character scheme `X_G(Γ)`: the spectrum of the ring `R(Γ, G)^G` of those elements of
`R(Γ, G)` that conjugation by every element of `G` fixes, each `g ∈ G` acting as the automorphism
of `R(Γ, G)` that classifies the conjugate `γ ↦ g ρ_U(γ) g⁻¹` of the universal representation.
It is the quotient of the representation scheme by these conjugations among affine schemes.

See more: sikora-character-varieties p.21
See more: sikora-character-varieties p.2; sikora-character-varieties p.21
Convention: `G` is any subgroup of `GL_n(k)`, `k` any field; `R(Γ, G)` is that of the algebraic group of the equations vanishing on `G`, which is `G` in the source's case (Zariski closed, `k` algebraically closed); the elements of `G` act, which over other fields may leave more invariants than the group scheme. -/
def characterScheme : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (RepresentationAlgebra.invariants Γ G))

variable {Γ G} in
def IsReducedRep (ρ : Γ →* G) : Prop :=
  (AlgebraicGeometry.Spec (CommRingCat.of (RepresentationAlgebra Γ G))).IsReducedAt
    (⟨RingHom.ker (RepresentationAlgebra.lift ((toPoints G).comp ρ)), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (RepresentationAlgebra Γ G))

end Matrix.GeneralLinearGroup
