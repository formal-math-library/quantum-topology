import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Skein.CharacterVariety.RepresentationIdeal
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Spectrum.Maximal.Defs


open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

universe u v w

namespace Skein

variable (R : Type u) [CommRing R] (n : ℕ) (G : Type v) [Group G]

def universalRep : G →* SL(n, SLRepRing R n G) :=
  MonoidHom.mk' (fun g => ⟨Matrix.of fun i j => Ideal.Quotient.mk _ (X (g, i, j)), by
      change ((Ideal.Quotient.mk _).mapMatrix (Matrix.of fun i j => X (g, i, j))).det = 1
      rw [← RingHom.map_det, ← map_one (Ideal.Quotient.mk (slRepIdeal R n G)), Ideal.Quotient.eq]
      exact Ideal.subset_span (Or.inr ⟨g, rfl⟩)⟩)
    fun g h => Subtype.ext <| Matrix.ext fun i j => by
      change Ideal.Quotient.mk (slRepIdeal R n G) (X (g * h, i, j)) = ∑ k,
        Ideal.Quotient.mk (slRepIdeal R n G) (X (g, i, k)) * Ideal.Quotient.mk _ (X (h, k, j))
      simp only [← map_mul, ← map_sum]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inl ⟨g, h, i, j, rfl⟩))

variable {R n G} in
def SLRepRing.lift {S : Type w} [CommRing S] [Algebra R S] (ρ : G →* SL(n, S)) :
    SLRepRing R n G →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (aeval fun x => (ρ x.1 : Matrix (Fin n) (Fin n) S) x.2.1 x.2.2)
    fun p hp => by
      refine (Ideal.span_le (I := RingHom.ker (aeval fun x : G × Fin n × Fin n =>
        (ρ x.1 : Matrix (Fin n) (Fin n) S) x.2.1 x.2.2))).2 ?_ hp
      rintro p (⟨g, h, i, j, rfl⟩ | ⟨g, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
      · simp only [map_sub, aeval_X, map_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          map_sum, sub_self]
      · rw [map_sub, map_one, AlgHom.map_det, sub_eq_zero]
        convert SpecialLinearGroup.det_coe (ρ g) using 2
        ext i j; simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, aeval_X]

variable {R n G} in
def conjRep {S : Type w} [CommRing S] [Algebra R S] (A : GL (Fin n) R) (ρ : G →* SL(n, S)) :
    G →* SL(n, S) :=
  let B := GeneralLinearGroup.map (algebraMap R S) A
  MonoidHom.mk' (fun g => ⟨(B⁻¹ : GL (Fin n) S) * ρ g * B, by
      rw [det_mul, det_mul, SpecialLinearGroup.det_coe, mul_one, ← det_mul, Units.inv_mul,
        det_one]⟩)
    fun g h => Subtype.ext <| by
      change (B⁻¹ : GL (Fin n) S) * (ρ (g * h) : Matrix (Fin n) (Fin n) S) * B =
        (B⁻¹ : GL (Fin n) S) * ρ g * B * ((B⁻¹ : GL (Fin n) S) * ρ h * B)
      simp only [map_mul, SpecialLinearGroup.coe_mul, mul_assoc, Units.mul_inv_cancel_left]

def conjAction (A : GL (Fin n) R) : SLRepRing R n G →ₐ[R] SLRepRing R n G :=
  SLRepRing.lift (conjRep A (universalRep R n G))

def characterRing : Subalgebra R (SLRepRing R n G) :=
  ⨅ A : GL (Fin n) R, AlgHom.equalizer (conjAction R n G A) (AlgHom.id R _)

def slnCharacterVariety : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (characterRing R n G))

abbrev ReducedCharacterRing : Type (max u v) :=
  characterRing R n G ⧸ nilradical (characterRing R n G)

/-- The trace of the universal matrix of `g`, as an invariant element of the representation ring.

Convention: `χ_g` is taken here before dividing by the nilradical; its class in the reduced ring `ReducedCharacterRing`, the function on characters, is `traceFunction`. -/
def characterTrace (g : G) : characterRing R n G :=
  ⟨(universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace, by
    have key : ∀ (ρ : G →* SL(n, SLRepRing R n G)) (x : G),
        (universalRep R n G x : Matrix (Fin n) (Fin n) (SLRepRing R n G)).map
          (SLRepRing.lift ρ) = (ρ x : Matrix (Fin n) (Fin n) (SLRepRing R n G)) := by
      intro ρ x; ext i j
      change SLRepRing.lift ρ (Ideal.Quotient.mk (slRepIdeal R n G) (X (x, i, j))) = _
      exact aeval_X (R := R)
        (fun y : G × Fin n × Fin n =>
          (ρ y.1 : Matrix (Fin n) (Fin n) (SLRepRing R n G)) y.2.1 y.2.2)
        (x, i, j)
    refine Algebra.mem_iInf.2 fun A => (AlgHom.mem_equalizer _ _ _).2 ?_
    rw [AlgHom.id_apply, conjAction, AddMonoidHom.map_trace, key]
    change ((((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A)⁻¹ :
      GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      _ * ((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A :
        GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G))).trace = _
    rw [trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩

def traceFunction (g : G) : ReducedCharacterRing R n G :=
  Ideal.Quotient.mk _ (characterTrace R n G g)

def IsSLTraceIdentity (p : MvPolynomial G R) : Prop :=
  aeval (traceFunction R n G) p = 0

variable (π : Type v) [Group π]

/-- The set of points of the `SL₂(ℂ)`-character variety of `π`.

Convention: the reduced variety is given by its closed points, the maximal ideals of the invariant ring (nilpotents lie in all of them); its coordinate ring is `ReducedCharacterRing ℂ 2 π`; for finitely generated `π` the points are the characters. -/
abbrev sl2CharacterVariety : Type v := MaximalSpectrum (characterRing ℂ 2 π)

variable {π} in
def sl2CharacterVariety.mk (ρ : π →* SL(2, ℂ)) : sl2CharacterVariety π :=
  ⟨RingHom.ker ((SLRepRing.lift ρ).comp (characterRing ℂ 2 π).val),
    RingHom.ker_isMaximal_of_surjective _ fun z => ⟨algebraMap ℂ _ z, AlgHom.commutes _ z⟩⟩

/-- The set of points of the `SL₂(ℂ)`-character variety of a path-connected space.

Convention: the reduced variety is given by its closed points, with `ReducedCharacterRing ℂ 2` of the fundamental group as coordinate ring; any path-connected space replaces the connected manifold; for finitely generated fundamental group the points are the characters. -/
abbrev sl2CharacterVarietyOfSpace (S : Type v) [TopologicalSpace S] [PathConnectedSpace S] :
    Type v :=
  sl2CharacterVariety (PathConnectedSpace.FundamentalGroup S)

end Skein
