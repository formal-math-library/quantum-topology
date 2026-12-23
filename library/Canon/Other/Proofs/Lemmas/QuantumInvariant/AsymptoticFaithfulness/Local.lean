import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.MovedClass
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.GenericPairing
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Parameter

/-!
# The local form of asymptotic faithfulness, from separation by pairings

A diffeomorphism that moves an element of a skein algebra at a specialisation of the generic
parameter moves the class of a link. A skein separated by a pairing in space
through some collar is no null skein at the primitive roots of unity of all large orders divisible
by four, and a diffeomorphism moving some skein by a skein that is not null acts non-trivially in
the quantum representation.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.QuantumRep

open Skein.SpaceBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [Fact (Module.finrank ℝ E = 2)] [T2Space F] {o : ManifoldOrientation I F}

/-- The negative of the root of level `k` is a primitive root of the same order. -/
theorem isPrimitiveRoot_neg_levelRoot (k : ℕ) :
    IsPrimitiveRoot ((-levelRoot k : ℂˣ) : ℂ) (4 * (k + 2)) := by
  have hco : (2 * (k + 2) + 1).Coprime (4 * (k + 2)) := by
    rw [show 4 * (k + 2) = 2 * (2 * (k + 2)) by ring]
    exact .mul_right (by simp [Nat.coprime_two_right, parity_simps]) (by simp)
  have h := Complex.isPrimitiveRoot_exp_of_coprime _ (4 * (k + 2)) (by omega) hco
  convert h using 1
  rw [Units.val_neg, levelRoot, Units.val_mk0, ← mul_neg_one, ← Complex.exp_pi_mul_I,
    ← Complex.exp_add]
  congr 1
  have : ((4 * (k + 2) : ℕ) : ℂ) ≠ 0 := by norm_cast
  field_simp
  push_cast
  ring

/-- A diffeomorphism acts non-trivially in the representation at a parameter where it moves some
class up to a skein that is not null. -/
theorem quantumRepresentation_ne_one_of_notMem {a : ℂˣ}
    (φ : markedDiffeomorphismGroup o (∅ : Set F)) {x : SkeinAlgebra o ℂ a}
    (h : SkeinAlgebra.inducedMap ℂ a φ.2.1.1 (φ : F ≃ₜ F).injective φ.2.2.1 x - x ∉
      nullSkeinIdeal o ℂ a) :
    quantumRepresentation o ℂ a (MappingClassGroup.mk o ∅ φ) ≠ 1 := fun hone => by
  refine h (Ideal.Quotient.eq.1 ?_)
  rw [← quantumRepresentation_mk_apply, hone]
  rfl

/-- A generic skein is separated by pairings when, moved into some closed surface with a collar in
standard handlebodies, its bracket pairing in space with some outer link is not zero. -/
def IsPairingSeparated (x : SkeinAlgebra o ℂ[T;T⁻¹] SkeinAlgebra.genericParameter) : Prop :=
  ∃ (G : ClosedOrientedManifold 2) (genera : List ℕ)
    (c : G.carrier × openUnitInterval → standardHandlebodyUnion genera)
    (hc : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
      (standardHandlebodyOrientation genera) c)
    (e : F → G.carrier) (he : ContMDiff I (𝓡 2) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving o G.orientation e)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image
      (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)))),
    spaceBracket _ (SkeinModule.unionMap _ _
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK
      (SkeinModule.map _ _ (hc.contMDiff_upperEmbedding he) (hc.injective_upperEmbedding hei)
        (hc.isOrientationPreserving_upperEmbedding he heo) x)) ≠ 0

end Canon.QuantumRep
