import Canon.Other.Proofs.Lemmas.QuantumInvariant.Thickening
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.TQFT.BHMV.Representation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Skein-theoretic quantum representations of mapping class groups

In the Kauffman bracket TQFT a skein of a thickened closed surface acts on the state space of a
handlebody that the surface bounds. A skein of any oriented surface `F` then acts on the state
spaces of all closed surfaces in which `F` embeds, and the skeins that act by zero on all of them
form an ideal. The quotient is the algebra of operators of `F`, on which the mapping class group
acts by automorphisms: this is the quantum representation, a projective representation on the state
space seen as an action on its endomorphisms.

## Main definitions

* `Canon.QuantumRep.nullSkeinIdeal`: the skeins that act by zero;
* `Canon.QuantumRep.OperatorAlgebra`: the quotient algebra;
* `Canon.quantumRepresentation`: the action of the mapping class group on it.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace QuantumRep

/-- The model plane of surfaces has dimension two. -/
instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

/-- The model of a product of two curves has dimension two. -/
instance : Fact (Module.finrank ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) := ⟨by simp⟩

variable (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The ideal of null skeins of an oriented surface `F` at the parameter `A`: the elements of the
skein algebra of `F` that act by zero on the state space of every closed oriented surface `G`
bounding standard handlebodies, whatever the identification `c` of `G` with their boundary and
whatever the orientation preserving embedding `e` of `F` in `G`. For `F` closed these are the
kernels of the representations on the state spaces of the handlebodies that `F` bounds.

-/
@[nolint unusedArguments]
def nullSkeinIdeal [Fact (Module.finrank ℝ E = 2)] [T2Space F] : Ideal (SkeinAlgebra o R A) where
  carrier := {x | ∀ (G : ClosedOrientedManifold 2) (genera : List ℕ)
    (c : G.carrier × openUnitInterval → standardHandlebodyUnion genera)
    (hc : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
      (standardHandlebodyOrientation genera) c)
    (e : F → G.carrier) (he : ContMDiff I (𝓡 2) ∞ e) (hei : Function.Injective e)
    (heo : IsOrientationPreserving o G.orientation e),
    bhmvRepresentation R A hc (SkeinAlgebra.inducedMap R A he hei heo x) = 0}
  add_mem' {x y} hx hy G genera c hc e he hei heo := by
    rw [map_add, map_add, hx G genera c hc e he hei heo, hy G genera c hc e he hei heo, add_zero]
  zero_mem' G genera c hc e he hei heo := by rw [map_zero, map_zero]
  smul_mem' a x hx G genera c hc e he hei heo := by
    rw [smul_eq_mul, map_mul, map_mul, hx G genera c hc e he hei heo, mul_zero]

variable [Fact (Module.finrank ℝ E = 2)] [T2Space F]

lemma mem_nullSkeinIdeal {x : SkeinAlgebra o R A} :
    x ∈ nullSkeinIdeal o R A ↔ ∀ (G : ClosedOrientedManifold 2) (genera : List ℕ)
      (c : G.carrier × openUnitInterval → standardHandlebodyUnion genera)
      (hc : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
        (standardHandlebodyOrientation genera) c)
      (e : F → G.carrier) (he : ContMDiff I (𝓡 2) ∞ e) (hei : Function.Injective e)
      (heo : IsOrientationPreserving o G.orientation e),
      bhmvRepresentation R A hc (SkeinAlgebra.inducedMap R A he hei heo x) = 0 :=
  Iff.rfl

instance : (nullSkeinIdeal o R A).IsTwoSided where
  mul_mem_of_left {x} a hx G genera c hc e he hei heo := by
    rw [map_mul, map_mul, hx G genera c hc e he hei heo, zero_mul]

/-- The operator algebra of a surface `F` in the Kauffman bracket TQFT with parameter `A`: the
skein algebra of `F` modulo the skeins that act by zero on the state spaces, so the algebra of the
operators that skeins induce on them, a link acting by being added near the boundary.

-/
abbrev OperatorAlgebra : Type _ := SkeinAlgebra o R A ⧸ nullSkeinIdeal o R A

/-- The automorphism of the skein algebra by a diffeomorphism carries null skeins to null
skeins. -/
lemma nullSkeinIdeal_le_comap (φ : markedDiffeomorphismGroup o (∅ : Set F)) :
    nullSkeinIdeal o R A ≤ (nullSkeinIdeal o R A).comap
      (SkeinAlgebra.inducedMap R A φ.2.1.1 (φ : F ≃ₜ F).injective φ.2.2.1) :=
  fun x hx G genera c hc e he hei heo => by
    rw [← SkeinAlgebra.map_map he hei heo]
    exact hx G genera c hc _ _ _ _

/-- The action of diffeomorphisms on the operator algebra. -/
def operatorAction : markedDiffeomorphismGroup o (∅ : Set F) →*
    (OperatorAlgebra o R A →ₐ[R] OperatorAlgebra o R A) where
  toFun φ := Ideal.quotientMapₐ _ _ (nullSkeinIdeal_le_comap o R A φ)
  map_one' := by
    refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (SkeinAlgebra.map_id_apply x)
  map_mul' φ ψ := by
    refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (SkeinAlgebra.map_comp_apply φ.2.1.1
      (φ : F ≃ₜ F).injective φ.2.2.1 ψ.2.1.1 (ψ : F ≃ₜ F).injective ψ.2.2.1 x)

lemma operatorAction_of_isotopic {φ : markedDiffeomorphismGroup o (∅ : Set F)}
    (hφ : φ ∈ isotopicToIdSubgroup o (∅ : Set F)) : operatorAction o R A φ = 1 := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk _) (SkeinAlgebra.map_apply_of_isSmoothlyIsotopicToId φ.2.1.1
    (φ : F ≃ₜ F).injective φ.2.2.1 hφ x)

end QuantumRep

open QuantumRep

variable [Fact (Module.finrank ℝ E = 2)] [T2Space F]
  (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The quantum representation of the mapping class group of `F` at the parameter `A`: the class
of a diffeomorphism `φ` sends the operator of a skein to the operator of its image under
`φ × id`. Where the operator algebra is `End V` of a finite-dimensional state space `V`, the
automorphism group is `PGL V`, so this is the projective representation on `V` and its kernel
consists of the mapping classes acting on `V` as scalars.

-/
def quantumRepresentation : MappingClassGroup o (∅ : Set F) →*
    (OperatorAlgebra o R A ≃ₐ[R] OperatorAlgebra o R A) :=
  QuotientGroup.lift _ ((AlgEquiv.algHomUnitsEquiv R _).toMonoidHom.comp
    (operatorAction o R A).toHomUnits) fun φ hφ => by
    refine MonoidHom.mem_ker.2 (AlgEquiv.ext fun x => ?_)
    exact DFunLike.congr_fun (operatorAction_of_isotopic o R A hφ) x

lemma quantumRepresentation_mk_apply (φ : markedDiffeomorphismGroup o (∅ : Set F))
    (x : SkeinAlgebra o R A) :
    quantumRepresentation o R A (MappingClassGroup.mk o ∅ φ) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (SkeinAlgebra.inducedMap R A φ.2.1.1 (φ : F ≃ₜ F).injective φ.2.2.1 x) :=
  rfl

end Canon
