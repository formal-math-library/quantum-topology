/-
The SU(2)-BHMV quantum representation of the mapping class group of a surface.
-/
import Canon.QuantumRep.Basic
import Canon.Lemmas.QuantumRep.Homomorphism
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The SU(2)-BHMV quantum representation of a mapping class group

The SU(2) theory of Blanchet, Habegger, Masbaum and Vogel with the colours `0, …, k - 2` is the
theory of the Kauffman bracket at a primitive `4 k`-th root of unity.  It attaches to an oriented
surface a finite-dimensional vector space on which the mapping class group acts projectively,
and the action of a mapping class carries the operator of a framed link of the thickened surface
to the operator of the image of the link.

## Main definition

* `QuantumRep.bhmvRep o k A`: this projective representation of the mapping class group of the
  surface, as a group homomorphism into the automorphisms of the space of operators.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The **SU(2)-BHMV quantum representation** `ρ_k` of the mapping class group of the oriented
surface `S`, at a primitive `4 k`-th root of unity `A`: the group homomorphism that sends a
mapping class to the automorphism of the space of curve operators of the theory which carries
the operator of each framed link `L` of the thickened surface to the operator of the image of
`L` under `f × id`, for every diffeomorphism `f` in the class.  This automorphism is the
conjugation by any linear map in the projective class that the theory attaches to the mapping
class.

See more: standard textbooks
Convention: `ρ_k(f)` in `PAut(V_k(Σ))` is given by its conjugation on `End(V_k(Σ))` (`PAut V ≃ Aut (End V)`), in the skein form `QuantumRep.OperatorSpace`; `V_k` is the theory at a primitive `4 k`-th root of unity `A`; a surface with boundary has its boundary coloured by `0`; `k < 2`: same formula. -/
def bhmvRep [T2Space S] (o : Manifold.Orientation I S) (k : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * k)}) :
    Surface.Mod o (∅ : Set S) →* (OperatorSpace o ∅ A 0 0 ≃ₗ[ℂ] OperatorSpace o ∅ A 0 0) :=
  MonoidHom.mk' (fun φ => rep o ∅ A 0 0 φ) fun φ ψ =>
    rep_mul (preservesColours_empty 0 φ) (preservesColours_empty 0 ψ)

end QuantumRep
