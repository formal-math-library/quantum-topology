import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftMonogon
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftUnknot
import Canon.Other.Proofs.Skein.Marked.MullerAlgebra

/-!
# The slide as a homomorphism

The values of the slid links satisfy the relations of the Muller skein algebra, so they give a
homomorphism of algebras into the reduced stated skein algebra. It ends in the subalgebra of the
tangles with all signs `+`.

## Main declarations

* `Canon.MarkedSurface.ShiftBoxes.shiftHom`
* `Canon.MarkedSurface.ShiftBoxes.shiftHom_mk`
* `Canon.MarkedSurface.ShiftBoxes.shiftHom_mem_plusSubalgebra`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S) {R : Type*} [CommRing R] (v : Rˣ)

/-- The values respect the relations of the Muller skein algebra. -/
lemma lift_shiftValue_eq {a b : FreeAlgebra R (Link S)} (h : mullerRelation S R v a b) :
    FreeAlgebra.lift R (B.shiftValue v) a = FreeAlgebra.lift R (B.shiftValue v) b := by
  rcases h with ⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X, Y, L, h, rfl, rfl⟩ |
    ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, h, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ | ⟨L, h, rfl, rfl⟩ <;>
    simp only [map_mul, map_add, map_smul, map_one, map_zero, FreeAlgebra.lift_ι_apply]
  exacts [B.shiftValue_eq_of_isHomotopic v h, B.shiftValue_empty v, B.shiftValue_mul v h,
    B.shiftValue_eq_smul_of_sameCrossings v h, B.shiftValue_kauffman v h,
    B.shiftValue_unknotRemoval v h, B.shiftValue_eq_zero_of_hasMonogon v h]

/-- The homomorphism from the Muller skein algebra to the reduced stated skein algebra that slides
the ends of links off the marked points. -/
def shiftHom : MullerAlgebra S R v →ₐ[R] ReducedStatedSkeinAlgebra S v :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (B.shiftValue v), fun _ _ h => B.lift_shiftValue_eq v h⟩

@[simp] lemma shiftHom_mk (L : Link S) :
    B.shiftHom v (MullerAlgebra.mk R v L) = B.shiftValue v L := by
  rw [shiftHom, MullerAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The value of a link is a combination of tangles with all signs `+`. -/
lemma shiftValue_mem_plusSubalgebra (L : Link S) :
    B.shiftValue v L ∈ ReducedStatedSkeinAlgebra.plusSubalgebra S v :=
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, B.isPlus_shiftTangle _, rfl⟩)

/-- The homomorphism ends in the subalgebra of tangles with all signs `+`. -/
theorem shiftHom_mem_plusSubalgebra (x : MullerAlgebra S R v) :
    B.shiftHom v x ∈ ReducedStatedSkeinAlgebra.plusSubalgebra S v := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (mullerRelation S R v) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 L =>
    show B.shiftHom v (MullerAlgebra.mk R v L) ∈ _
    rw [shiftHom_mk]
    exact B.shiftValue_mem_plusSubalgebra v L
  | mul a c ha hc => rw [map_mul, map_mul]; exact mul_mem ha hc
  | add a c ha hc => rw [map_add, map_add]; exact add_mem ha hc

variable {L : Link S}

end Canon.MarkedSurface.ShiftBoxes
