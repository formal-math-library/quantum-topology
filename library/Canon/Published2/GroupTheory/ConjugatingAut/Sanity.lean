import Canon.Published2.GroupTheory.ConjugatingAut
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.FinCases

/-!
# Tests for automorphisms that preserve conjugacy classes

* The stabiliser consists of the automorphisms that fix the conjugacy classes.  It contains the
  inner automorphisms, and in a commutative group those that fix the elements.
* Basis-conjugating automorphisms are trivial on the abelianization.
* A partial conjugation in the free group of rank three is basis-conjugating and not inner.
* The exchange of two generators is not basis-conjugating.
-/

namespace Published2.ConjugatingAut.Sanity

open FreeGroup

variable {G ι : Type*} [Group G] (w : ι → G)

/-- The elements of the stabiliser fix the conjugacy classes. -/
theorem mem_iff_map_mk (φ : MulAut G) : φ ∈ classStabilizer w ↔
    ∀ i, ConjClasses.map φ.toMonoidHom (ConjClasses.mk (w i)) = ConjClasses.mk (w i) :=
  forall_congr' fun _ => isConj_comm.trans ConjClasses.mk_eq_mk_iff_isConj.symm

/-- Inner automorphisms preserve all conjugacy classes. -/
theorem conj_mem (g : G) : MulAut.conj g ∈ classStabilizer w := fun _ => isConj_iff.2 ⟨g, rfl⟩

/-- In a commutative group the stabiliser consists of the automorphisms that fix the elements. -/
theorem mem_iff_of_comm {A : Type*} [CommGroup A] (w : ι → A) (φ : MulAut A) :
    φ ∈ classStabilizer w ↔ ∀ i, φ (w i) = w i :=
  forall_congr' fun _ => isConj_iff_eq.trans eq_comm

/-- Basis-conjugating automorphisms are trivial on the abelianization. -/
theorem abelianization_of_eq {α : Type*} {φ : MulAut (FreeGroup α)} (hφ : φ ∈ basisConjugating α)
    (x : FreeGroup α) : Abelianization.of (φ x) = Abelianization.of x := by
  have : (Abelianization.of.comp φ.toMonoidHom : FreeGroup α →* _) = Abelianization.of :=
    FreeGroup.ext_hom _ _ fun a => (isConj_iff_eq.1 (Abelianization.of.map_isConj (hφ a))).symm
  exact DFunLike.congr_fun this x

/-- The partial conjugation of the first of three generators by the second one. -/
def partialConj : MulAut (FreeGroup (Fin 3)) :=
  MonoidHom.toMulEquiv
    (lift ![of 1 * of 0 * (of 1)⁻¹, of 1, of 2]) (lift ![(of 1)⁻¹ * of 0 * of 1, of 1, of 2])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [mul_assoc])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [mul_assoc])

/-- It is basis-conjugating. -/
theorem partialConj_mem : partialConj ∈ basisConjugating (Fin 3) := fun i => by
  fin_cases i
  · exact isConj_iff.2 ⟨of 1, by simp [partialConj]⟩
  · exact isConj_iff.2 ⟨1, by simp [partialConj]⟩
  · exact isConj_iff.2 ⟨1, by simp [partialConj]⟩

/-- It is not an inner automorphism. -/
theorem partialConj_ne_conj (g : FreeGroup (Fin 3)) : MulAut.conj g ≠ partialConj := by
  intro h
  let f : FreeGroup (Fin 3) →* Equiv.Perm (Fin 3) :=
    lift ![Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 1 2]
  have key : ∀ s : Equiv.Perm (Fin 3), s * Equiv.swap 0 1 * s⁻¹ = Equiv.swap 0 1 →
      s * Equiv.swap 1 2 * s⁻¹ = Equiv.swap 1 2 →
      s * Equiv.swap 1 2 * s⁻¹ ≠ Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ := by
    decide
  have hf (i : Fin 3) := congrArg f (DFunLike.congr_fun h (of i))
  refine key (f g) ?_ ?_ ?_
  · simpa [f, partialConj] using hf 1
  · simpa [f, partialConj] using hf 2
  · simpa [f, partialConj] using hf 0

/-- The exchange of two generators is not basis-conjugating. -/
theorem swap_notMem : freeGroupCongr (Equiv.swap false true) ∉ basisConjugating Bool := fun h => by
  have := congrArg (Abelianization.lift (lift fun b : Bool => Multiplicative.ofAdd (b.toNat : ℤ)))
    (abelianization_of_eq h (of true))
  simp at this
  exact one_ne_zero (Multiplicative.ofAdd.injective this).symm

end Published2.ConjugatingAut.Sanity
