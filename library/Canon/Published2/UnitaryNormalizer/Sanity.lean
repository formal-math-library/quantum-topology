import Canon.Published2.UnitaryNormalizer
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tests for the normaliser of a star subalgebra

* Link: in a C*-algebra the normaliser of a closed subalgebra is that of its group of unitaries.
* For a finite-dimensional subalgebra it is enough that `u N u*` lies in `N`.
* A unitary matrix normalises the diagonal matrices exactly when every column has only one entry
  that is not zero.
-/

namespace Published2.UnitaryNormalizerSanity

section General

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (N M : StarSubalgebra ℂ B)

/-- For a finite-dimensional subalgebra it is enough that it is mapped into itself. -/
theorem mem_iff_of_finiteDimensional [FiniteDimensional ℂ N] (u : unitary B) :
    u ∈ unitaryNormalizer N M ↔ (u : B) ∈ M ∧ ∀ x ∈ N, u * x * star (u : B) ∈ N := by
  refine and_congr_right fun _ => ⟨fun h x hx => (h x).2 hx, fun h x => ⟨fun hx => ?_, h x⟩⟩
  let f : N →ₗ[ℂ] N := (Unitary.conjStarAlgAut ℂ B u).toAlgEquiv.toLinearMap.restrict
    (p := N.toSubalgebra.toSubmodule) (q := N.toSubalgebra.toSubmodule) h
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext ((Unitary.conjStarAlgAut ℂ B u).injective (congrArg Subtype.val hxy))
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hf ⟨_, hx⟩
  exact (Unitary.conjStarAlgAut ℂ B u).injective (congrArg Subtype.val hy) ▸ y.2

end General

section CStarAlgebra

variable {B : Type*} [CStarAlgebra B]

/-- Link. In a C*-algebra the normaliser of a closed subalgebra is that of its group of
unitaries. -/
theorem mem_iff_mem_normalizer (N : StarSubalgebra ℂ B) (hN : IsClosed (N : Set B)) (u : unitary B) :
    u ∈ unitaryNormalizer N ⊤ ↔ u ∈ Subgroup.normalizer {v : unitary B | (v : B) ∈ N} := by
  have key : ∀ u ∈ Subgroup.normalizer {v : unitary B | (v : B) ∈ N}, ∀ x ∈ N,
      Unitary.conjStarAlgAut ℂ B u x ∈ N := by
    intro u hu x hx
    have h := CStarAlgebra.span_unitary (A := N)
    have hx' : (⟨x, hx⟩ : N) ∈ Submodule.span ℂ (unitary N : Set N) := h ▸ Submodule.mem_top
    suffices ∀ y ∈ Submodule.span ℂ (unitary N : Set N), Unitary.conjStarAlgAut ℂ B u y ∈ N from
      this _ hx'
    intro y hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      exact (hu ⟨v, congrArg Subtype.val hv.1, congrArg Subtype.val hv.2⟩).1 v.2
    | zero => simp
    | add v w _ _ hv hw =>
      rw [AddMemClass.coe_add, map_add]
      exact add_mem hv hw
    | smul c v _ hv => simpa using N.smul_mem hv c
  refine ⟨fun h v => (h.2 v).symm, fun h => ⟨trivial, fun x => ⟨fun hx => ?_, key u h x⟩⟩⟩
  have := key _ (inv_mem h) _ hx
  rwa [← StarAlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this

end CStarAlgebra

section Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The diagonal matrices. -/
def diagonal : StarSubalgebra ℂ (Matrix n n ℂ) where
  carrier := {a | ∀ i j, i ≠ j → a i j = 0}
  mul_mem' {a b} ha hb i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases eq_or_ne i k with rfl | hik
    · rw [hb _ _ hij, mul_zero]
    · rw [ha _ _ hik, zero_mul]
  add_mem' ha hb i j hij := by rw [Matrix.add_apply, ha i j hij, hb i j hij, add_zero]
  algebraMap_mem' r i j hij := by simp [Matrix.algebraMap_matrix_apply, hij]
  star_mem' ha i j hij := by rw [Matrix.star_apply, ha j i hij.symm, star_zero]

/-- Example and non-example. A unitary matrix normalises the diagonal matrices exactly when every
column has only one entry that is not zero. -/
theorem mem_diagonal_iff (u : unitary (Matrix n n ℂ)) : u ∈ unitaryNormalizer (diagonal n) ⊤ ↔
    ∀ i j k, i ≠ j → (u : Matrix n n ℂ) i k = 0 ∨ (u : Matrix n n ℂ) j k = 0 := by
  have : FiniteDimensional ℂ (diagonal n) :=
    inferInstanceAs (FiniteDimensional ℂ (diagonal n).toSubalgebra.toSubmodule)
  have key : ∀ x ∈ diagonal n, ∀ i j, ((u : Matrix n n ℂ) * x * star (u : Matrix n n ℂ)) i j =
      ∑ k, (u : Matrix n n ℂ) i k * x k k * star ((u : Matrix n n ℂ) j k) := fun x hx i j => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hl => by rw [hx l k hl, mul_zero])
      (by simp), Matrix.star_apply]
  rw [mem_iff_of_finiteDimensional]
  refine ⟨fun h i j k hij => ?_, fun h => ⟨trivial, fun x hx i j hij => ?_⟩⟩
  · have hk : Matrix.single k k 1 ∈ diagonal n := fun i j hij =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun h => hij (h.1.symm.trans h.2)
    have := h.2 _ hk i j hij
    rw [key _ hk, Finset.sum_eq_single k (fun l _ hl => by simp [hl.symm]) (by simp)] at this
    simpa using this
  · rw [key x hx]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases h i j k hij with h | h <;> simp [h]

end Matrix

end Published2.UnitaryNormalizerSanity
