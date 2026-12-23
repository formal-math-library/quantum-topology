/-
Tests for homomorphisms out of reduced free groups.
-/
import Canon.Published2.ReducedFreeGroup.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm

/-!
# Tests for homomorphisms out of reduced free groups

Homomorphisms out of a reduced free group are the same as families of elements that commute with
their conjugates; two transpositions of three points are not such a family. Deleting a generator
kills exactly the normal subgroup that it generates.
-/

namespace Published2.ReducedFreeGroup.Sanity

variable {α β γ G : Type*} [Group G]

/-- Two homomorphisms out of a reduced free group that agree on the generators are equal. -/
theorem hom_ext {φ ψ : ReducedFreeGroup α →* G}
    (h : ∀ i, φ (ReducedFreeGroup.mk α (.of i)) = ψ (ReducedFreeGroup.mk α (.of i))) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ fun i => h i)

/-- Value. The homomorphism of the universal property on a word. -/
theorem lift_mk (f : α → G) (hf) (w : FreeGroup α) :
    lift f hf (ReducedFreeGroup.mk α w) = FreeGroup.lift f w := rfl

/-- Property. The homomorphism of the universal property is the only one with the given values on
the generators. -/
theorem lift_unique (f : α → G) (hf) (φ : ReducedFreeGroup α →* G) :
    (∀ i, φ (ReducedFreeGroup.mk α (.of i)) = f i) ↔ φ = lift f hf :=
  ⟨fun h => hom_ext fun i => by rw [h, lift_mk, FreeGroup.lift_apply_of],
    fun h i => by rw [h, lift_mk, FreeGroup.lift_apply_of]⟩

/-- Property. The images of the generators under any homomorphism commute with their conjugates, so
every homomorphism comes from the universal property. -/
theorem exists_eq_lift (φ : ReducedFreeGroup α →* G) :
    ∃ hf, φ = lift (fun i => φ (ReducedFreeGroup.mk α (.of i))) hf := by
  refine ⟨fun i g hg => ?_, hom_ext fun i => by rw [lift_mk, FreeGroup.lift_apply_of]⟩
  obtain ⟨a, rfl⟩ : g ∈ φ.range := (Subgroup.closure_le _).2
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) hg
  rw [← map_inv, ← map_mul, ← map_mul]
  refine Commute.map ?_ φ
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ a
  exact commutatorElement_eq_one_iff_commute.1
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨(i, w), rfl⟩))

/-- Example. In a commutative group every family extends: the exponent sum of a generator. -/
theorem exists_exponentSum [DecidableEq α] (i : α) : ∃ φ : ReducedFreeGroup α →* Multiplicative ℤ,
    ∀ j, φ (ReducedFreeGroup.mk α (.of j)) = .ofAdd (if j = i then 1 else 0) :=
  ⟨lift (fun j => .ofAdd (if j = i then 1 else 0)) fun _ _ _ => Commute.all _ _, fun j => by
    rw [lift_mk, FreeGroup.lift_apply_of]⟩

/-- Value. The homomorphism to the integers with the values `2` and `3` on two generators. -/
theorem lift_two_three (hf) : lift ![Multiplicative.ofAdd (2 : ℤ), Multiplicative.ofAdd 3] hf
    (ReducedFreeGroup.mk (Fin 2) (.of 0 * (.of 1)⁻¹ * .of 0)) = Multiplicative.ofAdd 1 := by
  simp [lift_mk, ← ofAdd_neg, ← ofAdd_add]

/-- Non-example. No homomorphism sends the two generators to two transpositions of three points:
these do not commute with their conjugates. -/
theorem not_exists_transpositions : ¬ ∃ φ : ReducedFreeGroup (Fin 2) →* Equiv.Perm (Fin 3),
    φ (ReducedFreeGroup.mk _ (.of 0)) = Equiv.swap 0 1 ∧
      φ (ReducedFreeGroup.mk _ (.of 1)) = Equiv.swap 1 2 := by
  rintro ⟨φ, h0, h1⟩
  obtain ⟨hf, -⟩ := exists_eq_lift φ
  have := hf 0 _ (Subgroup.subset_closure ⟨1, rfl⟩)
  simp only [h0, h1] at this
  exact absurd this (by simp only [Commute, SemiconjBy]; decide)

/-- Value. The homomorphism of a map between sets of generators on a word. -/
theorem map_mk (f : α → β) (w : FreeGroup α) :
    map f (ReducedFreeGroup.mk α w) = ReducedFreeGroup.mk β (FreeGroup.map f w) := by
  have : (map f).comp (ReducedFreeGroup.mk α) = (ReducedFreeGroup.mk β).comp (FreeGroup.map f) :=
    FreeGroup.ext_hom _ _ fun i => by simp [map, lift_mk]
  exact DFunLike.congr_fun this w

/-- Property. Functoriality. -/
theorem map_id_comp (f : α → β) (g : β → γ) :
    map (id : α → α) = MonoidHom.id _ ∧ (map g).comp (map f) = map (g ∘ f) :=
  ⟨hom_ext fun i => by simp [map_mk], hom_ext fun i => by simp [map_mk]⟩

/-- Value. The deleted generator goes to `1`. -/
theorem delete_self {n : ℕ} (k : Fin (n + 1)) :
    delete k (ReducedFreeGroup.mk _ (.of k)) = 1 := by
  simp [delete, lift_mk]

/-- Value. The generators that are not deleted keep their order. -/
theorem delete_succAbove {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    delete k (ReducedFreeGroup.mk _ (.of (k.succAbove i))) = ReducedFreeGroup.mk _ (.of i) := by
  simp [delete, lift_mk]

/-- Value. Deleting the first of two generators from a word. -/
theorem delete_word : delete 0 (ReducedFreeGroup.mk (Fin 2) (.of 0 * .of 1 ^ 2)) =
    ReducedFreeGroup.mk (Fin 1) (.of 0 ^ 2) := by
  have := delete_succAbove (0 : Fin 2) 0
  rw [Fin.succAbove_zero, Fin.succ_zero_eq_one] at this
  rw [map_mul, map_mul, map_pow, map_pow, this, delete_self, one_mul, map_pow]

/-- Property. Deleting the generator that an inclusion leaves out undoes the inclusion. -/
theorem delete_map {n : ℕ} (k : Fin (n + 1)) (a : ReducedFreeGroup (Fin n)) :
    delete k (map k.succAbove a) = a := by
  have : (delete k).comp (map k.succAbove) = MonoidHom.id _ :=
    hom_ext fun i => by simp [map_mk, delete_succAbove]
  exact DFunLike.congr_fun this a

/-- Property. Deleting a generator kills exactly the normal subgroup that it generates. -/
theorem ker_delete {n : ℕ} (k : Fin (n + 1)) :
    (delete k).ker = Subgroup.normalClosure {ReducedFreeGroup.mk _ (.of k)} := by
  refine le_antisymm (fun a ha => ?_) (Subgroup.normalClosure_le_normal ?_)
  · generalize hN : Subgroup.normalClosure {ReducedFreeGroup.mk _ (.of k)} = N
    have : N.Normal := hN ▸ inferInstance
    have hk : ReducedFreeGroup.mk _ (.of k) ∈ N := hN ▸ Subgroup.subset_normalClosure rfl
    let q := QuotientGroup.mk' N
    have hq : q.comp ((map k.succAbove).comp (delete k)) = q := hom_ext fun i => by
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨i, rfl⟩
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, delete_self, map_one, map_one]
        exact ((QuotientGroup.eq_one_iff _).2 hk).symm
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, delete_succAbove, map_mk, FreeGroup.map.of]
    have h := DFunLike.congr_fun hq a
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.mem_ker.1 ha, map_one, map_one] at h
    exact (QuotientGroup.eq_one_iff a).1 h.symm
  · rintro _ rfl
    exact delete_self k

end Published2.ReducedFreeGroup.Sanity
