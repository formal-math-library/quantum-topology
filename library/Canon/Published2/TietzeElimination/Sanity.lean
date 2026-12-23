import Canon.Published2.TietzeElimination
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-!
# Tests for the elimination of a generator

The values at the generators, words without the eliminated generator, the isomorphism of the
presented groups, the kernel, and an example with two generators.
-/

namespace Published2.Tietze.Sanity

open FreeGroup

variable {α : Type*} [DecidableEq α] (a : α) (T : FreeGroup {x : α // x ≠ a})

/-- The eliminated generator is replaced by the word. -/
theorem eliminate_of_self : eliminate a T (of a) = T := by
  simp [eliminate]

/-- The other generators stay. -/
theorem eliminate_of (x : {x : α // x ≠ a}) : eliminate a T (of (x : α)) = of x := by
  simp [eliminate, x.2]

/-- A word without the eliminated generator is unchanged. -/
theorem eliminate_map_val (w : FreeGroup {x : α // x ≠ a}) :
    eliminate a T (map Subtype.val w) = w := by
  have h : (eliminate a T).comp (map Subtype.val) = MonoidHom.id _ :=
    ext_hom _ _ fun x => by simp [eliminate_of]
  exact DFunLike.congr_fun h w

/-- In a group in which the generators satisfy `a = T`, a word keeps its value when `a` is
eliminated. -/
theorem lift_eliminate {G : Type*} [Group G] (f : α → G)
    (hf : lift (fun x : {x : α // x ≠ a} => f x) T = f a) (w : FreeGroup α) :
    lift (fun x : {x : α // x ≠ a} => f x) (eliminate a T w) = lift f w := by
  have h : (lift fun x : {x : α // x ≠ a} => f x).comp (eliminate a T) = lift f := by
    refine ext_hom _ _ fun x => ?_
    by_cases hx : x = a
    · subst hx
      simp [eliminate_of_self, hf]
    · simpa using congrArg (lift fun x : {x : α // x ≠ a} => f x) (eliminate_of a T ⟨x, hx⟩)
  exact DFunLike.congr_fun h w

/-- **The Tietze transformation.** The group with the relations `R` and `a = T` is presented
without the generator `a` by the relations `R` with `T` in place of `a`. -/
theorem exists_presentedGroup_equiv (R : Set (FreeGroup α)) :
    ∃ e : PresentedGroup (insert (of a * (map Subtype.val T)⁻¹) R) ≃*
        PresentedGroup (eliminate a T '' R),
      ∀ w, e (PresentedGroup.mk _ w) = PresentedGroup.mk _ (eliminate a T w) := by
  set S := insert (of a * (map Subtype.val T)⁻¹) R
  have hval : ∀ w : FreeGroup α,
      PresentedGroup.mk S (map Subtype.val (eliminate a T w)) = PresentedGroup.mk S w := by
    intro w
    have hl : ∀ v, lift (fun x : {x : α // x ≠ a} => PresentedGroup.mk S (of (x : α))) v =
        PresentedGroup.mk S (map Subtype.val v) := fun v =>
      DFunLike.congr_fun (ext_hom (lift fun x : {x : α // x ≠ a} => PresentedGroup.mk S (of x.1))
        ((PresentedGroup.mk S).comp (map Subtype.val)) fun x => by simp) v
    have hT : PresentedGroup.mk S (map Subtype.val T) = PresentedGroup.mk S (of a) :=
      (PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_insert _ _)).symm
    have h := lift_eliminate a T (fun x => PresentedGroup.mk S (of x)) ((hl T).trans hT) w
    rw [hl] at h
    exact h.trans (DFunLike.congr_fun (ext_hom (lift fun x => PresentedGroup.mk S (of x))
      (PresentedGroup.mk S) fun x => by simp) w)
  let f : PresentedGroup S →* PresentedGroup (eliminate a T '' R) :=
    QuotientGroup.lift _ ((PresentedGroup.mk _).comp (eliminate a T))
      (Subgroup.normalClosure_le_normal (by
        rintro w (rfl | hw)
        · simp [MonoidHom.mem_ker, eliminate_of_self, eliminate_map_val]
        · exact PresentedGroup.one_of_mem (Set.mem_image_of_mem _ hw)))
  let g : PresentedGroup (eliminate a T '' R) →* PresentedGroup S :=
    QuotientGroup.lift _ ((PresentedGroup.mk S).comp (map Subtype.val))
      (Subgroup.normalClosure_le_normal (by
        rintro _ ⟨w, hw, rfl⟩
        exact (hval w).trans (PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ hw))))
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩, fun w => rfl⟩
  · refine Function.LeftInverse.injective (g := g) fun x => ?_
    induction x with | _ w => exact hval w
  · refine Function.RightInverse.surjective (g := g) fun x => ?_
    induction x with | _ w => exact congrArg (PresentedGroup.mk _) (eliminate_map_val a T w)

/-- The words that the elimination makes trivial are the consequences of the relation `a = T`. -/
theorem ker_eliminate :
    (eliminate a T).ker = Subgroup.normalClosure {of a * (map Subtype.val T)⁻¹} := by
  obtain ⟨e, he⟩ := exists_presentedGroup_equiv a T ∅
  ext w
  have h := (MulEquiv.map_eq_one_iff e (x := PresentedGroup.mk _ w))
  rw [he, PresentedGroup.mk_eq_one_iff, PresentedGroup.mk_eq_one_iff, Set.image_empty,
    Subgroup.normalClosure_empty, Subgroup.mem_bot, insert_empty_eq] at h
  exact h

/-- When the generator `b` is replaced by `a²`, the word `b a` becomes `a³`, and the commutator of
`a` and `b` becomes trivial. -/
theorem eliminate_two :
    eliminate (1 : Fin 2) (of ⟨0, by decide⟩ ^ 2) (of 1 * of 0) = of ⟨0, by decide⟩ ^ 3 ∧
      eliminate (1 : Fin 2) (of ⟨0, by decide⟩ ^ 2) (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹) = 1 := by
  have h := eliminate_of (1 : Fin 2) (of ⟨0, by decide⟩ ^ 2) ⟨0, by decide⟩
  constructor
  · rw [_root_.map_mul, eliminate_of_self, h]
    group
  · simp only [_root_.map_mul, _root_.map_inv, eliminate_of_self, h]
    group

end Published2.Tietze.Sanity
