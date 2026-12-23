/-
Tests for the products of handle commutators and for the standard separating curves.
-/
import Canon.Published2.HeisenbergGroup
import Canon.Published2.SurfaceGroup.Handles
import Canon.Published2.SurfaceGroup.Homology

/-!
# Tests for handles and separating curves

The words for no handle, for one handle and for all handles, the two sides of a separating curve,
the homology class of the curve, which is trivial, and its class in the group of the closed surface,
which is not trivial when there are handles on both sides.
-/

namespace Published2.SurfaceGroupHandlesSanity

open Published2.SurfaceGroup commutatorElement

variable {g : ℕ}

/-- Value. The word of all handles in their order is the relator of the closed surface. -/
theorem handleWord_finRange : handleWord (List.finRange g) = SurfaceGroup.relator g := by
  rw [handleWord, ← List.ofFn_eq_map]
  rfl

/-- Property. The word of two lists of handles is the product of their words. -/
theorem handleWord_append (l l' : List (Fin g)) :
    handleWord (l ++ l') = handleWord l * handleWord l' := by
  rw [handleWord, List.map_append, List.prod_append]
  rfl

/-- Value. The curve around the first handle is the commutator of its generators. -/
theorem separatingWord_one : separatingWord (g + 1) 1 =
    ⁅(FreeGroup.of (Sum.inl 0) : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1))),
      FreeGroup.of (Sum.inr 0)⁆ := by
  rw [separatingWord, List.finRange_succ]
  exact mul_one _

/-- Value. The curve with all handles on one side is the relator, which is trivial on the closed
surface. -/
theorem separatingWord_self : separatingWord g g = SurfaceGroup.relator g := by
  rw [separatingWord, List.take_of_length_le List.length_finRange.le, handleWord_finRange]

/-- Property. On the closed surface the curve is the inverse of the product over the handles on its
other side. -/
theorem mk_separatingWord (h : ℕ) :
    (PresentedGroup.mk {SurfaceGroup.relator g} (separatingWord g h))⁻¹ =
      PresentedGroup.mk {SurfaceGroup.relator g} (handleWord ((List.finRange g).drop h)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, separatingWord, ← handleWord_append, List.take_append_drop, handleWord_finRange]
  exact PresentedGroup.one_of_mem rfl

/-- Property. A separating curve bounds a subsurface, so its homology class is trivial. -/
theorem homologyClass_handleWord (R : Type*) [Ring R] (l : List (Fin g)) :
    homologyClass R g (PresentedGroup.mk _ (handleWord l)) = 1 := by
  rw [handleWord, map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  change homologyClass R g (PresentedGroup.mk _ ⁅FreeGroup.of (Sum.inl i), _⁆) = 1
  rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- The form `(a, b), (a', b') ↦ a b'` on pairs of integers. -/
def productForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun p q => p.1 * q.2) (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _) fun _ _ _ => mul_left_comm _ _ _

/-- The central elements of the Heisenberg group of the form. -/
def central : Multiplicative ℤ →* HeisenbergGroup productForm :=
  MonoidHom.mk' (fun s => ((0, s.toAdd) : (ℤ × ℤ) × ℤ)) fun s t => by
    change ((0, s.toAdd + t.toAdd) : (ℤ × ℤ) × ℤ) =
      (0 + 0, s.toAdd + t.toAdd + productForm 0 0)
    rw [map_zero, add_zero, add_zero]

/-- Value. With handles on both sides the separating curve is not trivial in the group of the closed
surface: it is an essential curve. -/
theorem mk_separatingWord_ne_one {h : ℕ} (h0 : 0 < h) (hg : h < g) :
    PresentedGroup.mk {SurfaceGroup.relator g} (separatingWord g h) ≠ 1 := by
  let first : Fin g := ⟨0, h0.trans hg⟩
  let last : Fin g := ⟨h, hg⟩
  have hfl : last ≠ first := fun e => h0.ne' (congrArg Fin.val e)
  let X : HeisenbergGroup productForm := ((1, 0), 0)
  let Y : HeisenbergGroup productForm := ((0, 1), 0)
  let c : Fin g → ℤ := fun i => (if i = first then 1 else 0) - if i = last then 1 else 0
  let s : Fin g ⊕ Fin g → HeisenbergGroup productForm :=
    Sum.elim (fun i => if i = first then X else if i = last then Y else 1)
      fun i => if i = first then Y else if i = last then X else 1
  have hc : ∀ i, ⁅s (Sum.inl i), s (Sum.inr i)⁆ = central (Multiplicative.ofAdd (c i)) := by
    intro i
    have h1 : ⁅X, Y⁆ = central (Multiplicative.ofAdd 1) := by
      rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
      rfl
    rcases eq_or_ne i first with rfl | hi
    · simpa [s, c, hfl.symm] using h1
    rcases eq_or_ne i last with rfl | hi'
    · simpa [s, c, hfl] using (commutatorElement_inv X Y).symm.trans (congrArg _ h1)
    · simp [s, c, hi, hi']
  have key : ∀ l : List (Fin g), l.Nodup → FreeGroup.lift s (handleWord l) =
      central (Multiplicative.ofAdd (∑ i ∈ l.toFinset, c i)) := by
    intro l hl
    rw [handleWord, map_list_prod, List.map_map, List.sum_toFinset c hl, ofAdd_list_prod,
      map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    refine (map_commutatorElement (FreeGroup.lift s) _ _).trans ?_
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact hc i
  have hs : ∀ r ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift s r = 1 := by
    rintro _ rfl
    rw [← handleWord_finRange, key _ (List.nodup_finRange g), List.toFinset_finRange,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hmem : ∀ i : Fin g, i ∈ ((List.finRange g).take h).toFinset ↔ i.val < h := by
    intro i
    rw [List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa using (lt_min_iff.1 hj).1
    · intro hi
      exact ⟨i.val, lt_min hi (by simp), by simp⟩
  intro h1
  have h2 := congrArg (PresentedGroup.toGroup hs) h1
  rw [map_one] at h2
  change FreeGroup.lift s (separatingWord g h) = 1 at h2
  rw [separatingWord, key _ ((List.nodup_finRange g).take), Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos ((hmem first).2 h0),
    if_neg (mt (hmem last).1 (lt_irrefl h))] at h2
  exact one_ne_zero (congrArg Prod.snd h2)

end Published2.SurfaceGroupHandlesSanity
