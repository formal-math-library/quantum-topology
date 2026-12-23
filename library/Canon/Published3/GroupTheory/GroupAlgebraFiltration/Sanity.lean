/-
Tests of the filtration of a group algebra that a series of subgroups induces.
-/
import Canon.Lemmas.Braid.MarkedWord.LowerCentral
import Canon.Published3.GroupTheory.GroupAlgebraFiltration

/-!
# Tests of the filtration of a group algebra

* The filtration is decreasing and multiplicative, and `g - 1` lies in its `i`-th term for every `g`
  in the `i`-th subgroup; it is the smallest filtration with these properties.
* For a series that starts with the group itself, the term of index `0` is the group algebra and the
  term of index `1` is the augmentation ideal.
* The lower central series gives the powers of the augmentation ideal.
* The constant series of the whole group gives the augmentation ideal in every positive degree, and
  the constant series of the trivial group gives zero there.
-/

namespace Published3.GroupAlgebraFiltrationSanity

open MonoidAlgebra

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {F : ℕ → Subgroup G}

/-- The filtration is decreasing. -/
theorem groupAlgebraFiltration_antitone : Antitone (groupAlgebraFiltration k F) := by
  intro i j h
  refine Submodule.span_mono ?_
  rintro x ⟨l, hl, hs, rfl⟩
  exact ⟨l, hl, h.trans hs, rfl⟩

/-- The unit lies in the term of index `0`. -/
theorem one_mem_groupAlgebraFiltration : 1 ∈ groupAlgebraFiltration k F 0 :=
  Submodule.subset_span ⟨[], by simp, by simp, by simp⟩

/-- For `g` in the `i`-th subgroup the element `g - 1` lies in the `i`-th term. -/
theorem of_sub_one_mem_groupAlgebraFiltration {i : ℕ} (hi : 1 ≤ i) {g : G} (hg : g ∈ F i) :
    of k G g - 1 ∈ groupAlgebraFiltration k F i :=
  Submodule.subset_span ⟨[(i, g)], by simp [hi, hg], by simp, by simp⟩

/-- The filtration is multiplicative. -/
theorem groupAlgebraFiltration_mul_le (i j : ℕ) :
    groupAlgebraFiltration k F i * groupAlgebraFiltration k F j ≤
      groupAlgebraFiltration k F (i + j) := by
  rw [groupAlgebraFiltration, groupAlgebraFiltration, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨l, hl, hi, rfl⟩, _, ⟨m, hm, hj, rfl⟩, rfl⟩
  refine ⟨l ++ m, fun p hp => ?_, ?_, by simp⟩
  · exact (List.mem_append.1 hp).elim (hl p) (hm p)
  · simpa using add_le_add hi hj

/-- It is the smallest decreasing multiplicative filtration by submodules whose term of index `0`
contains the unit and whose `i`-th term contains `g - 1` for all `g` in the `i`-th subgroup. -/
theorem groupAlgebraFiltration_le {E : ℕ → Submodule k (MonoidAlgebra k G)} (hE : Antitone E)
    (h1 : 1 ∈ E 0) (hmul : ∀ i j, E i * E j ≤ E (i + j))
    (h : ∀ i, 1 ≤ i → ∀ g ∈ F i, of k G g - 1 ∈ E i) (i : ℕ) :
    groupAlgebraFiltration k F i ≤ E i := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, hi, rfl⟩
  refine hE hi ?_
  clear hi
  induction l with
  | nil => simpa using h1
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons]
    have hp := hl p (by simp)
    exact hmul _ _ (Submodule.mul_mem_mul (h _ hp.1 _ hp.2) (ih fun q hq => hl q (by simp [hq])))

/-- If the first subgroup is the whole group, the term of index `0` is the group algebra. -/
theorem groupAlgebraFiltration_zero (hF : F 1 = ⊤) : groupAlgebraFiltration k F 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have := add_mem (groupAlgebraFiltration_antitone (Nat.zero_le 1)
      (of_sub_one_mem_groupAlgebraFiltration (k := k) le_rfl (hF ▸ Subgroup.mem_top g)))
      (one_mem_groupAlgebraFiltration (F := F))
    rwa [sub_add_cancel] at this
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | smul r x hx => exact Submodule.smul_mem _ r (hx trivial)

/-- If the first subgroup is the whole group, the term of index `1` is the augmentation ideal. -/
theorem groupAlgebraFiltration_one (hF : F 1 = ⊤) :
    groupAlgebraFiltration k F 1 = (augmentationIdealB k G).restrictScalars k := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨l, hl, hi, rfl⟩
    obtain _ | ⟨p, l⟩ := l
    · simp at hi
    · rw [List.map_cons, List.prod_cons]
      exact (augmentationIdealB k G).mul_mem_right _ (single_sub_one_mem_augmentationIdeal p.2)
  · rw [augmentationIdeal_restrictScalars_eq_span, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact of_sub_one_mem_groupAlgebraFiltration le_rfl (hF ▸ Subgroup.mem_top g)

/-- The lower central series induces the filtration by the powers of the augmentation ideal. -/
theorem groupAlgebraFiltration_lowerCentralSeries (i : ℕ) :
    groupAlgebraFiltration k (fun i => (⊤ : Subgroup G).lowerCentralSeries (i - 1)) i =
      (augmentationIdealB k G ^ i).restrictScalars k := by
  rw [augmentationIdeal_pow_restrictScalars]
  refine le_antisymm (groupAlgebraFiltration_le (GroupAlgebra.augPow_antitone k G) trivial
    (fun i j => Submodule.mul_le.2 fun x hx y hy => GroupAlgebra.mul_mem_augPow_add hx hy)
    (fun i hi g hg => ?_) i) ?_
  · have := GroupAlgebra.single_sub_one_mem_augPow_of_mem_lowerCentralSeries (k := k) hg
    rwa [Nat.sub_add_cancel hi] at this
  · induction i with
    | zero => exact (groupAlgebraFiltration_zero rfl).ge
    | succ i ih =>
      rw [GroupAlgebra.augPow_succ, ← augmentationIdeal_restrictScalars,
        ← groupAlgebraFiltration_one
          (F := fun i => (⊤ : Subgroup G).lowerCentralSeries (i - 1)) rfl, add_comm]
      exact (mul_le_mul_right ih _).trans (groupAlgebraFiltration_mul_le 1 i)

/-- If all the subgroups are the whole group, the augmentation ideal has infinite weight. -/
theorem groupAlgebraFiltration_top {i : ℕ} (hi : 1 ≤ i) :
    groupAlgebraFiltration k (fun _ => (⊤ : Subgroup G)) i =
      (augmentationIdealB k G).restrictScalars k := by
  rw [← groupAlgebraFiltration_one (F := fun _ => ⊤) rfl]
  refine le_antisymm (groupAlgebraFiltration_antitone hi) ?_
  rw [groupAlgebraFiltration_one rfl, augmentationIdeal_restrictScalars_eq_span, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact of_sub_one_mem_groupAlgebraFiltration hi (Subgroup.mem_top g)

/-- If all the subgroups are trivial, the terms of positive index are zero. -/
theorem groupAlgebraFiltration_bot {i : ℕ} (hi : 1 ≤ i) :
    groupAlgebraFiltration k (fun _ => (⊥ : Subgroup G)) i = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨l, hl, hs, rfl⟩
  obtain _ | ⟨p, l⟩ := l
  · simp at hs
    omega
  · have hp := (hl p (by simp)).2
    rw [Subgroup.mem_bot] at hp
    simp [hp, one_def]

end Published3.GroupAlgebraFiltrationSanity
