/-
Tests for the twisted simplices.
-/
import Canon.Published3.InfinityCategory.TwistedSimplex

/-!
# Tests for `Published3.twistedSimplex`

* Two chains have the same class when they agree above a common element.
* Every simplex is the class of exactly one chain that starts with one element and adds only larger
  ones.
* An edge of `Q^n` is for `n ≥ 2` not determined by its images in `Q^1`.
-/

namespace Published3.TwistedSimplexSanity

universe u

open CategoryTheory Simplicial PartialOrder twistedSimplex

variable {n : SimplexCategory} {k : SimplexCategoryᵒᵖ}

/-- The relation that defines the twisted simplices is an equivalence relation. -/
theorem equivalence_agreeAbove : Equivalence (AgreeAbove.{u} (n := n) (k := k)) where
  refl σ := by
    obtain ⟨i, hi⟩ := (σ.obj 0).nonempty
    have hi l : i ∈ (σ.obj l).finset := leOfHom (σ.map (homOfLE (Fin.zero_le l))) hi
    exact ⟨i, fun l => ⟨hi l, hi l, fun _ _ => Iff.rfl⟩⟩
  symm := fun ⟨i, h⟩ => ⟨i, fun l => ⟨(h l).2.1, (h l).1, fun j hj => ((h l).2.2 j hj).symm⟩⟩
  trans := by
    rintro σ τ ρ ⟨i, h⟩ ⟨i', h'⟩
    rcases le_total (α := ULift.{u} (Fin (n.len + 1))) i i' with hi | hi
    · refine ⟨i', fun l => ⟨?_, (h' l).2.1, fun j hj => ?_⟩⟩
      · rcases eq_or_lt_of_le hi with rfl | hi
        · exact (h l).1
        · exact ((h l).2.2 i' hi).2 (h' l).1
      · exact ((h l).2.2 j (hi.trans_lt hj)).trans ((h' l).2.2 j hj)
    · refine ⟨i, fun l => ⟨(h l).1, ?_, fun j hj => ?_⟩⟩
      · rcases eq_or_lt_of_le hi with rfl | hi
        · exact (h' l).2.1
        · exact ((h' l).2.2 i hi).1 (h l).2.1
      · exact ((h l).2.2 j hj).trans ((h' l).2.2 j (hi.trans_lt hj))

/-- Two chains have the same class exactly when they agree above a common element. -/
theorem quotientMap_eq_iff (σ τ : (SimplexCategory.sd.{u}.obj n).obj k) :
    (quotientMap.app n).app k σ = (quotientMap.app n).app k τ ↔ AgreeAbove σ τ :=
  ⟨fun h => equivalence_agreeAbove.eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- The elements of a subset that are at least `i`, together with `i`. -/
private def cutBelow (i : ULift.{u} (Fin (n.len + 1))) :
    NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) →o
      NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) where
  toFun I := ⟨insert i (I.finset.filter (i ≤ ·)), ⟨i, Finset.mem_insert_self _ _⟩,
    fun _ _ => le_total _ _⟩
  monotone' _ _ h := Finset.insert_subset_insert _ (Finset.filter_subset_filter _ h)

private theorem mem_cutBelow {i j : ULift.{u} (Fin (n.len + 1))}
    {I : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))} :
    j ∈ (cutBelow i I).finset ↔ j = i ∨ j ∈ I.finset ∧ i ≤ j :=
  Finset.mem_insert.trans (or_congr_right Finset.mem_filter)

/-- Property: every simplex is the class of exactly one chain that starts with a single element and
adds only larger elements. -/
theorem existsUnique_quotientMap_eq (q : (twistedSimplex.{u}.obj n).obj k) :
    ∃! σ : (SimplexCategory.sd.obj n).obj k, (quotientMap.app n).app k σ = q ∧
      ∃ i, (σ.obj 0).finset = {i} ∧ ∀ l, ∀ j ∈ (σ.obj l).finset, i ≤ j := by
  obtain ⟨σ, rfl⟩ : ∃ σ, (quotientMap.app n).app k σ = q := Quot.exists_rep q
  let I : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) := σ.obj 0
  let i := I.finset.max' I.nonempty
  have hi l : i ∈ (σ.obj l).finset :=
    leOfHom (σ.map (homOfLE (Fin.zero_le l))) (Finset.max'_mem _ I.nonempty)
  refine ⟨σ ⋙ (cutBelow i).monotone.functor, ⟨(quotientMap_eq_iff _ _).2 ⟨i, fun l =>
    ⟨mem_cutBelow.2 (.inl rfl), hi l, fun j hj => mem_cutBelow.trans ?_⟩⟩, i, ?_, fun l j hj => ?_⟩,
    fun τ hτ => ?_⟩
  · exact ⟨fun h => (h.resolve_left hj.ne').1, fun h => .inr ⟨h, hj.le⟩⟩
  · refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_cutBelow.2 (.inl rfl), fun j hj => ?_⟩
    exact (mem_cutBelow.1 hj).elim id fun h => (Finset.le_max' I.finset j h.1).antisymm h.2
  · exact (mem_cutBelow.1 hj).elim (fun h => h.ge) fun h => h.2
  · obtain ⟨hτ, i', h₀, h⟩ := hτ
    obtain ⟨j, hj⟩ := (quotientMap_eq_iff _ _).1 hτ
    obtain rfl : j = i' := Finset.mem_singleton.1 (h₀ ▸ (hj 0).1)
    obtain rfl : j = i := by
      refine (Finset.le_max' I.finset j (hj 0).2.1).antisymm (not_lt.1 fun hi => ?_)
      have h₁ := ((hj 0).2.2 i hi).2 (Finset.max'_mem _ I.nonempty)
      exact hi.ne' (Finset.mem_singleton.1 (h₀ ▸ h₁))
    refine CategoryTheory.Functor.ext (fun l => NonemptyFiniteChains.ext (Finset.ext fun t => ?_))
      fun _ _ _ => Subsingleton.elim _ _
    refine Iff.trans ⟨fun ht => ?_, ?_⟩ mem_cutBelow.symm
    · rcases eq_or_lt_of_le (h l t ht) with rfl | hlt
      · exact .inl rfl
      · exact .inr ⟨((hj l).2.2 t hlt).1 ht, hlt.le⟩
    · rintro (rfl | ⟨ht, hle⟩)
      · exact (hj l).1
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact (hj l).1
        · exact ((hj l).2.2 t hlt).2 ht

/-- Example: two subsets give the same vertex of `Q^n` exactly when they have the same largest
element. -/
theorem quotientMap_mk₀_eq_iff {n : ℕ} (I J : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    (quotientMap.app ⦋n⦌).app (.op ⦋0⦌) (ComposableArrows.mk₀ I) =
        (quotientMap.app ⦋n⦌).app (.op ⦋0⦌) (ComposableArrows.mk₀ J) ↔
      I.finset.max' I.nonempty = J.finset.max' J.nonempty := by
  refine (quotientMap_eq_iff _ _).trans ?_
  have key {I J : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))} {i} (hi : i ∈ J.finset)
      (h : ∀ j > i, j ∈ I.finset → j ∈ J.finset) :
      I.finset.max' I.nonempty ≤ J.finset.max' J.nonempty := Finset.max'_le _ _ _ fun j hj => by
    rcases le_or_gt j i with hji | hij
    · exact hji.trans (Finset.le_max' _ _ hi)
    · exact Finset.le_max' _ _ (h j hij hj)
  refine ⟨fun ⟨i, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨hI, hJ, h⟩ := h 0
    exact (key hJ fun j hj => (h j hj).1).antisymm (key hI fun j hj => (h j hj).2)
  · let m : ULift.{u} (Fin (n + 1)) := I.finset.max' I.nonempty
    have hI : m ∈ I.finset := Finset.max'_mem _ I.nonempty
    have hm : m = J.finset.max' J.nonempty := h
    have hJ : m ∈ J.finset := hm.symm ▸ Finset.max'_mem _ J.nonempty
    refine ⟨m, fun _ => ⟨hI, hJ, fun j hj => iff_of_false ?_ ?_⟩⟩
    · exact fun hj' => hj.not_ge (Finset.le_max' I.finset j hj')
    · exact fun hj' => hj.not_ge ((Finset.le_max' J.finset j hj').trans_eq hm.symm)

/-- The set of the elements of `S` and `0`. -/
private def withZero {n : ℕ} (S : Finset (ULift.{u} (Fin (n + 1)))) :
    NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) :=
  ⟨insert ⟨0⟩ S, ⟨_, Finset.mem_insert_self _ _⟩, fun _ _ => le_total _ _⟩

private theorem withZero_mono {n : ℕ} {S T : Finset (ULift.{u} (Fin (n + 1)))} (h : S ⊆ T) :
    withZero S ≤ withZero T :=
  Finset.insert_subset_insert _ h

private theorem mem_withZero {n : ℕ} {S : Finset (ULift.{u} (Fin (n + 1)))}
    {j : ULift.{u} (Fin (n + 1))} : j ∈ (withZero S).finset ↔ j = ⟨0⟩ ∨ j ∈ S :=
  Finset.mem_insert

/-- The chain `{0} ⊆ S ∪ {0}`. -/
private noncomputable def edge {n : ℕ} (S : Finset (ULift.{u} (Fin (n + 1)))) :
    (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (withZero_mono (Finset.empty_subset S)))

/-- Non-example: an edge of `Q^n` is for `n ≥ 2` not determined by its images in `Q^1`, though an
edge of `Δ[n]` is determined by its images in `Δ[1]`. -/
theorem exists_ne_forall_map_eq (n : ℕ) : ∃ e e' : (twistedSimplex.{u}.obj ⦋n + 2⦌) _⦋1⦌, e ≠ e' ∧
    ∀ f : ⦋n + 2⦌ ⟶ ⦋1⦌, (twistedSimplex.map f).app _ e = (twistedSimplex.map f).app _ e' := by
  refine ⟨(quotientMap.app _).app _ (edge {⟨Fin.last _⟩}),
    (quotientMap.app _).app _ (edge Finset.univ), fun h => ?_, fun f => ?_⟩
  · obtain ⟨i, hi⟩ := (quotientMap_eq_iff _ _).1 h
    have h₀ : i ∈ (withZero (∅ : Finset (ULift.{u} (Fin (n + 3))))).finset := (hi 0).1
    obtain rfl : i = (⟨0⟩ : ULift.{u} (Fin (n + 3))) :=
      (mem_withZero.1 h₀).resolve_right (Finset.notMem_empty _)
    have h₁ : (⟨1⟩ : ULift.{u} (Fin (n + 3))) ∈ (withZero {⟨Fin.last _⟩}).finset :=
      ((hi 1).2.2 _ (Fin.zero_lt_one (n := n + 1))).2
        (mem_withZero.2 (.inr (Finset.mem_univ (α := ULift.{u} (Fin (n + 3))) _)))
    simp [withZero, Fin.ext_iff] at h₁
  · refine congrArg (Quot.mk _) (ComposableArrows.ext₁ rfl
      (NonemptyFiniteChains.ext (Finset.ext fun j => ?_)) (Subsingleton.elim _ _))
    refine (NonemptyFiniteChains.mem_map_iff (withZero _) _ j).trans
      (Iff.trans ⟨fun ⟨x, hx, e⟩ => ⟨x, mem_withZero.2 (.inr (Finset.mem_univ _)), e⟩, ?_⟩
        (NonemptyFiniteChains.mem_map_iff (withZero _) _ j).symm)
    rintro ⟨x, -, rfl⟩
    have h₀ : f.toOrderHom 0 ≤ f.toOrderHom x.down := f.toOrderHom.monotone (Fin.zero_le _)
    have h₁ : f.toOrderHom x.down ≤ f.toOrderHom (Fin.last _) :=
      f.toOrderHom.monotone (Fin.le_last _)
    by_cases h : f.toOrderHom x.down = f.toOrderHom 0
    · exact ⟨⟨0⟩, mem_withZero.2 (.inl rfl), ULift.ext _ _ h.symm⟩
    · refine ⟨⟨Fin.last _⟩, mem_withZero.2 (.inr (Finset.mem_singleton_self _)), ULift.ext _ _ ?_⟩
      have key : ∀ a b c : Fin 2, a ≤ b → b ≤ c → b ≠ a → c = b := by decide
      exact key _ _ _ h₀ h₁ h

end Published3.TwistedSimplexSanity
