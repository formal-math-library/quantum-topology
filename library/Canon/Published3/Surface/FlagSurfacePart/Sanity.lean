import Canon.CombinatorialMap.Basic
import Canon.Published3.Surface.FlagSurfacePart
import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Mathlib.Logic.Equiv.Bool

/-!
# Tests for the components of surfaces given by flags
-/

namespace Published3.FlagSurfacePartSanity

variable {Φ : Type*}

/-- The component of a flag is the smallest set of flags that contains it and that the switches
preserve. -/
theorem component_eq_sInter (S : FlagSurface Φ) (x : Φ) :
    S.component x = ⋂₀ {A | x ∈ A ∧ ∀ k, ∀ y ∈ A, S.switch k y ∈ A} :=
  subset_antisymm
    (Set.subset_sInter fun _ hA => FlagSurface.component_subset hA.1 hA.2)
    (Set.sInter_subset_of_mem ⟨MulAction.mem_orbit_self x,
      fun _ _ hy => FlagSurface.switch_mem_component_iff.2 hy⟩)

/-- **Two polygons with one side each.**  They are two components, or one if they are glued to each
other. -/
theorem component_of_glued (S : FlagSurface (Bool × Bool))
    (h0 : ∀ i e, S.switch 0 (i, e) = (i, !e)) (h1 : ∀ i e, S.switch 1 (i, e) = (i, !e)) :
    ((∀ i e, S.switch 2 (i, e) = (i, e)) → ∀ i e, S.component (i, e) = {i} ×ˢ Set.univ) ∧
      ((∀ i e, S.switch 2 (i, e) = (!i, e)) → ∀ i e, S.component (i, e) = Set.univ) := by
  have he : ∀ i e e', (i, e') ∈ S.component (i, e) := fun i e e' => by
    by_cases h : e' = e
    · exact h ▸ MulAction.mem_orbit_self _
    · rw [Bool.eq_not_of_ne h, ← h0, FlagSurface.switch_mem_component_iff]
      exact MulAction.mem_orbit_self _
  refine ⟨fun h2 i e => Set.Subset.antisymm ?_ ?_, fun h2 i e => Set.eq_univ_of_forall ?_⟩
  · rw [component_eq_sInter]
    refine Set.sInter_subset_of_mem ⟨⟨rfl, trivial⟩, ?_⟩
    rintro k ⟨j, e'⟩ ⟨rfl, -⟩
    fin_cases k
    exacts [⟨(congrArg Prod.fst (h0 j e') :), trivial⟩, ⟨(congrArg Prod.fst (h1 j e') :), trivial⟩,
      ⟨(congrArg Prod.fst (h2 j e') :), trivial⟩]
  · rintro ⟨j, e'⟩ ⟨rfl, -⟩
    exact he j e e'
  · rintro ⟨j, e'⟩
    by_cases h : j = i
    · exact h ▸ he i e e'
    · rw [Bool.eq_not_of_ne h, ← h2, FlagSurface.switch_mem_component_iff]
      exact he i e e'

/-- **Two discs, and a sphere.**  There are two polygons with one side each that are not glued, and
two that are glued to each other.  The first surface is not connected, the second one is. -/
theorem exists_discs_and_sphere : ∃ S T : FlagSurface (Bool × Bool),
    (¬S.IsConnected ∧ ∀ i e, S.component (i, e) = {i} ×ˢ Set.univ) ∧
      T.IsConnected ∧ ∀ i e, T.component (i, e) = Set.univ := by
  let a : Equiv.Perm (Bool × Bool) := (Equiv.refl Bool).prodCongr Equiv.boolNot
  let b : Equiv.Perm (Bool × Bool) := Equiv.boolNot.prodCongr (Equiv.refl Bool)
  let S : FlagSurface (Bool × Bool) :=
    ⟨![a, a, 1], by decide, by decide, by decide, by decide, by decide⟩
  let T : FlagSurface (Bool × Bool) :=
    ⟨![a, a, b], by decide, by decide, by decide, by decide, by decide⟩
  have hS := (component_of_glued S (fun _ _ => rfl) fun _ _ => rfl).1 fun _ _ => rfl
  have hT := (component_of_glued T (fun _ _ => rfl) fun _ _ => rfl).2 fun _ _ => rfl
  refine ⟨S, T, ⟨fun ⟨⟨i, e⟩, h⟩ => ?_, hS⟩, ⟨_, hT true true⟩, hT⟩
  exact Bool.not_ne_self i (((hS i e).symm.trans h).ge (Set.mem_univ (!i, e))).1

/-- **Connected surfaces.**  A surface is connected just when it is not empty and is no disjoint
union of two parts. -/
theorem isConnected_iff (S : FlagSurface Φ) : S.IsConnected ↔
    Nonempty Φ ∧ ∀ A : Set Φ, (∀ k x, S.switch k x ∈ A ↔ x ∈ A) → A = ∅ ∨ A = Set.univ := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨x⟩, fun A hA => A.eq_empty_or_nonempty.imp_right fun ⟨y, hy⟩ => ?_⟩
    have h : S.component y = Set.univ :=
      (MulAction.orbit_eq_iff.2 (hx.ge (Set.mem_univ y))).trans hx
    exact Set.eq_univ_of_univ_subset
      (h.ge.trans (FlagSurface.component_subset hy fun k z hz => (hA k z).2 hz))
  · rintro ⟨⟨x⟩, h⟩
    exact ⟨x, (h (S.component x) fun _ _ => FlagSurface.switch_mem_component_iff).resolve_left
      (Set.Nonempty.ne_empty ⟨x, MulAction.mem_orbit_self x⟩)⟩

/-- The empty surface is not connected. -/
theorem not_isConnected_of_isEmpty [IsEmpty Φ] (S : FlagSurface Φ) : ¬S.IsConnected :=
  fun ⟨x, _⟩ => isEmptyElim x

/-- **Closed oriented surfaces.**  The flags of a combinatorial map are its darts, each seen from
the left or from the right.  The map has genus `g` exactly when its surface of flags is connected
and has the Euler characteristic `2 - 2 * g`. -/
theorem hasGenus_iff {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)
    (S : FlagSurface (D × Bool)) (h0 : ∀ d, S.switch 0 (d, true) = (M.flip d, false))
    (h1 : ∀ d, S.switch 1 (d, true) = (M.rot d, false))
    (h2 : ∀ d, S.switch 2 (d, true) = (d, false))
    (hS : S.eulerChar = (Nat.card V : ℤ) - Nat.card E + Nat.card F) (g : ℕ) :
    M.HasGenus g ↔ S.IsConnected ∧ S.eulerChar = 2 - 2 * g := by
  rw [hS, CombinatorialMapB.HasGenus, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun ⟨⟨d⟩, h⟩ => ⟨(d, true), ?_⟩, fun ⟨x, hx⟩ => ⟨⟨x.1⟩, ?_⟩⟩
  · let C := S.component (d, true)
    have hb (e : D) : (e, false) ∈ C ↔ (e, true) ∈ C := by
      rw [← h2, FlagSurface.switch_mem_component_iff]
    have key : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ e, (s e, true) ∈ C ↔ (e, true) ∈ C := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem s hs =>
        intro e
        obtain rfl | rfl := hs
        · rw [← hb, ← h1, FlagSurface.switch_mem_component_iff]
        · rw [← hb, ← h0, FlagSurface.switch_mem_component_iff]
      | one => exact fun _ => Iff.rfl
      | mul s t _ _ hs ht => exact fun e => (hs _).trans (ht e)
      | inv s _ hs =>
        exact fun e => (hs _).symm.trans (iff_of_eq (congrArg (fun e => (e, true) ∈ C)
          (s.apply_symm_apply e)))
    have hC (e : D) : (e, true) ∈ C := by
      obtain ⟨s, hs, rfl⟩ := h d e
      exact (key s hs d).2 (MulAction.mem_orbit_self _)
    exact Set.eq_univ_of_forall fun ⟨e, b⟩ => b.rec ((hb e).2 (hC e)) (hC e)
  · intro d d'
    have h0' (e : D) : S.switch 0 (e, false) = (M.flip e, true) := by
      rw [← M.flip_flip e, ← h0, S.switch_switch, M.flip_flip]
    have h1' (e : D) : S.switch 1 (e, false) = (M.rot.symm e, true) := by
      rw [← M.rot.apply_symm_apply e, ← h1, S.switch_switch, M.rot.apply_symm_apply]
    have h2' (e : D) : S.switch 2 (e, false) = (e, true) := by rw [← h2, S.switch_switch]
    have hr : M.rot ∈ Subgroup.closure {M.rot, M.flip} := Subgroup.subset_closure (.inl rfl)
    have hf : M.flip ∈ Subgroup.closure {M.rot, M.flip} := Subgroup.subset_closure (.inr rfl)
    have hd : (d', true) ∈ S.component (d, true) :=
      ((MulAction.orbit_eq_iff.2 (hx.ge (Set.mem_univ (d, true)))).trans hx).ge (Set.mem_univ _)
    refine FlagSurface.component_subset
      (A := {y | ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = y.1}) ⟨1, one_mem _, rfl⟩ ?_ hd
    rintro k ⟨_, b⟩ ⟨s, hs, rfl⟩
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · refine ⟨M.flip * s, mul_mem hf hs, ?_⟩
      cases b <;> simp [h0, h0']
    · cases b
      · exact ⟨M.rot⁻¹ * s, mul_mem (inv_mem hr) hs, by simp [h1', Equiv.Perm.inv_def]⟩
      · exact ⟨M.rot * s, mul_mem hr hs, by simp [h1]⟩
    · refine ⟨s, hs, ?_⟩
      cases b <;> simp [h2, h2']

/-- **The cells of a part** are those of the surface. -/
theorem cellOf_restrict_eq_iff (S : FlagSurface Φ) (A : Set Φ)
    (hA : ∀ k x, S.switch k x ∈ A ↔ x ∈ A) (k : Fin 3) (x y : A) :
    (S.restrict A hA).cellOf k x = (S.restrict A hA).cellOf k y ↔
      S.cellOf k (x : Φ) = S.cellOf k (y : Φ) :=
  FlagSurface.cellOf_restrict_eq_iff

/-- **The Euler characteristic is additive** for disjoint unions. -/
theorem eulerChar_restrict_add [Finite Φ] (S : FlagSurface Φ) (A : Set Φ)
    (hA : ∀ k x, S.switch k x ∈ A ↔ x ∈ A) (hA' : ∀ k x, S.switch k x ∈ Aᶜ ↔ x ∈ Aᶜ) :
    (S.restrict A hA).eulerChar + (S.restrict Aᶜ hA').eulerChar = S.eulerChar :=
  FlagSurface.eulerChar_restrict_add hA

end Published3.FlagSurfacePartSanity
