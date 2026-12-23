import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Levels with a zero in a delooping direction

In a connected n-fold Segal space of Kan complexes, every level with a `0` at one of the first
`k` places is weakly contractible.  Connectedness gives the levels with ones before a `0` at the
place `k - 1`; the Segal condition reaches all earlier indices, as a homotopy pullback of weakly
contractible spaces is weakly contractible; globularity and retracts of multi-indices do the
rest.

## Main results

* `TangleGeneral.Free.isWeakEquivalence_toUnit_of_zero`: **these levels are weakly
  contractible.**
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace TangleGeneral.Free

/-- The corner of a homotopy pullback square of weakly contractible Kan complexes is weakly
contractible. -/
theorem isWeakEquivalence_toUnit_of_isHomotopyPullback {W A B Z : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex Z] {a : W ⟶ A} {b : W ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (h : IsHomotopyPullback a b f g) (hA : IsWeakEquivalence (toUnit A))
    (hB : IsWeakEquivalence (toUnit B)) (hZ : IsWeakEquivalence (toUnit Z)) :
    IsWeakEquivalence (toUnit W) := by
  have hg : IsWeakEquivalence g := hZ.of_comp_right (by
    rw [show g ≫ toUnit Z = toUnit B from toUnit_unique _ _]
    exact hB)
  exact (isWeakEquivalence_toUnit_iff (h.isWeakEquivalence_lift.comp
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence f hg))).2 hA

variable {N k : ℕ} {X : NUpleSimplicialSpace.{u} N}

/-- Contractibility of the levels through a multi-index in one direction spreads from the index
`1` to all indices, by the Segal condition. -/
theorem isWeakEquivalence_toUnit_update (hS : IsNUpleSegal X) (S : Fin N → SimplexCategory)
    (i : Fin N) (h₁ : IsWeakEquivalence (toUnit (X.obj (op (Function.update S i ⦋1⦌)))))
    (a : SimplexCategory) :
    IsWeakEquivalence (toUnit (X.obj (op (Function.update S i a)))) := by
  have hu : ∀ b, (sliceFunctor i S).obj b = Function.update S i b := fun b ↦ funext fun j ↦ by
    show (if j = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (S j)).obj b = _
    by_cases h : j = i
    · subst h
      rw [if_pos rfl, Function.update_self]
      rfl
    · rw [if_neg h, Function.update_of_ne h]
      rfl
  have key : ∀ b, IsWeakEquivalence (toUnit (X.obj (op (Function.update S i b)))) ↔
      IsWeakEquivalence (toUnit ((X.slice i S).obj (op b))) := fun b ↦ by
    rw [← hu b]
    rfl
  have h₀ : IsWeakEquivalence (toUnit ((X.slice i S).obj (op ⦋0⦌))) :=
    (key _).1 (isWeakEquivalence_toUnit_of_index_retract X (fun j ↦ by
      by_cases h : j = i
      · exact Or.inr (by rw [h, Function.update_self])
      · exact Or.inl (by rw [Function.update_of_ne h, Function.update_of_ne h])) h₁)
  refine (key a).2 ?_
  obtain ⟨m, rfl⟩ : ∃ m, a = ⦋m⦌ := ⟨a.len, rfl⟩
  induction m with
  | zero => exact h₀
  | succ m ih =>
    have := (hS i S).1 m
    have := (hS i S).1 1
    have := (hS i S).1 0
    exact isWeakEquivalence_toUnit_of_isHomotopyPullback ((hS i S).2 m 1) ih ((key _).1 h₁) h₀

/-- In a connected space with the Segal condition the levels with a `0` at the place `k - 1` are
weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_zero_pred (hS : IsNUpleSegal X) {i : Fin N}
    (hJ : IsJConnected (i : ℕ) X) (L : Fin N → SimplexCategory) (hLi : L i = ⦋0⦌) :
    IsWeakEquivalence (toUnit (X.obj (op L))) := by
  suffices h : ∀ c, ∀ S : Fin N → SimplexCategory, S i = ⦋0⦌ →
      (∀ a : Fin N, c ≤ (a : ℕ) → a < i → S a = ⦋1⦌) →
      IsWeakEquivalence (toUnit (X.obj (op S))) from
    h (i : ℕ) L hLi fun a ha ha' ↦ absurd (show (a : ℕ) < i from ha') ha.not_gt
  intro c
  induction c with
  | zero =>
    intro S hSi h
    have e : (freezeFunctor i fun _ ↦ ⦋1⦌).obj S = S := funext fun a ↦ by
      rw [freezeFunctor_obj_apply]
      split_ifs with h₁ h₂
      · exact (h a (Nat.zero_le _) h₁).symm
      · rw [h₂, hSi]
      · rfl
    rw [← e]
    exact hJ i rfl S
  | succ c ih =>
    intro S hSi h
    by_cases hc : c < i
    · let b : Fin N := ⟨c, hc.trans i.isLt⟩
      have hb : i ≠ b := fun e ↦ hc.ne (congrArg Fin.val e).symm
      rw [← Function.update_eq_self b S]
      refine isWeakEquivalence_toUnit_update hS S b (ih _ ?_ fun a ha ha' ↦ ?_) (S b)
      · rw [Function.update_of_ne hb, hSi]
      · rcases ha.eq_or_lt with e | e
        · rw [show a = b from Fin.ext e.symm, Function.update_self]
        · rw [Function.update_of_ne fun e' ↦ e.ne (congrArg Fin.val e').symm]
          exact h a e ha'
    · exact ih S hSi fun a ha ha' ↦ absurd (lt_of_le_of_lt ha ha') hc

/-- **In a connected n-fold Segal space the levels with a `0` at one of the first `k` places are
weakly contractible.** -/
theorem isWeakEquivalence_toUnit_of_zero (hS : IsNFoldSegal X)
    (hJ : ∀ j, j + 1 = k → IsJConnected j X) (hk : k ≤ N) (L : Fin N → SimplexCategory)
    {i : Fin N} (hi : (i : ℕ) < k) (hLi : L i = ⦋0⦌) :
    IsWeakEquivalence (toUnit (X.obj (op L))) := by
  obtain ⟨j, rfl⟩ : ∃ j, j + 1 = k := ⟨k - 1, by omega⟩
  let p : Fin N := ⟨j, by omega⟩
  obtain hip | hip := (show i ≤ p by exact Nat.lt_succ_iff.1 hi).eq_or_lt
  · exact isWeakEquivalence_toUnit_of_zero_pred hS.1 (hJ j rfl) L (hip ▸ hLi :)
  have e : (freezeFunctor i L).obj L = L := funext fun a ↦ by
    rw [freezeFunctor_obj_apply]
    split_ifs with h₁ h₂
    · rfl
    · rw [h₂, hLi]
    · rfl
  have hp : (freezeFunctor i L).obj (zeroIndex N) p = ⦋0⦌ := by
    rw [freezeFunctor_obj_apply, if_neg (not_lt.2 hip.le), if_neg hip.ne']
  rw [← e]
  exact (isWeakEquivalence_toUnit_iff
      (show IsWeakEquivalence (((freezeFunctor i L).op ⋙ X).map (toZero L).op) from
        hS.2 i L L)).1
    (isWeakEquivalence_toUnit_of_zero_pred hS.1 (i := p) (hJ j rfl) _ hp)

end TangleGeneral.Free
