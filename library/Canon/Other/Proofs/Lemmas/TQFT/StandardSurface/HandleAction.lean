import Canon.Other.Proofs.Lemmas.Algebra.HandleShear
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleClass

/-!
# The action of the twists in the handles on the loops

A group in which the two loops of each handle commute satisfies the relation of the standard
surface, so a homomorphism from the fundamental group may take any such values on the loops. Seen
through these homomorphisms, the twists in the handles act on each handle by shears of the
exponents.

## Main definitions

* `Canon.StandardSurface.ActsOnHandles`: an endomorphism acts on the exponents of each handle.

## Main results

* `Canon.StandardSurface.exists_hom_of_commute`;
* `Canon.StandardSurface.actsOnHandles_handleWord`, `Canon.StandardSurface.ActsOnHandles.exists_iterate`.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ}

/-- The loops take any values that commute on each handle. -/
theorem exists_hom_of_commute {G : Type*} [Group G] (X Y : Fin g → G)
    (h : ∀ l, Commute (X l) (Y l)) :
    ∃ Φ : FundamentalGroup (Surface g) (base g) →* G,
      ∀ l : Fin g, Φ ((loops g).x l) = X l ∧ Φ ((loops g).s l) = Y l := by
  let P : Tuple G := ⟨fun k => if hk : k < g then X ⟨k, hk⟩ else 1,
    fun k => if hk : k < g then Y ⟨k, hk⟩ else 1⟩
  have hP : P.Relation g := prefixProd_congr fun k hk => by
    simp only [P, Tuple.y, dif_pos hk]
    rw [← (h ⟨k, hk⟩).eq, mul_inv_cancel_right]
  let e := MulEquiv.ofBijective (presentation g)
    ⟨presentation_injective g, presentation_surjective⟩
  have he : ∀ l : Fin g, e.symm ((loops g).x l) = (universalTuple g).x l ∧
      e.symm ((loops g).s l) = (universalTuple g).s l := fun l => by
    simp only [MulEquiv.symm_apply_eq]
    exact ⟨((universalTuple_map (loops g) relation_loops).1 l l.2).symm,
      ((universalTuple_map (loops g) relation_loops).2 l l.2).symm⟩
  refine ⟨(representationOfTuple P hP).comp e.symm.toMonoidHom, fun l => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (he l).1, (he l).2]
  exact ⟨((universalTuple_map P hP).1 l l.2).trans (dif_pos l.2),
    ((universalTuple_map P hP).2 l l.2).trans (dif_pos l.2)⟩

/-- An endomorphism acts on the handles by `F`: through a homomorphism under which the two loops
of each handle commute, it takes the product of powers of the loop round a hole and the loop across
it to the product with the exponents moved by the map of that handle. -/
def ActsOnHandles (F : Fin g → ℤ × ℤ → ℤ × ℤ)
    (ψ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)) : Prop :=
  ∀ (G : Type) [Group G] (Φ : FundamentalGroup (Surface g) (base g) →* G),
    (∀ l : Fin g, Commute (Φ ((loops g).x l)) (Φ ((loops g).s l))) → ∀ (l : Fin g) (v : ℤ × ℤ),
      Φ (ψ ((loops g).x l ^ v.1 * (loops g).s l ^ v.2)) =
        Φ ((loops g).x l) ^ (F l v).1 * Φ ((loops g).s l) ^ (F l v).2

/-- The images of the two loops determine the action. -/
theorem ActsOnHandles.of_loops {F : Fin g → (ℤ × ℤ →+ ℤ × ℤ)}
    {ψ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)}
    (h : ∀ (G : Type) [Group G] (Φ : FundamentalGroup (Surface g) (base g) →* G),
      (∀ l : Fin g, Commute (Φ ((loops g).x l)) (Φ ((loops g).s l))) → ∀ l : Fin g,
        Φ (ψ ((loops g).x l)) =
          Φ ((loops g).x l) ^ (F l (1, 0)).1 * Φ ((loops g).s l) ^ (F l (1, 0)).2 ∧
        Φ (ψ ((loops g).s l)) =
          Φ ((loops g).x l) ^ (F l (0, 1)).1 * Φ ((loops g).s l) ^ (F l (0, 1)).2) :
    ActsOnHandles (fun l => F l) ψ := by
  intro G _ Φ hΦ l v
  have hF : F l v = v.1 • F l (1, 0) + v.2 • F l (0, 1) := by
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    simp
  simp only [map_mul, map_zpow, (h G Φ hΦ l).1, (h G Φ hΦ l).2]
  simp only [((hΦ l).zpow_zpow _ _).mul_zpow, ← zpow_mul]
  rw [((hΦ l).symm.zpow_zpow _ _).mul_mul_mul_comm, ← zpow_add, ← zpow_add, hF]
  simp [mul_comm]

/-- The maps of a composite compose. -/
theorem ActsOnHandles.comp {F F' : Fin g → ℤ × ℤ → ℤ × ℤ}
    {ψ ψ' : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)}
    (hψ : ActsOnHandles F ψ) (hψ' : ActsOnHandles F' ψ') :
    ActsOnHandles (fun l => F l ∘ F' l) (ψ.comp ψ') := by
  intro G _ Φ hΦ l v
  have hc : ∀ l : Fin g, Commute ((Φ.comp ψ) ((loops g).x l)) ((Φ.comp ψ) ((loops g).s l)) :=
    fun l => by
    have h₁ := hψ G Φ hΦ l (1, 0)
    have h₂ := hψ G Φ hΦ l (0, 1)
    simp only [zpow_one, zpow_zero, mul_one, one_mul] at h₁ h₂
    simp only [MonoidHom.comp_apply, h₁, h₂]
    exact (((Commute.refl _).zpow_zpow _ _).mul_right ((hΦ l).zpow_zpow _ _)).mul_left
      (((hΦ l).symm.zpow_zpow _ _).mul_right ((Commute.refl _).zpow_zpow _ _))
  have h := hψ' G (Φ.comp ψ) hc l v
  simp only [MonoidHom.comp_apply] at h
  show Φ (ψ (ψ' _)) = Φ ((loops g).x l) ^ (F l (F' l v)).1 * Φ ((loops g).s l) ^ (F l (F' l v)).2
  rw [h, ← hψ G Φ hΦ l (F' l v)]
  simp only [map_mul, map_zpow]

/-- The identity acts trivially. -/
theorem actsOnHandles_id : ActsOnHandles (g := g) (fun _ => id) (MonoidHom.id _) := fun G _
    Φ _ l v => by
  rw [MonoidHom.id_apply]
  exact (map_mul Φ _ _).trans (by rw [map_zpow, map_zpow]; rfl)

/-- Iterates act by powers. -/
theorem ActsOnHandles.exists_iterate {F : Fin g → ℤ × ℤ → ℤ × ℤ}
    {ψ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)}
    (hψ : ActsOnHandles F ψ) (m : ℕ) :
    ∃ χ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g),
      (∀ a, χ a = ψ^[m] a) ∧ ActsOnHandles (fun l => (F l)^[m]) χ := by
  induction m with
  | zero => exact ⟨MonoidHom.id _, fun _ => rfl, actsOnHandles_id⟩
  | succ m ih =>
    obtain ⟨χ, hχ, h⟩ := ih
    refine ⟨χ.comp ψ, fun a => ?_, by simpa only [Function.iterate_succ] using h.comp hψ⟩
    rw [Function.iterate_succ_apply, ← hχ]
    rfl

/-- The twists in one handle act by the shears on it and trivially on the others. -/
theorem actsOnHandles_handleTwists {j : ℕ} (hj : j < g) (n : ℤ) :
    ActsOnHandles (fun l => if (l : ℕ) = j then ⇑(pairShear n) else id)
      (loopAction (handleTwists g hj n) (handleTwists_base hj n)) := by
  suffices h : ActsOnHandles (fun l => ⇑(if (l : ℕ) = j then pairShear n else AddMonoidHom.id _))
      (loopAction (handleTwists g hj n) (handleTwists_base hj n)) by
    convert h using 1
    funext l
    split_ifs <;> rfl
  refine .of_loops fun G _ Φ hΦ l => ?_
  have hy : Φ (prefixProd (loops g).y j) = Φ (prefixProd (loops g).x j) := by
    rw [map_prefixProd, map_prefixProd]
    refine prefixProd_congr fun i hi => ?_
    simp only [Function.comp_apply, Tuple.y, map_mul, map_inv]
    rw [← (hΦ ⟨i, hi.trans hj⟩).eq, mul_inv_cancel_right]
  have e : ∀ a, loopAction (handleTwists g hj n) (handleTwists_base hj n) a =
      loopAction (twist g j.lt_succ_self hj n) (twist_base _ _ _)
        (loopAction (arcTwist g false hj (-n)) (arcTwist_base _ _) a) :=
    loopAction_trans _ _ (arcTwist_base _ _) (twist_base _ _ _)
  obtain ⟨hx, hs⟩ := loopAction_arcTwist hj (-n) l.2
  obtain ⟨hx', hs'⟩ := loopAction_twist_single hj n l
  have hpx : loopAction (twist g j.lt_succ_self hj n) (twist_base _ _ _)
      (prefixProd (loops g).x j) = prefixProd (loops g).x j := by
    rw [map_prefixProd]
    exact prefixProd_congr fun i hi => (loopAction_twist_single hj n i).1
  have hpy : loopAction (twist g j.lt_succ_self hj n) (twist_base _ _ _)
      (prefixProd (loops g).y j) = prefixProd (loops g).y j := by
    rw [map_prefixProd]
    refine prefixProd_congr fun i hi => ?_
    obtain ⟨h₁, h₂⟩ := loopAction_twist_single hj n i
    simp only [Function.comp_apply, Tuple.y, map_mul, map_inv, h₁, h₂, hi.ne, if_false, mul_one]
  show Φ (_ : FundamentalGroup (Surface g) (base g)) = _ ∧ Φ _ = _
  rw [e, e, hx, hs, hs']
  by_cases h : (l : ℕ) = j
  · subst h
    simp only [↓reduceIte] at hs' ⊢
    simp only [map_mul, map_zpow, map_inv, hpx, hpy, hs', hx', hy, inv_mul_cancel, mul_one,
      inv_zpow', neg_neg, pairShear_apply, add_zero, zero_add, mul_zero]
    have hc := hΦ l
    refine ⟨?_, by rw [zpow_one]; exact ((hc.zpow_left n)).symm.eq⟩
    rw [(hc.zpow_left n).symm.mul_zpow, ← zpow_mul, ((hc.zpow_zpow _ _).symm).eq, mul_assoc,
      ((hc.symm.zpow_left n)).eq, ← mul_assoc]
    congr 1
    group
  · simp [h, hx']

/-- The twists in the handles act on the `l`-th handle by the shears by `2 * k l`. -/
theorem actsOnHandles_handleWord (k : ℕ → ℤ) :
    ActsOnHandles (fun l : Fin g => ⇑(pairShear (2 * k l)))
      (loopAction (handleWord g k g) (handleWord_base k g)) := by
  suffices h : ∀ j ≤ g,
      ActsOnHandles (fun l : Fin g => if (l : ℕ) < j then ⇑(pairShear (2 * k l)) else id)
        (loopAction (handleWord g k j) (handleWord_base k j)) by
    simpa using h g le_rfl
  intro j hj
  induction j with
  | zero =>
    convert actsOnHandles_id (g := g) using 2
    · simp
    · exact MonoidHom.ext loopAction_refl
  | succ j ih =>
    have hjg : j < g := hj
    convert (actsOnHandles_handleTwists hjg (2 * k j)).comp (ih hjg.le) using 2
    · rename_i l
      rcases lt_trichotomy (l : ℕ) j with h | h | h
      · simp [h, h.ne, h.trans (Nat.lt_succ_self j)]
      · simp [h]
      · simp [h.ne', show ¬(l : ℕ) < j + 1 by omega, show ¬(l : ℕ) < j by omega]
    · refine MonoidHom.ext fun a => ?_
      have e : handleWord g k (j + 1) =
          (handleWord g k j).trans (handleTwists g hjg (2 * k j)) := by
        rw [handleWord, dif_pos hjg]
      simp only [e]
      exact loopAction_trans _ _ (handleWord_base k j) (handleTwists_base hjg _) a

end Canon.StandardSurface

end
