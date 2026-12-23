import Canon.Other.Proofs.Lemmas.Algebra.HandleShear
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcOrbit
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleWord

/-!
# The class of a loop in the handles of the standard surface

The loops of the standard surface present its fundamental group, so a loop has a pair of exponent
sums for each handle: that of the loop about the hole and that of the loop across it. These give
the abelianised group. The twists in the handles act on them by shears of the single pairs.

## Main definitions

* `Canon.StandardSurface.handleClass`: the exponent sums.

## Main results

* `Canon.StandardSurface.ker_handleClass`: the kernel is the commutator subgroup;
* `Canon.StandardSurface.handleClass_loopAction_handleWord`: the action of the twists.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity Canon.SurfaceWord

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- Two homomorphisms that agree on the standard loops are equal. -/
theorem hom_ext_loops {H : Type*} [Group H]
    {f f' : FundamentalGroup (Surface g) (base g) →* H}
    (hx : ∀ l < g, f ((loops g).x l) = f' ((loops g).x l))
    (hs : ∀ l < g, f ((loops g).s l) = f' ((loops g).s l)) : f = f' := by
  refine MonoidHom.cancel_right (presentation_surjective (g := g)) |>.1
    (PresentedGroup.ext fun p => ?_)
  have hp : f (prefixProd (loops g).x p.1) = f' (prefixProd (loops g).x p.1) := by
    simp only [map_prefixProd]
    exact prefixProd_congr fun i hi => hx i (hi.trans p.1.isLt)
  simp only [MonoidHom.comp_apply, presentation_of, Tuple.standard]
  split_ifs <;> simp only [map_mul, map_inv, hp, hx _ p.1.isLt, hs _ p.1.isLt]

variable (g) in
/-- The classes of the loops about and across the holes. -/
def handleTuple : Tuple (Multiplicative (Fin g → ℤ × ℤ)) where
  x l := .ofAdd fun j => if (j : ℕ) = l then (1, 0) else 0
  s l := .ofAdd fun j => if (j : ℕ) = l then (0, 1) else 0

/-- These classes satisfy the relation. -/
theorem relation_handleTuple : (handleTuple g).Relation g :=
  prefixProd_congr fun _ _ => by rw [Tuple.y, mul_comm, inv_mul_cancel_left]

variable (g) in
/-- The exponent sums of a loop at the loops about and across the holes. -/
def handleClass :
    FundamentalGroup (Surface g) (base g) →* Multiplicative (Fin g → ℤ × ℤ) :=
  (representationOfTuple (handleTuple g) relation_handleTuple).comp
    (MulEquiv.ofBijective (presentation g)
      ⟨presentation_injective g, presentation_surjective⟩).symm.toMonoidHom

theorem handleClass_presentation (w : PresentedGroup {orientableWord g}) :
    handleClass g (presentation g w) =
      representationOfTuple (handleTuple g) relation_handleTuple w :=
  congrArg (representationOfTuple (handleTuple g) relation_handleTuple)
    ((MulEquiv.ofBijective (presentation g) _).symm_apply_apply w)

/-- The class of the loop about a hole. -/
theorem handleClass_x {l : ℕ} (hl : l < g) :
    handleClass g ((loops g).x l) =
      .ofAdd fun j : Fin g => if (j : ℕ) = l then (1, 0) else 0 := by
  rw [← (universalTuple_map (loops g) relation_loops).1 l hl]
  exact (handleClass_presentation _).trans
    ((universalTuple_map (handleTuple g) relation_handleTuple).1 l hl)

/-- The class of the loop across a hole. -/
theorem handleClass_s {l : ℕ} (hl : l < g) :
    handleClass g ((loops g).s l) =
      .ofAdd fun j : Fin g => if (j : ℕ) = l then (0, 1) else 0 := by
  rw [← (universalTuple_map (loops g) relation_loops).2 l hl]
  exact (handleClass_presentation _).trans
    ((universalTuple_map (handleTuple g) relation_handleTuple).2 l hl)

variable (g) in
/-- The class in the abelianised group with given exponent sums. -/
def ofExponents :
    Multiplicative (Fin g → ℤ × ℤ) →* Abelianization (FundamentalGroup (Surface g) (base g)) where
  toFun v := ∏ j : Fin g, Abelianization.of ((loops g).x j) ^ (v.toAdd j).1 *
    Abelianization.of ((loops g).s j) ^ (v.toAdd j).2
  map_one' := by simp
  map_mul' v w := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by
      simp only [toAdd_mul, Pi.add_apply, Prod.fst_add, Prod.snd_add, zpow_add]
      exact mul_mul_mul_comm _ _ _ _

/-- The exponent sums determine the class in the abelianised group. -/
theorem ofExponents_handleClass (γ : FundamentalGroup (Surface g) (base g)) :
    ofExponents g (handleClass g γ) = Abelianization.of γ := by
  refine DFunLike.congr_fun (f := (ofExponents g).comp (handleClass g)) (hom_ext_loops ?_ ?_) γ
  all_goals
    intro l hl
    simp only [MonoidHom.comp_apply, handleClass_x hl, handleClass_s hl, ofExponents,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single (⟨l, hl⟩ : Fin g)
      (fun j _ hj => by simp [Fin.val_ne_of_ne hj]) (fun h => absurd (Finset.mem_univ _) h)]
    simp

/-- The loops without exponent sums are the products of commutators. -/
theorem ker_handleClass (g : ℕ) :
    (handleClass g).ker = commutator (FundamentalGroup (Surface g) (base g)) := by
  refine le_antisymm (fun γ hγ => ?_) ?_
  · rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← ofExponents_handleClass,
      MonoidHom.mem_ker.1 hγ, map_one]
  · exact Abelianization.commutator_subset_ker _

/-- All exponent sums occur. -/
theorem handleClass_surjective (g : ℕ) : Function.Surjective (handleClass g) := by
  intro v
  refine (MonoidHom.mem_range (f := handleClass g)).1 ?_
  have hv : v = ∏ j : Fin g, handleClass g ((loops g).x j) ^ (v.toAdd j).1 *
      handleClass g ((loops g).s j) ^ (v.toAdd j).2 := by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    simp only [toAdd_prod, Finset.sum_apply, toAdd_mul, toAdd_zpow, Pi.add_apply, Pi.smul_apply,
      handleClass_x (Fin.isLt _), handleClass_s (Fin.isLt _), toAdd_ofAdd]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [hv]
  exact Subgroup.prod_mem _ fun j _ =>
    mul_mem (zpow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) _)
        (zpow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) _)

/-- The loop about all holes has the class `(-1, 0)` in every handle. -/
theorem handleClass_turnLoop :
    handleClass g (turnLoop g 0 g true) = .ofAdd fun _ : Fin g => (-1, 0) := by
  have e : turnLoop g 0 g true = (prefixProd (loops g).x g)⁻¹ := by
    rw [turnLoop, crossing_zero, crossing_zero, one_mul, mul_one, prefixProd_upperLoop, inv_inv]
  have h : ∀ l ≤ g, handleClass g (prefixProd (loops g).x l) =
      .ofAdd fun j : Fin g => if (j : ℕ) < l then (1, 0) else 0 := by
    intro l
    induction l with
    | zero =>
      intro _
      rw [prefixProd_zero, map_one]
      exact Multiplicative.toAdd.injective (funext fun j => by simp)
    | succ l ih =>
      intro hl
      rw [prefixProd_succ, map_mul, ih (by omega), handleClass_x (show l < g from hl)]
      refine Multiplicative.toAdd.injective (funext fun j => ?_)
      rcases lt_trichotomy (j : ℕ) l with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.not_ge, h.ne', h.not_gt]
  rw [e, map_inv, h g le_rfl]
  exact Multiplicative.toAdd.injective (funext fun j => by simp)

/-- The twist about one hole fixes the loops about the holes and multiplies the loop across it by
a power of the loop about it. -/
theorem loopAction_twist_single {j : ℕ} (hj : j < g) (n : ℤ) (l : ℕ) :
    loopAction (twist g j.lt_succ_self hj n) (twist_base _ _ _) ((loops g).x l) = (loops g).x l ∧
      loopAction (twist g j.lt_succ_self hj n) (twist_base _ _ _) ((loops g).s l) =
        (loops g).s l * if l = j then (loops g).x l ^ n else 1 := by
  have hA : ∀ k, loopAction (twist g j.lt_succ_self hj n) (twist_base _ _ _)
      (crossing g (true, true) (false, true) k) = crossing g (true, true) (false, true) k := by
    intro k
    rw [loopAction, (mapOfEq_twist_loops j.lt_succ_self hj n k).1]
    split_ifs with h
    · obtain rfl : k = j := by omega
      group
    · rfl
  refine ⟨by simp only [loops, upperLoop, map_mul, map_inv, hA], ?_⟩
  have hF : loopAction (twist g j.lt_succ_self hj n) (twist_base _ _ _)
      (crossing g (true, true) (true, false) l) = _ :=
    (mapOfEq_twist_loops j.lt_succ_self hj n l).2
  simp only [loops, arcLoop, upperLoop, map_inv, hF]
  by_cases h : l = j
  · subst h
    rw [if_pos ⟨le_rfl, l.lt_succ_self⟩, if_pos rfl]
    group
  · rw [if_neg (fun h' => h (by omega)), if_neg h, one_mul, mul_one]

/-- The twists in a handle shear its pair of exponent sums and fix the others. -/
theorem handleClass_loopAction_handleTwists {j : ℕ} (hj : j < g) (n : ℤ)
    (γ : FundamentalGroup (Surface g) (base g)) :
    (handleClass g (loopAction (handleTwists g hj n) (handleTwists_base hj n) γ)).toAdd =
      fun i : Fin g => if (i : ℕ) = j then pairShear n ((handleClass g γ).toAdd i)
        else (handleClass g γ).toAdd i := by
  let F : (Fin g → ℤ × ℤ) →+ (Fin g → ℤ × ℤ) :=
    { toFun := fun v i => if (i : ℕ) = j then pairShear n (v i) else v i
      map_zero' := funext fun i => by simp
      map_add' := fun v w => funext fun i => by
        simp only [Pi.add_apply, map_add]; split_ifs <;> rfl }
  refine congrArg Multiplicative.toAdd (DFunLike.congr_fun
    (f := (handleClass g).comp (loopAction (handleTwists g hj n) (handleTwists_base hj n)))
    (g := (AddMonoidHom.toMultiplicative F).comp (handleClass g)) (hom_ext_loops ?_ ?_) γ)
  all_goals
    intro l hl
    refine Multiplicative.toAdd.injective ?_
    simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
    unfold handleTwists
    rw [loopAction_trans (arcTwist g false hj (-n)) (twist g j.lt_succ_self hj n)
      (arcTwist_base hj (-n)) (twist_base _ _ _)]
  · rw [(loopAction_arcTwist hj (-n) hl).1]
    rcases eq_or_ne l j with rfl | hne
    · have hy : ∀ f : FundamentalGroup (Surface g) (base g) →* Multiplicative (Fin g → ℤ × ℤ),
          f (prefixProd (loops g).y l) = f (prefixProd (loops g).x l) := fun f => by
        simp only [map_prefixProd]
        exact prefixProd_congr fun i _ => by
          simp only [Function.comp_apply, Tuple.y, map_mul, map_inv, mul_inv_cancel_comm]
      have hy' := hy ((handleClass g).comp
        (loopAction (twist g l.lt_succ_self hj n) (twist_base _ _ _)))
      simp only [MonoidHom.comp_apply] at hy'
      simp only [if_true, map_mul, map_zpow, map_inv, hy', (loopAction_twist_single hj n l).1,
        (loopAction_twist_single hj n l).2, inv_mul_cancel, mul_one, handleClass_x hl,
        handleClass_s hl]
      funext i
      by_cases hi : (i : ℕ) = l <;> simp [F, hi, Prod.ext_iff]
      ring
    · simp only [if_neg hne, one_mul, (loopAction_twist_single hj n l).1, handleClass_x hl]
      funext i
      by_cases hi : (i : ℕ) = j <;> simp [F, hi, Ne.symm hne, Prod.ext_iff]
  · rw [(loopAction_arcTwist hj (-n) hl).2]
    simp only [(loopAction_twist_single hj n l).2, map_mul, apply_ite (handleClass g),
      map_zpow, map_one, handleClass_x hl, handleClass_s hl]
    funext i
    by_cases hlj : l = j <;> by_cases hi : (i : ℕ) = j <;> by_cases hil : (i : ℕ) = l <;>
      simp_all [F, Prod.ext_iff]

/-- The twists in all handles act on the exponent sums by the shear of each pair. -/
theorem handleClass_loopAction_handleWord (k : ℕ → ℤ)
    (γ : FundamentalGroup (Surface g) (base g)) :
    (handleClass g (loopAction (handleWord g k g) (handleWord_base k g) γ)).toAdd =
      handleShear (fun j : Fin g => k j) (handleClass g γ).toAdd := by
  have key : ∀ l ≤ g, (handleClass g
      (loopAction (handleWord g k l) (handleWord_base k l) γ)).toAdd =
      fun i : Fin g => if (i : ℕ) < l then pairShear (2 * k i) ((handleClass g γ).toAdd i)
        else (handleClass g γ).toAdd i := by
    intro l
    induction l with
    | zero =>
      intro _
      simp only [handleWord, loopAction_refl, Nat.not_lt_zero, if_false]
    | succ l ih =>
      intro hl
      have hl' : l < g := hl
      simp only [handleWord, dif_pos hl']
      rw [loopAction_trans (handleWord g k l) (handleTwists g hl' (2 * k l)) (handleWord_base k l)
        (handleTwists_base hl' _), handleClass_loopAction_handleTwists, ih hl'.le]
      funext i
      rcases lt_trichotomy (i : ℕ) l with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.not_ge, h.ne', h.not_gt]
  rw [key g le_rfl]
  funext i
  simp

end Canon.StandardSurface

end
