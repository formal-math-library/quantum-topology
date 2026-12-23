/-
The algebra behind completeness in genus two.
-/
import Canon.Lemmas.GroupTheory.SphereBraidRelations
import Canon.Surface.Wajnryb.Proofs.Push.Complete
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.IntervalCases

/-!
# Completeness in genus two from the relations of six points

In a family with the relations of genus two the word of the involution commutes with all five
members, and modulo it their inverses have the relations of six points on the sphere.  So if every
word that a family kills is killed modulo the relations of six points, and its involution is not
one, then the family is complete: a killed word is a power of the involution, of even exponent.

## Main results

* `Surface.Wajnryb.GenusTwoRelations.commute_involutionWord`: the involution is central.
* `Surface.Wajnryb.GenusTwoRelations.isSixPoint_inv`: the relations of six points.
* `Surface.Wajnryb.isComplete_two_of_sixPoint`: completeness.
-/

open Braid

namespace Surface.Wajnryb

universe u

variable {G : Type*} [Group G] {x : ℕ → G}

/-- The word of the involution in genus two. -/
def involutionWord (x : ℕ → G) : G :=
  x 1 * x 2 * x 3 * x 4 * x 0 * x 0 * x 4 * x 3 * x 2 * x 1

/-- Homomorphisms carry the involution to the involution. -/
theorem map_involutionWord {H : Type*} [Group H] (f : G →* H) :
    f (involutionWord x) = involutionWord fun i => f (x i) := by
  simp only [involutionWord, map_mul]

/-- The generators of the braid group on six strands. -/
private abbrev S (i : Fin 5) : BraidGroup 6 := BraidGroup.σ i

/-- The braid of the first strand round the others commutes with the other generators. -/
private theorem braid_involution :
    let h := S 0 * S 1 * S 2 * S 3 * S 4 * S 4 * S 3 * S 2 * S 1 * S 0
    h * S 1 = S 1 * h ∧ h * S 2 = S 2 * h ∧ h * S 3 = S 3 * h ∧ h * S 4 = S 4 * h := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

/-- The involution commutes with the five members. -/
theorem GenusTwoRelations.commute_involutionWord (R : GenusTwoRelations x) {i : ℕ} (hi : i ≤ 4) :
    Commute (involutionWord x) (x i) := by
  let f : BraidGroup 6 →* G :=
    BraidGroup.lift (n := 6) ![x 1, x 2, x 3, x 4, x 0] R.braidFive.1 R.braidFive.2
  have hS : ∀ j, f (S j) = ![x 1, x 2, x 3, x 4, x 0] j := fun j =>
    BraidGroup.lift_σ (n := 6) _ R.braidFive.1 R.braidFive.2 j
  have key : ∀ a b, a = b → f a = f b := fun _ _ => congrArg f
  obtain ⟨h₁, h₂, h₃, h₄⟩ := braid_involution
  replace h₁ := key _ _ h₁
  replace h₂ := key _ _ h₂
  replace h₃ := key _ _ h₃
  replace h₄ := key _ _ h₄
  simp only [map_mul, hS] at h₁ h₂ h₃ h₄
  interval_cases i
  exacts [h₄, R.commute_hyper, h₁, h₂, h₃]

/-- The product in descending order times that in ascending order is the involution. -/
theorem GenusTwoRelations.descending_mul_ascending (R : GenusTwoRelations x) :
    x 0 * x 4 * x 3 * x 2 * x 1 * (x 1 * x 2 * x 3 * x 4 * x 0) = involutionWord x := by
  have hc : Commute (involutionWord x) (x 1 * x 2 * x 3 * x 4 * x 0) :=
    ((((R.commute_involutionWord (i := 1) (by norm_num)).mul_right
      (R.commute_involutionWord (i := 2) (by norm_num))).mul_right
      (R.commute_involutionWord (i := 3) (by norm_num))).mul_right
      (R.commute_involutionWord (i := 4) le_rfl)).mul_right
      (R.commute_involutionWord (i := 0) (by norm_num))
  rw [← mul_right_inj (x 1 * x 2 * x 3 * x 4 * x 0), ← hc.eq]
  simp only [involutionWord, mul_assoc]

/-- Homomorphisms carry the relations of genus two along. -/
theorem GenusTwoRelations.map {H : Type*} [Group H] (R : GenusTwoRelations x) (f : G →* H) :
    GenusTwoRelations fun i => f (x i) where
  braidFive := by
    have hf : ∀ i : Fin 5, ![f (x 1), f (x 2), f (x 3), f (x 4), f (x 0)] i =
        f (![x 1, x 2, x 3, x 4, x 0] i) := fun i => by fin_cases i <;> rfl
    exact ⟨fun i j h => by rw [hf, hf, ← map_mul, R.braidFive.1 i j h, map_mul],
      fun i j h => by rw [hf, hf, ← map_mul, ← map_mul, R.braidFive.2 i j h, map_mul, map_mul]⟩
  chain := by simpa only [map_mul, map_pow, map_one] using congrArg f R.chain
  hyper_sq := by simpa only [map_mul, map_pow, map_one] using congrArg f R.hyper_sq
  commute_hyper := by simpa only [map_mul] using R.commute_hyper.map f

/-- The relations of genus two in two groups hold in the product. -/
theorem GenusTwoRelations.prod {H : Type*} [Group H] {y : ℕ → H} (R : GenusTwoRelations x)
    (R' : GenusTwoRelations y) : GenusTwoRelations fun i => (x i, y i) where
  braidFive := by
    have hp : ∀ i : Fin 5,
        ![(x 1, y 1), (x 2, y 2), (x 3, y 3), (x 4, y 4), (x 0, y 0)] i =
          (![x 1, x 2, x 3, x 4, x 0] i, ![y 1, y 2, y 3, y 4, y 0] i) := fun i => by
      fin_cases i <;> rfl
    exact ⟨fun i j h => by
        rw [hp, hp]; exact Prod.ext (R.braidFive.1 i j h) (R'.braidFive.1 i j h),
      fun i j h => by
        rw [hp, hp]; exact Prod.ext (R.braidFive.2 i j h) (R'.braidFive.2 i j h)⟩
  chain := Prod.ext R.chain R'.chain
  hyper_sq := Prod.ext R.hyper_sq R'.hyper_sq
  commute_hyper := Prod.ext R.commute_hyper.eq R'.commute_hyper.eq

/-- When the involution is one, the inverses have the relations of six points. -/
theorem GenusTwoRelations.isSixPoint_inv (R : GenusTwoRelations x) (h5 : x 5 = x 0)
    (hh : involutionWord x = 1) : SphereBraid.IsSixPoint fun i => (x i)⁻¹ := by
  have hd := R.descending_mul_ascending.trans hh
  refine ⟨fun i j h1 h2 h3 => ?_, fun i h1 h2 => ?_, ?_, ?_⟩
  · have hc : Commute (x i) (x j) := by
      have : i ≤ 3 := by omega
      interval_cases i <;> interval_cases j <;> (try simp only [h5]) <;>
        first
        | exact R.braidFive.1 0 2 (by decide)
        | exact R.braidFive.1 0 3 (by decide)
        | exact R.braidFive.1 1 3 (by decide)
        | exact R.braidFive.1 0 4 (by decide)
        | exact R.braidFive.1 1 4 (by decide)
        | exact R.braidFive.1 2 4 (by decide)
    exact hc.inv_inv.eq
  · have hb : x i * x (i + 1) * x i = x (i + 1) * x i * x (i + 1) := by
      interval_cases i <;> simp only [Nat.reduceAdd, h5] <;>
        first
        | exact R.braidFive.2 0 1 rfl
        | exact R.braidFive.2 1 2 rfl
        | exact R.braidFive.2 2 3 rfl
        | exact R.braidFive.2 3 4 rfl
    simpa only [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) hb
  · refine inv_injective ?_
    simp only [h5, mul_inv_rev, inv_inv, inv_one, ← mul_assoc]
    simpa only [← mul_assoc] using hd
  · simp only [h5]
    have hQ : (x 1)⁻¹ * (x 2)⁻¹ * (x 3)⁻¹ * (x 4)⁻¹ * (x 0)⁻¹ =
        x 1 * x 2 * x 3 * x 4 * x 0 := by
      rw [eq_inv_of_mul_eq_one_right hd]
      group
    rw [hQ, R.chain]

/-- **Completeness in genus two.**  A family with the relations whose involution is not one is
complete if each word in the inverses of its members, in the order of the chain, that it kills is
killed modulo the relations of six points. -/
theorem isComplete_two_of_sixPoint {M : Type u} [Group M] {a : ℕ → M} (R : GenusTwoRelations a)
    (hne : involutionWord a ≠ 1)
    (hker : ∀ (G : Type u) [Group G] (s : ℕ → G), SphereBraid.IsSixPoint s →
      ∀ w : FreeGroup (Fin 5),
        FreeGroup.lift (fun k : Fin 5 => (a ((k.val + 1) % 5))⁻¹) w = 1 →
          FreeGroup.lift (fun k : Fin 5 => s (k.val + 1)) w = 1) :
    IsComplete 2 a := by
  intro Q _ y hy v hv
  have Ry : GenusTwoRelations y := by simpa [HasRelations] using hy
  let z : Fin 5 → Q × M := fun i => (y i, a i)
  let H : Subgroup (Q × M) := Subgroup.closure (Set.range z)
  let x : ℕ → H := fun i =>
    ⟨z ⟨i % 5, Nat.mod_lt _ (by norm_num)⟩, Subgroup.subset_closure ⟨_, rfl⟩⟩
  have hsub : ∀ {p : ℕ → H}, (GenusTwoRelations fun i => (p i : Q × M)) → GenusTwoRelations p := by
    intro p Rp
    have hp : ∀ i : Fin 5, ![(p 1 : Q × M), p 2, p 3, p 4, p 0] i =
        H.subtype (![p 1, p 2, p 3, p 4, p 0] i) := fun i => by fin_cases i <;> rfl
    refine ⟨⟨fun i j h => ?_, fun i j h => ?_⟩, ?_, ?_, ?_⟩
    · refine H.subtype_injective ?_
      simpa only [map_mul, ← hp] using Rp.braidFive.1 i j h
    · refine H.subtype_injective ?_
      simpa only [map_mul, ← hp] using Rp.braidFive.2 i j h
    · exact Subtype.ext (by simpa using Rp.chain)
    · exact Subtype.ext (by simpa using Rp.hyper_sq)
    · exact Subtype.ext (by simpa using Rp.commute_hyper.eq)
  have Rz : GenusTwoRelations fun i => (y i, a i) := Ry.prod R
  have Rx : GenusTwoRelations x :=
    hsub ⟨Rz.braidFive, Rz.chain, Rz.hyper_sq, Rz.commute_hyper⟩
  -- the involution is central in the group of the pairs
  have hcen : involutionWord x ∈ Subgroup.center H := by
    refine Subgroup.mem_center_iff.2 fun g => Subtype.ext ?_
    have hle : H ≤ Subgroup.centralizer {((involutionWord x : H) : Q × M)} :=
      (Subgroup.closure_le _).2 (by
        rintro _ ⟨i, rfl⟩
        refine Subgroup.mem_centralizer_iff.2 fun m hm => ?_
        rw [Set.mem_singleton_iff.1 hm]
        have h := congrArg (H.subtype) (Rx.commute_involutionWord (i := i.val) (by omega)).eq
        simp only [map_mul, Subgroup.coe_subtype] at h
        convert h using 2 <;>
          simp [x, Nat.mod_eq_of_lt i.isLt])
    exact (Subgroup.mem_centralizer_iff.1 (hle g.2) _ rfl).symm
  have hZ : (Subgroup.zpowers (involutionWord x)).Normal := ⟨fun m hm g => by
    rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 hcen hm) g, mul_inv_cancel_right]⟩
  set π := QuotientGroup.mk' (Subgroup.zpowers (involutionWord x)) with hπ
  have hs := (Rx.map π).isSixPoint_inv rfl
    (by rw [← map_involutionWord, hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.mem_zpowers _)
  -- the word in the inverses
  let w : FreeGroup (Fin 5) := FreeGroup.lift (fun i : Fin 5 => (FreeGroup.of (i - 1))⁻¹) v
  have hw : ∀ {P : Type u} [Group P] (p : Fin 5 → P),
      FreeGroup.lift (fun k : Fin 5 => (p (k + 1))⁻¹) w = FreeGroup.lift p v := fun p =>
    DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift fun k : Fin 5 => (p (k + 1))⁻¹).comp
        (FreeGroup.lift fun i : Fin 5 => (FreeGroup.of (i - 1))⁻¹))
      (FreeGroup.lift p) fun i => by simp [show i - 1 + 1 = i by revert i; decide]) v
  have hval : ∀ k : Fin 5, (k + 1).val = (k.val + 1) % 5 := fun k => by simp [Fin.val_add]
  have hkill : π (FreeGroup.lift (fun i : Fin 5 => x i) v) = 1 := by
    have h1 := hker _ _ hs w (by
      simp only [← hval]
      rw [hw fun i : Fin 5 => a i]
      exact hv)
    rw [← MonoidHom.comp_apply, FreeGroup.ext_hom (π.comp _)
      (FreeGroup.lift fun i : Fin 5 => π (x i)) fun i => by simp]
    rw [← hw fun i : Fin 5 => π (x i), ← h1]
    congr 2
    funext k
    rw [hval]
    refine congrArg (fun j => (π j)⁻¹) (Subtype.ext ?_)
    simp [x]
  rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff] at hkill
  obtain ⟨n, hn⟩ := hkill
  have hword : FreeGroup.lift (fun i : Fin 5 => (y i, a i)) v =
      ((involutionWord x : H) : Q × M) ^ n := by
    rw [← SubgroupClass.coe_zpow, hn, ← H.coe_subtype, ← MonoidHom.comp_apply]
    refine (DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i => ?_) v).symm
    simp [x, z, Nat.mod_eq_of_lt i.isLt]
  have hfst : ∀ (p : Fin 5 → Q × M),
      (FreeGroup.lift p v).1 = FreeGroup.lift (fun i => (p i).1) v ∧
      (FreeGroup.lift p v).2 = FreeGroup.lift (fun i => (p i).2) v := fun p =>
    ⟨DFunLike.congr_fun (FreeGroup.ext_hom ((MonoidHom.fst Q M).comp (FreeGroup.lift p))
        (FreeGroup.lift fun i => (p i).1) fun i => by simp) v,
      DFunLike.congr_fun (FreeGroup.ext_hom ((MonoidHom.snd Q M).comp (FreeGroup.lift p))
        (FreeGroup.lift fun i => (p i).2) fun i => by simp) v⟩
  have hpair : ((involutionWord x : H) : Q × M) = (involutionWord y, involutionWord a) := rfl
  have h2 : involutionWord a ^ n = 1 := by
    have := congrArg Prod.snd hword
    rw [(hfst _).2, hpair] at this
    exact this.symm.trans hv
  have hn2 : Even n := by
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact even_two_mul k
    · refine absurd ?_ hne
      rwa [zpow_add_one, zpow_mul, zpow_two, ← pow_two,
        show involutionWord a ^ 2 = 1 from R.hyper_sq, one_zpow, one_mul] at h2
  have h1 := congrArg Prod.fst hword
  rw [(hfst _).1, hpair] at h1
  obtain ⟨k, rfl⟩ := hn2
  refine h1.trans ?_
  show involutionWord y ^ (k + k) = 1
  rw [← two_mul, zpow_mul, zpow_two, ← pow_two, show involutionWord y ^ 2 = 1 from Ry.hyper_sq,
    one_zpow]

end Surface.Wajnryb
