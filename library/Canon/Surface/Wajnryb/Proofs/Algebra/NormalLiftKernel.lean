/-
The kernel met by normal lifts of Wajnryb's generators.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.CentralExtension
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Normal lifts and the kernel of a central extension

Normal lifts of the generators of a group with Wajnryb's relations are unique.  Their pair class
and their chain class are all that can spoil the relations, so when the relations present the
group, the subgroup that they generate meets the kernel in the subgroup of these two classes.

## Main definitions

* `Surface.Wajnryb.chainClass X`: the failure of the chain relation.

## Main statements

* `Surface.Wajnryb.IsNormalLift.unique`: normal lifts are unique.
* `Surface.Wajnryb.IsNormalLift.relations_map`: the relations modulo the two classes.
* `Surface.Wajnryb.IsNormalLift.mem_closure_classes`: the kernel met by the lifts.
-/

open MonoidHom
open scoped commutatorElement

namespace Surface.Wajnryb

universe u v w

variable {G : Type v} {E : Type u} [Group G] [Group E] {g : ℕ} {p : E →* G} {x : ℕ → G}
  {X : ℕ → E}

/-- The quotient of the two sides of the three-chain relation. -/
def chainClass (X : ℕ → E) : E := (X 1 * X 2 * X 3) ^ 4 * (X 0 * otherWord X)⁻¹

/-- The chain class commutes with homomorphisms. -/
theorem map_chainClass {E' : Type w} [Group E'] (f : E →* E') :
    f (chainClass X) = chainClass (f ∘ X) := by
  simp [chainClass, map_otherWord]

/-- A scale of a braiding pair that keeps the braiding is the same on both members. -/
theorem eq_of_braid_mul {a b z w : E} (hz : ∀ e, Commute z e) (hw : ∀ e, Commute w e)
    (h : a * b * a = b * a * b)
    (h' : z * a * (w * b) * (z * a) = w * b * (z * a) * (w * b)) : z = w := by
  have e1 : z * a * (w * b) * (z * a) = z * (w * z) * (a * b * a) := by
    calc z * a * (w * b) * (z * a) = z * (a * w) * (b * z) * a := by group
      _ = z * (w * a) * (z * b) * a := by rw [(hw a).eq, (hz b).eq]
      _ = z * w * (a * z) * b * a := by group
      _ = z * w * (z * a) * b * a := by rw [(hz a).eq]
      _ = _ := by group
  have e2 : w * b * (z * a) * (w * b) = z * (w * w) * (a * b * a) := by
    calc w * b * (z * a) * (w * b) = w * (b * z) * (a * w) * b := by group
      _ = w * (z * b) * (w * a) * b := by rw [(hz b).eq, (hw a).eq]
      _ = (w * z) * (b * w) * a * b := by group
      _ = (z * w) * (w * b) * a * b := by rw [(hz w).eq, (hw b).eq]
      _ = z * (w * w) * (b * a * b) := by group
      _ = _ := by rw [h]
  rw [e1, e2] at h'
  exact mul_left_cancel (mul_left_cancel (mul_right_cancel h'))

namespace IsNormalLift

/-- Images of normal lifts along a homomorphism over the group are normal lifts. -/
theorem comp {E' : Type w} [Group E'] {p' : E' →* G} (L : IsNormalLift g p x X) (f : E →* E')
    (hf : p'.comp f = p) : IsNormalLift g p' x (f ∘ X) where
  map i hi := by
    rw [← L.map i hi, ← hf]
    rfl
  braid i hi hi' := by simpa using congrArg f (L.braid i hi hi')
  braid_zero := by simpa using congrArg f L.braid_zero
  lantern := by simpa [map_lanternWord] using congrArg f L.lantern

variable (L : IsNormalLift g p x X) (R : Relations g x) (hp : p.ker ≤ Subgroup.center E)
include L R

/-- The chain class lies in the kernel. -/
theorem map_chainClass_eq_one : p (chainClass X) = 1 := by
  have h3 := R.three_le
  rw [map_chainClass, chainClass, mul_inv_eq_one]
  simpa [otherWord, otherMover, L.map 0 (by omega), L.map 1 (by omega), L.map 2 (by omega),
    L.map 3 (by omega), L.map 4 (by omega)] using R.chain

include hp

/-- **Normal lifts are unique.** -/
theorem unique {Y : ℕ → E} (M : IsNormalLift g p x Y) : ∀ i ≤ 2 * g, Y i = X i := by
  have h3 := R.three_le
  set z : ℕ → E := fun i => Y i * (X i)⁻¹ with hz
  have hp1 : ∀ i ≤ 2 * g, p (z i) = 1 := fun i hi => by
    simp [hz, L.map i hi, M.map i hi]
  have hc : ∀ i ≤ 2 * g, ∀ e, Commute (z i) e := fun i hi => commute_of_map_eq_one hp (hp1 i hi)
  have hY : ∀ i, Y i = z i * X i := fun i => by simp [hz]
  have hstep : ∀ i, 1 ≤ i → i + 1 ≤ 2 * g → z i = z (i + 1) := fun i hi hi' =>
    eq_of_braid_mul (hc i (by omega)) (hc (i + 1) hi') (L.braid i hi hi')
      (by simpa only [← hY] using M.braid i hi hi')
  have hall : ∀ i ≤ 2 * g, z i = z 1 := fun i hi => by
    have pos : ∀ i, 1 ≤ i → i ≤ 2 * g → z i = z 1 := fun i hi hi' => by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih => rw [← hstep i hi hi', ih (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [← pos 4 (by omega) (by omega)]
      exact eq_of_braid_mul (hc 0 (by omega)) (hc 4 (by omega)) L.braid_zero
        (by simpa only [← hY] using M.braid_zero)
    · exact pos i h hi
  suffices h1 : z 1 = 1 by exact fun i hi => by rw [hY, hall i hi, h1, one_mul]
  have c := hc 1 (by omega)
  have hY' : ∀ i ≤ 2 * g, Y i = z 1 * X i := fun i hi => by rw [hY, hall i hi]
  have hl : ∀ k, lanternWord Y k = z 1 * lanternWord X k := fun k => by
    have conj : ∀ m m' : E, p m' = p m → m' * Y 0 * m'⁻¹ = z 1 * (m * X 0 * m⁻¹) :=
      fun m m' h => by
        rw [conj_eq_of_map_eq hp h, hY' 0 (by omega), ← mul_assoc m, ← (c m).eq]
        group
    fin_cases k <;> exact conj _ _ (by
      simp only [shiftMover, skipMover, widenMover, map_mul, map_inv,
        L.map 0 (by omega), L.map 1 (by omega), L.map 2 (by omega), L.map 3 (by omega),
        L.map 4 (by omega), L.map 5 (by omega), L.map 6 (by omega),
        M.map 0 (by omega), M.map 1 (by omega), M.map 2 (by omega), M.map 3 (by omega),
        M.map 4 (by omega), M.map 5 (by omega), M.map 6 (by omega)])
  have two : ∀ a b, z 1 * a * (z 1 * b) = z 1 * z 1 * (a * b) := fun a b => by
    rw [mul_assoc, ← mul_assoc a, ← (c a).eq]; group
  have three : ∀ a b d, z 1 * a * (z 1 * b) * (z 1 * d) = z 1 * z 1 * z 1 * (a * b * d) :=
    fun a b d => by
      rw [two, mul_assoc (z 1 * z 1), ← mul_assoc (a * b), ← (c (a * b)).eq]; group
  have e := M.lantern
  rw [hl, hl, hl, hY' 0 (by omega), hY' 1 (by omega), hY' 3 (by omega), hY' 5 (by omega),
    three, three, L.lantern, mul_assoc (z 1 * z 1 * z 1), ← mul_assoc (X 1 * X 3 * X 5),
    ← (c (X 1 * X 3 * X 5)).eq, mul_assoc (z 1)] at e
  exact right_eq_mul.1 ((mul_left_cancel e).trans (mul_assoc _ _ _))

/-- **Modulo the pair class and the chain class the normal lifts satisfy the relations.** -/
theorem relations_map {Q : Type w} [Group Q] (q : E →* Q) (hq : q (pairClass X) = 1)
    (hq' : q (chainClass X) = 1) : Relations g (q ∘ X) where
  three_le := R.three_le
  braid i hi hi' := by simpa using congrArg q (L.braid i hi hi')
  comm i j hi hij hj := by
    show Commute (q (X i)) (q (X j))
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
      L.commutator_chain R hp hi hij hj, hq]
  braid_zero := by simpa using congrArg q L.braid_zero
  comm_zero i hi hi4 hig := by
    show Commute (q (X 0)) (q (X i))
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
      L.commutator_eq R hp (Nat.zero_le _) hig (by omega) (by omega) (by omega) (by omega)
        (by omega), hq]
  chain := by
    rw [map_chainClass, chainClass, mul_inv_eq_one] at hq'
    exact hq'
  lantern := by simpa [map_lanternWord] using congrArg q L.lantern
  hyper := by
    rw [← map_hyperWord, ← map_holesWord]
    exact (L.commute_hyper R hp).map q

/-- **The kernel met by normal lifts.** If every family with the relations is the image of `x`,
the subgroup generated by the lifts meets the kernel in that of the pair and chain classes. -/
theorem mem_closure_classes
    (huniv : ∀ {Q : Type u} [Group Q] (y : ℕ → Q), Relations g y →
      ∃ f : G →* Q, ∀ i ≤ 2 * g, f (x i) = y i)
    {z : E} (hz : z ∈ Subgroup.closure (X '' Set.Iic (2 * g))) (hz1 : p z = 1) :
    z ∈ Subgroup.closure {pairClass X, chainClass X} := by
  set N := Subgroup.closure {pairClass X, chainClass X} with hN
  have hNc : N ≤ Subgroup.center E := (Subgroup.closure_le _).2 (by
    rintro a (rfl | rfl)
    · exact hp (MonoidHom.mem_ker.2 (L.map_pairClass R))
    · exact hp (MonoidHom.mem_ker.2 (L.map_chainClass_eq_one R)))
  have : N.Normal := ⟨fun n hn e => by
    rw [(Subgroup.mem_center_iff.1 (hNc hn) e), mul_inv_cancel_right]; exact hn⟩
  have mem : ∀ a ∈ ({pairClass X, chainClass X} : Set E), QuotientGroup.mk' N a = 1 :=
    fun a ha => (QuotientGroup.eq_one_iff a).2 (Subgroup.subset_closure ha)
  obtain ⟨f, hf⟩ := huniv _
    (L.relations_map R hp (QuotientGroup.mk' N) (mem _ (by simp)) (mem _ (by simp)))
  have heq : Set.EqOn (f.comp p) (QuotientGroup.mk' N) (X '' Set.Iic (2 * g)) := by
    rintro _ ⟨i, hi, rfl⟩
    show f (p (X i)) = _
    rw [L.map i hi, hf i hi]
    rfl
  have := MonoidHom.eqOn_closure heq hz
  rw [MonoidHom.comp_apply, hz1, map_one] at this
  exact (QuotientGroup.eq_one_iff z).1 this.symm

/-- In genus four and more, or when the kernel has no element of order two, the kernel met by
normal lifts consists of the powers of the chain class. -/
theorem mem_zpowers_chainClass
    (huniv : ∀ {Q : Type u} [Group Q] (y : ℕ → Q), Relations g y →
      ∃ f : G →* Q, ∀ i ≤ 2 * g, f (x i) = y i)
    (h : 4 ≤ g ∨ ∀ z, p z = 1 → z * z = 1 → z = 1)
    {z : E} (hz : z ∈ Subgroup.closure (X '' Set.Iic (2 * g))) (hz1 : p z = 1) :
    z ∈ Subgroup.zpowers (chainClass X) := by
  have h1 : pairClass X = 1 := h.elim (L.pairClass_eq_one R hp) fun h' =>
    h' _ (L.map_pairClass R) (L.pairClass_mul_self R hp)
  refine (?_ : Subgroup.closure {pairClass X, chainClass X} ≤ _)
    (L.mem_closure_classes R hp huniv hz hz1)
  rw [Subgroup.closure_le, h1]
  rintro a (rfl | rfl)
  · exact one_mem _
  · exact Subgroup.mem_zpowers _

end IsNormalLift

end Surface.Wajnryb
