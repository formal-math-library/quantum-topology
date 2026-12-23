import Canon.Published3.Garside.GarsideMonoid
import Canon.Lemmas.Braid.PositiveLattice
import Canon.Lemmas.Garside.Ore
import Canon.Lemmas.Links.Garside.KleinBottle
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.Algebra.Order.Pi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Tests for Garside monoids and Garside groups

The positive braids on any number of strands form a Garside monoid with the half twist as a
Garside element, and the braid group is its group of fractions. The same holds for the free
commutative monoids with the product of the generators. Powers of a Garside element are Garside
elements, and a Garside monoid embeds in its group of fractions. Integers, free monoids, the Klein
bottle monoid, a generator of a free commutative monoid and the half twist times a generator fail.
-/

namespace Published3

namespace GarsideMonoidSanity

open Braid MulOpposite Garside.Perm
open Published.Garside (KleinBottle)

/-! ### General properties -/

/-- A partial order in which two elements have a least upper and a greatest lower bound is the
order of a lattice. -/
theorem exists_lattice {α : Type*} (r : α → α → Prop) (hr : ∀ a, r a a)
    (ht : ∀ a b c, r a b → r b c → r a c) (ha : ∀ a b, r a b → r b a → a = b)
    (hs : ∀ a b, ∃ m, r a m ∧ r b m ∧ ∀ x, r a x → r b x → r m x)
    (hi : ∀ a b, ∃ m, r m a ∧ r m b ∧ ∀ x, r x a → r x b → r x m) :
    ∃ _ : Lattice α, ∀ a b : α, a ≤ b ↔ r a b := by
  choose s hs₁ hs₂ hs₃ using hs
  choose i hi₁ hi₂ hi₃ using hi
  exact ⟨{ le := r, le_refl := hr, le_trans := ht, le_antisymm := ha, sup := s,
           le_sup_left := hs₁, le_sup_right := hs₂, sup_le := fun a b c => hs₃ a b c,
           inf := i, inf_le_left := hi₁, inf_le_right := hi₂,
           le_inf := fun a b c => hi₃ b c a }, fun _ _ => Iff.rfl⟩

section general

variable {M : Type*} [Monoid M]

/-- An atomic monoid has no invertible element but `1`. -/
theorem eq_one_of_mul_eq_one (h : IsAtomicMonoid M) {a b : M} (hab : a * b = 1) : a = 1 := by
  obtain ⟨ν, h₀, h₁⟩ := h
  have h₂ := h₁ a b
  rw [hab, (h₀ 1).2 rfl] at h₂
  exact (h₀ a).1 (by omega)

/-- Every element passes a Garside element from the left to the right, and from the right to the
left. -/
theorem exists_mul_eq_mul {Δ : M} (h : IsGarsideElement Δ) (x : M) :
    (∃ y, x * Δ = Δ * y) ∧ ∃ y, Δ * x = y * Δ := by
  have hx : x ∈ Submonoid.closure {a : M | a ∣ Δ} := h.closure_divisors ▸ Submonoid.mem_top x
  induction hx using Submonoid.closure_induction with
  | mem a ha =>
    constructor
    · obtain ⟨b, hb⟩ := ha
      obtain ⟨c, hc⟩ := (h.dvd_iff b).2 ⟨a, hb⟩
      exact ⟨c, by rw [hc, ← mul_assoc, ← hb, ← hc]⟩
    · obtain ⟨b, hb⟩ := (h.dvd_iff a).1 ha
      obtain ⟨c, hc⟩ := (h.dvd_iff b).1 ⟨a, hb⟩
      exact ⟨c, by rw [hc, mul_assoc, ← hb, ← hc]⟩
  | one => exact ⟨⟨1, by simp⟩, 1, by simp⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨⟨c, hc⟩, c', hc'⟩ := iha
    obtain ⟨⟨d, hd⟩, d', hd'⟩ := ihb
    exact ⟨⟨c * d, by rw [mul_assoc, hd, ← mul_assoc, hc, mul_assoc]⟩, c' * d',
      by rw [← mul_assoc, hc', mul_assoc, hd', mul_assoc]⟩

/-- The same for the powers of a Garside element. -/
theorem exists_mul_pow_eq {Δ : M} (h : IsGarsideElement Δ) (k : ℕ) (x : M) :
    (∃ y, x * Δ ^ k = Δ ^ k * y) ∧ ∃ y, Δ ^ k * x = y * Δ ^ k := by
  induction k generalizing x with
  | zero => exact ⟨⟨x, by simp⟩, x, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := (ih x).1
    obtain ⟨z, hz⟩ := (exists_mul_eq_mul h y).1
    obtain ⟨y', hy'⟩ := (exists_mul_eq_mul h x).2
    obtain ⟨z', hz'⟩ := (ih y').2
    exact ⟨⟨z, by rw [pow_succ, ← mul_assoc, hy, mul_assoc, hz, mul_assoc]⟩,
      z', by rw [pow_succ, mul_assoc, hy', ← mul_assoc, hz', mul_assoc]⟩

/-- The positive powers of a Garside element of a Garside monoid are Garside elements. -/
theorem isGarsideElement_pow (hM : IsGarsideMonoid M) {Δ : M} (h : IsGarsideElement Δ) {k : ℕ}
    (hk : k ≠ 0) : IsGarsideElement (Δ ^ k) := by
  have hl (a b c : M) (habc : a * b = a * c) : b = c := hM.cancel a b c 1 (by simpa using habc)
  have hr (a b c : M) (habc : b * a = c * a) : b = c := hM.cancel 1 b c a (by simpa using habc)
  refine ⟨fun a => ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩, top_le_iff.1 ?_⟩
  · obtain ⟨y, hy⟩ := (exists_mul_pow_eq h k b).2
    exact ⟨y, (hr b _ _ (by rw [mul_assoc, ← hb, hy])).symm⟩
  · obtain ⟨y, hy⟩ := (exists_mul_pow_eq h k b).1
    exact ⟨y, hl b _ _ (by rw [← mul_assoc, ← hb, hy])⟩
  · rw [← h.closure_divisors]
    exact Submonoid.closure_mono fun a ha => ha.trans (dvd_pow_self Δ hk)

/-- **Universal property** of the group of fractions: a homomorphism from `M` to a group extends
in one way only. -/
theorem existsUnique_lift {G : Type*} [Group G] (f : M →* G) :
    ∃! g : GroupOfFractions M →* G, g.comp (GroupOfFractions.of M) = f := by
  have hf : ∀ r ∈ {r : FreeGroup M | ∃ a b : M, r = FreeGroup.of a * FreeGroup.of b *
      (FreeGroup.of (a * b))⁻¹}, FreeGroup.lift f r = 1 := by
    rintro _ ⟨a, b, rfl⟩
    simp
  exact ⟨PresentedGroup.toGroup hf, MonoidHom.ext fun a => PresentedGroup.toGroup.of hf,
    fun g hg => PresentedGroup.ext fun a =>
      (DFunLike.congr_fun hg a).trans (PresentedGroup.toGroup.of hf).symm⟩

/-- A Garside monoid embeds in its group of fractions. -/
theorem of_injective (h : IsGarsideMonoid M) : Function.Injective (GroupOfFractions.of M) := by
  refine Garside.injective_of_common_left_mul _
    (fun a b c habc => h.cancel a b c 1 (by simpa using habc))
    (fun a b c habc => h.cancel 1 a b c (by simpa using habc)) (fun a b => ?_) fun H _ ι => ?_
  · obtain ⟨L, hL⟩ := h.right_lattice
    obtain ⟨c, hc⟩ := (hL a (a ⊔ b)).1 le_sup_left
    obtain ⟨d, hd⟩ := (hL b (a ⊔ b)).1 le_sup_right
    exact ⟨c, d, hc.symm.trans hd⟩
  · obtain ⟨g, hg, -⟩ := existsUnique_lift ι
    exact ⟨g, fun m => DFunLike.congr_fun hg m⟩

end general

/-! ### Free commutative monoids -/

/-- The product of the generators of the free commutative monoid `ℕ ^ n` is a Garside element. -/
theorem isGarsideElement_free (n : ℕ) :
    IsGarsideElement (fun _ => Multiplicative.ofAdd 1 : Fin n → Multiplicative ℕ) := by
  refine ⟨fun a => exists_congr fun b => by rw [mul_comm], top_le_iff.1 fun x _ => ?_⟩
  refine Submonoid.pi_mem_of_mulSingle_mem x fun i => ?_
  have h : (Pi.mulSingle i (x i) : Fin n → Multiplicative ℕ) =
      Pi.mulSingle i (Multiplicative.ofAdd 1) ^ (x i).toAdd := by
    rw [← Pi.mulSingle_pow, ← ofAdd_nsmul]
    simp
  rw [h]
  refine Submonoid.pow_mem _ (Submonoid.subset_closure ?_) _
  refine ⟨fun j => if j = i then 1 else Multiplicative.ofAdd 1, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- The free commutative monoid `ℕ ^ n` is a Garside monoid. -/
theorem isGarsideMonoid_free (n : ℕ) : IsGarsideMonoid (Fin n → Multiplicative ℕ) where
  atomic := ⟨fun a => ∑ i, (a i).toAdd, fun a => by simp [funext_iff], fun a b => by
    simp [Finset.sum_add_distrib]⟩
  fg := inferInstance
  cancel a b b' c h := mul_left_cancel (mul_right_cancel h)
  left_lattice := ⟨inferInstance, fun a b => le_iff_exists_mul⟩
  right_lattice := ⟨inferInstance, fun a b => le_iff_exists_mul'⟩
  exists_isGarsideElement := ⟨_, isGarsideElement_free n⟩

/-- A generator of `ℕ ^ 2` is no Garside element: its divisors generate only its own powers. -/
theorem not_isGarsideElement_generator :
    ¬ IsGarsideElement (Pi.mulSingle 0 (Multiplicative.ofAdd 1) : Fin 2 → Multiplicative ℕ) := by
  intro h
  have h₁ : (⊤ : Submonoid (Fin 2 → Multiplicative ℕ)) ≤
      MonoidHom.mker (Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative ℕ) 1) := by
    rw [← h.closure_divisors, Submonoid.closure_le]
    rintro a ⟨b, hb⟩
    have h₂ : (a 1).toAdd + (b 1).toAdd = 0 := congrArg Multiplicative.toAdd (congrFun hb 1).symm
    exact Multiplicative.toAdd.injective (show (a 1).toAdd = 0 by omega)
  have h₃ := h₁ (Submonoid.mem_top fun _ => Multiplicative.ofAdd 1)
  exact absurd h₃ (by simp [MonoidHom.mem_mker])

/-- The group of integers is not an atomic monoid. -/
theorem not_isAtomicMonoid_int : ¬ IsAtomicMonoid (Multiplicative ℤ) := fun h =>
  absurd (eq_one_of_mul_eq_one h (mul_inv_cancel (Multiplicative.ofAdd (1 : ℤ)))) (by decide)

/-- The free monoid on two letters is atomic, but it is no Garside monoid: its letters have no
common multiple. -/
theorem not_isGarsideMonoid_freeMonoid : IsAtomicMonoid (FreeMonoid (Fin 2)) ∧
    ¬ IsGarsideMonoid (FreeMonoid (Fin 2)) := by
  refine ⟨⟨FreeMonoid.length, fun a => FreeMonoid.length_eq_zero, fun a b =>
    (FreeMonoid.length_mul a b).ge⟩, fun h => ?_⟩
  obtain ⟨L, hL⟩ := h.left_lattice
  obtain ⟨a, ha⟩ := (hL (FreeMonoid.of 0) (FreeMonoid.of 0 ⊔ FreeMonoid.of 1)).1 le_sup_left
  obtain ⟨b, hb⟩ := (hL (FreeMonoid.of 1) (FreeMonoid.of 0 ⊔ FreeMonoid.of 1)).1 le_sup_right
  have h₁ := congrArg (fun x => (FreeMonoid.toList x).head?) (ha.symm.trans hb)
  simp at h₁

/-- The generator `a` of the Klein bottle monoid is no Garside element: its left divisors generate
the monoid, but its right divisor `a * b` is no left divisor. -/
theorem not_isGarsideElement_kleinBottle : ¬ IsGarsideElement KleinBottle.a := fun h =>
  absurd ((KleinBottle.dvd_iff _ _).1 ((h.dvd_iff (KleinBottle.a * KleinBottle.b)).2
    ⟨KleinBottle.b, by rw [← mul_assoc, KleinBottle.b_mul_a_mul_b]⟩)) (by decide)

/-- The Klein bottle monoid is no Garside monoid, because it has no norm, although its divisibility
orders are lattices and `a ^ 2` is a Garside element. -/
theorem not_isGarsideMonoid_kleinBottle : ¬ IsGarsideMonoid KleinBottle := by
  rintro ⟨⟨ν, h₀, h₁⟩, -, -, -, -, -⟩
  have h₂ := h₁ (KleinBottle.b * KleinBottle.a) KleinBottle.b
  have h₃ := h₁ KleinBottle.b KleinBottle.a
  rw [KleinBottle.b_mul_a_mul_b] at h₂
  exact KleinBottle.b_ne_one ((h₀ _).1 (by omega))

/-- In a Garside monoid only `a = 1` satisfies `a * b * a = b`. -/
theorem eq_one_of_mul_mul_eq {M : Type} [Monoid M] (h : IsGarsideMonoid M) {a b : M}
    (hab : a * b * a = b) : a = 1 := by
  obtain ⟨ν, h₀, h₁⟩ := h.atomic
  have h₂ := h₁ (a * b) a
  have h₃ := h₁ a b
  rw [hab] at h₂
  exact (h₀ a).1 (by omega)

/-- The group of integers is no Garside group with all its elements as positive monoid. -/
theorem not_isGarsideGroup_top :
    ¬ IsGarsideGroup (⊤ : Submonoid (Multiplicative ℤ)) 1 := fun h => by
  have h₁ := eq_one_of_mul_eq_one h.isGarsideMonoid.atomic
    (a := ⟨Multiplicative.ofAdd 1, trivial⟩) (b := ⟨Multiplicative.ofAdd (-1), trivial⟩) rfl
  exact absurd (congrArg Subtype.val h₁) (by decide)

/-- The group of fractions of the free monoid on two letters is the free group on these
letters. -/
theorem exists_mulEquiv_freeGroup :
    ∃ e : GroupOfFractions (FreeMonoid (Fin 2)) ≃* FreeGroup (Fin 2),
      ∀ i : Fin 2, e (GroupOfFractions.of _ (FreeMonoid.of i)) = FreeGroup.of i := by
  obtain ⟨f, hf, -⟩ := existsUnique_lift (FreeMonoid.lift (FreeGroup.of (α := Fin 2)))
  have hf' (i : Fin 2) : f (GroupOfFractions.of _ (FreeMonoid.of i)) = FreeGroup.of i :=
    (DFunLike.congr_fun hf _).trans (FreeMonoid.lift_eval_of _ i)
  refine ⟨f.toMulEquiv (FreeGroup.lift fun i => GroupOfFractions.of _ (FreeMonoid.of i))
    ((existsUnique_lift (GroupOfFractions.of _)).unique (FreeMonoid.hom_eq fun i => ?_)
      (MonoidHom.id_comp _)) (FreeGroup.ext_hom _ _ fun i => ?_), hf'⟩
  · simp [hf']
  · simp [hf']

/-! ### Positive braids -/

/-- Reading braids backwards: the anti-automorphism of the braid group that fixes the Artin
generators. -/
def rev (n : ℕ) : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  BraidGroup.lift (fun i => op (BraidGroup.σ i))
    (fun _ _ h => congrArg op (BraidGroup.σ_comm h).symm)
    (fun _ _ h => congrArg op (by simpa [mul_assoc] using BraidGroup.σ_braid h))

/-- Reading backwards twice changes nothing. -/
theorem rev_rev {n : ℕ} (b : BraidGroup n) : (rev n (rev n b).unop).unop = b := by
  have hb := BraidGroup.closure_range_σ n ▸ Subgroup.mem_top b
  induction hb using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; simp [rev]
  | one => simp
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [hx]

/-- A positive braid read backwards is positive. -/
theorem unop_rev_mem {n : ℕ} {b : BraidGroup n} (hb : b ∈ positiveSubmonoid n) :
    (rev n b).unop ∈ positiveSubmonoid n := by
  induction hb using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simpa [rev] using σ_mem_positiveSubmonoid i
  | one => simp
  | mul x y _ _ hx hy => simpa using mul_mem hy hx

/-- Left divisibility of positive braids read backwards is right divisibility. -/
theorem exists_eq_mul_iff {n : ℕ} (a b : positiveSubmonoid n) : (∃ c, b = c * a) ↔
    (⟨_, unop_rev_mem a.2⟩ : positiveSubmonoid n) ∣ ⟨_, unop_rev_mem b.2⟩ := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨_, unop_rev_mem c.2⟩, Subtype.ext (by simp)⟩
  · rintro ⟨c, hc⟩
    refine ⟨⟨_, unop_rev_mem c.2⟩, Subtype.ext ?_⟩
    have h := congrArg (fun x : positiveSubmonoid n => (rev n (x : BraidGroup n)).unop) hc
    simpa [rev_rev] using h

variable (m : ℕ)

/-- **Garside's theorem**: the half twist is a Garside element of the monoid of positive
braids. -/
theorem isGarsideElement_halfTwist : IsGarsideElement
    (⟨garside (m + 1), garside_mem_positiveSubmonoid _⟩ : positiveSubmonoid (m + 1)) := by
  have h := (garsideSystem_positive m).toBraidSystem
  rw [← Subtype.ext (fundamental_posGen m) (a2 := ⟨_, garside_mem_positiveSubmonoid _⟩)]
  refine ⟨fun a => ?_, top_le_iff.1 fun x _ => ?_⟩
  · rw [h.dvd_fundamental_iff_exists_mul_eq]
    exact exists_congr fun _ => eq_comm
  · obtain ⟨w, rfl⟩ := h.gen x
    exact list_prod_mem fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact Submonoid.subset_closure (h.gen_dvd_fundamental i)

/-- **Garside's theorem**: the positive braids form a Garside monoid. -/
theorem isGarsideMonoid_braid : IsGarsideMonoid (positiveSubmonoid (m + 1)) := by
  have h := garsideSystem_positive m
  have h' := h.toBraidSystem
  let r (a : positiveSubmonoid (m + 1)) : positiveSubmonoid (m + 1) := ⟨_, unop_rev_mem a.2⟩
  have hr (a : positiveSubmonoid (m + 1)) : r (r a) = a := Subtype.ext (rev_rev _)
  have hd (a b : positiveSubmonoid (m + 1)) : (∃ c, b = c * a) ↔ r a ∣ r b :=
    exists_eq_mul_iff a b
  refine ⟨⟨posLen m, fun a => ⟨h'.eq_one_of_len_eq_zero, fun ha => ha ▸ h'.len_one⟩,
    fun a b => (h'.len_mul a b).ge⟩, Monoid.fg_iff_submonoid_fg _ |>.2
      ((Submonoid.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩),
    fun a b b' c h => mul_left_cancel (mul_right_cancel h),
    exists_lattice (· ∣ ·) dvd_refl (fun _ _ _ => dvd_trans) (fun _ _ => h'.dvd_antisymm)
      h.exists_lcm h.exists_gcd, ?_, _, isGarsideElement_halfTwist m⟩
  simp_rw [hd]
  refine exists_lattice (fun a b => r a ∣ r b) (fun _ => dvd_refl _) (fun _ _ _ => dvd_trans)
    (fun a b hab hba => by rw [← hr a, h'.dvd_antisymm hab hba, hr]) (fun a b => ?_) fun a b => ?_
  · obtain ⟨l, h₁, h₂, h₃⟩ := h.exists_lcm (r a) (r b)
    exact ⟨r l, by rwa [hr], by rwa [hr], fun x hx hy => by rw [hr]; exact h₃ _ hx hy⟩
  · obtain ⟨l, h₁, h₂, h₃⟩ := h.exists_gcd (r a) (r b)
    exact ⟨r l, by rwa [hr], by rwa [hr], fun x hx hy => by rw [hr]; exact h₃ _ hx hy⟩

/-- The braid group is a Garside group: it is the group of fractions of the monoid of positive
braids, with the half twist as Garside element. -/
theorem isGarsideGroup_braid : IsGarsideGroup (positiveSubmonoid (m + 1)) (garside (m + 1)) := by
  refine ⟨isGarsideMonoid_braid m, ⟨_, isGarsideElement_halfTwist m⟩, ?_⟩
  let P := positiveSubmonoid (m + 1)
  obtain ⟨f, hf, -⟩ := existsUnique_lift P.subtype
  have hf' (a : P) : f (GroupOfFractions.of P a) = a := DFunLike.congr_fun hf a
  obtain ⟨g, hg'⟩ : ∃ g : BraidGroup (m + 1) →* GroupOfFractions P,
      ∀ i : Fin m, g (BraidGroup.σ (n := m + 1) i) = GroupOfFractions.of P (posGen m i) :=
    ⟨BraidGroup.lift (n := m + 1) (fun i => GroupOfFractions.of P (posGen m i))
      (fun i j h => by rw [← map_mul, ← map_mul, (garsideSystem_positive m).comm i j h])
      (fun i j h => by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, (garsideSystem_positive m).braid i j h]),
      fun i => BraidGroup.lift_σ (n := m + 1) _ _ _ i⟩
  have hg : (g : BraidGroup (m + 1) →* GroupOfFractions P).comp P.subtype =
      GroupOfFractions.of P := by
    refine MonoidHom.ext fun a => ?_
    obtain ⟨w, rfl⟩ := exists_prod_posGen m a
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => hg' i)
  exact ⟨f.toMulEquiv g
    ((existsUnique_lift (GroupOfFractions.of P)).unique (by rw [MonoidHom.comp_assoc, hf, hg])
      (MonoidHom.id_comp _))
    (BraidGroup.hom_ext fun i => by
      rw [MonoidHom.comp_apply, hg' i, hf']
      rfl), hf'⟩

/-- A representation of the braid group on three strands by matrices over `ℤ / 3`. -/
theorem exists_hom_matrix : ∃ φ : BraidGroup 3 →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
    ∀ i : Fin 2, φ (BraidGroup.σ (n := 3) i) =
      ![⟨!![1, 1; 0, 1], by decide⟩, ⟨!![1, 0; -1, 1], by decide⟩] i :=
  ⟨BraidGroup.lift (n := 3) _ (by decide) (by decide), BraidGroup.lift_σ (n := 3) _ _ _⟩

/-- The half twist on three strands times a generator is no Garside element, although its left
divisors generate the monoid: it has the right divisor `σ 0 * σ 0`, which is no left divisor. -/
theorem not_isGarsideElement_halfTwist_mul (x : positiveSubmonoid 3)
    (hx : (x : BraidGroup 3) = garside 3 * BraidGroup.σ 0) :
    Submonoid.closure {a | a ∣ x} = ⊤ ∧ ¬ IsGarsideElement x := by
  constructor
  · refine top_le_iff.1 ((isGarsideElement_halfTwist 2).closure_divisors ▸
      Submonoid.closure_mono fun a ha => ha.trans ⟨⟨_, σ_mem_positiveSubmonoid 0⟩, Subtype.ext hx⟩)
  · intro h
    have hP := garsideSystem_positive 2
    have hx' : x = posGen 2 0 * posGen 2 1 * (posGen 2 0 * posGen 2 0) :=
      Subtype.ext (hx.trans (by
        rw [garside_eq_halfTwist]
        simp [Garside.halfTwist_succ, Garside.halfTwist_zero, Garside.ascProd_succ,
          Garside.ascProd_zero, BraidGroup.σNat, posGen, mul_assoc]))
    obtain ⟨c, hc⟩ := (h.dvd_iff _).2 ⟨_, hx'⟩
    have hc' : posGen 2 1 * (posGen 2 0 * posGen 2 0) = posGen 2 0 * c :=
      mul_left_cancel (a := posGen 2 0) (by rw [← mul_assoc, ← hx', hc, mul_assoc])
    obtain ⟨w, rfl⟩ := exists_prod_posGen 2 c
    have hw := congrArg (posLen 2) hc'
    rw [hP.len_mul, hP.len_mul, hP.len_mul, hP.len_prod, hP.len_gen, hP.len_gen] at hw
    obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 (show w.length = 2 by omega)
    obtain ⟨φ, hφ⟩ := exists_hom_matrix
    have h₁ := congrArg (fun y : positiveSubmonoid 3 => φ y) hc'
    simp only [posGen, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Submonoid.coe_mul, map_mul, hφ] at h₁
    clear hc hc' hw
    revert i j
    decide

end GarsideMonoidSanity

end Published3
