/-
Tests for groups with infinite conjugacy classes.
-/
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.FreeInvolutions
import Canon.Published2.GroupVonNeumann.ICC
import Canon.VonNeumann.Witnesses.FinitaryPermutations

/-!
# Tests for groups with infinite conjugacy classes

Examples: the free groups on at least two letters, the permutations of an infinite set, the finitary
permutations of the natural numbers. Non-examples: nontrivial groups that are finite or commutative.
Properties: the link with the factor property, the centre, products and isomorphic groups.
-/

namespace Published2.GroupVonNeumann.ICCSanity

/-- If an element has finitely many conjugates, each element has a nonzero power that commutes
with it. -/
private theorem exists_zpow_commute {G : Type*} [Group G] {h : G} (hfin : (conjugatesOf h).Finite)
    (g : G) : ∃ n : ℤ, n ≠ 0 ∧ Commute (g ^ n) h := by
  by_contra hcon
  push Not at hcon
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => g ^ n * h * (g ^ n)⁻¹)
    (fun m n e => ?_) (fun n => isConj_iff.2 ⟨g ^ n, rfl⟩) hfin
  by_contra hmn
  refine hcon (m - n) (sub_ne_zero.2 hmn) ?_
  have e' : g ^ m * h * (g ^ m)⁻¹ = g ^ n * h * (g ^ n)⁻¹ := e
  have h1 : g ^ (m - n) * h = h * g ^ (m - n) := by
    have h2 : (g ^ n)⁻¹ * (g ^ m * h * (g ^ m)⁻¹) * g ^ m = (g ^ n)⁻¹ * (g ^ n * h * (g ^ n)⁻¹) *
      g ^ m := by rw [e']
    rw [sub_eq_neg_add, zpow_add, zpow_neg]
    simpa [mul_assoc] using h2
  exact h1

/-- Example. A free group on at least two letters is an ICC group. -/
theorem isICC_freeGroup (α : Type*) [Nontrivial α] : IsICC (FreeGroup α) := by
  intro h hh hfin
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨m, hm, hma⟩ := exists_zpow_commute hfin (FreeGroup.of a)
  obtain ⟨n, hn, hnb⟩ := exists_zpow_commute hfin (FreeGroup.of b)
  obtain ⟨z, hz⟩ := IsFreeGroup.exists_centralizer_eq_zpowers hh
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (hz ▸ Subgroup.mem_centralizer_singleton_iff.2 hma.eq)
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1
    (hz ▸ Subgroup.mem_centralizer_singleton_iff.2 hnb.eq)
  classical
  have hcount : ∀ c d : α, (FreeGroup.lift fun x : α =>
      if x = d then Multiplicative.ofAdd (1 : ℤ) else 1) (FreeGroup.of c) =
        if c = d then Multiplicative.ofAdd (1 : ℤ) else 1 := fun c d => FreeGroup.lift_apply_of
  have e : FreeGroup.of a ^ (m * l) = FreeGroup.of b ^ (n * k) := by
    rw [zpow_mul, zpow_mul, ← hk, ← hl, ← zpow_mul, ← zpow_mul, mul_comm]
  have ea := congrArg (FreeGroup.lift fun x : α =>
    if x = a then Multiplicative.ofAdd (1 : ℤ) else 1) e
  rw [map_zpow, map_zpow, hcount, hcount, if_pos rfl, if_neg hab.symm, one_zpow,
    ← ofAdd_zsmul, ofAdd_eq_one] at ea
  have hl0 : l = 0 := by simpa [hm] using ea
  have eb := congrArg (FreeGroup.lift fun x : α =>
    if x = b then Multiplicative.ofAdd (1 : ℤ) else 1) hl
  rw [hl0, zpow_zero, map_one, map_zpow, hcount, if_pos rfl, ← ofAdd_zsmul, eq_comm,
    ofAdd_eq_one] at eb
  exact hn (by simpa using eb)

/-- Example. The group of all permutations of an infinite set is an ICC group. -/
theorem isICC_perm (α : Type*) [Infinite α] : IsICC (Equiv.Perm α) := fun σ hσ =>
  (_root_.GroupVonNeumann.perm_conjClass_infinite σ hσ).mono (by
    rintro _ ⟨ρ, -, rfl⟩
    exact isConj_iff.2 ⟨ρ, rfl⟩)

/-- Example. The group of permutations of the natural numbers that move finitely many of them is an
ICC group. -/
theorem isICC_finitaryPerm : IsICC _root_.GroupVonNeumann.finitaryPerm := fun σ hσ => by
  refine Set.Infinite.of_image Subtype.val
    ((_root_.GroupVonNeumann.finitaryPerm_conjClass_infinite σ.1
      fun h => hσ (Subtype.ext h)).mono ?_)
  rintro _ ⟨ρ, hρ, rfl⟩
  exact ⟨⟨ρ, hρ⟩ * σ * ⟨ρ, hρ⟩⁻¹, isConj_iff.2 ⟨⟨ρ, hρ⟩, rfl⟩, rfl⟩

/-- Non-example. A nontrivial commutative group, such as the group of integers, is not an ICC
group. -/
theorem not_isICC_of_comm {A : Type*} [CommGroup A] [Nontrivial A] : ¬ IsICC A := fun h => by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  refine h a ha ((Set.finite_singleton a).subset fun b hb => ?_)
  exact (isConj_iff_eq.1 hb).symm

/-- Non-example. A nontrivial finite group is not an ICC group. -/
theorem not_isICC_of_finite {G : Type*} [Group G] [Finite G] [Nontrivial G] : ¬ IsICC G := fun h => by
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  exact h a ha (Set.toFinite _)

/-- Property. The centre of an ICC group is trivial. -/
theorem center_eq_bot {G : Type*} [Group G] (h : IsICC G) : Subgroup.center G = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun z hz => ?_
  by_contra hz1
  refine h z hz1 ((Set.finite_singleton z).subset fun b hb => ?_)
  obtain ⟨c, rfl⟩ := isConj_iff.1 hb
  rw [Set.mem_singleton_iff, Subgroup.mem_center_iff.1 hz c, mul_inv_cancel_right]

/-- Property. The product of two groups is an ICC group exactly when both factors are. -/
theorem isICC_prod_iff {G H : Type*} [Group G] [Group H] : IsICC (G × H) ↔ IsICC G ∧ IsICC H := by
  have key : ∀ a : G × H, conjugatesOf a = conjugatesOf a.1 ×ˢ conjugatesOf a.2 := fun a => by
    ext b
    constructor
    · intro hb
      obtain ⟨c, rfl⟩ := isConj_iff.1 hb
      exact ⟨isConj_iff.2 ⟨c.1, rfl⟩, isConj_iff.2 ⟨c.2, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨c, hc⟩ := isConj_iff.1 h1
      obtain ⟨d, hd⟩ := isConj_iff.1 h2
      exact isConj_iff.2 ⟨(c, d), Prod.ext hc hd⟩
  constructor
  · intro h
    refine ⟨fun a ha hfin => h (a, 1) (fun e => ha (congrArg Prod.fst e)) ?_,
      fun b hb hfin => h (1, b) (fun e => hb (congrArg Prod.snd e)) ?_⟩
    · rw [key]
      exact hfin.prod ((Set.finite_singleton 1).subset fun c hc => (isConj_one_right.1 hc))
    · rw [key]
      exact ((Set.finite_singleton 1).subset fun c hc => (isConj_one_right.1 hc)).prod hfin
  · rintro ⟨hG, hH⟩ ⟨a, b⟩ hab hfin
    rw [key] at hfin
    by_cases ha : a = 1
    · exact hH b (fun hb => hab (Prod.ext ha hb)) (hfin.of_prod_right ⟨a, mem_conjugatesOf_self⟩)
    · exact hG a ha (hfin.of_prod_left ⟨b, mem_conjugatesOf_self⟩)

/-- Link. A group is an ICC group exactly when its von Neumann algebra is a factor. -/
theorem isICC_iff_isFactor {G : Type*} [Group G] :
    IsICC G ↔ (_root_.GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsFactorB := by
  rw [_root_.GroupVonNeumann.isFactor_groupVN_top_iff]
  have key : ∀ g : G, {k : G | ∃ h : G, k = h * g * h⁻¹} = conjugatesOf g := fun g => by
    ext k
    exact ⟨fun ⟨h, hk⟩ => isConj_iff.2 ⟨h, hk.symm⟩, fun hk => by
      obtain ⟨h, hk⟩ := isConj_iff.1 hk
      exact ⟨h, hk.symm⟩⟩
  simp only [key]
  rfl

end Published2.GroupVonNeumann.ICCSanity
