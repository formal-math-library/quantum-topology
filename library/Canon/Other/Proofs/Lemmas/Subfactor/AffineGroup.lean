import Canon.Other.Proofs.Subfactor.GroupFactor

/-!
# The affine group of the rational line

The group of the maps `x ↦ a x + b` of `ℚ` with `a ≠ 0` and its subgroup of index two of the maps
with `0 < a` have only infinite non-trivial conjugacy classes.
-/

namespace Canon.AffineGroup

/-- The affine bijections of `ℚ`. -/
def affine : Subgroup (Equiv.Perm ℚ) where
  carrier := {σ | ∃ a b : ℚ, a ≠ 0 ∧ ∀ x, σ x = a * x + b}
  one_mem' := ⟨1, 0, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro σ τ ⟨a, b, ha, hσ⟩ ⟨c, d, hc, hτ⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => by simp [hσ, hτ]; ring⟩
  inv_mem' := by
    rintro σ ⟨a, b, ha, hσ⟩
    refine ⟨a⁻¹, -(b / a), inv_ne_zero ha, fun x => (Equiv.symm_apply_eq σ).2 ?_⟩
    rw [hσ]
    field_simp
    ring

/-- The map `x ↦ a x + b` as an element of the affine group. -/
def mk (a b : ℚ) (ha : a ≠ 0) : affine :=
  ⟨⟨fun x => a * x + b, fun x => (x - b) / a, fun x => by field_simp; ring,
    fun x => by field_simp; ring⟩, a, b, ha, fun _ => rfl⟩

@[simp]
theorem mk_apply (a b : ℚ) (ha : a ≠ 0) (x : ℚ) : (mk a b ha).1 x = a * x + b := rfl

/-- The slope of an affine bijection. -/
def slope (σ : affine) : ℚ := σ.1 1 - σ.1 0

theorem apply_eq (σ : affine) (x : ℚ) : σ.1 x = slope σ * x + σ.1 0 := by
  obtain ⟨a, b, -, h⟩ := σ.2
  simp [slope, h]

theorem slope_ne_zero (σ : affine) : slope σ ≠ 0 := fun h =>
  zero_ne_one (σ.1.injective (sub_eq_zero.1 h).symm)

theorem slope_mul (σ τ : affine) : slope (σ * τ) = slope σ * slope τ := by
  obtain ⟨a, b, -, h⟩ := σ.2
  simp [slope, h]
  ring

theorem slope_one : slope 1 = 1 := by
  simp [slope]

@[simp]
theorem slope_mk (a b : ℚ) (ha : a ≠ 0) : slope (mk a b ha) = a := by
  simp [slope]

/-- The orientation preserving affine bijections. -/
def positive : Subgroup affine where
  carrier := {σ | 0 < slope σ}
  one_mem' := by show 0 < slope 1; rw [slope_one]; exact one_pos
  mul_mem' {a b} (ha : 0 < slope a) (hb : 0 < slope b) := by
    show 0 < slope (a * b)
    rw [slope_mul]
    exact mul_pos ha hb
  inv_mem' {a} (ha : 0 < slope a) := by
    show 0 < slope a⁻¹
    have h := slope_mul a⁻¹ a
    rw [inv_mul_cancel, slope_one] at h
    exact pos_of_mul_pos_left (h ▸ one_pos) ha.le

theorem mem_positive {σ : affine} : σ ∈ positive ↔ 0 < slope σ := Iff.rfl

/-- A subgroup containing the translations and the dilations by powers of `2` has infinite
non-trivial conjugacy classes. -/
theorem isICC_of_mem (K : Subgroup affine)
    (hK : ∀ σ : affine, slope σ = 1 ∨ (∃ n : ℕ, slope σ = 2 ^ n) → σ ∈ K) :
    IsICC K where
  infinite_conjClass g hg := by
    have hne : slope g.1 ≠ 1 ∨ g.1.1 0 ≠ 0 := by
      by_contra! h
      refine hg (Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_)))
      rw [apply_eq, h.1, h.2]
      simp
    rcases eq_or_ne (slope g.1) 1 with h1 | h1
    · have hb := hne.resolve_left (not_not.2 h1)
      let c : ℕ → K := fun n => ⟨mk (2 ^ n) 0 (by positivity), hK _ (Or.inr ⟨n, by simp⟩)⟩
      refine Set.infinite_of_injective_forall_mem (f := fun n => c n * g * (c n)⁻¹)
        (fun n m h => ?_) fun n => isConj_iff.2 ⟨c n, rfl⟩
      have hc : ∀ n : ℕ, ((c n * g * (c n)⁻¹).1).1 0 = 2 ^ n * g.1.1 0 := fun n => by
        have : ((c n)⁻¹).1.1 0 = 0 := (Equiv.symm_apply_eq _).2 (by simp [c])
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, this]
        simp [c]
      have := congrArg (fun k : K => k.1.1 0) h
      simp only [hc, mul_eq_mul_right_iff, hb, or_false] at this
      exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
    · let c : ℕ → K := fun n => ⟨mk 1 n one_ne_zero, hK _ (Or.inl (by simp))⟩
      refine Set.infinite_of_injective_forall_mem (f := fun n => c n * g * (c n)⁻¹)
        (fun n m h => ?_) fun n => isConj_iff.2 ⟨c n, rfl⟩
      have hc : ∀ n : ℕ, ((c n * g * (c n)⁻¹).1).1 0 = g.1.1 0 + (1 - slope g.1) * n := fun n => by
        have : ((c n)⁻¹).1.1 0 = -(n : ℚ) := (Equiv.symm_apply_eq _).2 (by simp [c])
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, this]
        rw [apply_eq g.1]
        simp [c]
        ring
      have := congrArg (fun k : K => k.1.1 0) h
      simp only [hc, add_right_inj, mul_eq_mul_left_iff, sub_eq_zero] at this
      simpa [Ne.symm h1] using this

instance : IsICC positive :=
  isICC_of_mem positive fun σ h => by
    rw [mem_positive]
    rcases h with h | ⟨n, h⟩ <;> rw [h] <;> positivity

instance : IsICC affine where
  infinite_conjClass g hg := by
    have h := (isICC_of_mem ⊤ fun _ _ => Subgroup.mem_top _).infinite_conjClass
      ⟨g, Subgroup.mem_top _⟩
      (fun h => hg (congrArg Subtype.val h))
    refine (h.image Subtype.val_injective.injOn).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 hk
    exact isConj_iff.2 ⟨c.1, congrArg Subtype.val hc⟩

instance : Nontrivial affine :=
  ⟨mk 1 1 one_ne_zero, 1, fun h => by simpa using congrArg (fun σ : affine => σ.1 0) h⟩

instance : Nontrivial positive :=
  ⟨⟨mk 1 1 one_ne_zero, by simp [mem_positive]⟩, 1, fun h => by
    simpa using congrArg (fun σ : positive => σ.1.1 0) h⟩

theorem index_positive : positive.index = 2 := by
  refine Subgroup.index_eq_two_iff.2 ⟨mk (-1) 0 (by norm_num), fun b => ?_⟩
  simp only [mem_positive, slope_mul, slope_mk]
  rcases (slope_ne_zero b).lt_or_gt with h | h
  · exact Or.inl ⟨by linarith, h.not_gt⟩
  · exact Or.inr ⟨h, by linarith⟩

/-- The affine bijections whose slope is a power of `2`. -/
def dyadic : Subgroup affine where
  carrier := {σ | ∃ k : ℤ, slope σ = 2 ^ k}
  one_mem' := ⟨0, by simp [slope_one]⟩
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, by rw [slope_mul, hk, hl, zpow_add₀ two_ne_zero]⟩
  inv_mem' := by
    rintro a ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h := slope_mul a⁻¹ a
    rw [inv_mul_cancel, slope_one, hk] at h
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left h.symm

theorem mem_dyadic {σ : affine} : σ ∈ dyadic ↔ ∃ k : ℤ, slope σ = 2 ^ k := Iff.rfl

instance : IsICC dyadic :=
  isICC_of_mem dyadic fun σ h => mem_dyadic.2 <| by
    rcases h with h | ⟨n, h⟩
    · exact ⟨0, by simpa using h⟩
    · exact ⟨n, by simpa using h⟩

instance : Nontrivial dyadic :=
  ⟨⟨mk 1 1 one_ne_zero, ⟨0, by simp⟩⟩, 1, fun h => by
    simpa using congrArg (fun σ : dyadic => σ.1.1 0) h⟩

theorem infinite_quotient_dyadic : Infinite (affine ⧸ dyadic) := by
  refine Infinite.of_injective
    (fun p : Nat.Primes => ((mk p 0 (by exact_mod_cast p.2.ne_zero) : affine) : affine ⧸ dyadic)) ?_
  intro p q h
  obtain ⟨k, hk⟩ := mem_dyadic.1 (QuotientGroup.eq.1 h)
  have h1 := slope_mul (mk (p : ℕ) 0 (by exact_mod_cast p.2.ne_zero))⁻¹
    (mk (p : ℕ) 0 (by exact_mod_cast p.2.ne_zero))
  rw [inv_mul_cancel, slope_one, slope_mk] at h1
  rw [slope_mul, slope_mk] at hk
  have hq : (q : ℚ) = 2 ^ k * p := by
    rw [← hk]
    linear_combination (-(q : ℚ)) * h1.symm
  refine Subtype.ext ?_
  have hp2 := p.2.two_le
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n + 1 : ℕ) := ⟨(-k).toNat - 1, by omega⟩
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, eq_div_iff (by positivity)] at hq
    have hn : (p : ℕ) = (q : ℕ) * 2 ^ (n + 1) := by exact_mod_cast hq.symm
    rcases (Nat.prime_mul_iff.1 (hn ▸ p.2 : ((q : ℕ) * 2 ^ (n + 1)).Prime)) with h | h
    · exact absurd h.2 (by simp)
    · exact absurd h.2 q.2.one_lt.ne'
  · have : (q : ℕ) = (p : ℕ) := by exact_mod_cast (by simpa using hq : (q : ℚ) = p)
    exact this.symm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n + 1 : ℕ) := ⟨k.toNat - 1, by omega⟩
    rw [zpow_natCast] at hq
    have hn : (q : ℕ) = 2 ^ (n + 1) * (p : ℕ) := by exact_mod_cast hq
    rcases (Nat.prime_mul_iff.1 (hn ▸ q.2 : (2 ^ (n + 1) * (p : ℕ)).Prime)) with h | h
    · exact absurd h.2 p.2.one_lt.ne'
    · exact absurd h.2 (by simp)

end Canon.AffineGroup
