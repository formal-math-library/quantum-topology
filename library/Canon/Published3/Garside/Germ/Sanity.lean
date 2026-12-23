import Canon.Published3.Garside.GarsideMonoid
import Canon.Published3.Garside.Germ
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Garside germs

The divisors of a Garside element of a Garside monoid form a Garside germ, and there the Garside map
is the conjugation by the element.  The opposite of a Garside germ is a Garside germ.  Greatest
common divisors and least common multiples are determined by their properties.  The dual germs of
the dihedral groups give explicit values.
-/

namespace Published3.Germ

section Basic

variable {S : Type*} {G : Germ S} {Δ : S}

theorem mul_rightComplement (hc : G.IsCancellative) (hb : G.IsBounded Δ) (a : S) :
    G.mul a (rightComplement hc hb a) = some Δ :=
  (hc.existsUnique_mul_eq (hb.leftDvd a)).choose_spec.1

theorem leftComplement_mul (hc : G.IsCancellative) (hb : G.IsBounded Δ) (a : S) :
    G.mul (leftComplement hc hb a) a = some Δ :=
  mul_rightComplement hc.opposite hb.opposite a

theorem leftDvd_refl (a : S) : G.LeftDvd a a := ⟨_, G.mul_one a⟩

theorem leftDvd_trans {a b c : S} : G.LeftDvd a b → G.LeftDvd b c → G.LeftDvd a c := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have h := G.mul_assoc a x y
  rw [hx, Option.bind_some, hy] at h
  obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.mp h.symm
  exact ⟨z, hz⟩

theorem IsGarside.leftDvd_antisymm (h : G.IsGarside Δ) {a b : S} (hab : G.LeftDvd a b)
    (hba : G.LeftDvd b a) : a = b := by
  obtain ⟨ν, h0, hν⟩ := h.exists_norm
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hba
  have h1 := hν a x b hx
  have h2 := hν b y a hy
  rw [h0 x (by omega), G.mul_one] at hx
  exact Option.some.inj hx

/-- The greatest common left divisor is determined by its property. -/
theorem IsGarside.gcd_eq_iff (h : G.IsGarside Δ) {a b d : S} :
    h.gcd a b = d ↔ G.LeftDvd d a ∧ G.LeftDvd d b ∧
      ∀ c, G.LeftDvd c a → G.LeftDvd c b → G.LeftDvd c d := by
  have hs := (h.exists_gcd a b).choose_spec
  refine ⟨fun hd => hd ▸ hs, fun hd => h.leftDvd_antisymm ?_ ?_⟩
  · exact hd.2.2 _ hs.1 hs.2.1
  · exact hs.2.2 _ hd.1 hd.2.1

/-- The least common right multiple is determined by its property. -/
theorem IsGarside.lcm_eq_iff (h : G.IsGarside Δ) {a b m : S} :
    h.lcm a b = m ↔ G.LeftDvd a m ∧ G.LeftDvd b m ∧
      ∀ c, G.LeftDvd a c → G.LeftDvd b c → G.LeftDvd m c := by
  have hs := (h.exists_lcm a b).choose_spec
  refine ⟨fun hm => hm ▸ hs, fun hm => h.leftDvd_antisymm ?_ ?_⟩
  · exact hs.2.2 _ hm.1 hm.2.1
  · exact hm.2.2 _ hs.1 hs.2.1

/-- The opposite of a Garside germ is a Garside germ. -/
theorem IsGarside.opposite (h : G.IsGarside Δ) : G.opposite.IsGarside Δ := by
  have hc := h.toIsCancellative
  have hb := h.toIsBounded
  refine ⟨hc.opposite, hb.opposite, ?_, fun a b => ?_⟩
  · obtain ⟨ν, h0, hν⟩ := h.exists_norm
    exact ⟨ν, h0, fun a b c habc => add_comm (ν b) (ν a) ▸ hν b a c habc⟩
  -- the greatest common right divisor is complementary to the least common multiple of complements
  have hassoc : ∀ {x y z u v w}, G.mul x y = some u → G.mul u z = some w → G.mul y z = some v →
      G.mul x v = some w := fun {x y z u v w} h1 h2 h3 => by
    have := G.mul_assoc x y z
    rwa [h1, h3, Option.bind_some, Option.bind_some, h2, eq_comm] at this
  have hassoc' : ∀ {x y z u w}, G.mul x y = some u → G.mul u z = some w →
      ∃ v, G.mul y z = some v := fun {x y z u w} h1 h2 => by
    have := G.mul_assoc x y z
    rw [h1, Option.bind_some, h2, eq_comm] at this
    exact (Option.bind_eq_some_iff.mp this).imp fun _ h => h.1
  have hassoc'' : ∀ {x y z v w}, G.mul y z = some v → G.mul x v = some w →
      ∃ u, G.mul x y = some u ∧ G.mul u z = some w := fun {x y z v w} h1 h2 => by
    have := G.mul_assoc x y z
    rw [h1, Option.bind_some, h2] at this
    exact Option.bind_eq_some_iff.mp this
  have hl := leftComplement_mul hc hb
  have hspec := h.lcm_eq_iff.mp (rfl : h.lcm (leftComplement hc hb a) (leftComplement hc hb b) = _)
  have hd := mul_rightComplement hc hb (h.lcm (leftComplement hc hb a) (leftComplement hc hb b))
  have hdvd : ∀ x, G.LeftDvd (leftComplement hc hb x)
      (h.lcm (leftComplement hc hb a) (leftComplement hc hb b)) →
        G.opposite.LeftDvd (rightComplement hc hb (h.lcm (leftComplement hc hb a)
          (leftComplement hc hb b))) x := by
    rintro x ⟨y, hy⟩
    obtain ⟨v, hv⟩ := hassoc' hy hd
    exact ⟨y, hv.trans (congrArg some (hc.left (hassoc hy hd hv) (hl x)))⟩
  refine ⟨_, hdvd a hspec.1, hdvd b hspec.2.1, fun x ⟨y, hy⟩ ⟨z, hz⟩ => ?_⟩
  have hx : ∀ {w c}, G.mul w x = some c →
      G.LeftDvd (leftComplement hc hb c) (leftComplement hc hb x) := fun {w c} hw => by
    obtain ⟨u, hu, hu'⟩ := hassoc'' hw (hl c)
    exact ⟨w, hu.trans (congrArg some (hc.right hu' (hl x)))⟩
  obtain ⟨w, hw⟩ := hspec.2.2 _ (hx hy) (hx hz)
  obtain ⟨v, hv⟩ := hassoc' hw (hl x)
  exact ⟨w, hv.trans (congrArg some (hc.left (hassoc hw (hl x) hv) hd))⟩

/-- A group, with all its products, is a cancellative germ. -/
theorem isCancellative_of_group {W : Type*} [Group W] {G : Germ W}
    (h : ∀ a b, G.mul a b = some (a * b)) : G.IsCancellative where
  left {a b b' c} h1 h2 := by
    rw [h] at h1 h2
    exact mul_left_cancel (Option.some.inj (h1.trans h2.symm))
  right {a a' b c} h1 h2 := by
    rw [h] at h1 h2
    exact mul_right_cancel (Option.some.inj (h1.trans h2.symm))

/-- A group, with all its products, is bounded by each of its elements. -/
theorem isBounded_of_group {W : Type*} [Group W] {G : Germ W}
    (h : ∀ a b, G.mul a b = some (a * b)) (Δ : W) : G.IsBounded Δ where
  leftDvd a := ⟨a⁻¹ * Δ, (h _ _).trans (congrArg some (mul_inv_cancel_left a Δ))⟩
  rightDvd a := ⟨Δ * a⁻¹, (h _ _).trans (congrArg some (inv_mul_cancel_right Δ a))⟩

/-- The right complement of `a` is the only element `b` with `a b = Δ`. -/
theorem rightComplement_eq_iff (hc : G.IsCancellative) (hb : G.IsBounded Δ) {a b : S} :
    rightComplement hc hb a = b ↔ G.mul a b = some Δ :=
  ⟨fun h => h ▸ mul_rightComplement hc hb a, hc.left (mul_rightComplement hc hb a)⟩

/-- In a group the Garside map is the conjugation by `Δ`. -/
theorem garsideMap_of_group {W : Type*} [Group W] {G : Germ W}
    (h : ∀ a b, G.mul a b = some (a * b)) (Δ a : W) :
    garsideMap (isCancellative_of_group h) (isBounded_of_group h Δ) a = Δ⁻¹ * a * Δ := by
  have hr (x : W) : rightComplement (isCancellative_of_group h) (isBounded_of_group h Δ) x =
      x⁻¹ * Δ :=
    (rightComplement_eq_iff _ _).2 ((h _ _).trans (congrArg some (mul_inv_cancel_left x Δ)))
  rw [garsideMap, hr, hr, mul_inv_rev, inv_inv]

end Basic

section Monoid

variable {M : Type*} [Monoid M] {Δ : M}

theorem dvd_of_mul_dvd (hΔ : IsGarsideElement Δ) {a b : M} (h : a * b ∣ Δ) : b ∣ Δ := by
  obtain ⟨c, hc⟩ := (hΔ.dvd_iff _).mp h
  exact (hΔ.dvd_iff b).mpr ⟨c * a, by rw [hc, mul_assoc]⟩

open Classical in
/-- The germ of the divisors of a Garside element. -/
noncomputable def ofGarsideElement (hΔ : IsGarsideElement Δ) : Germ {a : M // a ∣ Δ} where
  one := ⟨1, one_dvd Δ⟩
  mul a b := if h : (a * b : M) ∣ Δ then some ⟨a * b, h⟩ else none
  one_mul a := by simp [a.2]
  mul_one a := by simp [a.2]
  mul_assoc a b c := by
    by_cases h : (a * b * c : M) ∣ Δ
    · have h1 : (a * b : M) ∣ Δ := dvd_of_mul_right_dvd h
      have h2 : (b * c : M) ∣ Δ := dvd_of_mul_dvd hΔ (mul_assoc (a : M) b c ▸ h)
      have h3 : (a * (b * c) : M) ∣ Δ := mul_assoc (a : M) b c ▸ h
      simp only [h1, h2, dite_true, Option.bind_some, h3, mul_assoc]
    · have h3 : ¬ (a * (b * c) : M) ∣ Δ := mul_assoc (a : M) b c ▸ h
      refine Eq.trans (b := none) ?_ (Eq.symm ?_)
      · refine Option.bind_eq_none_iff.mpr fun d hd => ?_
        split_ifs at hd with h1
        cases hd
        exact dif_neg h
      · refine Option.bind_eq_none_iff.mpr fun d hd => ?_
        split_ifs at hd with h1
        cases hd
        exact dif_neg h3

variable (hΔ : IsGarsideElement Δ)

theorem ofGarsideElement_mul_eq {a b c : {a : M // a ∣ Δ}} :
    (ofGarsideElement hΔ).mul a b = some c ↔ (a * b : M) = c := by
  classical
  change (if h : (a * b : M) ∣ Δ then some (⟨a * b, h⟩ : {a : M // a ∣ Δ}) else none) = _ ↔ _
  split_ifs with h
  · simp [Subtype.ext_iff]
  · exact iff_of_false (by simp) fun hc => h (hc ▸ c.2)

theorem ofGarsideElement_leftDvd {a b : {a : M // a ∣ Δ}} :
    (ofGarsideElement hΔ).LeftDvd a b ↔ (a : M) ∣ b := by
  refine ⟨fun ⟨c, hc⟩ => ⟨c, ((ofGarsideElement_mul_eq hΔ).mp hc).symm⟩, fun ⟨c, hc⟩ => ?_⟩
  exact ⟨⟨c, dvd_of_mul_dvd hΔ (hc ▸ b.2)⟩, (ofGarsideElement_mul_eq hΔ).mpr hc.symm⟩

/-- The divisors of a Garside element of a Garside monoid form a Garside germ. -/
theorem isGarside_ofGarsideElement (hM : IsGarsideMonoid M) :
    (ofGarsideElement hΔ).IsGarside ⟨Δ, dvd_rfl⟩ where
  left {a b b' c} h h' := by
    rw [ofGarsideElement_mul_eq] at h h'
    exact Subtype.ext (hM.cancel a b b' 1 (by simp [h, h']))
  right {a a' b c} h h' := by
    rw [ofGarsideElement_mul_eq] at h h'
    exact Subtype.ext (hM.cancel 1 a a' b (by simp [h, h']))
  leftDvd a := (ofGarsideElement_leftDvd hΔ).mpr a.2
  rightDvd a := by
    obtain ⟨b, hb⟩ := (hΔ.dvd_iff a).mp a.2
    exact ⟨⟨b, a, hb⟩, (ofGarsideElement_mul_eq hΔ).mpr hb.symm⟩
  exists_norm := by
    obtain ⟨ν, h0, hν⟩ := hM.atomic
    refine ⟨fun a => ν a, fun a ha => Subtype.ext ((h0 a).mp ha), fun a b c h => ?_⟩
    rw [ofGarsideElement_mul_eq] at h
    exact (hν a b).trans_eq (congrArg ν h)
  exists_gcd a b := by
    obtain ⟨L, hL⟩ := hM.left_lattice
    have ha : (a : M) ⊓ b ∣ a := (hL _ _).mp inf_le_left
    refine ⟨⟨(a : M) ⊓ b, ha.trans a.2⟩, ?_, ?_, fun c hca hcb => ?_⟩
    · exact (ofGarsideElement_leftDvd hΔ).mpr ha
    · exact (ofGarsideElement_leftDvd hΔ).mpr ((hL _ _).mp inf_le_right)
    · rw [ofGarsideElement_leftDvd] at hca hcb ⊢
      exact (hL _ _).mp (le_inf ((hL _ _).mpr hca) ((hL _ _).mpr hcb))

/-- The Garside map is the conjugation by the Garside element. -/
theorem mul_garsideMap (hM : IsGarsideMonoid M) (a : {a : M // a ∣ Δ}) :
    (a * Δ : M) = Δ * garsideMap (isGarside_ofGarsideElement hΔ hM).toIsCancellative
      (isGarside_ofGarsideElement hΔ hM).toIsBounded a := by
  have h := isGarside_ofGarsideElement hΔ hM
  have h1 := (ofGarsideElement_mul_eq hΔ).mp
    (mul_rightComplement h.toIsCancellative h.toIsBounded a)
  have h2 := (ofGarsideElement_mul_eq hΔ).mp (mul_rightComplement h.toIsCancellative h.toIsBounded
    (rightComplement h.toIsCancellative h.toIsBounded a))
  exact (congrArg ((a : M) * ·) h2.symm).trans ((mul_assoc _ _ _).symm.trans (congrArg (· * _) h1))

end Monoid

section Dihedral

/-- The elements `1`, `Δ` and `xᵢ`, for `i` modulo `n`. -/
inductive DualSimple (n : ℕ)
  | unit
  | atom (i : ZMod n)
  | top

open DualSimple

variable (n : ℕ)

/-- The germ with the products `xᵢ xᵢ₊₁ = Δ`: the dual germ of a dihedral group, for `n = 3` that of
the braids with three strands. -/
def dihedral : Germ (DualSimple n) where
  one := unit
  mul
    | unit, b => some b
    | a, unit => some a
    | atom i, atom j => if j = i + 1 then some top else none
    | _, _ => none
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp <;> split_ifs <;> simp

variable {n} in
theorem dihedral_leftDvd {a b : DualSimple n} :
    (dihedral n).LeftDvd a b ↔ a = unit ∨ b = top ∨ a = b := by
  constructor
  · rintro ⟨c, h⟩
    cases a <;> cases b <;> cases c <;> simp_all [dihedral]
  · rintro (rfl | rfl | rfl)
    · exact ⟨b, rfl⟩
    · cases a
      exacts [⟨top, rfl⟩, ⟨atom _, if_pos rfl⟩, ⟨unit, rfl⟩]
    · exact leftDvd_refl a

theorem isGarside_dihedral : (dihedral n).IsGarside top where
  left {a b b' c} h h' := by
    cases a <;> cases b <;> cases b' <;> cases c <;> simp_all [dihedral]
  right {a a' b c} h h' := by
    cases a <;> cases a' <;> cases b <;> cases c <;> simp_all [dihedral]
  leftDvd a := dihedral_leftDvd.mpr (.inr (.inl rfl))
  rightDvd := by
    rintro (_ | i | _)
    exacts [⟨top, rfl⟩, ⟨atom (i - 1), if_pos (sub_add_cancel i 1).symm⟩, ⟨unit, rfl⟩]
  exists_norm := by
    refine ⟨fun | unit => 0 | atom _ => 1 | top => 2, fun a => ?_, fun a b c h => ?_⟩
    · cases a <;> simp [dihedral]
    · cases a <;> cases b <;> cases c <;> simp_all [dihedral]
  exists_gcd a b := by
    simp only [dihedral_leftDvd]
    by_cases h : a = top ∨ a = b
    · exact ⟨b, by aesop⟩
    by_cases h' : b = top
    · exact ⟨a, by aesop⟩
    · exact ⟨unit, by aesop⟩

/-- The right complement of `xᵢ` is `xᵢ₊₁`. -/
theorem rightComplement_dihedral (i : ZMod n) :
    rightComplement (isGarside_dihedral n).toIsCancellative (isGarside_dihedral n).toIsBounded
      (atom i) = atom (i + 1) :=
  (isGarside_dihedral n).left (mul_rightComplement _ _ (atom i)) (if_pos rfl)

/-- The left complement of `xᵢ` is `xᵢ₋₁`. -/
theorem leftComplement_dihedral (i : ZMod n) :
    leftComplement (isGarside_dihedral n).toIsCancellative (isGarside_dihedral n).toIsBounded
      (atom i) = atom (i - 1) :=
  (isGarside_dihedral n).right (leftComplement_mul _ _ (atom i)) (if_pos (sub_add_cancel i 1).symm)

/-- The Garside map sends `xᵢ` to `xᵢ₊₂`. -/
theorem garsideMap_dihedral (i : ZMod n) :
    garsideMap (isGarside_dihedral n).toIsCancellative (isGarside_dihedral n).toIsBounded
      (atom i) = atom (i + 2) := by
  rw [garsideMap, rightComplement_dihedral, rightComplement_dihedral, add_assoc, one_add_one_eq_two]

/-- Two different atoms have the greatest common divisor `1` and the least common multiple `Δ`. -/
theorem gcd_lcm_dihedral {i j : ZMod n} (hij : i ≠ j) :
    (isGarside_dihedral n).gcd (atom i) (atom j) = unit ∧
      (isGarside_dihedral n).lcm (atom i) (atom j) = top := by
  rw [IsGarside.gcd_eq_iff, IsGarside.lcm_eq_iff]
  simp only [dihedral_leftDvd]
  aesop

/-- If no product of elements other than the unit is defined, the germ is bounded by no element. -/
theorem not_isBounded_discrete (G : Germ (Fin 3)) (h1 : G.one = 0)
    (h : ∀ a b, a ≠ 0 → b ≠ 0 → G.mul a b = none) (Δ : Fin 3) : ¬G.IsBounded Δ := by
  intro hb
  obtain ⟨a, ha, haΔ⟩ := (by decide : ∀ d : Fin 3, ∃ a : Fin 3, a ≠ 0 ∧ a ≠ d) Δ
  obtain ⟨b, hab⟩ := hb.leftDvd a
  by_cases hb0 : b = 0
  · rw [hb0, ← h1, G.mul_one] at hab
    exact haΔ (Option.some.inj hab)
  · exact Option.some_ne_none Δ (hab.symm.trans (h a b ha hb0))

end Dihedral

end Published3.Germ
