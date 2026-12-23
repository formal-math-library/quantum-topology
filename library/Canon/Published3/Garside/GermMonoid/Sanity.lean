/-
Tests for the monoid of a germ.
-/
import Canon.Lemmas.Links3.Garside.GarsideGerm
import Canon.Published3.Garside.GermMonoid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the monoid of a germ

* A function respects the products of the germ exactly when it respects the defining relations. The
  homomorphisms from the monoid are the functions that respect them.
* The divisors of a Garside element form a germ, whose monoid is the given Garside monoid. A finite
  germ is a Garside germ exactly when it arises in this way from its monoid. A monoid with all its
  products is a germ, whose monoid is the given one.
* The germ `{1, a}` with no product `a a` gives the natural numbers.
* The map to the group of the germ has the positive elements as image.
* Reading words backwards is an anti-isomorphism; reading backwards again gives the word back.
-/

namespace Published3.Germ.EnvelopingMonoid

variable {S M : Type*} {G : Germ S} [Monoid M]

/-- Property. A function on the germ respects the defining relations exactly when it respects the
unit and the products. -/
theorem isRelation_iff (f : S → M) :
    (∀ u v, G.IsRelation u v → FreeMonoid.lift f u = FreeMonoid.lift f v) ↔
      f G.one = 1 ∧ ∀ a b c, G.mul a b = some c → f a * f b = f c := by
  refine ⟨fun h => ⟨by simpa using h _ _ .one, fun a b c hc => by simpa using h _ _ (.mul hc)⟩, ?_⟩
  rintro ⟨h1, h⟩ _ _ (_ | hc)
  · simpa using h1
  · simpa using h _ _ _ hc

/-- Property. The homomorphism of a function has the values of the function on the germ. -/
theorem lift_of (f : S → M) (h : f G.one = 1) (hf : ∀ a b c, G.mul a b = some c → f a * f b = f c)
    (a : S) : lift G f h hf (of G a) = f a :=
  PresentedMonoid.lift_of ..

/-- Every element of the monoid other than `1` begins with an element of the germ other than the
unit. -/
theorem eq_one_or_exists_eq_mul (x : G.EnvelopingMonoid) :
    x = 1 ∨ ∃ a y, a ≠ G.one ∧ x = of G a * y := by
  have hx : x ∈ Submonoid.closure (Set.range (of G)) := closure_range_of.ge (Submonoid.mem_top x)
  induction hx using Submonoid.closure_induction_left with
  | one => exact .inl rfl
  | mul_left _ ha y _ ih =>
    obtain ⟨a, rfl⟩ := ha
    by_cases h : a = G.one
    · simpa [h, of_one] using ih
    · exact .inr ⟨a, y, h, rfl⟩

/-- Example. The divisors of a Garside element form a germ, and its monoid is the given Garside
monoid. -/
theorem exists_mulEquiv_garsideMonoid (hM : IsGarsideMonoid M) {Δ : M} (hΔ : IsGarsideElement Δ)
    {G : Germ {a : M // a ∣ Δ}} (hG : ∀ a b c, G.mul a b = some c ↔ (a * b : M) = c) :
    ∃ e : G.EnvelopingMonoid ≃* M, ∀ a, e (of G a) = a := by
  have h1 : (G.one : M) = 1 := by
    simpa using (hG G.one ⟨1, one_dvd Δ⟩ ⟨1, one_dvd Δ⟩).1 (G.one_mul _)
  let φ : G.EnvelopingMonoid →* M := lift G (fun a => (a : M)) h1 fun a b c => (hG a b c).1
  have hφ : ∀ a, φ (of G a) = a := lift_of _ _ _
  have hs : Function.Surjective φ := by
    rw [← MonoidHom.mrange_eq_top, ← top_le_iff, ← hΔ.closure_divisors, Submonoid.closure_le]
    exact fun a ha => ⟨of G ⟨a, ha⟩, hφ _⟩
  obtain ⟨ν, h0, hν⟩ := hM.atomic
  obtain ⟨L, hL⟩ := hM.left_lattice
  have hd : ∀ {a b : M}, a * b ∣ Δ → b ∣ Δ := fun {a b} h => by
    obtain ⟨c, hc⟩ := (hΔ.dvd_iff _).1 h
    exact (hΔ.dvd_iff b).2 ⟨c * a, by rw [hc, mul_assoc]⟩
  have key : ∀ n, ∀ x y, ν (φ x) < n → φ x = φ y → x = y := by
    intro n
    induction n with
    | zero => exact fun x y h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      have hone : ∀ x, φ x = 1 → x = 1 := fun x hx => by
        obtain rfl | ⟨a, y, ha, rfl⟩ := eq_one_or_exists_eq_mul x
        · rfl
        · have h := hν (φ (of G a)) (φ y)
          rw [← map_mul, hx, (h0 1).2 rfl] at h
          refine absurd (Subtype.ext ?_) ha
          rw [h1, ← hφ a]
          exact (h0 _).1 (by omega)
      intro x y hn hxy
      obtain rfl | ⟨a, x, ha, rfl⟩ := eq_one_or_exists_eq_mul x
      · exact (hone y (by rw [← hxy, map_one])).symm
      obtain rfl | ⟨b, y, hb, rfl⟩ := eq_one_or_exists_eq_mul y
      · exact hone _ (by rw [hxy, map_one])
      rw [map_mul, map_mul, hφ, hφ] at hxy
      rw [map_mul, hφ] at hn
      obtain ⟨a', ha'⟩ := (hL (a : M) (a ⊔ b)).1 le_sup_left
      obtain ⟨b', hb'⟩ := (hL (b : M) (a ⊔ b)).1 le_sup_right
      have hm : (a ⊔ b : M) ∣ Δ := (hL _ _).1 (sup_le ((hL _ _).2 a.2) ((hL _ _).2 b.2))
      obtain ⟨z, hz⟩ := (hL (a ⊔ b : M) (a * φ x)).1
        (sup_le ((hL _ _).2 ⟨_, rfl⟩) ((hL _ _).2 ⟨_, hxy⟩))
      obtain ⟨z, rfl⟩ := hs z
      have hda : a' ∣ Δ := hd (ha' ▸ hm)
      have hdb : b' ∣ Δ := hd (hb' ▸ hm)
      have hxa : φ x = φ (of G ⟨a', hda⟩ * z) := by
        rw [map_mul, hφ]
        exact hM.cancel a _ _ 1 (by rw [hz, ha', mul_assoc (a : M)])
      have hyb : φ y = φ (of G ⟨b', hdb⟩ * z) := by
        rw [map_mul, hφ]
        exact hM.cancel b _ _ 1 (by rw [← hxy, hz, hb', mul_assoc (b : M)])
      have hνa := hν a (φ x)
      have hνb := hν b (φ y)
      have ha0 : ν a ≠ 0 := fun h => ha (Subtype.ext (by rw [(h0 _).1 h, h1]))
      have hb0 : ν b ≠ 0 := fun h => hb (Subtype.ext (by rw [(h0 _).1 h, h1]))
      rw [← hxy] at hνb
      rw [ih _ _ (by omega) hxa, ih _ _ (by omega) hyb, ← mul_assoc, ← mul_assoc,
        of_mul_of ((hG a ⟨a', hda⟩ ⟨_, hm⟩).2 ha'.symm),
        of_mul_of ((hG b ⟨b', hdb⟩ ⟨_, hm⟩).2 hb'.symm)]
  exact ⟨MulEquiv.ofBijective φ ⟨fun x y => key _ x y (Nat.lt_succ_self _), hs⟩, hφ⟩

/-- Property. A finite germ is a Garside germ bounded by `Δ` exactly when its monoid is a Garside
monoid in which `Δ` is a Garside element, and the germ consists of the divisors of `Δ`, with the
products that lie among them. -/
theorem isGarside_iff_isGarsideMonoid [Finite S] {Δ : S} : G.IsGarside Δ ↔
    IsGarsideMonoid G.EnvelopingMonoid ∧ IsGarsideElement (of G Δ) ∧ Function.Injective (of G) ∧
      (∀ m, m ∣ of G Δ ↔ m ∈ Set.range (of G)) ∧
        ∀ a b c, of G a * of G b = of G c ↔ G.mul a b = some c :=
  ⟨fun h => ⟨h.isGarsideMonoid, h.isGarsideElement, h.of_injective, fun _ => h.dvd_of_iff,
    fun _ _ _ => h.mul_of_eq_of_iff⟩, fun h => isGarside_iff.2 ⟨_, _, of G, h⟩⟩

/-- Example. A monoid with all its products is a germ, and its monoid is the given one. -/
theorem exists_mulEquiv_of_mul_eq {G : Germ M} (h : ∀ a b, G.mul a b = some (a * b)) :
    ∃ e : G.EnvelopingMonoid ≃* M, ∀ a, e (of G a) = a := by
  have h1 : G.one = 1 := by
    simpa using Option.some.inj ((h G.one 1).symm.trans (G.one_mul 1))
  let φ : G.EnvelopingMonoid →* M := lift G id h1 fun a b c hc =>
    Option.some.inj ((h a b).symm.trans hc)
  let ψ : M →* G.EnvelopingMonoid :=
    { toFun := of G
      map_one' := h1 ▸ of_one
      map_mul' := fun a b => (of_mul_of (h a b)).symm }
  exact ⟨φ.toMulEquiv ψ (hom_ext fun _ => rfl) (MonoidHom.ext fun _ => rfl), fun _ => rfl⟩

/-- Example. If `a a` is not defined in the germ `{1, a}`, its monoid is that of the natural
numbers. -/
theorem exists_mulEquiv_nat {G : Germ (Fin 2)} (h : G.one = 0) (h' : G.mul 1 1 = none) :
    ∃ e : G.EnvelopingMonoid ≃* Multiplicative ℕ, e (of G 1) = Multiplicative.ofAdd 1 := by
  have h0 : of G 0 = 1 := h ▸ of_one
  let φ := lift G ![1, Multiplicative.ofAdd (1 : ℕ)] (by rw [h]; rfl) fun a b c hc => by
    have h1 := G.one_mul b
    have h2 := G.mul_one a
    rw [h] at h1 h2
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · simp [← Option.some.inj (h1.symm.trans hc)]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp [← Option.some.inj (h2.symm.trans hc)]
    · simp [h'] at hc
  have hφ : φ (of G 1) = Multiplicative.ofAdd 1 := lift_of _ _ _ 1
  refine ⟨φ.toMulEquiv (powersHom _ (of G 1)) ?_ ?_, hφ⟩
  · refine hom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [h0, map_one, map_one]
    · simp [hφ]
  · ext
    simp [hφ]

/-- Property. The map to the group of the germ is the identity on the germ, and its image are the
positive elements. -/
theorem toGroup_of : (∀ a, toGroup G (of G a) = EnvelopingGroup.of G a) ∧
    MonoidHom.mrange (toGroup G) = EnvelopingGroup.positive G := by
  have h : ∀ a, toGroup G (of G a) = EnvelopingGroup.of G a := fun _ => rfl
  refine ⟨h, ?_⟩
  rw [MonoidHom.mrange_eq_map, ← closure_range_of, MonoidHom.map_mclosure, ← Set.range_comp]
  exact congrArg (fun f => Submonoid.closure (Set.range f)) (funext h)

open MulOpposite

/-- Property. Reading backwards reverses the order of the factors. -/
theorem toOpposite_of_mul_of (a b : S) : (toOpposite G (of G a * of G b)).unop =
    of G.opposite b * of G.opposite a :=
  rfl

/-- Property. Reading backwards twice changes nothing, so it is bijective. -/
theorem toOpposite_toOpposite (x : G.EnvelopingMonoid) :
    (toOpposite G.opposite (toOpposite G x).unop).unop = x := by
  have hx : x ∈ Submonoid.closure (Set.range (of G)) := closure_range_of.ge (Submonoid.mem_top x)
  induction hx using Submonoid.closure_induction with
  | mem _ ha =>
    obtain ⟨a, rfl⟩ := ha
    rfl
  | one => rfl
  | mul x y _ _ hx hy =>
    rw [map_mul, unop_mul, map_mul, unop_mul, hx, hy]
    rfl

end Published3.Germ.EnvelopingMonoid
