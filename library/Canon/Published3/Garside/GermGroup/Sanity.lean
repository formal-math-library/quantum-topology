/-
Tests for the group of a germ.
-/
import Canon.Lemmas.Braid.Band
import Canon.Published3.Garside.GarsideMonoid
import Canon.Published3.Garside.GermGroup
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the group of a germ

* A function respects the products of the germ exactly when it kills the relations. The products
  hold in the group, and the homomorphisms from the group are the functions that respect them.
* If the germ is bounded by `Δ`, a power of `Δ` makes any element of the group positive.
* A monoid with all its products is a germ; its group is the group of fractions of the monoid.
* The germ `{1, a}` with no product `a a` gives the infinite cyclic group, the germ of the band
  generators on three strands gives the braid group.
-/

namespace Published3.Germ.EnvelopingGroup

variable {S H : Type*} {G : Germ S} [Group H]

/-- Property. A function on the germ respects the products exactly when its extension to words is
trivial on the relations of the germ. -/
theorem lift_relators_iff (f : S → H) :
    (∀ r ∈ G.relators, FreeGroup.lift f r = 1) ↔ ∀ a b c, G.mul a b = some c → f a * f b = f c := by
  refine ⟨fun h a b c hc => ?_, ?_⟩
  · simpa [mul_inv_eq_one] using h _ ⟨a, b, c, hc, rfl⟩
  · rintro h _ ⟨a, b, c, hc, rfl⟩
    simp [h a b c hc]

/-- Property. The products of the germ hold in the group. -/
theorem of_mul_of {a b c : S} (h : G.mul a b = some c) : of G a * of G b = of G c :=
  mul_inv_eq_one.1 (PresentedGroup.one_of_mem (rels := G.relators)
    (⟨a, b, c, h, rfl⟩ : FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹ ∈ G.relators))

/-- Property. The identity of the germ is the identity of the group. -/
theorem of_one : of G G.one = 1 := mul_eq_left.1 (of_mul_of (G.one_mul G.one))

/-- Property. The homomorphism of a function has the values of the function on the germ. -/
theorem lift_of (f : S → H) (hf : ∀ a b c, G.mul a b = some c → f a * f b = f c) (a : S) :
    lift G f hf (of G a) = f a :=
  PresentedGroup.toGroup.of _

/-- Property. A homomorphism from the group of a germ is determined by its values on the germ. -/
theorem hom_ext {φ ψ : G.EnvelopingGroup →* H} (h : ∀ a, φ (of G a) = ψ (of G a)) : φ = ψ :=
  PresentedGroup.ext h

/-- Property. The positive elements generate the group. -/
theorem closure_positive : Subgroup.closure (positive G : Set G.EnvelopingGroup) = ⊤ :=
  top_unique ((PresentedGroup.closure_range_of G.relators).ge.trans
    (Subgroup.closure_mono Submonoid.subset_closure))

/-- Property. If the germ is bounded by `Δ`, then every element of the group becomes positive when
it is multiplied by a power of `Δ`. -/
theorem exists_pow_mul_mem_positive {Δ : S} (h : G.IsBounded Δ) (x : G.EnvelopingGroup) :
    ∃ k : ℕ, of G Δ ^ k * x ∈ positive G := by
  have hr : ∀ a, ∃ b, G.mul b a = some Δ := h.rightDvd
  have h0 : ∀ a, of G a ∈ positive G := fun a => Submonoid.subset_closure ⟨a, rfl⟩
  have h1 : ∀ p ∈ positive G, of G Δ * p * (of G Δ)⁻¹ ∈ positive G := fun p hp => by
    induction hp using Submonoid.closure_induction with
    | mem _ ha =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, hb⟩ := hr a
      obtain ⟨c, hc⟩ := hr b
      rw [← of_mul_of hc, mul_assoc (of G c), of_mul_of hb, of_mul_of hc,
        mul_inv_cancel_right]
      exact h0 c
    | one => simp
    | mul p q _ _ hp hq => simpa [mul_assoc] using mul_mem hp hq
  have h2 : ∀ (k : ℕ), ∀ p ∈ positive G, of G Δ ^ k * p * (of G Δ ^ k)⁻¹ ∈ positive G := by
    intro k p hp
    induction k with
    | zero => simpa
    | succ k ih => simpa [pow_succ', mul_assoc] using h1 _ ih
  have hx : x ∈ Subgroup.closure (Set.range (of G)) :=
    (PresentedGroup.closure_range_of G.relators).ge (Subgroup.mem_top x)
  induction hx using Subgroup.closure_induction'' with
  | mem _ ha =>
    obtain ⟨a, rfl⟩ := ha
    exact ⟨0, by simpa using h0 a⟩
  | inv_mem _ ha =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hr a
    refine ⟨1, ?_⟩
    rw [pow_one, ← of_mul_of hb, mul_inv_cancel_right]
    exact h0 b
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hx⟩ := hx
    obtain ⟨l, hy⟩ := hy
    refine ⟨l + k, ?_⟩
    simpa [pow_add, mul_assoc] using mul_mem (h2 l _ hx) hy

/-- Property. For a monoid with all its products the group is the group of fractions, and the
positive elements are the images of the elements of the monoid. -/
theorem exists_mulEquiv_groupOfFractions {M : Type*} [Monoid M] {G : Germ M}
    (h : ∀ a b, G.mul a b = some (a * b)) :
    (∃ e : G.EnvelopingGroup ≃* GroupOfFractions M, ∀ a, e (of G a) = GroupOfFractions.of M a) ∧
      (positive G : Set G.EnvelopingGroup) = Set.range (of G) := by
  have hm : ∀ a b, of G a * of G b = of G (a * b) := fun a b => of_mul_of (h a b)
  let φ := lift G (GroupOfFractions.of M) fun a b c hc => by
    rw [← map_mul, Option.some.inj ((h a b).symm.trans hc)]
  let ψ : GroupOfFractions M →* G.EnvelopingGroup := PresentedGroup.toGroup (f := of G) (by
    rintro _ ⟨a, b, rfl⟩
    simp [hm])
  have hφ : ∀ a, φ (of G a) = GroupOfFractions.of M a := lift_of _ _
  have hψ : ∀ a, ψ (GroupOfFractions.of M a) = of G a := fun a => PresentedGroup.toGroup.of _
  refine ⟨⟨φ.toMulEquiv ψ (hom_ext fun a => ?_) (PresentedGroup.ext fun a => ?_), hφ⟩,
    congrArg SetLike.coe (Submonoid.closure_eq
      (MonoidHom.mrange (MonoidHom.mk' (of G) fun a b => (hm a b).symm)))⟩
  · exact (congrArg ψ (hφ a)).trans (hψ a)
  · exact (congrArg φ (hψ a)).trans (hφ a)

/-- Example. If `a a` is not defined in the germ `{1, a}`, its group is infinite cyclic, and the
positive elements are the powers of `a` with exponents in `ℕ`. -/
theorem exists_mulEquiv_int {G : Germ (Fin 2)} (h : G.one = 0) (h' : G.mul 1 1 = none) :
    (∃ e : G.EnvelopingGroup ≃* Multiplicative ℤ, e (of G 1) = Multiplicative.ofAdd 1) ∧
      positive G = Submonoid.powers (of G 1) := by
  have h0 : of G 0 = 1 := h ▸ of_one
  let φ := lift G ![1, Multiplicative.ofAdd (1 : ℤ)] fun a b c hc => by
    have h1 := G.one_mul b
    have h2 := G.mul_one a
    rw [h] at h1 h2
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · simp [← Option.some.inj (h1.symm.trans hc)]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp [← Option.some.inj (h2.symm.trans hc)]
    · simp [h'] at hc
  have hφ : φ (of G 1) = Multiplicative.ofAdd 1 := lift_of _ _ 1
  refine ⟨⟨φ.toMulEquiv (zpowersHom _ (of G 1)) ?_ ?_, hφ⟩, ?_⟩
  · refine hom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [h0, map_one, map_one]
    · simp [hφ]
  · ext
    simp [hφ]
  · refine le_antisymm (Submonoid.closure_le.2 ?_)
      (Submonoid.powers_le.2 (Submonoid.subset_closure ⟨1, rfl⟩))
    rintro _ ⟨a, rfl⟩
    fin_cases a
    · exact ⟨0, by simp [h0]⟩
    · exact Submonoid.mem_powers _

/-- Example. The germ of the band generators on three strands gives the braid group. -/
theorem exists_mulEquiv_braidGroup :
    ∃ G : Germ (Fin 5), (∀ a b, G.mul a b = if a = 0 then some b else if b = 0 then some a else
        if (a, b) ∈ [(1, 2), (2, 3), (3, 1)] then some 4 else none) ∧
      ∃ e : G.EnvelopingGroup ≃* Braid.BraidGroup 3, e (of G 1) = Braid.band 2 1 ∧
        e (of G 2) = Braid.band 1 0 ∧ e (of G 3) = Braid.band 2 0 ∧
        e (of G 4) = Braid.dualGarside 3 ∧
        (positive G).map e.toMonoidHom = Braid.bandSubmonoid 3 := by
  let G : Germ (Fin 5) :=
    { one := 0
      mul := fun a b => if a = 0 then some b else if b = 0 then some a else
        if (a, b) ∈ [(1, 2), (2, 3), (3, 1)] then some 4 else none
      one_mul := by decide
      mul_one := by decide
      mul_assoc := by decide +kernel }
  have h12 : of G 1 * of G 2 = of G 4 := of_mul_of rfl
  have h23 : of G 2 * of G 3 = of G 4 := of_mul_of rfl
  have h31 : of G 3 * of G 1 = of G 4 := of_mul_of rfl
  have e1 : Braid.band (2 : Fin 3) 1 = Braid.BraidGroup.σ 1 := Braid.band_succ 1
  have e0 : Braid.band (1 : Fin 3) 0 = Braid.BraidGroup.σ 0 := Braid.band_succ 0
  have hδ : Braid.band 2 1 * Braid.band 1 0 = Braid.dualGarside 3 := by
    rw [e1, e0]
    rfl
  have h1 : Braid.band (2 : Fin 3) 1 * Braid.band 1 0 = Braid.band 2 0 * Braid.band 2 1 :=
    Braid.band_mul_band (by decide) (by decide)
  have h2 : Braid.band (2 : Fin 3) 0 * Braid.band 2 1 = Braid.band 1 0 * Braid.band 2 0 :=
    Braid.band_mul_band' (by decide) (by decide)
  have hb : of G 2 * of G 1 * of G 2 = of G 1 * of G 2 * of G 1 := by
    rw [mul_assoc, h12, ← h31, ← mul_assoc, h23, h31]
  have key : ∀ a b c : Fin 5, G.mul a b = some c → (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨
      (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 3 ∧ c = 4) ∨ (a = 3 ∧ b = 1 ∧ c = 4) := by
    decide
  let φ := lift G ![1, Braid.band 2 1, Braid.band 1 0, Braid.band 2 0, Braid.dualGarside 3]
    fun a b c h => by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :=
        key a b c h
      · exact one_mul _
      · exact mul_one _
      · exact hδ
      · exact (h1.trans h2).symm.trans hδ
      · exact h1.symm.trans hδ
  have hφ : ∀ a, φ (of G a) =
      ![1, Braid.band 2 1, Braid.band 1 0, Braid.band 2 0, Braid.dualGarside 3] a := lift_of _ _
  let ψ : Braid.BraidGroup 3 →* G.EnvelopingGroup := Braid.BraidGroup.lift ![of G 2, of G 1]
    (fun i j h => by omega) fun i j h => by
      have hi : i.val = 0 := by omega
      have hj : j.val = 1 := by omega
      rw [show i = 0 from Fin.ext hi, show j = 1 from Fin.ext hj]
      exact hb
  have hψ1 : ψ (Braid.band 2 1) = of G 1 := (congrArg ψ e1).trans (Braid.BraidGroup.lift_σ _ _ _ 1)
  have hψ2 : ψ (Braid.band 1 0) = of G 2 := (congrArg ψ e0).trans (Braid.BraidGroup.lift_σ _ _ _ 0)
  have hψ4 : ψ (Braid.dualGarside 3) = of G 4 := by rw [← hδ, map_mul, hψ1, hψ2, h12]
  have hψ3 : ψ (Braid.band 2 0) = of G 3 := by
    rw [← mul_left_inj (of G 1), h31, ← hψ4, ← hδ, h1, map_mul, hψ1]
  refine ⟨G, fun _ _ => rfl, φ.toMulEquiv ψ (hom_ext fun a => ?_) (Braid.BraidGroup.hom_ext ?_),
    hφ 1, hφ 2, hφ 3, hφ 4, ?_⟩
  · rw [MonoidHom.comp_apply, hφ]
    fin_cases a
    · exact (map_one ψ).trans of_one.symm
    exacts [hψ1, hψ2, hψ3, hψ4]
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [← e0, MonoidHom.comp_apply, hψ2]
      exact hφ 2
    · rw [← e1, MonoidHom.comp_apply, hψ1]
      exact hφ 1
  · refine (MonoidHom.map_mclosure φ _).trans (le_antisymm (Submonoid.closure_le.2 ?_)
      (Submonoid.closure_le.2 ?_))
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [hφ]
      fin_cases a
      exacts [one_mem _, Braid.band_mem_bandSubmonoid 2 1, Braid.band_mem_bandSubmonoid 1 0,
        Braid.band_mem_bandSubmonoid 2 0, Braid.dualGarside_mem_bandSubmonoid 3]
    · rintro _ ⟨t, s, h, rfl⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (t = 2 ∧ s = 1) ∨ (t = 1 ∧ s = 0) ∨ (t = 2 ∧ s = 0) := by omega
      exacts [Submonoid.subset_closure ⟨_, ⟨1, rfl⟩, hφ 1⟩,
        Submonoid.subset_closure ⟨_, ⟨2, rfl⟩, hφ 2⟩, Submonoid.subset_closure ⟨_, ⟨3, rfl⟩, hφ 3⟩]

end Published3.Germ.EnvelopingGroup
