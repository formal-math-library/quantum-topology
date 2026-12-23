import Canon.TensorCat.Prime
import Canon.TensorCat.Subcategory
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecG.ModularSubcategory
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Tests for prime modular categories

A modular category is prime when it is not the category of vector spaces and its only modular
subcategories are the trivial one and the category itself.

* Examples: the semion category; the pointed modular categories of a cyclic group of prime
  order; the pointed modular category of the cyclic group of order four, which is prime
  although it contains a copy of the super vector spaces; every modular category with two
  classes of simple objects.
* Non-examples: the vector spaces; the super vector spaces, which are not modular; the pointed
  modular category of the cyclic group of order six, which contains a copy of the semion
  category.
* Values: for the graded vector spaces of a finite abelian group with the braiding of an
  abelian 3-cocycle, primality is read off from the subgroups on which the double braiding
  pairing is non-degenerate.
-/

namespace TensorCat

namespace PrimeSanity

open CategoryTheory MonoidalCategory

universe w v u

/-! ### General properties -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A prime modular category is modular. -/
theorem isModular_of_isPrimeModular (h : IsPrimeModular k θ) : IsModular k θ :=
  h.1

/-- A category all of whose simple objects are isomorphic to the unit object is not prime. -/
theorem not_isPrimeModular_of_simple_iso_unit (h : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) :
    ¬ IsPrimeModular k θ := by
  rintro ⟨-, ⟨X, hX, hne⟩, -⟩
  exact hne.false (h X hX).some

/-- A modular subcategory of a prime modular category that contains a simple object not
isomorphic to the unit object contains every object. -/
theorem prop_of_isPrimeModular (h : IsPrimeModular k θ) (P : ObjectProperty C)
    (hP : IsModularSubcategory k θ P) (X : C) (hX : Simple X) (hPX : P X)
    (hne : IsEmpty (X ≅ 𝟙_ C)) (Y : C) : P Y := by
  rcases h.2.2 P hP with h1 | h1
  · exact (hne.false (h1 X hPX hX).some).elim
  · exact h1 Y

/-- A modular category with exactly two isomorphism classes of simple objects is prime: a
modular subcategory that contains a simple object other than the unit object contains both
classes, hence every object. -/
theorem isPrimeModular_of_card_simpleClass_eq_two (h : IsModular k θ)
    (h2 : Nat.card (SimpleClass C) = 2) : IsPrimeModular k θ := by
  have hF : IsFusion k C := h.1.1
  have hu : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.1 h2
  have hcl : ∀ c : SimpleClass C, c = a ∨ c = b := fun c => by
    have hc : c ∈ ({a, b} : Set (SimpleClass C)) := huniv ▸ Set.mem_univ c
    simpa using hc
  obtain ⟨c, hc⟩ : ∃ c : SimpleClass C, c ≠ SimpleClass.mk (𝟙_ C) := by
    by_cases ha : a = SimpleClass.mk (𝟙_ C)
    · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  refine ⟨h, ⟨c.out, inferInstance, ⟨fun e => hc ?_⟩⟩, fun P hP => ?_⟩
  · rw [← SimpleClass.mk_out c]
    exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e⟩
  by_cases htriv : ∀ X : C, P X → Simple X → Nonempty (X ≅ 𝟙_ C)
  · exact Or.inl htriv
  · right
    obtain ⟨X, hX'⟩ := not_forall.1 htriv
    obtain ⟨hPX, hX''⟩ := Classical.not_imp.1 hX'
    obtain ⟨hX, hXne⟩ := Classical.not_imp.1 hX''
    obtain ⟨hthick, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k _ P).1 hP
    have hXu : SimpleClass.mk X ≠ SimpleClass.mk (𝟙_ C) := fun hh =>
      hXne ((SimpleClass.mk_eq_mk_iff _ _).1 hh)
    intro Y
    refine IsThickMonoidal.prop_of_forall_out k P fun d _ => ?_
    have hd : d = SimpleClass.mk X ∨ d = SimpleClass.mk (𝟙_ C) := by
      rcases hcl d with hd | hd <;> rcases hcl (SimpleClass.mk X) with hx | hx <;>
        rcases hcl (SimpleClass.mk (𝟙_ C)) with hu' | hu' <;>
        first
          | exact Or.inl (hd.trans hx.symm)
          | exact Or.inr (hd.trans hu'.symm)
          | exact absurd (hx.trans hu'.symm) hXu
    rcases hd with rfl | rfl
    · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
      exact IsThickMonoidal.prop_of_iso P e.symm hPX
    · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
      exact IsThickMonoidal.prop_of_iso P e.symm P.prop_unit

end General

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- The category of finite-dimensional vector spaces, with the trivial twist, is modular and
is not prime. -/
theorem not_isPrimeModular_vec :
    IsModular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ∧
      ¬ IsPrimeModular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  ⟨fgModuleCat_isModular_refl k,
    not_isPrimeModular_of_simple_iso_unit k _ fun X _ => fgModuleCat_simple_iso X⟩

end Vec

/-! ### Graded vector spaces with the braiding of an abelian 3-cocycle -/

section VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- Graded vector spaces of a finite abelian group `G`, with the associator and the braiding
of an abelian 3-cocycle `(ω, c)` and the twist `θ_g = c g g`, form a prime modular category
exactly when the double braiding pairing `c g h * c h g` is non-degenerate on `G`, the group
has more than one element, and every subgroup on which the pairing is non-degenerate is
trivial or the whole group. -/
theorem isPrimeModular_vecG_iff [Finite G] :
    IsPrimeModular k (VecG.twist ζ) ↔
      (∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) ∧ Nontrivial G ∧
        ∀ H : Subgroup G, (∀ g ∈ H, (∀ h ∈ H, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) →
          H = ⊥ ∨ H = ⊤ := by
  unfold IsPrimeModular
  rw [VecG.isModular_twist_iff, VecG.exists_simple_not_iso_unit_iff,
    VecG.forall_isModularSubcategory_iff]

/-- A modular category of graded vector spaces of a group of prime order is prime. -/
theorem isPrimeModular_vecG_of_prime_card [Finite G] (hG : (Nat.card G).Prime)
    (h : IsModular k (VecG.twist ζ)) : IsPrimeModular k (VecG.twist ζ) := by
  have : Fact (Nat.card G).Prime := ⟨hG⟩
  refine (isPrimeModular_vecG_iff ζ).2 ⟨(VecG.isModular_twist_iff ζ).1 h, ?_,
    fun H _ => H.eq_bot_or_eq_top_of_prime_card⟩
  exact Finite.one_lt_card_iff_nontrivial.1 hG.one_lt

/-- Graded vector spaces of the cyclic group of prime order `p` with the cyclic abelian
3-cocycle of `ξ`, whose braiding is `c(a, b) = ξ ^ (a b)`, form a prime modular category
exactly when `ξ ^ 2 ≠ 1`. -/
theorem isPrimeModular_vecG_cyclic_iff_of_prime {p : ℕ} [Fact p.Prime] (ξ : kˣ)
    (h₁ : ξ ^ (2 * p) = 1) (h₂ : ξ ^ (p * p) = 1) :
    IsPrimeModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ↔ ξ ^ 2 ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hmod : IsModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ↔ ξ ^ 2 ≠ 1 := by
    rw [VecG.isModular_twist_iff]
    refine (cyclicBraid_radical_trivial_iff ξ h₁).trans ⟨fun h h1 => ?_, fun h => ?_⟩
    · rw [h1, orderOf_one] at h
      exact hp.one_lt.ne h
    · exact orderOf_eq_prime (by rw [← pow_mul]; exact h₁) h
  refine ⟨fun h => hmod.1 h.1, fun h => ?_⟩
  refine isPrimeModular_vecG_of_prime_card _ ?_ (hmod.2 h)
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact hp

/-- Super vector spaces, the graded vector spaces of the group with two elements with the
braiding `c(1, 1) = -1`, are not modular, hence not prime. -/
theorem not_isPrimeModular_superVec (h₁ : (-1 : kˣ) ^ (2 * 2) = 1)
    (h₂ : (-1 : kˣ) ^ (2 * 2) = 1) :
    ¬ IsPrimeModular k (VecG.twist (mulAbelianCocycles₃.cyclic (-1 : kˣ) h₁ h₂)) :=
  fun h => (isPrimeModular_vecG_cyclic_iff_of_prime (-1 : kˣ) h₁ h₂).1 h neg_one_sq

/-- The semion category, the graded vector spaces of the group with two elements over `ℂ`
with the associator and the braiding of the cyclic abelian 3-cocycle of `i`, is a prime
modular category. -/
theorem isPrimeModular_semion
    (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1) :
    IsPrimeModular ℂ (VecG.twist
      (mulAbelianCocycles₃.cyclic (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) := by
  refine (isPrimeModular_vecG_cyclic_iff_of_prime _ h₁ h₂).2 fun h => ?_
  have h' := congrArg Units.val h
  norm_num at h'

end VecG

/-! ### Cyclic groups of order four and six -/

section Cyclic

open groupCohomology

variable {k : Type u} [Field k]

/-- For `ξ` of order `8`, the graded vector spaces of the cyclic group of order four with the
cyclic abelian 3-cocycle of `ξ`, whose braiding is `c(a, b) = ξ ^ (a b)`, form a prime
modular category, although the objects of even degree form a fusion subcategory, closed under
duals, that contains a simple object not isomorphic to the unit object and does not contain
every object: that subcategory, a copy of the super vector spaces, is not modular. -/
theorem isPrimeModular_vecG_cyclic_four (ξ : kˣ) (hξ : orderOf ξ = 8) (h₁ : ξ ^ (2 * 4) = 1)
    (h₂ : ξ ^ (4 * 4) = 1) :
    IsPrimeModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ∧
      ∃ P : ObjectProperty
          (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.cyclic ξ h₁ h₂))),
        IsFusionSubcategory k P ∧ (∀ X, P X → P Xᘁ) ∧
          (∃ X, P X ∧ Simple X ∧ IsEmpty (X ≅ 𝟙_ _)) ∧ ¬ ∀ X, P X := by
  have hall : ∀ x : Multiplicative (ZMod 4), x = 1 ∨ x = Multiplicative.ofAdd 1 ∨
      x = Multiplicative.ofAdd 2 ∨ x = Multiplicative.ofAdd 3 := by decide
  constructor
  · rw [isPrimeModular_vecG_iff]
    refine ⟨?_, ⟨⟨Multiplicative.ofAdd 1, 1, by decide⟩⟩, fun H hH => ?_⟩
    · exact (cyclicBraid_radical_trivial_iff ξ h₁).2
        (by rw [orderOf_pow' _ two_ne_zero, hξ]; rfl)
    · change ∀ g ∈ H, (∀ h ∈ H, cyclicBraid ξ g h * cyclicBraid ξ h g = 1) → g = 1 at hH
      by_cases h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ H
      · right
        refine (Subgroup.eq_top_iff' H).2 fun x => ?_
        rcases hall x with rfl | rfl | rfl | rfl
        · exact H.one_mem
        · exact h1
        · exact H.pow_mem h1 2
        · exact H.pow_mem h1 3
      · left
        have h3 : Multiplicative.ofAdd (3 : ZMod 4) ∉ H := fun h => h1 (H.pow_mem h 3)
        have hmem : ∀ x ∈ H, x = 1 ∨ x = Multiplicative.ofAdd (2 : ZMod 4) := fun x hx => by
          rcases hall x with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx h1
          · exact Or.inr rfl
          · exact absurd hx h3
        refine (Subgroup.eq_bot_iff_forall H).2 fun g hg => ?_
        rcases hmem g hg with rfl | rfl
        · rfl
        · refine hH _ hg fun x hx => ?_
          rw [cyclicBraid_mul_cyclicBraid]
          rcases hmem x hx with rfl | rfl
          · exact pow_zero _
          · rw [← pow_mul]
            exact h₁
  · refine ⟨VecG.supportedOn (powMonoidHom 2 : Multiplicative (ZMod 4) →* _).ker,
      IsThickMonoidal.isFusionSubcategory k _, VecG.supportedOn_rightDual _,
      ⟨VecG.single k _ (Multiplicative.ofAdd 2),
        (VecG.supportedOn_single_iff _ _).2 (by decide), inferInstance,
        ⟨fun e => absurd (VecG.single_iso_iff.mp ⟨e⟩) (by decide)⟩⟩, fun h => ?_⟩
    exact absurd
      ((VecG.supportedOn_single_iff _ _).1 (h (VecG.single k _ (Multiplicative.ofAdd 1))))
      (by decide)

/-- The field with `17` elements has an element of order `8`, namely `2`, so the hypotheses
of `isPrimeModular_vecG_cyclic_four` hold there. -/
theorem exists_isPrimeModular_vecG_cyclic_four [Fact (Nat.Prime 17)] :
    ∃ (ξ : (ZMod 17)ˣ) (h₁ : ξ ^ (2 * 4) = 1) (h₂ : ξ ^ (4 * 4) = 1), orderOf ξ = 8 ∧
      IsPrimeModular (ZMod 17) (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) := by
  have hξ : orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 17)ˣ) = 8 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  have h₁ : (ZMod.unitOfCoprime 2 (by decide) : (ZMod 17)ˣ) ^ (2 * 4) = 1 := by decide
  have h₂ : (ZMod.unitOfCoprime 2 (by decide) : (ZMod 17)ˣ) ^ (4 * 4) = 1 := by decide
  exact ⟨_, h₁, h₂, hξ, (isPrimeModular_vecG_cyclic_four _ hξ h₁ h₂).1⟩

/-- For `ξ` of order `12`, the graded vector spaces of the cyclic group of order six with the
cyclic abelian 3-cocycle of `ξ`, whose braiding is `c(a, b) = ξ ^ (a b)`, form a modular
category that is not prime: the objects with degree `0` or `3` form a modular subcategory, a
copy of a semion category. -/
theorem not_isPrimeModular_vecG_cyclic_six (ξ : kˣ) (hξ : orderOf ξ = 12)
    (h₁ : ξ ^ (2 * 6) = 1) (h₂ : ξ ^ (6 * 6) = 1) :
    IsModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ∧
      ¬ IsPrimeModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) := by
  have hmod : ∀ g : Multiplicative (ZMod 6),
      (∀ h, cyclicBraid ξ g h * cyclicBraid ξ h g = 1) → g = 1 :=
    (cyclicBraid_radical_trivial_iff ξ h₁).2 (by rw [orderOf_pow' _ two_ne_zero, hξ]; rfl)
  refine ⟨(VecG.isModular_twist_iff _).2 hmod, fun hprime => ?_⟩
  have hsub := ((isPrimeModular_vecG_iff _).1 hprime).2.2
    (powMonoidHom 2 : Multiplicative (ZMod 6) →* Multiplicative (ZMod 6)).ker ?_
  · have h3 : Multiplicative.ofAdd (3 : ZMod 6) ∈
        (powMonoidHom 2 : Multiplicative (ZMod 6) →* Multiplicative (ZMod 6)).ker := by decide
    rcases hsub with h | h
    · rw [h] at h3
      exact absurd (Subgroup.mem_bot.1 h3) (by decide)
    · have h1 : Multiplicative.ofAdd (1 : ZMod 6) ∈
          (powMonoidHom 2 : Multiplicative (ZMod 6) →* Multiplicative (ZMod 6)).ker :=
        h ▸ Subgroup.mem_top _
      exact absurd h1 (by decide)
  · intro g hg hgh
    have hcases : ∀ x : Multiplicative (ZMod 6), x ^ 2 = 1 →
        x = 1 ∨ x = Multiplicative.ofAdd 3 := by decide
    rcases hcases g (MonoidHom.mem_ker.1 hg) with rfl | rfl
    · rfl
    · exfalso
      have h : cyclicBraid ξ (Multiplicative.ofAdd (3 : ZMod 6)) (Multiplicative.ofAdd 3) *
          cyclicBraid ξ (Multiplicative.ofAdd (3 : ZMod 6)) (Multiplicative.ofAdd 3) = 1 :=
        hgh _ hg
      rw [cyclicBraid_mul_cyclicBraid, ← pow_mul] at h
      have hdvd := orderOf_dvd_of_pow_eq_one h
      rw [hξ] at hdvd
      exact absurd hdvd (by decide)

/-- The field with `13` elements has an element of order `12`, namely `2`, so the hypotheses
of `not_isPrimeModular_vecG_cyclic_six` hold there. -/
theorem exists_not_isPrimeModular_vecG_cyclic_six [Fact (Nat.Prime 13)] :
    ∃ (ξ : (ZMod 13)ˣ) (h₁ : ξ ^ (2 * 6) = 1) (h₂ : ξ ^ (6 * 6) = 1), orderOf ξ = 12 ∧
      IsModular (ZMod 13) (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ∧
      ¬ IsPrimeModular (ZMod 13) (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) := by
  have hξ : orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) = 12 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  have h₁ : (ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) ^ (2 * 6) = 1 := by decide
  have h₂ : (ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) ^ (6 * 6) = 1 := by decide
  exact ⟨_, h₁, h₂, hξ, not_isPrimeModular_vecG_cyclic_six _ hξ h₁ h₂⟩

end Cyclic

end PrimeSanity

end TensorCat
