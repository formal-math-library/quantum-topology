import Canon.Lemmas.Links2.TwistedBimodule
import Canon.Published2.TwistedBimodule
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

/-!
# Tests for twisted bimodules

For monoids acting on sets the twisted action is `a · n = σ(a) n`.  A commutative monoid, seen as a
bimodule over itself, is isomorphic to its twist by `σ` only if `σ` is the identity.
-/

namespace Published2.TwistedBimoduleSanity

universe u

open CategoryTheory MonoidalCategory

/-- For monoids acting on a set the twisted action of `a` is the action of `σ(a)`. -/
theorem actLeft_apply {A B : Mon (Type u)} (σ : A ⟶ A) (N : Bimod A B) (a : A.X) (n : N.X) :
    (twistedBimodule σ N).actLeft (a, n) = N.actLeft (σ.hom a, n) :=
  rfl

/-- A monoid as a monoid object in the category of sets. -/
noncomputable abbrev ofMonoid (M : Type u) [Monoid M] : Mon (Type u) :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of M)

/-- A commutative monoid, seen as a bimodule over itself, is isomorphic to its twist by an
endomorphism only if this is the identity. -/
theorem nonempty_iso_regular_iff {M : Type u} [CommMonoid M] (σ : M →* M) :
    Nonempty (twistedBimodule (MonTypeEquivalenceMon.inverse.map (MonCat.ofHom σ))
      (Bimod.regular (ofMonoid M)) ≅ Bimod.regular (ofMonoid M)) ↔ σ = .id M := by
  constructor
  · rintro ⟨e⟩
    let f : M → M := e.hom.hom
    have hl (a : M) : f (σ a * 1) = a * f 1 :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X) e.hom.left_act_hom (a, (1 : M))
    have hr (a : M) : f (1 * a) = f 1 * a :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X) e.hom.right_act_hom ((1 : M), a)
    obtain ⟨c, hc⟩ : ∃ c, f c = 1 :=
      ⟨e.inv.hom (1 : M), ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (congrArg Bimod.Hom.hom e.inv_hom_id) (1 : M)⟩
    rw [← one_mul c, hr] at hc
    ext a
    have h : f 1 * σ a = f 1 * a := by rw [← hr, one_mul, ← mul_one (σ a), hl, mul_comm]
    calc σ a = c * (f 1 * σ a) := by rw [← mul_assoc, mul_comm c, hc, one_mul]
      _ = a := by rw [h, ← mul_assoc, mul_comm c, hc, one_mul]
  · rintro rfl
    rw [show MonTypeEquivalenceMon.inverse.map (MonCat.ofHom (.id M)) = 𝟙 _ from rfl,
      twistedBimodule_id]
    exact ⟨Iso.refl _⟩

end Published2.TwistedBimoduleSanity
