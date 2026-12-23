/-
Tests of `TensorCat.IsNondegenerateBraiding`.
-/
import Canon.TensorCat.NondegenerateBraiding
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedMonodromy
import Canon.Lemmas.TensorCat.PointedSignMonodromy
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.InvertibleLabels

/-!
# Tests of nondegenerate braidings

* The toric code and the theory of `ℤ/3` with braiding `ζ^(xy)` are nondegenerate; super
  vector spaces, where the fermion is transparent, and the trivial braiding on `ℤ/3` are not.
* The Fibonacci theory over `ℂ`, whose label `τ` is simple and not invertible, is
  nondegenerate.
* For the pointed theory of a bicharacter `b` on a group, the braiding is nondegenerate
  exactly when for every `x ≠ 0` some `a` has `b(x, a) b(a, x) ≠ 1`.
* A symmetric braiding is degenerate as soon as there is a label other than the vacuum, and a
  theory whose only label is the vacuum is nondegenerate.
* The vacuum detects no label, and the condition only depends on the double braidings.
* The notion is tied to the library's centralizers: nondegeneracy says that a simple object
  centralizing every simple object is the unit object, and in a category whose objects are
  finite direct sums of simple objects it says that the Müger centre is trivial
  (`TensorCat.HasTrivialMugerCenter`).
-/

namespace TensorCat.NondegenerateBraidingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The condition read on double braidings: every simple object other than the unit has a
simple object with which its double braiding is not an identity morphism. -/
theorem isNondegenerateBraiding_iff_doubleBraiding [HasZeroMorphisms C] :
    IsNondegenerateBraiding C ↔
      ∀ x : C, Simple x → IsEmpty (x ≅ 𝟙_ C) →
        ∃ a : C, Simple a ∧ (β_ x a).hom ≫ (β_ a x).hom ≠ 𝟙 (x ⊗ a) :=
  Iff.rfl

/-- The braiding is nondegenerate exactly when each simple object that centralizes every
simple object is isomorphic to the unit object. -/
theorem isNondegenerateBraiding_iff_centralizer [HasZeroMorphisms C] :
    IsNondegenerateBraiding C ↔
      ∀ x : C, Simple x → centralizer (fun a : C => Simple a) x → Nonempty (x ≅ 𝟙_ C) := by
  constructor
  · intro h x hx hc
    by_contra hne
    obtain ⟨a, ha, hxa⟩ := h x hx (not_nonempty_iff.mp hne)
    exact hxa (hc a ha)
  · intro h x hx hne
    by_contra hall
    have hc : centralizer (fun a : C => Simple a) x := fun a ha => by
      by_contra hxa
      exact hall ⟨a, ha, hxa⟩
    exact hne.false (h x hx hc).some

/-- A transparent simple object of a category with nondegenerate braiding is isomorphic to
the unit object. -/
theorem nonempty_iso_unit_of_mugerCenter [HasZeroMorphisms C] (h : IsNondegenerateBraiding C)
    {x : C} (hx : Simple x) (hT : mugerCenter C x) : Nonempty (x ≅ 𝟙_ C) :=
  isNondegenerateBraiding_iff_centralizer.mp h x hx fun a _ => hT a trivial

/-- The vacuum detects nothing: a simple object whose double braiding with `x` is not an
identity is not isomorphic to the unit object. -/
theorem isEmpty_iso_unit_of_not_centralize {x a : C} (h : ¬ Centralize x a) :
    IsEmpty (a ≅ 𝟙_ C) :=
  ⟨fun e => h ((centralize_unit_right x).of_iso_right e.symm)⟩

/-- A theory whose only label is the vacuum has nondegenerate braiding. -/
theorem isNondegenerateBraiding_of_forall_iso_unit [HasZeroMorphisms C]
    (h : ∀ x : C, Simple x → Nonempty (x ≅ 𝟙_ C)) : IsNondegenerateBraiding C :=
  fun x hx hne => (hne.false (h x hx).some).elim

/-- In a category whose objects are finite direct sums of simple objects, with simple unit
object, the braiding is nondegenerate exactly when the Müger centre is trivial. -/
theorem isNondegenerateBraiding_iff_hasTrivialMugerCenter [Preadditive C]
    [MonoidalPreadditive C] [Simple (𝟙_ C)]
    (hss : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    IsNondegenerateBraiding C ↔ HasTrivialMugerCenter C := by
  constructor
  · intro h X hT
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hss X
    have hiso : ∀ i, Nonempty (S i ≅ 𝟙_ C) := fun i =>
      nonempty_iso_unit_of_mugerCenter h (hS i)
        (centralizer_of_retract ⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩ hT)
    let φ : ∀ i, S i ≅ 𝟙_ C := fun i => Classical.choice (hiso i)
    refine ⟨n, ⟨b.pt, fun i => b.π i ≫ (φ i).hom, fun i => (φ i).inv ≫ b.ι i, ?_⟩, ⟨?_⟩, ⟨e⟩⟩
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, bicone_ι_π_ne_assoc b hij]
    · refine isBilimitOfTotal _ ?_
      simpa using IsBilimit.total hb
  · intro h
    refine isNondegenerateBraiding_iff_centralizer.mpr fun x hx hc => ?_
    have hT : mugerCenter C x := fun Y _ => by
      obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hss Y
      have h1 : Centralize b.pt x :=
        Centralize.of_isBilimit hb fun i => (hc (S i) (hS i)).symm
      exact h1.symm.of_iso_right e.symm
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h x hT
    rcases n with _ | n
    · exfalso
      have hid : 𝟙 b.pt = 0 := by
        rw [← IsBilimit.total hb]
        simp
      have hx0 : 𝟙 x = 0 := by
        rw [← e.hom_inv_id, ← Category.comp_id e.hom, Category.assoc, hid]
        simp
      exact id_nonzero x hx0
    · have h1 : (b.ι 0 ≫ e.inv) ≫ e.hom ≫ b.π 0 = 𝟙 (𝟙_ C) := by
        simp
      have hmono : Mono (b.ι 0 ≫ e.inv) := (SplitMono.mk _ h1).mono
      have hf : b.ι 0 ≫ e.inv ≠ 0 := by
        intro h0
        rw [h0, zero_comp] at h1
        exact id_nonzero (𝟙_ C) h1.symm
      have hiso : IsIso (b.ι 0 ≫ e.inv) := (Simple.mono_isIso_iff_nonzero _).mpr hf
      exact ⟨(asIso (b.ι 0 ≫ e.inv)).symm⟩

end General

/-- A symmetric braiding is degenerate as soon as some simple object is not isomorphic to the
unit object: every double braiding is an identity. -/
theorem not_isNondegenerateBraiding_of_symmetric {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [MonoidalCategory C] [SymmetricCategory C] {x : C} (hx : Simple x)
    (hne : IsEmpty (x ≅ 𝟙_ C)) : ¬ IsNondegenerateBraiding C := by
  intro h
  obtain ⟨a, -, ha⟩ := h x hx hne
  exact ha (SymmetricCategory.symmetry x a)

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k]

/-- The pointed theory of a bicharacter `b` on a group `G` has nondegenerate braiding exactly
when for every `x ≠ 0` there is `a` with `b(x, a) b(a, x) ≠ 1`: the symmetric bicharacter
`b(x, a) b(a, x)` is nondegenerate. -/
theorem isNondegenerateBraiding_pointed_iff (b : Bicharacter G k) :
    IsNondegenerateBraiding (Pointed b) ↔
      ∀ x : G, x ≠ 0 → ∃ a : G, b.toFun x a * b.toFun a x ≠ 1 := by
  constructor
  · intro h x hx
    obtain ⟨a, -, ha⟩ := h ⟨x⟩ (Pointed.simple _)
      ⟨fun e => hx (Pointed.deg_eq_of_iso e)⟩
    exact ⟨a.deg, fun h1 => ha ((Pointed.doubleBraiding_eq_id_iff _ _).mpr h1)⟩
  · intro h x _ hx
    have hx0 : x.deg ≠ 0 := fun h0 => hx.false (Pointed.isoOfUnit 1 h0)
    obtain ⟨a, ha⟩ := h x.deg hx0
    exact ⟨⟨a⟩, Pointed.simple _,
      fun h1 => ha ((Pointed.doubleBraiding_eq_id_iff _ _).mp h1)⟩

/-- The pointed theory of the trivial group has nondegenerate braiding: its only label is the
vacuum. -/
theorem isNondegenerateBraiding_pointed_of_subsingleton [Subsingleton G]
    (b : Bicharacter G k) : IsNondegenerateBraiding (Pointed b) :=
  (isNondegenerateBraiding_pointed_iff b).mpr fun x hx => (hx (Subsingleton.elim x 0)).elim

end Pointed

attribute [local instance] Pointed.fact_prime_seven

/-- The theory of `ℤ/3` with braiding `2^(xy)` over `ℤ/7`, where `2` is a primitive cube root
of unity, has nondegenerate braiding: the generator detects both labels other than the
vacuum. -/
theorem isNondegenerateBraiding_bicharThree :
    IsNondegenerateBraiding (Pointed Pointed.bicharThree) :=
  (isNondegenerateBraiding_pointed_iff Pointed.bicharThree).mpr (by decide)

/-- The trivial braiding on the theory of `ℤ/3` is degenerate. -/
theorem not_isNondegenerateBraiding_bicharOne :
    ¬ IsNondegenerateBraiding (Pointed Pointed.bicharOne) := fun h =>
  absurd ((isNondegenerateBraiding_pointed_iff Pointed.bicharOne).mp h) (by decide)

/-- The toric code, the pointed theory of `ℤ/2 × ℤ/2` with braiding `(-1)^(x₁ y₂)`, has
nondegenerate braiding: a charge is detected by a flux, a flux by a charge, and their
composite by either. -/
theorem isNondegenerateBraiding_toric :
    IsNondegenerateBraiding (Pointed (Pointed.toricBicharacter ℚ)) := by
  refine (isNondegenerateBraiding_pointed_iff _).mpr fun x hx => ?_
  have h : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 →
      ∃ a, Pointed.toricSign x a * Pointed.toricSign a x ≠ 1 := by decide
  obtain ⟨a, ha⟩ := h x hx
  exact ⟨a, fun h1 => ha ((Bicharacter.ofSign_mul_eq_one_iff ℚ _ _ _ x a).mp h1)⟩

/-- In the toric code no single label detects every label other than the vacuum. -/
theorem toric_no_universal_detector (a : Pointed (Pointed.toricBicharacter ℚ)) :
    ∃ x : Pointed (Pointed.toricBicharacter ℚ), IsEmpty (x ≅ 𝟙_ _) ∧ Centralize x a := by
  have h : ∀ a : ZMod 2 × ZMod 2, ∃ x, x ≠ 0 ∧
      Pointed.toricSign x a * Pointed.toricSign a x = 1 := by decide
  obtain ⟨x, hx, hxa⟩ := h a.deg
  exact ⟨⟨x⟩, ⟨fun e => hx (Pointed.deg_eq_of_iso e)⟩,
    (Pointed.centralize_ofSign_iff ℚ _ _ _ ⟨x⟩ a).mpr hxa⟩

/-- Super vector spaces, the pointed theory of `ℤ/2` with braiding `(-1)^(xy)`, have
degenerate braiding: the fermion is a label other than the vacuum whose double braiding with
every label is an identity. -/
theorem not_isNondegenerateBraiding_super :
    ¬ IsNondegenerateBraiding (Pointed (Pointed.superBicharacter ℚ)) := by
  intro h
  obtain ⟨a, ha⟩ := (isNondegenerateBraiding_pointed_iff _).mp h 1 (by decide)
  have h1 : ∀ a : ZMod 2, Pointed.superSign 1 a * Pointed.superSign a 1 = 1 := by decide
  exact ha ((Bicharacter.ofSign_mul_eq_one_iff ℚ _ _ _ 1 a).mpr (h1 a))

section Fibonacci

open FSymbol FSymbol.Fibonacci FSymbol.Fibonacci.Fib

/-- The Fibonacci theory over the complex numbers, with the labels `1` and `τ`, the rule
`τ ⊗ τ = 1 ⊕ τ` and the braiding at `ζ = e^{πi/5}`, is nondegenerate, and it has a simple
object that is not invertible, the label `τ`: the double braiding of `τ` with itself
multiplies the vacuum channel of `τ ⊗ τ` by `ζ¹² ≠ 1`. -/
theorem isNondegenerateBraiding_fibonacci :
    IsNondegenerateBraiding (Fib complexDatum) ∧
      ∃ x : Fib complexDatum, Simple x ∧ ¬ IsInvertible x := by
  have h1 : Simple (obj complexDatum 1) :=
    (realization complexDatum).simple (realization_generates complexDatum) 1
  refine ⟨fun x hx hne => ?_, obj complexDatum 1, h1, not_isInvertible_obj_one complexDatum⟩
  obtain ⟨s, ⟨φ⟩⟩ :=
    (realization complexDatum).exists_iso_of_simple (realization_generates complexDatum) x
  obtain rfl | rfl : s = 0 ∨ s = 1 := by
    fin_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact (hne.false φ.symm).elim
  · exact ⟨obj complexDatum 1, h1, fun h =>
      not_centralize_tau (Centralize.of_iso_left φ.symm h)⟩

end Fibonacci

end TensorCat.NondegenerateBraidingSanity
