/-
Tests for the distinguished invertible object.
-/
import Canon.TensorCat.DistinguishedInvertible
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Rat.Defs

/-!
# Tests for the distinguished invertible object

* With a simple projective unit the distinguished invertible object is the unit.
* The socle of the projective cover of the unit is the left-hand partner in an exact pairing of
  the object `CategoryTheory.IsDistinguishedInvertibleObject` of EGNO.
* In an abelian category the socle of a projective cover of the unit is distinguished.
* With finite-dimensional endomorphisms it is unique up to isomorphism.
* A simple subobject that contains every simple subobject is the socle. For modules over the
  dual numbers it is the ideal of `ε`, and not the unit.
* For modules over `ℚ × ℚ`, where the unit is a sum of two simple modules, the unit qualifies
  and no simple module does.
* For the representations of Sweedler's algebra over `ℚ` it is the sign character, which is not
  isomorphic to the unit: the socle, and not the top, of the projective cover of the unit.
-/

namespace TensorCat.DistinguishedInvertibleSanity

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

/-- Property. The predicate is invariant under isomorphisms. -/
theorem of_iso {D D' : C} (h : IsDistinguishedInvertible D) (e : D ≅ D') :
    IsDistinguishedInvertible D' := by
  obtain ⟨P, p, hp, i, hi, hsoc, hmin⟩ := h
  refine ⟨P, p, hp, e.inv ≫ i, inferInstance, fun S j hS hj => ?_, fun E m hm hE => ?_⟩
  · obtain ⟨f, rfl⟩ := hsoc S j hS hj
    exact ⟨f ≫ e.hom, by simp⟩
  · obtain ⟨f, hf⟩ := hmin E m hm hE
    exact ⟨e.inv ≫ f, by rw [Category.assoc, hf]⟩

/-- Property. A simple subobject of a projective cover of the unit that contains every simple
subobject is its socle, as in a finite tensor category. -/
theorem of_simple {P D : C} {p : P ⟶ 𝟙_ C} (hp : IsUniversalProjectiveCover p) (i : D ⟶ P)
    (hs : Simple D) (hi : Mono i)
    (hsoc : ∀ (S : C) (j : S ⟶ P), Simple S → Mono j → ∃ f : S ⟶ D, f ≫ i = j) :
    IsDistinguishedInvertible D :=
  ⟨P, p, hp, i, hi, hsoc, fun _ _ _ hE => hE D i hs hi⟩

/-- Example. When the unit is simple and projective, as in a semisimple category, the
distinguished invertible objects are the objects isomorphic to the unit. -/
theorem iff_of_projective_unit [Simple (𝟙_ C)] [Projective (𝟙_ C)] (D : C) :
    IsDistinguishedInvertible D ↔ Nonempty (D ≅ 𝟙_ C) := by
  constructor
  · rintro ⟨P, p, hp, i, hi, hsoc, -⟩
    obtain ⟨h, hh, hhp⟩ := hp.exists_epi_fac (𝟙 (𝟙_ C)) inferInstance inferInstance
    have : IsSplitMono h := IsSplitMono.mk' ⟨p, hhp⟩
    have : IsIso h := isIso_of_epi_of_isSplitMono h
    obtain ⟨g, hg⟩ := hsoc (𝟙_ C) h inferInstance inferInstance
    have : IsSplitEpi i := IsSplitEpi.mk' ⟨inv h ≫ g, by simp [hg]⟩
    have : IsIso i := isIso_of_mono_of_isSplitEpi i
    exact ⟨asIso i ≪≫ (asIso h).symm⟩
  · rintro ⟨e⟩
    exact of_iso (of_simple (p := 𝟙 _)
      ⟨inferInstance, inferInstance, fun g _ hg => ⟨g, hg, by simp⟩⟩ (𝟙 (𝟙_ C)) inferInstance
      inferInstance fun S j _ _ => ⟨j, by simp⟩) e.symm

/-- Link with the object of EGNO, the dual of the socle: the partners on the two sides of an
exact pairing. -/
theorem iff_isDistinguishedInvertibleObject (D X : C) [hDX : ExactPairing D X] [hD : Simple D] :
    IsDistinguishedInvertible D ↔ IsDistinguishedInvertibleObject X := by
  constructor
  · rintro ⟨P, p, hp, i, hi, hsoc, -⟩
    exact ⟨P, p, hp, D, hDX, i, hD, hi, hsoc⟩
  · rintro ⟨P, p, hp, Y, hY, i, hs, hi, hsoc⟩
    exact of_iso (of_simple hp i hs hi hsoc) (leftDualIso hY hDX)

end General

/-- Property. With finite-dimensional spaces of morphisms the distinguished invertible object is
unique up to isomorphism, so the choice of the projective cover does not matter. -/
theorem nonempty_iso (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {D D' : C}
    (h : IsDistinguishedInvertible D) (h' : IsDistinguishedInvertible D') :
    Nonempty (D ≅ D') := by
  obtain ⟨P, p, hp, i, hi, hsoc, hmin⟩ := h
  obtain ⟨P', p', hp', i', hi', hsoc', hmin'⟩ := h'
  have := hfin P P
  obtain ⟨e, -⟩ := hp.nonempty_iso k hp'
  obtain ⟨f, hf⟩ := hmin D' (i' ≫ e.inv) inferInstance fun S j hS hj => by
    obtain ⟨g, hg⟩ := hsoc' S (j ≫ e.hom) hS inferInstance
    exact ⟨g, by rw [← Category.assoc, hg]; simp⟩
  obtain ⟨f', hf'⟩ := hmin' D (i ≫ e.hom) inferInstance fun S j hS hj => by
    obtain ⟨g, hg⟩ := hsoc S (j ≫ e.inv) hS inferInstance
    exact ⟨g, by rw [← Category.assoc, hg]; simp⟩
  refine ⟨⟨f, f', (cancel_mono i).1 ?_, (cancel_mono i').1 ?_⟩⟩
  · calc (f ≫ f') ≫ i = f ≫ (f' ≫ i ≫ e.hom) ≫ e.inv := by simp
      _ = f ≫ i' ≫ e.inv := by rw [hf']
      _ = 𝟙 D ≫ i := by rw [hf, Category.id_comp]
  · calc (f' ≫ f) ≫ i' = f' ≫ (f ≫ i' ≫ e.inv) ≫ e.hom := by simp
      _ = f' ≫ i ≫ e.hom := by rw [hf]
      _ = 𝟙 D' ≫ i' := by rw [hf', Category.id_comp]

section Socle

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- Link with the socle: in an abelian category the socle of a projective cover of the unit, the
largest finite sum of simple subobjects, is distinguished. -/
theorem isDistinguishedInvertible_socle {P : C} [IsNoetherianObject P] {p : P ⟶ 𝟙_ C}
    (hp : IsUniversalProjectiveCover p) : IsDistinguishedInvertible (socle P : C) := by
  classical
  have hne : {S : Subobject P | ∃ s : Finset (Subobject P),
      (∀ T ∈ s, Simple (T : C)) ∧ s.sup id = S}.Nonempty :=
    ⟨⊥, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  obtain ⟨s, hs, hsup⟩ : socle P ∈ {S : Subobject P | ∃ s : Finset (Subobject P),
      (∀ T ∈ s, Simple (T : C)) ∧ s.sup id = S} := WellFounded.min_mem _ _ hne
  refine ⟨P, p, hp, (socle P).arrow, inferInstance, fun S j hS hj => ?_, fun E i hi hE => ?_⟩
  · let T := Subobject.mk j
    have hT : Simple (T : C) := Simple.of_iso (Subobject.underlyingIso j)
    have hle : T ≤ socle P := by
      by_contra hn
      refine WellFounded.not_lt_min (x := T ⊔ socle P) wellFounded_gt
        {S : Subobject P | ∃ s : Finset (Subobject P), (∀ T ∈ s, Simple (T : C)) ∧ s.sup id = S}
        ⟨insert T s, ?_, by rw [Finset.sup_insert, hsup]; rfl⟩ ?_
      · intro U hU
        rcases Finset.mem_insert.1 hU with rfl | hU
        exacts [hT, hs U hU]
      · exact right_lt_sup.2 hn
    exact ⟨(Subobject.underlyingIso j).inv ≫ Subobject.ofLE _ _ hle, by simp [T]⟩
  · have hle : socle P ≤ Subobject.mk i := by
      rw [← hsup, Finset.sup_le_iff]
      intro T hT
      obtain ⟨f, hf⟩ := hE (T : C) T.arrow (hs T hT) inferInstance
      exact Subobject.le_mk_of_comm f hf
    exact ⟨Subobject.ofLEMk _ i hle, Subobject.ofLEMk_comp hle⟩

end Socle

section NonSimpleSocle

/-- A monomorphism to the unit of the modules over `ℚ × ℚ` through which every simple submodule
factors is surjective: the two summands are simple. -/
theorem surjective_of_factors {D : ModuleCat.{0} (ℚ × ℚ)}
    (u : D ⟶ 𝟙_ (ModuleCat.{0} (ℚ × ℚ)))
    (hu : ∀ (S : ModuleCat.{0} (ℚ × ℚ)) (j : S ⟶ 𝟙_ _), Simple S → Mono j →
      ∃ f : S ⟶ D, f ≫ u = j) : Function.Surjective u.hom := by
  have hmem : ∀ K : Submodule (ℚ × ℚ) (ℚ × ℚ), IsAtom K → K ≤ LinearMap.range u.hom := fun K hK => by
    have : IsSimpleModule (ℚ × ℚ) K := isSimpleModule_iff_isAtom.2 hK
    let κ : ModuleCat.of (ℚ × ℚ) K ⟶ 𝟙_ (ModuleCat.{0} (ℚ × ℚ)) := ModuleCat.ofHom K.subtype
    have : Mono κ := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
    obtain ⟨f, hf⟩ := hu _ κ inferInstance inferInstance
    exact fun x hx => ⟨f.hom ⟨x, hx⟩, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) ⟨x, hx⟩⟩
  have hatom : ∀ e : (ℚ × ℚ), e = (1, 0) ∨ e = (0, 1) → IsAtom (Submodule.span (ℚ × ℚ) {e}) := by
    intro e he
    refine ⟨fun h0 => ?_, fun I hI => ?_⟩
    · have := Submodule.span_singleton_eq_bot.1 h0
      rcases he with rfl | rfl <;> simp [Prod.ext_iff] at this
    · rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hI.le hx)
      apply hI.not_ge
      rw [Submodule.span_singleton_le_iff_mem]
      rcases he with rfl | rfl
      · have hc : c.1 ≠ 0 := fun h0 => hne (by simp [Prod.ext_iff, h0])
        convert I.smul_mem ((c.1)⁻¹, (0 : ℚ)) hx using 1
        simp [Prod.ext_iff, hc]
      · have hc : c.2 ≠ 0 := fun h0 => hne (by simp [Prod.ext_iff, h0])
        convert I.smul_mem ((0 : ℚ), (c.2)⁻¹) hx using 1
        simp [Prod.ext_iff, hc]
  intro x
  have h1 := hmem _ (hatom (1, 0) (Or.inl rfl))
    (Submodule.mem_span_singleton.2 ⟨x, rfl⟩)
  have h2 := hmem _ (hatom (0, 1) (Or.inr rfl))
    (Submodule.mem_span_singleton.2 ⟨x, rfl⟩)
  obtain ⟨v, hv⟩ := add_mem h1 h2
  refine ⟨v, hv.trans ?_⟩
  change x * ((1, 0) : ℚ × ℚ) + x * ((0, 1) : ℚ × ℚ) = x
  rw [← mul_add]
  exact (congrArg (x * ·) (Prod.ext (add_zero 1) (zero_add 1))).trans (mul_one x)

/-- The unit of the modules over `ℚ × ℚ` is projective. -/
theorem projective_unit_modules : Projective (𝟙_ (ModuleCat.{0} (ℚ × ℚ))) :=
  (IsProjective.iff_projective (R := ℚ × ℚ) (ℚ × ℚ)).1 inferInstance

/-- Example. For the modules over `ℚ × ℚ`, whose unit is the sum of two simple modules, the unit
is distinguished, as the sum of the objects of the two components. -/
theorem isDistinguishedInvertible_unit_modules :
    IsDistinguishedInvertible (𝟙_ (ModuleCat.{0} (ℚ × ℚ))) := by
  refine ⟨𝟙_ _, 𝟙 _, ⟨projective_unit_modules, inferInstance, fun g _ hg => ⟨g, hg, by simp⟩⟩,
    𝟙 _, inferInstance, fun S j _ _ => ⟨j, by simp⟩, fun D u hm hu => ?_⟩
  have : Epi u := (ModuleCat.epi_iff_surjective u).2 (surjective_of_factors u hu)
  have : IsIso u := isIso_of_mono_of_epi u
  exact ⟨inv u, IsIso.inv_hom_id u⟩

/-- Non-example. For the modules over `ℚ × ℚ` no simple module is distinguished: the socle of the
projective unit is the sum of two. -/
theorem not_isDistinguishedInvertible_modules (D : ModuleCat.{0} (ℚ × ℚ)) [hs : Simple D] :
    ¬ IsDistinguishedInvertible D := by
  rintro ⟨P, p, hp, i, hi, hsoc, -⟩
  have := projective_unit_modules
  obtain ⟨h, hh, hhp⟩ := hp.exists_epi_fac (𝟙 _) this inferInstance
  have : IsSplitMono h := IsSplitMono.mk' ⟨p, hhp⟩
  have : IsIso h := isIso_of_epi_of_isSplitMono h
  let u : D ⟶ 𝟙_ (ModuleCat.{0} (ℚ × ℚ)) := i ≫ inv h
  have hsurj : Function.Surjective u.hom := surjective_of_factors u fun S j hS hj => by
    obtain ⟨f, hf⟩ := hsoc S (j ≫ h) hS inferInstance
    exact ⟨f, by simp [u, ← Category.assoc, hf]⟩
  have : Epi u := (ModuleCat.epi_iff_surjective u).2 hsurj
  have : IsIso u := isIso_of_mono_of_epi u
  have : Simple (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ)) := Simple.of_iso (asIso u).symm
  have hsimple : IsSimpleModule (ℚ × ℚ) (ℚ × ℚ) :=
    (simple_iff_isSimpleModule (M := ℚ × ℚ)).1 this
  rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span (ℚ × ℚ) {((1 : ℚ), (0 : ℚ))}) with h0 | h0
  · have := Submodule.span_singleton_eq_bot.1 h0
    simp [Prod.ext_iff] at this
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h0.symm ▸ Submodule.mem_top : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span (ℚ × ℚ) {((1 : ℚ), (0 : ℚ))})
    simp [Prod.ext_iff] at hc

end NonSimpleSocle

section DualNumbers

open TrivSqZeroExt

/-- The ideal of `ε` is a simple module over the dual numbers. -/
theorem simple_ideal : Simple (ModuleCat.of (DualNumber ℚ)
    (Submodule.span (DualNumber ℚ) {(DualNumber.eps : DualNumber ℚ)})) := by
  let K := Submodule.span (DualNumber ℚ) {(DualNumber.eps : DualNumber ℚ)}
  have hK : IsAtom K := by
    refine ⟨fun h0 => ?_, fun I hI => ?_⟩
    · simpa using congrArg snd (Submodule.span_singleton_eq_bot.1 h0)
    · rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hI.le hx)
      apply hI.not_ge
      rw [Submodule.span_singleton_le_iff_mem]
      have hc : fst c ≠ 0 := fun h0 => hne (by ext <;> simp [smul_eq_mul, h0])
      convert I.smul_mem (inl (fst c)⁻¹) hx using 1
      ext <;> simp [smul_eq_mul, hc]
  have : IsSimpleModule (DualNumber ℚ) K := isSimpleModule_iff_isAtom.2 hK
  exact simple_iff_isSimpleModule.2 this

/-- Example. For the modules over the dual numbers, whose unit is projective and not simple, the
ideal of `ε` is distinguished. -/
theorem isDistinguishedInvertible_dualNumber :
    IsDistinguishedInvertible (ModuleCat.of (DualNumber ℚ)
      (Submodule.span (DualNumber ℚ) {(DualNumber.eps : DualNumber ℚ)})) := by
  let K := Submodule.span (DualNumber ℚ) {(DualNumber.eps : DualNumber ℚ)}
  have hfst : ∀ x ∈ K, fst x = 0 := fun x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp
  have hunit : ∀ (I : Submodule (DualNumber ℚ) (DualNumber ℚ)) (x : DualNumber ℚ), x ∈ I →
      fst x ≠ 0 → (1 : DualNumber ℚ) ∈ I := fun I x hx h => by
    have h1 : (inl (fst x)⁻¹ - inr ((fst x)⁻¹ ^ 2 * snd x) : DualNumber ℚ) • x = 1 := by
      ext <;> simp [smul_eq_mul, h, pow_two]
      field_simp
      ring
    exact h1 ▸ I.smul_mem _ hx
  have := simple_ideal
  have hproj : Projective (𝟙_ (ModuleCat.{0} (DualNumber ℚ))) :=
    (IsProjective.iff_projective (R := DualNumber ℚ) (DualNumber ℚ)).1 inferInstance
  refine of_simple (P := 𝟙_ _) (p := 𝟙 _) ⟨hproj, inferInstance, fun g _ hg => ⟨g, hg, by simp⟩⟩
    (ModuleCat.ofHom K.subtype) inferInstance
    ((ModuleCat.mono_iff_injective _).2 Subtype.val_injective) fun S j hS hj => ?_
  have hker : ∀ v, j.hom v ∈ K := fun v => by
    by_contra hv
    have h0 : fst (j.hom v) ≠ 0 := fun h0 => hv (Submodule.mem_span_singleton.2
      ⟨inl (snd (j.hom v)), TrivSqZeroExt.ext (by simp [smul_eq_mul, h0]) (by simp [smul_eq_mul])⟩)
    have h1 := hunit (LinearMap.range j.hom) _ ⟨v, rfl⟩ h0
    have : Epi j := (ModuleCat.epi_iff_surjective j).2 fun x =>
      LinearMap.mem_range.1 (by
        have := (LinearMap.range j.hom).smul_mem x h1
        simpa [smul_eq_mul] using this)
    have : IsIso j := isIso_of_mono_of_epi j
    have : Simple (ModuleCat.of (DualNumber ℚ) (DualNumber ℚ)) := Simple.of_iso (asIso j).symm
    have := (simple_iff_isSimpleModule (R := DualNumber ℚ) (M := DualNumber ℚ)).1 this
    rcases IsSimpleOrder.eq_bot_or_eq_top K with h2 | h2
    · simpa using congrArg snd (Submodule.span_singleton_eq_bot.1 h2)
    · simpa using hfst 1 (h2.symm ▸ Submodule.mem_top)
  exact ⟨ModuleCat.ofHom (j.hom.codRestrict K hker), rfl⟩

/-- Non-example. The unit of the modules over the dual numbers is not distinguished: it contains
every simple submodule of itself and is not the least one that does. -/
theorem not_isDistinguishedInvertible_dualNumber_unit :
    ¬ IsDistinguishedInvertible (𝟙_ (ModuleCat.{0} (DualNumber ℚ))) := fun h => by
  obtain ⟨P, p, hp, i, hi, hsoc, hmin⟩ := isDistinguishedInvertible_dualNumber
  obtain ⟨Q, q, hq, j, hj, hsocQ, hminQ⟩ := h
  have hP : Projective (𝟙_ (ModuleCat.{0} (DualNumber ℚ))) :=
    (IsProjective.iff_projective (R := DualNumber ℚ) (DualNumber ℚ)).1 inferInstance
  obtain ⟨a, ha, haq⟩ := hq.exists_epi_fac (𝟙 _) hP inferInstance
  have : IsSplitMono a := IsSplitMono.mk' ⟨q, haq⟩
  have : IsIso a := isIso_of_epi_of_isSplitMono a
  obtain ⟨b, hb, hbp⟩ := hp.exists_epi_fac (𝟙 _) hP inferInstance
  have : IsSplitMono b := IsSplitMono.mk' ⟨p, hbp⟩
  have : IsIso b := isIso_of_epi_of_isSplitMono b
  obtain ⟨f, hf⟩ := hminQ _ (i ≫ inv b ≫ a) inferInstance fun S m hS hm => by
    obtain ⟨g, hg⟩ := hsoc S (m ≫ inv a ≫ b) hS inferInstance
    exact ⟨g, by rw [← Category.assoc, hg]; simp⟩
  obtain ⟨t, ht⟩ := hsocQ _ (i ≫ inv b ≫ a) (simple_ideal) inferInstance
  have he : f ≫ t = 𝟙 _ := (cancel_mono j).1 (by rw [Category.assoc, ht, hf, Category.id_comp])
  have h1 := congrArg (fun φ : 𝟙_ (ModuleCat.{0} (DualNumber ℚ)) ⟶ _ => φ.hom (1 : DualNumber ℚ)) he
  have h2 : (DualNumber.eps : DualNumber ℚ) • f.hom (1 : DualNumber ℚ) = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (f.hom (1 : DualNumber ℚ)).2
    refine Subtype.ext ?_
    change (DualNumber.eps : DualNumber ℚ) • ((f.hom (1 : DualNumber ℚ)) : DualNumber ℚ) = 0
    rw [← hc]
    ext <;> simp [smul_eq_mul]
  have h3 := map_smul t.hom (DualNumber.eps : DualNumber ℚ) (f.hom (1 : DualNumber ℚ))
  rw [h2, map_zero] at h3
  have h4 : (0 : DualNumber ℚ) = DualNumber.eps * 1 := by
    refine h3.trans ?_
    exact congrArg ((DualNumber.eps : DualNumber ℚ) • ·) h1
  simpa using congrArg snd h4

end DualNumbers

section Sweedler

open Hopf (Sweedler)

/-- The representations of Sweedler's algebra over `ℚ`. -/
abbrev Rep := Hopf.FDRep ℚ (Sweedler ℚ)

/-- The projective cover of the unit: `g ↦ diag(-1, 1)`, `x ↦ E₁₂`. -/
noncomputable def coverAlg : Sweedler ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun a := !![a.coeffOne - a.coeffG, a.coeffX - a.coeffGX; 0, a.coeffOne + a.coeffG]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The plane with that action. -/
noncomputable abbrev cover : Rep where
  V := Fin 2 → ℚ
  ρ := (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom.comp coverAlg

/-- The matrix of `g` is `diag(-1, 1)`. -/
@[simp] theorem coverAlg_g : coverAlg Sweedler.g = !![-1, 0; 0, 1] := by
  simp [coverAlg]

/-- The matrix of `x` is `E₁₂`. -/
@[simp] theorem coverAlg_x : coverAlg Sweedler.x = !![0, 1; 0, 0] := by
  simp [coverAlg]

/-- The sign character `g ↦ -1`, `x ↦ 0` on the line. -/
noncomputable abbrev sign : Rep where
  V := ℚ
  ρ := (Algebra.ofId ℚ (Module.End ℚ ℚ)).comp Sweedler.signChar

/-- The action of an element on the plane. -/
theorem cover_apply (a : Sweedler ℚ) (v : Fin 2 → ℚ) :
    cover.ρ a v = ![(a.coeffOne - a.coeffG) * v 0 + (a.coeffX - a.coeffGX) * v 1,
      (a.coeffOne + a.coeffG) * v 1] := by
  change ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom.comp coverAlg) a v = _
  ext i
  fin_cases i <;> simp [coverAlg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The action of an element on the sign character. -/
theorem sign_apply (a : Sweedler ℚ) (c : ℚ) : sign.ρ a c = (a.coeffOne - a.coeffG) * c := by
  change ((Algebra.ofId ℚ (Module.End ℚ ℚ)).comp Sweedler.signChar) a c = _
  simp [Algebra.ofId_apply, sub_mul]

/-- The unit acts by the counit. -/
theorem unit_apply (a : Sweedler ℚ) (c : ℚ) :
    (𝟙_ Rep).ρ a c = (a.coeffOne + a.coeffG) * c := by
  change Hopf.trivialRep ℚ (Sweedler ℚ) a c = _
  rw [Hopf.trivialRep_apply, Sweedler.counit_apply]

/-- A linear map that commutes with `g` and `x` is a morphism. -/
theorem isRepHom_of_gen {M N : Rep} (f : M.V →ₗ[ℚ] N.V)
    (hg : ∀ v, f (M.ρ Sweedler.g v) = N.ρ Sweedler.g (f v))
    (hx : ∀ v, f (M.ρ Sweedler.x v) = N.ρ Sweedler.x (f v)) : Hopf.IsRepHom M.ρ N.ρ f := by
  intro a
  have hgx : ∀ v, f (M.ρ Sweedler.gx v) = N.ρ Sweedler.gx (f v) := fun v => by
    rw [← Sweedler.g_mul_x, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg, hx]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Sweedler.eq_sum a]
  simp [hg, hx, hgx]

/-- Epimorphisms of representations are surjective. -/
theorem surjective_of_epi {M N : Rep} (f : M ⟶ N) [Epi f] : Function.Surjective f.1 := by
  let W := LinearMap.range f.1
  have hW : ∀ a, W ≤ W.comap (N.ρ a) := fun a => by
    rintro _ ⟨v, rfl⟩
    exact ⟨M.ρ a v, f.2.apply a v⟩
  let Q : Rep := ⟨N.V ⧸ W, AlgHom.ofLinearMap
    { toFun := fun a => W.mapQ W (N.ρ a) (hW a)
      map_add' := fun a b => Submodule.linearMap_qext _ (by ext; simp)
      map_smul' := fun c a => Submodule.linearMap_qext _ (by ext; simp) }
    (Submodule.linearMap_qext _ (by ext; simp))
    (fun a b => Submodule.linearMap_qext _ (by ext; simp))⟩
  let π : N ⟶ Q := ⟨W.mkQ, fun a => by ext; rfl⟩
  have h : π = 0 := by
    refine (cancel_epi f).1 (Hopf.FDRep.hom_ext (LinearMap.ext fun v => ?_))
    exact (Submodule.Quotient.mk_eq_zero W).2 ⟨v, rfl⟩
  intro w
  exact (Submodule.Quotient.mk_eq_zero W).1 (LinearMap.congr_fun (congrArg Subtype.val h) w)

/-- Injective morphisms are monomorphisms. -/
theorem mono_of_injective {M N : Rep} (f : M ⟶ N) (h : Function.Injective f.1) : Mono f :=
  ⟨fun _ _ huv => Hopf.FDRep.hom_ext (LinearMap.ext fun t =>
    h (LinearMap.congr_fun (congrArg Subtype.val huv) t))⟩

/-- The map of the plane onto the unit. -/
noncomputable def coverπ : cover ⟶ 𝟙_ Rep :=
  ⟨(LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ), isRepHom_of_gen
    (M := cover) (N := 𝟙_ Rep) (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
    (fun (v : Fin 2 → ℚ) => by
      change cover.ρ Sweedler.g v 1 = (𝟙_ Rep).ρ Sweedler.g (v 1)
      rw [unit_apply]; simp [Matrix.vecHead, Matrix.vecTail])
    (fun (v : Fin 2 → ℚ) => by
      change cover.ρ Sweedler.x v 1 = (𝟙_ Rep).ρ Sweedler.x (v 1)
      rw [unit_apply]; simp [Matrix.vecHead, Matrix.vecTail])⟩

/-- The plane is projective. -/
theorem projective_cover : Projective cover := by
  refine ⟨fun {R Q} f e _ => ?_⟩
  obtain ⟨v, hv⟩ := surjective_of_epi e (f.1 ![0, 1])
  let v' : R.V := (2⁻¹ : ℚ) • (v + R.ρ Sweedler.g v)
  have hgv : R.ρ Sweedler.g v' = v' := by
    simp only [v', map_smul, map_add, ← Module.End.mul_apply, ← map_mul, Sweedler.g_mul_g]
    simp [add_comm]
  have hgxv : R.ρ Sweedler.g (R.ρ Sweedler.x v') = -R.ρ Sweedler.x v' := by
    conv_rhs => rw [← hgv, ← Module.End.mul_apply, ← map_mul, Sweedler.x_mul_g]
    rw [← Module.End.mul_apply, ← map_mul, Sweedler.g_mul_x]
    simp
  have hxxv : R.ρ Sweedler.x (R.ρ Sweedler.x v') = 0 := by
    rw [← Module.End.mul_apply, ← map_mul, Sweedler.x_mul_x]
    simp
  let l : (Fin 2 → ℚ) →ₗ[ℚ] R.V :=
    (LinearMap.proj 0).smulRight (R.ρ Sweedler.x v') + (LinearMap.proj 1).smulRight v'
  have hev : e.1 v' = f.1 ![0, 1] := by
    have h1 : Q.ρ Sweedler.g (f.1 ![0, 1]) = f.1 ![0, 1] := by
      rw [← f.2.apply]
      congr 1
      rw [cover_apply]
      ext i; fin_cases i <;> simp
    simp only [v', map_smul, map_add, e.2.apply, hv, h1, ← two_smul ℚ, smul_smul]
    norm_num
  refine ⟨⟨l, isRepHom_of_gen _ (fun w => ?_) (fun w => ?_)⟩,
    Hopf.FDRep.hom_ext (LinearMap.ext fun w => ?_)⟩
  · simp [l, hgxv, hgv, Matrix.vecHead, Matrix.vecTail]
  · simp [l, hxxv, Matrix.vecHead, Matrix.vecTail]
  · change e.1 (l w) = f.1 w
    have h0 : f.1 ![1, 0] = Q.ρ Sweedler.x (f.1 ![0, 1]) := by
      rw [← f.2.apply]
      congr 1
      rw [cover_apply]
      ext i; fin_cases i <;> simp
    have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    conv_rhs => rw [hw, map_add, map_smul, map_smul, h0]
    simp [l, e.2.apply, hev]

/-- The plane is a projective cover of the unit. -/
theorem isUniversalProjectiveCover_coverπ : IsUniversalProjectiveCover coverπ := by
  have hπ : Epi coverπ := ⟨fun u v h => Hopf.FDRep.hom_ext (LinearMap.ext fun (c : ℚ) => by
    simpa [coverπ, Hopf.FDRep.comp_val] using
      LinearMap.congr_fun (congrArg Subtype.val h) (![0, c] : Fin 2 → ℚ))⟩
  refine ⟨projective_cover, hπ, fun {Q} q hQ hq => ?_⟩
  let h : Q ⟶ cover := Projective.factorThru q coverπ
  have hh : h ≫ coverπ = q := Projective.factorThru_comp _ _
  obtain ⟨v, hv⟩ := surjective_of_epi q (1 : ℚ)
  have h1 : ∀ w, (h.1 w) 1 = q.1 w := fun w => by rw [← hh]; rfl
  let v' : Q.V := (2⁻¹ : ℚ) • (v + Q.ρ Sweedler.g v)
  have hgv : Q.ρ Sweedler.g v' = v' := by
    simp only [v', map_smul, map_add, ← Module.End.mul_apply, ← map_mul, Sweedler.g_mul_g]
    simp [add_comm]
  have hc1 : (h.1 v') 1 = 1 := by
    rw [h1]
    simp only [v', map_smul, map_add, q.2.apply, hv, unit_apply]
    norm_num
  have hc0 : (h.1 v') 0 = 0 := by
    have := congrFun ((h.2.apply Sweedler.g v').symm.trans (congrArg h.1 hgv)) 0
    simp [Matrix.vecHead, Matrix.vecTail] at this
    linarith
  have hx : h.1 (Q.ρ Sweedler.x v') = ![1, 0] := by
    rw [h.2.apply, cover_apply]
    simp [hc1]
  refine ⟨h, ⟨fun u u' huv => Hopf.FDRep.hom_ext (LinearMap.ext fun w => ?_)⟩, hh⟩
  have hsurj : h.1 (w 0 • Q.ρ Sweedler.x v' + w 1 • v') = w := by
    ext i
    fin_cases i <;> simp [map_add, map_smul, hx, hc0, hc1]
  rw [← hsurj]
  exact LinearMap.congr_fun (congrArg Subtype.val huv) _

/-- The sign character is simple. -/
theorem simple_sign : Simple sign := by
  refine ⟨fun {Y} f _ => ⟨fun hiso h0 => ?_, fun hf => ?_⟩⟩
  · subst h0
    have h1 : 𝟙 sign = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ sign), comp_zero]
    simpa [Hopf.FDRep.id_val, Hopf.FDRep.zero_val] using
      LinearMap.congr_fun (congrArg Subtype.val h1) (1 : ℚ)
  · obtain ⟨y, hy⟩ : ∃ y, f.1 y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf (Hopf.FDRep.hom_ext (LinearMap.ext hcon))
    have hsurj : Function.Surjective f.1 := fun (c : ℚ) =>
      ⟨(c / f.1 y) • y, by rw [map_smul]; exact div_mul_cancel₀ c hy⟩
    have hinj : Function.Injective f.1 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      let K : Rep := ⟨LinearMap.ker f.1, AlgHom.ofLinearMap
        { toFun := fun a => (Y.ρ a).restrict fun u (hu : f.1 u = 0) => by
            change f.1 (Y.ρ a u) = 0
            rw [f.2.apply, hu, map_zero]
          map_add' := fun a b => by ext; simp; rfl
          map_smul' := fun c a => by ext; simp; rfl }
        (by ext; simp) (fun a b => by ext; simp; rfl)⟩
      let ι : K ⟶ Y := ⟨(LinearMap.ker f.1).subtype, fun a => by ext; rfl⟩
      have hz : ι = 0 := (cancel_mono f).1
        (by rw [zero_comp]; exact Hopf.FDRep.hom_ext (LinearMap.ext fun u => u.2))
      exact LinearMap.congr_fun (congrArg Subtype.val hz) ⟨w, hw⟩
    exact ⟨(Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.1 ⟨hinj, hsurj⟩) f.2).inv,
      (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.1 ⟨hinj, hsurj⟩) f.2).hom_inv_id,
      (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.1 ⟨hinj, hsurj⟩) f.2).inv_hom_id⟩

/-- The line of the first coordinate in the plane. -/
noncomputable def signι : sign ⟶ cover :=
  ⟨(LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight ![1, 0], isRepHom_of_gen (M := sign) (N := cover)
    ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight ![1, 0])
    (fun (c : ℚ) => by
      change (sign.ρ Sweedler.g c : ℚ) • ![1, 0] = cover.ρ Sweedler.g (c • ![1, 0])
      rw [sign_apply, cover_apply]; ext i; fin_cases i <;> simp)
    (fun (c : ℚ) => by
      change (sign.ρ Sweedler.x c : ℚ) • ![1, 0] = cover.ρ Sweedler.x (c • ![1, 0])
      rw [sign_apply, cover_apply]; ext i; fin_cases i <;> simp)⟩

/-- Example, and value. For Sweedler's algebra the sign character is the distinguished invertible
object. -/
theorem isDistinguishedInvertible_sign : IsDistinguishedInvertible sign := by
  refine of_simple isUniversalProjectiveCover_coverπ signι simple_sign
    (mono_of_injective _ fun a b h => ?_) fun S j hS hj => ?_
  · simpa [signι] using congrFun h 0
  let W : Submodule ℚ S.V := LinearMap.ker ((LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) ∘ₗ j.1)
  have hmem : ∀ {u : S.V}, u ∈ W ↔ j.1 u 1 = 0 := Iff.rfl
  have hstab : ∀ a, W ≤ W.comap (S.ρ a) := fun a u hu => by
    rw [Submodule.mem_comap, hmem, j.2.apply, cover_apply]
    simp [hmem.1 hu]
  let K : Rep := ⟨W, AlgHom.ofLinearMap
    { toFun := fun a => (S.ρ a).restrict fun u hu => hstab a hu
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
    (by ext; simp) (fun a b => by ext; simp)⟩
  let ι : K ⟶ S := ⟨W.subtype, fun a => by ext; rfl⟩
  have : Mono ι := mono_of_injective _ Subtype.val_injective
  have hx : ∀ u, S.ρ Sweedler.x u ∈ W := fun u => by
    rw [hmem, j.2.apply, cover_apply]
    simp
  have hne : ι ≠ 0 := by
    intro h0
    have hz : ∀ u ∈ W, u = 0 := fun u hu =>
      LinearMap.congr_fun (congrArg Subtype.val h0) ⟨u, hu⟩
    have hall : ∀ u : S.V, u = 0 := fun u => by
      have h2 := congrFun (congrArg j.1 (hz _ (hx u))) 0
      rw [j.2.apply, cover_apply] at h2
      simp at h2
      exact hz u (hmem.2 h2)
    exact Simple.not_isZero S ((IsZero.iff_id_eq_zero S).2
      (Hopf.FDRep.hom_ext (LinearMap.ext fun u => by simp [Hopf.FDRep.id_val, hall u])))
  have := isIso_of_mono_of_nonzero hne
  have hker : ∀ u, j.1 u 1 = 0 := fun u => by
    have hu : ι.1 ((inv ι).1 u) = u :=
      LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id ι)) u
    exact hu ▸ hmem.1 ((inv ι).1 u).2
  refine ⟨⟨(LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) ∘ₗ j.1, isRepHom_of_gen _
    (fun u => ?_) (fun u => ?_)⟩, Hopf.FDRep.hom_ext (LinearMap.ext fun u => ?_)⟩
  · change j.1 (S.ρ Sweedler.g u) 0 = sign.ρ Sweedler.g (j.1 u 0)
    rw [j.2.apply, cover_apply, sign_apply]
    simp [hker u]
  · change j.1 (S.ρ Sweedler.x u) 0 = sign.ρ Sweedler.x (j.1 u 0)
    rw [j.2.apply, cover_apply, sign_apply]
    simp [hker u]
  · ext i
    fin_cases i <;> simp [signι, Hopf.FDRep.comp_val, hker u]

/-- Non-example. The unit, which is the top of its projective cover, is not distinguished for
Sweedler's algebra. -/
theorem not_isDistinguishedInvertible_unit : ¬ IsDistinguishedInvertible (𝟙_ Rep) := fun h => by
  obtain ⟨e⟩ := nonempty_iso ℚ (fun X Y => inferInstance) h isDistinguishedInvertible_sign
  have h1 := e.hom.2.apply Sweedler.g (1 : ℚ)
  rw [unit_apply] at h1
  simp [Algebra.ofId_apply] at h1
  have h2 : e.inv.1 (e.hom.1 (1 : ℚ)) = (1 : ℚ) :=
    LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) (1 : ℚ)
  have h3 : e.hom.1 (1 : ℚ) = (0 : ℚ) := by linarith
  rw [h3, map_zero] at h2
  exact absurd (congrArg Rat.num h2) Int.zero_ne_one

/-- Non-example. The projective cover itself is not distinguished: the socle is a proper part
of it. -/
theorem not_isDistinguishedInvertible_cover : ¬ IsDistinguishedInvertible cover := fun h => by
  obtain ⟨e⟩ := nonempty_iso ℚ (fun X Y => inferInstance) h isDistinguishedInvertible_sign
  have h1 : Module.finrank ℚ (Fin 2 → ℚ) = Module.finrank ℚ ℚ :=
    LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap e.hom.1 e.inv.1
      (congrArg Subtype.val e.inv_hom_id) (congrArg Subtype.val e.hom_inv_id))
  simp at h1

end Sweedler

end TensorCat.DistinguishedInvertibleSanity
