import Canon.Published3.TambaraYamagami.Labelling
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Canon.Published3.TambaraYamagami.Grading.Sanity

/-!
# Tests of the labelled extensions of Tambara–Yamagami type

* Examples: the objects `a` and `m` of `TY(A, χ, τ)`; not with `m` replaced by another simple
  object, and not for the trivial grading.
* In a fusion category the objects `I a` and `M` are all the simple objects, and their fusion rules
  are those of Tambara and Yamagami: `I a ⊗ M ≅ M ≅ M ⊗ I a`, and `M ⊗ M` contains each `I a` once
  and no other simple object. So `M` is invertible only for the trivial group.
* The fusion categories with such a labelling are those with a pointed trivial component and a
  single simple object in the other component.
-/

namespace Published3.TambaraYamagami

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module
open _root_.TambaraYamagami (Datum TY isFusion)

universe w w' uA v u

attribute [local instance] isFusion

/-! ### Examples -/

section Examples

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- Example. The objects `a` and `m` label the simple objects of the Tambara–Yamagami category. -/
theorem isLabelling_grading (d : Datum k A) :
    IsLabelling (grading d) (fun a => simpleObj d (some a)) (simpleObj d none) := by
  refine ⟨by simp, fun g hg X hX => ?_, inferInstance,
    ⟨_, isGroupOfSimples_component_one d, fun _ => rfl⟩⟩
  have hg' : g = Multiplicative.ofAdd 1 := by
    revert g
    decide
  subst hg'
  refine ⟨fun h => nonempty_iso_of_component d X h, fun ⟨e⟩ => ?_⟩
  exact (grading d).of_iso e.symm ((component_iff_degree d _ _).2 (degree_none d))

/-- Non-example. The object `m` cannot be replaced by one of the objects `a`. -/
theorem not_isLabelling_some (d : Datum k A) (a : A) :
    ¬ IsLabelling (grading d) (fun a => simpleObj d (some a)) (simpleObj d (some a)) := by
  intro h
  have h1 := (h.component_iff (Multiplicative.ofAdd 1) (by decide) (simpleObj d (some a))
    inferInstance).2 ⟨Iso.refl _⟩
  rw [component_iff_degree, degree_some] at h1
  exact absurd h1 (by decide)

end Examples

/-! ### The simple objects -/

section Simples

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C} {A : Type uA} [Group A] {I : A → C} {M : C}

/-- Property. The objects `I a` have degree `1`. -/
theorem IsLabelling.component_one (h : IsLabelling γ I M) (a : A) : γ.component 1 (I a) := by
  obtain ⟨x, -, hx⟩ := h.isGroupOfSimples
  exact hx a ▸ (x a).property

/-- Property. There is one degree `g` other than `1`, and it is the degree of `M`. -/
theorem IsLabelling.existsUnique_component (h : IsLabelling γ I M) :
    ∃! g : G, g ≠ 1 ∧ γ.component g M := by
  obtain ⟨g, hg, huniq⟩ := (Nat.card_eq_two_iff' (1 : G)).1 h.card_eq_two
  exact ⟨g, ⟨hg, (h.component_iff g hg M h.simple).2 ⟨Iso.refl M⟩⟩, fun g' hg' => huniq g' hg'.1⟩

/-- Property. The objects `I a` are not isomorphic to `M`. -/
theorem IsLabelling.isEmpty_iso (h : IsLabelling γ I M) (a : A) : IsEmpty (I a ≅ M) := by
  obtain ⟨g, ⟨hg, hM⟩, -⟩ := h.existsUnique_component
  have := h.simple
  exact ⟨fun e => Simple.not_isZero M
    (γ.isZero_of_mem_of_mem hg hM (γ.of_iso e (h.component_one a)))⟩

/-- Non-example. A grading in which all objects have degree `1` has no such labelling. -/
theorem not_isLabelling_of_component_one (hγ : ∀ X, γ.component 1 X) : ¬ IsLabelling γ I M := by
  intro h
  obtain ⟨g, ⟨hg, hM⟩, -⟩ := h.existsUnique_component
  have := h.simple
  exact Simple.not_isZero M (γ.isZero_of_mem_of_mem hg hM (hγ M))

end Simples

/-! ### Fusion categories -/

section Fusion

variable (k : Type w') [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {γ : Grading G C} {A : Type uA} [Group A]
  {I : A → C} {M : C}

include k in
/-- Property. The objects `I a` are simple. -/
theorem IsLabelling.simple_I (h : IsLabelling γ I M) (a : A) : Simple (I a) := by
  obtain ⟨x, hx, hI⟩ := h.isGroupOfSimples
  rw [← hI a]
  exact (SemisimpleAbelian.simple_fullSubcategory_iff k (γ.component 1) (x a)).1 (hx.simple a)

omit [Field k] [Linear k C] [IsFusion k C] in
/-- Property. The objects `I a` are invertible. -/
theorem IsLabelling.isInvertible_I (h : IsLabelling γ I M) (a : A) : IsInvertible (I a) := by
  obtain ⟨x, hx, hI⟩ := h.isGroupOfSimples
  rw [← hI a]
  exact (hx.isPointed (x a) (hx.simple a)).map (γ.component 1).ι

include k in
/-- Property. Every simple object is one of the objects `I a`, for exactly one `a`, or `M`. -/
theorem IsLabelling.exists_iso (h : IsLabelling γ I M) (X : C) [Simple X] :
    (∃! a, Nonempty (X ≅ I a)) ∨ Nonempty (X ≅ M) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨g, hg⟩ := γ.exists_component_of_simple X
  by_cases h1 : g = 1
  · subst h1
    obtain ⟨x, hx, hI⟩ := h.isGroupOfSimples
    obtain ⟨a, ⟨e⟩, huniq⟩ := hx.2.1 ⟨X, hg⟩
      ((SemisimpleAbelian.simple_fullSubcategory_iff k (γ.component 1) ⟨X, hg⟩).2 ‹_›)
    refine .inl ⟨a, ⟨(γ.component 1).ι.mapIso e ≪≫ eqToIso (hI a)⟩, fun b ⟨f⟩ => huniq b ?_⟩
    exact ⟨(γ.component 1).isoMk (f ≪≫ eqToIso (hI b).symm)⟩
  · exact .inr ((h.component_iff g h1 X ‹_›).1 hg)

variable [IsAlgClosed k]

include k in
/-- Property. `I a ⊗ M ≅ M`. -/
theorem IsLabelling.tensor_left (h : IsLabelling γ I M) (a : A) : Nonempty (I a ⊗ M ≅ M) := by
  obtain ⟨g, ⟨hg, hM⟩, -⟩ := h.existsUnique_component
  have := h.simple
  refine (h.component_iff g hg _ ((h.isInvertible_I a).simple_tensor_left k M)).1 ?_
  simpa using γ.tensor_mem (h.component_one a) hM

include k in
/-- Property. `M ⊗ I a ≅ M`. -/
theorem IsLabelling.tensor_right (h : IsLabelling γ I M) (a : A) : Nonempty (M ⊗ I a ≅ M) := by
  obtain ⟨g, ⟨hg, hM⟩, -⟩ := h.existsUnique_component
  have := h.simple
  refine (h.component_iff g hg _ ((h.isInvertible_I a).simple_tensor_right k M)).1 ?_
  simpa using γ.tensor_mem hM (h.component_one a)

include k in
/-- Property. The object `M ⊗ M` contains each of the objects `I a` once, and it does not contain
`M`. -/
theorem IsLabelling.finrank_tensor_self (h : IsLabelling γ I M) :
    (∀ a, finrank k (I a ⟶ M ⊗ M) = 1) ∧ finrank k (M ⟶ M ⊗ M) = 0 := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨g, hg, huniq⟩ := (Nat.card_eq_two_iff' (1 : G)).1 h.card_eq_two
  have := h.simple
  have hM : γ.component g M := (h.component_iff g hg M h.simple).2 ⟨Iso.refl M⟩
  have hgg : g * g = 1 := by
    by_contra h1
    exact hg (mul_eq_left.1 (huniq _ h1))
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
    have : Simple (ᘁM : C) := simple_of_exactPairing_right k (ᘁM : C) M
    obtain ⟨g', hg'⟩ := γ.exists_component_of_simple (ᘁM : C)
    have h1 : g' ≠ 1 := by
      rintro rfl
      have h2 := finrank_unit_hom_tensor_dual k (ᘁM : C) M
      have := Module.nontrivial_of_finrank_pos (h2 ▸ one_pos)
      obtain ⟨f, hf⟩ := exists_ne (0 : 𝟙_ C ⟶ (ᘁM : C) ⊗ M)
      exact hf (γ.eq_zero_of_ne hg.symm γ.unit_mem (one_mul g ▸ γ.tensor_mem hg' hM) f)
    obtain ⟨e⟩ := (h.component_iff g' h1 _ ((h.isInvertible_I a).simple_tensor_left k (ᘁM : C))).1 <|
      one_mul g' ▸ γ.tensor_mem (h.component_one a) hg'
    rw [finrank_hom_tensor_eq_finrank_hom_tensor_dual k M M (ᘁM : C) (I a),
      (Linear.homCongr k (Iso.refl M) e).finrank_eq]
    have := IsLocallyFinite.finite_hom (k := k) M M
    exact finrank_endomorphism_simple_eq_one k M
  · have : Subsingleton (M ⟶ M ⊗ M) :=
      ⟨fun f f' => (γ.eq_zero_of_ne hg hM (hgg ▸ γ.tensor_mem hM hM) f).trans
        (γ.eq_zero_of_ne hg hM (hgg ▸ γ.tensor_mem hM hM) f').symm⟩
    exact finrank_zero_of_subsingleton

include k in
/-- Property. The object `M` is invertible only when the group `A` is trivial. -/
theorem IsLabelling.subsingleton_of_isInvertible (h : IsLabelling γ I M) (hM : IsInvertible M) :
    Subsingleton A := by
  have := IsLocallyFinite.hasKernels k C
  have := h.simple
  have := hM.simple_tensor_left k M
  have hiso (a : A) : Nonempty (M ⊗ M ≅ I a) := by
    have := h.simple_I k a
    have := Module.nontrivial_of_finrank_pos (((h.finrank_tensor_self k).1 a).symm ▸ one_pos)
    obtain ⟨f, hf⟩ := exists_ne (0 : I a ⟶ M ⊗ M)
    have := isIso_of_hom_simple hf
    exact ⟨(asIso f).symm⟩
  rcases h.exists_iso k (M ⊗ M) with ⟨a, -, ha⟩ | ⟨⟨e⟩⟩
  · exact ⟨fun b c => (ha b (hiso b)).trans (ha c (hiso c)).symm⟩
  · exact ((h.isEmpty_iso 1).false ((hiso 1).some.symm ≪≫ e)).elim

include k in
/-- Characterisation. The fusion categories with such a labelling are those of the classification of
Tambara and Yamagami: the trivial component is pointed, and the other component has exactly one
simple object. -/
theorem exists_isLabelling_iff (γ : Grading (Multiplicative (ZMod 2)) C) :
    (∃ (A : Type u) (_ : Group A) (I : A → C) (M : C), IsLabelling γ I M) ↔
      IsPointed (γ.component 1).FullSubcategory ∧
        ∃ M : C, γ.component (Multiplicative.ofAdd 1) M ∧ Simple M ∧
          ∀ N : C, γ.component (Multiplicative.ofAdd 1) N → Simple N → Nonempty (N ≅ M) := by
  constructor
  · rintro ⟨A, _, I, M, h⟩
    obtain ⟨x, hx, -⟩ := h.isGroupOfSimples
    have h1 := h.component_iff (Multiplicative.ofAdd 1) (by decide)
    exact ⟨hx.isPointed, M, (h1 M h.simple).2 ⟨Iso.refl M⟩, h.simple, fun N hN hs => (h1 N hs).1 hN⟩
  · rintro ⟨hp, M, hM, hs, hN⟩
    have : IsFusion k (γ.component 1).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
    have := SimpleClass.finite_of_isFiniteAbelian k (γ.component 1).FullSubcategory
    obtain ⟨x, hx⟩ := hp.exists_isGroupOfSimples (IsFusion.simple_unit k _)
    refine ⟨_, inferInstance, fun a => (x a).obj, M, by simp, fun g hg X hX => ?_, hs,
      x, hx, fun _ => rfl⟩
    have hg' : g = Multiplicative.ofAdd 1 := by
      revert g
      decide
    subst hg'
    exact ⟨fun h => hN X h hX, fun ⟨e⟩ => γ.of_iso e.symm hM⟩

end Fusion

end Published3.TambaraYamagami
