import Canon.Published3.TambaraYamagami.Grading
import Canon.Lemmas.TambaraYamagami.GroupOfSimples
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.TambaraYamagami.Basic.Sanity
import Canon.TensorCat.UniversalGrading

/-!
# Tests of the grading of the Tambara–Yamagami categories

* Degrees: the objects `a` have the trivial degree and `m` has the other one; for a non-trivial
  group a simple object has the trivial degree exactly when it is invertible.
* Components: a simple object is homogeneous of its degree; an object has the trivial degree exactly
  when it has no non-zero morphism from `m`, and the other degree exactly when it has none from the
  objects `a`. The simple objects of the trivial component form the group `A`, and `m` is the only
  simple object of the other component.
* The grading is universal: it is faithful, and every faithful grading comes from it.
-/

namespace Published3.TambaraYamagami

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open _root_.TambaraYamagami (Datum TY isFusion realization realization_isUnital fusion)

universe u v w

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

attribute [local instance] isFusion

/-! ### Degrees -/

/-- Value. The objects `a` have the trivial degree. -/
theorem degree_some (d : Datum k A) (a : A) :
    (degree d).deg (SimpleClass.mk (simpleObj d (some a))) = 1 :=
  if_neg fun h => Option.some_ne_none a (mk_simpleObj_injective d h)

/-- Value. The object `m` has the non-trivial degree. -/
theorem degree_none (d : Datum k A) :
    (degree d).deg (SimpleClass.mk (simpleObj d none)) = Multiplicative.ofAdd 1 :=
  if_pos rfl

/-- Property. For a non-trivial group a simple object has the trivial degree exactly when it is
invertible. -/
theorem degree_eq_one_iff_isInvertible [Nontrivial A] (d : Datum k A) (X : (TY d).1) [Simple X] :
    (degree d).deg (SimpleClass.mk X) = 1 ↔ IsInvertible X := by
  rw [_root_.TambaraYamagami.TY.isInvertible_iff_not_iso_obj_none d X]
  constructor
  · rintro h ⟨e⟩
    have h1 : SimpleClass.mk X = SimpleClass.mk (simpleObj d none) :=
      (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e⟩
    rw [h1, degree_none] at h
    exact absurd h (by decide)
  · intro h
    exact if_neg fun h1 => h ((SimpleClass.mk_eq_mk_iff X (simpleObj d none)).1 h1)

/-! ### Components -/

/-- Property. A simple object is homogeneous exactly of its degree. -/
theorem component_iff_degree (d : Datum k A) (g : Multiplicative (ZMod 2)) (X : (TY d).1) [Simple X] :
    (grading d).component g X ↔ (degree d).deg (SimpleClass.mk X) = g := by
  have := IsLocallyFinite.hasKernels k (TY d).1
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  constructor
  · intro h
    exact h _ ⟨e.hom, fun h0 => id_nonzero X (by rw [← e.inv_hom_id, h0, comp_zero])⟩
  · rintro h a ⟨f, hf⟩
    have : IsIso f := isIso_of_hom_simple hf
    rwa [← (SimpleClass.mk_eq_mk_iff a.out X).2 ⟨asIso f⟩, SimpleClass.mk_out] at h

/-- Property. An object has the trivial degree exactly when it has no non-zero morphism from `m`. -/
theorem component_one_iff (d : Datum k A) (X : (TY d).1) :
    (grading d).component 1 X ↔ ∀ f : simpleObj d none ⟶ X, f = 0 := by
  constructor
  · intro h f
    by_contra hf
    have h1 := (grading d).eq_of_hom_ne_zero
      ((component_iff_degree d _ (simpleObj d none)).2 (degree_none d)) h hf
    exact absurd h1 (by decide)
  · rintro h a ⟨f, hf⟩
    refine if_neg fun ha => hf ?_
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (simpleObj d none)
    subst ha
    rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, h (e.inv ≫ f), comp_zero]

/-- Property. An object has the non-trivial degree exactly when it has no non-zero morphism from the
objects `a`. -/
theorem component_ofAdd_one_iff (d : Datum k A) (X : (TY d).1) :
    (grading d).component (Multiplicative.ofAdd 1) X ↔
      ∀ (a : A) (f : simpleObj d (some a) ⟶ X), f = 0 := by
  constructor
  · intro h a f
    by_contra hf
    have h1 := (grading d).eq_of_hom_ne_zero
      ((component_iff_degree d _ (simpleObj d (some a))).2 (degree_some d a)) h hf
    exact absurd h1 (by decide)
  · rintro h b ⟨f, hf⟩
    obtain ⟨s, hs⟩ := exists_mk_eq d b.out
    rw [SimpleClass.mk_out] at hs
    rcases s with _ | a
    · exact hs ▸ degree_none d
    · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (simpleObj d (some a))
      subst hs
      refine absurd ?_ hf
      rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, h a (e.inv ≫ f), comp_zero]

/-- Example. The simple objects of the trivial component form the group `A`: the component is
pointed, and the objects `a` are its simple objects, once each up to isomorphism, with `a ⊗ b ≅ ab`.
-/
theorem isGroupOfSimples_component_one (d : Datum k A) :
    IsGroupOfSimples fun a : A =>
      (⟨simpleObj d (some a), (component_iff_degree d 1 _).2 (degree_some d a)⟩ :
        ((grading d).component 1).FullSubcategory) := by
  refine Grading.isGroupOfSimples_of_labelling k (grading d) (IsFusion.simple_unit k _)
    (fun a => simpleObj d (some a))
    (fun a => ⟨(component_iff_degree d 1 _).2 (degree_some d a), simple_simpleObj d _⟩)
    (fun X hX _ => ?_) fun a b => ?_
  · obtain ⟨s, hs⟩ := exists_mk_eq d X
    rw [component_iff_degree, hs] at hX
    rcases s with _ | a
    · exact absurd ((degree_none d).symm.trans hX) (by decide)
    · refine ⟨a, (SimpleClass.mk_eq_mk_iff _ _).1 hs, fun b hb => ?_⟩
      exact (Option.some_injective _ (mk_simpleObj_injective d
        (hs.symm.trans ((SimpleClass.mk_eq_mk_iff _ _).2 hb)))).symm
  · obtain ⟨e⟩ := _root_.TambaraYamagami.TY.tensor_some_some d a b
    exact ⟨e.symm⟩

/-- Example. The object `m` is the only simple object of the non-trivial component. -/
theorem nonempty_iso_of_component (d : Datum k A) (X : (TY d).1) [Simple X]
    (hX : (grading d).component (Multiplicative.ofAdd 1) X) : Nonempty (X ≅ simpleObj d none) := by
  obtain ⟨s, hs⟩ := exists_mk_eq d X
  rw [component_iff_degree, hs] at hX
  rcases s with _ | a
  · exact (SimpleClass.mk_eq_mk_iff _ _).1 hs
  · exact absurd ((degree_some d a).symm.trans hX) (by decide)

/-! ### The universal grading -/

/-- Property. The grading is universal: both components are non-zero, and every faithful grading of
`TY d` by a group comes from it by a unique homomorphism. -/
theorem grading_isUniversal (d : Datum k A) : (grading d).IsUniversal := by
  have := IsLocallyFinite.hasKernels k (TY d).1
  have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have hgg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  refine ⟨fun g => ?_, fun G _ δ _ => ?_⟩
  · rcases hcases g with rfl | rfl
    · exact ⟨simpleObj d (some 1), (component_iff_degree d _ _).2 (degree_some d 1),
        Simple.not_isZero _⟩
    · exact ⟨simpleObj d none, (component_iff_degree d _ _).2 (degree_none d), Simple.not_isZero _⟩
  obtain ⟨h, hm⟩ := δ.exists_component_of_simple (simpleObj d none)
  obtain ⟨ι, π, h1, -, -⟩ := _root_.TambaraYamagami.TY.tensor_none_none d
  have ha : ∀ a, δ.component (h * h) (simpleObj d (some a)) := fun a =>
    δ.of_retract (ι a) (π a) (h1 a) (δ.tensor_mem hm hm)
  have hh : h * h = 1 :=
    δ.eq_of_mem_of_mem (Simple.not_isZero (simpleObj d (some 1))) (ha 1) δ.unit_mem
  rw [hh] at ha
  refine ⟨MonoidHom.mk' (fun x => if x = 1 then 1 else h) fun x y => ?_, fun u X hX => ?_,
    fun π' hπ' => MonoidHom.ext fun x => ?_⟩
  · rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl <;> simp [hgg, hg, hh]
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    refine δ.of_iso e.symm (δ.biproduct_mem _ b hb fun i => ?_)
    have := hS i
    have hi := (component_iff_degree d u (S i)).1
      ((grading d).of_retract (b.ι i ≫ e.inv) (e.hom ≫ b.π i) (by simp) hX)
    obtain ⟨s, hs⟩ := exists_mk_eq d (S i)
    obtain ⟨φ⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hs
    refine δ.of_iso φ.symm ?_
    rw [← hi, hs]
    rcases s with _ | a
    · rw [degree_none]
      exact hm
    · rw [degree_some]
      exact ha a
  · rcases hcases x with rfl | rfl
    · simp
    · exact δ.eq_of_mem_of_mem (Simple.not_isZero (simpleObj d none))
        (hπ' _ _ ((component_iff_degree d _ _).2 (degree_none d))) hm

end Published3.TambaraYamagami
