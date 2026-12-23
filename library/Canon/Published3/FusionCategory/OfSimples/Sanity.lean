import Canon.Published3.FusionCategory.OfSimples
import Canon.Lemmas.Links3.FusionCategory.UnitClass
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SubcategoryModels
import Canon.Lemmas.TensorCat.SubcategoryRep

/-!
# Tests of the fusion subcategory with given simple objects

The simple objects and the direct sums of the subcategory; every fusion subcategory is obtained in
this way; the class of the unit object alone gives the multiples of the unit object; and the
representations of the group `{1, -1}`.
-/

namespace Published3.FusionSubcategoryOfSimplesSanity

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {S : Set (SimpleClass C)}
  (hone : SimpleClass.unit k C ∈ S)
  (hmul : ∀ a b c : SimpleClass C, a ∈ S → b ∈ S → fusionCoeff k a.out b.out c.out ≠ 0 → c ∈ S)

/-- A simple object belongs to the subcategory if and only if its class is in `S`. -/
theorem obj_iff_of_simple (X : C) [Simple X] :
    (fusionSubcategoryOfSimples k hone hmul).obj X ↔ SimpleClass.mk X ∈ S := by
  let := IsLocallyFinite.toAbelian k C
  refine (simpleSubquotientsIn_iff k).trans ⟨fun h => h X (𝟙 X) (id_nonzero X), ?_⟩
  intro h Z _ f hf
  have := isIso_of_hom_simple hf
  rwa [(SimpleClass.mk_eq_mk_iff Z X).2 ⟨asIso f⟩]

/-- The objects of the subcategory are the finite direct sums of simple objects of `S`. -/
theorem obj_iff_exists_bicone (X : C) : (fusionSubcategoryOfSimples k hone hmul).obj X ↔
    ∃ (n : ℕ) (a : Fin n → SimpleClass C) (b : Bicone fun i => (a i).out),
      b.pt = X ∧ Nonempty b.IsBilimit ∧ ∀ i, a i ∈ S := by
  let := IsLocallyFinite.toAbelian k C
  constructor
  · intro h
    obtain ⟨D⟩ := nonempty_decomposition_out k X
    obtain ⟨b, hb, hb'⟩ := D.exists_bicone
    refine ⟨D.n, D.idx, b, hb, hb', fun i => ?_⟩
    have h1 := (simpleSubquotientsIn_iff k).1 h (D.idx i).out (D.ι i) fun h0 =>
      id_nonzero (D.idx i).out (by rw [← D.ι_π i, h0, zero_comp])
    rwa [SimpleClass.mk_out] at h1
  · rintro ⟨n, a, b, rfl, ⟨hb⟩, ha⟩
    have := (fusionSubcategoryOfSimples k hone hmul).isFusionSubcategory
    have := IsFusionSubcategory.isThickMonoidal k (fusionSubcategoryOfSimples k hone hmul).obj
    refine IsThickMonoidal.prop_of_bicone _ b hb fun i => ?_
    rw [obj_iff_of_simple, SimpleClass.mk_out]
    exact ha i

end General

section AlgClosed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Over an algebraically closed field every fusion subcategory is the one given by its simple
objects. -/
theorem exists_eq (K : FusionSubcategory k C) :
    ∃ (hone : SimpleClass.unit k C ∈ {a : SimpleClass C | K.obj a.out})
      (hmul : ∀ a b c : SimpleClass C, a ∈ {a : SimpleClass C | K.obj a.out} →
        b ∈ {a : SimpleClass C | K.obj a.out} → fusionCoeff k a.out b.out c.out ≠ 0 →
          c ∈ {a : SimpleClass C | K.obj a.out}), fusionSubcategoryOfSimples k hone hmul = K := by
  obtain ⟨P, hP⟩ := K
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple (C := C) k
  have := IsFusionSubcategory.isThickMonoidal k P
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  refine ⟨P.prop_of_iso e.symm P.prop_unit, fun a b c ha hb h =>
    prop_out_of_finrank_ne_zero k P hsplit (P.prop_tensor ha hb) c h, ?_⟩
  have h : simpleSubquotientsIn {a : SimpleClass C | P a.out} = P := by
    refine funext fun Z => propext ?_
    rw [simpleSubquotientsIn_iff k, IsThickMonoidal.prop_iff_forall_out k P hsplit]
    constructor
    · intro h a ha
      have := IsLocallyFinite.finite_hom (k := k) a.out Z
      obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero ha)
      have h1 := h a.out f hf
      rwa [SimpleClass.mk_out] at h1
    · intro h W _ f hf
      obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso W
      have := IsLocallyFinite.finite_hom (k := k) (SimpleClass.mk W).out Z
      refine h _ (Module.finrank_pos_iff_exists_ne_zero.2 ⟨e.hom ≫ f, ?_⟩).ne'
      rwa [Ne, Preadditive.IsIso.comp_left_eq_zero]
  simp only [fusionSubcategoryOfSimples, h]

end AlgClosed

/-! ### Representations of a finite group -/

section Rep

attribute [local instance] fdRep_isFusion Witnesses.neZero_card_intUnits

/-- In the category of representations of a finite group the class of the unit object gives the
representations on which every element of the group acts as the identity. -/
theorem obj_rep_iff {k G : Type u} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    (X : Action (FGModuleCat.{u} k) G) :
    (fusionSubcategoryOfSimples k (Set.mem_singleton (SimpleClass.unit k _))
      (eq_unit_of_fusionCoeff_ne_zero k)).obj X ↔ ∀ g : G, X.ρ g = 𝟙 X.V := by
  constructor
  · intro h
    obtain ⟨n, a, b, rfl, ⟨hb⟩, ha⟩ := (obj_iff_exists_bicone k _ _ X).1 h
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := Action (FGModuleCat.{u} k) G)
    have := Witnesses.trivialOn_isThickMonoidal (V := FGModuleCat.{u} k) (Set.univ : Set G)
    have h1 := IsThickMonoidal.prop_of_bicone (Witnesses.trivialOn (Set.univ : Set G)) b hb
      fun i => by
        rw [Set.mem_singleton_iff.1 (ha i)]
        exact ObjectProperty.prop_of_iso _ e.symm (ObjectProperty.prop_unit _)
    exact fun g => h1 g (Set.mem_univ g)
  · intro h
    have := (fusionSubcategoryOfSimples k (Set.mem_singleton (SimpleClass.unit k
      (Action (FGModuleCat.{u} k) G))) (eq_unit_of_fusionCoeff_ne_zero k)).isFusionSubcategory
    have := IsFusionSubcategory.isThickMonoidal k (fusionSubcategoryOfSimples k
      (Set.mem_singleton (SimpleClass.unit k (Action (FGModuleCat.{u} k) G)))
        (eq_unit_of_fusionCoeff_ne_zero k)).obj
    exact IsThickMonoidal.prop_of_forall_ρ_eq_id _ h

/-- So the sign representation of the group `{1, -1}` does not belong to the subcategory. -/
theorem not_obj_sign : ¬ (fusionSubcategoryOfSimples ℚ
    (Set.mem_singleton (SimpleClass.unit ℚ (Action (FGModuleCat.{0} ℚ) ℤˣ)))
      (eq_unit_of_fusionCoeff_ne_zero ℚ)).obj (Witnesses.signAction (FGModuleCat.of ℚ ℚ)) :=
  fun h => Witnesses.not_trivialOn_signAction_rat fun g _ => (obj_rep_iff _).1 h g

end Rep

end Published3.FusionSubcategoryOfSimplesSanity
