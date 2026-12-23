/-
Tests of periodic relative spherical categories.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.WeightRepBasicData
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.ZeroLines
import Canon.Lemmas.FurtherNotions.CentralLines
import Canon.Lemmas.FurtherNotions.PeriodicLines
import Canon.Lemmas.FurtherNotions.RelativeSpherical.Lines
import Canon.Lemmas.FurtherNotions.TwistTrace
import Canon.Lemmas.FurtherNotions.UnrolledPeriodicity
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.RelativeModular.LineBasicData
import Canon.RelativeModular.FreeRealization
import Canon.RelativeModular.Spherical.Periodic
import Canon.Lemmas.RelativeModular.CentralRealization
import Canon.RelativeModular.CentralRealization.Sanity
import Canon.Lemmas.RelativeModular.Spherical.Periodic

/-!
# Tests of `RelativeModular.IsPeriodicRelativeSpherical`

* When the unit object is the only translation the conditions are those of the construction of the
  state sum, and with representatives of the generic simple objects for the `V i` they follow from
  `RelativeModular.IsRelativeSpherical` and `RelativeModular.IsStateSumWeight`.
* The orbits are the classes of an equivalence relation, translations permute the `V i` of a degree
  and act freely, the sums in the law for the weight are finite, and the law does not depend on the
  representatives of the orbits.
* In a ribbon category translations with the half-braidings of the braiding are the objects of a
  free realisation.
* The lines indexed by the integers: all the translations, modified dimensions and weights.
* The source's kind: the weight modules of quantum `sl(2)` at a root of unity, without translations,
  and those of the unrolled quantum group, with one-dimensional modules for translations. Without
  translations the latter are none, since infinitely many simple modules have the same degree.
* Non-examples: a category without non-zero morphisms, absolute values as degrees, too few objects
  `V i`.
-/

namespace RelativeModular.PeriodicSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FurtherTheory (BasicData IsTrivalentAmbidextrous)
open FurtherTheory.IntegerLines FurtherTheorems.RelativeSpherical
open scoped Pointwise

noncomputable section

/-! ### Translations -/

section General

universe w₂ w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {T : ObjectProperty (Center C)} {I : Type w₂} {V : I → C} {D : BasicData k V} {d : C → k}
  {b : I → k}

/-- Property. The unit object, tensor products and inverses of translations are translations, up to
isomorphism. -/
theorem translation_group (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) :
    (∃ E, T E ∧ Nonempty (E ≅ 𝟙_ (Center C))) ∧
      (∀ E F, T E → T F → ∃ E', T E' ∧ Nonempty (E' ≅ E ⊗ F)) ∧
        ∀ E, T E → ∃ F, T F ∧ Nonempty (F ⊗ E ≅ 𝟙_ (Center C)) := by
  obtain ⟨Z, _, ε, hε, rfl, -⟩ := h.exists_realization
  obtain ⟨h0, hadd⟩ := CentralRealizationSanity.nonempty_iso hε
  refine ⟨⟨_, ⟨0⟩, h0⟩, ?_, ?_⟩
  · rintro _ _ ⟨s⟩ ⟨t⟩
    exact ⟨_, ⟨s + t⟩, (hadd s t).map Iso.symm⟩
  · rintro _ ⟨t⟩
    exact ⟨_, ⟨-t⟩, CentralRealizationSanity.nonempty_neg_iso hε t⟩

/-- Property. The orbit relation is reflexive. -/
theorem orbit_refl (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) (W : C) :
    ∃ E, T E ∧ Nonempty (W ≅ E.1 ⊗ W) :=
  let ⟨⟨E, hE, ⟨e⟩⟩, _⟩ := translation_group h
  ⟨E, hE, ⟨(λ_ W).symm ≪≫ whiskerRightIso ((Center.forget C).mapIso e.symm) W⟩⟩

/-- Property. The orbit relation is symmetric. -/
theorem orbit_symm (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) {W W' : C}
    (e : ∃ E, T E ∧ Nonempty (W ≅ E.1 ⊗ W')) : ∃ E, T E ∧ Nonempty (W' ≅ E.1 ⊗ W) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := e
  obtain ⟨F, hF, ⟨f⟩⟩ := (translation_group h).2.2 E hE
  exact ⟨F, hF, ⟨(λ_ W').symm ≪≫ whiskerRightIso ((Center.forget C).mapIso f.symm) W' ≪≫
    α_ F.1 E.1 W' ≪≫ whiskerLeftIso F.1 e.symm⟩⟩

/-- Property. The orbit relation is transitive. -/
theorem orbit_trans (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) {W W' W'' : C}
    (e : ∃ E, T E ∧ Nonempty (W ≅ E.1 ⊗ W')) (e' : ∃ E, T E ∧ Nonempty (W' ≅ E.1 ⊗ W'')) :
    ∃ E, T E ∧ Nonempty (W ≅ E.1 ⊗ W'') := by
  obtain ⟨E, hE, ⟨e⟩⟩ := e
  obtain ⟨F, hF, ⟨f⟩⟩ := e'
  obtain ⟨E', hE', ⟨e'⟩⟩ := (translation_group h).2.1 E F hE hF
  exact ⟨E', hE', ⟨e ≪≫ whiskerLeftIso E.1 f ≪≫ (α_ E.1 F.1 W'').symm ≪≫
    whiskerRightIso ((Center.forget C).mapIso e'.symm) W''⟩⟩

/-- Property. Translations permute the `V i` of a degree outside `X`. -/
theorem exists_perm (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) {g : G} (hg : g ∉ X)
    {E : Center C} (hE : T E) :
    ∃ f : Equiv.Perm {i | 𝒞 g (V i)}, ∀ i, Nonempty (V (f i) ≅ E.1 ⊗ V i) := by
  have hinv {E : Center C} (hE : T E) : ∃ F, T F ∧ Nonempty (F.1 ⊗ E.1 ≅ 𝟙_ C) :=
    let ⟨F, hF, ⟨e⟩⟩ := (translation_group h).2.2 E hE
    ⟨F, hF, ⟨(Center.forget C).mapIso e⟩⟩
  have hmem {E : Center C} (hE : T E) : 𝒞 0 E.1 := by
    obtain ⟨_, _, _, -, rfl, h0⟩ := h.exists_realization
    obtain ⟨t⟩ := hE
    exact h0 t
  have hex {E : Center C} (hE : T E) (i : {i | 𝒞 g (V i)}) :
      ∃ j : {i | 𝒞 g (V i)}, Nonempty (V j ≅ E.1 ⊗ V i) := by
    obtain ⟨F, hF, ⟨e⟩⟩ := hinv hE
    have hm := h.grading.tensor_mem (hmem hE) i.2
    rw [zero_add] at hm
    obtain ⟨n, s, b, hb, ⟨hl⟩⟩ := h.exists_bicone g hg _ hm
    obtain ⟨q, ⟨f⟩⟩ :=
      exists_iso_of_isBilimit ((D.isSimple i).tensor_of_iso k e (E.2.β F.1 ≪≫ e)) hl hb
    exact ⟨s q, ⟨f.symm⟩⟩
  obtain ⟨F, hF, ⟨e⟩⟩ := hinv hE
  choose f hf using hex hE
  choose f' hf' using hex hF
  have hindex {i j : {i | 𝒞 g (V i)}} (e : V i ≅ V j) : i = j :=
    Subtype.ext (FurtherTheory.BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero e)
  exact ⟨⟨f, f', fun i => hindex ((hf' (f i)).some ≪≫ whiskerLeftIso F.1 (hf i).some ≪≫
      (α_ F.1 E.1 _).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _), fun i => hindex ((hf (f' i)).some ≪≫
      whiskerLeftIso E.1 (hf' i).some ≪≫ (α_ E.1 F.1 _).symm ≪≫
        whiskerRightIso (E.2.β F.1 ≪≫ e) _ ≪≫ λ_ _)⟩, hf⟩

/-- Property. The translations act freely: two of them are equal when they have isomorphic tensor
products with an object that is not zero. -/
theorem eq_of_tensor_iso (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) {E F : Center C} (hE : T E)
    (hF : T F) {W : C} (hW : ¬IsZero W) (e : Nonempty (E.1 ⊗ W ≅ F.1 ⊗ W)) : E = F := by
  obtain ⟨_, _, ε, hε, rfl, -⟩ := h.exists_realization
  obtain ⟨s⟩ := hE
  obtain ⟨t⟩ := hF
  exact congrArg ε (CentralRealizationSanity.eq_of_iso hε hW e)

/-- Property. The law for the weight does not depend on the representatives of the orbits. -/
theorem eq_sum_of_representatives (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) {g g' : G}
    (hg : g ∉ X) (hg' : g' ∉ X) (hgg : g + g' ∉ X) {r : Finset I} (hr : ∀ j ∈ r, 𝒞 g (V j))
    (hu : ∀ i, 𝒞 g (V i) → ∃! j, j ∈ r ∧ ∃ E, T E ∧ Nonempty (V i ≅ E.1 ⊗ V j)) {i : I}
    (hi : 𝒞 (g + g') (V i)) :
    b i = ∑ j ∈ r, ∑ᶠ j' : {j' | 𝒞 g' (V j')},
      b j * b j' * (Module.finrank k (V i ⟶ V j ⊗ V j') : k) := by
  have hF (j l : I) (hj : ∃ E, T E ∧ Nonempty (V j ≅ E.1 ⊗ V l)) :
      ∑ᶠ j' : {j' | 𝒞 g' (V j')}, b j * b j' * (Module.finrank k (V i ⟶ V j ⊗ V j') : k) =
        ∑ᶠ j' : {j' | 𝒞 g' (V j')}, b l * b j' * (Module.finrank k (V i ⟶ V l ⊗ V j') : k) := by
    obtain ⟨E, hE, he⟩ := hj
    obtain ⟨f, hf⟩ := exists_perm h hg' hE
    refine finsum_eq_of_bijective f f.bijective fun j' => ?_
    rw [h.weight_translate j l E hE he, h.weight_translate _ _ E hE (hf j'),
      (Linear.homCongr k (Iso.refl (V i))
        (whiskerRightIso (he.some ≪≫ E.2.β (V l)) (V j') ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso (V l) (hf j').some.symm)).finrank_eq]
  obtain ⟨s, hs⟩ := h.exists_representatives
  obtain ⟨hs, hsu, hsb⟩ := hs g hg
  choose! m hm hm' using fun j (hj : 𝒞 g (V j)) => (hu j hj).exists
  rw [hsb g' hg' hgg i hi]
  refine Finset.sum_bij (fun j _ => m j) (fun j hj => hm j (hs j hj)) (fun j₁ h₁ j₂ h₂ hj => ?_)
    (fun l hl => ?_) fun j hj => hF j _ (hm' j (hs j hj))
  · exact (hsu j₁ (hs j₁ h₁)).unique ⟨h₁, orbit_refl h _⟩
      ⟨h₂, orbit_trans h (hm' j₁ (hs j₁ h₁)) (hj ▸ orbit_symm h (hm' j₂ (hs j₂ h₂)))⟩
  · obtain ⟨j, ⟨hj, e⟩, -⟩ := hsu l (hr l hl)
    exact ⟨j, hj, (hu j (hs j hj)).unique ⟨hm j (hs j hj), hm' j (hs j hj)⟩ ⟨hl, orbit_symm h e⟩⟩

/-- Property. The sums in the law for the weight are finite: `V i` occurs in `V j ⊗ V j'` for
finitely many `V j'` of a degree outside `X`. -/
theorem finite_setOf_hom_ne_zero (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) {g g' : G}
    (hg' : g' ∉ X) {i j : I} (hi : 𝒞 (g + g') (V i)) (hj : 𝒞 g (V j)) :
    {j' | 𝒞 g' (V j') ∧ ∃ f : V i ⟶ V j ⊗ V j', f ≠ 0}.Finite := by
  have h1 (W : C) (hW : 𝒞 g' W) : {j' | ∃ f : W ⟶ V j', f ≠ 0}.Finite := by
    obtain ⟨n, s, b, rfl, ⟨hl⟩⟩ := h.exists_bicone g' hg' W hW
    refine (Set.finite_range fun q => (s q).1).subset fun j' ⟨f, hf⟩ => by_contra fun hj' => hf ?_
    rw [← Category.id_comp f, ← IsBilimit.total hl, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun q _ => by
      rw [Category.assoc, D.hom_eq_zero _ _ (fun h => hj' ⟨q, h⟩) (b.ι q ≫ f), comp_zero]
  have hm := h.grading.tensor_mem (h.grading.rightDual_mem hj) hi
  rw [neg_add_cancel_left] at hm
  refine (h1 _ hm).subset fun j' ⟨_, f, hf⟩ =>
    ⟨(tensorLeftHomEquiv (V i) (V j) ((V j)ᘁ : C) (V j')).symm f, fun h0 => hf ?_⟩
  rw [Equiv.symm_apply_eq] at h0
  simpa [tensorLeftHomEquiv] using h0

/-- Property. With finitely many translations a degree outside `X` contains finitely many of the
objects `V i`. -/
theorem finite_of_finite (h : IsPeriodicRelativeSpherical D 𝒞 X T d b) (hT : {E | T E}.Finite)
    {g : G} (hg : g ∉ X) : {i | 𝒞 g (V i)}.Finite := by
  obtain ⟨s, hs⟩ := h.exists_representatives
  have := hT.to_subtype
  choose j hj E hE e using fun i : {i | 𝒞 g (V i)} => ((hs g hg).2.1 i.1 i.2).exists
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun i => ((⟨j i, hj i⟩ : s g), (⟨E i, hE i⟩ : {E | T E}))) ?_)
  intro i i' hii
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hii
  exact Subtype.ext (FurtherTheory.BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero
    ((e i).some ≪≫ eqToIso (by rw [hii.1, hii.2]) ≪≫ (e i').some.symm))

/-- The source's case. When the unit object is the only translation the conditions are those on the
category in the construction of the state sum: `𝒞` is a grading with the unit object in degree `0`,
the set `X` is symmetric and small, for `g ∉ X` finitely many `V i` have degree `g`, the modified
dimension is not zero on them, every object of degree `g` is a direct sum of finitely many of them,
and the weight is symmetric and multiplicative. -/
theorem isPeriodicRelativeSpherical_singleton_iff :
    IsPeriodicRelativeSpherical D 𝒞 X (.singleton (𝟙_ (Center C))) d b ↔
      ModifiedTrace.IsSimple k (𝟙_ C) ∧
        IsTrivalentAmbidextrous k (fun W => ∃ i, Nonempty (W ≅ V i)) d ∧
          IsGrading 𝒞 ∧ 𝒞 0 (𝟙_ C) ∧ IsSmallSymmetric X ∧ (∀ i, b (D.star i) = b i) ∧
            ∀ g, g ∉ X →
              {i | 𝒞 g (V i)}.Finite ∧ (∀ i, 𝒞 g (V i) → d (V i) ≠ 0) ∧
                (∀ W, 𝒞 g W → ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)})
                  (b : Bicone fun q => V (s q)), b.pt = W ∧ Nonempty b.IsBilimit) ∧
                ∀ g', g' ∉ X → g + g' ∉ X → ∀ i, 𝒞 (g + g') (V i) →
                  b i = ∑ᶠ j : {j | 𝒞 g (V j)}, ∑ᶠ j' : {j' | 𝒞 g' (V j')},
                    b j * b j' * (Module.finrank k (V i ⟶ V j ⊗ V j') : k) :=
  isPeriodicRelativeSpherical_unit_iff

end General

/-! ### The link with relative spherical categories -/

section Link

universe w₂ w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {I : Type w₂} {V : I → C} {D : BasicData k V} {d b : C → k}
variable (h𝒞 : ∀ g W W', Nonempty (W ≅ W') → 𝒞 g W → 𝒞 g W')
  (hV : ∀ i, IsGenericSimple k 𝒞 X (V i))
  (hu : ∀ W, IsGenericSimple k 𝒞 X W → ∃ i, Nonempty (W ≅ V i))
include h𝒞 hV hu

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [AddCommGroup G] in
/-- Representatives of the simple objects of the degrees outside `X` determine their class. -/
theorem exists_iso_eq : (fun W => ∃ i, Nonempty (W ≅ V i)) = IsGenericSimple k 𝒞 X := by
  refine funext fun W => propext ⟨fun ⟨i, ⟨e⟩⟩ => ?_, hu W⟩
  obtain ⟨hs, g, hg, hgV⟩ := hV i
  exact ⟨hs.of_iso e.symm, g, hg, h𝒞 g _ _ ⟨e.symm⟩ hgV⟩

/-- The sum over the `V i` of a degree is the sum over the members of that degree of a system of
representatives. -/
theorem finsum_eq_sum_reps (hD : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0)
    (A : RepresentativeSystem k 𝒞 X) {g : G} (hg : g ∉ X) (f : C → k)
    (hf : ∀ W W', IsGenericSimple k 𝒞 X W → (W ≅ W') → f W = f W') :
    ∑ᶠ i : {i | 𝒞 g (V i)}, f (V i) = ∑ W ∈ (A.finite g hg).toFinset, f W := by
  have : Nonempty C := ⟨𝟙_ C⟩
  choose! s hs e using fun i (hi : 𝒞 g (V i)) => A.exists_iso g hg (V i) hi (hV i).1
  have hinj (i j) (hi : 𝒞 g (V i)) (hj : 𝒞 g (V j)) (h : s i = s j) : i = j :=
    FurtherTheory.BasicData.index_eq_of_iso (fun i => (hV i).1) hD
      ((e i hi).some ≪≫ eqToIso h ≪≫ (e j hj).some.symm)
  have hbij : Set.BijOn s {i | 𝒞 g (V i)} (A.reps g) :=
    ⟨fun i hi => hs i hi, fun i hi j hj h => hinj i j hi hj h, fun W hW => by
      have hA := A.mem g W hW
      obtain ⟨i, ⟨a⟩⟩ := hu W ⟨hA.2, g, hg, hA.1⟩
      have hi : 𝒞 g (V i) := h𝒞 g _ _ ⟨a⟩ hA.1
      exact ⟨i, hi, A.eq_of_iso g _ (hs i hi) _ hW ((e i hi).some.symm ≪≫ a.symm)⟩⟩
  rw [← finsum_mem_eq_finite_toFinset_sum, finsum_set_coe_eq_finsum_mem (f := fun i => f (V i))]
  exact finsum_mem_eq_of_bijOn s hbij fun i hi => hf _ _ (hV i) (e i hi).some

/-- The fusion sum over the `V i` is the one over the members of a system of representatives. -/
theorem finsum_eq_sum_sum_reps (hD : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0)
    (hb : ∀ W W', IsGenericSimple k 𝒞 X W → (W ≅ W') → b W = b W') (A : RepresentativeSystem k 𝒞 X)
    {g g' : G} (hg : g ∉ X) (hg' : g' ∉ X) {U U' : C} (e : U ≅ U') :
    ∑ᶠ j : {j | 𝒞 g (V j)}, ∑ᶠ j' : {j' | 𝒞 g' (V j')},
        b (V j) * b (V j') * (Module.finrank k (U ⟶ V j ⊗ V j') : k) =
      ∑ V₁ ∈ (A.finite g hg).toFinset, ∑ V₂ ∈ (A.finite g' hg').toFinset,
        b V₁ * b V₂ * (Module.finrank k (U' ⟶ V₁ ⊗ V₂) : k) := by
  rw [finsum_eq_sum_reps h𝒞 hV hu hD A hg (fun V₁ => ∑ᶠ j' : {j' | 𝒞 g' (V j')},
    b V₁ * b (V j') * (Module.finrank k (U ⟶ V₁ ⊗ V j') : k)) fun W W' hW a => by
      simp only [hb W W' hW a, (Linear.homCongr k (Iso.refl U) (a ⊗ᵢ Iso.refl (V _))).finrank_eq]]
  refine Finset.sum_congr rfl fun V₁ _ => ?_
  rw [finsum_eq_sum_reps h𝒞 hV hu hD A hg' (fun V₂ => b V₁ * b V₂ *
    (Module.finrank k (U ⟶ V₁ ⊗ V₂) : k)) fun W W' hW a => by
      simp only [hb W W' hW a, (Linear.homCongr k (Iso.refl U) (Iso.refl V₁ ⊗ᵢ a)).finrank_eq]]
  exact Finset.sum_congr rfl fun V₂ _ => by
    rw [(Linear.homCongr k e (Iso.refl (V₁ ⊗ V₂))).finrank_eq]

/-- Link. A relative spherical category with a weight for the state sum is a periodic one with the
unit object for translation, for basic data on representatives of the simple objects of the degrees
outside `X`. -/
theorem isPeriodicRelativeSpherical_of_isRelativeSpherical (h : IsRelativeSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) :
    IsPeriodicRelativeSpherical D 𝒞 X (.singleton (𝟙_ (Center C))) d fun i => b (V i) := by
  obtain ⟨A⟩ := h.nonempty_representativeSystem
  rw [isPeriodicRelativeSpherical_singleton_iff, exists_iso_eq h𝒞 hV hu]
  refine ⟨h.unit_simple, h.isTrivalentAmbidextrous, h.grading, h.unit_mem, h.small,
    fun i => ?_, fun g hg => ⟨?_, fun i _ => h.dim_ne_zero _ (hV i), fun W hW => ?_,
      fun g' hg' hgg i hi => ?_⟩⟩
  · exact (hb.eq_of_iso _ _ (hV _) (D.iso (D.star i) i (D.star_star i))).trans
      (hb.rightDual _ (hV i))
  · obtain ⟨n, S, -, hS⟩ := h.generic_finite g hg
    choose j hj using fun i : {i | 𝒞 g (V i)} => hS (V i) i.2 (hV i).1
    exact Set.finite_coe_iff.1 (Finite.of_injective j fun i i' hii => Subtype.ext
      (FurtherTheory.BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero
        ((hj i).some ≪≫ eqToIso (by rw [hii]) ≪≫ (hj i').some.symm)))
  · obtain ⟨n, S, b, hb, ⟨hl⟩, hS⟩ := h.generic_semisimple g hg W hW
    choose j hj using fun q => hu (S q) ⟨(hS q).2, g, hg, (hS q).1⟩
    refine ⟨n, fun q => ⟨j q, h𝒞 g _ _ (hj q) (hS q).1⟩,
      { pt := b.pt
        π := fun q => b.π q ≫ (hj q).some.hom
        ι := fun q => (hj q).some.inv ≫ b.ι q
        ι_π := fun q q' => ?_ }, hb, ⟨isBilimitOfTotal _ ?_⟩⟩
    · rcases eq_or_ne q q' with rfl | hne
      · simp
      · simp [hne]
    · simpa using IsBilimit.total hl
  · obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_iso _ hgg _ hi (hV i).1
    rw [hb.eq_of_iso _ _ (hV i) e, hb.fusion A g g' hg hg' hgg W hW]
    exact (finsum_eq_sum_sum_reps h𝒞 hV hu D.hom_eq_zero hb.eq_of_iso A hg hg' e).symm

/-- Link. Conversely the weight is one for the state sum. -/
theorem isStateSumWeight_of_isPeriodicRelativeSpherical
    (hb : ∀ W W', IsGenericSimple k 𝒞 X W → (W ≅ W') → b W = b W')
    (h : IsPeriodicRelativeSpherical D 𝒞 X (.singleton (𝟙_ (Center C))) d fun i => b (V i)) :
    IsStateSumWeight k 𝒞 X b where
  eq_of_iso := hb
  rightDual W hW := by
    obtain ⟨i, ⟨e⟩⟩ := hu W hW
    obtain ⟨w, -⟩ := FurtherTheory.existsUnique_familyIso (e ≪≫ D.iso i _ rfl)
    exact (hb _ _ (hV _) w).symm.trans ((h.weight_star i).trans (hb W _ hW e).symm)
  fusion A g g' hg hg' hgg W hW := by
    obtain ⟨-, -, -, -, -, -, hI⟩ := isPeriodicRelativeSpherical_singleton_iff.1 h
    have hA := A.mem _ W hW
    obtain ⟨i, ⟨e⟩⟩ := hu W ⟨hA.2, _, hgg, hA.1⟩
    rw [hb _ _ ⟨hA.2, _, hgg, hA.1⟩ e, (hI g hg).2.2.2 g' hg' hgg i (h𝒞 _ _ _ ⟨e⟩ hA.1)]
    exact finsum_eq_sum_sum_reps h𝒞 hV hu D.hom_eq_zero hb A hg hg' e.symm

end Link

/-! ### Ribbon categories -/

section Ribbon

universe w₂ w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {I : Type w₂} {V : I → C} {d : C → k} {b : I → k}

/-- Link. In a ribbon category translations `W i`, in the centre by the braiding, are the objects of
a free realisation of an abelian group. -/
theorem exists_isFreeRealization {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (D : letI := twistPivotal θ hθ.1; BasicData k V) {J : Type*} {W : J → C}
    (h : letI := twistPivotal θ hθ.1
      IsPeriodicRelativeSpherical D 𝒞 X (.ofObj fun i => (Center.ofBraided C).obj (W i)) d b) :
    ∃ (Z : Type) (_ : AddCommGroup Z) (ε : Z → C),
      IsFreeRealization k θ ε ∧ ObjectProperty.ofObj W = .ofObj ε := by
  let _ := twistPivotal θ hθ.1
  obtain ⟨Z, _, ε, hε, hT, -⟩ := h.exists_realization
  have hmem (t : Z) : ∃ i, (Center.ofBraided C).obj (W i) = ε t :=
    (ObjectProperty.ofObj_iff _ _).1 (hT ▸ ObjectProperty.ofObj_apply ε t)
  choose i hi using hmem
  obtain rfl : (fun t => (Center.ofBraided C).obj (W (i t))) = ε := funext hi
  refine ⟨Z, inferInstance, fun t => W (i t),
    CentralRealizationSanity.isFreeRealization_of_ofBraided hθ h.unit_simple hε, ?_⟩
  refine le_antisymm ((ObjectProperty.ofObj_le_iff _ _).2 fun j => ?_)
    ((ObjectProperty.ofObj_le_iff _ _).2 fun t => ObjectProperty.ofObj_apply W (i t))
  obtain ⟨t, ht⟩ := (ObjectProperty.ofObj_iff _ _).1
    (hT ▸ ObjectProperty.ofObj_apply (fun i => (Center.ofBraided C).obj (W i)) j)
  exact (ObjectProperty.ofObj_iff _ _).2 ⟨t, congrArg (·.1) ht⟩

end Ribbon

/-! ### Lines -/

section Lines

open FurtherNotions

/-- Example and non-example. All the structures with the weight `0` on the lines indexed by the
integers, with the pivotal character `n ↦ a ^ n`, degrees by a homomorphism `φ` and lines in the
centre for translations. The character has the values `1` and `-1` and the modified dimensions are
its multiples. The translations are the lines of the pairs `(m t, x ^ t)`, for an `m` with `φ m = 0`
and `a ^ m = 1` and an `x` with `x ^ m = 1`. If `m = 0`, the unit object is the only translation and
different lines have different degrees. -/
theorem isPeriodicRelativeSpherical_line_iff {G : Type} [AddCommGroup G] {φ : ℤ →+ G}
    (hφ : Function.Surjective φ) (X : Set G) (a : ℚˣ) (D : letI := pivotal a; BasicData ℚ line)
    (S : Set (ℤ × ℚˣ)) (d : Line → ℚ) :
    (letI := pivotal a
     IsPeriodicRelativeSpherical D (fun g (V : Line) => φ V.deg = g) X (centralLines S) d
       fun _ => 0) ↔
      IsSmallSymmetric X ∧ (a = 1 ∨ a = -1) ∧ (∃ c : ℚ, c ≠ 0 ∧ d = fun V => c * (a : ℚ) ^ V.deg) ∧
        ∃ (m : ℤ) (x : ℚˣ), φ m = 0 ∧ a ^ m = 1 ∧ x ^ m = 1 ∧
          (m = 0 → x = 1 ∧ Function.Injective φ) ∧ S = Set.range fun t : ℤ => (m * t, x ^ t) := by
  classical
  let _ := pivotal a
  have hA (W : Line) : ∃ i, Nonempty (W ≅ line i) := ⟨W.deg, ⟨Iso.refl _⟩⟩
  constructor
  · intro h
    obtain ⟨g, hg⟩ : ∃ g, g ∉ X := by
      by_contra! hX
      exact h.small.2 {0} (by simp [Set.eq_univ_of_forall hX])
    obtain ⟨n, rfl⟩ := hφ g
    have hn := h.dim_ne_zero _ hg n rfl
    have h0 : d (line 0) ≠ 0 := by
      intro h0
      have := h.isTrivalentAmbidextrous.cut_eq_cut (line 0) (line n) (line n) (hA _) (hA _) (hA _)
        (Pointed.ofScalar 1 (zero_add n)) (Pointed.ofScalar 1 (zero_add n).symm) ((a : ℚ) ^ n) 1 1
        (Pointed.hom_ext ((scalar_partialTracePlus a _).trans (by simp)))
        (Pointed.hom_ext ((scalar_partialTraceMinus a _).trans (by simp)))
        (Pointed.hom_ext (by simp))
      rw [h0] at this
      simp at this
      exact hn this.symm
    obtain ⟨ha, hd⟩ := (isTrivalentAmbidextrous_line_iff a h0).1 h.isTrivalentAmbidextrous
    obtain ⟨Z, _, ε, hε, hT, hdeg⟩ := h.exists_realization
    have hS (t : Z) : ∃ q : S, centralLine q = ε t :=
      (ObjectProperty.ofObj_iff _ _).1 (hT ▸ ObjectProperty.ofObj_apply ε t : centralLines S (ε t))
    choose q hq using hS
    obtain rfl : (fun t => centralLine (q t)) = ε := funext hq
    obtain ⟨hadd, hfree, hdim, htwist⟩ :=
      (CentralRealizationSanity.isCentralRealization_line_iff a fun t => (q t : ℤ × ℚˣ)).1 hε
    obtain ⟨t, ht⟩ := exists_range_eq hadd hfree
    have hr : S = Set.range fun n : ℤ => ((q t).1.1 * n, (q t).1.2 ^ n) := by
      rw [← ht]
      refine Set.Subset.antisymm (fun p hp => ?_) (Set.range_subset_iff.2 fun t => (q t).2)
      obtain ⟨t, ht⟩ := (ObjectProperty.ofObj_iff _ _).1
        (hT ▸ centralLines_centralLine hp :
          ObjectProperty.ofObj (fun t => centralLine (q t)) (centralLine p))
      exact ⟨t, centralLine_injective ht⟩
    refine ⟨h.small, ha, ⟨d (line 0), h0, funext fun V => hd V.deg⟩, (q t).1.1, (q t).1.2, hdeg t,
      hdim t, htwist t, fun hm0 => ?_, hr⟩
    have hx : (q t).1.2 = 1 := by
      have h1 := congrArg Prod.snd (hadd 0 0)
      rw [hfree t hm0]
      simpa using h1
    rw [hm0, hx] at hr
    have hfin := finite_of_finite h ((Set.finite_singleton (centralLine (0, 1))).subset
      fun E hE => by
        obtain ⟨⟨_, hp⟩⟩ := hE
        obtain ⟨t, rfl⟩ := hr ▸ hp
        simp) hg
    refine ⟨hx, (injective_iff_map_eq_zero φ).2 fun p hp => by_contra fun hp0 => ?_⟩
    refine Set.infinite_range_of_injective (f := fun t : ℤ => n + t * p)
      (fun t t' ht => by simpa [hp0] using ht) (hfin.subset ?_)
    rintro _ ⟨t, rfl⟩
    change φ (n + t * p) = φ n
    rw [map_add, ← smul_eq_mul, map_zsmul, hp, smul_zero, add_zero]
  · rintro ⟨hX, ha, ⟨c, hc, rfl⟩, m, x, hφm, ham, hxm, hm0, rfl⟩
    have hc' : c * (a : ℚ) ^ (0 : ℤ) ≠ 0 := by simpa using hc
    have hmul (t : ℤ) : φ (m * t) = 0 := by
      rw [mul_comm, ← smul_eq_mul, map_zsmul, hφm, smul_zero]
    exact {
      unit_simple := Pointed.isSimple _
      grading := Pointed.isGrading_degree (trivialBicharacter ℤ ℚ) φ
      unit_mem := map_zero φ
      small := hX
      isTrivalentAmbidextrous :=
        (isTrivalentAmbidextrous_line_iff a hc').2 ⟨ha, fun n => by simp⟩
      exists_bicone := fun g _ W hW => by
        obtain ⟨b, hb, hl⟩ := Pointed.exists_bicone_self W
        exact ⟨1, fun _ => ⟨W.deg, hW⟩, b, hb, hl⟩
      dim_ne_zero := fun _ _ n _ => mul_ne_zero hc (zpow_ne_zero n a.ne_zero)
      exists_realization := exists_isCentralRealization_range (P := fun V => φ V.deg = 0) ham hxm
        (fun h => (hm0 h).1) hmul
      dim_translate := by
        rintro i j _ ⟨⟨_, t, rfl⟩⟩ ⟨e⟩
        obtain rfl : i = m * t + j := Pointed.deg_eq_of_iso e
        change c * (a : ℚ) ^ (m * t + j) = c * (a : ℚ) ^ j
        rw [zpow_add₀ a.ne_zero, ← Units.val_zpow_eq_zpow_val, zpow_mul, ham, one_zpow,
          Units.val_one, one_mul]
      weight_translate := fun _ _ _ _ _ => rfl
      weight_star := fun _ => rfl
      exists_representatives := by
        simp only [exists_centralLines_iff]
        rcases eq_or_ne m 0 with rfl | hm
        · have hfin (g : G) : {n | φ n = g}.Finite :=
            (Set.subsingleton_singleton.preimage (hm0 rfl).2).finite
          have hiso (i j : ℤ) : (∃ t : ℤ, Nonempty (line i ≅ line (0 * t) ⊗ line j)) ↔ i = j := by
            simp only [zero_mul, exists_const]
            exact ⟨fun ⟨e⟩ => (Pointed.deg_eq_of_iso e).trans (zero_add j),
              fun h => ⟨Pointed.isoOfUnit 1 (h.trans (zero_add j).symm)⟩⟩
          exact ⟨fun g => (hfin g).toFinset, fun g _ => ⟨fun j hj => by simpa using hj,
            fun i hi => ⟨i, ⟨by simpa using hi, (hiso i i).2 rfl⟩,
              fun j ⟨_, hj⟩ => ((hiso i j).1 hj).symm⟩, by simp⟩⟩
        · exact ⟨fun g => (Finset.Ico 0 |m|).filter (φ · = g), fun g _ =>
            ⟨fun j hj => (Finset.mem_filter.1 hj).2, fun i hi => existsUnique_line_iso hm _
              (fun i hi => by
                rw [← hi, ← Int.mul_ediv_add_emod i m, map_add, hmul, zero_add,
                  Int.mul_add_emod_self_left, Int.emod_emod_of_dvd _ dvd_rfl]) hi,
              by simp⟩⟩ }

/-- Values. With one degree and lines of the degrees `m t` for translations, a weight is a function
on `ℤ / m` that is symmetric and idempotent for the convolution. The constant `c` is one for `c = 0`
and for `c = 1 / m`. -/
theorem isPeriodicRelativeSpherical_weight_iff {m : ℤ} (hm : 0 < m) {x : ℚˣ} (hx : x ^ m = 1)
    (D : letI := pivotal 1; BasicData ℚ line) (b : ℤ → ℚ) :
    (letI := pivotal 1
     IsPeriodicRelativeSpherical D (fun (_ : PUnit.{1}) (_ : Line) => True) ∅
       (centralLines (Set.range fun t : ℤ => (m * t, x ^ t))) (fun _ => 1) b) ↔
      (∀ i, b (-i) = b i) ∧ (∀ i, b (i + m) = b i) ∧
        ∀ i, b i = ∑ j ∈ Finset.Ico 0 m, b j * b (i - j) := by
  classical
  let _ := pivotal 1
  have hstar (i : ℤ) : D.star i = -i :=
    D.star_eq_iff.2 ⟨Pointed.isoOfUnit 1 (neg_neg i).symm⟩
  have key (i j t : ℤ) : Nonempty (line i ≅ line (m * t) ⊗ line j) ↔ i = j + t * m := by
    refine ⟨fun ⟨e⟩ => (Pointed.deg_eq_of_iso e).trans ?_, fun h => ⟨Pointed.isoOfUnit 1 ?_⟩⟩
    · change m * t + j = _
      ring
    · change i = m * t + j
      rw [h]
      ring
  constructor
  · intro h
    have h2 : Function.Periodic b m := fun i =>
      h.weight_translate _ i _ ⟨⟨_, 1, rfl⟩⟩ ((key _ _ 1).2 (by rw [one_mul]))
    refine ⟨fun i => (hstar i ▸ h.weight_star i :), h2, fun i => ?_⟩
    obtain ⟨s, hs⟩ := h.exists_representatives
    obtain ⟨-, hu, hf⟩ := hs PUnit.unit (by simp)
    simp only [exists_centralLines_iff, key] at hu
    rw [hf PUnit.unit (by simp) (by simp) i trivial,
      Finset.sum_congr rfl fun j _ => finsum_mul_finrank_hom_line b i j]
    refine Finset.sum_bij (fun j _ => j % m) (fun j _ => Finset.mem_Ico.2
      ⟨Int.emod_nonneg j hm.ne', Int.emod_lt_of_pos j hm⟩) (fun j hj j' hj' hjj => ?_)
      (fun j hj => ?_) fun j _ => ?_
    · refine (hu j trivial).unique ⟨hj, 0, by ring⟩ ⟨hj', j / m - j' / m, ?_⟩
      linear_combination hjj - Int.mul_ediv_add_emod j m + Int.mul_ediv_add_emod j' m
    · obtain ⟨hj0, hjm⟩ := Finset.mem_Ico.1 hj
      obtain ⟨j', ⟨hj', t, ht⟩, -⟩ := hu j trivial
      exact ⟨j', hj', by rw [← Int.emod_eq_of_lt hj0 hjm, ht, Int.add_mul_emod_self_right]⟩
    · have h3 : j % m + j / m * m = j := by linear_combination Int.mul_ediv_add_emod j m
      have h4 := h2.int_mul (j / m) (j % m)
      have h5 := h2.int_mul (j / m) (i - j)
      simp only [Int.cast_id, h3] at h4 h5
      rw [h4, ← h5, show i - j + j / m * m = i - j % m by linear_combination h3]
  · rintro ⟨h1, h2, h3⟩
    have h4 : IsPeriodicRelativeSpherical D (fun (_ : PUnit.{1}) (_ : Line) => True) ∅
        (centralLines (Set.range fun t : ℤ => (m * t, x ^ t))) (fun _ => 1) fun _ => 0 := by
      have h4 := (isPeriodicRelativeSpherical_line_iff (φ := (0 : ℤ →+ PUnit.{1}))
        (fun _ => ⟨0, rfl⟩) ∅ 1 D (Set.range fun t : ℤ => (m * t, x ^ t)) fun _ => 1).2
          ⟨Example.isSmallSymmetric_empty, .inl rfl, ⟨1, one_ne_zero, by simp⟩, m, x, rfl,
            one_zpow m, hx, fun h => (hm.ne' h).elim, rfl⟩
      have h5 : (fun (g : PUnit.{1}) (V : Line) => (0 : ℤ →+ PUnit.{1}) V.deg = g) =
          fun _ _ => True := funext fun _ => funext fun _ => eq_true rfl
      rwa [h5] at h4
    exact { h4 with
      weight_star := fun i => by rw [hstar, h1]
      weight_translate := by
        rintro i j _ ⟨⟨_, t, rfl⟩⟩ h
        rw [(key i j t).1 h]
        exact Function.Periodic.int_mul h2 t j
      exists_representatives := ⟨fun _ => Finset.Ico 0 m, fun _ _ => ⟨fun _ _ => trivial,
        fun i _ => by
          simp only [exists_centralLines_iff]
          simpa [abs_of_pos hm] using
            existsUnique_line_iso hm.ne' (fun _ => True) (fun _ _ => trivial) (i := i) trivial,
        fun _ _ _ i _ => (h3 i).trans
          (Finset.sum_congr rfl fun j _ => (finsum_mul_finrank_hom_line b i j).symm)⟩⟩ }

/-- Values. With the unit object for the only translation, one line in every degree and `X = {0}`,
the weights are `n ↦ x ^ |n|` for `x = 0`, `1` and `-1`, with any value in the degree `0`. -/
theorem isPeriodicRelativeSpherical_degree_iff (D : letI := pivotal 1; BasicData ℚ line)
    (b : ℤ → ℚ) :
    (letI := pivotal 1
     IsPeriodicRelativeSpherical D (fun g (V : Line) => V.deg = g) {0}
       (.singleton (𝟙_ (Center Line))) (fun _ => 1) b) ↔
      ∃ x : ℚ, (x = 0 ∨ x = 1 ∨ x = -1) ∧ ∀ n : ℤ, n ≠ 0 → b n = x ^ n.natAbs := by
  let _ := pivotal 1
  have hstar (i : ℤ) : D.star i = -i :=
    D.star_eq_iff.2 ⟨Pointed.isoOfUnit 1 (neg_neg i).symm⟩
  have hlaw (g g' : ℤ) : ∑ᶠ j : {j | (line j).deg = g}, ∑ᶠ j' : {j' | (line j').deg = g'},
      b j * b j' * (Module.finrank ℚ (line (g + g') ⟶ line j ⊗ line j') : ℚ) = b g * b g' := by
    rw [finsum_eq_single _ (⟨g, rfl⟩ : {j | (line j).deg = g}) fun x hx =>
      (hx (Subtype.ext x.2)).elim, finsum_eq_single _ (⟨g', rfl⟩ : {j' | (line j').deg = g'})
        fun x hx => (hx (Subtype.ext x.2)).elim, Pointed.finrank_hom]
    simp
  rw [isPeriodicRelativeSpherical_singleton_iff]
  constructor
  · rintro ⟨-, -, -, -, -, hs, hI⟩
    have h1 (g g' : ℤ) (hg : g ≠ 0) (hg' : g' ≠ 0) (hgg : g + g' ≠ 0) : b (g + g') = b g * b g' :=
      ((hI g hg).2.2.2 g' hg' hgg (g + g') rfl).trans (hlaw g g')
    simp only [hstar] at hs
    have hx : b 1 = 0 ∨ b 1 = 1 ∨ b 1 = -1 := by
      have h2 : b (2 + -1) = b 2 * b (-1) := h1 2 (-1) (by decide) (by decide) (by decide)
      rw [show (2 : ℤ) + -1 = 1 from rfl] at h2
      have h3 : b 2 = b 1 * b 1 := h1 1 1 (by decide) (by decide) (by decide)
      have h4 : b 1 * ((b 1 - 1) * (b 1 + 1)) = 0 := by
        linear_combination -h2 - b (-1) * h3 - b 1 ^ 2 * hs 1
      rcases mul_eq_zero.1 h4 with h | h
      · exact .inl h
      · exact .inr ((mul_eq_zero.1 h).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left)
    have hn (n : ℕ) : b (n + 1) = b 1 ^ (n + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← ih, ← h1 _ _ (by omega) (by omega) (by omega)]
        rfl
    refine ⟨b 1, hx, fun n hn0 => ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hn0)
    have hm' := hn m
    rw [← Nat.cast_succ, ← Nat.succ_eq_add_one, ← hm] at hm'
    rw [← hm']
    rcases n.natAbs_eq with h | h
    · rw [← h]
    · conv_lhs => rw [h, hs]
  · rintro ⟨x, hx, hb⟩
    have hfin (g : ℤ) : {i | (line i).deg = g}.Finite := Set.finite_singleton g
    refine ⟨Pointed.isSimple _, (isTrivalentAmbidextrous_line_iff 1 one_ne_zero).2
      ⟨.inl rfl, fun n => by simp⟩, Pointed.isGrading_degree (trivialBicharacter ℤ ℚ) (.id ℤ), rfl,
        FurtherNotions.RelativeSpherical.isSmallSymmetric_of_finite (Set.finite_singleton 0) (by simp),
          fun i => ?_, fun g hg => ⟨hfin g, fun _ _ => one_ne_zero,
          fun W hW => ?_, fun g' hg' hgg i hi => ?_⟩⟩
    · rw [hstar]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [neg_zero]
      · rw [hb _ hi, hb _ (neg_ne_zero.2 hi), Int.natAbs_neg]
    · obtain ⟨b, hb, hl⟩ := Pointed.exists_bicone_self W
      exact ⟨1, fun _ => ⟨W.deg, hW⟩, b, hb, hl⟩
    · obtain rfl : i = g + g' := hi
      rw [hlaw, hb _ hg, hb _ hg', hb _ hgg]
      rcases hx with rfl | rfl | rfl
      · rw [zero_pow (Int.natAbs_ne_zero.2 hgg), zero_pow (Int.natAbs_ne_zero.2 hg), zero_mul]
      · simp
      · rw [← pow_add]
        exact neg_one_pow_congr (by simp only [Nat.even_add, Int.natAbs_even, Int.even_add])

/-- Non-example. The endomorphisms of the unit object are the scalars: a category in which all
morphisms are zero has no simple objects to satisfy any other condition. -/
theorem not_isPeriodicRelativeSpherical_null
    (D : letI := nullLinear; letI := nullPivotal; BasicData ℚ (PEmpty.elim : PEmpty.{1} → Null)) :
    ¬(letI := nullLinear
      letI := nullPivotal
      haveI := nullMonoidalLinear
      IsPeriodicRelativeSpherical D (fun (g : ℤ) (_ : Null) => g = 0) {0}
        (.singleton (𝟙_ (Center Null))) (fun _ => 1) PEmpty.elim) := fun h => by
  let _ := nullLinear
  let _ := nullPivotal
  have := nullMonoidalLinear
  exact zero_ne_one (h.unit_simple.1 (a₁ := 0) (a₂ := 1) (null_hom_eq _ _))

/-- Non-example. The classes form a grading: with the absolute values for degrees the tensor product
of the lines of degrees `1` and `-1` would have to be of degree `2`, and it is the unit object. -/
theorem not_isPeriodicRelativeSpherical_abs (D : letI := pivotal 1; BasicData ℚ line) (b : ℤ → ℚ) :
    ¬(letI := pivotal 1
      IsPeriodicRelativeSpherical D (fun (g : ℤ) (V : Line) => |V.deg| = g) {0}
        (.singleton (𝟙_ (Center Line))) (fun _ => 1) b) := fun h => by
  let _ := pivotal 1
  have h2 := h.grading.tensor_mem (g := 1) (h := 1) (V := line 1) (W := line (-1)) abs_one (by simp)
  simp at h2

/-- Non-example. The objects of a generic degree are direct sums of the `V i`: the lines of even
degree are not enough. -/
theorem not_isPeriodicRelativeSpherical_even
    (D : letI := pivotal 1; BasicData ℚ fun i : ℤ => line (2 * i)) (x : ℚˣ) (b : ℤ → ℚ) :
    ¬(letI := pivotal 1
      IsPeriodicRelativeSpherical D (fun (_ : PUnit.{1}) (_ : Line) => True) ∅
        (centralLines (Set.range fun t : ℤ => (2 * t, x ^ t))) (fun _ => 1) b) := fun h => by
  let _ := pivotal 1
  obtain ⟨n, s, b, hb, ⟨hl⟩⟩ := h.exists_bicone PUnit.unit id (line 1) trivial
  obtain ⟨q, ⟨e⟩⟩ := exists_iso_of_isBilimit (k := ℚ) (Pointed.isSimple _) hl hb
  have h1 : (1 : ℤ) = 2 * (s q).1 := Pointed.deg_eq_of_iso e
  omega

end Lines

/-! ### Weight modules -/

section WeightModules

open QuantumGroup QuantumGroup.SemiRestricted QuantumGroup.UnrolledSl2

/-- Example. The source's category: for the weight modules of quantum `sl(2)` at
`q = exp (π i / r)`, on which `E ^ r` and `F ^ r` vanish, the unit object is the only translation
and the weight is the constant `r⁻²`. -/
theorem exists_isPeriodicRelativeSpherical_weightRep (r : ℕ) [NeZero r] :
    ∃ (D : BasicData ℂ fun i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) //
        ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)} => WeightRep.typical r i.1.out) (d : WeightRep r → ℂ),
      IsPeriodicRelativeSpherical D (WeightRep.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (.singleton (𝟙_ (Center (WeightRep r)))) d (fun _ => ((r : ℂ) ^ 2)⁻¹) ∧
      ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
        d (WeightRep.typical r α) =
          (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α) := by
  obtain ⟨d, h, hd⟩ := WeightRep.exists_isRelativeSpherical (r := r)
  refine ⟨FurtherTheory.WeightModules.nonempty_basicData.some, d,
    isPeriodicRelativeSpherical_of_isRelativeSpherical ?_ ?_
      (fun W hW => (FurtherTheory.WeightModules.existsUnique_iso_typical hW).exists)
      h.toIsRelativeSpherical FurtherTheory.WeightModules.isStateSumWeight, hd⟩
  · rintro g W W' ⟨e⟩ hW x hx
    have he : Function.Surjective e.hom.hom.1 := fun v => ⟨e.inv.hom.1 v,
      LinearMap.congr_fun (congrArg (fun f : W' ⟶ W' => f.hom.1) e.inv_hom_id) v⟩
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := he v
    have h1 := LinearMap.congr_fun (e.hom.hom.2 (QuantumSlTwo.K _ ^ r)) w
    have h2 := LinearMap.congr_fun (hW x hx) w
    rw [← map_pow] at h2 ⊢
    simp only [LinearMap.comp_apply] at h1
    rw [h2] at h1
    exact h1.symm.trans (map_smul e.hom.hom.1 _ w)
  · refine fun i => FurtherTheory.WeightModules.isGenericSimple_typical_iff.2 fun n hn => i.2 n ?_
    rw [← hn]
    exact (Quotient.out_eq' _).symm

/-- Example. For the weight modules of the unrolled quantum group the translations are the
one-dimensional modules on which `H` acts by `2 r t`. The constant `r⁻²` is a weight. -/
theorem exists_isPeriodicRelativeSpherical_weightModule (r : ℕ) [NeZero r] :
    ∃ (D : BasicData ℂ fun α : {α : ℂ // ∀ n : ℤ, α ≠ n} => typicalModule r α)
      (d : WeightModuleB r → ℂ),
      IsPeriodicRelativeSpherical D (WeightModuleB.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (.ofObj fun t : ℤ => (Center.ofBraided (WeightModuleB r)).obj (oneDimModule r (2 * t))) d
        fun _ => ((r : ℂ) ^ 2)⁻¹ := by
  obtain ⟨d, hd, h⟩ := exists_modifiedDim (r := r)
  exact ⟨WeightModuleB.nonempty_basicData_typicalModule.some, d, {
    unit_simple := WeightModuleB.isSimple_tensorUnit
    grading := WeightModuleB.isGrading_hasDegree
    unit_mem := hasDegree_tensorUnit
    small := WeightModuleB.isSmallSymmetric_range_intCast
    isTrivalentAmbidextrous := WeightModuleB.exists_iso_typicalModule_eq (r := r) ▸
      (WeightModuleB.isPairwiseAmbidextrous (fun V hV => (h V hV).2.1)
        fun V W hV hW f a b ha hb => ((h V hV).2.2 W hW).2 f a b
          ((WeightModuleB.partialTracePlus_eq f).symm.trans ha)
          ((WeightModuleB.partialTraceMinus_eq f).symm.trans hb)).isTrivalentAmbidextrous
    exists_bicone := fun _ => WeightModuleB.exists_bicone_of_hasDegree
    dim_ne_zero := fun _ _ α _ => (h _ (WeightModuleB.isGenericSimple_iff.2 ⟨α, ⟨.refl _⟩⟩)).1
    exists_realization := ⟨ℤ, _, _, FurtherNotions.UnrolledSl2.isCentralRealization_oneDimModule, rfl,
      WeightModuleB.hasDegree_oneDimModule_two_mul⟩
    dim_translate := by
      rintro α β _ ⟨t⟩ ⟨e⟩
      have hr := NeZero.ne r
      have h1 : (α : ℂ) = β + (2 * t : ℤ) * r := WeightModuleB.eq_of_typicalModule_iso (e ≪≫
        (WeightModuleB.nonempty_oneDimModule_tensor_typicalModule_iso _ (2 * t) rfl).some)
      have h2 : (r * α : ℂ) = r * β + (2 * (t * r) : ℤ) * r := by
        rw [h1]
        push_cast
        ring
      rw [hd _ α.2, hd _ β.2, h2, h1, qBrace_add_intCast_mul hr, qBrace_add_intCast_mul hr,
        (even_two_mul _).neg_one_zpow, (even_two_mul _).neg_one_zpow, one_mul, one_mul]
    weight_translate := fun _ _ _ _ _ => rfl
    weight_star := fun _ => rfl
    exists_representatives := by
      simp only [ObjectProperty.ofObj_iff, exists_exists_eq_and]
      exact FurtherNotions.UnrolledSl2.exists_representatives }⟩

/-- Non-example. For the weight modules of the unrolled quantum group the unit object cannot be the
only translation: the simple modules `V_α` for all `α ∈ 1/2 + 2ℤ` have the same degree. -/
theorem not_isPeriodicRelativeSpherical_weightModule (r : ℕ) [NeZero r]
    (D : BasicData ℂ fun α : {α : ℂ // ∀ n : ℤ, α ≠ n} => typicalModule r α)
    (d : WeightModuleB r → ℂ) (b : {α : ℂ // ∀ n : ℤ, α ≠ n} → ℂ) :
    ¬IsPeriodicRelativeSpherical D (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (.singleton (𝟙_ (Center (WeightModuleB r)))) d b := fun h => by
  have half (n : ℤ) : (2⁻¹ : ℂ) ≠ n := fun h => by
    have h1 : ((2 * n : ℤ) : ℂ) = (1 : ℤ) := by push_cast; rw [← h]; norm_num
    have := Int.cast_injective h1
    omega
  refine Set.infinite_range_of_injective (f := fun t : ℤ =>
    (⟨2⁻¹ + 2 * t, fun n hn => half (n - 2 * t) (by push_cast; linear_combination hn)⟩ :
      {α : ℂ // ∀ n : ℤ, α ≠ n})) (fun t t' ht => ?_)
    (((isPeriodicRelativeSpherical_singleton_iff.1 h).2.2.2.2.2.2 ((2⁻¹ + r - 1 : ℂ) : ℂ ⧸ _)
      ?_).1.subset ?_)
  · simpa using congrArg Subtype.val ht
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (QuotientAddGroup.eq.1 hn)
    refine half (2 * m + n - r + 1) ?_
    simp only [zsmul_eq_mul] at hm
    push_cast
    linear_combination -hm
  · rintro _ ⟨t, rfl⟩
    refine (hasDegree_typicalModule_iff r _ _).2 (QuotientAddGroup.eq.2 ⟨t, ?_⟩)
    simp only [zsmul_eq_mul]
    ring

end WeightModules

end

end RelativeModular.PeriodicSanity
