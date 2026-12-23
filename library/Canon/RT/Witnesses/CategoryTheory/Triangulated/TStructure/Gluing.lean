import Canon.CategoryTheory.Triangulated.TStructure.Gluing
import Canon.CategoryTheory.Triangulated.TStructure.Gluing.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.CategoryTheory.Abelian.CommSq

open CategoryTheory Limits Triangulated Opposite

namespace RT.Witnesses.CategoryTheory.Triangulated.TStructure.Gluing

attribute [local instance] HasDerivedCategory.standard

local notation "ℤ∞" => WithBot (WithTop ℤ)

/-- The abelian category `ℤ-Mod`. -/
abbrev AZ := ModuleCat.{0} ℤ

instance : (⊤ : ObjectProperty (DerivedCategory AZ)).IsTriangulatedClosed₂ :=
  ⟨fun _ _ _ _ => ObjectProperty.le_isoClosure _ _ trivial⟩

instance : (⊤ : ObjectProperty (DerivedCategory AZ)).IsTriangulated where

instance : (⊤ : ObjectProperty (DerivedCategory AZ)).HasInducedTStructure
    DerivedCategory.TStructure.t :=
  .mk' fun _ _ _ => ⟨trivial, trivial⟩

/-- The canonical t-structure on `V = ⊤ ⊆ D(ℤ-Mod)` (BBD 1.3.2), the `tV` of the intended
model of `BeteEquivalence`. -/
noncomputable abbrev tZtop :
    TStructure (⊤ : ObjectProperty (DerivedCategory AZ)).FullSubcategory :=
  (⊤ : ObjectProperty (DerivedCategory AZ)).tStructure DerivedCategory.TStructure.t

/-- Non-degeneracy of the parameter block: `ℤ` in degree `0` lies in the heart of `tZtop` and
is not a zero object. -/
theorem heart_tZtop_int :
    tZtop.heart ⟨(DerivedCategory.singleFunctor AZ 0).obj (ModuleCat.of ℤ ℤ), trivial⟩ ∧
      ¬ IsZero ((DerivedCategory.singleFunctor AZ 0).obj (ModuleCat.of ℤ ℤ)) := by
  refine ⟨(tZtop.mem_heart_iff _).2
    ⟨⟨(inferInstance : DerivedCategory.TStructure.t.IsLE _ 0).1⟩,
      ⟨(inferInstance : DerivedCategory.TStructure.t.IsGE _ 0).1⟩⟩, ?_⟩
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor AZ 0).map_injective
    rw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_zero]
    exact h.eq_of_src _ _
  have : (1 : ℤ) = 0 := by
    simpa using congrArg (fun φ => (φ : ModuleCat.of ℤ ℤ ⟶ _).hom (1 : ℤ))
      (h'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero this

/-- `M ↦ M[0]`, from `ℤ-Mod` to the heart of `tZtop`: the first piece of the intended model
(the heart of the canonical t-structure is `A`, BBD 1.3.6). -/
noncomputable def toHeart : AZ ⥤ tZtop.heart.FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.lift _ (DerivedCategory.singleFunctor AZ 0)
    fun _ => trivial) fun M => (tZtop.mem_heart_iff _).2
      ⟨⟨(inferInstance : DerivedCategory.TStructure.t.IsLE
          ((DerivedCategory.singleFunctor AZ 0).obj M) 0).1⟩,
        ⟨(inferInstance : DerivedCategory.TStructure.t.IsGE
          ((DerivedCategory.singleFunctor AZ 0).obj M) 0).1⟩⟩

instance : toHeart.Faithful where
  map_injective h := (DerivedCategory.singleFunctor AZ 0).map_injective
    (congrArg (fun f => f.hom.hom) h)

instance : toHeart.Full where
  map_surjective f := by
    obtain ⟨g, hg⟩ := (DerivedCategory.singleFunctor AZ 0).map_surjective f.hom.hom
    exact ⟨g, by ext; exact hg⟩

instance : toHeart.EssSurj where
  mem_essImage X := by
    have h := (tZtop.mem_heart_iff X.obj).1 X.2
    have : DerivedCategory.TStructure.t.IsLE X.obj.obj 0 := ⟨h.1.1⟩
    have : DerivedCategory.TStructure.t.IsGE X.obj.obj 0 := ⟨h.2.1⟩
    obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X.obj.obj 0
    exact ⟨M, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
      ((ObjectProperty.fullyFaithfulι _).preimageIso e.symm)⟩⟩

/-- The heart of the canonical t-structure on `D(ℤ-Mod)` is `ℤ-Mod` (BBD 1.3.6): `M ↦ M[0]`
is an equivalence. This is the first step of the intended model of `BeteEquivalence`. -/
noncomputable def heartEquivalence : AZ ≌ tZtop.heart.FullSubcategory :=
  have : toHeart.IsEquivalence := { }
  toHeart.asEquivalence

/-- `ℤ → ℤ̄ = WithBot (WithTop ℤ)`. -/
abbrev ii (p : ℤ) : ℤ∞ := ((p : WithTop ℤ) : ℤ∞)

lemma ii_le {p q : ℤ} (h : p ≤ q) : ii p ≤ ii q := WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)

/-- The inclusion `F^q ⟶ F^p` for `p ≤ q`. -/
noncomputable abbrev incl (X : CochainComplex.Filtered AZ) {p q : ℤ} (h : p ≤ q) :
    X.obj.obj (op (ii q)) ⟶ X.obj.obj (op (ii p)) :=
  X.obj.map (homOfLE (ii_le h)).op

lemma incl_comp (X : CochainComplex.Filtered AZ) {p q r : ℤ} (h : p ≤ q) (h' : q ≤ r) :
    incl X h' ≫ incl X h = incl X (h.trans h') := by
  rw [← Functor.map_comp]; rfl

/-- The short exact sequence `0 → Gr^{p+1} → F^p/F^{p+2} → Gr^p → 0`. -/
noncomputable def grSES (X : CochainComplex.Filtered AZ) (p : ℤ) :
    ShortComplex (CochainComplex AZ ℤ) where
  X₁ := cokernel (incl X (by omega : p + 1 ≤ p + 2))
  X₂ := cokernel (incl X (by omega : p ≤ p + 2))
  X₃ := cokernel (incl X (by omega : p ≤ p + 1))
  f := cokernel.map _ _ (𝟙 _) (incl X (by omega : p ≤ p + 1)) (by
      rw [Category.id_comp, incl_comp])
  g := cokernel.map _ _ (incl X (by omega : p + 1 ≤ p + 2)) (𝟙 _) (by
      rw [Category.comp_id, incl_comp])
  zero := by
    apply coequalizer.hom_ext
    simp

instance (X : CochainComplex.Filtered AZ) {p q : ℤ} (h : p ≤ q) : Mono (incl X h) := X.2.1 _

lemma grSES_shortExact (X : CochainComplex.Filtered AZ) (p : ℤ) : (grSES X p).ShortExact := by
  have sq : IsPullback (incl X (by omega : p + 1 ≤ p + 2)) (𝟙 _) (incl X (by omega : p ≤ p + 1))
      (incl X (by omega : p ≤ p + 2)) :=
    ⟨⟨by rw [Category.id_comp, incl_comp]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd)
      (fun s => by
        rw [← cancel_mono (incl X (by omega : p ≤ p + 1)), Category.assoc, incl_comp,
          s.condition])
      (fun s => Category.comp_id _)
      (fun s m _ h => by rw [← h, Category.comp_id])⟩⟩
  have hf : Mono (grSES X p).f := Abelian.mono_cokernel_map_of_isPullback sq
  have eg : cokernel.π (incl X (by omega : p ≤ p + 2)) ≫ (grSES X p).g =
      cokernel.π (incl X (by omega : p ≤ p + 1)) := by simp [grSES]
  have ef : incl X (by omega : p ≤ p + 1) ≫ cokernel.π (incl X (by omega : p ≤ p + 2)) =
      cokernel.π (incl X (by omega : p + 1 ≤ p + 2)) ≫ (grSES X p).f := by simp [grSES]
  have : Epi (cokernel.π (incl X (by omega : p ≤ p + 1))) := coequalizer.π_epi
  have hg : Epi (grSES X p).g := @epi_of_epi_fac _ _ _ _ _ _ _ _ this eg
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ ?_) hf hg
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun {W} h hh => cokernel.desc _ (cokernel.π _ ≫ h) ?_) ?_ ?_
  · erw [← Category.assoc, ef, Category.assoc, hh, comp_zero]
  · intro W h hh
    apply coequalizer.hom_ext
    simp [grSES]
  · intro W h hh m hm
    apply coequalizer.hom_ext
    change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
    rw [cokernel.π_desc, ← hm]
    erw [← Category.assoc, eg]
    rfl

/-- The `E₁` differential `d₁ : H^p(Gr^p) → H^{p+1}(Gr^{p+1})`. -/
noncomputable def d1 (X : CochainComplex.Filtered AZ) (p : ℤ) :
    (cokernel (incl X (by omega : p ≤ p + 1))).homology p ⟶
      (cokernel (incl X (by omega : p + 1 ≤ p + 2))).homology (p + 1) :=
  (grSES_shortExact X p).δ p (p + 1) (by simp)

/-- The short exact sequence `0 → F^q/F^r → F^p/F^r → F^p/F^q → 0` for `p ≤ q ≤ r`. -/
noncomputable def ses3 (X : CochainComplex.Filtered AZ) {p q r : ℤ} (hpq : p ≤ q)
    (hqr : q ≤ r) : ShortComplex (CochainComplex AZ ℤ) where
  X₁ := cokernel (incl X hqr)
  X₂ := cokernel (incl X (hpq.trans hqr))
  X₃ := cokernel (incl X hpq)
  f := cokernel.map _ _ (𝟙 _) (incl X hpq) (by rw [Category.id_comp, incl_comp])
  g := cokernel.map _ _ (incl X hqr) (𝟙 _) (by rw [Category.comp_id, incl_comp])
  zero := by
    apply coequalizer.hom_ext
    simp

lemma ses3_shortExact (X : CochainComplex.Filtered AZ) {p q r : ℤ} (hpq : p ≤ q)
    (hqr : q ≤ r) : (ses3 X hpq hqr).ShortExact := by
  have sq : IsPullback (incl X hqr) (𝟙 _) (incl X hpq) (incl X (hpq.trans hqr)) :=
    ⟨⟨by rw [Category.id_comp, incl_comp]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd)
      (fun s => by rw [← cancel_mono (incl X hpq), Category.assoc, incl_comp, s.condition])
      (fun s => Category.comp_id _)
      (fun s m _ h => by rw [← h, Category.comp_id])⟩⟩
  have hf : Mono (ses3 X hpq hqr).f := Abelian.mono_cokernel_map_of_isPullback sq
  have eg : cokernel.π (incl X (hpq.trans hqr)) ≫ (ses3 X hpq hqr).g =
      cokernel.π (incl X hpq) := by simp [ses3]
  have ef : incl X hpq ≫ cokernel.π (incl X (hpq.trans hqr)) =
      cokernel.π (incl X hqr) ≫ (ses3 X hpq hqr).f := by simp [ses3]
  have : Epi (cokernel.π (incl X hpq)) := coequalizer.π_epi
  have hg : Epi (ses3 X hpq hqr).g := @epi_of_epi_fac _ _ _ _ _ _ _ _ this eg
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ ?_) hf hg
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun {W} h hh => cokernel.desc _ (cokernel.π _ ≫ h) ?_) ?_ ?_
  · erw [← Category.assoc, ef, Category.assoc, hh, comp_zero]
  · intro W h hh
    apply coequalizer.hom_ext
    simp [ses3]
  · intro W h hh m hm
    apply coequalizer.hom_ext
    change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
    rw [cokernel.π_desc, ← hm]
    erw [← Category.assoc, eg]
    rfl

/-- The `E₁` differential `H^p(F^p/F^q) ⟶ H^q(F^q/F^r)` (`q = p + 1`, `r = q + 1`). -/
noncomputable def e1d (X : CochainComplex.Filtered AZ) {p q r : ℤ} (hpq : p + 1 = q)
    (hqr : q + 1 = r) :
    (cokernel (incl X (by omega : p ≤ q))).homology p ⟶
      (cokernel (incl X (by omega : q ≤ r))).homology q :=
  (ses3_shortExact X (by omega : p ≤ q) (by omega : q ≤ r)).δ p q (by simp; omega)

/-- The morphism `(F^q/F^s → F^p/F^s → F^p/F^q) ⟶ (F^q/F^r → F^p/F^r → F^p/F^q)`. -/
@[simps]
noncomputable def ses3Map (X : CochainComplex.Filtered AZ) {p q r s : ℤ} (hpq : p ≤ q)
    (hqr : q ≤ r) (hrs : r ≤ s) :
    ses3 X hpq (hqr.trans hrs) ⟶ ses3 X hpq hqr where
  τ₁ := cokernel.map _ _ (incl X hrs) (𝟙 _) (by rw [Category.comp_id, incl_comp])
  τ₂ := cokernel.map _ _ (incl X hrs) (𝟙 _) (by rw [Category.comp_id, incl_comp])
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply coequalizer.hom_ext
    simp [ses3]
  comm₂₃ := by
    apply coequalizer.hom_ext
    simp [ses3]

/-- `d₁ ≫ d₁ = 0`: the `E₁` row of a filtered complex is a complex. -/
theorem e1d_comp_e1d (X : CochainComplex.Filtered AZ) {p q r s : ℤ} (hpq : p + 1 = q)
    (hqr : q + 1 = r) (hrs : r + 1 = s) : e1d X hpq hqr ≫ e1d X hqr hrs = 0 := by
  have hz := (ses3_shortExact X (by omega : q ≤ r) (by omega : r ≤ s)).comp_δ q r
    (by simp; omega)
  change HomologicalComplex.homologyMap
    (ses3Map X (by omega : p ≤ q) (by omega : q ≤ r) (by omega : r ≤ s)).τ₁ q ≫ _ = 0 at hz
  have h := HomologicalComplex.HomologySequence.δ_naturality_assoc
    (ses3Map X (by omega : p ≤ q) (by omega : q ≤ r) (by omega : r ≤ s))
    (ses3_shortExact X _ _) (ses3_shortExact X _ _) p q (by simp; omega)
    ((ses3_shortExact X (by omega : q ≤ r) (by omega : r ≤ s)).δ q r (by simp; omega))
  rw [hz, comp_zero, ses3Map_τ₃] at h
  erw [HomologicalComplex.homologyMap_id, Category.id_comp] at h
  unfold e1d
  exact h.symm

/-- The `E₁` row `⋯ → H^p(Gr^p X) → H^{p+1}(Gr^{p+1} X) → ⋯` of a filtered complex, with
differential `e1d` (the object part of the row functor of BBD 3.1.8). -/
noncomputable def e1Row (X : CochainComplex.Filtered AZ) : CochainComplex AZ ℤ :=
  CochainComplex.of (fun p => (cokernel (incl X (by omega : p ≤ p + 1))).homology p)
    (fun p => e1d X rfl rfl) (fun p => e1d_comp_e1d X rfl rfl rfl)

/-- The map `F^p X / F^q X ⟶ F^p Y / F^q Y` induced by a morphism of filtered complexes. -/
noncomputable def sqMap {X Y : CochainComplex.Filtered AZ} (f : X ⟶ Y) {p q : ℤ} (h : p ≤ q) :
    cokernel (incl X h) ⟶ cokernel (incl Y h) :=
  cokernel.map _ _ (f.hom.app _) (f.hom.app _) (f.hom.naturality _)

lemma sqMap_id (X : CochainComplex.Filtered AZ) {p q : ℤ} (h : p ≤ q) :
    sqMap (𝟙 X) h = 𝟙 _ := by
  apply coequalizer.hom_ext
  simp [sqMap]

lemma sqMap_comp {X Y Z : CochainComplex.Filtered AZ} (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (h : p ≤ q) : sqMap (f ≫ g) h = sqMap f h ≫ sqMap g h := by
  apply coequalizer.hom_ext
  simp [sqMap]

/-- The morphism `ses3 X ⟶ ses3 Y` induced by `f : X ⟶ Y`. -/
@[simps]
noncomputable def ses3Hom {X Y : CochainComplex.Filtered AZ} (f : X ⟶ Y) {p q r : ℤ}
    (hpq : p ≤ q) (hqr : q ≤ r) : ses3 X hpq hqr ⟶ ses3 Y hpq hqr where
  τ₁ := sqMap f hqr
  τ₂ := sqMap f (hpq.trans hqr)
  τ₃ := sqMap f hpq
  comm₁₂ := by
    apply coequalizer.hom_ext
    simp [ses3, sqMap]
  comm₂₃ := by
    apply coequalizer.hom_ext
    simp [ses3, sqMap]

/-- The `E₁` differential is natural in the filtered complex. -/
lemma e1d_naturality {X Y : CochainComplex.Filtered AZ} (f : X ⟶ Y) {p q r : ℤ}
    (hpq : p + 1 = q) (hqr : q + 1 = r) :
    e1d X hpq hqr ≫ HomologicalComplex.homologyMap (sqMap f (by omega : q ≤ r)) q =
      HomologicalComplex.homologyMap (sqMap f (by omega : p ≤ q)) p ≫ e1d Y hpq hqr :=
  HomologicalComplex.HomologySequence.δ_naturality
    (ses3Hom f (by omega : p ≤ q) (by omega : q ≤ r)) (ses3_shortExact X _ _)
    (ses3_shortExact Y _ _) p q (by simp; omega)

/-- The `E₁`-row functor `Filtered(ℤ-Mod) ⥤ C(ℤ-Mod)`, `X ↦ (H^p(Gr^p X), d₁)`: the object part
of the functor `G` of BBD 3.1.8, before it is descended to the filtered derived category. -/
noncomputable def e1RowFunctor : CochainComplex.Filtered AZ ⥤ CochainComplex AZ ℤ where
  obj := e1Row
  map f := CochainComplex.ofHom
    (fun p => HomologicalComplex.homologyMap (sqMap f (by omega : p ≤ p + 1)) p)
    (fun p => by
      simp only [e1Row, CochainComplex.of_d]
      exact (e1d_naturality f rfl rfl).symm)
  map_id X := by
    ext p : 1
    simp only [sqMap_id, HomologicalComplex.homologyMap_id]
    rfl
  map_comp f g := by
    ext p : 1
    simp only [sqMap_comp, HomologicalComplex.homologyMap_comp]
    rfl

lemma isIso_e1RowFunctor_map {X Y : CochainComplex.Filtered AZ} (f : X ⟶ Y)
    (hf : CochainComplex.Filtered.quasiIso AZ f) : IsIso (e1RowFunctor.map f) := by
  have : ∀ p : ℤ, IsIso ((e1RowFunctor.map f).f p) := fun p => by
    have := hf p
    have e : sqMap f (by omega : p ≤ p + 1) = (CochainComplex.gr p).map f.hom := by
      apply coequalizer.hom_ext
      simp only [sqMap, cokernel.π_desc]
      erw [cokernel.π_desc]
      rfl
    change IsIso (HomologicalComplex.homologyMap (sqMap f (by omega : p ≤ p + 1)) p)
    rw [e]
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 ((hf p).quasiIsoAt p)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The `E₁`-row functor descended to the filtered derived category,
`DF(ℤ-Mod) ⥤ C(ℤ-Mod)`: a filtered quasi-isomorphism induces isomorphisms on every
`H^p(Gr^p)`. -/
noncomputable def e1RowDF :
    FilteredDerivedCategory AZ ⥤ CochainComplex AZ ℤ :=
  Localization.Construction.lift e1RowFunctor fun _ _ f hf => isIso_e1RowFunctor_map f hf

/-- `e1RowDF` restricted along the localization functor is the `E₁`-row functor. -/
noncomputable def e1RowDFIso :
    (CochainComplex.Filtered.quasiIso AZ).Q ⋙ e1RowDF ≅ e1RowFunctor :=
  eqToIso (Localization.Construction.fac _ _)

lemma isZero_e1Row_X_of_le_bot (X : CochainComplex.Filtered AZ) (a : ℤ)
    (ha : ∀ i : ℤ∞, i ≤ ii a → IsIso (X.obj.map (homOfLE (bot_le : ⊥ ≤ i)).op))
    (p : ℤ) (hp : p < a) : IsZero ((e1Row X).X p) := by
  have h1 := ha (ii (p + 1)) (ii_le (by omega))
  have h0 := ha (ii p) (ii_le (by omega))
  have : IsIso (incl X (by omega : p ≤ p + 1)) := by
    have e : incl X (by omega : p ≤ p + 1) ≫ X.obj.map (homOfLE (bot_le : ⊥ ≤ ii p)).op =
        X.obj.map (homOfLE (bot_le : ⊥ ≤ ii (p + 1))).op := by
      rw [← Functor.map_comp]; rfl
    exact IsIso.of_isIso_fac_right e
  have hz : IsZero (cokernel (incl X (by omega : p ≤ p + 1))) := isZero_cokernel_of_epi _
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    ((HomologicalComplex.eval _ _ p).map_isZero hz)

lemma isZero_e1Row_X_of_ge_top (X : CochainComplex.Filtered AZ) (b : ℤ)
    (hb : ∀ i : ℤ∞, ii b ≤ i → IsZero (X.obj.obj (op i)))
    (p : ℤ) (hp : b < p) : IsZero ((e1Row X).X p) := by
  have hz : IsZero (cokernel (incl X (by omega : p ≤ p + 1))) :=
    IsZero.of_epi (cokernel.π _) (hb _ (ii_le hp.le))
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    ((HomologicalComplex.eval _ _ p).map_isZero hz)

/-- The `E₁` row of a finitely filtered complex is a bounded complex. -/
lemma e1Row_bounded (X : CochainComplex.Filtered AZ) :
    ∃ a b : ℤ, (e1Row X).IsStrictlyGE a ∧ (e1Row X).IsStrictlyLE b := by
  obtain ⟨-, a, b, ha, hb⟩ := X.2
  exact ⟨a, b, (CochainComplex.isStrictlyGE_iff _ _).2 fun p hp =>
      isZero_e1Row_X_of_le_bot X a ha p hp,
    (CochainComplex.isStrictlyLE_iff _ _).2 fun p hp => isZero_e1Row_X_of_ge_top X b hb p hp⟩

/-- The bounded complexes of objects of the heart of `tZtop`, the target of `BeteEquivalence`. -/
abbrev BoundedHeartComplexes :=
  ObjectProperty.FullSubcategory fun X : CochainComplex tZtop.heart.FullSubcategory ℤ =>
    ∃ a b : ℤ, X.IsStrictlyGE a ∧ X.IsStrictlyLE b

/-- The functor `G : DF(ℤ-Mod) ⥤ Cᵇ(heart)`, `(K, F) ↦ (H^p(Gr^p K), d₁)` transported to the heart
by `M ↦ M[0]`: on the bête objects this is the functor of the equivalence of BBD 3.1.8. -/
noncomputable def gDF : FilteredDerivedCategory AZ ⥤ BoundedHeartComplexes :=
  ObjectProperty.lift _ (e1RowDF ⋙ toHeart.mapHomologicalComplex _) fun K => by
    obtain ⟨a, b, ha, hb⟩ := e1Row_bounded K.as.obj
    exact ⟨a, b, (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).2 ha,
      (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff _ _ _).2 hb⟩

/-- The bête objects of `DF(ℤ-Mod)` for `tZtop`: those with every `(Gr^p K)[p]` in the heart. -/
abbrev BeteObjects :=
  ObjectProperty.FullSubcategory fun K : FilteredDerivedCategory AZ =>
    ∀ p : ℤ, tZtop.heart.map (⊤ : ObjectProperty (DerivedCategory AZ)).ι
      (((FilteredDerivedCategory.gr p).obj K)⟦p⟧)

/-- `G` on the bête objects: the candidate `equivalence.functor` of the intended model of
`BeteEquivalence tZtop`. -/
noncomputable def gBete : BeteObjects ⥤ BoundedHeartComplexes :=
  ObjectProperty.ι _ ⋙ gDF

end RT.Witnesses.CategoryTheory.Triangulated.TStructure.Gluing
