/-
Tests for the front boundary functor.
-/
import Canon.FurtherTheory.CobordismBraiding.Sanity
import Canon.Kirby.HandlebodyCategory.Sanity
import Canon.Lemmas.StatementNotions.RelativeCobordism.BraidingDiagram
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugExists
import Canon.Lemmas.StatementNotions.RelativeCobordism.PresentedUndotted
import Canon.StatementNotions.FrontBoundary
import Canon.StatementNotions.PresentedCobordism.Witnesses.Unknots

/-!
# Tests for the front boundary functor

Every 2-handlebody has a Kirby tangle that presents a cobordism, and only this one can be its front
boundary.  For identities, crossings, composites and sums it is the identity, the standard crossing,
the composite and the sum.  So a functor that sends 2-handlebodies to their front boundaries is
braided and strict monoidal, and there is one at most.  It does not see whether a handle is a dotted
unknot or an undotted one.
-/

noncomputable section

open CategoryTheory MonoidalCategory FurtherTheory FiniteTypeFoundations Kirby
open CategoryTheory.Functor.LaxMonoidal
open Kirby.KirbyTangleCat (homMk)
open Kirby.HandlebodyCat (tangle ofDiagram representatives)
open Kirby.HandlebodyCategorySanity (closed_admissible comp_mem_representatives
  idDiagram_mem_representatives representatives_nonempty tangle_isAdmissible)
open StatementNotions.RelativeCobordismCat (of)

namespace StatementNotions.FrontBoundarySanity

variable {X Y Z X' Y' : HandlebodyCat} {B B' : HandlebodyCat ⥤ RelativeCobordismCat}

/-! ### The front boundary of a 2-handlebody -/

/-- **A 2-handlebody has one front boundary at most.** -/
theorem of_unique {f : X ⟶ Y} {x y : of X.genus ⟶ of Y.genus} (hx : IsFrontBoundary.Of f x)
    (hy : IsFrontBoundary.Of f y) : x = y :=
  let ⟨D, hD⟩ := representatives_nonempty f
  (hx D hD).unique (hy D hD)

/-- What a Kirby tangle of a 2-handlebody presents is its front boundary. -/
theorem eq_of_mem {f : X ⟶ Y} {D : KirbyDiagram (2 * X.genus) (2 * Y.genus)}
    (hD : D ∈ representatives f) {x y : of X.genus ⟶ of Y.genus} (hx : PresentsCobordism D x)
    (hy : IsFrontBoundary.Of f y) : y = x :=
  (hy D hD).unique hx

/-- **Every 2-handlebody has a Kirby tangle that presents a cobordism**, and nothing else can be its
front boundary. -/
theorem exists_value (f : X ⟶ Y) : ∃ x : of X.genus ⟶ of Y.genus,
    (∃ D ∈ representatives f, PresentsCobordism D x) ∧ ∀ y, IsFrontBoundary.Of f y → y = x :=
  let ⟨D, hD⟩ := representatives_nonempty f
  let ⟨x, hx⟩ := exists_presentsCobordism_iff.2 hD.1
  ⟨x, ⟨D, hD, hx⟩, fun _ => eq_of_mem hD hx⟩

/-- **The front boundary of an identity is the identity.** -/
theorem of_id (s : ℕ) : (∃ D ∈ representatives (𝟙 (HandlebodyCat.mk s)),
      PresentsCobordism D (𝟙 (of s))) ∧
    ∀ x, IsFrontBoundary.Of (𝟙 (HandlebodyCat.mk s)) x → x = 𝟙 (of s) :=
  ⟨⟨_, idDiagram_mem_representatives s, presentsCobordism_idDiagram s⟩,
    fun _ => eq_of_mem (idDiagram_mem_representatives s) (presentsCobordism_idDiagram s)⟩

/-- **The front boundary of the crossing of two bundles of handles** is the standard crossing of two
identity cobordisms. -/
theorem of_braiding (s t : ℕ) : ∃ c, IsCobordismBraiding s t c ∧
    (∃ D ∈ representatives (β_ (HandlebodyCat.mk s) (HandlebodyCat.mk t)).hom,
      PresentsCobordism D c) ∧
    ∀ x, IsFrontBoundary.Of (β_ (HandlebodyCat.mk s) (HandlebodyCat.mk t)).hom x → x = c :=
  let ⟨D, c, hD, hx, hc⟩ := exists_presentsCobordism_braiding s t
  ⟨c, hc, ⟨D, ⟨tangle_isAdmissible _ hD, hD⟩, hx⟩,
    fun _ => eq_of_mem ⟨tangle_isAdmissible _ hD, hD⟩ hx⟩

/-- It is not the crossing the other way: passing twice does not give the identity. -/
theorem of_braiding_comp_self_ne {x : of 1 ⊗ of 1 ⟶ of 1 ⊗ of 1}
    (h : IsFrontBoundary.Of (β_ (HandlebodyCat.mk 1) (HandlebodyCat.mk 1)).hom x) :
    x ≫ x ≠ 𝟙 _ := by
  obtain ⟨c, hc, -, hu⟩ := of_braiding 1 1
  obtain rfl := hu x h
  exact CobordismBraidingSanity.isCobordismBraiding_comp_self_ne hc

/-- **The front boundary of a composite** is the composite of the front boundaries. -/
theorem of_comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : of X.genus ⟶ of Y.genus} {y : of Y.genus ⟶ of Z.genus}
    {z : of X.genus ⟶ of Z.genus} (hx : IsFrontBoundary.Of f x) (hy : IsFrontBoundary.Of g y)
    (hz : IsFrontBoundary.Of (f ≫ g) z) : z = x ≫ y :=
  let ⟨D, hD⟩ := representatives_nonempty f
  let ⟨E, hE⟩ := representatives_nonempty g
  eq_of_mem (comp_mem_representatives hD hE) ((hx D hD).comp (hy E hE)) hz

/-- Diagrams of two 2-handlebodies side by side are one of their boundary connected sum. -/
theorem exists_mem_representatives_tensorHom {f : X ⟶ Y} {g : X' ⟶ Y'}
    {D : KirbyDiagram (2 * X.genus) (2 * Y.genus)} {E : KirbyDiagram (2 * X'.genus) (2 * Y'.genus)}
    (hD : D ∈ representatives f) (hE : E ∈ representatives g) :
    ∃ T ∈ representatives (f ⊗ₘ g), D.tensor E ≍ T := by
  have key : ∀ {a b : ℕ} (ha : a = 2 * X.genus + 2 * X'.genus)
      (hb : 2 * Y.genus + 2 * Y'.genus = b), ∃ T : KirbyDiagram a b, D.tensor E ≍ T ∧
        homMk T = eqToHom (congrArg KirbyTangleCat.mk ha) ≫ homMk (D.tensor E) ≫
          eqToHom (congrArg KirbyTangleCat.mk hb) := by
    rintro _ _ rfl rfl
    exact ⟨_, .rfl, by simp⟩
  obtain ⟨T, hT, e⟩ := key (Nat.mul_add 2 _ _) (Nat.mul_add 2 _ _).symm
  have h : homMk T = tangle (f ⊗ₘ g) := by
    rw [e, HandlebodyCat.tangle_tensorHom, ← show homMk D = tangle f from hD.2,
      ← show homMk E = tangle g from hE.2]
    rfl
  exact ⟨T, ⟨tangle_isAdmissible _ h, h⟩, hT⟩

/-- **The front boundary of a boundary connected sum** is the sum of the front boundaries. -/
theorem of_tensorHom {f : X ⟶ Y} {g : X' ⟶ Y'} {x : of X.genus ⟶ of Y.genus}
    {y : of X'.genus ⟶ of Y'.genus} {z : of (X ⊗ X').genus ⟶ of (Y ⊗ Y').genus}
    (hx : IsFrontBoundary.Of f x) (hy : IsFrontBoundary.Of g y)
    (hz : IsFrontBoundary.Of (f ⊗ₘ g) z) : z = x ⊗ₘ y :=
  let ⟨D, hD⟩ := representatives_nonempty f
  let ⟨E, hE⟩ := representatives_nonempty g
  let ⟨_, hT, e⟩ := exists_mem_representatives_tensorHom hD hE
  eq_of_mem hT ((hx D hD).tensor (hy E hE) e) hz

/-! ### Closed diagrams -/

/-- A link diagram is a Kirby tangle of its 2-handlebody. -/
theorem mem_representatives_ofDiagram (D : KirbyDiagram 0 0) :
    D ∈ representatives (ofDiagram (g := 0) (h := 0) D) :=
  ⟨tangle_isAdmissible _ (closed_admissible D).symm, (closed_admissible D).symm⟩

/-- **The front boundary of `ℂP²` without a ball is the ball**, as a cobordism of discs. -/
theorem of_curledUnknot {x : of 0 ⟶ of 0}
    (h : IsFrontBoundary.Of (ofDiagram (g := 0) (h := 0) curledUnknot) x) : x = 𝟙 (of 0) :=
  eq_of_mem (mem_representatives_ofDiagram _) presentsCobordism_curledUnknot h

/-- **The front boundary of `S² × D²` is not the ball.** -/
theorem not_of_unknot : ¬ IsFrontBoundary.Of
    (ofDiagram (g := 0) (h := 0) (KirbyDiagram.cup.comp KirbyDiagram.cap)) (𝟙 (of 0)) := fun h =>
  let ⟨_, hx, hne⟩ := exists_presentsCobordism_unknot
  hne (hx.unique (h _ (mem_representatives_ofDiagram _)))

/-- **The front boundary does not change when dots are erased.** -/
theorem of_eraseDots {f g : X ⟶ Y} {D : KirbyDiagram (2 * X.genus) (2 * Y.genus)}
    (hf : D ∈ representatives f) (hg : KirbyReading.eraseDots D ∈ representatives g)
    {x y : of X.genus ⟶ of Y.genus} (hx : IsFrontBoundary.Of f x) (hy : IsFrontBoundary.Of g y) :
    x = y :=
  (hx D hf).eraseDots.unique (hy _ hg)

/-- An undotted circle around no strands is an unknot without crossings. -/
theorem homMk_meridianCircle_zero : homMk (KirbyDiagram.meridianCircle 0) =
    homMk (KirbyDiagram.cup.comp KirbyDiagram.cap) := by
  have hβ : homMk ((KirbyDiagram.crossing 1 0).comp (KirbyDiagram.crossing 0 1)) =
      𝟙 (KirbyTangleCat.mk 1) := by
    change (β_ (KirbyTangleCat.mk 1) (𝟙_ KirbyTangleCat)).hom ≫
      (β_ (𝟙_ KirbyTangleCat) (KirbyTangleCat.mk 1)).hom = _
    rw [braiding_tensorUnit_right, braiding_tensorUnit_left]
    simp
    rfl
  have hm : homMk ((KirbyDiagram.id 1).tensor ((KirbyDiagram.crossing 1 0).comp
      (KirbyDiagram.crossing 0 1))) = 𝟙 (KirbyTangleCat.mk 2) := by
    rw [← KirbyTangleCat.tensorHom_homMk, hβ]
    exact KirbyTangleCat.id_tensorClass_id (KirbyTangleCat.mk 1) (KirbyTangleCat.mk 1)
  change (((𝟙 _ ≫ homMk (KirbyDiagram.cup.tensor (.id 0))) ≫ 𝟙 _) ≫ homMk _ ≫ 𝟙 _) ≫
    homMk (KirbyDiagram.cap.tensor (.id 0)) ≫ 𝟙 (KirbyTangleCat.mk 0) = homMk _ ≫ homMk _
  rw [KirbyTangleCat.homMk_sound (.tensor_zero _), KirbyTangleCat.homMk_sound (.tensor_zero _), hm]
  simp

/-! ### The functor -/

/-- **There is one front boundary functor at most.** -/
theorem isFrontBoundary_unique (h : IsFrontBoundary B) (h' : IsFrontBoundary B') : B = B' := by
  obtain ⟨hB, h⟩ := h
  obtain ⟨hB', h'⟩ := h'
  refine CategoryTheory.Functor.ext (fun X => (hB X).trans (hB' X).symm) fun X Y f => ?_
  have e := congrArg (fun x => eqToHom (hB X) ≫ x ≫ eqToHom (hB Y).symm)
    (of_unique (h X Y f) (h' X Y f))
  simpa using e

/-- The functor that sends 2-handlebodies to given front boundaries. -/
def ofValues (F : ∀ {X Y : HandlebodyCat}, (X ⟶ Y) → (of X.genus ⟶ of Y.genus))
    (hF : ∀ {X Y : HandlebodyCat} (f : X ⟶ Y), IsFrontBoundary.Of f (F f)) :
    HandlebodyCat ⥤ RelativeCobordismCat where
  obj X := of X.genus
  map := F
  map_id X := (of_id X.genus).2 _ (hF _)
  map_comp f g := of_comp (hF f) (hF g) (hF (f ≫ g))

section Values

variable {F : ∀ {X Y : HandlebodyCat}, (X ⟶ Y) → (of X.genus ⟶ of Y.genus)}
  {hF : ∀ {X Y : HandlebodyCat} (f : X ⟶ Y), IsFrontBoundary.Of f (F f)}

/-- It is the front boundary functor. -/
theorem isFrontBoundary_ofValues : IsFrontBoundary (ofValues F hF) :=
  ⟨fun _ => rfl, fun _ _ f => (congrArg (IsFrontBoundary.Of f)
    ((Category.id_comp _).trans (Category.comp_id _))).mpr (hF f)⟩

/-- It takes boundary connected sums to boundary connected sums. -/
theorem ofValues_map_tensorHom (f : X ⟶ Y) (g : X' ⟶ Y') : (ofValues F hF).map (f ⊗ₘ g) =
    (ofValues F hF).map f ⊗ₘ (ofValues F hF).map g :=
  of_tensorHom (hF f) (hF g) (hF (f ⊗ₘ g))

/-- It is strict monoidal. -/
abbrev ofValuesMonoidal : (ofValues F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z => by
        rw [← tensorHom_id f Z, ofValues_map_tensorHom, CategoryTheory.Functor.map_id, tensorHom_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun Z f => by
        rw [← id_tensorHom Z f, ofValues_map_tensorHom, CategoryTheory.Functor.map_id, id_tensorHom]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        have e : (ofValues F hF).map (α_ X Y Z).hom =
            (α_ (of X.genus) (of Y.genus) (of Z.genus)).hom := by
          rw [HandlebodyCat.associator_eq, eqToIso.hom, eqToHom_map]
          rfl
        rw [e]
        change 𝟙 (of X.genus ⊗ of Y.genus) ▷ of Z.genus ≫
          𝟙 ((of X.genus ⊗ of Y.genus) ⊗ of Z.genus) ≫ (α_ _ _ _).hom =
            (α_ _ _ _).hom ≫ of X.genus ◁ 𝟙 (of Y.genus ⊗ of Z.genus) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        have e : (ofValues F hF).map (λ_ X).hom = (λ_ (of X.genus)).hom := by
          rw [HandlebodyCat.leftUnitor_eq, eqToIso.hom, eqToHom_map]
          rfl
        rw [e]
        change (λ_ (of X.genus)).hom = 𝟙 (𝟙_ RelativeCobordismCat) ▷ of X.genus ≫
          𝟙 (𝟙_ RelativeCobordismCat ⊗ of X.genus) ≫ (λ_ (of X.genus)).hom
        simp
      right_unitality := fun X => by
        have e : (ofValues F hF).map (ρ_ X).hom = (ρ_ (of X.genus)).hom := by
          rw [HandlebodyCat.rightUnitor_eq, eqToIso.hom, eqToHom_map]
          rfl
        rw [e]
        change (ρ_ (of X.genus)).hom = of X.genus ◁ 𝟙 (𝟙_ RelativeCobordismCat) ≫
          𝟙 (of X.genus ⊗ 𝟙_ RelativeCobordismCat) ≫ (ρ_ (of X.genus)).hom
        simp }

/-- It is braided for the braiding in which two identity cobordisms cross. -/
theorem ofValues_braided [BraidedCategory RelativeCobordismCat]
    (hβ : ∀ s t : ℕ, IsCobordismBraiding s t (β_ (of s) (of t)).hom) :
    ∃ _ : (ofValues F hF).Braided, ∀ X Y, ∃ e, μ (ofValues F hF) X Y = eqToHom e := by
  have hb : ∀ X Y : HandlebodyCat, (ofValues F hF).map (β_ X Y).hom =
      (β_ (of X.genus) (of Y.genus)).hom := fun X Y => by
    obtain ⟨c, hc, -, hu⟩ := of_braiding X.genus Y.genus
    exact (hu _ (hF (β_ X Y).hom)).trans
      ((CobordismBraidingSanity.existsUnique_isCobordismBraiding _ _).unique hc (hβ _ _))
  exact ⟨{ toMonoidal := ofValuesMonoidal
           braided := fun X Y => (Category.id_comp _).trans
            ((hb X Y).trans (Category.comp_id _).symm) }, fun _ _ => ⟨rfl, rfl⟩⟩

end Values

/-- The front boundary functor is the functor of the front boundaries. -/
theorem exists_eq_ofValues (h : IsFrontBoundary B) :
    ∃ (F : ∀ {X Y : HandlebodyCat}, (X ⟶ Y) → (of X.genus ⟶ of Y.genus))
      (hF : ∀ {X Y : HandlebodyCat} (f : X ⟶ Y), IsFrontBoundary.Of f (F f)), B = ofValues F hF :=
  let ⟨_, hf⟩ := h
  ⟨_, fun f => hf _ _ f, isFrontBoundary_unique h isFrontBoundary_ofValues⟩

/-- **The front boundary functor exists** just when all Kirby tangles of a 2-handlebody present one
cobordism. -/
theorem exists_isFrontBoundary_iff :
    (∃ B : HandlebodyCat ⥤ RelativeCobordismCat, IsFrontBoundary B) ↔
      ∀ (X Y : HandlebodyCat) (f : X ⟶ Y), ∃ x, IsFrontBoundary.Of f x := by
  refine ⟨fun ⟨B, hB, hf⟩ X Y f => ⟨_, hf X Y f⟩, fun hx => ?_⟩
  choose F hF using hx
  exact ⟨_, isFrontBoundary_ofValues (F := fun f => F _ _ f) (hF := hF _ _)⟩

/-- **The front boundary functor is a braided monoidal functor**: it takes boundary connected sums to
boundary connected sums, and the crossings of bundles of handles to those of identity cobordisms. -/
theorem exists_braided [BraidedCategory RelativeCobordismCat]
    (hβ : ∀ s t : ℕ, IsCobordismBraiding s t (β_ (of s) (of t)).hom) (h : IsFrontBoundary B) :
    ∃ _ : B.Braided, ∀ X Y : HandlebodyCat, ∃ e, μ B X Y = eqToHom e := by
  obtain ⟨F, hF, rfl⟩ := exists_eq_ofValues h
  exact ofValues_braided hβ

/-- A strict braided functor takes the braiding to the braiding. -/
theorem map_braiding_heq [BraidedCategory RelativeCobordismCat] [B.Braided]
    (h : ∀ X Y : HandlebodyCat, ∃ e, μ B X Y = eqToHom e) (X Y : HandlebodyCat) :
    B.map (β_ X Y).hom ≍ (β_ (B.obj X) (B.obj Y)).hom := by
  obtain ⟨e, he⟩ := h X Y
  obtain ⟨e', he'⟩ := h Y X
  have key := Functor.LaxBraided.braided (F := B) X Y
  rw [he, he'] at key
  exact ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq key)).trans (comp_eqToHom_heq _ _)

/-- **It is braided for no other braiding** of relative cobordisms. -/
theorem isCobordismBraiding_of_braided [BraidedCategory RelativeCobordismCat] [B.Braided]
    (h : IsFrontBoundary B) (hμ : ∀ X Y : HandlebodyCat, ∃ e, μ B X Y = eqToHom e) (s t : ℕ) :
    IsCobordismBraiding s t (β_ (of s) (of t)).hom := by
  obtain ⟨F, hF, rfl⟩ := exists_eq_ofValues h
  obtain ⟨c, hc, -, hu⟩ := of_braiding s t
  have e : (β_ (of s) (of t)).hom = F (β_ (HandlebodyCat.mk s) (HandlebodyCat.mk t)).hom :=
    (eq_of_heq (map_braiding_heq hμ (HandlebodyCat.mk s) (HandlebodyCat.mk t))).symm
  exact e.trans (hu _ (hF _)) ▸ hc

/-- **It is full** just when every relative cobordism is the front boundary of a 2-handlebody. -/
theorem full_iff (h : IsFrontBoundary B) : B.Full ↔
    ∀ (X Y : HandlebodyCat) (x : of X.genus ⟶ of Y.genus), ∃ f : X ⟶ Y, IsFrontBoundary.Of f x := by
  obtain ⟨F, hF, rfl⟩ := exists_eq_ofValues h
  refine ⟨fun _ X Y x => ?_, fun hf => ⟨fun {X Y} x => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := (ofValues F hF).map_surjective (X := X) (Y := Y) x
    exact ⟨f, hF f⟩
  · obtain ⟨f, hx⟩ := hf X Y x
    exact ⟨f, of_unique (hF f) hx⟩

/-- A constant functor is no front boundary: the genera are kept. -/
theorem not_isFrontBoundary_const : ¬ IsFrontBoundary ((Functor.const HandlebodyCat).obj (of 0)) :=
  fun h => zero_ne_one (α := ℕ) (h.1 HandlebodyCat.one)

/-- **`S¹ × B³` and `S² × D²` have one front boundary.** -/
theorem map_ring (h : IsFrontBoundary B) : B.map (ofDiagram (g := 0) (h := 0) (.ring 0)) =
    B.map (ofDiagram (g := 0) (h := 0) (KirbyDiagram.cup.comp KirbyDiagram.cap)) := by
  have e := homMk_meridianCircle_zero.trans (closed_admissible _).symm
  exact (cancel_mono _).1 ((cancel_epi _).1 (of_eraseDots (mem_representatives_ofDiagram (.ring 0))
    ⟨tangle_isAdmissible _ e, e⟩ (h.2 _ _ _) (h.2 _ _ _)))

/-- **Different 2-handlebodies may have one front boundary.** -/
theorem not_faithful (h : IsFrontBoundary B) : ¬ B.Faithful := fun _ =>
  HandlebodyCategorySanity.dotted_ne_unknot (B.map_injective (map_ring h))

end StatementNotions.FrontBoundarySanity

end
