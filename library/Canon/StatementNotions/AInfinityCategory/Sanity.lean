import Canon.Lemmas.StatementNotions.AInfinityCategory.ConstantComplexes
import Canon.Lemmas.StatementNotions.AInfinityCategory.Enriched
import Canon.Lemmas.StatementNotions.OneBall.Affine
import Canon.Lemmas.StatementNotions.OneBall.Points
import Canon.Models.StatementNotions.PathCategory
import Canon.StatementNotions.AInfinityCategory

/-!
# Tests for disk-like A∞ `1`-categories

* Differential graded categories and the chains on the paths in a space are examples.
* If the complexes of morphisms do not depend on the interval, then an A∞ `1`-category is strictly a
  differential graded category, except that its identities are identities up to homotopy.
* Homeomorphisms between two intervals act by homotopic maps.  So the free modules on the points of
  intervals are not the morphisms of an A∞ `1`-category.
* The product morphisms on the unit interval determine those on the other intervals.
* Up to homotopy, composition on the unit interval is associative, product morphisms are its
  identities, and the action of the families of embeddings is unique.
-/

noncomputable section

namespace PLBlob.AInfinityCategorySanity

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w

variable {K : Type w} [CommRing K]

section Examples

/-- A differential graded category gives an A∞ `1`-category whose complexes of morphisms do not
depend on the interval. -/
theorem exists_of_enriched (C : Type) [EnrichedCategory (ChainComplex (ModuleCat.{w} K) ℕ) C] :
    ∃ A : AInfinityCategory fun x y : C => (Functor.const OneBall).obj
      (x ⟶[ChainComplex (ModuleCat.{w} K) ℕ] y),
      (A.comp = fun x y z _ _ _ _ _ => eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z) ∧
        A.product = fun x _ => eId (ChainComplex (ModuleCat.{w} K) ℕ) x :=
  AInfinityCategory.exists_of_enriched C

/-- The chains on the maps from intervals to a space form an A∞ `1`-category, with the points of the
space as objects, the gluing of maps as composition and the constant maps as product morphisms. -/
theorem exists_of_paths (K : Type) [CommRing K] (T : Type) [TopologicalSpace T] :
    ∃ A : AInfinityCategory fun x y : T => PathCategory.chains K {x} {y},
      A.comp = (fun x y z => PathCategory.comp K {x} y {z}) ∧ A.product = PathCategory.product K :=
  PathCategory.exists_category T K

end Examples

section Properties

variable {Obj : Type} {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- Homeomorphisms of the unit interval act by maps homotopic to the identity. -/
theorem nonempty_homotopy_unit (A : AInfinityCategory hom) (x y : Obj) (f : OneBall.unit ⟶ .unit) :
    Nonempty (Homotopy ((hom x y).map f) (𝟙 _)) := by
  have h := A.nonempty_homotopy x y le_rfl zero_lt_one le_rfl f
  rwa [GluingMap.padAbove_self, GluingMap.padBelow_self, Category.comp_id, Category.comp_id] at h

/-- Any two homeomorphisms between the same intervals act by homotopic maps. -/
theorem nonempty_homotopy_map (A : AInfinityCategory hom) (x y : Obj) {J J' : OneBall}
    (f g : J ⟶ J') : Nonempty (Homotopy ((hom x y).map f) ((hom x y).map g)) := by
  obtain ⟨e⟩ := OneBall.nonempty_hom .unit J
  have he := OneBall.isIso e
  have hg := OneBall.isIso g
  obtain ⟨h⟩ := nonempty_homotopy_unit A x y (e ≫ f ≫ inv g ≫ inv e)
  refine ⟨(Homotopy.ofEq ?_).trans (((h.compLeft ((hom x y).map (inv e))).compRight
    ((hom x y).map (e ≫ g))).trans (Homotopy.ofEq ?_))⟩
  · simp [← Functor.map_comp]
  · rw [Category.comp_id, ← Functor.map_comp, IsIso.inv_hom_id_assoc]

/-- **Complexes that do not depend on the interval** are the morphisms of an A∞ `1`-category only if
composition and product morphisms do not depend on the intervals either: it is a differential graded
category, strictly associative and with strictly idempotent identities, which are identities up to
homotopy. -/
theorem exists_eq_const {C : Obj → Obj → ChainComplex (ModuleCat.{w} K) ℕ}
    (A : AInfinityCategory fun x y => (Functor.const OneBall).obj (C x y)) :
    ∃ (comp : ∀ x y z, C x y ⊗ C y z ⟶ C x z) (one : ∀ x, 𝟙_ _ ⟶ C x x),
      (A.comp = fun x y z _ _ _ _ _ => comp x y z) ∧ (A.product = fun x _ => one x) ∧
        (∀ x y z t, comp x y z ▷ _ ≫ comp x z t =
          (α_ _ _ _).hom ≫ _ ◁ comp y z t ≫ comp x y t) ∧
        (∀ x, (λ_ _).inv ≫ (one x ⊗ₘ one x) ≫ comp x x x = one x) ∧
        (∀ x y, Nonempty (Homotopy ((λ_ _).inv ≫ one x ▷ _ ≫ comp x x y) (𝟙 _))) ∧
        ∀ x y, Nonempty (Homotopy ((ρ_ _).inv ≫ _ ◁ one y ≫ comp x y y) (𝟙 _)) :=
  A.exists_eq_const

/-- The product morphisms on all intervals are determined by those on the unit interval. -/
theorem product_eq_of_unit (A B : AInfinityCategory hom)
    (h : ∀ x, A.product x .unit = B.product x .unit) : A.product = B.product := by
  funext x J
  obtain ⟨f⟩ := OneBall.nonempty_hom .unit J
  rw [← A.product_map x f, h, B.product_map]

/-- The action of the families of embeddings is determined up to homotopy, even by the complexes of
morphisms alone. -/
theorem nonempty_homotopy_families (A B : AInfinityCategory hom) (x y : Obj) :
    Nonempty (Homotopy (A.families x y) (B.families x y)) := by
  have key (C : AInfinityCategory hom) :
      Nonempty (Homotopy (C.families x y) (trivialAction _ (simplices.obj (embeddings ∅)))) := by
    obtain ⟨h⟩ := nonempty_homotopy_trivialAction (C.vertexChain_one_families x y) (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Mon.id_hom', id_whiskerRight, Category.id_comp] at h
    exact ⟨h⟩
  obtain ⟨⟨h⟩, ⟨h'⟩⟩ := And.intro (key A) (key B)
  exact ⟨h.trans h'.symm⟩

/-- Up to homotopy, composition with a product morphism is the identity. -/
theorem nonempty_homotopy_product_comp (A : AInfinityCategory hom) (x y : Obj) {t : ℝ} (h : 0 < t)
    (h' : t < 1) (f : OneBall.unit ⟶ .mk h') :
    Nonempty (Homotopy ((λ_ _).inv ≫ (A.product x _ ⊗ₘ (hom x y).map f) ≫ A.comp x x y h h')
      (𝟙 _)) := by
  have := A.nonempty_homotopy x y h.le h' le_rfl f
  rwa [GluingMap.padAbove_self, Category.id_comp, GluingMap.padBelow, dif_pos h,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← tensorHom_def_assoc] at this

/-- Up to homotopy, composition with a product morphism is the identity. -/
theorem nonempty_homotopy_comp_product (A : AInfinityCategory hom) (x y : Obj) {t : ℝ} (h : 0 < t)
    (h' : t < 1) (f : OneBall.unit ⟶ .mk h) :
    Nonempty (Homotopy ((ρ_ _).inv ≫ ((hom x y).map f ⊗ₘ A.product y _) ≫ A.comp x y y h h')
      (𝟙 _)) := by
  have := A.nonempty_homotopy x y le_rfl h h'.le f
  rwa [GluingMap.padBelow_self, Category.comp_id, GluingMap.padAbove, dif_pos h',
    rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc] at this

/-- Up to homotopy, the composition of morphisms on the unit interval, along homeomorphisms to its
halves, is associative. -/
theorem exists_homotopy_assoc (A : AInfinityCategory hom) :
    ∃ (e : OneBall.unit ⟶ .mk one_half_pos) (e' : OneBall.unit ⟶ .mk one_half_lt_one),
      ∀ x y z t : Obj, Nonempty (Homotopy
        ((((hom x y).map e ⊗ₘ (hom y z).map e') ≫ A.comp x y z _ _) ▷ _ ≫
          ((hom x z).map e ⊗ₘ (hom z t).map e') ≫ A.comp x z t _ _)
        ((α_ _ _ _).hom ≫ _ ◁ (((hom y z).map e ⊗ₘ (hom z t).map e') ≫ A.comp y z t _ _) ≫
          ((hom x y).map e ⊗ₘ (hom y t).map e') ≫ A.comp x y t _ _)) := by
  obtain ⟨e, e', k, H⟩ := GluingMap.exists_reassociation
  refine ⟨e, e', fun x y z t => ?_⟩
  obtain ⟨h⟩ := nonempty_homotopy_unit A x t k
  exact ⟨(Homotopy.ofEq (Category.comp_id _).symm).trans ((h.compLeft _).symm.trans (Homotopy.ofEq
    (H (A.comp_natural x y z) (A.comp_natural x z t) (A.comp_natural y z t)
      (A.comp_assoc x y z t))))⟩

/-- The free modules on the points of intervals are not the morphisms of an A∞ `1`-category:
homeomorphisms act by different maps on them. -/
theorem isEmpty_points [Nontrivial K] :
    IsEmpty (AInfinityCategory fun _ _ : Unit => OneBall.points K) := ⟨fun A =>
  have ⟨f, hf⟩ := OneBall.exists_isEmpty_homotopy_points K
  have ⟨h⟩ := nonempty_homotopy_unit A () () f
  hf.false h⟩

end Properties

end PLBlob.AInfinityCategorySanity

end
