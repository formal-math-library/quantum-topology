import Canon.Lemmas.Links2.Bicategory.CodiscretePseudofunctor
import Canon.Published2.Bicategory.Strictification.Restriction
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# Tests for the restriction in the strictification of a pseudofunctor

* Restriction is strictly functorial.
* The comparison of a pseudofunctor with its strictification is an equivalence at every object, and
  is natural up to isomorphism.
* Example: for a pseudofunctor with codiscrete values the families are computed.  Its identities
  need not act as identities, and the comparison need not be strictly natural.
-/

namespace Published2.Strictification.RestrictionSanity

universe v u v' u'

open CategoryTheory Opposite Bicategory

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {c d e : C}

/-! ### Strict functoriality -/

theorem ext_of_heq {X Y : Strictification F c} (h : ∀ ⦃d : C⦄ (f : d ⟶ c), X.obj f = Y.obj f)
    (h' : ∀ ⦃d e : C⦄ (f : d ⟶ c) (g : e ⟶ d) (gf : e ⟶ c) (w : g ≫ f = gf),
      HEq (X.iso f g gf w) (Y.iso f g gf w)) : X = Y := by
  obtain ⟨X, iX, _, _⟩ := X
  obtain ⟨Y, iY, _, _⟩ := Y
  obtain rfl : X = Y := by funext d f; exact h f
  obtain rfl : iX = iY := by funext d e f g gf w; exact eq_of_heq (h' f g gf w)
  rfl

theorem hom_heq {X X' Y Y' : Strictification F c} (hX : X = X') (hY : Y = Y') {φ : X ⟶ Y}
    {ψ : X' ⟶ Y'} (h : ∀ ⦃d : C⦄ (f : d ⟶ c), HEq (φ.app f) (ψ.app f)) : HEq φ ψ := by
  subst hX hY
  exact heq_of_eq (Hom.ext (by funext d f; exact eq_of_heq (h f)))

theorem iso_heq (X : Strictification F c) {f f' : d ⟶ c} (g : e ⟶ d) {h h' : e ⟶ c} (hf : f = f')
    (hh : h = h') (w : g ≫ f = h) (w' : g ≫ f' = h') : HEq (X.iso f g h w) (X.iso f' g h' w') := by
  subst hf hh
  rfl

theorem app_heq {X Y : Strictification F c} (φ : X ⟶ Y) {f f' : d ⟶ c} (hf : f = f') :
    HEq (φ.app f) (φ.app f') := by
  subst hf
  rfl

/-- The restriction along an identity is the identity. -/
theorem restrict_id : restrict (F := F) (𝟙 c) = 𝟭 _ := by
  have h (X : Strictification F c) : (restrict (𝟙 c)).obj X = X :=
    ext_of_heq (fun d f => congrArg (@X.obj d) (Category.comp_id f)) fun d e f g gf w =>
      iso_heq X g (Category.comp_id f) (Category.comp_id gf) _ w
  exact Functor.hext h fun X Y φ => hom_heq (h X) (h Y) fun d f => app_heq φ (Category.comp_id f)

/-- The restriction along a composite is the composite of the restrictions. -/
theorem restrict_comp (u : d ⟶ c) (v : e ⟶ d) :
    restrict (F := F) (v ≫ u) = restrict u ⋙ restrict v := by
  have h (X : Strictification F c) :
      (restrict (v ≫ u)).obj X = (restrict v).obj ((restrict u).obj X) :=
    ext_of_heq (fun d f => congrArg (@X.obj d) (Category.assoc f v u).symm) fun d e f g gf w =>
      iso_heq X g (Category.assoc f v u).symm (Category.assoc gf v u).symm _ _
  exact Functor.hext h fun X Y φ =>
    hom_heq (h X) (h Y) fun d f => app_heq φ (Category.assoc f v u).symm

/-! ### The comparison -/

/-- A compatible family of isomorphisms is an isomorphism. -/
def isoMk {X Y : Strictification F c} (i : ∀ ⦃d : C⦄ (f : d ⟶ c), X.obj f ≅ Y.obj f)
    (h : ∀ ⦃d e : C⦄ (f : d ⟶ c) (g : e ⟶ d) (gf : e ⟶ c) (w : g ≫ f = gf),
      (F.map g.op.toLoc).toFunctor.map (i f).hom ≫ (Y.iso f g gf).hom =
        (X.iso f g gf).hom ≫ (i gf).hom) : X ≅ Y where
  hom := { app _ f := (i f).hom, naturality := h }
  inv :=
    { app _ f := (i f).inv
      naturality _ _ f g gf w := by
        rw [← cancel_epi ((F.map g.op.toLoc).toFunctor.map (i f).hom), ← Functor.map_comp_assoc,
          Iso.hom_inv_id, Functor.map_id, Category.id_comp, reassoc_of% h f g gf w, Iso.hom_inv_id,
          Category.comp_id] }
  hom_inv_id := Hom.ext (by funext d f; exact (i f).hom_inv_id)
  inv_hom_id := Hom.ext (by funext d f; exact (i f).inv_hom_id)

/-- A family is isomorphic to the family of the restrictions of its object at the identity. -/
def ofIso (X : Strictification F c) : (of F c).obj (X.obj (𝟙 c)) ≅ X :=
  isoMk (fun d f => X.iso (𝟙 c) f f) fun d e f g gf w => by
    rw [← X.iso_comp (𝟙 c) f g f gf gf (by simp) w w]
    exact ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc)).inv_hom_id_app_assoc
      (X.obj (𝟙 c)) _).symm

/-- The strictification of a pseudofunctor is equivalent to it at every object. -/
theorem isEquivalence_of : (of F c).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (of F c)
    { obj := fun X => X.obj (𝟙 c)
      map := fun φ => φ.app (𝟙 c) }
    (NatIso.ofComponents (fun x => ((Cat.Hom.toNatIso (F.mapId (.mk (op c)))).app x).symm)
      fun φ => (F.mapId (.mk (op c))).inv.toNatTrans.naturality φ)
    (NatIso.ofComponents ofIso fun φ =>
      Hom.ext (by funext d f; exact φ.naturality (𝟙 c) f f (by simp)))).isEquivalence_functor

/-- The comparison with the strictification is natural up to isomorphism. -/
theorem nonempty_of_iso (u : d ⟶ c) :
    Nonempty ((F.map u.op.toLoc).toFunctor ⋙ of F d ≅ of F c ⋙ restrict u) :=
  ⟨NatIso.ofComponents (fun x => isoMk (fun e f =>
      ((Cat.Hom.toNatIso (F.mapComp' u.op.toLoc f.op.toLoc (f ≫ u).op.toLoc)).app x).symm)
      fun e k f g gf w =>
        F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app u.op.toLoc f.op.toLoc g.op.toLoc
          (f ≫ u).op.toLoc gf.op.toLoc (gf ≫ u).op.toLoc (by cat_disch) (by cat_disch)
          (by cat_disch) x)
    fun φ => Hom.ext (by
      funext e f
      exact F.mapComp'_inv_naturality u.op.toLoc f.op.toLoc (f ≫ u).op.toLoc (by cat_disch) φ)⟩

/-! ### An example -/

variable (A : C → Type*) (φ : ∀ ⦃c d : C⦄, (d ⟶ c) → A c → A d)

/-- Example: in the family of an object `a` of a codiscrete category, the object of an arrow `f` is
the image of `a` under the map of `f`. -/
theorem of_codiscretePseudofunctor (a : A c) (f : d ⟶ c) :
    ((of (codiscretePseudofunctor A φ) c).obj ⟨a⟩).obj f = ⟨φ f a⟩ :=
  rfl

/-- Example: the identities of a pseudofunctor may exchange two objects, while they fix the families
of objects. -/
theorem exists_map_id_ne : ∃ (F : LocallyDiscrete (Fin 2)ᵒᵖ ⥤ᵖ Cat.{0, 0})
    (x : F.obj (.mk (op 1))), (F.map (𝟙 (1 : Fin 2)).op.toLoc).toFunctor.obj x ≠ x ∧
      ∀ X : Strictification F (1 : Fin 2), (restrict (𝟙 _)).obj X = X := by
  refine ⟨codiscretePseudofunctor (fun _ => Bool) fun _ _ _ b => !b, ⟨true⟩, fun h => ?_,
    fun X => ?_⟩
  · exact Bool.false_ne_true (congrArg Codiscrete.as h)
  · rw [restrict_id]
    rfl

/-- Example: for such a pseudofunctor the comparison is not strictly natural. -/
theorem exists_of_map_ne : ∃ (F : LocallyDiscrete (Fin 2)ᵒᵖ ⥤ᵖ Cat.{0, 0})
    (u : (0 : Fin 2) ⟶ 1) (x : F.obj (.mk (op 1))),
      (restrict u).obj ((of F 1).obj x) ≠ (of F 0).obj ((F.map u.op.toLoc).toFunctor.obj x) := by
  refine ⟨codiscretePseudofunctor (fun _ => Bool) fun _ _ _ b => !b, homOfLE (Fin.zero_le 1),
    ⟨true⟩, fun h => ?_⟩
  exact Bool.false_ne_true (congrArg (fun X => (X.obj (𝟙 0)).as) h)

end Published2.Strictification.RestrictionSanity
