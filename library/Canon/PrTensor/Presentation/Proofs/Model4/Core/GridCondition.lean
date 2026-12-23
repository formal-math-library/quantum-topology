import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridString
import Mathlib.CategoryTheory.Sigma.Basic

/-!
# Conditions on grids and categories of strings

A condition on grids is preserved by restriction. For such a condition, the strings of grids that
satisfy it form, with any vertices, a category; restriction along maps of subsets and monotone maps
in the three variables is functorial, and along identities in the variables of grids it only
restricts the vertices.

## Main definitions

* `BraidedDualizability.BrTensModel.GridCondition`: conditions on grids.
* `BraidedDualizability.BrTensModel.GridCondition.StringCat`: strings with any vertices.
* `BraidedDualizability.BrTensModel.GridCondition.restrictStrings`,
  `GridCondition.restrictVertices`: restriction.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

/-- A condition on grids that restriction preserves. -/
structure GridCondition (k : Type u) [Field k] where
  /-- The condition. -/
  holds : ∀ {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q], GridData k m P Q → Prop
  /-- It is preserved by restriction. -/
  pullback : ∀ {m m' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
    {L : GridData k m P Q} (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q),
    holds L → holds (L.pullback φ f e)

namespace GridCondition

/-- Two conditions at once. -/
protected def and (C D : GridCondition k) : GridCondition k where
  holds L := C.holds L ∧ D.holds L
  pullback φ f e h := ⟨C.pullback φ f e h.1, D.pullback φ f e h.2⟩

variable (k) in
/-- The Morita condition. -/
def morita : GridCondition k where
  holds L := L.IsMorita
  pullback φ f e h := h.pullback φ f e

variable (C : GridCondition k) (m : ℕ) (P Q : Type) [Preorder P] [Preorder Q]

/-- The grids satisfying a condition. -/
def Obj : Type (u + 1) :=
  { L : GridData k m P Q // C.holds L }

variable {C m P Q} {m' m'' : ℕ} {P' Q' P'' Q'' R R' R'' : Type} [Preorder P'] [Preorder Q']
  [Preorder P''] [Preorder Q''] [Preorder R] [Preorder R'] [Preorder R'']

/-- Restriction of a grid satisfying a condition. -/
def Obj.pullback (L : C.Obj m P Q) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    C.Obj m' P' Q' :=
  ⟨L.1.pullback φ f e, C.pullback φ f e L.2⟩

/-- Restriction of an object along identities changes nothing. -/
theorem Obj.pullback_id (L : C.Obj m P Q) :
    L.pullback (ColourMap.id m) OrderHom.id OrderHom.id = L :=
  Subtype.ext L.1.pullback_id

/-- Restrictions of objects compose. -/
theorem Obj.pullback_pullback (L : C.Obj m P Q) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) (ψ : ColourMap m'' m') (f' : P'' →o P') (e' : Q'' →o Q') :
    L.pullback (ψ.comp φ) (f.comp f') (e.comp e') = (L.pullback φ f e).pullback ψ f' e' :=
  Subtype.ext (L.1.pullback_pullback φ f e ψ f' e').symm

variable (C) in
/-- The strings over `R` with given vertices. -/
abbrev StringsWith (V : R → C.Obj m P Q) : Type (u + 1) :=
  GridString fun β ↦ (V β).1

variable (C m P Q R) in
/-- The strings over `R`, with any vertices. -/
abbrev StringCat : Type (u + 1) :=
  Σ V : R → C.Obj m P Q, C.StringsWith V

instance stringCatCategory : Category.{u + 1} (C.StringCat m P Q R) :=
  CategoryTheory.Sigma.sigma

/-- The inclusion of the strings with given vertices. -/
abbrev stringIncl (V : R → C.Obj m P Q) : C.StringsWith V ⥤ C.StringCat m P Q R :=
  CategoryTheory.Sigma.incl (C := fun W : R → C.Obj m P Q ↦ C.StringsWith W) V

/-- Functors out of strings are equal when they agree on those with given vertices. -/
theorem stringCat_functor_ext {E : Type (u + 1)} [Category.{u + 1} E]
    {F G : C.StringCat m P Q R ⥤ E} (h : ∀ V, C.stringIncl V ⋙ F = C.stringIncl V ⋙ G) :
    F = G := by
  refine CategoryTheory.Functor.hext (fun ⟨V, x⟩ ↦ Functor.congr_obj (h V) x) ?_
  rintro ⟨V, x⟩ ⟨V', y⟩ ⟨η⟩
  exact congr_arg_heq (fun F : C.StringsWith V ⥤ E ↦ F.map η) (h V)

/-- Restriction of strings. -/
def restrictStrings (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (r : R' →o R) :
    C.StringCat m P Q R ⥤ C.StringCat m' P' Q' R' :=
  CategoryTheory.Sigma.desc fun V ↦
    GridString.pullbackFunctor φ f e r ⋙ C.stringIncl fun β ↦ (V (r β)).pullback φ f e

/-- Restriction of strings to some of their vertices. -/
def restrictVertices (r : R' →o R) : C.StringCat m P Q R ⥤ C.StringCat m P Q R' :=
  CategoryTheory.Sigma.desc fun V ↦ GridString.vertices r ⋙ C.stringIncl fun β ↦ V (r β)

/-- A string with any vertices is known by its vertices and the string. -/
theorem stringCat_ext {V V' : R → C.Obj m P Q} {x : C.StringsWith V} {x' : C.StringsWith V'}
    (hV : V = V') (hx : HEq x x') : (⟨V, x⟩ : C.StringCat m P Q R) = ⟨V', x'⟩ :=
  Sigma.ext hV hx

/-- Morphisms of strings with any vertices are equal if their families of icons are. -/
theorem stringIncl_map_heq {V V' : R → C.Obj m P Q} (hV : V = V') {x y : C.StringsWith V}
    {x' y' : C.StringsWith V'} (hx : HEq x x') (hy : HEq y y') {η : x ⟶ y} {θ : x' ⟶ y'}
    (h : HEq η θ) : HEq ((C.stringIncl V).map η) ((C.stringIncl V').map θ) := by
  subst hV
  cases eq_of_heq hx
  cases eq_of_heq hy
  cases eq_of_heq h
  rfl

/-- Restriction along identities in the variables of grids only restricts the vertices. -/
theorem restrictStrings_id_eq (r : R' →o R) :
    restrictStrings (C := C) (P' := P) (Q' := Q) (ColourMap.id m) OrderHom.id OrderHom.id r =
      restrictVertices (C := C) r := by
  refine stringCat_functor_ext fun V ↦ CategoryTheory.Functor.hext
    (fun x ↦ stringCat_ext (funext fun β ↦ (V (r β)).pullback_id) (x.heq_pullback_id r))
    fun x y η ↦ ?_
  exact stringIncl_map_heq (funext fun β ↦ (V (r β)).pullback_id) (x.heq_pullback_id r)
    (y.heq_pullback_id r) (GridString.pullbackFunctor_map_heq η r)

/-- Restriction to all of the vertices is the identity functor. -/
theorem restrictVertices_id :
    restrictVertices (C := C) (m := m) (P := P) (Q := Q) (OrderHom.id : R →o R) = 𝟭 _ := by
  have ho : ∀ {W : R → GridData k m P Q} (x : GridString W),
      HEq (x.verticesObj (OrderHom.id : R →o R)) x := fun _ ↦
    GridString.ext_of_heq rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) fun _ _ ↦ HEq.rfl
  refine stringCat_functor_ext fun V ↦ CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y η ↦ ?_
  · change (⟨fun β ↦ V ((OrderHom.id : R →o R) β), x.verticesObj OrderHom.id⟩ :
      C.StringCat m P Q R) = ⟨V, x⟩
    exact stringCat_ext rfl (ho x)
  · change HEq ((C.stringIncl fun β ↦ V ((OrderHom.id : R →o R) β)).map
      (GridString.verticesMap η OrderHom.id)) ((C.stringIncl V).map η)
    exact stringIncl_map_heq rfl (ho x) (ho y)
      (GridString.heq_of_app rfl (ho x) (ho y) fun _ ↦ HEq.rfl)

/-- Restrictions to vertices compose. -/
theorem restrictVertices_comp (r : R' →o R) (r' : R'' →o R') :
    restrictVertices (C := C) (m := m) (P := P) (Q := Q) (r.comp r') =
      restrictVertices r ⋙ restrictVertices r' := by
  refine stringCat_functor_ext fun V ↦ ?_
  have hx : ∀ x : C.StringsWith V, HEq ((GridString.vertices (r.comp r')).obj x)
      ((GridString.vertices r').obj ((GridString.vertices r).obj x)) :=
    fun x ↦ GridString.ext_of_heq rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) fun _ _ ↦ HEq.rfl
  exact CategoryTheory.Functor.hext (fun x ↦ stringCat_ext rfl (hx x)) fun x y η ↦
    stringIncl_map_heq rfl (hx x) (hx y)
      (GridString.heq_of_app rfl (hx x) (hx y) fun _ ↦ HEq.rfl)

/-- Restriction of strings along identities is the identity functor. -/
theorem restrictStrings_id :
    restrictStrings (C := C) (P' := P) (Q' := Q) (ColourMap.id m) OrderHom.id OrderHom.id
      (OrderHom.id : R →o R) = 𝟭 _ :=
  (restrictStrings_id_eq OrderHom.id).trans restrictVertices_id

/-- Restrictions of strings compose. -/
theorem restrictStrings_comp (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (r : R' →o R)
    (ψ : ColourMap m'' m') (f' : P'' →o P') (e' : Q'' →o Q') (r' : R'' →o R') :
    restrictStrings (C := C) (ψ.comp φ) (f.comp f') (e.comp e') (r.comp r') =
      restrictStrings (C := C) φ f e r ⋙ restrictStrings (C := C) ψ f' e' r' := by
  refine stringCat_functor_ext fun V ↦ ?_
  have hV : (fun β ↦ (V (r.comp r' β)).pullback (ψ.comp φ) (f.comp f') (e.comp e')) =
      fun β ↦ ((V (r (r' β))).pullback φ f e).pullback ψ f' e' :=
    funext fun β ↦ Obj.pullback_pullback _ φ f e ψ f' e'
  have hx : ∀ x : C.StringsWith V, HEq (x.pullback (ψ.comp φ) (f.comp f') (e.comp e') (r.comp r'))
      ((x.pullback φ f e r).pullback ψ f' e' r') :=
    fun x ↦ (x.heq_pullback_pullback φ f e r ψ f' e' r').symm
  refine CategoryTheory.Functor.hext (fun x ↦ stringCat_ext hV (hx x)) fun x y η ↦ ?_
  refine stringIncl_map_heq hV (hx x) (hx y) ?_
  refine GridString.heq_of_app (congrArg (fun W β ↦ Subtype.val (W β)) hV) (hx x) (hx y) fun h ↦ ?_
  refine GridHom.icon_heq (congrArg Subtype.val (congrFun hV _))
    (congrArg Subtype.val (congrFun hV _))
    (GridHom.heq_pullback_pullback _ φ f e ψ f' e').symm
    (GridHom.heq_pullback_pullback _ φ f e ψ f' e').symm fun S p q g i j a X X' hX ↦ ?_
  cases eq_of_heq hX
  exact HEq.rfl

end GridCondition

end BraidedDualizability.BrTensModel

end
