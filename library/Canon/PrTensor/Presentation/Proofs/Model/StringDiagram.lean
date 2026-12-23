import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Diagram
import Canon.PrTensor.Presentation.Proofs.Model.LevelString
import Mathlib.CategoryTheory.Sigma.Basic

/-!
# The diagram of categories of strings

For a condition on level diagrams that restriction preserves, the strings of diagrams satisfying
it form a strict diagram of categories over finite pointed sets and two simplex categories, with
pointed maps acting by preimages.

## Main definitions

* `BraidedDualizability.TensModel.LevelCondition`: conditions on level diagrams preserved by
  restriction.
* `BraidedDualizability.TensModel.LevelCondition.stringDiagram`: their strict diagram of
  categories of strings.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k]

@[ext]
theorem ColourMap.ext {m m' : ℕ} {φ ψ : ColourMap m m'} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- The preimage of subsets along a map of finite pointed sets. -/
def SegalGamma.colour {γ γ' : SegalGamma} (f : γ ⟶ γ') : ColourMap γ'.card γ.card where
  toFun S i := (f.toFun i).elim false S
  map_sum {T U W} h i := by
    cases e : f.toFun i with
    | none => simp [e]
    | some j => simpa [e] using h j
  map_empty {S} h i := by
    cases e : f.toFun i with
    | none => simp [e]
    | some j => simpa [e] using h j

/-- The colour map of a composite is the composite in the opposite order. -/
theorem SegalGamma.colour_comp {γ γ' γ'' : SegalGamma} (f : γ ⟶ γ') (g : γ' ⟶ γ'') :
    SegalGamma.colour (f ≫ g) = (SegalGamma.colour g).comp (SegalGamma.colour f) := by
  ext S i
  change ((f.toFun i).bind g.toFun).elim false S =
    (f.toFun i).elim false fun j ↦ (g.toFun j).elim false S
  cases f.toFun i <;> rfl

/-- A condition on level diagrams that restriction preserves. -/
structure LevelCondition (k : Type u) [Field k] where
  /-- The condition. -/
  holds : ∀ {m : ℕ} {P : Type} [Preorder P], LevelData k m P → Prop
  /-- It is preserved by restriction. -/
  pullback : ∀ {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {L : LevelData k m P}
    (φ : ColourMap m' m) (f : Q →o P), holds L → holds (L.pullback φ f)

variable {C : LevelCondition k} {m m' : ℕ} {P Q R R' : Type} [Preorder P] [Preorder Q]
  [Preorder R] [Preorder R']

variable (C m P) in
/-- The level diagrams satisfying a condition. -/
def LevelCondition.Obj : Type (u + 1) :=
  { L : LevelData k m P // C.holds L }

/-- Restriction of a level diagram satisfying a condition. -/
def LevelCondition.Obj.pullback (L : C.Obj m P) (φ : ColourMap m' m) (f : Q →o P) : C.Obj m' Q :=
  ⟨L.1.pullback φ f, C.pullback φ f L.2⟩

/-- Restriction along identities does nothing to a level diagram satisfying a condition. -/
theorem LevelCondition.Obj.pullback_self (L : C.Obj m P) :
    L.pullback (ColourMap.id m) OrderHom.id = L :=
  Subtype.ext L.1.pullback_self

variable (C) in
/-- The strings over `R` with given vertices. -/
abbrev LevelCondition.StringsWith (V : R → C.Obj m P) : Type (u + 1) :=
  LevelString fun β ↦ (V β).1

variable (C m P R) in
/-- The strings over `R`, with any vertices. -/
abbrev LevelCondition.StringCat : Type (u + 1) :=
  Σ V : R → C.Obj m P, C.StringsWith V

namespace LevelCondition

instance stringCatCategory : Category.{u + 1} (C.StringCat m P R) :=
  CategoryTheory.Sigma.sigma

/-- The inclusion of the strings with given vertices. -/
abbrev stringIncl (V : R → C.Obj m P) : C.StringsWith V ⥤ C.StringCat m P R :=
  CategoryTheory.Sigma.incl (C := fun W : R → C.Obj m P ↦ C.StringsWith W) V

/-- Functors out of strings are equal when they agree on those with given vertices. -/
theorem stringCat_functor_ext {E : Type (u + 1)} [Category.{u + 1} E] {F G : C.StringCat m P R ⥤ E}
    (h : ∀ V, C.stringIncl V ⋙ F = C.stringIncl V ⋙ G) : F = G := by
  refine CategoryTheory.Functor.hext (fun ⟨V, x⟩ ↦ Functor.congr_obj (h V) x) ?_
  rintro ⟨V, x⟩ ⟨V', y⟩ ⟨η⟩
  exact congr_arg_heq (fun F : C.StringsWith V ⥤ E ↦ F.map η) (h V)

/-- Inclusions of strings send equal morphisms between equal strings to equal morphisms. -/
theorem heq_stringIncl_map_congr {V V' : R → C.Obj m P} (hV : V = V')
    {x y : C.StringsWith V} {x' y' : C.StringsWith V'} (hx : HEq x x') (hy : HEq y y')
    {η : x ⟶ y} {η' : x' ⟶ y'} (h : HEq η η') :
    HEq ((C.stringIncl V).map η) ((C.stringIncl V').map η') := by
  subst hV
  cases eq_of_heq hx
  cases eq_of_heq hy
  cases eq_of_heq h
  rfl

/-- Restriction of strings with given vertices, as strings with any vertices. -/
def restrictFibre (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (V : R → C.Obj m P) :
    C.StringsWith V ⥤ C.StringCat m' Q R' :=
  LevelString.pullbackFunctor φ f g ⋙ C.stringIncl fun β ↦ (V (g β)).pullback φ f

/-- Restriction of strings. -/
def restrictStrings (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    C.StringCat m P R ⥤ C.StringCat m' Q R' :=
  CategoryTheory.Sigma.desc (restrictFibre φ f g)

/-- Restriction sends an included morphism to its restriction, included. -/
theorem restrictStrings_map_incl (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R)
    {V : R → C.Obj m P} {x y : C.StringsWith V} (η : x ⟶ y) :
    (restrictStrings φ f g).map ((C.stringIncl V).map η) =
      (C.stringIncl fun β ↦ (V (g β)).pullback φ f).map
        ((LevelString.pullbackFunctor φ f g).map η) :=
  (CategoryTheory.Sigma.desc_map_mk (restrictFibre (C := C) φ f g) x y η).trans
    (Functor.comp_map _ _ η)

/-- Restriction of strings along identities is the identity functor. -/
theorem restrictStrings_id :
    restrictStrings (C := C) (ColourMap.id m) (OrderHom.id : P →o P) (OrderHom.id : R →o R) =
      𝟭 _ := by
  refine stringCat_functor_ext fun V ↦ ?_
  have hV : (fun β ↦ (V β).pullback (ColourMap.id m) OrderHom.id) = V :=
    funext fun β ↦ Subtype.ext (V β).1.pullback_self
  refine CategoryTheory.Functor.hext
    (fun x ↦ Sigma.ext hV x.heq_pullback_self) fun x y η ↦ ?_
  refine (heq_of_eq (restrictStrings_map_incl _ _ _ η)).trans ?_
  refine heq_stringIncl_map_congr (η := (LevelString.pullbackFunctor (ColourMap.id m) OrderHom.id
    OrderHom.id).map η) (η' := η) hV x.heq_pullback_self
    y.heq_pullback_self ?_
  exact LevelString.heq_of_app (funext fun β ↦ (V β).1.pullback_self)
    x.heq_pullback_self y.heq_pullback_self
    fun h ↦ LevelHom.Icon.heq_of_app (LevelData.pullback_self _) (LevelData.pullback_self _)
      (LevelHom.heq_pullback_self _) (LevelHom.heq_pullback_self _) fun _ ↦ HEq.rfl

/-- Restrictions of strings compose. -/
theorem restrictStrings_comp {m'' : ℕ} {Q' R'' : Type} [Preorder Q'] [Preorder R'']
    (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (ψ : ColourMap m'' m') (f' : Q' →o Q)
    (g' : R'' →o R') :
    restrictStrings (C := C) (ψ.comp φ) (f.comp f') (g.comp g') =
      restrictStrings (C := C) φ f g ⋙ restrictStrings (C := C) ψ f' g' := by
  refine stringCat_functor_ext fun V ↦ ?_
  have hV : (fun β ↦ (V (g.comp g' β)).pullback (ψ.comp φ) (f.comp f')) =
      fun β ↦ ((V (g (g' β))).pullback φ f).pullback ψ f' :=
    funext fun β ↦ Subtype.ext ((V (g (g' β))).1.pullback_pullback φ f ψ f')
  refine CategoryTheory.Functor.hext (fun x ↦ Sigma.ext hV
    (LevelString.heq_pullback_pullback x φ f g ψ f' g')) fun x y η ↦ ?_
  refine (heq_of_eq (restrictStrings_map_incl _ _ _ η)).trans ?_
  refine HEq.trans ?_ (heq_of_eq ((congrArg (restrictStrings (C := C) ψ f' g').map
    (restrictStrings_map_incl φ f g η)).trans (restrictStrings_map_incl _ _ _ _)).symm)
  refine heq_stringIncl_map_congr
    (η := (LevelString.pullbackFunctor (ψ.comp φ) (f.comp f') (g.comp g')).map η)
    (η' := (LevelString.pullbackFunctor ψ f' g').map ((LevelString.pullbackFunctor φ f g).map η)) hV
    (LevelString.heq_pullback_pullback x φ f g ψ f' g')
    (LevelString.heq_pullback_pullback y φ f g ψ f' g') ?_
  exact LevelString.heq_of_app
    (funext fun β ↦ (V (g (g' β))).1.pullback_pullback φ f ψ f')
    (LevelString.heq_pullback_pullback x φ f g ψ f' g')
    (LevelString.heq_pullback_pullback y φ f g ψ f' g')
    fun h ↦ LevelHom.Icon.heq_of_app (LevelData.pullback_pullback _ φ f ψ f')
      (LevelData.pullback_pullback _ φ f ψ f') (LevelHom.heq_pullback_pullback _ φ f ψ f')
      (LevelHom.heq_pullback_pullback _ φ f ψ f') fun _ ↦ HEq.rfl

variable (C) in
/-- The diagram of categories of strings of level diagrams satisfying a condition. -/
def stringDiagram : BrTensModel.Universe.TensorMoritaDiagram.{u + 1} where
  obj X := Cat.of (C.StringCat X.1.card (Fin (X.2.1.unop.len + 1)) (Fin (X.2.2.unop.len + 1)))
  map u := (restrictStrings (C := C) (SegalGamma.colour u.1) u.2.1.unop.toOrderHom
    u.2.2.unop.toOrderHom).toCatHom
  map_id X := by
    refine Cat.Hom.ext ?_
    exact restrictStrings_id
  map_comp u v := by
    refine Cat.Hom.ext ?_
    refine Eq.trans ?_ (restrictStrings_comp (SegalGamma.colour u.1) u.2.1.unop.toOrderHom
      u.2.2.unop.toOrderHom (SegalGamma.colour v.1) v.2.1.unop.toOrderHom v.2.2.unop.toOrderHom)
    exact congrArg (fun φ ↦ restrictStrings (C := C) φ
      (u.2.1.unop.toOrderHom.comp v.2.1.unop.toOrderHom)
      (u.2.2.unop.toOrderHom.comp v.2.2.unop.toOrderHom)) (SegalGamma.colour_comp u.1 v.1)

end LevelCondition

end BraidedDualizability.TensModel

end
