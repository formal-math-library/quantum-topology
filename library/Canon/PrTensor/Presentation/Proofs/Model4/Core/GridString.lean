import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridPullbackId

/-!
# Strings of morphisms of grids

For a preorder `R` and grids indexed by it, a string is a pseudofunctor out of `R` whose edges are
morphisms of grids and whose comparisons are invertible icons. Morphisms exist only between
strings with the same vertices: they are compatible families of icons that are invertible on the
boxes degenerate in either direction. Strings restrict along maps of subsets and monotone maps in
all three variables, and to some of their vertices.

## Main definitions

* `BraidedDualizability.BrTensModel.GridString`: strings, forming a category.
* `BraidedDualizability.BrTensModel.GridString.pullbackFunctor`: restriction.
* `BraidedDualizability.BrTensModel.GridString.vertices`: restriction to some vertices.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' m'' : ℕ} {P Q P' Q' P'' Q'' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] [Preorder P''] [Preorder Q''] {R R' R'' : Type} [Preorder R]
  [Preorder R'] [Preorder R'']

namespace GridHom

/-- Identities of equal grids are equal. -/
theorem id_heq {L M : GridData k m P Q} (hL : L = M) : HEq (GridHom.id L) (GridHom.id M) := by
  subst hL
  rfl

/-- Composites of equal morphisms between equal grids are equal. -/
theorem comp_heq {L L' L'' M M' M'' : GridData k m P Q} (hL : L = M) (hL' : L' = M')
    (hL'' : L'' = M'') {F : GridHom L L'} {G : GridHom L' L''} {F' : GridHom M M'}
    {G' : GridHom M' M''} (hF : HEq F F') (hG : HEq G G') : HEq (F.comp G) (F'.comp G') := by
  subst hL hL' hL''
  cases eq_of_heq hF
  cases eq_of_heq hG
  rfl

/-- Restrictions of morphisms of grids compose, compared up to equality of grids. -/
theorem heq_pullback_pullback {L L' : GridData k m P Q} (F : GridHom L L') (φ : ColourMap m' m)
    (f : P' →o P) (e : Q' →o Q) (ψ : ColourMap m'' m') (f' : P'' →o P') (e' : Q'' →o Q') :
    HEq ((F.pullback φ f e).pullback ψ f' e') (F.pullback (ψ.comp φ) (f.comp f') (e.comp e')) :=
  heq_of_heq (L.pullback_pullback φ f e ψ f' e') (L'.pullback_pullback φ f e ψ f' e')
    (fun _ ↦ HEq.rfl)
    (fun s _ _ _ _ _ _ X Y X' Y' hX hY ↦ by cases eq_of_heq hX; cases eq_of_heq hY; exact HEq.rfl)
    fun _ _ _ _ _ _ _ ↦ HEq.rfl

/-- Restriction commutes with composition of morphisms of grids. -/
theorem comp_pullback {L L' L'' : GridData k m P Q} (F : GridHom L L') (G : GridHom L' L'')
    (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    (F.comp G).pullback φ f e = (F.pullback φ f e).comp (G.pullback φ f e) :=
  ext_of_comparisons rfl (fun _ _ _ _ _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ _ _ _ ↦ HEq.rfl

end GridHom

set_option genSizeOf false in
set_option genInjectivity false in
/-- A string over `R` with given vertices: a pseudofunctor out of `R`. -/
structure GridString (V : R → GridData k m P Q) where
  /-- The edges. -/
  map : ∀ {β γ : R}, β ≤ γ → GridHom (V β) (V γ)
  /-- The comparison with identities. -/
  idIso : ∀ β, GridHom.id (V β) ≅ map (le_refl β)
  /-- The comparison with composites. -/
  compIso : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
    (map h).comp (map h') ≅ map (h.trans h')
  /-- Composites are associative. -/
  assoc : ∀ {β γ δ ε : R} (h : β ≤ γ) (h' : γ ≤ δ) (h'' : δ ≤ ε) (S : Fin m → Bool)
    {p q : Q} (g : p ≤ q) {i j : P} (e : i ≤ j) (X : ((V β).plane S).Cell i j e p q g),
    ((map h'').box S g e).map (GridHom.Icon.cellApp (compIso h h').hom S g e X) ≫
        GridHom.Icon.cellApp (compIso (h.trans h') h'').hom S g e X =
      GridHom.Icon.cellApp (compIso h' h'').hom S g e (((map h).box S g e).obj X) ≫
        GridHom.Icon.cellApp (compIso h (h'.trans h'')).hom S g e X
  /-- Identities are units on the left. -/
  id_comp : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (e : i ≤ j)
    (X : ((V β).plane S).Cell i j e p q g),
    ((map h).box S g e).map (GridHom.Icon.cellApp (idIso β).hom S g e X) ≫
        GridHom.Icon.cellApp (compIso (le_refl β) h).hom S g e X =
      𝟙 (((map h).box S g e).obj X)
  /-- Identities are units on the right. -/
  comp_id : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (e : i ≤ j)
    (X : ((V β).plane S).Cell i j e p q g),
    GridHom.Icon.cellApp (idIso γ).hom S g e (((map h).box S g e).obj X) ≫
        GridHom.Icon.cellApp (compIso h (le_refl γ)).hom S g e X =
      𝟙 (((map h).box S g e).obj X)

namespace GridString

variable {V : R → GridData k m P Q}

/-- A morphism of strings with the same vertices. -/
@[ext]
structure Icon (x y : GridString V) where
  /-- The icon at an edge. -/
  app : ∀ {β γ : R} (h : β ≤ γ), x.map h ⟶ y.map h
  /-- It commutes with the comparisons of identities. -/
  idIso_comm : ∀ β, (x.idIso β).hom ≫ app (le_refl β) = (y.idIso β).hom
  /-- It commutes with the comparisons of composites. -/
  compIso_comm : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
    (x.compIso h h').hom ≫ app (h.trans h') =
      GridHom.hcomp (app h) (app h') ≫ (y.compIso h h').hom
  /-- Its components at the diagonal cells are invertible. -/
  isIso_diag : ∀ {β γ : R} (h : β ≤ γ), GridHom.IsIsoDiag (app h)

/-- The identity of a string. -/
def Icon.id (x : GridString V) : Icon x x :=
    { app := fun h ↦ 𝟙 (x.map h)
      idIso_comm := fun β ↦ Category.comp_id _
      isIso_diag := fun h ↦ GridHom.isIsoDiag_id _
      compIso_comm := fun h h' ↦ GridHom.hom_ext_cell fun S p q g i j e X ↦ by
        change _ ≫ 𝟙 _ = (𝟙 _ ≫ ((x.map h').box S g e).map (𝟙 _)) ≫ _
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp] }

/-- The composite of two morphisms of strings. -/
def Icon.comp {x y z : GridString V} (η : Icon x y) (θ : Icon y z) : Icon x z :=
    { app := fun h ↦ η.app h ≫ θ.app h
      idIso_comm := fun β ↦ by rw [reassoc_of% (η.idIso_comm β), θ.idIso_comm]
      isIso_diag := fun h ↦ (η.isIso_diag h).comp (θ.isIso_diag h)
      compIso_comm := fun {β γ δ} h h' ↦ by
        rw [reassoc_of% (η.compIso_comm h h'), θ.compIso_comm h h', ← Category.assoc]
        congr 1
        refine GridHom.hom_ext_cell fun S p q g i j e X ↦ ?_
        change (_ ≫ ((y.map h').box S g e).map _) ≫ _ ≫
            ((z.map h').box S g e).map _ =
          (_ ≫ _) ≫ ((z.map h').box S g e).map (_ ≫ _)
        have n := (((θ.app h').app S).app p q g |>.app i j e).naturality
          (GridHom.Icon.cellApp (η.app h) S g e X)
        erw [Functor.map_comp, Category.assoc, reassoc_of% n, Category.assoc] }

instance category : Category (GridString V) where
  Hom := Icon
  id := Icon.id
  comp := Icon.comp
  id_comp η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Category.id_comp (η.app h))
  comp_id η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Category.comp_id (η.app h))
  assoc η θ ζ := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦
    Category.assoc (η.app h) (θ.app h) (ζ.app h))

/-- Morphisms of strings are equal if their components at all edges are. -/
theorem hom_ext {x y : GridString V} {η θ : x ⟶ y}
    (w : ∀ {β γ : R} (h : β ≤ γ), η.app h = θ.app h) : η = θ :=
  Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ w h)

/-- Restriction along a map of subsets and monotone maps in all three variables. -/
def pullback (x : GridString V) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (r : R' →o R) :
    GridString fun β ↦ (V (r β)).pullback φ f e where
  map h := (x.map (r.monotone h)).pullback φ f e
  idIso β := (GridHom.pullbackFunctor φ f e).mapIso (x.idIso (r β))
  compIso h h' :=
    (GridHom.pullbackFunctor φ f e).mapIso (x.compIso (r.monotone h) (r.monotone h'))
  assoc h h' h'' S _ _ g _ _ a :=
    x.assoc (r.monotone h) (r.monotone h') (r.monotone h'') (φ.toFun S) (e.monotone g)
      (f.monotone a)
  id_comp h S _ _ g _ _ a :=
    x.id_comp (r.monotone h) (φ.toFun S) (e.monotone g) (f.monotone a)
  comp_id h S _ _ g _ _ a :=
    x.comp_id (r.monotone h) (φ.toFun S) (e.monotone g) (f.monotone a)

/-- The restriction of a morphism of strings. -/
def pullbackMap {x y : GridString V} (η : x ⟶ y) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) (r : R' →o R) : x.pullback φ f e r ⟶ y.pullback φ f e r where
  app h := (GridHom.pullbackFunctor φ f e).map (η.app (r.monotone h))
  isIso_diag h := (η.isIso_diag (r.monotone h)).pullback φ f e
  idIso_comm β := GridHom.hom_ext_cell fun S _ _ g _ _ a X ↦
    congrArg (fun t ↦ GridHom.Icon.cellApp t (φ.toFun S) (e.monotone g) (f.monotone a) X)
      (η.idIso_comm (r β))
  compIso_comm h h' := GridHom.hom_ext_cell fun S _ _ g _ _ a X ↦
    congrArg (fun t ↦ GridHom.Icon.cellApp t (φ.toFun S) (e.monotone g) (f.monotone a) X)
      (η.compIso_comm (r.monotone h) (r.monotone h'))

/-- Restriction of strings, as a functor. -/
def pullbackFunctor (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (r : R' →o R) :
    GridString V ⥤ GridString fun β ↦ (V (r β)).pullback φ f e where
  obj x := x.pullback φ f e r
  map η := pullbackMap η φ f e r
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

/-- The restriction of a string to some of its vertices. -/
def verticesObj (x : GridString V) (r : R' →o R) : GridString fun β ↦ V (r β) where
  map h := x.map (r.monotone h)
  idIso β := x.idIso (r β)
  compIso h h' := x.compIso (r.monotone h) (r.monotone h')
  assoc h h' h'' := x.assoc (r.monotone h) (r.monotone h') (r.monotone h'')
  id_comp h := x.id_comp (r.monotone h)
  comp_id h := x.comp_id (r.monotone h)

/-- The restriction of a morphism of strings to some of the vertices. -/
def verticesMap {x y : GridString V} (η : x ⟶ y) (r : R' →o R) :
    x.verticesObj r ⟶ y.verticesObj r where
  app h := η.app (r.monotone h)
  idIso_comm β := GridHom.hom_ext_cell fun S _ _ g _ _ a X ↦
    congrArg (fun t ↦ GridHom.Icon.cellApp t S g a X) (η.idIso_comm (r β))
  compIso_comm h h' := GridHom.hom_ext_cell fun S _ _ g _ _ a X ↦
    congrArg (fun t ↦ GridHom.Icon.cellApp t S g a X)
      (η.compIso_comm (r.monotone h) (r.monotone h'))
  isIso_diag h := η.isIso_diag (r.monotone h)

/-- Restriction of strings to some of their vertices. -/
def vertices (r : R' →o R) : GridString V ⥤ GridString fun β ↦ V (r β) where
  obj x := x.verticesObj r
  map η := verticesMap η r
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

/-- Restriction to some vertices keeps the icons. -/
theorem vertices_app {x y : GridString V} (η : x ⟶ y) (r : R' →o R) {β γ : R'} (h : β ≤ γ) :
    ((vertices r).map η).app h = η.app (r.monotone h) := rfl

/-- Strings with equal edges and equal comparisons are equal. -/
theorem ext_of_heq {V' : R → GridData k m P Q} (hV : V = V') {x : GridString V}
    {y : GridString V'} (map : ∀ {β γ : R} (h : β ≤ γ), HEq (x.map h) (y.map h))
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β))
    (hcomp : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ), HEq (x.compIso h h') (y.compIso h h')) :
    HEq x y := by
  subst hV
  obtain ⟨xm, xi, xc⟩ := x
  obtain ⟨ym, yi, yc⟩ := y
  obtain rfl : @xm = @ym := funext fun β ↦ funext fun γ ↦ funext fun h ↦ eq_of_heq (map h)
  obtain rfl : xi = yi := funext fun β ↦ eq_of_heq (hid β)
  obtain rfl : @xc = @yc := by
    funext β γ δ h h'
    exact eq_of_heq (hcomp h h')
  rfl

/-- Strings with the same vertices, edges and comparisons are equal. -/
theorem eq_of_heq_components {x y : GridString V}
    (h : ∀ β γ (e : β ≤ γ), x.map e = y.map e) (hid : ∀ β, HEq (x.idIso β) (y.idIso β))
    (hcomp : ∀ β γ δ (e : β ≤ γ) (e' : γ ≤ δ), HEq (x.compIso e e') (y.compIso e e')) : x = y :=
  eq_of_heq (ext_of_heq rfl (fun e ↦ heq_of_eq (h _ _ e)) hid fun e e' ↦ hcomp _ _ _ e e')

/-- Icons between equal strings with equal components are equal. -/
theorem heq_of_app {V' : R → GridData k m P Q} (eV : V = V') {x y : GridString V}
    {x' y' : GridString V'} (hx : HEq x x') (hy : HEq y y') {η : x ⟶ y} {θ : x' ⟶ y'}
    (w : ∀ {β γ : R} (h : β ≤ γ), HEq (η.app h) (θ.app h)) : HEq η θ := by
  subst eV
  cases eq_of_heq hx
  cases eq_of_heq hy
  exact heq_of_eq (hom_ext fun h ↦ eq_of_heq (w h))

/-- Restriction along identities in the variables of grids only restricts the vertices. -/
theorem heq_pullback_id (x : GridString V) (r : R' →o R) :
    HEq (x.pullback (ColourMap.id m) OrderHom.id OrderHom.id r) ((vertices r).obj x) := by
  have e : ∀ β, (V (r β)).pullback (ColourMap.id m) OrderHom.id OrderHom.id = V (r β) :=
    fun β ↦ (V (r β)).pullback_id
  refine ext_of_heq (funext e) (fun h ↦ (x.map (r.monotone h)).heq_pullback_id) (fun β ↦ ?_)
    fun {β γ δ} h h' ↦ ?_
  · refine GridHom.iso_heq (e β) (e β) (GridHom.id_heq (e β))
      (x.map (r.monotone (le_refl β))).heq_pullback_id ?_
    intro S p q g i j h X X' hX
    cases eq_of_heq hX
    exact HEq.rfl
  · refine GridHom.iso_heq (e β) (e δ)
      (GridHom.comp_heq (e β) (e γ) (e δ) (x.map (r.monotone h)).heq_pullback_id
        (x.map (r.monotone h')).heq_pullback_id)
      (x.map (r.monotone (h.trans h'))).heq_pullback_id ?_
    intro S p q g i j h X X' hX
    cases eq_of_heq hX
    exact HEq.rfl

/-- Restriction of morphisms along identities in the variables of grids only restricts the
vertices. -/
theorem pullbackFunctor_map_heq {x y : GridString V} (η : x ⟶ y) (r : R' →o R) :
    HEq ((pullbackFunctor (ColourMap.id m) OrderHom.id OrderHom.id r).map η)
      ((vertices r).map η) :=
  heq_of_app (funext fun β ↦ (V (r β)).pullback_id) (x.heq_pullback_id r) (y.heq_pullback_id r)
    fun h ↦ GridHom.heq_pullbackFunctor_id (η.app (r.monotone h))

/-- Restrictions of strings compose, compared up to equality of vertices. -/
theorem heq_pullback_pullback (x : GridString V) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) (r : R' →o R) (ψ : ColourMap m'' m') (f' : P'' →o P') (e' : Q'' →o Q')
    (r' : R'' →o R') :
    HEq ((x.pullback φ f e r).pullback ψ f' e' r')
      (x.pullback (ψ.comp φ) (f.comp f') (e.comp e') (r.comp r')) := by
  have hV : ∀ β, ((V (r (r' β))).pullback φ f e).pullback ψ f' e' =
      (V (r (r' β))).pullback (ψ.comp φ) (f.comp f') (e.comp e') :=
    fun β ↦ (V (r (r' β))).pullback_pullback φ f e ψ f' e'
  refine ext_of_heq (funext hV) (fun h ↦ GridHom.heq_pullback_pullback _ φ f e ψ f' e')
    (fun β ↦ ?_) fun {β γ δ} h h' ↦ ?_
  · refine GridHom.iso_heq (hV β) (hV β) (GridHom.id_heq (hV β))
      (GridHom.heq_pullback_pullback _ φ f e ψ f' e') ?_
    intro S p q g i j a X X' hX
    cases eq_of_heq hX
    exact HEq.rfl
  · refine GridHom.iso_heq (hV β) (hV δ)
      (GridHom.comp_heq (hV β) (hV γ) (hV δ) (GridHom.heq_pullback_pullback _ φ f e ψ f' e')
        (GridHom.heq_pullback_pullback _ φ f e ψ f' e'))
      (GridHom.heq_pullback_pullback _ φ f e ψ f' e') ?_
    intro S p q g i j a X X' hX
    cases eq_of_heq hX
    exact HEq.rfl

end GridString

end BraidedDualizability.BrTensModel

end
