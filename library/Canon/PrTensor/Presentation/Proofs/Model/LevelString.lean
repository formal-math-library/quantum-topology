import Canon.PrTensor.Presentation.Proofs.Model.LevelHom

/-!
# Strings of morphisms of level diagrams

For a preorder `R` and level diagrams indexed by it, a string is a pseudofunctor out of `R` whose
edges are morphisms of level diagrams and whose comparisons are invertible icons. Morphisms exist
only between strings with the same vertices: they are compatible families of icons whose
components at the diagonal cells are isomorphisms (`LevelHom.IsIsoDiag`). Without this clause the
strings over one point would not form groupoids, as monoidal categories of the presentable setting
need not be rigid.

## Main definitions

* `BraidedDualizability.TensModel.LevelHom.IsIsoDiag`: the components of an icon at diagonal cells
  are isomorphisms.
* `BraidedDualizability.TensModel.LevelString`: strings of morphisms of level diagrams, forming a
  category.
* `BraidedDualizability.TensModel.LevelString.pullbackFunctor`: restriction of strings.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

variable {k : Type u} [Field k] {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {R R' : Type} [Preorder R] [Preorder R']

/-- Restriction along the identities does nothing to a level diagram. -/
theorem LevelData.pullback_self (L : LevelData k m P) :
    L.pullback (ColourMap.id m) (OrderHom.id : P →o P) = L := rfl

/-- Restrictions of level diagrams compose. -/
theorem LevelData.pullback_pullback {m'' : ℕ} {Q' : Type} [Preorder Q'] (L : LevelData k m P)
    (φ : ColourMap m' m) (f : Q →o P) (ψ : ColourMap m'' m') (f' : Q' →o Q) :
    L.pullback (ψ.comp φ) (f.comp f') = (L.pullback φ f).pullback ψ f' := rfl

namespace LevelHom

/-- Restriction along the identities does nothing to morphisms. -/
theorem heq_pullback_self {L L' : LevelData k m P} (F : LevelHom L L') :
    HEq (F.pullback (ColourMap.id m) OrderHom.id) F :=
  heq_of_data L.pullback_self L'.pullback_self (fun _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl)
    fun _ _ _ _ ↦ HEq.rfl

/-- Restriction along the identities does nothing to isomorphisms of morphisms. -/
theorem mapIso_pullback_self {L L' : LevelData k m P} {F G : LevelHom L L'} (τ : F ≅ G) :
    HEq ((pullbackFunctor (ColourMap.id m) OrderHom.id).mapIso τ) τ :=
  iso_heq_of_app L.pullback_self L'.pullback_self (heq_pullback_self F) (heq_pullback_self G)
    fun _ ↦ HEq.rfl

/-- Restriction along the identities does nothing to icons. -/
theorem map_pullback_self {L L' : LevelData k m P} {F G : LevelHom L L'} (η : F ⟶ G) :
    HEq ((pullbackFunctor (ColourMap.id m) OrderHom.id).map η) η :=
  Icon.heq_of_app L.pullback_self L'.pullback_self (heq_pullback_self F) (heq_pullback_self G)
    fun _ ↦ HEq.rfl

/-- Restrictions of identities are identities. -/
theorem id_pullback (L : LevelData k m P) (φ : ColourMap m' m) (f : Q →o P) :
    (LevelHom.id L).pullback φ f = LevelHom.id (L.pullback φ f) :=
  eq_of_heq (heq_of_data rfl rfl (fun _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl)

/-- Restriction commutes with composition of morphisms. -/
theorem comp_pullback {L L' L'' : LevelData k m P} (F : LevelHom L L') (G : LevelHom L' L'')
    (φ : ColourMap m' m) (f : Q →o P) :
    (F.comp G).pullback φ f = (F.pullback φ f).comp (G.pullback φ f) :=
  eq_of_heq (heq_of_data rfl rfl (fun _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl)

/-- Restrictions of morphisms compose. -/
theorem heq_pullback_pullback {m'' : ℕ} {Q' : Type} [Preorder Q'] {L L' : LevelData k m P}
    (F : LevelHom L L') (φ : ColourMap m' m) (f : Q →o P) (ψ : ColourMap m'' m') (f' : Q' →o Q) :
    HEq (F.pullback (ψ.comp φ) (f.comp f')) ((F.pullback φ f).pullback ψ f') :=
  heq_of_data (L.pullback_pullback φ f ψ f') (L'.pullback_pullback φ f ψ f') (fun _ ↦ HEq.rfl)
    (fun _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

/-- Identities of equal diagrams are equal. -/
theorem heq_id {L M : LevelData k m P} (e : L = M) : HEq (LevelHom.id L) (LevelHom.id M) := by
  subst e; rfl

/-- Composites of equal morphisms are equal. -/
theorem heq_comp {L L' L'' M M' M'' : LevelData k m P} (e : L = M) (e' : L' = M') (e'' : L'' = M'')
    {F : LevelHom L L'} {G : LevelHom L' L''} {F' : LevelHom M M'} {G' : LevelHom M' M''}
    (hF : HEq F F') (hG : HEq G G') : HEq (F.comp G) (F'.comp G') := by
  subst e e' e''
  cases eq_of_heq hF
  cases eq_of_heq hG
  rfl

/-- The component of an icon at a cell. -/
abbrev Icon.cellApp {L L' : LevelData k m P} {F G : LevelHom L L'} (η : F ⟶ G) (S : Fin m → Bool)
    {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h) :
    ((F.hom S).app i j h).obj X ⟶ ((G.hom S).app i j h).obj X :=
  ((η.app S).app i j h).app X

/-- Icons are equal if their components at all cells are. -/
theorem hom_ext_cell {L L' : LevelData k m P} {F G : LevelHom L L'} {η θ : F ⟶ G}
    (w : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h),
      Icon.cellApp η S h X = Icon.cellApp θ S h X) : η = θ := by
  ext S : 1
  ext i j h X
  exact w S h X

/-- Composition of morphisms is associative, by an icon with identity components. -/
def assocIso {L₁ L₂ L₃ L₄ : LevelData k m P} (F : LevelHom L₁ L₂) (G : LevelHom L₂ L₃)
    (H : LevelHom L₃ L₄) : (F.comp G).comp H ≅ F.comp (G.comp H) where
  hom :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.associator _ _ _).hom
          μ_comm := by simp [LevelHom.comp, CollageHom.comp, Collage.mulLeft, Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, CollageHom.comp] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, CollageHom.comp]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, CollageHom.comp] }
  inv :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.associator _ _ _).inv
          μ_comm := by simp [LevelHom.comp, CollageHom.comp, Collage.mulLeft, Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, CollageHom.comp] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, CollageHom.comp]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, CollageHom.comp] }
  hom_inv_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _
  inv_hom_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _

/-- All components of an icon at diagonal cells are isomorphisms. -/
def IsIsoDiag {L L' : LevelData k m P} {F G : LevelHom L L'} (η : F ⟶ G) : Prop :=
  ∀ (S : Fin m → Bool) (i : P) (X : (L.collage S).Cell i i le_rfl),
    IsIso (Icon.cellApp η S le_rfl X)

/-- An invertible icon has invertible diagonal components. -/
theorem isIsoDiag_of_isIso {L L' : LevelData k m P} {F G : LevelHom L L'} (η : F ⟶ G) [IsIso η] :
    IsIsoDiag η := fun S _ X ↦
  ⟨Icon.cellApp (inv η) S le_rfl X,
    congrArg (fun t : F ⟶ F ↦ Icon.cellApp t S le_rfl X) (IsIso.hom_inv_id η),
    congrArg (fun t : G ⟶ G ↦ Icon.cellApp t S le_rfl X) (IsIso.inv_hom_id η)⟩

/-- The identity icon has invertible diagonal components. -/
theorem isIsoDiag_id {L L' : LevelData k m P} (F : LevelHom L L') : IsIsoDiag (𝟙 F) :=
  isIsoDiag_of_isIso _

/-- The condition on diagonal components is closed under vertical composition. -/
theorem IsIsoDiag.comp {L L' : LevelData k m P} {F G H : LevelHom L L'} {η : F ⟶ G} {θ : G ⟶ H}
    (hη : IsIsoDiag η) (hθ : IsIsoDiag θ) : IsIsoDiag (η ≫ θ) := fun S i X ↦ by
  have := hη S i X
  have := hθ S i X
  change IsIso (Icon.cellApp η S le_rfl X ≫ Icon.cellApp θ S le_rfl X)
  infer_instance

/-- The condition on diagonal components is closed under horizontal composition. -/
theorem IsIsoDiag.hcomp {L L' L'' : LevelData k m P} {F F' : LevelHom L L'}
    {G G' : LevelHom L' L''} {η : F ⟶ F'} {θ : G ⟶ G'} (hη : IsIsoDiag η) (hθ : IsIsoDiag θ) :
    IsIsoDiag (LevelHom.hcomp η θ) := fun S i X ↦ by
  have := hη S i X
  have := hθ S i (((F.hom S).app i i le_rfl).obj X)
  change IsIso (Icon.cellApp θ S le_rfl (((F.hom S).app i i le_rfl).obj X) ≫
    ((G'.hom S).app i i le_rfl).map (Icon.cellApp η S le_rfl X))
  infer_instance

/-- The condition on diagonal components is stable under restriction. -/
theorem IsIsoDiag.pullback {L L' : LevelData k m P} {F G : LevelHom L L'} {η : F ⟶ G}
    (hη : IsIsoDiag η) (φ : ColourMap m' m) (f : Q →o P) :
    IsIsoDiag ((pullbackFunctor φ f).map η) := fun S i X ↦
  hη (φ.toFun S) (f i) X

end LevelHom

set_option genSizeOf false in
set_option genInjectivity false in
/-- A string over `R` with given vertices: a pseudofunctor out of `R`. -/
structure LevelString (V : R → LevelData k m P) where
  /-- The edges. -/
  map : ∀ {β γ : R}, β ≤ γ → LevelHom (V β) (V γ)
  /-- The comparison with identities. -/
  idIso : ∀ β, LevelHom.id (V β) ≅ map (le_refl β)
  /-- The comparison with composites. -/
  compIso : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
    (map h).comp (map h') ≅ map (h.trans h')
  /-- Composites are associative. -/
  assoc : ∀ {β γ δ ε : R} (h : β ≤ γ) (h' : γ ≤ δ) (h'' : δ ≤ ε) (S : Fin m → Bool) {i j : P}
    (e : i ≤ j) (X : ((V β).collage S).Cell i j e),
    (((map h'').hom S).app i j e).map (LevelHom.Icon.cellApp (compIso h h').hom S e X) ≫
        LevelHom.Icon.cellApp (compIso (h.trans h') h'').hom S e X =
      LevelHom.Icon.cellApp (compIso h' h'').hom S e ((((map h).hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp (compIso h (h'.trans h'')).hom S e X
  /-- Identities are units on the left. -/
  id_comp : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) {i j : P} (e : i ≤ j)
    (X : ((V β).collage S).Cell i j e),
    (((map h).hom S).app i j e).map (LevelHom.Icon.cellApp (idIso β).hom S e X) ≫
        LevelHom.Icon.cellApp (compIso (le_refl β) h).hom S e X =
      𝟙 ((((map h).hom S).app i j e).obj X)
  /-- Identities are units on the right. -/
  comp_id : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) {i j : P} (e : i ≤ j)
    (X : ((V β).collage S).Cell i j e),
    LevelHom.Icon.cellApp (idIso γ).hom S e ((((map h).hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp (compIso h (le_refl γ)).hom S e X =
      𝟙 ((((map h).hom S).app i j e).obj X)

namespace LevelString

variable {V : R → LevelData k m P}

/-- A morphism of strings with the same vertices. -/
@[ext]
structure Icon (x y : LevelString V) where
  /-- The icon at an edge. -/
  app : ∀ {β γ : R} (h : β ≤ γ), x.map h ⟶ y.map h
  /-- It commutes with the comparisons of identities. -/
  idIso_comm : ∀ β, (x.idIso β).hom ≫ app (le_refl β) = (y.idIso β).hom
  /-- It commutes with the comparisons of composites. -/
  compIso_comm : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
    (x.compIso h h').hom ≫ app (h.trans h') =
      LevelHom.hcomp (app h) (app h') ≫ (y.compIso h h').hom
  /-- Its components at the diagonal cells are invertible. -/
  isIso_diag : ∀ {β γ : R} (h : β ≤ γ), LevelHom.IsIsoDiag (app h)

/-- The identity icon of a string of levels. -/
def Icon.id (x : LevelString V) : Icon x x :=
  { app := fun h ↦ 𝟙 (x.map h)
    idIso_comm := fun β ↦ Category.comp_id _
    isIso_diag := fun h ↦ LevelHom.isIsoDiag_id _
    compIso_comm := fun h h' ↦ LevelHom.hom_ext_cell fun S i j e X ↦ by
      change _ ≫ 𝟙 _ = (𝟙 _ ≫ ((x.map h').hom S |>.app i j e).map (𝟙 _)) ≫ _
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp] }

/-- The composite of two icons between strings of levels. -/
def Icon.comp {x y z : LevelString V} (η : Icon x y) (θ : Icon y z) : Icon x z :=
  { app := fun h ↦ η.app h ≫ θ.app h
    idIso_comm := fun β ↦ by rw [reassoc_of% (η.idIso_comm β), θ.idIso_comm]
    isIso_diag := fun h ↦ (η.isIso_diag h).comp (θ.isIso_diag h)
    compIso_comm := fun {β γ δ} h h' ↦ by
      rw [reassoc_of% (η.compIso_comm h h'), θ.compIso_comm h h', ← Category.assoc]
      congr 1
      refine LevelHom.hom_ext_cell fun S i j e X ↦ ?_
      change (_ ≫ ((y.map h').hom S |>.app i j e).map _) ≫ _ ≫
          ((z.map h').hom S |>.app i j e).map _ =
        (_ ≫ _) ≫ ((z.map h').hom S |>.app i j e).map (_ ≫ _)
      have n := ((θ.app h').app S |>.app i j e).naturality (LevelHom.Icon.cellApp (η.app h) S e X)
      erw [Functor.map_comp, Category.assoc, reassoc_of% n, Category.assoc] }

instance category : Category (LevelString V) where
  Hom := Icon
  id := Icon.id
  comp := Icon.comp
  id_comp η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Category.id_comp (η.app h))
  comp_id η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Category.comp_id (η.app h))
  assoc η θ ζ := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦
    Category.assoc (η.app h) (θ.app h) (ζ.app h))

/-- Morphisms of strings are equal if their components at all edges are. -/
theorem hom_ext {x y : LevelString V} {η θ : x ⟶ y}
    (w : ∀ {β γ : R} (h : β ≤ γ), η.app h = θ.app h) : η = θ :=
  Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ w h)

/-- Restriction along a map of subsets and monotone maps in both variables. -/
def pullback (x : LevelString V) (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    LevelString fun β ↦ (V (g β)).pullback φ f where
  map h := (x.map (g.monotone h)).pullback φ f
  idIso β := (LevelHom.pullbackFunctor φ f).mapIso (x.idIso (g β))
  compIso h h' :=
    (LevelHom.pullbackFunctor φ f).mapIso (x.compIso (g.monotone h) (g.monotone h'))
  assoc h h' h'' S _ _ e :=
    x.assoc (g.monotone h) (g.monotone h') (g.monotone h'') (φ.toFun S) (f.monotone e)
  id_comp h S _ _ e := x.id_comp (g.monotone h) (φ.toFun S) (f.monotone e)
  comp_id h S _ _ e := x.comp_id (g.monotone h) (φ.toFun S) (f.monotone e)

/-- Restriction of morphisms of strings. -/
def pullbackFunctor (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    LevelString V ⥤ LevelString fun β ↦ (V (g β)).pullback φ f where
  obj x := x.pullback φ f g
  map η :=
    { app := fun h ↦ (LevelHom.pullbackFunctor φ f).map (η.app (g.monotone h))
      isIso_diag := fun h ↦ (η.isIso_diag (g.monotone h)).pullback φ f
      idIso_comm := fun β ↦ LevelHom.hom_ext_cell fun S _ _ a X ↦
        congrArg (fun t ↦ LevelHom.Icon.cellApp t (φ.toFun S) (f.monotone a) X)
          (η.idIso_comm (g β))
      compIso_comm := fun h h' ↦ LevelHom.hom_ext_cell fun S _ _ a X ↦
        congrArg (fun t ↦ LevelHom.Icon.cellApp t (φ.toFun S) (f.monotone a) X)
          (η.compIso_comm (g.monotone h) (g.monotone h')) }

/-- Strings with the same vertices, edges and comparisons are equal. -/
theorem eq_of_heq_components {V : R → LevelData k m P} {x y : LevelString V}
    (h : ∀ β γ (e : β ≤ γ), x.map e = y.map e) (hid : ∀ β, HEq (x.idIso β) (y.idIso β))
    (hcomp : ∀ β γ δ (e : β ≤ γ) (e' : γ ≤ δ), HEq (x.compIso e e') (y.compIso e e')) : x = y := by
  obtain ⟨M, I, K, _, _, _⟩ := x
  obtain ⟨M', I', K', _, _, _⟩ := y
  obtain rfl : @M = @M' := funext fun β ↦ funext fun γ ↦ funext fun e ↦ h β γ e
  obtain rfl : I = I' := funext fun β ↦ eq_of_heq (hid β)
  obtain rfl : @K = @K' :=
    funext fun β ↦ funext fun γ ↦ funext fun δ ↦ funext fun e ↦ funext fun e' ↦
      eq_of_heq (hcomp β γ δ e e')
  rfl

/-- Strings with equal vertices, edges and comparisons are equal. -/
theorem heq_of_components {V V' : R → LevelData k m P} (eV : ∀ β, V β = V' β) {x : LevelString V}
    {y : LevelString V'} (h : ∀ β γ (e : β ≤ γ), HEq (x.map e) (y.map e))
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β))
    (hcomp : ∀ β γ δ (e : β ≤ γ) (e' : γ ≤ δ), HEq (x.compIso e e') (y.compIso e e')) :
    HEq x y := by
  obtain rfl : V = V' := funext eV
  exact heq_of_eq (eq_of_heq_components (fun β γ e ↦ eq_of_heq (h β γ e)) hid hcomp)

/-- Restriction along identities changes nothing. -/
theorem heq_pullback_self (x : LevelString V) :
    HEq (x.pullback (ColourMap.id m) (OrderHom.id : P →o P) (OrderHom.id : R →o R)) x :=
  heq_of_components (fun β ↦ (V β).pullback_self)
    (fun _ _ h ↦ LevelHom.heq_pullback_self (x.map h))
    (fun β ↦ LevelHom.mapIso_pullback_self (x.idIso β))
    fun _ _ _ h h' ↦ LevelHom.mapIso_pullback_self (x.compIso h h')

/-- Icons between equal strings with equal components are equal. -/
theorem heq_of_app {V' : R → LevelData k m P} (eV : V = V') {x y : LevelString V}
    {x' y' : LevelString V'} (hx : HEq x x') (hy : HEq y y') {η : x ⟶ y} {θ : x' ⟶ y'}
    (w : ∀ {β γ : R} (h : β ≤ γ), HEq (η.app h) (θ.app h)) : HEq η θ := by
  subst eV
  cases eq_of_heq hx
  cases eq_of_heq hy
  exact heq_of_eq (hom_ext fun h ↦ eq_of_heq (w h))

/-- Restrictions of strings compose. -/
theorem heq_pullback_pullback {m'' : ℕ} {Q' R'' : Type} [Preorder Q'] [Preorder R'']
    (x : LevelString V) (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (ψ : ColourMap m'' m')
    (f' : Q' →o Q) (g' : R'' →o R') :
    HEq (x.pullback (ψ.comp φ) (f.comp f') (g.comp g'))
      ((x.pullback φ f g).pullback ψ f' g') :=
  heq_of_components (fun _ ↦ LevelData.pullback_pullback _ φ f ψ f')
    (fun _ _ _ ↦ LevelHom.heq_pullback_pullback _ φ f ψ f')
    (fun _ ↦ LevelHom.iso_heq_of_app (LevelData.pullback_pullback _ φ f ψ f')
      (LevelData.pullback_pullback _ φ f ψ f')
      (LevelHom.heq_id (LevelData.pullback_pullback _ φ f ψ f'))
      (LevelHom.heq_pullback_pullback _ φ f ψ f') fun _ ↦ HEq.rfl)
    fun _ _ _ _ _ ↦ LevelHom.iso_heq_of_app (LevelData.pullback_pullback _ φ f ψ f')
      (LevelData.pullback_pullback _ φ f ψ f')
      (LevelHom.heq_comp (LevelData.pullback_pullback _ φ f ψ f')
        (LevelData.pullback_pullback _ φ f ψ f') (LevelData.pullback_pullback _ φ f ψ f')
        (LevelHom.heq_pullback_pullback _ φ f ψ f') (LevelHom.heq_pullback_pullback _ φ f ψ f'))
      (LevelHom.heq_pullback_pullback _ φ f ψ f') fun _ ↦ HEq.rfl

end LevelString

end BraidedDualizability.TensModel

end
