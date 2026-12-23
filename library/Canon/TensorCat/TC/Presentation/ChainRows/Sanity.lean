/-
Tests for `Canon.TensorCat.TC.Presentation.ChainRows`.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Quasicategory
import Canon.TensorCat.TC.Presentation.ChainRows
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Tests for the rows of a bicategory

* The simplices of dimension `n` of the row at `[l]` are the chains of `l` icons between normal
  pseudofunctors from `[n]` to the bicategory: the rows are the 2-nerve of Lack and Paoli.
* The row at `[0]` is the Duskin nerve, every row is an infinity-category, and all rows have the
  same vertices, the objects of the bicategory.
* The edges of the row at `[l]` are the chains of `l` composable 2-cells, and the triangles compose
  them horizontally.
* The row at `[1]` has edges that do not come from the row at `[0]`, unless all 2-cells are
  identities.  The 2-category of categories is an example.
* All rows of an ordinary category, as a bicategory with identity 2-cells only, are its nerve.
* The double nerve of a strict 2-category is the part of the rows whose 2-cells on triangles are
  identities.
-/

namespace ComparisonTheorems.TCPresentation.ChainRowsSanity

universe w v u u'

open CategoryTheory Bicategory Opposite Simplicial SSet stdSimplex
open Published2.DuskinNerve Published.HigherCategory
open ChainCategory (hcomp)

section Value

variable {B : Type u} [Bicategory.{w, v} B] {l : SimplexCategory}

/-- The functor that sends a chain of 2-cells to its member `p`. -/
abbrev valueAt (p : Fin (l.len + 1)) (x y : B) : (Fin (l.len + 1) ⥤ (x ⟶ y)) ⥤ (x ⟶ y) :=
  (evaluation _ _).obj p

/-- Two transformations of chains agree if they agree at every member. -/
theorem chain_hom_ext {x y : Chains B l} {F G : x ⟶ y} {η θ : F ⟶ G}
    (h : ∀ p, (valueAt p x.as y.as).map η = (valueAt p x.as y.as).map θ) : η = θ :=
  NatTrans.ext (funext h)

/-- The member `p` of a diagram of chains: the diagram of the `p`-th 1-cells of the chains. -/
def member {K : SSet.{u'}} (p : Fin (l.len + 1)) (X : Diagram K (Chains B l)) : Diagram K B where
  obj x := (X.obj x).as
  map e := (valueAt p _ _).obj (X.map e)
  comp t := (valueAt p _ _).mapIso (X.comp t)
  map_id x := congrArg (valueAt p _ _).obj (X.map_id x)
  comp_idComp e := (congrArg (valueAt p _ _).map (X.comp_idComp e)).trans
    (((valueAt p _ _).map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map (valueAt p _ _) _)))
  comp_compId e := (congrArg (valueAt p _ _).map (X.comp_compId e)).trans
    (((valueAt p _ _).map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map (valueAt p _ _) _)))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    congrArg (valueAt p _ _).map (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

end Value

/-! ### The 2-nerve -/

section TwoNerve

variable {B : Type u} [Bicategory.{w, v} B] {n : ℕ} {l : SimplexCategory} {x : Fin (n + 1) → B}

/-- The *normal pseudofunctors* from the ordinal `[n]` to a bicategory with the objects `x i`. -/
structure NormalFunctor (x : Fin (n + 1) → B) where
  /-- The 1-cell of an arrow of `[n]`. -/
  map {i j : Fin (n + 1)} (h : i ≤ j) : x i ⟶ x j
  /-- The invertible 2-cell of two composable arrows of `[n]`. -/
  comp {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) : map h ≫ map h' ≅ map (h.trans h')
  map_id (i : Fin (n + 1)) : map (le_refl i) = 𝟙 (x i)
  id_comp {i j : Fin (n + 1)} (h : i ≤ j) :
    (comp (le_refl i) h).hom = eqToHom (by rw [map_id]) ≫ (λ_ (map h)).hom
  comp_id {i j : Fin (n + 1)} (h : i ≤ j) :
    (comp h (le_refl j)).hom = eqToHom (by rw [map_id]) ≫ (ρ_ (map h)).hom
  assoc {i j k m : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ m) :
    (comp h h').hom ▷ map h'' ≫ (comp (h.trans h') h'').hom =
      (α_ (map h) (map h') (map h'')).hom ≫ map h ◁ (comp h' h'').hom ≫
        (comp h (h'.trans h'')).hom

/-- An *icon* between normal pseudofunctors with the same objects: a 2-cell for every arrow of
`[n]`, the identity for an identity, compatible with the composition of arrows. -/
structure Icon (F G : NormalFunctor x) where
  /-- The 2-cell of an arrow of `[n]`. -/
  app {i j : Fin (n + 1)} (h : i ≤ j) : F.map h ⟶ G.map h
  app_id (i : Fin (n + 1)) : app (le_refl i) = eqToHom ((F.map_id i).trans (G.map_id i).symm)
  app_comp {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) :
    (F.comp h h').hom ≫ app (h.trans h') = (app h ▷ _ ≫ _ ◁ app h') ≫ (G.comp h h').hom

/-- Two icons with the same 2-cells are equal. -/
theorem Icon.ext_app {F G : NormalFunctor x} {η θ : Icon F G}
    (h : ∀ {i j : Fin (n + 1)} (hij : i ≤ j), η.app hij = θ.app hij) : η = θ := by
  cases η
  cases θ
  congr
  funext i j hij
  exact h hij

/-- The category of normal pseudofunctors with given objects and icons. -/
instance (x : Fin (n + 1) → B) : Category (NormalFunctor x) where
  Hom := Icon
  id F := ⟨fun _ => 𝟙 _, fun _ => rfl, fun _ _ => by simp⟩
  comp η θ := ⟨fun h => η.app h ≫ θ.app h, fun i => by rw [η.app_id, θ.app_id, eqToHom_trans],
    fun h h' => by
      rw [← Category.assoc, η.app_comp, Category.assoc, θ.app_comp]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [whisker_exchange_assoc]⟩
  id_comp _ := Icon.ext_app fun _ => Category.id_comp _
  comp_id _ := Icon.ext_app fun _ => Category.comp_id _
  assoc _ _ _ := Icon.ext_app fun _ => Category.assoc _ _ _

/-- The chain of 2-cells that a chain of icons has at an arrow of `[n]`. -/
def iconChain (G : Fin (l.len + 1) ⥤ NormalFunctor x) {i j : Fin (n + 1)} (h : i ≤ j) :
    Fin (l.len + 1) ⥤ (x i ⟶ x j) where
  obj p := (G.obj p).map h
  map f := (G.map f).app h
  map_id p := by rw [G.map_id]; rfl
  map_comp f g := by rw [G.map_comp]; rfl

/-- The chain at an identity of `[n]` is constant at an identity. -/
theorem iconChain_refl (G : Fin (l.len + 1) ⥤ NormalFunctor x) (i : Fin (n + 1)) :
    iconChain G (le_refl i) = (Functor.const _).obj (𝟙 (x i)) :=
  CategoryTheory.Functor.ext (fun p => (G.obj p).map_id i) fun p q f => by
    refine ((G.map f).app_id i).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _)).symm)
    exact (eqToHom_trans ((G.obj p).map_id i) ((G.obj q).map_id i).symm).symm

/-- The simplex of the row at `[l]` that a chain of `l` icons is. -/
def ofIcons (G : Fin (l.len + 1) ⥤ NormalFunctor x) : SimplexData n (Chains B l) where
  obj := x
  map h := iconChain G h
  comp h h' := NatIso.ofComponents (fun p => (G.obj p).comp h h') fun f =>
    ((G.map f).app_comp h h').symm
  map_refl i := iconChain_refl G i
  comp_refl_left h := chain_hom_ext fun p => ((G.obj p).id_comp h).trans (Eq.symm
    (((valueAt p _ _).map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map (valueAt p _ _) _))))
  comp_refl_right h := chain_hom_ext fun p => ((G.obj p).comp_id h).trans (Eq.symm
    (((valueAt p _ _).map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map (valueAt p _ _) _))))
  assoc h h' h'' _ _ _ := NatTrans.ext (funext fun p => (G.obj p).assoc h h' h'')

/-- The normal pseudofunctor that a simplex of the Duskin nerve is. -/
def toNormal (X : Diagram (Δ[n] : SSet.{u'}) B) :
    NormalFunctor fun i => X.obj (obj₀Equiv.symm i) where
  map h := X.map (stdEdge h)
  comp h h' := X.comp (stdTriangle h h')
  map_id i := map_stdEdge_refl X i
  id_comp h := comp_stdTriangle_refl_left X h
  comp_id h := comp_stdTriangle_refl_right X h
  assoc h h' h'' := X.comp_assoc _ _ _ _ (stdTetrahedron h h' h'')
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)

/-- The arrows of a constant functor are identities. -/
theorem map_eq_eqToHom {y z : B} {F : Fin (l.len + 1) ⥤ (y ⟶ z)} {c : y ⟶ z}
    (h : F = (Functor.const _).obj c) {p q : Fin (l.len + 1)} (f : p ⟶ q) (e : F.obj p = F.obj q) :
    F.map f = eqToHom e := by
  subst h
  rfl

/-- The chain of icons that a simplex of a row is. -/
def toIcons (X : Diagram (Δ[n] : SSet.{u'}) (Chains B l)) :
    Fin (l.len + 1) ⥤ NormalFunctor fun i => (X.obj (obj₀Equiv.symm i)).as where
  obj p := toNormal (member p X)
  map f :=
    { app h := (X.map (stdEdge h)).map f
      app_id i := map_eq_eqToHom (map_stdEdge_refl X i) f _
      app_comp h h' := ((X.comp (stdTriangle h h')).hom.naturality f).symm }
  map_id _ := Icon.ext_app fun h => (X.map (stdEdge h)).map_id _
  map_comp _ _ := Icon.ext_app fun h => (X.map (stdEdge h)).map_comp _ _

end TwoNerve

section General

variable {B : Type u} [Bicategory.{w, v} B] {l m : SimplexCategory} {n : ℕ} {x y z : B}

/-- The row of a bicategory at the ordinal `[l]`. -/
abbrev row (B : Type u) [Bicategory.{w, v} B] (l : SimplexCategory) : SSet.{max u v w} :=
  (rows B).obj (op fun _ => l)

/-- The map from the row at `[l]` to the row at `[m]` that a map from `[m]` to `[l]` gives. -/
abbrev rowMap (B : Type u) [Bicategory.{w, v} B] (f : m ⟶ l) : row B l ⟶ row B m :=
  (rows B).map (Quiver.Hom.op fun _ => f)

/-- A simplex of the row at `[l]`, as a diagram of chains of `l` composable 2-cells. -/
abbrev diagram (X : row B l _⦋n⦌) : Diagram (Δ[n] : SSet.{max u v w}) (Chains B l) :=
  X

/-- The simplex of the row at `[l]` that a chain of `l` icons between normal pseudofunctors from
`[n]` is. -/
def iconSimplex {x : Fin (n + 1) → B} (G : Fin (l.len + 1) ⥤ NormalFunctor x) : row B l _⦋n⦌ :=
  (ofIcons G).toDiagram

/-- The simplices of dimension `n` of the row at `[l]` are the chains of `l` icons between normal
pseudofunctors from `[n]` to the bicategory. -/
theorem bijective_iconSimplex (B : Type u) [Bicategory.{w, v} B] (l : SimplexCategory) (n : ℕ) :
    Function.Bijective fun G : Σ x : Fin (n + 1) → B, Fin (l.len + 1) ⥤ NormalFunctor x =>
      iconSimplex G.2 :=
  Function.bijective_iff_has_inverse.2 ⟨fun X => ⟨_, toIcons (diagram X)⟩, fun _ => rfl, fun _ =>
    ext_of_lt (fun _ => rfl) (fun _ _ => HEq.rfl) fun _ _ _ _ => heq_of_eq (Iso.ext rfl)⟩

/-- A map of ordinals restricts a chain of icons. -/
theorem rowMap_iconSimplex {x : Fin (n + 1) → B} (f : m ⟶ l)
    (G : Fin (l.len + 1) ⥤ NormalFunctor x) :
    (rowMap B f).app (op ⦋n⦌) (iconSimplex G) =
      iconSimplex (f.toOrderHom.monotone.functor ⋙ G) :=
  ext_of_lt (fun _ => rfl) (fun _ _ => HEq.rfl) fun _ _ _ _ => heq_of_eq (Iso.ext rfl)

/-! ### The row at zero -/

/-- Every row is an infinity-category. -/
instance quasicategory_row (B : Type u) [Bicategory.{w, v} B] (l : SimplexCategory) :
    Quasicategory (row B l) :=
  inferInstanceAs (Quasicategory (duskinNerve (Chains B l)))

/-- A diagram, as a diagram of constant chains. -/
def constant {K : SSet.{u'}} (l : SimplexCategory) (X : Diagram K B) : Diagram K (Chains B l) where
  obj x := X.obj x
  map e := (Functor.const _).obj (X.map e)
  comp t := NatIso.ofComponents (fun _ => X.comp t) fun _ => by
    change (_ ▷ _ ≫ _ ◁ _) ≫ _ = _ ≫ 𝟙 _
    simp
  map_id x := congrArg (Functor.const _).obj (X.map_id x)
  comp_idComp e := chain_hom_ext fun p => (X.comp_idComp e).trans (Eq.symm
    (((valueAt p _ _).map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map (valueAt p _ _) _))))
  comp_compId e := chain_hom_ext fun p => (X.comp_compId e).trans (Eq.symm
    (((valueAt p _ _).map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map (valueAt p _ _) _))))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    NatTrans.ext (funext fun _ => X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

/-- Invertible transformations between composites of chains of length zero agree if their values
do. -/
theorem iso_heq_of_value {x y z : Chains B ⦋0⦌} {F F' : x ⟶ y} {G G' : y ⟶ z} {H H' : x ⟶ z}
    (hF : F = F') (hG : G = G') (hH : H = H') {θ : F ≫ G ≅ H} {θ' : F' ≫ G' ≅ H'}
    (h : (valueAt 0 x.as z.as).mapIso θ ≍ (valueAt 0 x.as z.as).mapIso θ') : θ ≍ θ' := by
  subst hF hG hH
  refine heq_of_eq (Iso.ext (chain_hom_ext fun p => ?_))
  obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact congrArg Iso.hom (eq_of_heq h)

/-- A chain of length zero is its only member. -/
theorem constant_member {K : SSet.{u'}} (X : Diagram K (Chains B ⦋0⦌)) :
    constant ⦋0⦌ (member 0 X) = X := by
  have h {x y : B} (F : Fin 1 ⥤ (x ⟶ y)) : (Functor.const _).obj (F.obj 0) = F :=
    ComposableArrows.ext₀ rfl
  exact Diagram.ext_heq (fun _ => rfl) (fun e => heq_of_eq (h _)) fun t =>
    iso_heq_of_value (h _) (h _) (h _) (heq_of_eq (Iso.ext rfl))

/-- The row at `[0]` is the Duskin nerve: a chain of length zero is a 1-cell. -/
theorem exists_row_zero_iso (B : Type u) [Bicategory.{w, v} B] :
    ∃ e : row B ⦋0⦌ ≅ duskinNerve B,
      ∀ (n : ℕ) (X : row B ⦋0⦌ _⦋n⦌), e.hom.app (op ⦋n⦌) X = member 0 (diagram X) :=
  ⟨NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := member 0
      invFun := constant ⦋0⦌
      left_inv := constant_member
      right_inv _ := rfl }) fun _ => rfl, fun _ _ => rfl⟩

/-! ### Edges and triangles -/

/-- The edge of the row at `[l]` that a chain of `l` composable 2-cells is. -/
def chainEdge (F : Fin (l.len + 1) ⥤ (x ⟶ y)) : row B l _⦋1⦌ :=
  (SimplexData.one (B := Chains B l) (X := ![x, y]) F).toDiagram

/-- The vertices of the row at `[l]` are the objects of the bicategory. -/
theorem bijective_vertex (B : Type u) [Bicategory.{w, v} B] (l : SimplexCategory) :
    Function.Bijective fun X : row B l _⦋0⦌ => ((diagram X).obj (obj₀Equiv.symm 0)).as := by
  refine ⟨fun X Y h => ext_of_lt (fun i => ?_) (fun {i j} _ h => ?_) fun {i j k} _ _ h => ?_,
    fun x => ⟨(row B l).δ 0 (chainEdge ((Functor.const _).obj (𝟙 x))), rfl⟩⟩
  · fin_cases i
    exact h
  · omega
  · omega

/-- The maps between the rows are bijective on vertices. -/
theorem bijective_rowMap_vertex (B : Type u) [Bicategory.{w, v} B] (f : m ⟶ l) :
    Function.Bijective ((rowMap B f).app (op ⦋0⦌)) :=
  ((bijective_vertex B m).of_comp_iff' _).1 (bijective_vertex B l)

/-- The edges of the row at `[l]` are the chains of `l` composable 2-cells. -/
theorem bijective_chainEdge (B : Type u) [Bicategory.{w, v} B] (l : SimplexCategory) :
    Function.Bijective fun F : Σ x y : B, Fin (l.len + 1) ⥤ (x ⟶ y) => chainEdge F.2.2 := by
  refine ⟨?_, fun X => ?_⟩
  · rintro ⟨x, y, F⟩ ⟨x', y', F'⟩ h
    have h₀ : x = x' := congrArg (fun X => (diagram X).obj (obj₀Equiv.symm 0)) h
    have h₁ : y = y' := congrArg (fun X => (diagram X).obj (obj₀Equiv.symm 1)) h
    subst h₀ h₁
    have h₂ : F ≍ F' := congr_arg_heq (fun X => (diagram X).map edge₁) h
    rw [eq_of_heq h₂]
  · refine ⟨⟨(diagram X).obj (obj₀Equiv.symm 0), (diagram X).obj (obj₀Equiv.symm 1),
      (diagram X).map edge₁⟩, ?_⟩
    refine ext_of_lt (fun i => ?_) (fun {i j} hij h => ?_) fun {i j k} _ _ hij hjk => ?_
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
    · omega

/-- A map of ordinals restricts the chain on an edge. -/
theorem rowMap_chainEdge (f : m ⟶ l) (F : Fin (l.len + 1) ⥤ (x ⟶ y)) :
    (rowMap B f).app (op ⦋1⦌) (chainEdge F) =
      chainEdge (f.toOrderHom.monotone.functor ⋙ F) := by
  refine ext_of_lt (fun i => rfl) (fun {i j} hij h => ?_) fun {i j k} _ _ hij hjk => ?_
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  · omega

/-- Three chains bound a triangle of the row at `[l]` exactly if the third one is isomorphic to the
horizontal composite of the two others. -/
theorem exists_triangle_iff {F : Fin (l.len + 1) ⥤ (x ⟶ y)} {G : Fin (l.len + 1) ⥤ (y ⟶ z)}
    {H : Fin (l.len + 1) ⥤ (x ⟶ z)} :
    (∃ s : row B l _⦋2⦌, (row B l).δ 2 s = chainEdge F ∧ (row B l).δ 0 s = chainEdge G ∧
      (row B l).δ 1 s = chainEdge H) ↔ Nonempty (hcomp F G ≅ H) := by
  constructor
  · rintro ⟨s, h₂, h₀, h₁⟩
    have face {i j : Fin 3} (hij : i ≤ j) (q : Fin 3) {x' y' : B} {E : Fin (l.len + 1) ⥤ (x' ⟶ y')}
        (h : (row B l).δ q s = chainEdge E)
        (hq : (edge₁.map (stdSimplex.map (SimplexCategory.δ q))).edge = (stdEdge hij).edge) :
        (diagram s).map (stdEdge hij) ≍ E :=
      ((diagram s).map_heq hq).symm.trans (congr_arg_heq (fun X => (diagram X).map edge₁) h)
    have hx := congrArg (fun X => (diagram X).obj (obj₀Equiv.symm 0)) h₂
    have hy := congrArg (fun X => (diagram X).obj (obj₀Equiv.symm 0)) h₀
    have hz := congrArg (fun X => (diagram X).obj (obj₀Equiv.symm 1)) h₀
    have hF := face (zero_le_one (α := Fin 3)) 2 h₂ (by ext i; fin_cases i <;> rfl)
    have hG := face (show (1 : Fin 3) ≤ 2 by decide) 0 h₀ (by ext i; fin_cases i <;> rfl)
    have hH := face (show (0 : Fin 3) ≤ 2 by decide) 1 h₁ (by ext i; fin_cases i <;> rfl)
    exact ⟨cast (iso_congr (B := Chains B l) hx hy hz hF hG hH) ((diagram s).comp triangle₂)⟩
  · rintro ⟨θ⟩
    refine ⟨(SimplexData.two (B := Chains B l) (X := ![x, y, z]) (f := F) (g := G) (h := H)
      θ).toDiagram, ?_, ?_, ?_⟩ <;>
    refine ext_of_lt (fun i => ?_) (fun {i j} hij h => ?_) fun {i j k} _ _ hij hjk => ?_
    all_goals first
      | omega
      | (fin_cases i <;> first
          | rfl
          | (fin_cases j <;> first | exact absurd h (by decide) | rfl))

/-- A chain of one 2-cell that comes from a chain of length zero has an identity as its 2-cell. -/
theorem map_eq_eqToHom_of_eq_comp {F : Fin 2 ⥤ (x ⟶ y)} {G : Fin 1 ⥤ (x ⟶ y)}
    (h : (SimplexCategory.σ (0 : Fin 1)).toOrderHom.monotone.functor ⋙ G = F) :
    ∃ e : F.obj 0 = F.obj 1, F.map (homOfLE zero_le_one) = eqToHom e := by
  subst h
  exact ⟨rfl, G.map_id _⟩

/-- All edges of the row at `[1]` come from the row at `[0]` exactly if the bicategory has no
2-cells other than identities. -/
theorem surjective_rowMap_iff (B : Type u) [Bicategory.{w, v} B] :
    Function.Surjective ((rowMap B (SimplexCategory.σ (0 : Fin 1))).app (op ⦋1⦌)) ↔
      IsLocallyDiscrete B := by
  constructor
  · intro h x y
    have key {f g : x ⟶ y} (α : f ⟶ g) : ∃ e : f = g, α = eqToHom e := by
      obtain ⟨Z, hZ⟩ := h (chainEdge (l := ⦋1⦌) (ComposableArrows.mk₁ α))
      obtain ⟨⟨x', y', G⟩, rfl⟩ := (bijective_chainEdge B ⦋0⦌).2 Z
      have h₁ := (bijective_chainEdge B ⦋1⦌).1 (a₁ := ⟨x', y', _⟩) (a₂ := ⟨x, y, _⟩)
        ((rowMap_chainEdge (SimplexCategory.σ (0 : Fin 1)) G).symm.trans hZ)
      obtain rfl : x' = x := congrArg Sigma.fst h₁
      have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
      obtain rfl : y' = y := congrArg Sigma.fst h₂
      exact map_eq_eqToHom_of_eq_comp (eq_of_heq (Sigma.mk.inj h₂).2)
    refine ⟨fun f g => ⟨fun α β => ?_⟩, fun α => (key α).1⟩
    obtain ⟨rfl, rfl⟩ := key α
    exact (key β).2.symm
  · intro h Z
    obtain ⟨⟨x, y, F⟩, rfl⟩ := (bijective_chainEdge B ⦋1⦌).2 Z
    refine ⟨chainEdge (l := ⦋0⦌) (ComposableArrows.mk₀ (F.obj 0)),
      (rowMap_chainEdge (SimplexCategory.σ (0 : Fin 1)) _).trans (congrArg chainEdge ?_)⟩
    exact CategoryTheory.Functor.ext
      (fun p => obj_ext_of_isDiscrete (F.map (homOfLE (Fin.zero_le p))))
      fun _ _ _ => Subsingleton.elim _ _

/-- In the 2-category of categories there are 2-cells that are not identities, and so the row at
`[1]` has edges that do not come from the row at `[0]`. -/
theorem not_surjective_rowMap_cat :
    ¬ Function.Surjective ((rowMap Cat.{0, 0} (SimplexCategory.σ (0 : Fin 1))).app (op ⦋1⦌)) :=
  fun h => by
    have α : ((Functor.const (Fin 2)).obj (0 : Fin 2)).toCatHom ⟶
        ((Functor.const (Fin 2)).obj (1 : Fin 2)).toCatHom :=
      NatTrans.toCatHom₂ ((Functor.const (Fin 2)).map (homOfLE zero_le_one))
    have e := ((surjective_rowMap_iff _).1 h (Cat.of (Fin 2)) (Cat.of (Fin 2))).eq_of_hom α
    have h₀ : (0 : Fin 2) = 1 := congrArg (fun F => F.toFunctor.obj (0 : Fin 2)) e
    exact absurd h₀ (by decide)

end General

/-! ### Maps to a category -/

section Projection

variable {B : Type u} [Bicategory.{w, v} B] {D : Type (max u v w)} [Category.{0} D]
  (P : Pseudofunctor B (LocallyDiscrete D)) {l : SimplexCategory} {x y : B}

/-- The map from a row to the nerve of `D` sends a chain of 2-cells to the arrow under any of its
1-cells. -/
theorem rowsProj_chainEdge (F : Fin (l.len + 1) ⥤ (x ⟶ y)) (p : Fin (l.len + 1)) :
    ((rowsProj P).app (op fun _ => l)).app (op ⦋1⦌) (chainEdge F) =
      ComposableArrows.mk₁ (P.map (F.obj p)).as :=
  ComposableArrows.ext₁ rfl rfl ((baseMap_eq P (F.map (homOfLE (Fin.zero_le p)))).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

end Projection

section LocallyDiscrete

variable {D : Type u} [Category.{0} D] {l : SimplexCategory}

/-- A string of arrows of a category, as a diagram of constant chains. -/
def ofArrows {n : ℕ} (l : SimplexCategory) (F : ComposableArrows D n) :
    Diagram (Δ[n] : SSet.{u'}) (Chains (LocallyDiscrete D) l) where
  obj x := (⟨F.obj (x 0)⟩ : LocallyDiscrete D)
  map e := (Functor.const _).obj (F.map (homOfLE (le_of_edge e))).toLoc
  comp _ := NatIso.ofComponents (fun _ => eqToIso (Discrete.ext (F.map_comp _ _).symm)) fun _ =>
    Subsingleton.elim _ _
  map_id _ := congrArg (Functor.const _).obj (Discrete.ext (F.map_id _))
  comp_idComp _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  comp_compId _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  comp_assoc _ _ _ _ _ _ _ _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)

/-- Chains in a discrete category with the same first member are equal. -/
theorem chain_heq {x y x' y' : LocallyDiscrete D} (hx : x = x') (hy : y = y')
    {F : Fin (l.len + 1) ⥤ (x ⟶ y)} {G : Fin (l.len + 1) ⥤ (x' ⟶ y')}
    (h : (F.obj 0).as ≍ (G.obj 0).as) : F ≍ G := by
  subst hx hy
  refine heq_of_eq (CategoryTheory.Functor.ext (fun p => ?_) fun _ _ _ => Subsingleton.elim _ _)
  exact (obj_ext_of_isDiscrete (F.map (homOfLE (Fin.zero_le p)))).symm.trans
    ((Discrete.ext (eq_of_heq h)).trans
      (obj_ext_of_isDiscrete (G.map (homOfLE (Fin.zero_le p)))))

/-- There is at most one 2-cell between chains in a discrete category. -/
instance {x y : Chains (LocallyDiscrete D) l} (F G : x ⟶ y) : Subsingleton (F ≅ G) :=
  ⟨fun _ _ => Iso.ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩

/-- All rows of an ordinary category, as a bicategory with identity 2-cells only, are its nerve. -/
theorem isIso_rowsProj_id (D : Type u) [Category.{0} D] :
    IsIso (rowsProj (Pseudofunctor.id (LocallyDiscrete D))) := by
  have h (L : (Fin 1 → SimplexCategory)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
      Function.Bijective (((rowsProj (Pseudofunctor.id (LocallyDiscrete D))).app L).app n) := by
    refine ⟨fun X Y h => ?_, fun F => ⟨ofArrows (L.unop 0) F, rfl⟩⟩
    have h₀ (i) : Diagram.obj X (obj₀Equiv.symm i) = Diagram.obj Y (obj₀Equiv.symm i) :=
      LocallyDiscrete.ext (congrArg (fun F : ComposableArrows D n.unop.len => F.obj i) h)
    have h₁ {i j} (hij : i ≤ j) : Diagram.map X (stdEdge hij) ≍ Diagram.map Y (stdEdge hij) :=
      chain_heq (h₀ i) (h₀ j) (Functor.hcongr_hom h (homOfLE hij))
    exact ext_of_lt h₀ (fun hij _ => h₁ hij) fun {i j k} hij hjk _ _ => Subsingleton.helim
      (iso_congr (h₀ i) (h₀ j) (h₀ k) (h₁ hij) (h₁ hjk) (h₁ (hij.trans hjk))) _ _
  have h' (L) : IsIso ((rowsProj (Pseudofunctor.id (LocallyDiscrete D))).app L) :=
    have (n : SimplexCategoryᵒᵖ) := (isIso_iff_bijective _).2 (h L n)
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end LocallyDiscrete

/-! ### Strict 2-categories -/

section Strict

variable {B : Type u} [Bicategory.{w, v} B] [Strict B] {n : ℕ} {l : SimplexCategory}

/-- The chains of 2-cells of a strict 2-category are composed strictly. -/
instance strict_chains (l : SimplexCategory) : Strict (Chains B l) where
  id_comp F := ChainCategory.id_hcomp F
  comp_id F := ChainCategory.hcomp_id F
  assoc F G H := ChainCategory.hcomp_assoc F G H
  leftUnitor_eqToIso F := Iso.ext (chain_hom_ext fun p => by
    rw [eqToIso.hom, eqToHom_map]
    exact congrArg Iso.hom (Strict.leftUnitor_eqToIso (F.obj p)))
  rightUnitor_eqToIso F := Iso.ext (chain_hom_ext fun p => by
    rw [eqToIso.hom, eqToHom_map]
    exact congrArg Iso.hom (Strict.rightUnitor_eqToIso (F.obj p)))
  associator_eqToIso F G H := Iso.ext (chain_hom_ext fun p => by
    rw [eqToIso.hom, eqToHom_map]
    exact congrArg Iso.hom (Strict.associator_eqToIso (F.obj p) (G.obj p) (H.obj p)))

variable (F : ComposableArrows (ChainCategory B l) n)

/-- The object at a place of a string of chains. -/
def stringObj (i : Fin (n + 1)) : Chains B l :=
  F.obj i

/-- The 1-cell between two places of a string of chains. -/
def stringMap {i j : Fin (n + 1)} (h : i ≤ j) : stringObj F i ⟶ stringObj F j :=
  F.map (homOfLE h)

/-- The 1-cells between the places of a string compose. -/
theorem stringMap_comp {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) :
    stringMap F h ≫ stringMap F h' = stringMap F (h.trans h') :=
  (F.map_comp (homOfLE h) (homOfLE h')).symm

/-- A string of chains, as a diagram whose 2-cells are identities. -/
def ofString : Diagram (Δ[n] : SSet.{u'}) (Chains B l) where
  obj x := stringObj F (x 0)
  map e := stringMap F (le_of_edge e)
  comp {_ _ _ e f _} _ := eqToIso (stringMap_comp F (le_of_edge e) (le_of_edge f))
  map_id _ := F.map_id _
  comp_idComp e := by
    rw [Strict.leftUnitor_eqToIso]
    exact (eqToHom_trans _ (Strict.id_comp _)).symm
  comp_compId e := by
    rw [Strict.rightUnitor_eqToIso]
    exact (eqToHom_trans _ (Strict.comp_id _)).symm
  comp_assoc _ _ _ _ _ _ _ _ _ := by
    rw [Strict.associator_eqToIso]
    simp [eqToHom_whiskerRight, whiskerLeft_eqToHom]

/-- The string of shorter or longer chains that a map of ordinals gives. -/
def restrictString {m : SimplexCategory} (f : m ⟶ l) : ComposableArrows (ChainCategory B m) n :=
  F ⋙ ((chainFunctor B).map f.op).toFunctor

/-- A map of ordinals restricts the chains of a string. -/
theorem reindex_ofString {m : SimplexCategory} (f : m ⟶ l) :
    Chains.reindex f (ofString F : Diagram (Δ[n] : SSet.{u'}) _) = ofString (restrictString F f) :=
  Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun {_ _ _ e e' _} _ => heq_of_eq
    (Iso.ext (eqToHom_map (Chains.restrict f _ _)
      (stringMap_comp F (le_of_edge e) (le_of_edge e'))))

/-- The cells of the double nerve of a strict 2-category, as simplices of the rows. -/
def ofCell (B : Type u) [Bicategory.{w, v} B] [Strict B] (l : SimplexCategory) :
    nerve (ChainCategory B l) ⟶ duskinNerve (Chains B l) where
  app _ := ↾ofString
  naturality _ _ _ := rfl

/-- The string of chains that a simplex of a row with identities on all triangles is. -/
def stringOf (X : Diagram (Δ[n] : SSet.{u'}) (Chains B l))
    (h : ∀ {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k),
      X.map (stdEdge hij) ≫ X.map (stdEdge hjk) = X.map (stdEdge (hij.trans hjk))) :
    ComposableArrows (ChainCategory B l) n where
  obj i := X.obj (obj₀Equiv.symm i)
  map f := X.map (stdEdge f.le)
  map_id i := (congrArg X.map (stdEdge_refl i)).trans (X.map_id _)
  map_comp f g := (h f.le g.le).symm

/-- The cells of the double nerve are the simplices of the rows with identities on all triangles. -/
theorem mem_range_ofString_iff (X : Diagram (Δ[n] : SSet.{u'}) (Chains B l)) :
    X ∈ Set.range ofString ↔ ∀ {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k),
      ∃ h, X.comp (stdTriangle hij hjk) = eqToIso h := by
  constructor
  · rintro ⟨F, rfl⟩ i j k hij hjk
    exact ⟨stringMap_comp F hij hjk, rfl⟩
  · intro h
    refine ⟨stringOf X fun hij hjk => (h hij hjk).1, ?_⟩
    exact ext_of_lt (fun _ => rfl) (fun _ _ => HEq.rfl) fun hij hjk _ _ =>
      heq_of_eq (h hij hjk).2.symm

/-- Different cells of the double nerve are different simplices of the rows. -/
theorem injective_ofString : Function.Injective
    (ofString : _ → Diagram (Δ[n] : SSet.{u'}) (Chains B l)) := by
  intro F G h
  have key {X Y : Diagram (Δ[n] : SSet.{u'}) (Chains B l)} (e : X = Y) (hX) (hY) :
      stringOf X hX = stringOf Y hY := by
    subst e
    rfl
  exact key h (fun hij hjk => stringMap_comp F hij hjk) fun hij hjk => stringMap_comp G hij hjk

/-- The double nerve of a strict 2-category is the part of the rows with identities on all
triangles. -/
theorem exists_doubleNerve_hom (B : Type u) [Bicategory.{w, v} B] [Strict B] :
    ∃ φ : (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ (doubleNerve B).flip ⟶ rows B,
      ∀ (l : SimplexCategory) (n : ℕ), Function.Injective ((φ.app (op fun _ => l)).app (op ⦋n⦌)) ∧
        ∀ X : row B l _⦋n⦌, X ∈ Set.range ((φ.app (op fun _ => l)).app (op ⦋n⦌)) ↔
          ∀ {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k),
            ∃ h, (diagram X).comp (stdTriangle hij hjk) = eqToIso h := by
  refine ⟨{ app L := ofCell B (L.unop 0), naturality := ?_ }, fun _ _ =>
    ⟨injective_ofString (B := B), mem_range_ofString_iff (B := B)⟩⟩
  intro L M f
  ext n F
  exact (reindex_ofString (B := B) F (f.unop 0)).symm

end Strict

end ComparisonTheorems.TCPresentation.ChainRowsSanity
