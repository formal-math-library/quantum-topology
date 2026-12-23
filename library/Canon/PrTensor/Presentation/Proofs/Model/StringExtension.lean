import Canon.PrTensor.Presentation.Proofs.Model.LevelStringOps

/-!
# Adding a first vertex to a string

Constant strings, and the extension of a string by coherent edges out of a new first vertex. The
new identity edge is strict, so strings built in this way restrict to strings of the same form.

## Main definitions

* `BraidedDualizability.TensModel.LevelString.const`: constant strings.
* `BraidedDualizability.TensModel.LevelString.cons`: a string with one vertex added in front.
* `BraidedDualizability.TensModel.LevelString.consHom`: morphisms of such strings.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

variable {k : Type u} [Field k] {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {R R' : Type} [Preorder R] [Preorder R']

namespace LevelString

/-- The string constant at a level diagram, with identity edges. -/
def const (L : LevelData k m P) : LevelString fun _ : R ↦ L where
  map _ := LevelHom.id L
  idIso _ := Iso.refl _
  compIso _ _ := LevelHom.idCompIso _
  assoc _ _ _ _ _ _ _ _ := rfl
  id_comp _ _ _ _ _ _ := Category.comp_id _
  comp_id _ _ _ _ _ _ := Category.comp_id _

section Cons

variable {n : ℕ} {W : Fin (n + 2) → LevelData k m P}
  (x : LevelString fun β : Fin (n + 1) ↦ W β.succ) (G : ∀ β : Fin (n + 1),
      LevelHom (W 0) (W β.succ))

/-- The edges of a string extended at the front. -/
def consMap : ∀ β γ : Fin (n + 2), β ≤ γ → LevelHom (W β) (W γ)
  | ⟨0, _⟩, ⟨0, _⟩, _ => LevelHom.id (W _)
  | ⟨0, _⟩, ⟨γ + 1, hγ⟩, _ => G ⟨γ, Nat.lt_of_succ_lt_succ hγ⟩
  | ⟨β + 1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero β)
  | ⟨β + 1, hβ⟩, ⟨γ + 1, hγ⟩, h =>
    x.map (β := ⟨β, Nat.lt_of_succ_lt_succ hβ⟩) (γ := ⟨γ, Nat.lt_of_succ_lt_succ hγ⟩)
      (Nat.le_of_succ_le_succ h)

variable (e : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G β).comp (x.map h) ≅ G γ)

/-- The comparisons of composites of a string extended at the front. -/
def consCompIso (β γ δ : Fin (n + 2)) : ∀ (h : β ≤ γ) (h' : γ ≤ δ),
    (consMap x G β γ h).comp (consMap x G γ δ h') ≅ consMap x G β δ (h.trans h') :=
  Fin.cases (motive := fun β ↦ ∀ (γ δ : Fin (n + 2)) (h : β ≤ γ) (h' : γ ≤ δ),
      (consMap x G β γ h).comp (consMap x G γ δ h') ≅ consMap x G β δ (h.trans h'))
    (fun γ ↦ Fin.cases (motive := fun γ ↦ ∀ (δ : Fin (n + 2)) (h : 0 ≤ γ) (h' : γ ≤ δ),
        (consMap x G 0 γ h).comp (consMap x G γ δ h') ≅ consMap x G 0 δ (h.trans h'))
      (fun δ _ h' ↦ LevelHom.idCompIso (consMap x G 0 δ h'))
      (fun (γ : Fin (n + 1)) (δ : Fin (n + 2)) ↦ Fin.cases (motive := fun δ ↦
          ∀ (h : 0 ≤ γ.succ) (h' : γ.succ ≤ δ),
          (consMap x G 0 γ.succ h).comp (consMap x G γ.succ δ h') ≅
            consMap x G 0 δ (h.trans h'))
        (fun _ h' ↦ absurd h' (Fin.succ_pos γ).not_ge)
        (fun _ _ h' ↦ e (Fin.succ_le_succ_iff.1 h')) δ) γ)
    (fun (β : Fin (n + 1)) (γ : Fin (n + 2)) ↦ Fin.cases (motive := fun γ ↦
        ∀ (δ : Fin (n + 2)) (h : β.succ ≤ γ) (h' : γ ≤ δ),
        (consMap x G β.succ γ h).comp (consMap x G γ δ h') ≅
          consMap x G β.succ δ (h.trans h'))
      (fun _ h ↦ absurd h (Fin.succ_pos β).not_ge)
      (fun (γ : Fin (n + 1)) (δ : Fin (n + 2)) ↦ Fin.cases (motive := fun δ ↦
          ∀ (h : β.succ ≤ γ.succ) (h' : γ.succ ≤ δ),
          (consMap x G β.succ γ.succ h).comp (consMap x G γ.succ δ h') ≅
            consMap x G β.succ δ (h.trans h'))
        (fun _ h' ↦ absurd h' (Fin.succ_pos γ).not_ge)
        (fun _ h h' ↦ x.compIso (Fin.succ_le_succ_iff.1 h) (Fin.succ_le_succ_iff.1 h')) δ) γ)
    β γ δ

/-- The coherence asked of the edges from a new first vertex. -/
structure IsExtension : Prop where
  /-- The comparisons are unital. -/
  comp_id : ∀ (β : Fin (n + 1)) (S : Fin m → Bool) {i j : P} (h : i ≤ j)
    (X : ((W 0).collage S).Cell i j h),
    LevelHom.Icon.cellApp (x.idIso β).hom S h ((((G β).hom S).app i j h).obj X) ≫
        LevelHom.Icon.cellApp (e (le_refl β)).hom S h X =
      𝟙 ((((G β).hom S).app i j h).obj X)
  /-- The comparisons are associative. -/
  assoc : ∀ {β γ δ : Fin (n + 1)} (h : β ≤ γ) (h' : γ ≤ δ) (S : Fin m → Bool) {i j : P}
    (hij : i ≤ j) (X : ((W 0).collage S).Cell i j hij),
    (((x.map h').hom S).app i j hij).map (LevelHom.Icon.cellApp (e h).hom S hij X) ≫
        LevelHom.Icon.cellApp (e h').hom S hij X =
      LevelHom.Icon.cellApp (x.compIso h h').hom S hij ((((G β).hom S).app i j hij).obj X) ≫
        LevelHom.Icon.cellApp (e (h.trans h')).hom S hij X

variable {x G}

/-- A string extended by edges from a new first vertex. -/
def cons (he : IsExtension x G e) : LevelString W where
  map {β γ} h := consMap x G β γ h
  idIso := Fin.cases (motive := fun β ↦ LevelHom.id (W β) ≅ consMap x G β β (le_refl β))
    (Iso.refl _) (fun β ↦ x.idIso β)
  compIso {β γ δ} h h' := consCompIso x G e β γ δ h h'
  assoc {β γ δ ε} h h' h'' S i j hij X := by
    induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero =>
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).trans (Category.comp_id _).symm
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ =>
          induction ε using Fin.cases with
          | zero => exact absurd h'' (Fin.succ_pos δ).not_ge
          | succ ε =>
            exact he.assoc (Fin.succ_le_succ_iff.1 h') (Fin.succ_le_succ_iff.1 h'') S hij X
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ =>
          induction ε using Fin.cases with
          | zero => exact absurd h'' (Fin.succ_pos δ).not_ge
          | succ ε =>
            exact x.assoc (Fin.succ_le_succ_iff.1 h) (Fin.succ_le_succ_iff.1 h')
              (Fin.succ_le_succ_iff.1 h'') S hij X
  id_comp {β γ} h S i j hij X := by
    induction β using Fin.cases with
    | zero =>
      refine (congrArg (_ ≫ ·) ?_).trans
        ((Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _))
      rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact x.id_comp (Fin.succ_le_succ_iff.1 h) S hij X
  comp_id {β γ} h S i j hij X := by
    induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => exact Category.comp_id _
      | succ γ => exact he.comp_id γ S hij X
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact x.comp_id (Fin.succ_le_succ_iff.1 h) S hij X

/-- Forgetting the first vertex of an extended string. -/
theorem cons_pullback_succ (he : IsExtension x G e) :
    HEq ((cons e he).pullback (ColourMap.id m) OrderHom.id (Fin.succOrderEmb (n + 1)).toOrderHom)
      x :=
  x.heq_pullback_self

/-- Extended strings with equal vertices, tails, edges and comparisons are equal. -/
theorem cons_heq {W' : Fin (n + 2) → LevelData k m P} (eW : ∀ β, W β = W' β)
    {x' : LevelString fun β : Fin (n + 1) ↦ W' β.succ} (hx : HEq x x')
    {G' : ∀ β : Fin (n + 1), LevelHom (W' 0) (W' β.succ)} (hG : ∀ β, HEq (G β) (G' β))
    {e' : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he : IsExtension x G e} {he' : IsExtension x' G' e'}
    (w : ∀ β γ (h : β ≤ γ), HEq (e h) (e' h)) : HEq (cons e he) (cons e' he') := by
  obtain rfl : W = W' := funext eW
  obtain rfl := eq_of_heq hx
  obtain rfl : G = G' := funext fun β ↦ eq_of_heq (hG β)
  obtain rfl : @e = @e' := funext fun β ↦ funext fun γ ↦ funext fun h ↦ eq_of_heq (w β γ h)
  rfl

/-- A map of indices that keeps the first one and is given on the others. -/
def succMap {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1)) : Fin (n' + 2) →o Fin (n + 2) where
  toFun := Fin.cases 0 fun β ↦ (g β).succ
  monotone' := Fin.cases (fun _ _ ↦ Fin.zero_le _) fun β ↦
    Fin.cases (fun h ↦ absurd h (Fin.succ_pos β).not_ge)
      fun _ h ↦ Fin.succ_le_succ_iff.2 (g.monotone (Fin.succ_le_succ_iff.1 h))

variable {e} in
/-- Restrictions of extended strings that keep the first vertex are extended strings. -/
theorem cons_pullback_succMap {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1)) (he : IsExtension x G e)
    (φ : ColourMap m' m) (f : Q →o P)
    {W' : Fin (n' + 2) → LevelData k m' Q} (eW : ∀ β, (W (succMap g β)).pullback φ f = W' β)
    {x' : LevelString fun β : Fin (n' + 1) ↦ W' β.succ}
    {G' : ∀ β : Fin (n' + 1), LevelHom (W' 0) (W' β.succ)}
    {e' : ∀ {β γ : Fin (n' + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he' : IsExtension x' G' e'} (hx : HEq (x.pullback φ f g) x')
    (hG : ∀ β, HEq ((G (g β)).pullback φ f) (G' β))
    (w : ∀ β γ (h : β ≤ γ), HEq ((LevelHom.pullbackFunctor φ f).mapIso (e (g.monotone h))) (e' h)) :
    HEq ((cons e he).pullback φ f (succMap g)) (cons e' he') := by
  obtain rfl : (fun β ↦ (W (succMap g β)).pullback φ f) = W' := funext eW
  obtain rfl : x.pullback φ f g = x' := eq_of_heq hx
  obtain rfl : (fun β ↦ (G (g β)).pullback φ f) = G' := funext fun β ↦ eq_of_heq (hG β)
  refine heq_of_components (fun _ ↦ rfl) (fun β γ h ↦ ?_) (fun β ↦ ?_) fun β γ δ h h' ↦ ?_
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => exact heq_of_eq (LevelHom.id_pullback (W 0) φ f)
      | succ γ => exact HEq.rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact HEq.rfl
  · induction β using Fin.cases with
    | zero =>
      exact LevelHom.iso_heq_of_app rfl rfl HEq.rfl (heq_of_eq (LevelHom.id_pullback (W 0) φ f))
        fun _ ↦ HEq.rfl
    | succ β => exact HEq.rfl
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero =>
        induction δ using Fin.cases with
        | zero =>
          exact LevelHom.iso_heq_of_app rfl rfl (heq_of_eq (congrArg₂ LevelHom.comp
              (LevelHom.id_pullback (W 0) φ f) (LevelHom.id_pullback (W 0) φ f)))
            (heq_of_eq (LevelHom.id_pullback (W 0) φ f)) fun _ ↦ HEq.rfl
        | succ δ =>
          exact LevelHom.iso_heq_of_app rfl rfl (heq_of_eq (congrArg (LevelHom.comp · _)
              (LevelHom.id_pullback (W 0) φ f))) HEq.rfl fun _ ↦ HEq.rfl
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => exact w γ δ (Fin.succ_le_succ_iff.1 h')
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => exact HEq.rfl

variable {e} in
/-- A face keeping the first vertex of an extended string is the extended string of the faces. -/
theorem cons_pullback_succMap_heq {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1))
    (he : IsExtension x G e) {W' : Fin (n' + 2) → LevelData k m P}
    (eW : ∀ β, W (succMap g β) = W' β) {x' : LevelString fun β : Fin (n' + 1) ↦ W' β.succ}
    {G' : ∀ β : Fin (n' + 1), LevelHom (W' 0) (W' β.succ)}
    {e' : ∀ {β γ : Fin (n' + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he' : IsExtension x' G' e'}
    (hx : HEq (x.pullback (ColourMap.id m) OrderHom.id g) x')
    (hG : ∀ β, HEq (G (g β)) (G' β))
    (w : ∀ β γ (h : β ≤ γ), HEq (e (g.monotone h)) (e' h)) :
    HEq ((cons e he).pullback (ColourMap.id m) OrderHom.id (succMap g)) (cons e' he') :=
  cons_pullback_succMap g he (ColourMap.id m) OrderHom.id
    (fun β ↦ (LevelData.pullback_self _).trans (eW β)) hx
    (fun β ↦ (LevelHom.heq_pullback_self _).trans (hG β))
    fun β γ h ↦ (LevelHom.mapIso_pullback_self _).trans (w β γ h)

variable {e} in
/-- An extended string restricts to the extended string of the restricted data. -/
theorem cons_pullback_eq (he : IsExtension x G e) (φ : ColourMap m' m) (f : Q →o P)
    {W' : Fin (n + 2) → LevelData k m' Q} (eW : ∀ β, (W β).pullback φ f = W' β)
    {x' : LevelString fun β : Fin (n + 1) ↦ W' β.succ}
    {G' : ∀ β : Fin (n + 1), LevelHom (W' 0) (W' β.succ)}
    {e' : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he' : IsExtension x' G' e'} (hx : HEq (x.pullback φ f OrderHom.id) x')
    (hG : ∀ β, HEq ((G β).pullback φ f) (G' β))
    (w : ∀ β γ (h : β ≤ γ), HEq ((LevelHom.pullbackFunctor φ f).mapIso (e h)) (e' h)) :
    HEq ((cons e he).pullback φ f OrderHom.id) (cons e' he') := by
  have hg : (OrderHom.id : Fin (n + 2) →o Fin (n + 2)) =
      succMap (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) :=
    OrderHom.ext _ _ (funext (Fin.cases rfl fun _ ↦ rfl))
  exact (congr_arg_heq (fun g : Fin (n + 2) →o Fin (n + 2) ↦ (cons e he).pullback φ f g) hg).trans
    (cons_pullback_succMap OrderHom.id he φ f
      (Fin.cases (eW 0) fun β ↦ eW β.succ) hx hG fun β γ h ↦ w β γ h)

variable {e} {y : LevelString fun β : Fin (n + 1) ↦ W β.succ}
  {G' : ∀ β : Fin (n + 1), LevelHom (W 0) (W β.succ)}
  {e' : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G' β).comp (y.map h) ≅ G' γ}

/-- Morphisms of extended strings from compatible icons on the new edges. -/
def consHom {he : IsExtension x G e} {he' : IsExtension y G' e'} (η : x ⟶ y)
    (θ : ∀ β, G β ⟶ G' β)
    (w : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ),
      (e h).hom ≫ θ γ = LevelHom.hcomp (θ β) (η.app h) ≫ (e' h).hom)
    (hθ : ∀ β, LevelHom.IsIsoDiag (θ β)) : cons e he ⟶ cons e' he' where
  app {β γ} := Fin.cases
    (motive := fun β ↦ ∀ γ (h : β ≤ γ), consMap x G β γ h ⟶ consMap y G' β γ h)
    (fun γ ↦ Fin.cases (motive := fun γ ↦ ∀ h : 0 ≤ γ, consMap x G 0 γ h ⟶ consMap y G' 0 γ h)
      (fun _ ↦ 𝟙 _) (fun γ _ ↦ θ γ) γ)
    (fun (β : Fin (n + 1)) (γ : Fin (n + 2)) ↦ Fin.cases (motive := fun γ ↦ ∀ h : β.succ ≤ γ,
        consMap x G β.succ γ h ⟶ consMap y G' β.succ γ h)
      (fun h ↦ absurd h (Fin.succ_pos β).not_ge)
      (fun _ h ↦ η.app (Fin.succ_le_succ_iff.1 h)) γ)
    β γ
  isIso_diag {β γ} h := by
    induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => exact LevelHom.isIsoDiag_id _
      | succ γ => exact hθ γ
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact η.isIso_diag (Fin.succ_le_succ_iff.1 h)
  idIso_comm β := by
    induction β using Fin.cases with
    | zero => exact Category.comp_id _
    | succ β => exact η.idIso_comm β
  compIso_comm {β γ δ} h h' := by
    induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero =>
        refine LevelHom.hom_ext_cell fun S i j hij X ↦ ?_
        refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)
        exact (Category.comp_id _).symm
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => exact w (Fin.succ_le_succ_iff.1 h')
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => exact η.compIso_comm (Fin.succ_le_succ_iff.1 h) (Fin.succ_le_succ_iff.1 h')

end Cons

/-- A constant string is a constant string extended by identities. -/
theorem const_eq_cons {n : ℕ} (L : LevelData k m P) :
    const (R := Fin (n + 2)) L =
      cons (W := fun _ ↦ L) (x := const L) (G := fun _ ↦ LevelHom.id L)
        (fun {_ _} _ ↦ LevelHom.idCompIso (LevelHom.id L))
        ⟨fun _ _ _ _ _ _ ↦ Category.comp_id _, fun _ _ _ _ _ _ _ ↦ rfl⟩ := by
  refine eq_of_heq_components (fun β γ h ↦ ?_) (fun β ↦ ?_) fun β γ δ h h' ↦ ?_
  · induction β using Fin.cases with
    | zero => induction γ using Fin.cases <;> rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => rfl
  · induction β using Fin.cases <;> rfl
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => induction δ using Fin.cases <;> rfl
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => rfl

end LevelString

end BraidedDualizability.TensModel

end
