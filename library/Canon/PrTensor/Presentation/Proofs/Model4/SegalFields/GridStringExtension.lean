import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringOps

/-!
# Adding a first vertex to a string

A string is extended at the front by edges out of a new first vertex with coherent comparisons.
Restriction commutes with this operation, and a constant string is extended by identities.

## Main definitions

* `BraidedDualizability.BrTensModel.GridString.const`: constant strings.
* `BraidedDualizability.BrTensModel.GridString.cons`: a string extended at the front.
* `BraidedDualizability.BrTensModel.GridString.consHom`: morphisms of extended strings.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] {R R' : Type} [Preorder R] [Preorder R']

/-- Restrictions of identities are identities. -/
theorem GridHom.id_pullback (L : GridData k m P Q) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) : (GridHom.id L).pullback φ f e = GridHom.id (L.pullback φ f e) :=
  GridHom.ext_of_comparisons rfl (fun _ _ _ _ _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ _ _ _ ↦ HEq.rfl

namespace GridString

/-- The string constant at a grid, with identity edges. -/
def const (L : GridData k m P Q) : GridString fun _ : R ↦ L where
  map _ := GridHom.id L
  idIso _ := Iso.refl _
  compIso _ _ := GridHom.idCompIso _
  assoc _ _ _ _ _ _ _ _ _ _ _ := rfl
  id_comp _ _ _ _ _ _ _ _ _ := Category.comp_id _
  comp_id _ _ _ _ _ _ _ _ _ := Category.comp_id _

/-- Restrictions of constant strings are constant. -/
theorem pullback_const (L : GridData k m P Q) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (r : R' →o R) : (const L).pullback φ f e r = const (L.pullback φ f e) :=
  eq_of_heq_components (fun _ _ _ ↦ GridHom.id_pullback L φ f e)
    (fun _ ↦ (heq_of_eq ((GridHom.pullbackFunctor φ f e).mapIso_refl _)).trans
      (congr_arg_heq Iso.refl (GridHom.id_pullback L φ f e)))
    fun _ _ _ _ _ ↦ by
      refine GridHom.iso_heq rfl rfl ?_ (heq_of_eq (GridHom.id_pullback L φ f e)) ?_
      · exact heq_of_eq ((GridHom.comp_pullback _ _ φ f e).trans
          (congrArg₂ GridHom.comp (GridHom.id_pullback L φ f e) (GridHom.id_pullback L φ f e)))
      · intro S p q g i j h X X' hX
        cases eq_of_heq hX
        exact HEq.rfl

/-- A comparison of a restricted identity with a restricted morphism whose components are
identities is the left unit comparison. -/
theorem heq_idCompIso_of_cellApp {L L' : GridData k m P Q} (F : GridHom L L') (φ : ColourMap m' m)
    (f : P' →o P) (d : Q' →o Q)
    (η : ((GridHom.id L).pullback φ f d).comp (F.pullback φ f d) ≅ F.pullback φ f d)
    (hη : ∀ S {p q : Q'} (g : p ≤ q) {i j : P'} (a : i ≤ j) X,
      GridHom.Icon.cellApp η.hom S g a X = 𝟙 (((F.pullback φ f d).box S g a).obj X)) :
    HEq η (GridHom.idCompIso (F.pullback φ f d)) :=
  GridHom.iso_heq rfl rfl
    (heq_of_eq (congrArg (fun t ↦ GridHom.comp t (F.pullback φ f d)) (GridHom.id_pullback L φ f d)))
    HEq.rfl fun S _ _ g _ _ a X X' hX ↦ by
      cases eq_of_heq hX
      exact heq_of_eq (hη S g a X)

section Cons

variable {n : ℕ} {W : Fin (n + 2) → GridData k m P Q}
  (x : GridString fun β : Fin (n + 1) ↦ W β.succ) (G : ∀ β : Fin (n + 1),
      GridHom (W 0) (W β.succ))

/-- The edges of a string extended at the front. -/
def consMap : ∀ β γ : Fin (n + 2), β ≤ γ → GridHom (W β) (W γ)
  | ⟨0, _⟩, ⟨0, _⟩, _ => GridHom.id (W _)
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
      (fun δ _ h' ↦ GridHom.idCompIso (consMap x G 0 δ h'))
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
  comp_id : ∀ (β : Fin (n + 1)) (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : ((W 0).plane S).Cell i j h p q g),
    GridHom.Icon.cellApp (x.idIso β).hom S g h (((G β).box S g h).obj X) ≫
        GridHom.Icon.cellApp (e (le_refl β)).hom S g h X =
      𝟙 (((G β).box S g h).obj X)
  /-- The comparisons are associative. -/
  assoc : ∀ {β γ δ : Fin (n + 1)} (h : β ≤ γ) (h' : γ ≤ δ) (S : Fin m → Bool) {p q : Q}
    (g : p ≤ q) {i j : P}
    (hij : i ≤ j) (X : ((W 0).plane S).Cell i j hij p q g),
    ((x.map h').box S g hij).map (GridHom.Icon.cellApp (e h).hom S g hij X) ≫
        GridHom.Icon.cellApp (e h').hom S g hij X =
      GridHom.Icon.cellApp (x.compIso h h').hom S g hij (((G β).box S g hij).obj X) ≫
        GridHom.Icon.cellApp (e (h.trans h')).hom S g hij X

variable {x G}

/-- A string extended by edges from a new first vertex. -/
def cons (he : IsExtension x G e) : GridString W where
  map {β γ} h := consMap x G β γ h
  idIso := Fin.cases (motive := fun β ↦ GridHom.id (W β) ≅ consMap x G β β (le_refl β))
    (Iso.refl _) (fun β ↦ x.idIso β)
  compIso {β γ δ} h h' := consCompIso x G e β γ δ h h'
  assoc {β γ δ ε} h h' h'' S p q g i j hij X := by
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
            exact he.assoc (Fin.succ_le_succ_iff.1 h') (Fin.succ_le_succ_iff.1 h'') S g hij X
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
              (Fin.succ_le_succ_iff.1 h'') S g hij X
  id_comp {β γ} h S p q g i j hij X := by
    induction β using Fin.cases with
    | zero =>
      refine (congrArg (_ ≫ ·) ?_).trans
        ((Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _))
      rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact x.id_comp (Fin.succ_le_succ_iff.1 h) S g hij X
  comp_id {β γ} h S p q g i j hij X := by
    induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => exact Category.comp_id _
      | succ γ => exact he.comp_id γ S g hij X
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact x.comp_id (Fin.succ_le_succ_iff.1 h) S g hij X

/-- Forgetting the first vertex of an extended string. -/
theorem cons_pullback_succ (he : IsExtension x G e) :
    (vertices (Fin.succOrderEmb (n + 1)).toOrderHom).obj (cons e he) = x :=
  rfl

/-- Extended strings with equal vertices, tails, edges and comparisons are equal. -/
theorem cons_heq {W' : Fin (n + 2) → GridData k m P Q} (eW : ∀ β, W β = W' β)
    {x' : GridString fun β : Fin (n + 1) ↦ W' β.succ} (hx : HEq x x')
    {G' : ∀ β : Fin (n + 1), GridHom (W' 0) (W' β.succ)} (hG : ∀ β, HEq (G β) (G' β))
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

/-- Restriction of an extended string to some vertices keeping the first one. -/
theorem cons_vertices_succMap {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1))
    (he : IsExtension x G e) :
    (vertices (succMap g)).obj (cons e he) =
      cons (W := fun β ↦ W (succMap g β)) (x := (vertices g).obj x)
        (G := fun β ↦ G (g β)) (fun {_ _} h ↦ e (g.monotone h))
        ⟨fun β S _ _ v _ _ h ↦ he.comp_id (g β) S v h,
          fun h h' S _ _ v _ _ hij ↦ he.assoc (g.monotone h) (g.monotone h') S v hij⟩ := by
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

variable {e} in
/-- An extended string restricts to the extended string of the restricted data. -/
theorem cons_pullback_eq (he : IsExtension x G e) (φ : ColourMap m' m) (f : P' →o P) (d : Q' →o Q)
    {W' : Fin (n + 2) → GridData k m' P' Q'} (eW : ∀ β, (W β).pullback φ f d = W' β)
    {x' : GridString fun β : Fin (n + 1) ↦ W' β.succ}
    {G' : ∀ β : Fin (n + 1), GridHom (W' 0) (W' β.succ)}
    {e' : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he' : IsExtension x' G' e'} (hx : HEq (x.pullback φ f d OrderHom.id) x')
    (hG : ∀ β, HEq ((G β).pullback φ f d) (G' β))
    (w : ∀ β γ (h : β ≤ γ), HEq ((GridHom.pullbackFunctor φ f d).mapIso (e h)) (e' h)) :
    HEq ((cons e he).pullback φ f d OrderHom.id) (cons e' he') := by
  obtain rfl : (fun β ↦ (W β).pullback φ f d) = W' := funext eW
  obtain rfl : x.pullback φ f d OrderHom.id = x' := eq_of_heq hx
  obtain rfl : (fun β ↦ (G β).pullback φ f d) = G' := funext fun β ↦ eq_of_heq (hG β)
  refine ext_of_heq rfl (fun {β γ} h ↦ ?_) (fun β ↦ ?_) fun {β γ δ} h h' ↦ ?_
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero => exact heq_of_eq (GridHom.id_pullback (W 0) φ f d)
      | succ γ => exact HEq.rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ => exact HEq.rfl
  · induction β using Fin.cases with
    | zero =>
      exact GridHom.iso_heq rfl rfl HEq.rfl (heq_of_eq (GridHom.id_pullback (W 0) φ f d))
        fun _ _ _ _ _ _ _ X X' hX ↦ by cases eq_of_heq hX; exact HEq.rfl
    | succ β => exact HEq.rfl
  · induction β using Fin.cases with
    | zero =>
      induction γ using Fin.cases with
      | zero =>
        induction δ using Fin.cases with
        | zero =>
          exact (heq_idCompIso_of_cellApp (GridHom.id (W 0)) φ f d _
            fun _ _ _ _ _ _ _ _ ↦ rfl).trans
            (congr_arg_heq GridHom.idCompIso (GridHom.id_pullback (W 0) φ f d))
        | succ δ => exact heq_idCompIso_of_cellApp (G δ) φ f d _ fun _ _ _ _ _ _ _ _ ↦ rfl
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ =>
          refine (GridHom.iso_heq rfl rfl (heq_of_eq (GridHom.comp_pullback _ _ φ f d).symm)
            HEq.rfl ?_).trans (w γ δ (Fin.succ_le_succ_iff.1 h'))
          intro S p q g i j a X X' hX
          cases eq_of_heq hX
          exact HEq.rfl
    | succ β =>
      induction γ using Fin.cases with
      | zero => exact absurd h (Fin.succ_pos β).not_ge
      | succ γ =>
        induction δ using Fin.cases with
        | zero => exact absurd h' (Fin.succ_pos γ).not_ge
        | succ δ => exact HEq.rfl

variable {e} {y : GridString fun β : Fin (n + 1) ↦ W β.succ}
  {G' : ∀ β : Fin (n + 1), GridHom (W 0) (W β.succ)}
  {e' : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G' β).comp (y.map h) ≅ G' γ}

/-- Morphisms of extended strings from compatible icons on the new edges. -/
def consHom {he : IsExtension x G e} {he' : IsExtension y G' e'} (η : x ⟶ y)
    (θ : ∀ β, G β ⟶ G' β)
    (w : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ),
      (e h).hom ≫ θ γ = GridHom.hcomp (θ β) (η.app h) ≫ (e' h).hom)
    (hθ : ∀ β, GridHom.IsIsoDiag (θ β)) : cons e he ⟶ cons e' he' where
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
      | zero => exact GridHom.isIsoDiag_id _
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
        refine GridHom.hom_ext_cell fun S p q g i j hij X ↦ ?_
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
theorem const_eq_cons {n : ℕ} (L : GridData k m P Q) :
    const (R := Fin (n + 2)) L =
      cons (W := fun _ ↦ L) (x := const L) (G := fun _ ↦ GridHom.id L)
        (fun {_ _} _ ↦ GridHom.idCompIso (GridHom.id L))
        ⟨fun _ _ _ _ _ _ _ _ _ ↦ Category.comp_id _, fun _ _ _ _ _ _ _ _ _ _ ↦ rfl⟩ := by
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

end GridString

end BraidedDualizability.BrTensModel

end
