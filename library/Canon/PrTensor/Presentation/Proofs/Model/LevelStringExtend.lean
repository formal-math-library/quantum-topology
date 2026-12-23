import Canon.PrTensor.Presentation.Proofs.Model.LevelStringOps
import Mathlib.Order.WithBot

/-!
# Adding a last vertex to a string

An edge out of the last vertex extends a string. A morphism between strings with one more vertex
amounts to one between the fronts together with an icon at the last edge, each with invertible
components at diagonal cells.

## Main definitions

* `BraidedDualizability.TensModel.LevelString.extend`: a string with one vertex added at the end.
* `BraidedDualizability.TensModel.LevelString.combine`: a morphism of such strings from its front
  and its last edge.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {R : Type} [Preorder R]

namespace LevelHom

variable {L₁ L₂ L₃ L₄ : LevelData k m P}

/-- The associativity icon is natural. -/
theorem assocIso_naturality {F F' : LevelHom L₁ L₂} {G G' : LevelHom L₂ L₃}
    {H H' : LevelHom L₃ L₄} (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') :
    hcomp (hcomp a b) c ≫ (assocIso F' G' H').hom =
      (assocIso F G H).hom ≫ hcomp a (hcomp b c) :=
  hom_ext_cell fun S i j h X ↦ by
    change (_ ≫ ((H'.hom S).app i j h).map (_ ≫ ((G'.hom S).app i j h).map _)) ≫ 𝟙 _ =
      𝟙 _ ≫ (_ ≫ ((H'.hom S).app i j h).map _) ≫
        ((H'.hom S).app i j h).map (((G'.hom S).app i j h).map _)
    erw [Category.comp_id, Category.id_comp, Functor.map_comp, Category.assoc]
    rfl

/-- The left unit icon is natural. -/
theorem idCompIso_naturality {F F' : LevelHom L₁ L₂} (a : F ⟶ F') :
    hcomp (𝟙 (LevelHom.id L₁)) a ≫ (idCompIso F').hom = (idCompIso F).hom ≫ a :=
  hom_ext_cell fun S i j h X ↦ by
    change (_ ≫ ((F'.hom S).app i j h).map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp]
    rfl

/-- The right unit icon is natural. -/
theorem compIdIso_naturality {F F' : LevelHom L₁ L₂} (a : F ⟶ F') :
    hcomp a (𝟙 (LevelHom.id L₂)) ≫ (compIdIso F').hom = (compIdIso F).hom ≫ a :=
  hom_ext_cell fun S i j h X ↦ by
    change (𝟙 _ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]

end LevelHom

namespace LevelString

variable {V : R → LevelData k m P} (x : LevelString V)

/-- Associativity of a string, in icons. -/
theorem assoc_icon {β γ δ ε : R} (h : β ≤ γ) (h' : γ ≤ δ) (h'' : δ ≤ ε) :
    LevelHom.hcomp (x.compIso h h').hom (𝟙 (x.map h'')) ≫ (x.compIso (h.trans h') h'').hom =
      (LevelHom.assocIso (x.map h) (x.map h') (x.map h'')).hom ≫
        LevelHom.hcomp (𝟙 (x.map h)) (x.compIso h' h'').hom ≫ (x.compIso h (h'.trans h'')).hom :=
  LevelHom.hom_ext_cell fun S i j e X ↦ by
    have A := x.assoc h h' h'' S e X
    change (𝟙 _ ≫ ((x.map h'').hom S |>.app i j e).map _) ≫ _ =
      𝟙 _ ≫ (_ ≫ ((x.map (h'.trans h'')).hom S |>.app i j e).map (𝟙 _)) ≫ _
    erw [Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    exact A

/-- The left unit of a string, in icons. -/
theorem id_comp_icon {β γ : R} (h : β ≤ γ) :
    LevelHom.hcomp (x.idIso β).hom (𝟙 (x.map h)) ≫ (x.compIso (le_refl β) h).hom =
      (LevelHom.idCompIso (x.map h)).hom :=
  LevelHom.hom_ext_cell fun S i j e X ↦ by
    change (𝟙 _ ≫ ((x.map h).hom S |>.app i j e).map _) ≫ _ = 𝟙 _
    erw [Category.id_comp]
    exact x.id_comp h S e X

/-- The right unit of a string, in icons. -/
theorem comp_id_icon {β γ : R} (h : β ≤ γ) :
    LevelHom.hcomp (𝟙 (x.map h)) (x.idIso γ).hom ≫ (x.compIso h (le_refl γ)).hom =
      (LevelHom.compIdIso (x.map h)).hom :=
  LevelHom.hom_ext_cell fun S i j e X ↦ by
    change (_ ≫ ((x.map (le_refl γ)).hom S |>.app i j e).map (𝟙 _)) ≫ _ = 𝟙 _
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact x.comp_id h S e X

variable {x} {y : LevelString V}

/-- Families of icons are compatible with composites after an edge from a point to itself. -/
theorem comm_refl_right {β γ : R} (h : β ≤ γ) (a : x.map h ⟶ y.map h) :
    (x.compIso h (le_refl γ)).hom ≫ a =
      LevelHom.hcomp a ((x.idIso γ).inv ≫ (y.idIso γ).hom) ≫ (y.compIso h (le_refl γ)).hom := by
  rw [← cancel_epi (LevelHom.hcompIso (Iso.refl (x.map h)) (x.idIso γ)).hom,
    LevelHom.hcompIso_hom, Iso.refl_hom, ← Category.assoc, x.comp_id_icon h,
    ← Category.assoc (LevelHom.hcomp _ _), LevelHom.hcomp_comp, Category.id_comp,
    Iso.hom_inv_id_assoc, ← LevelHom.compIdIso_naturality a, ← y.comp_id_icon h,
    ← Category.assoc, LevelHom.hcomp_comp, Category.comp_id, Category.id_comp]

/-- Families of icons are compatible with composites before an edge from a point to itself. -/
theorem comm_refl_left {β γ : R} (h : β ≤ γ) (a : x.map h ⟶ y.map h) :
    (x.compIso (le_refl β) h).hom ≫ a =
      LevelHom.hcomp ((x.idIso β).inv ≫ (y.idIso β).hom) a ≫ (y.compIso (le_refl β) h).hom := by
  rw [← cancel_epi (LevelHom.hcompIso (x.idIso β) (Iso.refl (x.map h))).hom,
    LevelHom.hcompIso_hom, Iso.refl_hom, ← Category.assoc, x.id_comp_icon h,
    ← Category.assoc (LevelHom.hcomp _ _), LevelHom.hcomp_comp, Category.id_comp,
    Iso.hom_inv_id_assoc, ← LevelHom.idCompIso_naturality a, ← y.id_comp_icon h,
    ← Category.assoc, LevelHom.hcomp_comp, Category.comp_id, Category.id_comp]

/-- Compatibility with three composites of a triple of edges gives that with the fourth. -/
theorem comm_step {β γ δ ε : R} {h : β ≤ γ} {h' : γ ≤ δ} {h'' : δ ≤ ε}
    {a : x.map h ⟶ y.map h} {b : x.map h' ⟶ y.map h'} {ab : x.map (h.trans h') ⟶ y.map (h.trans h')}
    {c : x.map h'' ⟶ y.map h''} {bc : x.map (h'.trans h'') ⟶ y.map (h'.trans h'')}
    {abc : x.map ((h.trans h').trans h'') ⟶ y.map ((h.trans h').trans h'')}
    (e₁ : (x.compIso h h').hom ≫ ab = LevelHom.hcomp a b ≫ (y.compIso h h').hom)
    (e₂ : (x.compIso (h.trans h') h'').hom ≫ abc =
      LevelHom.hcomp ab c ≫ (y.compIso (h.trans h') h'').hom)
    (e₃ : (x.compIso h' h'').hom ≫ bc = LevelHom.hcomp b c ≫ (y.compIso h' h'').hom) :
    (x.compIso h (h'.trans h'')).hom ≫ abc =
      LevelHom.hcomp a bc ≫ (y.compIso h (h'.trans h'')).hom := by
  rw [← cancel_epi ((LevelHom.assocIso (x.map h) (x.map h') (x.map h'')).hom ≫
    (LevelHom.hcompIso (Iso.refl (x.map h)) (x.compIso h' h'')).hom), LevelHom.hcompIso_hom,
    Iso.refl_hom, Category.assoc, Category.assoc]
  have A := x.assoc_icon h h' h''
  calc _ = LevelHom.hcomp (x.compIso h h').hom (𝟙 (x.map h'')) ≫
        (x.compIso (h.trans h') h'').hom ≫ abc := by
        rw [reassoc_of% A]
    _ = LevelHom.hcomp (LevelHom.hcomp a b) c ≫ LevelHom.hcomp (y.compIso h h').hom (𝟙 _) ≫
        (y.compIso (h.trans h') h'').hom := by
      rw [e₂, ← Category.assoc, LevelHom.hcomp_comp, Category.id_comp, e₁, ← Category.assoc,
        LevelHom.hcomp_comp, Category.comp_id]
    _ = _ := by
      rw [y.assoc_icon h h' h'', ← Category.assoc, LevelHom.assocIso_naturality, Category.assoc]
      congr 1
      rw [← Category.assoc, LevelHom.hcomp_comp, Category.comp_id, ← e₃, ← Category.assoc,
        LevelHom.hcomp_comp, Category.id_comp]

section Extend

variable {W : WithTop R → LevelData k m P} (s : LevelString fun r : R ↦ W r) {t : R}
  (ht : ∀ r, r ≤ t) (F : LevelHom (W t) (W ⊤))

/-- The edges of an extended string. -/
def extendMap : ∀ {β γ : WithTop R}, β ≤ γ → LevelHom (W β) (W γ)
  | .some _, .some _, h => s.map (WithTop.coe_le_coe.1 h)
  | .some β, .none, _ => (s.map (ht β)).comp F
  | .none, .some γ, h => absurd h (WithTop.not_top_le_coe γ)
  | .none, .none, _ => LevelHom.id _

/-- The identity comparisons of an extended string. -/
def extendIdIso : ∀ β : WithTop R, LevelHom.id (W β) ≅ extendMap s ht F (le_refl β)
  | .some β => s.idIso β
  | .none => Iso.refl _

/-- The composition comparisons of an extended string. -/
def extendCompIso : ∀ {β γ δ : WithTop R} (h : β ≤ γ) (h' : γ ≤ δ),
    (extendMap s ht F h).comp (extendMap s ht F h') ≅ extendMap s ht F (h.trans h')
  | .some _, .some _, .some _, h, h' =>
    s.compIso (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
  | .some _, .some γ, .none, h, _ =>
    (LevelHom.assocIso _ _ _).symm ≪≫
      LevelHom.hcompIso (s.compIso (WithTop.coe_le_coe.1 h) (ht γ)) (Iso.refl F)
  | .some _, .none, .none, _, _ => LevelHom.compIdIso _
  | .none, .none, .none, _, _ => LevelHom.compIdIso _
  | .none, .some γ, _, h, _ => absurd h (WithTop.not_top_le_coe γ)
  | _, .none, .some δ, _, h' => absurd h' (WithTop.not_top_le_coe δ)

/-- A string extended by an edge out of its last vertex. -/
def extend : LevelString W where
  map := extendMap s ht F
  idIso := extendIdIso s ht F
  compIso := extendCompIso s ht F
  assoc {β γ δ ε} h h' h'' S {i j} e X :=
    match β, γ, δ, ε, h, h', h'' with
    | .some _, .some _, .some _, .some _, h, h', h'' =>
      s.assoc (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') (WithTop.coe_le_coe.1 h'') S e X
    | .some _, .some γ, .some δ, .none, h, h', _ => by
      have A := congrArg ((F.hom S).app i j e).map
        (s.assoc (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') (ht δ) S e X)
      replace A := (Functor.map_comp _ _ _).symm.trans (A.trans (Functor.map_comp _ _ _))
      change ((F.hom S).app i j e).map (((s.map (ht δ)).hom S |>.app i j e).map _) ≫
          𝟙 _ ≫ 𝟙 _ ≫ ((F.hom S).app i j e).map _ =
        (𝟙 _ ≫ 𝟙 _ ≫ ((F.hom S).app i j e).map _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ ((F.hom S).app i j e).map _
      simp only [Category.id_comp]
      exact A
    | .some _, .some γ, .none, .none, h, _, _ => by
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      erw [Category.comp_id, Category.id_comp]
      rfl
    | .some _, .none, .none, .none, _, _, _ => rfl
    | .none, .none, .none, .none, _, _, _ => rfl
    | .none, .some γ, _, _, h, _, _ => absurd h (WithTop.not_top_le_coe γ)
    | _, .none, .some δ, _, _, h', _ => absurd h' (WithTop.not_top_le_coe δ)
    | _, _, .none, .some ε, _, _, h'' => absurd h'' (WithTop.not_top_le_coe ε)
  id_comp {β γ} h S {i j} e X :=
    match β, γ, h with
    | .some _, .some _, h => s.id_comp (WithTop.coe_le_coe.1 h) S e X
    | .some β, .none, _ => by
      have A := congrArg ((F.hom S).app i j e).map (s.id_comp (ht β) S e X)
      replace A := (Functor.map_comp _ _ _).symm.trans (A.trans (CategoryTheory.Functor.map_id _ _))
      change ((F.hom S).app i j e).map (((s.map (ht β)).hom S |>.app i j e).map _) ≫
        𝟙 _ ≫ 𝟙 _ ≫ ((F.hom S).app i j e).map _ = 𝟙 _
      simp only [Category.id_comp]
      exact A
    | .none, .none, _ => Category.comp_id _
    | .none, .some γ, h => absurd h (WithTop.not_top_le_coe γ)
  comp_id {β γ} h S {i j} e X :=
    match β, γ, h with
    | .some _, .some _, h => s.comp_id (WithTop.coe_le_coe.1 h) S e X
    | .some _, .none, _ => Category.comp_id _
    | .none, .none, _ => Category.comp_id _
    | .none, .some γ, h => absurd h (WithTop.not_top_le_coe γ)

end Extend

section Combine

variable {n : ℕ} {V' : Fin (n + 2) → LevelData k m P} {x' y' : LevelString V'}

/-- The embedding of the front of a string. -/
def frontHom (n : ℕ) : Fin (n + 1) →o Fin (n + 2) :=
  ⟨Fin.castSucc, fun _ _ h ↦ h⟩

variable (a : ∀ {i j : Fin (n + 1)} (h : i ≤ j),
    x'.map (Fin.castSucc_le_castSucc_iff.2 h) ⟶ y'.map (Fin.castSucc_le_castSucc_iff.2 h))
  (v : x'.map (Fin.le_last (Fin.last n).castSucc) ⟶ y'.map (Fin.le_last (Fin.last n).castSucc))

/-- The icons of a combined morphism of strings. -/
def combineApp : ∀ (β γ : Fin (n + 2)) (h : β ≤ γ), x'.map h ⟶ y'.map h := fun β γ ↦
  Fin.lastCases (motive := fun γ ↦ ∀ β : Fin (n + 2), ∀ h : β ≤ γ, x'.map h ⟶ y'.map h)
    (fun β ↦ Fin.lastCases (motive := fun β ↦ ∀ h : β ≤ Fin.last (n + 1), x'.map h ⟶ y'.map h)
      (fun _ ↦ (x'.idIso _).inv ≫ (y'.idIso _).hom)
      (fun i _ ↦
        (x'.compIso (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)) (Fin.le_last _)).inv ≫
          LevelHom.hcomp (a (Fin.le_last i)) v ≫
            (y'.compIso (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)) (Fin.le_last _)).hom) β)
    (fun j β ↦ Fin.lastCases (motive := fun β ↦ ∀ h : β ≤ j.castSucc, x'.map h ⟶ y'.map h)
      (fun h ↦ absurd h (not_le.2 (Fin.castSucc_lt_last j)))
      (fun _ h ↦ a (Fin.castSucc_le_castSucc_iff.1 h)) β) γ β

/-- The combined icon on two front vertices is the given one. -/
theorem combineApp_castSucc_castSucc {i j : Fin (n + 1)} (h : i.castSucc ≤ j.castSucc) :
    combineApp a v i.castSucc j.castSucc h = a (Fin.castSucc_le_castSucc_iff.1 h) := by
  simp [combineApp]

/-- The combined icon from a front vertex to the last one. -/
theorem combineApp_last {i : Fin (n + 1)} (h : i.castSucc ≤ Fin.last (n + 1)) :
    combineApp a v i.castSucc (Fin.last (n + 1)) h =
      (x'.compIso (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)) (Fin.le_last _)).inv ≫
        LevelHom.hcomp (a (Fin.le_last i)) v ≫
          (y'.compIso (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)) (Fin.le_last _)).hom := by
  simp [combineApp]

/-- The combined icon at the last vertex. -/
theorem combineApp_last_last (h : Fin.last (n + 1) ≤ Fin.last (n + 1)) :
    combineApp a v (Fin.last (n + 1)) (Fin.last (n + 1)) h =
      (x'.idIso _).inv ≫ (y'.idIso _).hom := by
  simp [combineApp]

/-- The combined icons have invertible components at diagonal cells. -/
theorem isIsoDiag_combineApp (hA : ∀ {i j : Fin (n + 1)} (h : i ≤ j), LevelHom.IsIsoDiag (a h))
    (hv : LevelHom.IsIsoDiag v) (β γ : Fin (n + 2)) (h : β ≤ γ) :
    LevelHom.IsIsoDiag (combineApp a v β γ h) := by
  induction γ using Fin.lastCases with
  | cast j =>
    induction β using Fin.lastCases with
    | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
    | cast i =>
      rw [combineApp_castSucc_castSucc]
      exact hA _
  | last =>
    induction β using Fin.lastCases with
    | last =>
      rw [combineApp_last_last]
      exact LevelHom.isIsoDiag_of_isIso _
    | cast i =>
      rw [combineApp_last]
      exact (LevelHom.isIsoDiag_of_isIso _).comp
        (((hA _).hcomp hv).comp (LevelHom.isIsoDiag_of_isIso _))

/-- A morphism of strings from one of their fronts and one of their last edges. -/
def combine (hA : ∀ {i j : Fin (n + 1)} (h : i ≤ j), LevelHom.IsIsoDiag (a h))
    (hv : LevelHom.IsIsoDiag v) (ha : ∀ i : Fin (n + 1),
      (x'.idIso i.castSucc).hom ≫ a (le_refl i) = (y'.idIso i.castSucc).hom)
    (ha' : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l),
      (x'.compIso (Fin.castSucc_le_castSucc_iff.2 h) (Fin.castSucc_le_castSucc_iff.2 h')).hom ≫
          a (h.trans h') = LevelHom.hcomp (a h) (a h') ≫
        (y'.compIso (Fin.castSucc_le_castSucc_iff.2 h) (Fin.castSucc_le_castSucc_iff.2 h')).hom) :
    x' ⟶ y' where
  app {β γ} h := combineApp a v β γ h
  isIso_diag {β γ} h := isIsoDiag_combineApp a v hA hv β γ h
  idIso_comm β := by
    induction β using Fin.lastCases with
    | last => rw [combineApp_last_last, Iso.hom_inv_id_assoc]
    | cast i =>
      rw [combineApp_castSucc_castSucc]
      exact ha i
  compIso_comm {β γ δ} h h' := by
    induction δ using Fin.lastCases with
    | cast l =>
      induction γ using Fin.lastCases with
      | last => exact absurd h' (not_le.2 (Fin.castSucc_lt_last l))
      | cast j =>
        induction β using Fin.lastCases with
        | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
        | cast i =>
          simp only [combineApp_castSucc_castSucc]
          exact ha' (Fin.castSucc_le_castSucc_iff.1 h) (Fin.castSucc_le_castSucc_iff.1 h')
    | last =>
      induction γ using Fin.lastCases with
      | last =>
        rw [combineApp_last_last a v h']
        exact comm_refl_right h _
      | cast j =>
        induction β using Fin.lastCases with
        | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
        | cast i =>
          refine comm_step (h' := Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))
            (h'' := Fin.le_last _) (b := a (Fin.le_last j))
            (ab := a ((Fin.castSucc_le_castSucc_iff.1 h).trans (Fin.le_last j))) (c := v)
            ?_ ?_ ?_
          · rw [combineApp_castSucc_castSucc]
            exact ha' (Fin.castSucc_le_castSucc_iff.1 h) (Fin.le_last j)
          · rw [combineApp_last, Iso.hom_inv_id_assoc]
          · rw [combineApp_last, Iso.hom_inv_id_assoc]

/-- The combined morphism at the last edge. -/
theorem combine_app_back {hA hv ha ha'} :
    (combine a v hA hv ha ha').app (Fin.le_last (Fin.last n).castSucc) = v := by
  refine (combineApp_last a v _).trans ?_
  rw [Iso.inv_comp_eq, comm_refl_left (Fin.le_last (Fin.last n).castSucc) v, ← ha (Fin.last n),
    Iso.inv_hom_id_assoc]

/-- Compatible icons on the front and one on the last edge, all with invertible diagonal
components, are those of a morphism of strings. -/
theorem exists_combine (hA : ∀ {i j : Fin (n + 1)} (h : i ≤ j), LevelHom.IsIsoDiag (a h))
    (hv : LevelHom.IsIsoDiag v)
    (ha : ∀ i : Fin (n + 1),
      (x'.idIso i.castSucc).hom ≫ a (le_refl i) = (y'.idIso i.castSucc).hom)
    (ha' : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l),
      (x'.compIso (Fin.castSucc_le_castSucc_iff.2 h) (Fin.castSucc_le_castSucc_iff.2 h')).hom ≫
          a (h.trans h') = LevelHom.hcomp (a h) (a h') ≫
        (y'.compIso (Fin.castSucc_le_castSucc_iff.2 h) (Fin.castSucc_le_castSucc_iff.2 h')).hom) :
    ∃ w : x' ⟶ y', (∀ {i j : Fin (n + 1)} (h : i ≤ j),
        w.app (Fin.castSucc_le_castSucc_iff.2 h) = a h) ∧
      w.app (Fin.le_last (Fin.last n).castSucc) = v :=
  ⟨combine a v hA hv ha ha', fun h ↦ combineApp_castSucc_castSucc a v
    (Fin.castSucc_le_castSucc_iff.2 h), combine_app_back a v⟩

/-- Morphisms of strings are known on their fronts and last edges. -/
theorem hom_ext_combine {η θ : x' ⟶ y'}
    (hu : ∀ {i j : Fin (n + 1)} (h : i ≤ j),
      η.app (Fin.castSucc_le_castSucc_iff.2 h) = θ.app (Fin.castSucc_le_castSucc_iff.2 h))
    (hv : η.app (Fin.le_last (Fin.last n).castSucc) =
      θ.app (Fin.le_last (Fin.last n).castSucc)) : η = θ :=
  hom_ext fun {β γ} h ↦ by
    induction γ using Fin.lastCases with
    | cast j =>
      induction β using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
      | cast i => exact hu (Fin.castSucc_le_castSucc_iff.1 h)
    | last =>
      induction β using Fin.lastCases with
      | last => exact (app_refl η _).trans (app_refl θ _).symm
      | cast i =>
        rw [← cancel_epi (x'.compIso (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
          (Fin.le_last (Fin.last n).castSucc)).hom, η.compIso_comm, θ.compIso_comm,
          hu (Fin.le_last i), hv]

end Combine

end LevelString

end BraidedDualizability.TensModel

end
