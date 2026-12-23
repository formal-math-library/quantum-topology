import Canon.PrTensor.Presentation.Proofs.Model.LevelStringExtend
import Canon.PrTensor.Presentation.Proofs.Model.StringDiagram
import Mathlib.Data.Fin.VecNotation

/-!
# Columns of the diagram of strings

In every column the points form a thin groupoid, isomorphisms at a vertex lift, and strings with
one vertex more are glued from a shorter string and an edge at its end.

## Main results

* `BraidedDualizability.TensModel.LevelCondition.isStringColumn`: the columns of the diagram of
  strings are string columns.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {C : LevelCondition k} {m : ℕ} {P R R' : Type} [Preorder P]
  [Preorder R] [Preorder R']

namespace LevelString

variable {V : R → LevelData k m P}

/-- The component of an isomorphism of strings at an edge. -/
def appIso {x y : LevelString V} (e : x ≅ y) {β γ : R} (h : β ≤ γ) : x.map h ≅ y.map h where
  hom := e.hom.app h
  inv := e.inv.app h
  hom_inv_id := congrArg (fun η : Icon x x ↦ η.app h) e.hom_inv_id
  inv_hom_id := congrArg (fun η : Icon y y ↦ η.app h) e.inv_hom_id

/-- The restriction of an icon along identities is the icon. -/
private theorem heq_pullbackFunctor_map {L L' : LevelData k m P} {A B : LevelHom L L'}
    (a : A ⟶ B) :
    HEq ((LevelHom.pullbackFunctor (ColourMap.id m) (OrderHom.id : P →o P)).map a) a :=
  LevelHom.Icon.heq_of_app L.pullback_self L'.pullback_self (LevelHom.heq_pullback_self A)
    (LevelHom.heq_pullback_self B) fun _ ↦ HEq.rfl

/-- An icon between restrictions along identities is the restriction of one. -/
private theorem exists_pullbackFunctor_map {L L' : LevelData k m P} {A B : LevelHom L L'}
    (η : A.pullback (ColourMap.id m) (OrderHom.id : P →o P) ⟶
      B.pullback (ColourMap.id m) OrderHom.id) :
    ∃ a : A ⟶ B,
      (LevelHom.pullbackFunctor (ColourMap.id m) (OrderHom.id : P →o P)).map a = η := by
  have key : ∀ {M M' : LevelData k m P} {A' B' : LevelHom M M'}, M = L → M' = L' →
      HEq A' A → HEq B' B → ∀ η : A' ⟶ B', ∃ a : A ⟶ B, HEq a η := by
    intro M M' A' B' hM hM' hA hB η
    subst hM hM'
    cases eq_of_heq hA
    cases eq_of_heq hB
    exact ⟨_, HEq.rfl⟩
  obtain ⟨a, ha⟩ := key L.pullback_self L'.pullback_self (LevelHom.heq_pullback_self A)
    (LevelHom.heq_pullback_self B) η
  exact ⟨a, eq_of_heq ((heq_pullbackFunctor_map a).trans ha)⟩

/-- Restriction along identities is faithful on icons. -/
private theorem pullbackFunctor_map_injective {L L' : LevelData k m P} {A B : LevelHom L L'}
    {a b : A ⟶ B} (e : (LevelHom.pullbackFunctor (ColourMap.id m) (OrderHom.id : P →o P)).map a =
      (LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map b) : a = b :=
  eq_of_heq (((heq_pullbackFunctor_map a).symm.trans (heq_of_eq e)).trans
    (heq_pullbackFunctor_map b))

/-- Restriction along identities keeps horizontal composites of icons. -/
private theorem pullbackFunctor_map_hcomp {L L' L'' : LevelData k m P} {A A' : LevelHom L L'}
    {B B' : LevelHom L' L''} (a : A ⟶ A') (b : B ⟶ B') :
    (LevelHom.pullbackFunctor (ColourMap.id m) (OrderHom.id : P →o P)).map
        (LevelHom.hcomp a b) =
      LevelHom.hcomp ((LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map a)
        ((LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map b) :=
  LevelHom.hom_ext_cell fun _ _ _ _ _ ↦ rfl

/-- A triangle of icons between restrictions along identities is one of icons. -/
private theorem comm_of_pullbackFunctor_map {L L' : LevelData k m P} {A B B' : LevelHom L L'}
    (s : A ≅ B) (t : A ≅ B') {a : B ⟶ B'} {η : B.pullback (ColourMap.id m) (OrderHom.id : P →o P) ⟶
      B'.pullback (ColourMap.id m) OrderHom.id}
    (ha : (LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map a = η)
    (h : ((LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).mapIso s).hom ≫ η =
      ((LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).mapIso t).hom) :
    s.hom ≫ a = t.hom := by
  subst ha
  exact pullbackFunctor_map_injective ((Functor.map_comp _ _ _).trans h)

/-- A square of icons between restrictions along identities is one of icons. -/
private theorem hcomp_comm_of_pullbackFunctor_map {L L' L'' : LevelData k m P}
    {A A' : LevelHom L L'} {B B' : LevelHom L' L''} {D D' : LevelHom L L''} (s : A.comp B ≅ D)
    (t : A'.comp B' ≅ D') {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    {η : A.pullback (ColourMap.id m) (OrderHom.id : P →o P) ⟶
      A'.pullback (ColourMap.id m) OrderHom.id}
    {θ : B.pullback (ColourMap.id m) (OrderHom.id : P →o P) ⟶
      B'.pullback (ColourMap.id m) OrderHom.id}
    {ζ : D.pullback (ColourMap.id m) (OrderHom.id : P →o P) ⟶
      D'.pullback (ColourMap.id m) OrderHom.id}
    (ha : (LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map a = η)
    (hb : (LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map b = θ)
    (hc : (LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map c = ζ)
    (h : ((LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).mapIso s).hom ≫ ζ =
      LevelHom.hcomp η θ ≫
        ((LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).mapIso t).hom) :
    s.hom ≫ c = LevelHom.hcomp a b ≫ t.hom := by
  subst ha hb hc
  refine pullbackFunctor_map_injective (((Functor.map_comp _ _ _).trans h).trans ?_)
  rw [Functor.map_comp, pullbackFunctor_map_hcomp]
  rfl

/-- An icon has invertible diagonal components when its restriction along identities has. -/
private theorem isIsoDiag_of_pullbackFunctor_map {L L' : LevelData k m P} {A B : LevelHom L L'}
    {a : A ⟶ B} {η : A.pullback (ColourMap.id m) (OrderHom.id : P →o P) ⟶
      B.pullback (ColourMap.id m) OrderHom.id}
    (ha : (LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map a = η)
    (h : LevelHom.IsIsoDiag η) : LevelHom.IsIsoDiag a := by
  subst ha
  exact fun S i X ↦ h S i X

/-- Any two strings over one point with the same vertices are isomorphic. -/
theorem nonempty_iso_of_subsingleton [Subsingleton R] (x y : LevelString V) : Nonempty (x ≅ y) := by
  have a : ∀ {β γ : R} (h : β ≤ γ), ∃ a : x.map h ⟶ y.map h,
      β = γ → HEq a ((x.idIso β).inv ≫ (y.idIso β).hom) := by
    intro β γ h
    obtain rfl := Subsingleton.elim β γ
    exact ⟨(x.idIso β).inv ≫ (y.idIso β).hom, fun _ ↦ HEq.rfl⟩
  choose a ha using @a
  have ha' (β : R) : a (le_refl β) = (x.idIso β).inv ≫ (y.idIso β).hom :=
    eq_of_heq (ha (le_refl β) rfl)
  let η : x ⟶ y :=
    { app := fun h ↦ a h
      isIso_diag := fun {β γ} h ↦ by
        obtain rfl := Subsingleton.elim β γ
        rw [ha']
        exact LevelHom.isIsoDiag_of_isIso _
      idIso_comm := fun β ↦ by rw [ha', Iso.hom_inv_id_assoc]
      compIso_comm := fun {β γ δ} h h' ↦ by
        obtain rfl := Subsingleton.elim β γ
        obtain rfl := Subsingleton.elim β δ
        rw [ha']
        exact comm_refl_right _ _ }
  exact ⟨@asIso _ _ _ _ η (isIso_hom η)⟩

/-- Two strings over one vertex are equal when their loops and their comparisons with the identity
are. -/
theorem eq_of_idIso {V : Fin 1 → LevelData k m P} {x t : LevelString V}
    (w : x.map (le_refl (0 : Fin 1)) = t.map (le_refl (0 : Fin 1)))
    (hi : HEq (x.idIso 0) (t.idIso 0)) : x = t := by
  refine LevelString.eq_of_app (fun {β γ} h ↦ ?_)
    (LevelString.nonempty_iso_of_subsingleton x t).some.hom fun {β γ} h ↦ ?_
  · obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β 0
    exact w
  · obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β 0
    refine (LevelString.app_refl _ 0).trans ?_
    have key : ∀ {A B : LevelHom (V 0) (V 0)} (a : LevelHom.id _ ≅ A) (b : LevelHom.id _ ≅ B)
        (w : A = B), HEq a b → a.inv ≫ b.hom = eqToHom w := by
      intro A B a b w hab
      subst w
      cases eq_of_heq hab
      exact a.inv_hom_id
    exact key (x.idIso 0) (t.idIso 0) w hi

/-- The restrictions of a string to one vertex and of a string over that vertex agree when their
loops and their comparisons with the identity do. -/
theorem pullback_const_eq {V : R → LevelData k m P} (s : LevelString V) (r : R)
    (t : LevelString fun _ : Fin 1 ↦ V r) (w : s.map (le_refl r) = t.map (le_refl (0 : Fin 1)))
    (hi : HEq (s.idIso r) (t.idIso 0)) :
    s.pullback (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) r) =
      t.pullback (ColourMap.id m) OrderHom.id OrderHom.id := by
  refine LevelString.eq_of_idIso
    (congrArg (fun F : LevelHom (V r) (V r) ↦ F.pullback (ColourMap.id m) OrderHom.id) w) ?_
  have key : ∀ {A B : LevelHom (V r) (V r)} (a : LevelHom.id _ ≅ A) (b : LevelHom.id _ ≅ B),
      A = B → HEq a b → HEq ((LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).mapIso a)
        ((LevelHom.pullbackFunctor (ColourMap.id m) (OrderHom.id : P →o P)).mapIso b) := by
    intro A B a b w hab
    subst w
    cases eq_of_heq hab
    rfl
  exact key (s.idIso r) (t.idIso 0) w hi

variable {W : Fin 2 → LevelData k m P} {x y : LevelString W}

/-- Morphisms of strings of length `1` are known at the edge. -/
theorem hom_ext_edge {η θ : x ⟶ y}
    (e : η.app (Fin.zero_le (1 : Fin 2)) = θ.app (Fin.zero_le (1 : Fin 2))) : η = θ := by
  refine hom_ext_combine (n := 0) (fun {i j} h ↦ ?_) e
  obtain rfl := Subsingleton.elim (α := Fin 1) i j
  exact (app_refl η _).trans (app_refl θ _).symm

/-- Every icon at the edge is that of a morphism of strings of length `1`. -/
theorem exists_hom_edge (v : x.map (Fin.zero_le (1 : Fin 2)) ⟶ y.map (Fin.zero_le (1 : Fin 2)))
    (hv : LevelHom.IsIsoDiag v) :
    ∃ η : x ⟶ y, η.app (Fin.zero_le (1 : Fin 2)) = v := by
  have a : ∀ {i j : Fin 1} (h : i ≤ j),
      ∃ a : x.map (Fin.castSucc_le_castSucc_iff.2 h) ⟶ y.map (Fin.castSucc_le_castSucc_iff.2 h),
        i = j → HEq a ((x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom) := by
    intro i j h
    obtain rfl := Subsingleton.elim i j
    exact ⟨(x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom, fun _ ↦ HEq.rfl⟩
  choose a ha using @a
  have ha₁ (i : Fin 1) : a (le_refl i) = (x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom :=
    eq_of_heq (ha _ rfl)
  exact ⟨combine (n := 0) (fun h ↦ a h) v (fun {i j} h ↦ by
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
        rw [ha₁]
        exact LevelHom.isIsoDiag_of_isIso _) hv (fun i ↦ by rw [ha₁, Iso.hom_inv_id_assoc])
      fun {i j l} h h' ↦ by
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
        obtain rfl : i = l := Subsingleton.elim (α := Fin 1) i l
        rw [ha₁]
        exact comm_refl_right _ _,
    combine_app_back (fun h ↦ a h) v⟩

/-- An isomorphism of the edges of two strings of length `1` is that of an isomorphism of the
strings. -/
theorem exists_iso_of_edge
    (e : x.map (Fin.zero_le (1 : Fin 2)) ≅ y.map (Fin.zero_le (1 : Fin 2))) :
    ∃ i : x ≅ y, i.hom.app (Fin.zero_le (1 : Fin 2)) = e.hom := by
  obtain ⟨η, hη⟩ := exists_hom_edge e.hom (LevelHom.isIsoDiag_of_isIso _)
  obtain ⟨θ, hθ⟩ := exists_hom_edge e.inv (LevelHom.isIsoDiag_of_isIso _)
  refine ⟨⟨η, θ, hom_ext_edge ?_, hom_ext_edge ?_⟩, hη⟩
  · change η.app _ ≫ θ.app _ = 𝟙 _
    rw [hη, hθ, e.hom_inv_id]
  · change θ.app _ ≫ η.app _ = 𝟙 _
    rw [hη, hθ, e.inv_hom_id]

/-- Two strings of length `1` with isomorphic edges are isomorphic. -/
theorem nonempty_iso_of_edge
    (e : x.map (Fin.zero_le (1 : Fin 2)) ≅ y.map (Fin.zero_le (1 : Fin 2))) : Nonempty (x ≅ y) :=
  ⟨(exists_iso_of_edge e).choose⟩

end LevelString

namespace LevelCondition

/-- Restriction of strings to some of their vertices. -/
abbrev restrictVertices (g : R' →o R) : C.StringCat m P R ⥤ C.StringCat m P R' :=
  restrictStrings (C := C) (ColourMap.id m) OrderHom.id g

/-- A morphism of strings has the same vertices at both ends. -/
theorem fst_eq {a b : C.StringCat m P R} (u : a ⟶ b) : a.1 = b.1 := by
  cases u
  rfl

/-- There is at most one morphism of strings over a point. -/
theorem isThin_stringCat [Subsingleton R] : Quiver.IsThin (C.StringCat m P R) := by
  rintro ⟨V, x⟩ ⟨W, y⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain rfl : V = W := fst_eq u
  obtain ⟨η, rfl⟩ := (C.stringIncl V).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl V).map_surjective v
  exact congrArg _ ((LevelString.subsingleton_hom x y).elim η θ)

/-- Morphisms of strings over a point are invertible. -/
theorem isGroupoid_stringCat [Subsingleton R] : IsGroupoid (C.StringCat m P R) := by
  refine ⟨fun u ↦ ?_⟩
  cases u with
  | mk η =>
    have := LevelString.isIso_hom η
    exact inferInstanceAs (IsIso ((C.stringIncl _).map η))

/-- Isomorphisms of vertices of strings lift. -/
theorem exists_lift_vertex (i : R) {g : Fin 1 →o R} (hg : ∀ j, g j = i) (a : C.StringCat m P R)
    (b : C.StringCat m P (Fin 1)) (e : (restrictVertices (C := C) g).obj a ≅ b) :
    ∃ a', Nonempty (a ≅ a') ∧ (restrictVertices (C := C) g).obj a' = b := by
  obtain rfl : g = ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩ := OrderHom.ext _ _ (funext hg)
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : (fun _ : Fin 1 ↦ V i) = W :=
    (funext fun _ ↦ (Obj.pullback_self _).symm).trans (fst_eq e.hom)
  let ε : x.map (le_refl i) ≅ y.map (le_refl (0 : Fin 1)) := (x.idIso i).symm ≪≫ y.idIso 0
  have M : ∀ {β γ : R} (h : β ≤ γ), ∃ (F : LevelHom (V β).1 (V γ).1) (q : x.map h ≅ F),
      β = i ∧ γ = i → HEq F (y.map (le_refl (0 : Fin 1))) ∧ HEq q ε := by
    intro β γ h
    by_cases hh : β = i ∧ γ = i
    · obtain ⟨rfl, rfl⟩ := hh
      exact ⟨_, ε, fun _ ↦ ⟨HEq.rfl, HEq.rfl⟩⟩
    · exact ⟨_, Iso.refl _, fun h' ↦ absurd h' hh⟩
  choose M q hq using @M
  refine ⟨⟨V, x.transport (fun h ↦ M h) fun h ↦ q h⟩,
    ⟨(C.stringIncl V).mapIso (x.transportIso _ _)⟩, ?_⟩
  have hy : (restrictVertices (C := C) OrderHom.id).obj
      (⟨_, y⟩ : C.StringCat m P (Fin 1)) = ⟨_, y⟩ := Functor.congr_obj restrictStrings_id _
  refine Eq.trans ?_ hy
  have key : ∀ {A B B' : LevelHom (V i).1 (V i).1} (s : LevelHom.id _ ≅ A)
      (p : A ≅ B) (t : LevelHom.id _ ≅ B'), B = B' → HEq p (s.symm ≪≫ t) → HEq (s ≪≫ p) t := by
    intro A B B' s p t w hp
    subst w
    cases eq_of_heq hp
    simp
  have hM := eq_of_heq (hq (le_refl i) ⟨rfl, rfl⟩).1
  exact congrArg (Sigma.mk _) (LevelString.pullback_const_eq
    (x.transport (fun h ↦ M h) fun h ↦ q h) i y hM
    (key (x.idIso i) (q (le_refl i)) (y.idIso 0) hM (hq (le_refl i) ⟨rfl, rfl⟩).2))

/-- Morphisms of strings are known on their fronts and last edges. -/
theorem stringCat_hom_ext {n : ℕ} {f : Fin (n + 1) →o Fin (n + 2)} (hf : ∀ i, f i = i.castSucc)
    {g : Fin 2 →o Fin (n + 2)} (hg : g 0 = (Fin.last n).castSucc ∧ g 1 = Fin.last (n + 1))
    {a b : C.StringCat m P (Fin (n + 2))} (u v : a ⟶ b)
    (hu : (restrictVertices (C := C) f).map u = (restrictVertices (C := C) f).map v)
    (hv : (restrictVertices (C := C) g).map u = (restrictVertices (C := C) g).map v) : u = v := by
  obtain rfl : f = LevelString.frontHom n := OrderHom.ext _ _ (funext hf)
  obtain rfl : g = ⟨![(Fin.last n).castSucc, Fin.last (n + 1)],
      by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact Fin.le_last _⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; exacts [hg.1, hg.2])
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : V = W := fst_eq u
  obtain ⟨η, rfl⟩ := (C.stringIncl V).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl V).map_surjective v
  refine congrArg _ (LevelString.hom_ext_combine (fun {i j} h ↦ ?_) ?_)
  · exact LevelString.pullbackFunctor_map_injective
      (congrArg (fun ζ ↦ LevelString.Icon.app ζ h) ((C.stringIncl _).map_injective hu))
  · exact LevelString.pullbackFunctor_map_injective
      (congrArg (fun ζ ↦ LevelString.Icon.app ζ (Fin.zero_le (1 : Fin 2)))
        ((C.stringIncl _).map_injective hv))

/-- Morphisms of fronts and of last edges combine. -/
theorem stringCat_exists_hom {n : ℕ} {f : Fin (n + 1) →o Fin (n + 2)} (hf : ∀ i, f i = i.castSucc)
    {g : Fin 2 →o Fin (n + 2)} (hg : g 0 = (Fin.last n).castSucc ∧ g 1 = Fin.last (n + 1))
    {a b : C.StringCat m P (Fin (n + 2))}
    (u : (restrictVertices (C := C) f).obj a ⟶ (restrictVertices (C := C) f).obj b)
    (v : (restrictVertices (C := C) g).obj a ⟶ (restrictVertices (C := C) g).obj b) :
    ∃ w : a ⟶ b, (restrictVertices (C := C) f).map w = u ∧ (restrictVertices
        (C := C) g).map w = v := by
  obtain rfl : f = LevelString.frontHom n := OrderHom.ext _ _ (funext hf)
  obtain rfl : g = ⟨![(Fin.last n).castSucc, Fin.last (n + 1)],
      by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact Fin.le_last _⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; exacts [hg.1, hg.2])
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  have hO : ∀ L : C.Obj m P, L.pullback (ColourMap.id m) OrderHom.id = L := fun L ↦
    Subtype.ext L.1.pullback_self
  obtain rfl : V = W := funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact (hO _).symm.trans ((congrFun (fst_eq v) 1).trans (hO _))
    | cast i => exact (hO _).symm.trans ((congrFun (fst_eq u) i).trans (hO _))
  obtain ⟨η, rfl⟩ := (C.stringIncl _).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl _).map_surjective v
  choose a ha using fun {i j : Fin (n + 1)} (h : i ≤ j) ↦
    LevelString.exists_pullbackFunctor_map (A := x.map (Fin.castSucc_le_castSucc_iff.2 h))
      (B := y.map (Fin.castSucc_le_castSucc_iff.2 h)) (η.app h)
  obtain ⟨v, hv⟩ := LevelString.exists_pullbackFunctor_map
    (A := x.map (Fin.le_last (Fin.last n).castSucc))
    (B := y.map (Fin.le_last (Fin.last n).castSucc)) (θ.app (Fin.zero_le (1 : Fin 2)))
  obtain ⟨w, hw, hw'⟩ := LevelString.exists_combine (fun h ↦ a h) v
    (fun h ↦ LevelString.isIsoDiag_of_pullbackFunctor_map (ha h) (η.isIso_diag h))
    (LevelString.isIsoDiag_of_pullbackFunctor_map hv (θ.isIso_diag _))
    (fun i ↦ LevelString.comm_of_pullbackFunctor_map (x.idIso i.castSucc) (y.idIso i.castSucc)
      (ha _) (η.idIso_comm i))
    fun {i j l} h h' ↦ LevelString.hcomp_comm_of_pullbackFunctor_map
      (x.compIso (Fin.castSucc_le_castSucc_iff.2 h) (Fin.castSucc_le_castSucc_iff.2 h'))
      (y.compIso (Fin.castSucc_le_castSucc_iff.2 h) (Fin.castSucc_le_castSucc_iff.2 h'))
      (ha _) (ha _) (ha _) (η.compIso_comm h h')
  refine ⟨(C.stringIncl V).map w,
    (restrictStrings_map_incl _ _ _ w).trans (congrArg (C.stringIncl _).map ?_),
    (restrictStrings_map_incl _ _ _ w).trans (congrArg (C.stringIncl _).map ?_)⟩
  · exact LevelString.hom_ext fun h ↦
      (congrArg (LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map (hw h)).trans (ha h)
  · refine LevelString.hom_ext fun {β γ} h ↦ ?_
    fin_cases β <;> fin_cases γ
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl θ _).symm
    · exact (congrArg (LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).map hw').trans hv
    · exact absurd h (by decide)
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl θ _).symm

/-- Restriction to vertices is functorial. -/
theorem restrictVertices_obj_obj {R'' : Type} [Preorder R''] (f : R'' →o R') (g : R' →o R)
    (a : C.StringCat m P R) :
    (restrictVertices (C := C) f).obj ((restrictVertices (C := C) g).obj a) =
      (restrictVertices (C := C) (g.comp f)).obj a := by
  have hφ : (ColourMap.id m).comp (ColourMap.id m) = ColourMap.id m := ColourMap.ext rfl
  have ho : (OrderHom.id : P →o P).comp OrderHom.id = OrderHom.id := OrderHom.ext _ _ rfl
  have h := (Functor.congr_obj
    (restrictStrings_comp (C := C) (ColourMap.id m) OrderHom.id g (ColourMap.id m) OrderHom.id f)
    a).symm
  rw [hφ, ho] at h
  exact h

/-- The front of a string extended by an edge. -/
theorem restrictVertices_extend (W : WithTop R → C.Obj m P)
    (s : LevelString fun r : R ↦ (W r).1) {t : R} (ht : ∀ r, r ≤ t)
    (F : LevelHom (W t).1 (W ⊤).1) :
    (restrictVertices (C := C) ⟨WithTop.some, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩).obj
      (⟨W, LevelString.extend (W := fun r ↦ (W r).1) s ht F⟩ : C.StringCat m P (WithTop R)) =
      ⟨fun r : R ↦ W r, s⟩ :=
  (show _ = (restrictStrings (C := C) (ColourMap.id m) (OrderHom.id : P →o P)
      (OrderHom.id : R →o R)).obj (⟨fun r : R ↦ W r, s⟩ : C.StringCat m P R) from rfl).trans
    (Functor.congr_obj restrictStrings_id _)

/-- The ends of the edge that extends a string. -/
def extensionEdge (t : R) : Fin 2 →o WithTop R :=
  ⟨![(t : WithTop R), ⊤], by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact le_top⟩

/-- The last edge of a string extended by an edge. -/
theorem nonempty_restrictVertices_extend_iso (W : WithTop R → C.Obj m P)
    (s : LevelString fun r : R ↦ (W r).1) {t : R} (ht : ∀ r, r ≤ t)
    (y : C.StringsWith fun β ↦ W (extensionEdge t β)) :
    Nonempty ((restrictVertices (C := C) (extensionEdge t)).obj
      (⟨W, LevelString.extend (W := fun r ↦ (W r).1) s ht (y.map (Fin.zero_le (1 : Fin 2)))⟩ :
        C.StringCat m P (WithTop R)) ≅ ⟨_, y⟩) := by
  have e : (s.map (ht t)).comp (y.map (Fin.zero_le (1 : Fin 2))) ≅
      y.map (Fin.zero_le (1 : Fin 2)) :=
    LevelHom.hcompIso (s.idIso t).symm (Iso.refl _) ≪≫ LevelHom.idCompIso _
  have hy : (restrictStrings (C := C) (ColourMap.id m) (OrderHom.id : P →o P)
      (OrderHom.id : Fin 2 →o Fin 2)).obj ⟨_, y⟩ = ⟨_, y⟩ :=
    Functor.congr_obj restrictStrings_id _
  rw [← hy]
  obtain ⟨i⟩ := LevelString.nonempty_iso_of_edge
    (x := (LevelString.extend (W := fun r ↦ (W r).1) s ht
      (y.map (Fin.zero_le (1 : Fin 2)))).pullback (ColourMap.id m) OrderHom.id (extensionEdge t))
    (y := y.pullback (ColourMap.id m) OrderHom.id OrderHom.id)
    ((LevelHom.pullbackFunctor (ColourMap.id m) OrderHom.id).mapIso e)
  exact ⟨(C.stringIncl _).mapIso i⟩

/-- A string and an edge out of its last vertex glue. -/
theorem stringCat_exists_obj {n : ℕ} {f : Fin (n + 1) →o Fin (n + 2)} (hf : ∀ i, f i = i.castSucc)
    {g : Fin 2 →o Fin (n + 2)} (hg : g 0 = (Fin.last n).castSucc ∧ g 1 = Fin.last (n + 1))
    (a : C.StringCat m P (Fin (n + 1))) (b : C.StringCat m P (Fin 2))
    (hab : a.1 (Fin.last n) = b.1 0) :
    ∃ c : C.StringCat m P (Fin (n + 2)),
      Nonempty ((restrictVertices (C := C) f).obj c ≅ a) ∧ Nonempty ((restrictVertices
          (C := C) g).obj c ≅ b) := by
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  let W' (d : C.Obj m P) : WithTop (Fin (n + 1)) → C.Obj m P := WithTop.recTopCoe d V
  obtain ⟨d, hd⟩ : ∃ d, W = fun β ↦ W' d (extensionEdge (Fin.last n) β) :=
    ⟨W 1, funext fun β ↦ by fin_cases β; exacts [hab.symm, rfl]⟩
  subst hd
  let φ : Fin (n + 2) →o WithTop (Fin (n + 1)) :=
    ⟨Fin.lastCases ⊤ fun i ↦ (i : WithTop (Fin (n + 1))), fun i j h ↦ by
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
        | cast i => simpa using h⟩
  have hφf : φ.comp f = ⟨WithTop.some, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ by
      change Fin.lastCases (motive := fun _ ↦ WithTop (Fin (n + 1))) ⊤
        (fun j ↦ (j : WithTop (Fin (n + 1)))) (f i) = _
      rw [hf, Fin.lastCases_castSucc]
      rfl)
  have hφg : φ.comp g = extensionEdge (Fin.last n) :=
    OrderHom.ext _ _ (funext fun i ↦ by
      change Fin.lastCases (motive := fun _ ↦ WithTop (Fin (n + 1))) ⊤
        (fun j ↦ (j : WithTop (Fin (n + 1)))) (g i) = _
      fin_cases i
      · exact (congrArg _ hg.1).trans (Fin.lastCases_castSucc _)
      · exact (congrArg _ hg.2).trans Fin.lastCases_last)
  refine ⟨(restrictVertices (C := C) φ).obj ⟨W' d, LevelString.extend (W := fun r ↦ (W' d r).1) x
    (t := Fin.last n) Fin.le_last (y.map (Fin.zero_le (1 : Fin 2)))⟩, ⟨eqToIso ?_⟩, ?_⟩
  · rw [restrictVertices_obj_obj, hφf]
    exact restrictVertices_extend (W' d) x _ _
  · rw [restrictVertices_obj_obj, hφg]
    exact nonempty_restrictVertices_extend_iso (W' d) x _ y

/-- The columns of the diagram of strings are categories of strings. -/
theorem isStringColumn (γ : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    IsStringColumn (C.stringDiagram.column γ a) where
  isThin := isThin_stringCat (C := C) (R := Fin 1)
  isGroupoid := isGroupoid_stringCat (C := C) (R := Fin 1)
  exists_lift i x y e := exists_lift_vertex (C := C) i (fun _ ↦ rfl) x y e
  hom_ext u v := stringCat_hom_ext (C := C) (fun _ ↦ Fin.ext rfl) ⟨Fin.ext rfl, Fin.ext rfl⟩ u v
  exists_hom u v :=
    stringCat_exists_hom (C := C) (fun _ ↦ Fin.ext rfl) ⟨Fin.ext rfl, Fin.ext rfl⟩ u v
  exists_obj x y h :=
    stringCat_exists_obj (C := C) (fun _ ↦ Fin.ext rfl) ⟨Fin.ext rfl, Fin.ext rfl⟩ x y
      ((Obj.pullback_self _).symm.trans
        ((congrFun (congrArg Sigma.fst h) 0).trans (Obj.pullback_self _)))

end LevelCondition

end BraidedDualizability.TensModel

end
