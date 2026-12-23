import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEdge
import Mathlib.Data.Fin.VecNotation

/-!
# The columns of the diagram of strings of grids

For any condition on grids, the strings of grids form in their lengths a simplicial category of
strings: over one vertex they are a thin groupoid, isomorphisms of vertices lift, and a string
with one more vertex is, up to a unique compatible isomorphism, its front followed by its last
edge.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.isStringColumn_atSecond`: the columns of the
  diagram, with the second index of the grids fixed, are simplicial categories of strings.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel Universe

variable {k : Type u} [Field k] {C : GridCondition k} {m : ℕ} {P Q R R' : Type} [Preorder P]
  [Preorder Q] [Preorder R] [Preorder R']

namespace GridCondition

/-- A morphism of strings has the same vertices at both ends. -/
theorem fst_eq {a b : C.StringCat m P Q R} (u : a ⟶ b) : a.1 = b.1 := by
  cases u
  rfl

/-- There is at most one morphism of strings over a point. -/
theorem isThin_stringCat [Subsingleton R] : Quiver.IsThin (C.StringCat m P Q R) := by
  rintro ⟨V, x⟩ ⟨W, y⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain rfl : V = W := fst_eq u
  obtain ⟨η, rfl⟩ := (C.stringIncl V).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl V).map_surjective v
  exact congrArg _ ((GridString.subsingleton_hom x y).elim η θ)

/-- Morphisms of strings over a point are invertible. -/
theorem isGroupoid_stringCat [Subsingleton R] : IsGroupoid (C.StringCat m P Q R) := by
  refine ⟨fun u ↦ ?_⟩
  cases u with
  | mk η =>
    have := GridString.isIso_hom η
    exact inferInstanceAs (IsIso ((C.stringIncl _).map η))

/-- Isomorphisms of vertices of strings lift. -/
theorem exists_lift_vertex (i : R) {g : Fin 1 →o R} (hg : ∀ j, g j = i) (a : C.StringCat m P Q R)
    (b : C.StringCat m P Q (Fin 1)) (e : (restrictVertices (C := C) g).obj a ≅ b) :
    ∃ a', Nonempty (a ≅ a') ∧ (restrictVertices (C := C) g).obj a' = b := by
  obtain rfl : g = ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩ := OrderHom.ext _ _ (funext hg)
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : (fun _ ↦ V i) = W :=
    fst_eq e.hom
  let ε : x.map (le_refl i) ≅ y.map (le_refl (0 : Fin 1)) := (x.idIso i).symm ≪≫ y.idIso 0
  have M : ∀ {β γ : R} (h : β ≤ γ), ∃ (F : GridHom (V β).1 (V γ).1) (q : x.map h ≅ F),
      β = i ∧ γ = i → HEq F (y.map (le_refl (0 : Fin 1))) ∧ HEq q ε := by
    intro β γ h
    by_cases hh : β = i ∧ γ = i
    · obtain ⟨rfl, rfl⟩ := hh
      exact ⟨_, ε, fun _ ↦ ⟨HEq.rfl, HEq.rfl⟩⟩
    · exact ⟨_, Iso.refl _, fun h' ↦ absurd h' hh⟩
  choose M q hq using @M
  obtain ⟨η, -⟩ := (C.stringIncl _).map_surjective
    ((restrictVertices (C := C) ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩).map
      ((C.stringIncl V).mapIso (x.transportIso (fun h ↦ M h) fun h ↦ q h)).inv ≫ e.hom)
  refine ⟨⟨V, x.transport (fun h ↦ M h) fun h ↦ q h⟩,
    ⟨(C.stringIncl V).mapIso (x.transportIso _ _)⟩, congrArg (Sigma.mk _) ?_⟩
  refine GridString.eq_of_app (fun {β γ} h ↦ ?_) η fun {β γ} h ↦ ?_
  · obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β 0
    exact eq_of_heq (hq _ ⟨rfl, rfl⟩).1
  · obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β 0
    refine (GridString.app_refl η 0).trans ?_
    have key : ∀ {A B B' : GridHom (V i).1 (V i).1} (s : GridHom.id _ ≅ A)
        (p : A ≅ B) (t : GridHom.id _ ≅ B') (w : B = B'), HEq p (s.symm ≪≫ t) →
          (s ≪≫ p).inv ≫ t.hom = eqToHom w := by
      intro A B B' s p t w hp
      subst w
      cases eq_of_heq hp
      simp
    exact key (x.idIso i) (q (le_refl i)) (y.idIso 0) _ (hq _ ⟨rfl, rfl⟩).2

/-- Morphisms of strings are known on their fronts and last edges. -/
theorem stringCat_hom_ext {n : ℕ} {f : Fin (n + 1) →o Fin (n + 2)} (hf : ∀ i, f i = i.castSucc)
    {g : Fin 2 →o Fin (n + 2)} (hg : g 0 = (Fin.last n).castSucc ∧ g 1 = Fin.last (n + 1))
    {a b : C.StringCat m P Q (Fin (n + 2))} (u v : a ⟶ b)
    (hu : (restrictVertices (C := C) f).map u = (restrictVertices (C := C) f).map v)
    (hv : (restrictVertices (C := C) g).map u = (restrictVertices (C := C) g).map v) : u = v := by
  obtain rfl : f = GridString.frontHom n := OrderHom.ext _ _ (funext hf)
  obtain rfl : g = ⟨![(Fin.last n).castSucc, Fin.last (n + 1)],
      by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact Fin.le_last _⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; exacts [hg.1, hg.2])
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : V = W := fst_eq u
  obtain ⟨η, rfl⟩ := (C.stringIncl V).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl V).map_surjective v
  refine congrArg _ (GridString.hom_ext_combine (fun {i j} h ↦ ?_) ?_)
  · exact congrArg (fun ζ ↦ GridString.Icon.app ζ h) ((C.stringIncl _).map_injective hu)
  · exact congrArg (fun ζ ↦ GridString.Icon.app ζ (Fin.zero_le (1 : Fin 2)))
      ((C.stringIncl _).map_injective hv)

/-- Morphisms of fronts and of last edges combine. -/
theorem stringCat_exists_hom {n : ℕ} {f : Fin (n + 1) →o Fin (n + 2)} (hf : ∀ i, f i = i.castSucc)
    {g : Fin 2 →o Fin (n + 2)} (hg : g 0 = (Fin.last n).castSucc ∧ g 1 = Fin.last (n + 1))
    {a b : C.StringCat m P Q (Fin (n + 2))}
    (u : (restrictVertices (C := C) f).obj a ⟶ (restrictVertices (C := C) f).obj b)
    (v : (restrictVertices (C := C) g).obj a ⟶ (restrictVertices (C := C) g).obj b) :
    ∃ w : a ⟶ b, (restrictVertices (C := C) f).map w = u ∧ (restrictVertices
        (C := C) g).map w = v := by
  obtain rfl : f = GridString.frontHom n := OrderHom.ext _ _ (funext hf)
  obtain rfl : g = ⟨![(Fin.last n).castSucc, Fin.last (n + 1)],
      by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact Fin.le_last _⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; exacts [hg.1, hg.2])
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : V = W := funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact congrFun (fst_eq v) 1
    | cast i => exact congrFun (fst_eq u) i
  obtain ⟨η, rfl⟩ := (C.stringIncl _).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl _).map_surjective v
  let a : ∀ {i j : Fin (n + 1)} (h : i ≤ j),
      x.map (Fin.castSucc_le_castSucc_iff.2 h) ⟶ y.map (Fin.castSucc_le_castSucc_iff.2 h) :=
    fun h ↦ η.app h
  let v : x.map (Fin.le_last (Fin.last n).castSucc) ⟶ y.map (Fin.le_last (Fin.last n).castSucc) :=
    θ.app (Fin.zero_le (1 : Fin 2))
  have ha : ∀ {i j : Fin (n + 1)} (h : i ≤ j), GridHom.IsIsoDiag (a h) := fun h ↦ η.isIso_diag h
  have hv : GridHom.IsIsoDiag v := θ.isIso_diag (Fin.zero_le (1 : Fin 2))
  obtain ⟨w, hw, hw'⟩ := GridString.exists_combine (fun h ↦ a h) v (fun h ↦ ha h) hv
    (fun i ↦ η.idIso_comm i) fun h h' ↦ η.compIso_comm h h'
  refine ⟨(C.stringIncl V).map w, congrArg (C.stringIncl _).map ?_,
    congrArg (C.stringIncl _).map ?_⟩
  · exact GridString.hom_ext fun h ↦ (GridString.vertices_app w _ h).trans (hw h)
  · refine GridString.hom_ext fun {β γ} h ↦ ?_
    fin_cases β <;> fin_cases γ
    · exact (GridString.app_refl _ _).trans (GridString.app_refl θ _).symm
    · have key : w.app (Fin.le_last (Fin.last n).castSucc) = v := hw'
      refine (GridString.vertices_app w ⟨![(Fin.last n).castSucc, Fin.last (n + 1)],
          by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact Fin.le_last _⟩
        (Fin.zero_le (1 : Fin 2))).trans ?_
      exact key
    · exact absurd h (by decide)
    · exact (GridString.app_refl _ _).trans (GridString.app_refl θ _).symm

/-- Restriction to vertices is functorial. -/
theorem restrictVertices_obj_obj {R'' : Type} [Preorder R''] (f : R'' →o R') (g : R' →o R)
    (a : C.StringCat m P Q R) :
    (restrictVertices (C := C) f).obj ((restrictVertices (C := C) g).obj a) =
      (restrictVertices (C := C) (g.comp f)).obj a :=
  rfl

/-- The front of a string extended by an edge. -/
theorem restrictVertices_extend (W : WithTop R → C.Obj m P Q)
    (s : GridString fun r : R ↦ (W r).1) {t : R} (ht : ∀ r, r ≤ t)
    (F : GridHom (W t).1 (W ⊤).1) :
    (restrictVertices (C := C) ⟨WithTop.some, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩).obj
      (⟨W, GridString.extend (W := fun r ↦ (W r).1) s ht F⟩ : C.StringCat m P Q (WithTop R)) =
      ⟨fun r : R ↦ W r, s⟩ :=
  rfl

/-- The ends of the edge that extends a string. -/
def extensionEdge (t : R) : Fin 2 →o WithTop R :=
  ⟨![(t : WithTop R), ⊤], by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact le_top⟩

/-- The last edge of a string extended by an edge. -/
theorem nonempty_restrictVertices_extend_iso (W : WithTop R → C.Obj m P Q)
    (s : GridString fun r : R ↦ (W r).1) {t : R} (ht : ∀ r, r ≤ t)
    (y : C.StringsWith fun β ↦ W (extensionEdge t β)) :
    Nonempty ((restrictVertices (C := C) (extensionEdge t)).obj
      (⟨W, GridString.extend (W := fun r ↦ (W r).1) s ht (y.map (Fin.zero_le (1 : Fin 2)))⟩ :
        C.StringCat m P Q (WithTop R)) ≅ ⟨_, y⟩) := by
  let z : C.StringsWith fun β ↦ W (extensionEdge t β) :=
    (GridString.vertices (extensionEdge t)).obj
      (GridString.extend (W := fun r ↦ (W r).1) s ht (y.map (Fin.zero_le (1 : Fin 2))))
  have e : (s.map (ht t)).comp (y.map (Fin.zero_le (1 : Fin 2))) ≅
      y.map (Fin.zero_le (1 : Fin 2)) :=
    GridHom.hcompIso (s.idIso t).symm (Iso.refl _) ≪≫ GridHom.idCompIso _
  obtain ⟨i⟩ := GridString.nonempty_iso_of_edge (x := z) (y := y) e
  exact ⟨(C.stringIncl _).mapIso i⟩

/-- A string and an edge out of its last vertex glue. -/
theorem stringCat_exists_obj {n : ℕ} {f : Fin (n + 1) →o Fin (n + 2)} (hf : ∀ i, f i = i.castSucc)
    {g : Fin 2 →o Fin (n + 2)} (hg : g 0 = (Fin.last n).castSucc ∧ g 1 = Fin.last (n + 1))
    (a : C.StringCat m P Q (Fin (n + 1))) (b : C.StringCat m P Q (Fin 2))
    (hab : a.1 (Fin.last n) = b.1 0) :
    ∃ c : C.StringCat m P Q (Fin (n + 2)),
      Nonempty ((restrictVertices (C := C) f).obj c ≅ a) ∧ Nonempty ((restrictVertices
          (C := C) g).obj c ≅ b) := by
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  let W' (d : C.Obj m P Q) : WithTop (Fin (n + 1)) → C.Obj m P Q := WithTop.recTopCoe d V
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
  refine ⟨(restrictVertices (C := C) φ).obj ⟨W' d, GridString.extend (W := fun r ↦ (W' d r).1) x
    (t := Fin.last n) Fin.le_last (y.map (Fin.zero_le (1 : Fin 2)))⟩, ⟨eqToIso ?_⟩, ?_⟩
  · rw [restrictVertices_obj_obj, hφf]
    exact restrictVertices_extend (W' d) x _ _
  · rw [restrictVertices_obj_obj, hφg]
    exact nonempty_restrictVertices_extend_iso (W' d) x _ y

variable (C m P Q) in
/-- The categories of strings of grids as their lengths vary. -/
def stringsByLength : SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1} where
  obj b := Cat.of (C.StringCat m P Q (Fin (b.unop.len + 1)))
  map g := (restrictVertices (C := C) g.unop.toOrderHom).toCatHom
  map_id _ := Cat.Hom.ext restrictVertices_id
  map_comp g g' := Cat.Hom.ext (restrictVertices_comp g.unop.toOrderHom g'.unop.toOrderHom)

variable (C m P Q) in
/-- The strings of grids form, as their lengths vary, a simplicial category of strings. -/
theorem isStringColumn_stringsByLength : IsStringColumn (C.stringsByLength m P Q) := by
  have front (n : ℕ) (i : Fin (n + 1)) :
      (SimplicialSpace.frontIncl n 1).toOrderHom i = i.castSucc := rfl
  have back (n : ℕ) : (SimplicialSpace.backIncl n 1).toOrderHom 0 = (Fin.last n).castSucc ∧
      (SimplicialSpace.backIncl n 1).toOrderHom 1 = Fin.last (n + 1) :=
    ⟨Fin.ext (by rfl), Fin.ext (by rfl)⟩
  exact
    { isThin := isThin_stringCat (R := Fin 1)
      isGroupoid := isGroupoid_stringCat (R := Fin 1)
      exists_lift := fun i x y e ↦ exists_lift_vertex i (fun _ ↦ rfl) x y e
      hom_ext := fun {n _ _} u v hu hv ↦ stringCat_hom_ext (front n) (back n) u v hu hv
      exists_hom := fun {n _ _} u v ↦ stringCat_exists_hom (front n) (back n) u v
      exists_obj := fun {n} x y h ↦
        stringCat_exists_obj (front n) (back n) x y (congrFun (congrArg Sigma.fst h) 0) }

variable (C) in
/-- In its variable of lengths the diagram of strings of grids restricts the vertices. -/
theorem lengths_stringDiagram_eq (γ : SegalGamma) (a q : SimplexCategoryᵒᵖ) :
    Prod.sectR q SimplexCategoryᵒᵖ ⋙ Prod.sectR a (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⋙
        Prod.sectR γ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⋙
          C.stringDiagram =
      C.stringsByLength γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ g ↦
    heq_of_eq (Cat.Hom.ext (C.map_lengths γ a q g.unop))

variable (C) in
/-- The strings of grids over given points and indices form, in their lengths, a simplicial
category of strings. -/
theorem isStringColumn_lengths (γ : SegalGamma) (a q : SimplexCategoryᵒᵖ) :
    IsStringColumn.{u + 1} (Prod.sectR q SimplexCategoryᵒᵖ ⋙
      Prod.sectR a (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⋙
      Prod.sectR γ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⋙
        C.stringDiagram) :=
  (C.lengths_stringDiagram_eq γ a q).symm ▸
    C.isStringColumn_stringsByLength γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1))

variable (C) in
/-- With the second index fixed the columns are simplicial categories of strings. -/
theorem isStringColumn_atSecond (q : SimplexCategory) (γ : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    IsStringColumn ((C.stringDiagram.atSecond q).column γ a) :=
  C.isStringColumn_lengths γ a (op q)

end GridCondition

end BraidedDualizability.BrTensModel

end
