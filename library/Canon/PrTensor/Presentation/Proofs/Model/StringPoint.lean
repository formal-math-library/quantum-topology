import Canon.PrTensor.Presentation.Proofs.Model.LevelHomInverse
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCondition
import Canon.PrTensor.Presentation.Proofs.Model.StringCells
import Canon.PrTensor.Presentation.Proofs.Model.StringColumn

/-!
# Over a point the strings form groupoids

Over one point every functor of a morphism of level diagrams is an equivalence, by the definition
of morphisms of collages, so every edge is invertible. A morphism of strings is invertible there,
because all cells over a point are diagonal and its components at these are isomorphisms by
definition. Hence the diagram of strings of Morita diagrams satisfies
`BrTensModel.Universe.TensorMoritaDiagram.IsStringDiagram`; no rigidity enters.

## Main results

* `BraidedDualizability.TensModel.moritaCondition.isStringDiagram`: the strings of Morita diagrams
  form a string diagram.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {C : LevelCondition k} {m : ℕ} {P R : Type} [Preorder P]
  [Preorder R] [Subsingleton P]

/-- Over one point an icon is invertible as soon as its diagonal components are. -/
theorem LevelHom.isIso_icon {L L' : LevelData k m P} {F G : LevelHom L L'} (η : F ⟶ G)
    (hη : LevelHom.IsIsoDiag η) : IsIso η := by
  refine (LevelHom.isoMk η fun S ↦ ?_).isIso_hom
  have h' : ∀ i j h, IsIso ((η.app S).app i j h) := fun i j h ↦ by
    obtain rfl := Subsingleton.elim i j
    have : ∀ X, IsIso (((η.app S).app i i h).app X) := fun X ↦ hη S i X
    exact NatIso.isIso_of_isIso_app _
  exact (CollageHom.isoMk (η.app S) (fun i j h ↦ have := h' i j h; inv ((η.app S).app i j h))
    (fun i j h ↦ have := h' i j h; IsIso.hom_inv_id _)
    fun i j h ↦ have := h' i j h; IsIso.inv_hom_id _).isIso_hom

/-- Over one point all functors of a morphism of level diagrams are equivalences. -/
theorem LevelHom.isEquivalence_app {L L' : LevelData k m P} (F : LevelHom L L')
    (S : Fin m → Bool) (i j : P) (h : i ≤ j) : ((F.hom S).app i j h).IsEquivalence := by
  obtain rfl := Subsingleton.elim i j
  exact (F.hom S).isEquivalence i

namespace LevelCondition

/-- Over one point morphisms of strings are invertible. -/
theorem isGroupoid_stringCat_point : IsGroupoid (C.StringCat m P R) := by
  refine ⟨fun u ↦ ?_⟩
  cases u with
  | mk η =>
    have : IsIso η :=
      (LevelString.isoMk η fun h ↦ LevelHom.isIso_icon (η.app h) (η.isIso_diag h)).isIso_hom
    exact inferInstanceAs (IsIso ((C.stringIncl _).map η))

omit [Subsingleton P] in
/-- Strings of length `1` with equal vertices and isomorphic edges are isomorphic. -/
theorem nonempty_iso_of_vertices {U U' : Fin 2 → C.Obj m P} (hU : U = U')
    {x : C.StringsWith U} {y : C.StringsWith U'} {L L' : LevelData k m P} {F G : LevelHom L L'}
    (e : F ≅ G) (hL : (U 0).1 = L) (hL' : (U 1).1 = L')
    (hx : HEq (x.map (Fin.zero_le (1 : Fin 2))) F) (hy : HEq (y.map (Fin.zero_le (1 : Fin 2))) G) :
    Nonempty ((⟨U, x⟩ : C.StringCat m P (Fin 2)) ≅ ⟨U', y⟩) := by
  subst hU hL hL'
  cases eq_of_heq hx
  cases eq_of_heq hy
  obtain ⟨i⟩ := LevelString.nonempty_iso_of_edge (x := x) (y := y) e
  exact ⟨(C.stringIncl U).mapIso i⟩

omit [Subsingleton P] [Preorder R] in
/-- Equal morphisms of level diagrams have equal restrictions. -/
theorem heq_pullback {L₀ L₁ L₀' L₁' : C.Obj m P} (e₀ : L₀ = L₀') (e₁ : L₁ = L₁')
    {F : LevelHom L₀.1 L₁.1} {F' : LevelHom L₀'.1 L₁'.1} (h : HEq F F') :
    HEq (F.pullback (ColourMap.id m) OrderHom.id) (F'.pullback (ColourMap.id m) OrderHom.id) := by
  subst e₀ e₁
  cases eq_of_heq h
  rfl

omit [Subsingleton P] [Preorder R] in
/-- Restrictions of strings to two vertices with the same vertices and the same edge are
isomorphic. -/
theorem nonempty_restrictVertices_iso {n n' : ℕ} {W : Fin n → C.Obj m P}
    {W' : Fin n' → C.Obj m P} {x : C.StringsWith W} {y : C.StringsWith W'}
    {r : Fin 2 →o Fin n} {r' : Fin 2 →o Fin n'} {a b : Fin n} {a' b' : Fin n'} (ha : r 0 = a)
    (hb : r 1 = b) (ha' : r' 0 = a') (hb' : r' 1 = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (hWa : W a = W' a') (hWb : W b = W' b') (hxy : HEq (x.map hab) (y.map hab')) :
    Nonempty ((restrictVertices r).obj ⟨W, x⟩ ≅ (restrictVertices r').obj ⟨W', y⟩) := by
  subst ha hb ha' hb'
  have ea := congrArg (fun L : C.Obj m P ↦ L.pullback (ColourMap.id m) OrderHom.id) hWa
  have eb := congrArg (fun L : C.Obj m P ↦ L.pullback (ColourMap.id m) OrderHom.id) hWb
  exact nonempty_iso_of_vertices (funext (Fin.forall_fin_two.2 ⟨ea, eb⟩)) (Iso.refl _)
    (congrArg Subtype.val ea) (congrArg Subtype.val eb) (heq_pullback hWa hWb hxy) HEq.rfl

omit [Subsingleton P] in
/-- An edge all of whose functors are equivalences is the first edge of a triangle with degenerate
long edge. -/
theorem exists_right_inverse (f : C.StringCat m P (Fin 2))
    (hf : ∀ S i j h,
      (((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).app i j h).IsEquivalence) :
    ∃ (s : C.StringCat m P (Fin 3)) (z : C.StringCat m P (Fin 1)),
      Nonempty ((restrictVertices (SimplexCategory.δ 2).toOrderHom).obj s ≅ f) ∧
        Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj s ≅
          (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z) := by
  obtain ⟨V, x⟩ := f
  let F : LevelHom (V 0).1 (V 1).1 := x.map (Fin.zero_le (1 : Fin 2))
  have : ∀ S i j h, ((F.hom S).app i j h).IsEquivalence := hf
  let W : Fin 3 → C.Obj m P := ![V 0, V 1, V 0]
  refine ⟨⟨W, LevelString.ofTriangle (W := fun β ↦ (W β).1) F.compInverse⟩,
    ⟨fun _ ↦ V 0, LevelString.single⟩, ?_, ?_⟩
  · have e : (restrictVertices OrderHom.id).obj ⟨V, x⟩ =
        (⟨V, x⟩ : C.StringCat m P (Fin 2)) :=
      Functor.congr_obj restrictStrings_id _
    rw [← e]
    exact nonempty_restrictVertices_iso (W := W) (a := 0) (b := 1) (a' := 0) (b' := 1)
      rfl rfl rfl rfl (Fin.zero_le 1) (Fin.zero_le 1) rfl rfl HEq.rfl
  · exact nonempty_restrictVertices_iso (W := W) (a := 0) (b := 2) (a' := 0) (b' := 0)
      rfl rfl rfl rfl (Fin.zero_le 2) le_rfl rfl rfl HEq.rfl

omit [Subsingleton P] in
/-- An edge all of whose functors are equivalences is the second edge of a triangle with degenerate
long edge. -/
theorem exists_left_inverse (f : C.StringCat m P (Fin 2))
    (hf : ∀ S i j h,
      (((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).app i j h).IsEquivalence) :
    ∃ (t : C.StringCat m P (Fin 3)) (z : C.StringCat m P (Fin 1)),
      Nonempty ((restrictVertices (SimplexCategory.δ 0).toOrderHom).obj t ≅ f) ∧
        Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj t ≅
          (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z) := by
  obtain ⟨V, x⟩ := f
  let F : LevelHom (V 0).1 (V 1).1 := x.map (Fin.zero_le (1 : Fin 2))
  have : ∀ S i j h, ((F.hom S).app i j h).IsEquivalence := hf
  let W : Fin 3 → C.Obj m P := ![V 1, V 0, V 1]
  refine ⟨⟨W, LevelString.ofTriangle (W := fun β ↦ (W β).1) F.inverseComp⟩,
    ⟨fun _ ↦ V 1, LevelString.single⟩, ?_, ?_⟩
  · have e : (restrictVertices OrderHom.id).obj ⟨V, x⟩ =
        (⟨V, x⟩ : C.StringCat m P (Fin 2)) :=
      Functor.congr_obj restrictStrings_id _
    rw [← e]
    exact nonempty_restrictVertices_iso (W := W) (a := 1) (b := 2) (a' := 0) (b' := 1)
      rfl rfl rfl rfl (by decide) (Fin.zero_le 1) rfl rfl HEq.rfl
  · exact nonempty_restrictVertices_iso (W := W) (a := 0) (b := 2) (a' := 0) (b' := 0)
      rfl rfl rfl rfl (Fin.zero_le 2) le_rfl rfl rfl HEq.rfl

end LevelCondition

/-- The diagram of strings of diagrams of the Morita 3-category is a diagram of strings. -/
theorem moritaCondition.isStringDiagram : (moritaCondition k).stringDiagram.IsStringDiagram where
  isStringColumn γ a := LevelCondition.isStringColumn γ a
  isInvertibleString _ f :=
    ⟨LevelCondition.exists_right_inverse (C := moritaCondition k) (P := Fin 1) f
        (LevelHom.isEquivalence_app (P := Fin 1) _),
      LevelCondition.exists_left_inverse (C := moritaCondition k) (P := Fin 1) f
        (LevelHom.isEquivalence_app (P := Fin 1) _)⟩
  isGroupoid _ b :=
    LevelCondition.isGroupoid_stringCat_point (C := moritaCondition k) (P := Fin 1)
      (R := Fin (b.unop.len + 1))

end BraidedDualizability.TensModel

end
