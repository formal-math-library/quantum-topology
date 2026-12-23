import Canon.PrTensor.Presentation.Proofs.Model.MoritaStrings
import Canon.PrTensor.Presentation.Proofs.Model.StringEnds

/-!
# Strings of length one with prescribed ends

A string of length one is determined by its edges and its comparisons with identities; one between
two constant strings at one diagram whose edge is the identity is constant; every morphism of the
vertices of two strings of length zero is the edge of a string of length one between them.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]

namespace LevelString

/-- A string of length `1` is determined by its edges and its comparisons with identities. -/
theorem eq_of_edges {V : Fin 2 → LevelData k m P} {x y : LevelString V}
    (hm : ∀ {β γ : Fin 2} (h : β ≤ γ), x.map h = y.map h)
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β)) : x = y := by
  obtain ⟨M, I, K, _, ix, cx⟩ := x
  obtain ⟨M', I', K', _, iy, cy⟩ := y
  obtain rfl : @M = @M' := funext fun β ↦ funext fun γ ↦ funext fun h ↦ hm h
  obtain rfl : I = I' := funext fun β ↦ eq_of_heq (hid β)
  obtain rfl : @K = @K' := by
    funext β γ δ h h'
    obtain rfl | rfl : β = γ ∨ γ = δ := by omega
    · refine Iso.ext (LevelHom.hom_ext_cell fun S i j e X ↦ ?_)
      exact (cancel_epi ((((M h').hom S).app i j e).map
        ((LevelString.cellIso (I β) S e).app X).hom)).1
          ((ix h' S e X).trans (iy h' S e X).symm)
    · refine Iso.ext (LevelHom.hom_ext_cell fun S i j e X ↦ ?_)
      exact (cancel_epi ((LevelString.cellIso (I γ) S e).app
        ((((M h).hom S).app i j e).obj X)).hom).1
          ((cx h S e X).trans (cy h S e X).symm)
  rfl

end LevelString

namespace LevelCondition

variable {C : LevelCondition k}

/-- A string of length `1` between constant strings at one diagram whose edge is the identity is
constant. -/
theorem eq_constString {x : C.StringCat m P (Fin 2)} {L : C.Obj m P}
    (h₁ : (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 1).toOrderHom).obj x =
      constString (R := Fin 1) L)
    (h₀ : (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 0).toOrderHom).obj x =
      constString (R := Fin 1) L)
    (h : HEq (x.2.map (Fin.zero_le (1 : Fin 2))) (LevelHom.id L.1)) :
    x = constString (R := Fin 2) L := by
  have key : ∀ {a b : C.StringCat m P (Fin 1)}, a = b →
      HEq (a.2.map (le_refl (0 : Fin 1))) (b.2.map (le_refl (0 : Fin 1))) ∧
        HEq (a.2.idIso 0) (b.2.idIso 0) := by
    rintro a _ rfl
    exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨V, s⟩ := x
  obtain rfl : V = fun _ ↦ L := funext fun β ↦ by
    fin_cases β
    exacts [(Obj.pullback_self _).symm.trans (congrFun (congrArg Sigma.fst h₁) 0),
      (Obj.pullback_self _).symm.trans (congrFun (congrArg Sigma.fst h₀) 0)]
  have hc := (Functor.congr_obj (restrictStrings_id (C := C) (R := Fin 1))
    (constString L : C.StringCat m P (Fin 1))).symm
  refine (Functor.congr_obj (restrictStrings_id (C := C) (R := Fin 2)) ⟨_, s⟩).symm.trans
    (Eq.trans (congrArg (Sigma.mk _) (LevelString.eq_of_edges
      (y := (LevelString.const (R := Fin 2) L.1).pullback (ColourMap.id m) OrderHom.id OrderHom.id)
      (fun {β γ} hh ↦ ?_) fun β ↦ ?_))
        (Functor.congr_obj (restrictStrings_id (C := C) (R := Fin 2)) (constString L)))
  · fin_cases β <;> fin_cases γ <;> (try exact absurd hh (by decide))
    exacts [eq_of_heq (key (h₁.trans hc)).1,
      congrArg (fun F : LevelHom L.1 L.1 ↦ F.pullback (ColourMap.id m) OrderHom.id) (eq_of_heq h),
      eq_of_heq (key (h₀.trans hc)).1]
  · fin_cases β
    exacts [(key (h₁.trans hc)).2, (key (h₀.trans hc)).2]

/-- Restriction along the vertices commutes with restriction of the diagrams. -/
theorem restrictStrings_comm {Q R R' : Type} [Preorder Q] [Preorder R] [Preorder R']
    (a : C.StringCat m P R) (f : Q →o P) (g : R' →o R) :
    (restrictStrings (ColourMap.id m) OrderHom.id g).obj
        ((restrictStrings (ColourMap.id m) f OrderHom.id).obj a) =
      (restrictStrings (ColourMap.id m) f OrderHom.id).obj
        ((restrictStrings (ColourMap.id m) OrderHom.id g).obj a) :=
  (Functor.congr_obj (restrictStrings_comp (C := C) (ColourMap.id m) f OrderHom.id (ColourMap.id m)
    OrderHom.id g) a).symm.trans
    (Functor.congr_obj (restrictStrings_comp (C := C) (ColourMap.id m) OrderHom.id g
      (ColourMap.id m) f OrderHom.id) a)

/-- A morphism between the vertices of two strings of length `0` is the edge of a string of length
`1` between them. -/
theorem exists_string_edge (x y : C.StringCat m P (Fin 1)) (F : LevelHom (x.1 0).1 (y.1 0).1) :
    ∃ f : C.StringCat m P (Fin 2),
      (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 1).toOrderHom).obj f = x ∧
        (restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ 0).toOrderHom).obj f = y ∧
          HEq (f.2.map (Fin.zero_le (1 : Fin 2))) F := by
  obtain ⟨f, h₁, h₀, V, e₀, e₁, i₀, i₁, G, hG, rfl⟩ := exists_string_ends x y F
  exact ⟨_, h₁, h₀, hG⟩

end LevelCondition

end BraidedDualizability.TensModel

end
