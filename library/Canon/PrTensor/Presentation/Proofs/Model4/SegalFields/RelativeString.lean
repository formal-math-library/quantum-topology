import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.ConstStrings
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEnds
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPoint

/-!
# Invertible strings relative to sub-grids

A morphism of grids whose functors are equivalences is the edge of an invertible string with any
two given strings of length zero as ends, and this string is constant over every sub-grid where
the ends are constant and the morphism is the identity.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.eq_constString_of_ends`: strings of length one
  with constant ends and identity edge are constant.
* `BraidedDualizability.BrTensModel.GridCondition.exists_relative_string`: the invertible string.
-/

universe u

noncomputable section

open CategoryTheory Simplicial

namespace BraidedDualizability.BrTensModel

open Canon TensModel

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace GridString

/-- Strings in which one of any two composable edges is degenerate are known by their edges and
their comparisons with identities. -/
theorem eq_of_degenerate {R : Type} [Preorder R] (hR : ∀ β γ δ : R, β ≤ γ → γ ≤ δ → β = γ ∨ γ = δ)
    {V : R → GridData k m P Q} {x y : GridString V}
    (hm : ∀ {β γ : R} (h : β ≤ γ), x.map h = y.map h)
    (hid : ∀ β, HEq (x.idIso β) (y.idIso β)) : x = y := by
  obtain ⟨M, I, K, _, lx, rx⟩ := x
  obtain ⟨M', I', K', _, ly, ry⟩ := y
  obtain rfl : @M = @M' := funext fun β ↦ funext fun γ ↦ funext fun h ↦ hm h
  obtain rfl : I = I' := funext fun β ↦ eq_of_heq (hid β)
  obtain rfl : @K = @K' := by
    funext β γ δ h h'
    refine Iso.ext (GridHom.hom_ext_cell fun S p q g i j e X ↦ ?_)
    rcases hR β γ δ h h' with rfl | rfl
    · exact (cancel_epi (((M h').box S g e).mapIso ((cellIso (I β) S g e).app X)).hom).1
        ((lx h' S g e X).trans (ly h' S g e X).symm)
    · exact (cancel_epi ((cellIso (I γ) S g e).app (((M h).box S g e).obj X)).hom).1
        ((rx h S g e X).trans (ry h S g e X).symm)
  rfl

end GridString

namespace GridCondition

variable {C : GridCondition k}

/-- The loop and its comparison with the identity at a vertex of a string with constant
restriction to that vertex are those of the identity. -/
theorem heq_of_vertices_eq_constString {s : C.StringCat m P Q (Fin 2)} {r : Fin 1 →o Fin 2}
    {L : C.Obj m P Q} (h : (restrictVertices (C := C) r).obj s = constString L) :
    s.1 (r 0) = L ∧ HEq (s.2.map (le_refl (r 0))) (GridHom.id L.1) ∧
      HEq (s.2.idIso (r 0)) (Iso.refl (GridHom.id L.1)) := by
  have key : ∀ t : C.StringCat m P Q (Fin 1), t = constString L → t.1 0 = L ∧
      HEq (t.2.map (le_refl (0 : Fin 1))) (GridHom.id L.1) ∧
      HEq (t.2.idIso (0 : Fin 1)) (Iso.refl (GridHom.id L.1)) := by
    rintro _ rfl
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  exact key _ h

/-- A string of length one with constant ends and identity edge is constant. -/
theorem eq_constString_of_ends {s : C.StringCat m P Q (Fin 2)} {L : C.Obj m P Q}
    (h₁ : (restrictVertices (C := C) (SimplexCategory.δ (1 : Fin 2)).toOrderHom).obj s =
      constString L)
    (h₀ : (restrictVertices (C := C) (SimplexCategory.δ (0 : Fin 2)).toOrderHom).obj s =
      constString L)
    (hF : HEq (s.2.map (Fin.zero_le (1 : Fin 2))) (GridHom.id L.1)) : s = constString L := by
  have a := heq_of_vertices_eq_constString h₁
  have b := heq_of_vertices_eq_constString h₀
  obtain ⟨V, x⟩ := s
  obtain rfl : V = fun _ ↦ L := funext fun β ↦ by
    fin_cases β
    exacts [a.1, b.1]
  refine congrArg (fun y ↦ (⟨fun _ ↦ L, y⟩ : C.StringCat m P Q (Fin 2)))
    (GridString.eq_of_degenerate (fun β γ δ h h' ↦ by omega) (fun {β γ} h ↦ ?_) fun β ↦ ?_)
  · fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
    exacts [eq_of_heq a.2.1, eq_of_heq hF, eq_of_heq b.2.1]
  · fin_cases β
    exacts [a.2.2, b.2.2]

/-- Restriction in the variables of grids commutes with restriction to some vertices. -/
theorem restrictVertices_restrictStrings {m' : ℕ} {P' Q' R R' : Type} [Preorder P'] [Preorder Q']
    [Preorder R] [Preorder R'] (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (r : R' →o R)
    (s : C.StringCat m P Q R) :
    (restrictVertices (C := C) r).obj ((restrictStrings φ f e OrderHom.id).obj s) =
      (restrictStrings φ f e OrderHom.id).obj ((restrictVertices (C := C) r).obj s) :=
  rfl

/-- A morphism of grids all whose functors are equivalences is the edge of an invertible string
with any given ends, constant over the sub-grids where the ends are constant and the morphism is
the identity. -/
theorem exists_relative_string (x y : C.StringCat m P Q (Fin 1))
    (F : GridHom (x.1 0).1 (y.1 0).1)
    (hF : ∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence) :
    ∃ f : C.StringCat m P Q (Fin 2),
      ((∃ (s : C.StringCat m P Q (Fin 3)) (z : C.StringCat m P Q (Fin 1)),
        Nonempty ((restrictVertices (SimplexCategory.δ 2).toOrderHom).obj s ≅ f) ∧
          Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj s ≅
            (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z)) ∧
      ∃ (t : C.StringCat m P Q (Fin 3)) (z : C.StringCat m P Q (Fin 1)),
        Nonempty ((restrictVertices (SimplexCategory.δ 0).toOrderHom).obj t ≅ f) ∧
          Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj t ≅
            (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z)) ∧
      (restrictVertices (C := C) (SimplexCategory.δ (1 : Fin 2)).toOrderHom).obj f = x ∧
      (restrictVertices (C := C) (SimplexCategory.δ (0 : Fin 2)).toOrderHom).obj f = y ∧
      ∀ {m' : ℕ} {P' Q' : Type} [Preorder P'] [Preorder Q'] (φ : ColourMap m' m) (a : P' →o P)
        (b : Q' →o Q) (L : C.Obj m' P' Q'),
        (restrictStrings φ a b OrderHom.id).obj x = constString L →
        (restrictStrings φ a b OrderHom.id).obj y = constString L →
        HEq (F.pullback φ a b) (GridHom.id L.1) →
        (restrictStrings φ a b OrderHom.id).obj f = constString L := by
  obtain ⟨f, h₁, h₀, hf⟩ := exists_string_ends x y F
  have v₀ : (f.1 0).1 = (x.1 0).1 := congrArg Subtype.val (congrFun (congrArg Sigma.fst h₁) 0)
  have v₁ : (f.1 1).1 = (y.1 0).1 := congrArg Subtype.val (congrFun (congrArg Sigma.fst h₀) 0)
  have equiv : ∀ (L L' : GridData k m P Q) (G : GridHom L L'), L = (x.1 0).1 → L' = (y.1 0).1 →
      HEq G F → ∀ S p q g i j h, (((G.hom S).row p q g).app i j h).IsEquivalence := by
    rintro _ _ G rfl rfl hG
    cases eq_of_heq hG
    exact hF
  have hf' := equiv _ _ _ v₀ v₁ hf
  refine ⟨f, ⟨exists_right_inverse f hf', exists_left_inverse f hf'⟩, h₁, h₀,
    fun {m' P' Q'} _ _ φ a b L hx hy hFL ↦ eq_constString_of_ends ?_ ?_ ?_⟩
  · rw [restrictVertices_restrictStrings, h₁, hx]
  · rw [restrictVertices_restrictStrings, h₀, hy]
  · have pull : ∀ (M M' : GridData k m P Q) (G : GridHom M M'), M = (x.1 0).1 → M' = (y.1 0).1 →
        HEq G F → HEq (G.pullback φ a b) (F.pullback φ a b) := by
      rintro _ _ G rfl rfl hG
      cases eq_of_heq hG
      rfl
    exact (pull _ _ _ v₀ v₁ hf).trans hFL

end GridCondition

end BraidedDualizability.BrTensModel

end
