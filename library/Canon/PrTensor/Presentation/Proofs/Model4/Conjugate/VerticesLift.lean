import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.GroupoidFibres
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.RestrictLemmas
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.StringColumn

/-!
# Lifting isomorphisms at vertices of strings of grids

Isomorphisms at distinct vertices of a string of grids lift to an isomorphism of strings which is
the identity on each restriction of the grids on which they already were identities.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.exists_lift_vertices`: isomorphisms at vertices
  lift.
* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_lift_vertices_atSecond`: the two
  vertices of a string of length one on an edge, relative to its two ends.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel Universe

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {R : Type} [Preorder R]

/-- Equal strings have equal edges from a vertex to itself and equal comparisons there. -/
theorem GridString.idIso_heq_of_eq {V : R → GridData k m P Q} {x y : GridString V} (h : x = y)
    (β : R) : x.map (le_refl β) = y.map (le_refl β) ∧ HEq (x.idIso β) (y.idIso β) := by
  subst h
  exact ⟨rfl, HEq.rfl⟩

/-- Strings over a point with the same edge and the same comparison with the identity are
equal. -/
theorem GridString.eq_of_idIso [Subsingleton R] {V : R → GridData k m P Q} {x y : GridString V}
    (hm : ∀ β, x.map (le_refl β) = y.map (le_refl β))
    (hi : ∀ β, HEq (x.idIso β) (y.idIso β)) : x = y := by
  refine GridString.eq_of_app (fun {β γ} h ↦ ?_)
    (GridString.nonempty_iso_of_subsingleton x y).some.hom fun {β γ} h ↦ ?_
  · obtain rfl := Subsingleton.elim β γ
    exact hm β
  · obtain rfl := Subsingleton.elim β γ
    refine (GridString.app_refl _ β).trans ?_
    have key : ∀ {A B B' : GridHom (V β) (V β)} (a : A ≅ B) (b : A ≅ B') (w : B = B'),
        HEq a b → a.inv ≫ b.hom = eqToHom w := by
      intro A B B' a b w hab
      subst w
      cases eq_of_heq hab
      simp
    exact key _ _ _ (hi β)

namespace GridCondition

variable {C : GridCondition k}

/-- Isomorphisms of distinct vertices of a string lift to one which is the identity on the
restrictions on which they are. -/
theorem exists_lift_vertices {ι κ : Type} {P' Q' : κ → Type} [∀ j, Preorder (P' j)]
    [∀ j, Preorder (Q' j)] (g : ι → R) (hg : Function.Injective g) (f : ∀ j, P' j →o P)
    (d : ∀ j, Q' j →o Q) (x : C.StringCat m P Q R)
    (z : ι → C.StringCat m P Q (Fin 1))
    (e : ∀ i, (restrictVertices (OrderHom.const (Fin 1) (g i))).obj x ≅ z i)
    (h : ∀ i j, (restrictStrings (ColourMap.id m) (f j) (d j) OrderHom.id).obj (z i) =
      (restrictVertices (OrderHom.const (Fin 1) (g i))).obj
        ((restrictStrings (ColourMap.id m) (f j) (d j) OrderHom.id).obj x)) :
    ∃ (x' : C.StringCat m P Q R) (u : x ≅ x'),
      (∀ i, (restrictVertices (OrderHom.const (Fin 1) (g i))).obj x' = z i) ∧
        ∀ j, (restrictStrings (ColourMap.id m) (f j) (d j) OrderHom.id).obj x' =
            (restrictStrings (ColourMap.id m) (f j) (d j) OrderHom.id).obj x ∧
          HEq ((restrictStrings (ColourMap.id m) (f j) (d j) OrderHom.id).map u.hom)
            (𝟙 ((restrictStrings (ColourMap.id m) (f j) (d j) OrderHom.id).obj x)) := by
  obtain ⟨V, s⟩ := x
  have hz : ∀ i, ∃ t : C.StringsWith fun _ : Fin 1 ↦ V (g i), z i = ⟨_, t⟩ := by
    intro i
    generalize z i = w, e i = e₀
    obtain ⟨W, t⟩ := w
    obtain rfl : (fun _ : Fin 1 ↦ V (g i)) = W := fst_eq e₀.hom
    exact ⟨t, rfl⟩
  choose t ht using hz
  let ε : ∀ i, s.map (le_refl (g i)) ≅ (t i).map (le_refl (0 : Fin 1)) :=
    fun i ↦ (s.idIso (g i)).symm ≪≫ (t i).idIso 0
  have hε : ∀ i j, IsEqToHom
      ((GridHom.pullbackFunctor (ColourMap.id m) (f j) (d j)).map (ε i).hom) := by
    intro i j
    have h' := h i j
    rw [ht i] at h'
    obtain ⟨hm, hi⟩ := GridString.idIso_heq_of_eq (eq_of_heq (Sigma.mk.inj h').2) (0 : Fin 1)
    have key : ∀ {A : Type (u + 1)} [Category.{u + 1} A] {a b b' : A} (p : a ≅ b) (q : a ≅ b')
        (_ : b' = b),
        HEq q p → IsEqToHom (p.inv ≫ q.hom) := by
      intro A _ a b b' p q hb hq
      subst hb
      cases eq_of_heq hq
      exact ⟨rfl, Iso.inv_hom_id _⟩
    exact (congrArg IsEqToHom
      ((GridHom.pullbackFunctor (ColourMap.id m) (f j) (d j)).map_comp _ _)).mpr
        (key ((GridHom.pullbackFunctor (ColourMap.id m) (f j) (d j)).mapIso (s.idIso (g i)))
          ((GridHom.pullbackFunctor (ColourMap.id m) (f j) (d j)).mapIso ((t i).idIso 0)) hm hi)
  have M : ∀ {β γ : R} (h : β ≤ γ), ∃ (F : GridHom (V β).1 (V γ).1) (q : s.map h ≅ F),
      (∀ i, β = g i → γ = g i → HEq F ((t i).map (le_refl (0 : Fin 1))) ∧ HEq q (ε i)) ∧
        ∀ j, IsEqToHom ((GridHom.pullbackFunctor (ColourMap.id m) (f j) (d j)).map q.hom) := by
    intro β γ h
    by_cases hh : ∃ i, β = g i ∧ γ = g i
    · obtain ⟨i, rfl, rfl⟩ := hh
      exact ⟨_, ε i, fun i' h₁ _ ↦ (hg h₁) ▸ ⟨HEq.rfl, HEq.rfl⟩, hε i⟩
    · exact ⟨_, Iso.refl _, fun i h₁ h₂ ↦ absurd ⟨i, h₁, h₂⟩ hh,
        fun j ↦ ⟨rfl, CategoryTheory.Functor.map_id _ _⟩⟩
  choose M q hq hq' using @M
  refine ⟨⟨V, s.transport (fun h ↦ M h) fun h ↦ q h⟩,
    (C.stringIncl V).mapIso (s.transportIso _ _), fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [ht i]
    have key : ∀ {A B B' : GridHom (V (g i)).1 (V (g i)).1} (a : GridHom.id _ ≅ A)
        (p : A ≅ B) (b : GridHom.id _ ≅ B'), B = B' → HEq p (a.symm ≪≫ b) →
          HEq (a ≪≫ p) b := by
      intro A B B' a p b w hp
      subst w
      cases eq_of_heq hp
      simp
    have e₁ : (s.transport (fun h ↦ M h) fun h ↦ q h).verticesObj (OrderHom.const (Fin 1) (g i)) =
        t i := by
      refine GridString.eq_of_idIso (fun β ↦ ?_) fun β ↦ ?_
      · obtain rfl := Subsingleton.elim β 0
        exact eq_of_heq (hq _ i rfl rfl).1
      · obtain rfl := Subsingleton.elim β 0
        exact key (s.idIso (g i)) (q (le_refl (g i))) ((t i).idIso 0)
          (eq_of_heq (hq _ i rfl rfl).1) (hq _ i rfl rfl).2
    exact congrArg (Sigma.mk _) e₁
  · have E : IsEqToHom ((GridString.pullbackFunctor (ColourMap.id m) (f j) (d j) OrderHom.id).map
        (s.transportIso (fun h ↦ M h) fun h ↦ q h).hom) := by
      have key : ∀ {V : R → GridData k m (P' j) (Q' j)} {x y : GridString V} (η : x ⟶ y)
        (e : x = y), (∀ {β γ : R} (h : β ≤ γ), IsEqToHom (η.app h)) → IsEqToHom η := by
        intro V x y η e hη
        subst e
        refine ⟨rfl, GridString.hom_ext fun h ↦ ?_⟩
        obtain ⟨_, h'⟩ := hη h
        exact h'
      exact key _ (GridString.eq_of_app (fun {β γ} h ↦ (hq' h j).choose)
        ((GridString.pullbackFunctor (ColourMap.id m) (f j) (d j) OrderHom.id).map
          (s.transportIso (fun h ↦ M h) fun h ↦ q h).hom) fun {β γ} h ↦
        (hq' h j).choose_spec) fun {β γ} h ↦ hq' h j
    obtain ⟨E', hE⟩ := E.map (C.stringIncl fun β ↦ (V β).pullback (ColourMap.id m) (f j) (d j))
    refine ⟨E'.symm, (heq_of_eq hE).trans ?_⟩
    exact eqToHom_heq_id_dom _ _ E'

end GridCondition

namespace moritaGridCondition

/-- The two vertices of a string of length `1` lift relative to the two ends of an edge. -/
theorem exists_lift_vertices_atSecond (q : SimplexCategory)
    (x : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 1 1)
    (z : Fin 2 → ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 1 0)
    (h : ∀ i j : Fin 2,
      (((moritaGridCondition k).stringDiagram.atSecond q).restrA 1 (SimplexCategory.δ j) 0).obj
          (z i) =
        (((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 0 (SimplexCategory.δ i)).obj
          ((((moritaGridCondition k).stringDiagram.atSecond q).restrA 1 (SimplexCategory.δ j) 1).obj
            x))
    (e : ∀ i, Nonempty
      ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 1 (SimplexCategory.δ i)).obj
          x ≅ z i)) :
    ∃ (x' : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 1 1) (u : x ≅ x'),
      (∀ i, (((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 1
          (SimplexCategory.δ i)).obj x' = z i) ∧
        ∀ j, (((moritaGridCondition k).stringDiagram.atSecond q).restrA 1
              (SimplexCategory.δ j) 1).obj x' =
            (((moritaGridCondition k).stringDiagram.atSecond q).restrA 1
              (SimplexCategory.δ j) 1).obj x ∧
          HEq ((((moritaGridCondition k).stringDiagram.atSecond q).restrA 1
              (SimplexCategory.δ j) 1).map u.hom)
            (𝟙 ((((moritaGridCondition k).stringDiagram.atSecond q).restrA 1
              (SimplexCategory.δ j) 1).obj x)) := by
  have hd : ∀ i : Fin 2, (SimplexCategory.δ i : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌).toOrderHom =
      OrderHom.const (Fin 1) i.rev := fun i ↦ OrderHom.ext _ _ (funext fun a ↦ by
    fin_cases i <;> fin_cases a <;> rfl)
  simp only [GridCondition.restrB_atSecond, hd] at h e ⊢
  simp only [GridCondition.restrA_atSecond] at h
  obtain ⟨x', u, hz, hA⟩ := GridCondition.exists_lift_vertices (C := moritaGridCondition k)
    (m := 1) (P := Fin (⦋1⦌.len + 1)) (Q := Fin (q.len + 1)) (R := Fin (1 + 1))
    (P' := fun _ ↦ Fin (⦋0⦌.len + 1)) (Q' := fun _ ↦ Fin (q.len + 1))
    (fun i : Fin 2 ↦ i.rev) Fin.rev_injective
    (fun j : Fin 2 ↦ (SimplexCategory.δ j).toOrderHom) (fun _ ↦ OrderHom.id) x z
    (fun i ↦ (e i).some) h
  refine ⟨x', u, hz, fun j ↦ ⟨?_, ?_⟩⟩
  · exact ((GridCondition.restrA_atSecond_obj _ x').trans (hA j).1).trans
      (GridCondition.restrA_atSecond_obj _ x).symm
  · rw [GridCondition.restrA_atSecond (moritaGridCondition k) q 1 (SimplexCategory.δ j) 1]
    exact (hA j).2

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
