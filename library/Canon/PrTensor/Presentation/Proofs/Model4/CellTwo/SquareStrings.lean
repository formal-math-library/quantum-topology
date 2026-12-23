import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PointIcon
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEdge

/-!
# Morphisms of strings of length one of squares that fix the ends

On one colour a morphism between strings of length one of grids is known by the icon of planes at
its edge. It fixes the ends as soon as the two strings have the same faces and that icon restricts
to identities on the four sides of the square, and conversely.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.fixesEnds_of_edge`: a criterion for fixing the
  ends;
* `BraidedDualizability.BrTensModel.GridCondition.exists_iso_fixesEnds`: isomorphisms fixing the
  ends from isomorphisms of edges;
* `BraidedDualizability.BrTensModel.GridCondition.heq_id_side_of_fixesP`,
  `GridCondition.heq_id_side_of_fixesQ`: the converse.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram

universe v u

/-- A morphism between equal objects that is an identity is the transport along the equality. -/
theorem eq_eqToHom_of_heq_id {A : Type u} [Category.{v} A] {a b : A} {f : a ⟶ b} (e : a = b)
    (h : HEq f (𝟙 a)) : f = eqToHom e := by
  subst e
  exact (eq_of_heq h).trans (eqToHom_refl _ _).symm

/-- The transport along an equality of objects is an identity. -/
theorem heq_id_of_eq_eqToHom {A : Type u} [Category.{v} A] {a b : A} {f : a ⟶ b} {e : a = b}
    (h : f = eqToHom e) : HEq f (𝟙 a) := by
  subst e h
  exact heq_of_eq (eqToHom_refl _ _)

variable {k : Type u} [Field k]

namespace GridHom

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- Icons between grids of planes are known at the point. -/
theorem app_ext_of_eq_ofPlane {L L' : GridData k 1 P Q} {A B : Plane k P Q}
    (e : L = GridData.ofPlane A) (e' : L' = GridData.ofPlane B) {F G : GridHom L L'}
    {η θ : F ⟶ G} (h : η.app (fullColour 1) = θ.app (fullColour 1)) : η = θ := by
  subst e e'
  exact (atPoint A B).map_injective h

/-- Isomorphisms at the point between morphisms of grids of planes are those of isomorphisms. -/
theorem exists_iso_of_eq_ofPlane {L L' : GridData k 1 P Q} {A B : Plane k P Q}
    (e : L = GridData.ofPlane A) (e' : L' = GridData.ofPlane B) {F G : GridHom L L'}
    (u : F.hom (fullColour 1) ≅ G.hom (fullColour 1)) :
    ∃ w : F ≅ G, w.hom.app (fullColour 1) = u.hom := by
  subst e e'
  exact ⟨ofPointIso u, ofPointIso_app u⟩

end GridHom

namespace GridCondition

variable {C : GridCondition k} {m : ℕ} {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

/-- A string with given vertices. -/
theorem exists_eq_mk {x : C.StringCat m P Q R} {V : R → C.Obj m P Q} (h : x.1 = V) :
    ∃ s : C.StringsWith V, x = ⟨V, s⟩ := by
  subst h
  exact ⟨x.2, rfl⟩

/-- Equal strings have equal edges, colour by colour. -/
theorem heq_map_hom {x y : C.StringCat m P Q R} (e : x = y) {β γ : R} (h : β ≤ γ)
    (S : Fin m → Bool) : HEq ((x.2.map h).hom S) ((y.2.map h).hom S) := by
  subst e
  rfl

/-- A morphism of equal strings over a point is an identity. -/
theorem heq_id_of_subsingleton [Subsingleton R] {V : R → C.Obj m P Q} {s t : C.StringsWith V}
    (η : s ⟶ t) (e : (⟨V, s⟩ : C.StringCat m P Q R) = ⟨V, t⟩) :
    HEq ((C.stringIncl V).map η) (𝟙 (⟨V, s⟩ : C.StringCat m P Q R)) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : η = 𝟙 s := (GridString.subsingleton_hom s s).elim _ _
  exact heq_of_eq ((C.stringIncl V).map_id s)

/-- A morphism of equal strings of length one of grids of planes is an identity as soon as it is
one at the edge over the point. -/
theorem heq_id_of_edge {V : Fin 2 → C.Obj 1 P Q}
    (hV : ∀ β, ∃ A : Plane k P Q, (V β).1 = GridData.ofPlane A) {s t : C.StringsWith V}
    (η : s ⟶ t) (e : (⟨V, s⟩ : C.StringCat 1 P Q (Fin 2)) = ⟨V, t⟩)
    (h : HEq ((η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1))
      (𝟙 ((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)))) :
    HEq ((C.stringIncl V).map η) (𝟙 (⟨V, s⟩ : C.StringCat 1 P Q (Fin 2))) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  obtain ⟨A, hA⟩ := hV 0
  obtain ⟨B, hB⟩ := hV 1
  obtain rfl : η = 𝟙 s :=
    GridString.hom_ext_edge (GridHom.app_ext_of_eq_ofPlane hA hB (eq_of_heq h))
  exact heq_of_eq ((C.stringIncl V).map_id s)

/-- A morphism of equal strings that is an identity is one at every edge and colour. -/
theorem heq_id_app {V : R → C.Obj m P Q} {s t : C.StringsWith V} {η : s ⟶ t}
    (e : (⟨V, s⟩ : C.StringCat m P Q R) = ⟨V, t⟩)
    (h : HEq ((C.stringIncl V).map η) (𝟙 (⟨V, s⟩ : C.StringCat m P Q R))) {β γ : R}
    (hh : β ≤ γ) (S : Fin m → Bool) : HEq ((η.app hh).app S) (𝟙 ((s.map hh).hom S)) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : η = 𝟙 s := (C.stringIncl V).map_injective
    ((eq_of_heq h).trans ((C.stringIncl V).map_id s).symm)
  rfl

section Square

variable {V : Fin 2 → C.Obj 1 (Fin 2) (Fin 2)} {s t : C.StringsWith V}

/-- Restrictions of grids of planes are grids of planes. -/
theorem exists_ofPlane_pullback {P' Q' : Type} [Preorder P'] [Preorder Q'] {L : GridData k 1 P Q}
    (hL : ∃ A : Plane k P Q, L = GridData.ofPlane A) (f : P' →o P) (e : Q' →o Q) :
    ∃ A : Plane k P' Q', L.pullback (ColourMap.id 1) f e = GridData.ofPlane A := by
  obtain ⟨A, rfl⟩ := hL
  exact ⟨_, GridData.pullback_id_ofPlane A f e⟩

/-- A morphism between strings of length one of squares on one colour with the same faces fixes
the ends as soon as its icon of planes restricts to identities on the four sides. -/
theorem fixesEnds_of_edge (hV : ∀ β, ∃ A : Plane k (Fin 2) (Fin 2), (V β).1 = GridData.ofPlane A)
    (η : s ⟶ t)
    (hP : ∀ i, ((stringDiagram C).restrP 1 (SimplexCategory.δ i) 1 1).obj ⟨V, s⟩ =
      ((stringDiagram C).restrP 1 (SimplexCategory.δ i) 1 1).obj ⟨V, t⟩)
    (hQ : ∀ i, ((stringDiagram C).restrQ 1 1 (SimplexCategory.δ i) 1).obj ⟨V, s⟩ =
      ((stringDiagram C).restrQ 1 1 (SimplexCategory.δ i) 1).obj ⟨V, t⟩)
    (hS : ∀ i, ((stringDiagram C).restrS 1 1 1 (SimplexCategory.δ i)).obj ⟨V, s⟩ =
      ((stringDiagram C).restrS 1 1 1 (SimplexCategory.δ i)).obj ⟨V, t⟩)
    (eP : ∀ i : Fin 2, HEq
      ((PlaneHom.restrictFunctor (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id).map
        ((η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)))
      (𝟙 (((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)).restrict
        (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id)))
    (eQ : ∀ i : Fin 2, HEq
      ((PlaneHom.restrictFunctor OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom).map
        ((η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)))
      (𝟙 (((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)).restrict
        OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom))) :
    FixesEnds (G := stringDiagram C) ((C.stringIncl V).map η) := by
  refine ⟨fun i ↦ ⟨hP i, eq_eqToHom_of_heq_id _ ?_⟩, fun i ↦ ⟨hQ i, eq_eqToHom_of_heq_id _ ?_⟩,
    fun i ↦ ⟨hS i, eq_eqToHom_of_heq_id _ ?_⟩⟩
  · exact heq_id_of_edge (fun β ↦ exists_ofPlane_pullback (hV β) _ _) _ (hP i) (eP i)
  · exact heq_id_of_edge (fun β ↦ exists_ofPlane_pullback (hV β) _ _) _ (hQ i) (eQ i)
  · exact heq_id_of_subsingleton (R := Fin 1) _ (hS i)

/-- A morphism fixing the ends of the first direction restricts to identities on those sides. -/
theorem heq_id_side_of_fixesP {η : s ⟶ t}
    (h : FixesP (G := stringDiagram C) ((C.stringIncl V).map η)) (i : Fin 2) :
    HEq ((PlaneHom.restrictFunctor (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id).map
        ((η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)))
      (𝟙 (((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)).restrict
        (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id)) := by
  obtain ⟨e, he⟩ := h i
  exact heq_id_app e (heq_id_of_eq_eqToHom he) (Fin.zero_le (1 : Fin 2)) (fullColour 1)

/-- A morphism fixing the ends of the second direction restricts to identities on those sides. -/
theorem heq_id_side_of_fixesQ {η : s ⟶ t}
    (h : FixesQ (G := stringDiagram C) ((C.stringIncl V).map η)) (i : Fin 2) :
    HEq ((PlaneHom.restrictFunctor OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom).map
        ((η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)))
      (𝟙 (((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)).restrict
        OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom)) := by
  obtain ⟨e, he⟩ := h i
  exact heq_id_app e (heq_id_of_eq_eqToHom he) (Fin.zero_le (1 : Fin 2)) (fullColour 1)

/-- Strings of length one between two squares of planes with the same faces whose edges are
isomorphic over the point by an icon fixing the four sides are isomorphic by a morphism fixing the
ends. -/
theorem exists_iso_fixesEnds {A B : Plane k (Fin 2) (Fin 2)} (hA : (V 0).1 = GridData.ofPlane A)
    (hB : (V 1).1 = GridData.ofPlane B)
    (hP : ∀ i, ((stringDiagram C).restrP 1 (SimplexCategory.δ i) 1 1).obj ⟨V, s⟩ =
      ((stringDiagram C).restrP 1 (SimplexCategory.δ i) 1 1).obj ⟨V, t⟩)
    (hQ : ∀ i, ((stringDiagram C).restrQ 1 1 (SimplexCategory.δ i) 1).obj ⟨V, s⟩ =
      ((stringDiagram C).restrQ 1 1 (SimplexCategory.δ i) 1).obj ⟨V, t⟩)
    (hS : ∀ i, ((stringDiagram C).restrS 1 1 1 (SimplexCategory.δ i)).obj ⟨V, s⟩ =
      ((stringDiagram C).restrS 1 1 1 (SimplexCategory.δ i)).obj ⟨V, t⟩)
    (u : (s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1) ≅
      (t.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1))
    (eP : ∀ i : Fin 2, HEq
      ((PlaneHom.restrictFunctor (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id).map u.hom)
      (𝟙 (((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)).restrict
        (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id)))
    (eQ : ∀ i : Fin 2, HEq
      ((PlaneHom.restrictFunctor OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom).map u.hom)
      (𝟙 (((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)).restrict
        OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom))) :
    ∃ e : (⟨V, s⟩ : C.StringCat 1 (Fin 2) (Fin 2) (Fin 2)) ≅ ⟨V, t⟩,
      FixesEnds (G := stringDiagram C) e.hom := by
  obtain ⟨i, hi⟩ : ∃ i : s ≅ t,
      (i.hom.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1) = u.hom := by
    obtain ⟨w, hw⟩ := GridHom.exists_iso_of_eq_ofPlane hA hB u
    obtain ⟨η, hη⟩ := GridString.exists_hom_edge w.hom (GridHom.isIsoDiag_of_isIso _)
    obtain ⟨θ, hθ⟩ := GridString.exists_hom_edge w.inv (GridHom.isIsoDiag_of_isIso _)
    refine ⟨⟨η, θ, GridString.hom_ext_edge ?_, GridString.hom_ext_edge ?_⟩,
      (congrArg (fun v : GridHom.Icon _ _ ↦ v.app (fullColour 1)) hη).trans hw⟩
    · change η.app _ ≫ θ.app _ = 𝟙 _
      rw [hη, hθ, w.hom_inv_id]
    · change θ.app _ ≫ η.app _ = 𝟙 _
      rw [hη, hθ, w.inv_hom_id]
  refine ⟨(C.stringIncl V).mapIso i, fixesEnds_of_edge (fun β ↦ ?_) i.hom hP hQ hS ?_ ?_⟩
  · fin_cases β
    exacts [⟨A, hA⟩, ⟨B, hB⟩]
  · exact fun j ↦ by rw [hi]; exact eP j
  · exact fun j ↦ by rw [hi]; exact eQ j

end Square

end GridCondition

end BraidedDualizability.BrTensModel

end
