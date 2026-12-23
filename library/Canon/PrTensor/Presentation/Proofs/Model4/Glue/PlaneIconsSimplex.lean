import Canon.PrTensor.Presentation.Proofs.Model4.Glue.PlaneIcons

/-!
# Gluing icons of morphisms of planes on simplices

Icons between morphisms of planes on `[a + 1]` in the first direction are determined by their
restrictions to the front `[a]` and to the last edge, and two icons agreeing at vertex `a` come
from one.

## Main results

* `PlaneHom.simplex_glue_hom_ext`, `PlaneHom.exists_simplex_glue_icon`.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace PlaneHom

section Twice

variable {P P₁ P₂ R : Type} [Preorder P] [Preorder P₁] [Preorder P₂] [Preorder R] {f₁ : P₁ →o P}
  {g₁ : R →o P₁} {f₂ : P₂ →o P} {g₂ : R →o P₂}

/-- Icons restricted along two paths with equal composites are equal. -/
theorem heq_map_twice (e : f₁.comp g₁ = f₂.comp g₂) {A B : Plane k P Q} {F G : PlaneHom A B}
    (η : F ⟶ G) :
    HEq ((restrictFunctor g₁ OrderHom.id).map ((restrictFunctor f₁ OrderHom.id).map η))
      ((restrictFunctor g₂ OrderHom.id).map ((restrictFunctor f₂ OrderHom.id).map η)) := by
  obtain ⟨hP, hH⟩ := restrict_twice (k := k) (Q := Q) e
  refine icon_heq_of_heq (hP A) (hP B) (hH F) (hH G) fun p q g ↦ ?_
  have key : ∀ (φ φ' : R →o P), φ = φ' → HEq ((CollageHom.restrictFunctor φ).map (η.app p q g))
      ((CollageHom.restrictFunctor φ').map (η.app p q g)) := by
    intro φ φ' hφ
    subst hφ
    rfl
  exact key _ _ e

/-- Icons between restrictions along two paths with equal composites correspond. -/
theorem exists_icon_twice {A B : Plane k P Q} {F G : PlaneHom A B}
    (e : f₁.comp g₁ = f₂.comp g₂)
    (η : (F.restrict f₁ OrderHom.id).restrict g₁ OrderHom.id ⟶
      (G.restrict f₁ OrderHom.id).restrict g₁ OrderHom.id) :
    ∃ θ : (F.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id ⟶
      (G.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id, HEq θ η := by
  obtain ⟨hP, hH⟩ := restrict_twice (k := k) (Q := Q) e
  obtain ⟨θ, hθ⟩ := exists_icon_heq (hP A) (hP B) (hH F) (hH G) η
  exact ⟨θ, hθ⟩

/-- Icons between restrictions along two paths with equal composites which are equal agree on
every box. -/
theorem heq_icon_app_twice {A B : Plane k P Q} {F G : PlaneHom A B}
    (e : f₁.comp g₁ = f₂.comp g₂)
    {η : (F.restrict f₁ OrderHom.id).restrict g₁ OrderHom.id ⟶
      (G.restrict f₁ OrderHom.id).restrict g₁ OrderHom.id}
    {θ : (F.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id ⟶
      (G.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id}
    (h : HEq η θ) (p q : Q) (g : p ≤ q) (i j : R) (hij : i ≤ j) :
    HEq ((η.app p q g).app i j hij) ((θ.app p q g).app i j hij) := by
  obtain ⟨hP, hH⟩ := restrict_twice (k := k) (Q := Q) e
  exact heq_app_of_heq (hP A) (hP B) (hH F) (hH G) h p q g i j hij

/-- An icon whose restriction along one path is the restriction of a given icon along another
path with the same composite restricts to the given one after the latter. -/
theorem restrict_eq_of_heq {A B : Plane k P Q} {F G : PlaneHom A B} {η : F ⟶ G}
    (e : f₁.comp g₁ = f₂.comp g₂)
    {v : F.restrict f₁ OrderHom.id ⟶ G.restrict f₁ OrderHom.id}
    {w : (F.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id ⟶
      (G.restrict f₂ OrderHom.id).restrict g₂ OrderHom.id}
    (hw : (restrictFunctor g₂ OrderHom.id).map ((restrictFunctor f₂ OrderHom.id).map η) = w)
    (hv : HEq w ((restrictFunctor g₁ OrderHom.id).map v)) :
    (restrictFunctor g₁ OrderHom.id).map ((restrictFunctor f₁ OrderHom.id).map η) =
      (restrictFunctor g₁ OrderHom.id).map v :=
  eq_of_heq ((heq_map_twice e η).trans ((heq_of_eq hw).trans hv))

end Twice

variable {a : ℕ} {A B : Plane k (Fin (a + 2)) Q} {F G : PlaneHom A B}
  (hA : ∀ p q g, (A.row p q g).IsMoritaDiagram)

include hA

/-- Icons on `[a + 1]` are equal if they agree on the front and on the last edge. -/
theorem simplex_glue_hom_ext {η θ : F ⟶ G}
    (h₁ : (restrictFunctor (frontPoints a) OrderHom.id).map η =
      (restrictFunctor (frontPoints a) OrderHom.id).map θ)
    (h₂ : (restrictFunctor (backPoints a) OrderHom.id).map η =
      (restrictFunctor (backPoints a) OrderHom.id).map θ) : η = θ := by
  have eo : (ofSpinePoints a).comp (Tail.oldPoints (Fin a)) =
    (frontPoints a).comp (ofTopLast a) := rfl
  have hold (ζ : F ⟶ G) := heq_map_twice eo ζ
  have hlast (ζ : F ⟶ G) := heq_map_twice (ofSpinePoints_lastPoints a) ζ
  exact (bijective_restrictFunctor_map (f := ofSpinePoints a) (f' := spinePoints a)
    (e := OrderHom.id) (e' := OrderHom.id) (ofSpinePoints_spinePoints a)
    (spinePoints_ofSpinePoints a) rfl rfl).1
    (glue_hom_ext (fun p q g ↦ (hA p q g).restrict _ _)
      (eq_of_heq ((hold η).trans
        ((heq_of_eq (congrArg (restrictFunctor (ofTopLast a) OrderHom.id).map h₁)).trans
          (hold θ).symm)))
      (eq_of_heq ((hlast η).trans
        ((heq_of_eq (congrArg (restrictFunctor ofEdgePoints OrderHom.id).map h₂)).trans
          (hlast θ).symm))))

/-- Icons on the front and on the last edge which agree at vertex `a` come from one. -/
theorem exists_simplex_glue_icon
    (u : F.restrict (frontPoints a) OrderHom.id ⟶ G.restrict (frontPoints a) OrderHom.id)
    (v : F.restrict (backPoints a) OrderHom.id ⟶ G.restrict (backPoints a) OrderHom.id)
    (h : HEq ((restrictFunctor (lastVertexPoint a) OrderHom.id).map u)
      ((restrictFunctor firstVertexPoint OrderHom.id).map v)) :
    ∃ η : F ⟶ G, (restrictFunctor (frontPoints a) OrderHom.id).map η = u ∧
      (restrictFunctor (backPoints a) OrderHom.id).map η = v := by
  have e := ofSpinePoints_lastPoints a
  have e' : (frontPoints a).comp (ofTopLast a) =
    (ofSpinePoints a).comp (Tail.oldPoints (Fin a)) := rfl
  obtain ⟨v₀, hv₀⟩ := exists_icon_twice (F := F) (G := G) e.symm
    ((restrictFunctor ofEdgePoints OrderHom.id).map v)
  obtain ⟨u₀, hu₀⟩ := exists_icon_twice (F := F) (G := G) e'
    ((restrictFunctor (ofTopLast a) OrderHom.id).map u)
  have hj : ∀ p q g, HEq ((u₀.app p q g).app (⊤ : WithTop (Fin a)) ⊤ le_rfl)
      ((v₀.app p q g).app CollageHom.firstLast CollageHom.firstLast le_rfl) := fun p q g ↦ by
    have hu₁ := heq_icon_app_twice e'.symm hu₀ p q g (⊤ : WithTop (Fin a)) ⊤ le_rfl
    have hmid := heq_icon_app_twice (frontPoints_lastVertexPoint a) h p q g 0 0 le_rfl
    have hv₁ := heq_icon_app_twice e hv₀ p q g CollageHom.firstLast CollageHom.firstLast le_rfl
    exact hu₁.trans (hmid.trans hv₁.symm)
  obtain ⟨η₀, h₁, h₂⟩ := exists_glue_icon (A := A.restrict (ofSpinePoints a) OrderHom.id)
    (B := B.restrict (ofSpinePoints a) OrderHom.id) (F := F.restrict (ofSpinePoints a) OrderHom.id)
    (G := G.restrict (ofSpinePoints a) OrderHom.id) (fun p q g ↦ (hA p q g).restrict _ _)
    u₀ v₀ hj
  obtain ⟨η, hη⟩ := (bijective_restrictFunctor_map (F := F) (G := G) (f := ofSpinePoints a)
    (f' := spinePoints a) (e := OrderHom.id) (e' := OrderHom.id) (ofSpinePoints_spinePoints a)
    (spinePoints_ofSpinePoints a) rfl rfl).2 η₀
  subst hη
  refine ⟨η, ?_, ?_⟩
  · refine (bijective_restrictFunctor_map (f := ofTopLast a) (f' := topLast a) (e := OrderHom.id)
      (e' := OrderHom.id) (ofTopLast_comp_topLast a) (topLast_ofTopLast a) rfl rfl).1 ?_
    exact restrict_eq_of_heq (v := u) (w := u₀) e' h₁ hu₀
  · refine (bijective_restrictFunctor_map (f := ofEdgePoints) (f' := edgePoints)
      (e := OrderHom.id) (e' := OrderHom.id) ofEdgePoints_comp_edgePoints
      edgePoints_ofEdgePoints rfl rfl).1 ?_
    exact restrict_eq_of_heq (v := v) (w := v₀) e.symm h₂ hv₀

/-- Invertibility on degenerate boxes is checked on the front and on the last edge. -/
theorem isIsoDiag_of_simplex_sides {η : F ⟶ G}
    (h₁ : IsIsoDiag ((restrictFunctor (frontPoints a) OrderHom.id).map η))
    (h₂ : IsIsoDiag ((restrictFunctor (backPoints a) OrderHom.id).map η)) : IsIsoDiag η := by
  refine (isIsoDiag_restrict_iff (f := ofSpinePoints a) (f' := spinePoints a)
    (e := OrderHom.id) (e' := OrderHom.id) (ofSpinePoints_spinePoints a) rfl η).1 ?_
  have eo : (ofSpinePoints a).comp (Tail.oldPoints (Fin a)) =
    (frontPoints a).comp (ofTopLast a) := rfl
  obtain ⟨hP, hH⟩ := restrict_twice (k := k) (Q := Q) eo
  obtain ⟨hP', hH'⟩ := restrict_twice (k := k) (Q := Q) (ofSpinePoints_lastPoints a)
  exact isIsoDiag_of_sides (fun p ↦ (hA p p le_rfl).restrict _ _) _
    (isIsoDiag_of_heq (hP A).symm (hP B).symm (hH F).symm (hH G).symm (heq_map_twice eo η).symm
      (h₁.restrict (ofTopLast a) OrderHom.id))
    (isIsoDiag_of_heq (hP' A).symm (hP' B).symm (hH' F).symm (hH' G).symm
      (heq_map_twice (ofSpinePoints_lastPoints a) η).symm
      (h₂.restrict ofEdgePoints OrderHom.id))

end PlaneHom

end BraidedDualizability.BrTensModel

end
