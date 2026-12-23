import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneIcon
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.FrameRename

/-!
# The frame of gluing icons of morphisms of planes

Restriction along renamings is bijective on icons and keeps invertibility on degenerate boxes.
Icons on the old points and on the two last points which agree at the shared point have glued
rows, and the glued icon is invertible on degenerate boxes if both parts are, as invertibility
passes through universal compositions.

## Main results

* `isIso_app_of_through`: invertibility through a universal composition.
* `PlaneHom.bijective_restrictFunctor_map`: renaming is bijective on icons.
* `PlaneHom.exists_glued_icon_rows`: the rows of a glued icon.
* `PlaneHom.isIsoDiag_of_sides`: invertibility of a glued icon on degenerate boxes.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q P' Q' I : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] [Preorder I]

section Through

open TensModel.CollageHom PairPresentation

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

variable {B B' : Collage k P} {F G : CollageHom B B'} {i p q : P} {h : i ≤ p} {h' : p ≤ q}

/-- An icon invertible on both sides of a universal composition is invertible on it. -/
theorem isIso_app_of_through (hu : (B.balanced h h').IsBalancedDeligneKellyProduct) (η : F ⟶ G)
    (h₁ : ∀ W, IsIso ((η.app i p h).app W)) (h₂ : ∀ n, IsIso ((η.app p q h').app n))
    (X : B.Cell i q (h.trans h')) : IsIso ((η.app i q (h.trans h')).app X) := by
  have hpure : ∀ W n, IsIso ((η.app i q (h.trans h')).app (B.mul h h' W n)) := fun W n ↦ by
    have := h₁ W
    have := h₂ n
    have e := η.μ_comm h h' W n
    have : IsIso ((F.μ h h' W n).hom ≫ (η.app i q (h.trans h')).app (B.mul h h' W n)) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_left (F.μ h h' W n).hom _
  obtain ⟨e, he⟩ := hu.exists_natIso (F.cocontinuous i q (h.trans h'))
    (G.cocontinuous i q (h.trans h')) (fun m n ↦ (η.app i q (h.trans h')).app (B.mul h h' m n))
    (fun f n ↦ (η.app i q (h.trans h')).naturality _)
    (fun m _ _ g ↦ (η.app i q (h.trans h')).naturality _)
    (fun m c n ↦ (η.app i q (h.trans h')).naturality _) hpure
  have : η.app i q (h.trans h') = e.hom :=
    hu.natTrans_ext (F.cocontinuous i q _) (G.cocontinuous i q _) fun m n ↦ (he m n).symm
  rw [this]
  infer_instance

end Through

namespace PlaneHom

section Transport

variable {A B A' B' : Plane k P Q} {F G : PlaneHom A B} {F' G' : PlaneHom A' B'}
  (hA : A = A') (hB : B = B') (hF : HEq F F') (hG : HEq G G')

include hA hB hF hG

/-- Icons between equal morphisms of equal planes correspond. -/
theorem exists_icon_heq (η : F ⟶ G) : ∃ θ : F' ⟶ G', HEq θ η := by
  subst hA hB
  cases hF
  cases hG
  exact ⟨η, HEq.rfl⟩

/-- Equal icons between equal morphisms of equal planes agree on every box. -/
theorem heq_app_of_heq {η : F ⟶ G} {θ : F' ⟶ G'} (h : HEq η θ) (p q : Q) (g : p ≤ q) (i j : P)
    (hij : i ≤ j) : HEq ((η.app p q g).app i j hij) ((θ.app p q g).app i j hij) := by
  subst hA hB
  cases hF
  cases hG
  cases h
  rfl

/-- Restriction keeps equality of icons between equal morphisms of equal planes. -/
theorem heq_map_of_heq {η : F ⟶ G} {θ : F' ⟶ G'} (h : HEq η θ) (f : P' →o P) (e : Q' →o Q) :
    HEq ((restrictFunctor f e).map η) ((restrictFunctor f e).map θ) := by
  subst hA hB
  cases hF
  cases hG
  cases h
  rfl

/-- Invertibility on degenerate boxes passes to an equal icon. -/
theorem isIsoDiag_of_heq {η : F ⟶ G} {θ : F' ⟶ G'} (h : HEq η θ) (hd : IsIsoDiag η) :
    IsIsoDiag θ := by
  subst hA hB
  cases hF
  cases hG
  cases h
  exact hd

end Transport

variable {A B : Plane k P Q} {F G : PlaneHom A B} {f : P' →o P} {f' : P →o P'} {e : Q' →o Q}
  {e' : Q →o Q'}

/-- Icons restricted along maps inverse on one side are given back. -/
theorem heq_restrictFunctor_map_inverse (hf : f.comp f' = OrderHom.id)
    (he : e.comp e' = OrderHom.id) {A B : Plane k P Q} {F G : PlaneHom A B} (η : F ⟶ G) :
    HEq ((restrictFunctor f' e').map ((restrictFunctor f e).map η)) η := by
  obtain ⟨hP, hH⟩ := restrict_restrict_inverse (k := k) hf he
  refine icon_heq_of_heq (hP A) (hP B) (hH F) (hH G) fun p q g ↦ ?_
  have key : ∀ (φ : P →o P) (ψ : Q →o Q), φ = OrderHom.id → ψ = OrderHom.id →
      HEq ((CollageHom.restrictFunctor φ).map (η.app (ψ p) (ψ q) (ψ.monotone g)))
        (η.app p q g) := by
    intro φ ψ hφ hψ
    subst hφ hψ
    rfl
  exact key _ _ hf he

/-- Restriction along monotone maps inverse to one another is bijective on icons. -/
theorem bijective_restrictFunctor_map (hf : f.comp f' = OrderHom.id)
    (hf' : f'.comp f = OrderHom.id) (he : e.comp e' = OrderHom.id)
    (he' : e'.comp e = OrderHom.id) :
    Function.Bijective fun η : F ⟶ G ↦ (restrictFunctor f e).map η := by
  obtain ⟨hP, hH⟩ := restrict_restrict_inverse (k := k) hf he
  refine ⟨fun η θ h ↦ eq_of_heq ((heq_restrictFunctor_map_inverse hf he η).symm.trans
    ((heq_of_eq (congrArg (fun ζ ↦ (restrictFunctor f' e').map ζ) h)).trans
      (heq_restrictFunctor_map_inverse hf he θ))), fun η' ↦ ?_⟩
  obtain ⟨η, hη⟩ :=
    exists_icon_heq (hP A) (hP B) (hH F) (hH G) ((restrictFunctor f' e').map η')
  exact ⟨η, eq_of_heq ((heq_map_of_heq (hP A).symm (hP B).symm (hH F).symm (hH G).symm hη f e).trans
    (heq_restrictFunctor_map_inverse hf' he' η'))⟩

/-- Along monotone maps inverse to one another, invertibility on degenerate boxes is reflected. -/
theorem isIsoDiag_restrict_iff (hf : f.comp f' = OrderHom.id) (he : e.comp e' = OrderHom.id)
    (η : F ⟶ G) : IsIsoDiag ((restrictFunctor f e).map η) ↔ IsIsoDiag η := by
  obtain ⟨hP, hH⟩ := restrict_restrict_inverse (k := k) hf he
  exact ⟨fun h ↦ isIsoDiag_of_heq (hP A) (hP B) (hH F) (hH G)
      (heq_restrictFunctor_map_inverse hf he η) (h.restrict f' e'),
    fun h ↦ h.restrict f e⟩

variable {A B : Plane k (WithTop (WithTop I)) Q} {F G : PlaneHom A B}

/-- The rows of icons on the old and on the two last points which are equal over the shared point
glue. -/
theorem exists_glued_icon_rows (hA : ∀ p q g, (A.row p q g).IsMoritaDiagram)
    (u : F.restrict (Tail.oldPoints I) OrderHom.id ⟶ G.restrict (Tail.oldPoints I) OrderHom.id)
    (v : F.restrict (Tail.lastPoints I) OrderHom.id ⟶
      G.restrict (Tail.lastPoints I) OrderHom.id)
    (h : ∀ p q g, HEq ((u.app p q g).app (⊤ : WithTop I) ⊤ le_rfl)
      ((v.app p q g).app CollageHom.firstLast CollageHom.firstLast le_rfl)) :
    ∃ η : ∀ p q g, F.row p q g ⟶ G.row p q g, ∀ p q g,
      (CollageHom.restrictFunctor (Tail.oldPoints I)).map (η p q g) = u.app p q g ∧
        (CollageHom.restrictFunctor (Tail.lastPoints I)).map (η p q g) = v.app p q g := by
  choose η hη using fun p q g ↦ CollageHom.exists_glue_icon (hA p q g) (u.app p q g) (v.app p q g)
    fun X ↦ congrArg (fun t ↦ t.app X) (eq_of_heq (h p q g))
  exact ⟨η, hη⟩

/-- An icon is invertible on degenerate boxes if its restrictions to the old and to the two last
points are. -/
theorem isIsoDiag_of_sides (hA : ∀ p, (A.row p p le_rfl).IsMoritaDiagram) (η : F ⟶ G)
    (hold : IsIsoDiag ((restrictFunctor (Tail.oldPoints I) OrderHom.id).map η))
    (hlast : IsIsoDiag ((restrictFunctor (Tail.lastPoints I) OrderHom.id).map η)) :
    IsIsoDiag η where
  row g i X := match i with
    | some x => hold.row g x X
    | none => hlast.row g ⊤ X
  col p i j h X :=
    match i, j, h with
    | some x, some y, h => hold.col p (i := x) (j := y) (WithTop.coe_le_coe.1 h) X
    | some x, none, _ =>
      isIso_app_of_through ((hA p).universal (i := (x : WithTop (WithTop I)))
          (j := ((⊤ : WithTop I) : WithTop (WithTop I))) (l := ⊤)
          (WithTop.coe_le_coe.2 le_top) le_top) (η.app p p le_rfl)
        (fun W ↦ hold.col p (i := x) (j := ⊤) le_top W)
        (fun n ↦ hlast.col p (i := CollageHom.firstLast) (j := ⊤) le_top n) X
    | none, none, _ => hlast.col p (i := ⊤) (j := ⊤) le_rfl X
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)

end PlaneHom

end BraidedDualizability.BrTensModel

end
