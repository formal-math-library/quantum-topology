import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtIcons
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.FrameIcon

/-!
# Gluing icons of morphisms of planes

An icon between morphisms of planes on two added top elements is determined by its restrictions
to the old points and to the two last points, and two icons which agree at the shared point come
from one; it is invertible on degenerate boxes if both are. Renamed, this is gluing on `[a + 1]`.

## Main results

* `PlaneHom.glue_hom_ext`, `PlaneHom.exists_glue_icon`: uniqueness and existence.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q I : Type} [Preorder Q] [Preorder I]

namespace PlaneHom

variable {A B : Plane k (WithTop (WithTop I)) Q} {F G : PlaneHom A B}
  (hA : ∀ p q g, (A.row p q g).IsMoritaDiagram)

include hA

/-- Icons with equal restrictions to the old points and to the two last points are equal. -/
theorem glue_hom_ext {η θ : F ⟶ G}
    (h₁ : (restrictFunctor (Tail.oldPoints I) OrderHom.id).map η =
      (restrictFunctor (Tail.oldPoints I) OrderHom.id).map θ)
    (h₂ : (restrictFunctor (Tail.lastPoints I) OrderHom.id).map η =
      (restrictFunctor (Tail.lastPoints I) OrderHom.id).map θ) : η = θ :=
  hom_ext fun p q g ↦ CollageHom.glue_hom_ext (hA p q g)
    (congrArg (fun ζ : F.restrict (Tail.oldPoints I) OrderHom.id ⟶
      G.restrict (Tail.oldPoints I) OrderHom.id ↦ ζ.app p q g) h₁)
    (congrArg (fun ζ : F.restrict (Tail.lastPoints I) OrderHom.id ⟶
      G.restrict (Tail.lastPoints I) OrderHom.id ↦ ζ.app p q g) h₂)

/-- Icons on the old points and on the two last points which are equal at the shared point are
restrictions of one icon. -/
theorem exists_glue_icon
    (u : F.restrict (Tail.oldPoints I) OrderHom.id ⟶ G.restrict (Tail.oldPoints I) OrderHom.id)
    (v : F.restrict (Tail.lastPoints I) OrderHom.id ⟶
      G.restrict (Tail.lastPoints I) OrderHom.id)
    (h : ∀ p q g, HEq ((u.app p q g).app (⊤ : WithTop I) ⊤ le_rfl)
      ((v.app p q g).app CollageHom.firstLast CollageHom.firstLast le_rfl)) :
    ∃ η : F ⟶ G, (restrictFunctor (Tail.oldPoints I) OrderHom.id).map η = u ∧
      (restrictFunctor (Tail.lastPoints I) OrderHom.id).map η = v := by
  obtain ⟨app, happ⟩ := exists_glued_icon_rows hA u v h
  have hu : ∀ p q g (x y : WithTop I) (e : x ≤ y),
      (app p q g).app (some x) (some y) (WithTop.coe_le_coe.2 e) = (u.app p q g).app x y e :=
    fun p q g x y e ↦ congrArg (fun t ↦ CollageHom.Icon.app t x y e) (happ p q g).1
  have hv : ∀ p q g (x y : WithTop PUnit.{1}) (e : x ≤ y),
      (app p q g).app _ _ ((Tail.lastPoints I).monotone e) = (v.app p q g).app x y e :=
    fun p q g x y e ↦ congrArg (fun t ↦ CollageHom.Icon.app t x y e) (happ p q g).2
  have square : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : WithTop (WithTop I)} (e : i ≤ j),
      IconSquare (F.prodHom g g') (G.prodHom g g') (app p q g) (app q r g')
        (app p r (g.trans g')) e := by
    intro p q r g g'
    have old : ∀ {x y : WithTop I} (e : x ≤ y),
        IconSquare (F.prodHom g g') (G.prodHom g g') (app p q g) (app q r g')
          (app p r (g.trans g')) (i := some x) (j := some y) (WithTop.coe_le_coe.2 e) :=
      fun {x y} e X Y ↦ by
        rw [hu p q g x y e, hu q r g' x y e, hu p r (g.trans g') x y e]
        exact u.vμ_comm g g' e X Y
    have last : ∀ {x y : WithTop PUnit.{1}} (e : x ≤ y),
        IconSquare (F.prodHom g g') (G.prodHom g g') (app p q g) (app q r g')
          (app p r (g.trans g')) ((Tail.lastPoints I).monotone e) := fun {x y} e X Y ↦ by
      rw [hv p q g x y e, hv q r g' x y e, hv p r (g.trans g') x y e]
      exact v.vμ_comm g g' e X Y
    intro i j e
    exact match i, j, e with
      | some x, some y, e => old (WithTop.coe_le_coe.1 e)
      | some x, none, _ =>
        icon_product_of_parts (F.prodHom g g') (G.prodHom g g') _ _ _ _ _
          ((hA p q g).universal (i := (x : WithTop (WithTop I)))
            (j := ((⊤ : WithTop I) : WithTop (WithTop I))) (l := ⊤)
            (WithTop.coe_le_coe.2 le_top) le_top)
          ((hA q r g').universal (i := (x : WithTop (WithTop I)))
            (j := ((⊤ : WithTop I) : WithTop (WithTop I))) (l := ⊤)
            (WithTop.coe_le_coe.2 le_top) le_top)
          (old le_top) (last (x := CollageHom.firstLast) (y := ⊤) le_top)
      | none, none, _ => last (x := ⊤) (y := ⊤) le_rfl
      | none, some y, e => absurd e (WithTop.not_top_le_coe y)
  have point : ∀ (p : Q) {i j : WithTop (WithTop I)} (e : i ≤ j),
      (F.vε p e).hom ≫ ((app p p le_rfl).app i j e).app ((A.vpoint p).cell i j e) =
        (G.vε p e).hom := by
    intro p
    have old : ∀ {x y : WithTop I} (e : x ≤ y),
        (F.vε p (i := some x) (j := some y) (WithTop.coe_le_coe.2 e)).hom ≫
            ((app p p le_rfl).app (some x) (some y) (WithTop.coe_le_coe.2 e)).app
              ((A.vpoint p).cell (some x) (some y) (WithTop.coe_le_coe.2 e)) =
          (G.vε p (WithTop.coe_le_coe.2 e)).hom := fun {x y} e ↦ by
      rw [hu p p le_rfl x y e]
      exact u.vε_comm p e
    have last : ∀ {x y : WithTop PUnit.{1}} (e : x ≤ y),
        (F.vε p ((Tail.lastPoints I).monotone e)).hom ≫
            ((app p p le_rfl).app _ _ ((Tail.lastPoints I).monotone e)).app
              ((A.vpoint p).cell _ _ ((Tail.lastPoints I).monotone e)) =
          (G.vε p ((Tail.lastPoints I).monotone e)).hom := fun {x y} e ↦ by
      rw [hv p p le_rfl x y e]
      exact v.vε_comm p e
    intro i j e
    exact match i, j, e with
      | some x, some y, e => old (WithTop.coe_le_coe.1 e)
      | some x, none, _ =>
        icon_point_of_parts (o := A.vpoint p) (o' := B.vpoint p) (app p p le_rfl)
          (fun _ _ e ↦ F.vε p e) (fun _ _ e ↦ G.vε p e)
          (WithTop.coe_le_coe.2 le_top) le_top (F.vε_comp p _ _) (G.vε_comp p _ _)
          (old le_top) (last (x := CollageHom.firstLast) (y := ⊤) le_top)
      | none, none, _ => last (x := ⊤) (y := ⊤) le_rfl
      | none, some y, e => absurd e (WithTop.not_top_le_coe y)
  exact ⟨{ app := app
           vμ_comm := fun {p q r} g g' {i j} e X Y ↦ square g g' e X Y
           vε_comm := point },
    hom_ext fun p q g ↦ (happ p q g).1, hom_ext fun p q g ↦ (happ p q g).2⟩

end PlaneHom

end BraidedDualizability.BrTensModel

end
