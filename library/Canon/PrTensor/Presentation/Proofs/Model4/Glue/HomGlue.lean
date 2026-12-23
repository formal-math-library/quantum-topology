import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtHom
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.FrameRename
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.PointHom
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductHom
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductHomEquivalence

/-!
# Gluing morphisms of planes

On two added top elements, morphisms of planes over the old points and over the two last points
which are equal at the shared point are restrictions of one morphism: the rows glue, so do the
comparisons of compositions and of units along the second direction, and their laws hold on a
crossing box because they hold on its two parts.

## Main results

* `forall_boxes_of_parts`: a property of boxes from the old, the last and the crossing ones.
* `PlaneHom.exists_glue_planeHom`: the glued morphism.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q I : Type} [Preorder Q] [Preorder I]

/-- A property of the boxes on two added top elements holds everywhere if it holds on those of the
old points and of the two last points and passes to a crossing box from its two parts. -/
theorem forall_boxes_of_parts {M : ∀ {i j : WithTop (WithTop I)}, i ≤ j → Prop}
    (old : ∀ {x y : WithTop I} (e : x ≤ y), M (WithTop.coe_le_coe.2 e))
    (last : ∀ {x y : WithTop PUnit.{1}} (e : x ≤ y), M ((Tail.lastPoints I).monotone e))
    (cross : ∀ (x : WithTop I) (h : (x : WithTop (WithTop I)) ≤ CollageHom.junction I)
      (h' : CollageHom.junction I ≤ ⊤), M h → M h' → M (h.trans h'))
    {i j : WithTop (WithTop I)} (h : i ≤ j) : M h :=
  match i, j, h with
  | some _, some _, h => old (WithTop.coe_le_coe.1 h)
  | some x, none, _ =>
    cross x (WithTop.coe_le_coe.2 le_top) le_top (old le_top)
      (last (x := CollageHom.firstLast) (y := ⊤) le_top)
  | none, none, _ => last (x := ⊤) (y := ⊤) le_rfl
  | none, some y, h => absurd h (WithTop.not_top_le_coe y)

namespace PlaneHom

variable {A B : Plane k (WithTop (WithTop I)) Q}

/-- Morphisms on the old and on the two last points whose rows are restrictions of given rows and
which are equal at the shared point come from a morphism with these rows. -/
theorem exists_glue_planeHom_of_rows (hA : ∀ p q g, (A.row p q g).IsMoritaDiagram)
    (hB : ∀ p, (B.row p p le_rfl).IsMoritaDiagram)
    (F : ∀ p q g, CollageHom (A.row p q g) (B.row p q g))
    (s : PlaneHom (A.restrict (Tail.oldPoints I) OrderHom.id)
      (B.restrict (Tail.oldPoints I) OrderHom.id))
    (t : PlaneHom (A.restrict (Tail.lastPoints I) OrderHom.id)
      (B.restrict (Tail.lastPoints I) OrderHom.id))
    (hs : s.row = fun p q g ↦ (F p q g).restrict (Tail.oldPoints I))
    (ht : t.row = fun p q g ↦ (F p q g).restrict (Tail.lastPoints I))
    (h : s.restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id =
      t.restrict (OrderHom.const PUnit.{1} CollageHom.firstLast) OrderHom.id) :
    ∃ G : PlaneHom A B, G.restrict (Tail.oldPoints I) OrderHom.id = s ∧
      G.restrict (Tail.lastPoints I) OrderHom.id = t := by
  obtain ⟨srow, sμ, sε, se, snl, snr, sc, su, sεc, sεu, sa, slu, sru⟩ := s
  obtain ⟨trow, tμ, tε, te, tnl, tnr, tc, tu, tεc, tεu, ta, tlu, tru⟩ := t
  obtain rfl : srow = fun p q g ↦ (F p q g).restrict (Tail.oldPoints I) := hs
  obtain rfl : trow = fun p q g ↦ (F p q g).restrict (Tail.lastPoints I) := ht
  let s : PlaneHom (A.restrict (Tail.oldPoints I) OrderHom.id)
      (B.restrict (Tail.oldPoints I) OrderHom.id) :=
    ⟨_, sμ, sε, se, snl, snr, sc, su, sεc, sεu, sa, slu, sru⟩
  let t : PlaneHom (A.restrict (Tail.lastPoints I) OrderHom.id)
      (B.restrict (Tail.lastPoints I) OrderHom.id) :=
    ⟨_, tμ, tε, te, tnl, tnr, tc, tu, tεc, tεu, ta, tlu, tru⟩
  choose S hSo hSl using fun p q r (g : p ≤ q) (g' : q ≤ r) ↦
    CollageProductHom.exists_glue (Φ := A.vprod g g') (Φ' := B.vprod g g') (F := F p q g)
      (G := F q r g') (H := F p r (g.trans g')) (hA p q g) (hA q r g')
      (s.prodHom g g') (t.prodHom g g') fun X Y ↦ congrArg Iso.hom
        (eq_of_heq (congr_arg_heq (fun K : PlaneHom
          ((A.restrict (Tail.oldPoints I) OrderHom.id).restrict
            (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id)
          ((B.restrict (Tail.oldPoints I) OrderHom.id).restrict
            (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id) ↦
          K.vμ g g' (i := PUnit.unit) (j := PUnit.unit) le_rfl X Y) h))
  choose c hc hcu hco hcl using fun p ↦
    CollagePoint.exists_glue_comparison (e := B.vpoint p)
      (e' := (A.vpoint p).image (F p p le_rfl))
      (fun i j hij ↦ sε p hij) (fun i j hij ↦ tε p hij)
      (fun hij hjl ↦ sεc p hij hjl) (fun hij hjl ↦ tεc p hij hjl) (sεu p) (tεu p)
      (congrArg Iso.hom (eq_of_heq (congr_arg_heq (fun K : PlaneHom
          ((A.restrict (Tail.oldPoints I) OrderHom.id).restrict
            (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id)
          ((B.restrict (Tail.oldPoints I) OrderHom.id).restrict
            (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id) ↦
          K.vε p (i := PUnit.unit) (j := PUnit.unit) le_rfl) h)))
  have μo : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {x y : WithTop I} (e : x ≤ y) X Y,
      (S p q r g g').iso ((Tail.oldPoints I).monotone e) X Y = sμ g g' e X Y :=
    fun {p q r} g g' {x y} e X Y ↦
      congrArg (fun U ↦ CollageProductHom.iso U e X Y) (hSo p q r g g')
  have μl : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {x y : WithTop PUnit.{1}} (e : x ≤ y) X Y,
      (S p q r g g').iso ((Tail.lastPoints I).monotone e) X Y = tμ g g' e X Y :=
    fun {p q r} g g' {x y} e X Y ↦
      congrArg (fun U ↦ CollageProductHom.iso U e X Y) (hSl p q r g g')
  have εo : ∀ p {x y : WithTop I} (e : x ≤ y), c p _ _ (WithTop.coe_le_coe.2 e) = sε p e :=
    fun p {x y} e ↦ hco p x y e
  have hmap : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : WithTop (WithTop I)} (hij : i ≤ j)
      (X : B.Cell i j hij p q g) {Y Y' : B.Cell i j hij q r g'} (f : Y ⟶ Y'),
      (B.vprod g g').map hij (𝟙 X) f = (((B.vprod g g').functor i j hij).obj X).map f :=
    fun g g' {i j} hij X {Y Y'} f ↦ by simp [bimap]
  have assoc : ∀ {p q r v : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ v)
      {i j : WithTop (WithTop I)} (hij : i ≤ j),
      HomAssoc F (fun {p q r} g g' {i j} e X Y ↦ (S p q r g g').iso e X Y) g g' g'' hij :=
    fun {p q r v} g g' g'' {i j} hij ↦ forall_boxes_of_parts
      (M := fun {i j} hij ↦
        HomAssoc F (fun {p q r} g g' {i j} e X Y ↦ (S p q r g g').iso e X Y) g g' g'' hij)
      (fun {x y} e X Y Z ↦ by
        rw [← CollageProduct.map_app, hmap]
        simp only [μo g g' e, μo (g.trans g') g'' e, μo g' g'' e, μo g (g'.trans g'') e]
        exact sa g g' g'' e X Y Z)
      (fun {x y} e X Y Z ↦ by
        rw [← CollageProduct.map_app, hmap]
        simp only [μl g g' e, μl (g.trans g') g'' e, μl g' g'' e, μl g (g'.trans g'') e]
        exact ta g g' g'' e X Y Z)
      (fun x h₁ h₂ e₁ e₂ ↦ homAssoc_of_parts F _
        (fun {p q r} g g' {i j} e ↦ (S p q r g g').iso_naturality e)
        (fun {p q r} g g' {i j l} e e' ↦ (S p q r g g').iso_comp e e') g g' g'' h₁ h₂
        ((hA p q g).universal h₁ h₂) ((hA q r g').universal h₁ h₂)
        ((hA r v g'').universal h₁ h₂) e₁ e₂) hij
  have left : ∀ {p q : Q} (g : p ≤ q) {i j : WithTop (WithTop I)} (hij : i ≤ j),
      HomLeftUnit F (fun {p q r} g g' {i j} e X Y ↦ (S p q r g g').iso e X Y)
        (fun p {i j} e ↦ c p i j e) g hij :=
    fun {p q} g {i j} hij ↦ forall_boxes_of_parts
      (M := fun {i j} hij ↦ HomLeftUnit F
        (fun {p q r} g g' {i j} e X Y ↦ (S p q r g g').iso e X Y)
        (fun p {i j} e ↦ c p i j e) g hij)
      (fun {x y} e X ↦ by
        rw [← CollageProduct.map_app]
        simp only [μo le_rfl g e, εo p e]
        exact slu g e X)
      (fun {x y} e X ↦ by
        rw [← CollageProduct.map_app]
        simp only [μl le_rfl g e, hcl p x y e]
        exact tlu g e X)
      (fun x h₁ h₂ e₁ e₂ ↦ homLeftUnit_of_parts F _ _
        (fun {p q r} g g' {i j} e ↦ (S p q r g g').iso_naturality e)
        (fun {p q r} g g' {i j l} e e' ↦ (S p q r g g').iso_comp e e') g
        (fun p {i j l} e e' ↦ hc p e e') h₁ h₂ ((hA p q g).universal h₁ h₂) e₁ e₂) hij
  have right : ∀ {p q : Q} (g : p ≤ q) {i j : WithTop (WithTop I)} (hij : i ≤ j),
      HomRightUnit F (fun {p q r} g g' {i j} e X Y ↦ (S p q r g g').iso e X Y)
        (fun p {i j} e ↦ c p i j e) g hij :=
    fun {p q} g {i j} hij ↦ forall_boxes_of_parts
      (M := fun {i j} hij ↦ HomRightUnit F
        (fun {p q r} g g' {i j} e X Y ↦ (S p q r g g').iso e X Y)
        (fun p {i j} e ↦ c p i j e) g hij)
      (fun {x y} e X ↦ by
        rw [hmap]
        simp only [μo g le_rfl e, εo q e]
        exact sru g e X)
      (fun {x y} e X ↦ by
        rw [hmap]
        simp only [μl g le_rfl e, hcl q x y e]
        exact tru g e X)
      (fun x h₁ h₂ e₁ e₂ ↦ homRightUnit_of_parts F _ _
        (fun {p q r} g g' {i j} e ↦ (S p q r g g').iso_naturality e)
        (fun {p q r} g g' {i j l} e e' ↦ (S p q r g g').iso_comp e e') g
        (fun p {i j l} e e' ↦ hc p e e') h₁ h₂ ((hA p q g).universal h₁ h₂) e₁ e₂) hij
  let G : PlaneHom A B :=
    { row := F
      vμ := fun {p q r} g g' {i j} hij X Y ↦ (S p q r g g').iso hij X Y
      vε := fun p {i j} hij ↦ c p i j hij
      vequiv := fun p ↦ isEquivalence_of_halves (F p p le_rfl) (hA p p le_rfl) (hB p)
        (fun i j hij ↦ se p i j hij) (fun i j hij ↦ te p i j hij)
      vμ_naturality_left := fun {p q r} g g' {i j} hij {X X'} f Y ↦ by
        simpa [bimap] using (S p q r g g').iso_naturality hij f (𝟙 Y)
      vμ_naturality_right := fun {p q r} g g' {i j} hij X {Y Y'} f ↦ by
        simpa [bimap] using (S p q r g g').iso_naturality hij (𝟙 X) f
      vμ_comp := fun {p q r} g g' {i j l} e e' ↦ (S p q r g g').iso_comp e e'
      vμ_unit := fun {p q r} g g' ↦ (S p q r g g').iso_unit
      vε_comp := fun p {i j l} e e' ↦ hc p e e'
      vε_unit := fun p i ↦ hcu p i
      vμ_assoc := fun {p q r v} g g' g'' {i j} hij X Y Z ↦ by
        rw [CollageProduct.map_app, ← hmap]
        exact assoc g g' g'' hij X Y Z
      vμ_lu := fun {p q} g {i j} hij X ↦ by
        rw [CollageProduct.map_app]
        exact left g hij X
      vμ_ru := fun {p q} g {i j} hij X ↦ by
        rw [← hmap]
        exact right g hij X }
  exact ⟨G,
    ext_of_comparisons rfl (fun {p q r} g g' {i j} e X Y ↦ heq_of_eq (μo g g' e X Y))
      fun p {i j} e ↦ heq_of_eq (hco p i j e),
    ext_of_comparisons rfl (fun {p q r} g g' {i j} e X Y ↦ heq_of_eq (μl g g' e X Y))
      fun p {i j} e ↦ heq_of_eq (hcl p i j e)⟩

/-- Morphisms on the old and on the two last points which are equal at the shared point are
restrictions of one morphism of planes. -/
theorem exists_glue_planeHom (hA : ∀ p q g, (A.row p q g).IsMoritaDiagram)
    (hB : ∀ p, (B.row p p le_rfl).IsMoritaDiagram)
    (s : PlaneHom (A.restrict (Tail.oldPoints I) OrderHom.id)
      (B.restrict (Tail.oldPoints I) OrderHom.id))
    (t : PlaneHom (A.restrict (Tail.lastPoints I) OrderHom.id)
      (B.restrict (Tail.lastPoints I) OrderHom.id))
    (h : s.restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id =
      t.restrict (OrderHom.const PUnit.{1} CollageHom.firstLast) OrderHom.id) :
    ∃ F : PlaneHom A B, F.restrict (Tail.oldPoints I) OrderHom.id = s ∧
      F.restrict (Tail.lastPoints I) OrderHom.id = t := by
  obtain ⟨F, hF⟩ := exists_glued_rows hA s t h
  exact exists_glue_planeHom_of_rows hA hB F s t
    (funext fun p ↦ funext fun q ↦ funext fun g ↦ (hF p q g).1.symm)
    (funext fun p ↦ funext fun q ↦ funext fun g ↦ (hF p q g).2.symm) h

end PlaneHom

end BraidedDualizability.BrTensModel

end
