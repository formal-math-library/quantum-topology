import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneInterchange
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ConstraintExists
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.Frame
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.PlaneAssembly
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductGlue
import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Corollaries

/-!
# Gluing planes along the first direction

Morita planes on the old points and on the two last points of a chain with two added top
elements which agree at the shared point are restrictions of a Morita plane on all points. Its
rows, products, points and constraints are glued one after another; columns on crossing intervals
are universal because interchange makes them so.

## Main results

* `BraidedDualizability.BrTensModel.Plane.exists_glue`: the glued plane.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {I Q : Type} [Preorder I] [Preorder Q]

namespace Plane

/-- Planes on the two sides with rows restricted from given Morita collages, equal at the shared
point, are restrictions of a plane with these rows. -/
theorem exists_glue_of_rows (R : ∀ p q : Q, p ≤ q → Collage k (WithTop (WithTop I)))
    (hR : ∀ p q g, (R p q g).IsMoritaDiagram)
    (B : Plane k (WithTop I) Q) (K : Plane k (WithTop PUnit.{1}) Q)
    (hBrow : B.row = fun p q g ↦ (R p q g).restrict (Tail.oldPoints I))
    (hKrow : K.row = fun p q g ↦ (R p q g).restrict (Tail.lastPoints I))
    (h : K.atFirst = B.atTop) :
    ∃ A : Plane k (WithTop (WithTop I)) Q, A.row = R ∧
      A.restrict (Tail.oldPoints I) OrderHom.id = B ∧
        A.restrict (Tail.lastPoints I) OrderHom.id = K := by
  obtain ⟨rB, vB, uB, aB, naB₁, naB₂, naB₃, lB, ρB, penB, triB, acB, auB, lcB, rcB, luB, ruB⟩ := B
  obtain ⟨rK, vK, uK, aK, naK₁, naK₂, naK₃, lK, ρK, penK, triK, acK, auK, lcK, rcK, luK, ruK⟩ := K
  obtain rfl : rB = fun p q g ↦ (R p q g).restrict (Tail.oldPoints I) := hBrow
  obtain rfl : rK = fun p q g ↦ (R p q g).restrict (Tail.lastPoints I) := hKrow
  have hV : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
      ProductGlue.atJunctionOld (A := R p q g) (B := R q r g') (C := R p r (g.trans g')) (vB g g') =
        ProductGlue.atJunctionLast (A := R p q g) (B := R q r g') (C := R p r (g.trans g'))
          (vK g g') := fun {p q r} g g' ↦
    eq_of_heq ((congr_arg_heq (fun M : Plane k PUnit.{1} Q ↦ M.vprod g g') h).symm)
  have hU : ∀ p : Q,
      ((uB p).restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)) :
        CollagePoint ((R p p le_rfl).restrict (OrderHom.const PUnit.{1} (junctionPoint I)))) =
      (uK p).restrict (OrderHom.const PUnit.{1} firstOfLast) := fun p ↦
    eq_of_heq ((congr_arg_heq (fun M : Plane k PUnit.{1} Q ↦ M.vpoint p) h).symm)
  choose V hVo hVl using fun p q r (g : p ≤ q) (g' : q ≤ r) ↦
    exists_glue_product (A := R p q g) (B := R q r g') (C := R p r (g.trans g'))
      (hR p q g) (hR q r g') (vB g g') (vK g g') (hV g g')
  choose U hUo hUl using fun p ↦
    exists_glue_point (K := R p p le_rfl) (uB p) (uK p) (hU p)
  obtain rfl : @vB = fun {p q r} g g' ↦ (V p q r g g').restrict (Tail.oldPoints I) := by
    funext p q r g g'
    exact (hVo p q r g g').symm
  obtain rfl : @vK = fun {p q r} g g' ↦ (V p q r g g').restrict (Tail.lastPoints I) := by
    funext p q r g g'
    exact (hVl p q r g g').symm
  obtain rfl : uB = fun p ↦ (U p).restrict (Tail.oldPoints I) := funext fun p ↦ (hUo p).symm
  obtain rfl : uK = fun p ↦ (U p).restrict (Tail.lastPoints I) := funext fun p ↦ (hUl p).symm
  let B' : Plane k (WithTop I) Q :=
    ⟨fun p q g ↦ (R p q g).restrict (Tail.oldPoints I),
      fun {p q r} g g' ↦ (V p q r g g').restrict (Tail.oldPoints I),
      fun p ↦ (U p).restrict (Tail.oldPoints I), aB, naB₁, naB₂, naB₃, lB, ρB, penB, triB, acB,
      auB, lcB, rcB, luB, ruB⟩
  let K' : Plane k (WithTop PUnit.{1}) Q :=
    ⟨fun p q g ↦ (R p q g).restrict (Tail.lastPoints I),
      fun {p q r} g g' ↦ (V p q r g g').restrict (Tail.lastPoints I),
      fun p ↦ (U p).restrict (Tail.lastPoints I), aK, naK₁, naK₂, naK₃, lK, ρK, penK, triK, acK,
      auK, lcK, rcK, luK, ruK⟩
  choose a ha hac hao hal using fun p q r s (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) ↦
    exists_glue_assoc (Φ₁ := V p q r g g') (Φ₂ := V p r s (g.trans g') g'')
      (Φ₃ := V q r s g' g'') (Φ₄ := V p q s g (g'.trans g'')) (hR p q g) (hR q r g') (hR r s g'')
      (fun {x y} e ↦ aB g g' g'' e) (fun {x y} e ↦ aK g g' g'' e)
      (fun {x y} e {X X'} f {Y Y'} f' {Z Z'} f'' ↦ B'.vassoc_naturality g g' g'' e f f' f'')
      (fun {x y} e {X X'} f {Y Y'} f' {Z Z'} f'' ↦ K'.vassoc_naturality g g' g'' e f f' f'')
      (fun {x y w} e e' ↦ acB g g' g'' e e') (fun {x y w} e e' ↦ acK g g' g'' e e')
      (fun X Y Z ↦ congrFun (congrFun (congrFun (eq_of_heq ((congr_arg_heq
        (fun M : Plane k PUnit.{1} Q ↦ M.vassoc g g' g'' (i := PUnit.unit) (j := PUnit.unit)
          le_rfl) h).symm)) X) Y) Z)
  choose l hlc hlo hll using fun p q (g : p ≤ q) ↦
    exists_glue_leftUnitor (hR p q g) (Φ := V p p q le_rfl g) (e := U p)
      (fun {x y} e ↦ lB g e) (fun {x y} e ↦ lK g e)
      (fun {x y w} e e' ↦ lcB g e e') (fun {x y w} e e' ↦ lcK g e e')
      (eq_of_heq ((congr_arg_heq
        (fun M : Plane k PUnit.{1} Q ↦ M.vleftUnitor g (i := PUnit.unit) (j := PUnit.unit)
          le_rfl) h).symm))
  choose ρ hρc hρo hρl using fun p q (g : p ≤ q) ↦
    exists_glue_rightUnitor (hR p q g) (Φ := V p q q g le_rfl) (e := U q)
      (fun {x y} e ↦ ρB g e) (fun {x y} e ↦ ρK g e)
      (fun {x y w} e e' ↦ rcB g e e') (fun {x y w} e e' ↦ rcK g e e')
      (eq_of_heq ((congr_arg_heq
        (fun M : Plane k PUnit.{1} Q ↦ M.vrightUnitor g (i := PUnit.unit) (j := PUnit.unit)
          le_rfl) h).symm))
  let T : GlueParts k I Q :=
    { row := R
      isMorita_row := hR
      vprod := fun {p q r} g g' ↦ V p q r g g'
      vpoint := U
      vassoc := fun {p q r s} g g' g'' {i j} e ↦ a p q r s g g' g'' e
      vassoc_naturality := fun {p q r s} g g' g'' {i j} e ↦ ha p q r s g g' g'' e
      vleftUnitor := fun {p q} g {i j} e ↦ l p q g e
      vrightUnitor := fun {p q} g {i j} e ↦ ρ p q g e
      vassoc_comp := fun {p q r s} g g' g'' {i j l} e e' ↦ hac p q r s g g' g'' e e'
      vleftUnitor_comp := fun {p q} g {i j l} e e' ↦ hlc p q g e e'
      vrightUnitor_comp := fun {p q} g {i j l} e e' ↦ hρc p q g e e' }
  exact exists_of_sides T
    ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ HEq.rfl, fun _ ↦ HEq.rfl,
      fun {p q r s} g g' g'' {i j} e ↦ heq_of_eq (funext fun X ↦ funext fun Y ↦ funext fun Z ↦
        hao p q r s g g' g'' e X Y Z),
      fun {p q} g {i j} e ↦ heq_of_eq (hlo p q g e),
      fun {p q} g {i j} e ↦ heq_of_eq (hρo p q g e)⟩
    ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ HEq.rfl, fun _ ↦ HEq.rfl,
      fun {p q r s} g g' g'' {i j} e ↦ heq_of_eq (funext fun X ↦ funext fun Y ↦ funext fun Z ↦
        hal p q r s g g' g'' e X Y Z),
      fun {p q} g {i j} e ↦ heq_of_eq (hll p q g e),
      fun {p q} g {i j} e ↦ heq_of_eq (hρl p q g e)⟩

/-- Morita planes on the old points and on the two last points that agree at the shared point
come from a Morita plane on all points with exactly these restrictions. -/
theorem exists_glue {B : Plane k (WithTop I) Q} (hB : B.IsMorita)
    {K : Plane k (WithTop PUnit.{1}) Q} (hK : K.IsMorita) (h : K.atFirst = B.atTop) :
    ∃ A : Plane k (WithTop (WithTop I)) Q, A.IsMorita ∧
      A.restrict (Tail.oldPoints I) OrderHom.id = B ∧
        A.restrict (Tail.lastPoints I) OrderHom.id = K := by
  obtain ⟨R, hR⟩ := exists_glued_rows hB hK h
  obtain ⟨A, hA, hold, hlast⟩ := exists_glue_of_rows R (fun p q g ↦ (hR p q g).1) B K
    (funext fun p ↦ funext fun q ↦ funext fun g ↦ (hR p q g).2.1.symm)
    (funext fun p ↦ funext fun q ↦ funext fun g ↦ (hR p q g).2.2.symm) h
  have hrow : ∀ p q g, (A.row p q g).IsMoritaDiagram := fun p q g ↦ hA ▸ (hR p q g).1
  exact ⟨A, isMorita_of_sides hrow (hold ▸ hB) (hlast ▸ hK)
    (fun e e' ↦ A.isMoritaDiagram_col_trans hrow e e'), hold, hlast⟩

end Plane

end BraidedDualizability.BrTensModel
