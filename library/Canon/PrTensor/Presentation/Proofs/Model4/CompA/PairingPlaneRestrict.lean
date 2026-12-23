import Canon.PrTensor.Presentation.Proofs.Model.CellComposite
import Canon.PrTensor.Presentation.Proofs.Model.UnitData
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlane

/-!
# Restriction and universality of the plane of a pairing

The plane of a pairing commutes with restriction along the preorder. It is Morita when the three
collages are and each product over two points is a balanced Deligne–Kelly product.

## Main results

* `BraidedDualizability.TensModel.CollageProduct.heq_of_heq`,
  `BraidedDualizability.TensModel.CollagePoint.heq_of_heq`: equal data give equal products and
  points over equal collages.
* `BraidedDualizability.BrTensModel.CentredPairing.toPlane_restrict`: restriction.
* `BraidedDualizability.BrTensModel.CentredPairing.isMorita_toPlane`: universality.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability

universe u

namespace TensModel

variable {k : Type u} [Field k]

/-- Products of equal collages with the same data are equal. -/
theorem CollageProduct.heq_of_heq {P : Type} [Preorder P] {A A' B B' C C' : Collage k P}
    {Φ : CollageProduct A B C} {Ψ : CollageProduct A' B' C'} (hA : A = A') (hB : B = B')
    (hC : C = C') (functor : ∀ i j h, HEq (Φ.functor i j h) (Ψ.functor i j h))
    (interchange : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      HEq (Φ.interchange h h') (Ψ.interchange h h'))
    (unitIso : ∀ i, HEq (Φ.unitIso i) (Ψ.unitIso i)) : HEq Φ Ψ := by
  subst hA hB hC
  obtain ⟨F, _, _, a, u, _, _, _, _⟩ := Φ
  obtain ⟨G, _, _, b, v, _, _, _, _⟩ := Ψ
  obtain rfl : F = G := funext fun i ↦ funext fun j ↦ funext fun h ↦ eq_of_heq (functor i j h)
  obtain rfl : @a = @b := by
    funext i j l h h'
    exact eq_of_heq (interchange h h')
  obtain rfl : u = v := funext fun i ↦ eq_of_heq (unitIso i)
  rfl

/-- Points of equal collages with the same data are equal. -/
theorem CollagePoint.heq_of_heq {P : Type} [Preorder P] {B B' : Collage k P}
    {e : CollagePoint B} {e' : CollagePoint B'} (hB : B = B')
    (cell : ∀ i j h, HEq (e.cell i j h) (e'.cell i j h))
    (compIso : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      HEq (e.compIso h h') (e'.compIso h h'))
    (unitIso : ∀ i, HEq (e.unitIso i) (e'.unitIso i)) : HEq e e' := by
  subst hB
  obtain ⟨c, a, u, _, _, _⟩ := e
  obtain ⟨c', a', u', _, _, _⟩ := e'
  obtain rfl : c = c' := funext fun i ↦ funext fun j ↦ funext fun h ↦ eq_of_heq (cell i j h)
  obtain rfl : @a = @a' := by
    funext i j l h h'
    exact eq_of_heq (compIso h h')
  obtain rfl : u = u' := funext fun i ↦ eq_of_heq (unitIso i)
  rfl

end TensModel

namespace BrTensModel

open TensModel

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

namespace CentredPairing

variable {A₁ A₂ A₃ : PrCode k}
  [MonoidalCategory A₁.Obj] [BraidedCategory A₁.Obj] [MonoidalPreadditive A₁.Obj]
  [MonoidalLinear k A₁.Obj] [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₂.Obj] [BraidedCategory A₂.Obj] [MonoidalPreadditive A₂.Obj]
  [MonoidalLinear k A₂.Obj] [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₃.Obj] [BraidedCategory A₃.Obj] [MonoidalPreadditive A₃.Obj]
  [MonoidalLinear k A₃.Obj] [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {X : CentredCollage k Q A₁.Obj A₂.Obj} {Y : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z : CentredCollage k Q A₁.Obj A₃.Obj} (T : CentredPairing X Y Z)

/-- The triangles of a restriction are those at the images of the points. -/
theorem triangle_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) (p q : Q') (g : p ≤ q) :
    (T.restrict f).triangle p q g = T.triangle (f p) (f q) (f.monotone g) :=
  rfl

/-- The products of a restriction are those at the images of the points. -/
theorem vprod_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) {p q r : Q'} (g : p ≤ q)
    (g' : q ≤ r) :
    HEq ((T.restrict f).vprod g g') (T.vprod (f.monotone g) (f.monotone g')) := by
  refine CollageProduct.heq_of_heq (T.triangle_restrict f p q g) (T.triangle_restrict f q r g')
    (T.triangle_restrict f p r (g.trans g')) (fun i j h ↦ ?_) (fun {i j l} h h' ↦ ?_) fun i ↦ ?_
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl
  · induction i, j, l, h, h' using Collage.forall_monotone_three <;> exact HEq.rfl
  · fin_cases i <;> exact HEq.rfl

/-- The points of a restriction are those at the images of the points. -/
theorem vpoint_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) (p : Q') :
    HEq ((T.restrict f).vpoint p) (T.vpoint (f p)) := by
  refine CollagePoint.heq_of_heq (T.triangle_restrict f p p le_rfl) (fun i j h ↦ ?_)
    (fun {i j l} h h' ↦ ?_) fun i ↦ ?_
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl
  · induction i, j, l, h, h' using Collage.forall_monotone_three <;> exact HEq.rfl
  · fin_cases i <;> exact HEq.rfl

/-- The plane of a restriction is the restriction of the plane. -/
theorem toPlane_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) :
    (T.restrict f).toPlane = T.toPlane.restrict OrderHom.id f :=
  Plane.ext_of_heq (fun p q g ↦ (T.triangle_restrict f p q g).trans (collage_restrict_id _).symm)
    (fun g g' ↦ (T.vprod_restrict f g g').trans (product_restrict_id _).symm)
    (fun p ↦ (T.vpoint_restrict f p).trans (point_restrict_id _).symm)
    (fun _ _ _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)
    (fun _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)
    (fun _ i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact HEq.rfl)

/-- The plane of a pairing of Morita collages with universal products is Morita. -/
theorem isMorita_toPlane (hX : X.collage.IsMoritaDiagram) (hY : Y.collage.IsMoritaDiagram)
    (hZ : Z.collage.IsMoritaDiagram)
    (hT : ∀ (p q : Q) (g : p ≤ q),
      (T.balancedFunctor p q g).toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    T.toPlane.IsMorita where
  row p q g := Collage.isMoritaDiagram_composite (T.balancedFunctor p q g)
    ⟨fun m ↦ T.prod.cocontinuous_left p q g m, fun n ↦ T.prod.cocontinuous_right p q g n⟩
    (hT p q g)
  col i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact ⟨fun {_ _ _} _ _ ↦
        (Collage.point A₁).isBalancedDeligneKellyProduct_balanced_left (i := 0) (j := 0) le_rfl⟩
    · exact ⟨fun {_ _ _} h h' ↦ hX.universal h h'⟩
    · exact ⟨fun {_ _ _} h h' ↦ hZ.universal h h'⟩
    · exact ⟨fun {_ _ _} _ _ ↦
        (Collage.point A₂).isBalancedDeligneKellyProduct_balanced_left (i := 0) (j := 0) le_rfl⟩
    · exact ⟨fun {_ _ _} h h' ↦ hY.universal h h'⟩
    · exact ⟨fun {_ _ _} _ _ ↦
        (Collage.point A₃).isBalancedDeligneKellyProduct_balanced_left (i := 0) (j := 0) le_rfl⟩

end CentredPairing

end BrTensModel

end BraidedDualizability

end
