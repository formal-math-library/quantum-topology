import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Match
import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Transformation

/-!
# Transformations between matching functors

Let `K`, `H` and `K'`, `H'` be matching balanced functors across four boxes of a plane. When the
short composites along `Q` are relative Deligne–Kelly products, a transformation from `K` to `K'`
gives one from `H` to `H'` with the same values on quadruples. In the transposed plane the same
statements exchange `K` and `H`.

## Main results

* `BraidedDualizability.BrTensModel.Plane.Match.exists_transfer`: transfer of transformations.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A : Plane k P Q}
  {i j l : P} {h : i ≤ j} {h' : j ≤ l} {p q r : Q} {g : p ≤ q} {g' : q ≤ r}
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  CollageProduct.pairsMonoidal Canon.prodLeftAction Canon.prodRightAction

section Actions

variable (A)

/-- The right action of a middle category along `P` on the same box read in a column. -/
@[implicit_reducible]
def colRightAction (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) :
    MonoidalRightAction ((A.row p q g).Cell j j le_rfl) ((A.col i j h).Cell p q g) :=
  (A.row p q g).rightAction i j h

/-- The left action of a middle category along `P` on the same box read in a column. -/
@[implicit_reducible]
def colLeftAction (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) :
    MonoidalLeftAction ((A.row p q g).Cell i i le_rfl) ((A.col i j h).Cell p q g) :=
  (A.row p q g).leftAction i j h

end Actions

attribute [local instance] colRightAction colLeftAction

section Commutes

universe v v₁ v₂ v₃ w u₁ u₂ u₃

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V] {L : Type w} [Category.{v} L]
  {F F' F'' : U ⥤ V ⥤ L} {β : Balancing E F} {β' : Balancing E F'} {β'' : Balancing E F''}

/-- Families of morphisms that commute with balancings compose. -/
theorem commutes_trans {φ : ∀ x y, (F.obj x).obj y ⟶ (F'.obj x).obj y}
    {ψ : ∀ x y, (F'.obj x).obj y ⟶ (F''.obj x).obj y} (h : β.Commutes β' φ)
    (h' : β'.Commutes β'' ψ) : β.Commutes β'' fun x y => φ x y ≫ ψ x y := fun x c y => by
  rw [reassoc_of% (h x c y), h' x c y, Category.assoc]

/-- The inverse of a family of isomorphisms that commutes with balancings commutes with them. -/
theorem commutes_symm {φ : ∀ x y, (F.obj x).obj y ≅ (F'.obj x).obj y}
    (h : β.Commutes β' fun x y => (φ x y).hom) : β'.Commutes β fun x y => (φ x y).inv :=
  fun x c y => by
    rw [← cancel_epi (φ (x ⊙ᵣ c) y).hom, ← reassoc_of% (h x c y)]
    simp

end Commutes

omit [IsLocallyPresentable.{u} L] in
/-- The inverse of a match commutes with the balancings of the short composites along `Q`. -/
theorem Match.inv_commutes_col {K : A.RowsFunctor h h' g g' L} {H : A.ColsFunctor h h' g g' L}
    (M : A.Match h h' g g' K H) :
    (quadBalancing ((A.col i j h).balanced g g') ((A.col j l h').balanced g g')
      H.toFunctor).Commutes (balancing ((A.colProd h h').baseActions g g') K)
      fun x y => (M.iso.inv.app x).app y :=
  commutes_inv M.commutes_col

/-- A transformation of the functors on the composites along `P` gives one of matching functors on
the composites along `Q`, with the same values on quadruples. -/
theorem Match.exists_transfer
    (hcol : ((A.col i j h).balanced g g').IsBalancedDeligneKellyProduct)
    (hcol' : ((A.col j l h').balanced g g').IsBalancedDeligneKellyProduct)
    (hmid : ((A.col j j le_rfl).balanced g g').IsBalancedDeligneKellyProduct)
    {K K' : A.RowsFunctor h h' g g' L} {H H' : A.ColsFunctor h h' g g' L}
    (M : A.Match h h' g g' K H) (M' : A.Match h h' g g' K' H')
    (hH : IsCocontinuousBilinear k H.toFunctor) (hH' : IsCocontinuousBilinear k H'.toFunctor)
    (η : K ⟶ K') :
    ∃ θ : H ⟶ H', ∀ a b c d,
      (M.app a b c d).hom ≫ (θ.toNatTrans.app (A.vmul g g' h a c)).app (A.vmul g g' h' b d) =
        (η.toNatTrans.app ((A.row p q g).mul h h' a b)).app ((A.row q r g').mul h h' c d) ≫
          (M'.app a b c d).hom := by
  let t := M.rowIso.hom ≫
    quadMap ((A.row p q g).balanced h h') ((A.row q r g').balanced h h') η.toNatTrans ≫
      M'.rowIso.inv
  obtain ⟨θ, hθ⟩ := exists_balancedTrans hcol hcol' ((A.vprod g g').baseActions h h')
    (by exact isSeparating_pairs hmid)
    (fun c => (A.row p r (g.trans g')).cocontinuous_right h le_rfl c)
    (fun X => (A.row p r (g.trans g')).cocontinuous_left h le_rfl X)
    (fun c => (A.row p r (g.trans g')).cocontinuous_left le_rfl h' c)
    (fun X => (A.row p r (g.trans g')).cocontinuous_right le_rfl h' X) hH hH' t
    (commutes_trans M.commutes_row (commutes_trans (commutes_quadMap _ _ η.toNatTrans)
      (commutes_symm (φ := fun x y => (M'.rowIso.app x).app y) M'.commutes_row)))
    (commutes_trans M.inv_commutes_col
      (commutes_trans (commutes_of_balanced _ η) M'.commutes_col))
  refine ⟨θ, fun a b c d => ?_⟩
  refine (congrArg (_ ≫ ·) (hθ (a, c) (b, d))).trans ?_
  exact (M.app a b c d).hom_inv_id_assoc _

end Plane

end BraidedDualizability.BrTensModel

end
