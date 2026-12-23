/-
The coproduct and the product of an open book as a fold.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.Fold.Reverse
import Canon.Lemmas.BordismPresentation.Model.Rigidity.TensorCofold
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.FoldComp
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Paragraph

/-!
# The coproduct and the product as a fold

Folds are closed under the tensor product with an identity and under the composition in which a
second fold is whiskered into the seam of the first.  So, for the data of the circle built from a
pair of pants and a disc, the 2-cell from the identity to the coproduct followed by the product with
`n` factors is a fold.

## Main definitions

* `PlanarBook.IsFold a`: the class `a` is a fold.

## Main results

* `PlanarBook.isFold_split`: the 2-cell `split n` is a fold.
-/

open CategoryTheory CategoryTheory.Bicategory
open Set Function BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open BordismPresentation BordismPresentation.Model BordismPresentation.Fold
open BordismPresentation.Rigidity

noncomputable section

namespace FurtherProofs.PlanarBook

variable {m : ℕ}

/-- A class is a fold of the two halves of its target. -/
def IsFold {M N : ClosedOrientedManifold m} {S : BordismB M N} {S' : BordismB N M}
    (a : Class (BordismB.cylinder M) (glue S S')) : Prop :=
  ∃ r : S.carrier ≃ₜ S'.carrier,
    (∀ x, r (S.inCollar (halfLineMk 0, x)) = S'.outCollar (halfLineMk 0, x)) ∧
    (∀ y, r (S.outCollar (halfLineMk 0, y)) = S'.inCollar (halfLineMk 0, y)) ∧
    ∃ W q, Class.mk W = a ∧ IsFoldMap r W q

/-- A fold tensored with an identity is a fold. -/
theorem IsFold.leftTensorUnit {Y Y' : CobBicat m} {f : Y ⟶ Y'} {g : Y' ⟶ Y} {x : 𝟙 Y ⟶ f ≫ g}
    (hx : IsFold (S := f) (S' := g) x) (Z : CobBicat m) :
    IsFold (S := BordismB.sum (cylinder Z.as) f) (S' := BordismB.sum (cylinder Z.as) g)
      ((BordismBicat m).monoidal.leftTensorUnit Z x) := by
  obtain ⟨r, hi, ho, W, q, hW, hq⟩ := hx
  have hc := isCofoldShape_of_isCofoldMap (hq.timeReverse r hi ho)
  obtain ⟨Q, p, hQ, hp⟩ := exists_isCofoldShape_leftTensorCounit (x := cellReverse x)
    ⟨_, (classTimeReverse_mk W).symm.trans (congrArg classTimeReverse hW),
      isShapeOf_shapeOf _⟩ hc Z
  let R : (BordismB.sum (cylinder Z.as) g).carrier ≃ₜ (BordismB.sum (cylinder Z.as) f).carrier :=
    (BordismPresentation.cylinderFlip Z.as).toHomeomorph.sumCongr r.symm
  obtain ⟨V, p', hV, hV'⟩ := exists_isCofoldMap_of_hasShape (r := R)
    (S := BordismB.sum (cylinder Z.as) g) (S' := BordismB.sum (cylinder Z.as) f) hQ hp
  have hRi : ∀ x, R ((BordismB.sum (cylinder Z.as) g).inCollar (halfLineMk 0, x)) =
      (BordismB.sum (cylinder Z.as) f).outCollar (halfLineMk 0, x) := by
    rintro (x | x)
    exacts [congrArg Sum.inl (cylinderFlip_inCollar (M := Z.as) (halfLineMk 0, x)),
      congrArg Sum.inr ((symm_apply_ends r hi ho).2 x)]
  have hRo : ∀ x, R ((BordismB.sum (cylinder Z.as) g).outCollar (halfLineMk 0, x)) =
      (BordismB.sum (cylinder Z.as) f).inCollar (halfLineMk 0, x) := by
    rintro (x | x)
    exacts [congrArg Sum.inl (cylinderFlip_outCollar (M := Z.as) (halfLineMk 0, x)),
      congrArg Sum.inr ((symm_apply_ends r hi ho).1 x)]
  refine ⟨R.symm, fun x => R.symm_apply_eq.2 (hRo x).symm, fun x => R.symm_apply_eq.2 (hRi x).symm,
    _, _, ?_, hV'.timeReverse R hRi hRo⟩
  refine (classTimeReverse_mk V).symm.trans ((congrArg classTimeReverse hV).trans ?_)
  refine ((cellReversal m).rev_leftTensorCounit Z (cellReverse x)).trans ?_
  exact congrArg _ (cellReverse_cellReverse x)

/-- A fold with a second one whiskered into its seam is a fold. -/
theorem IsFold.comp {X Y Z : CobBicat m} [Nonempty (X.as.carrier ⊕ Z.as.carrier)] {f : X ⟶ Y}
    {f' : Y ⟶ X} {g : Y ⟶ Z} {g' : Z ⟶ Y} {η : 𝟙 X ⟶ f ≫ f'}
    {r : BordismB.carrier f ≃ₜ BordismB.carrier f'}
    (hr : ∀ t y, r (BordismB.outCollar f (t, y)) = BordismB.inCollar f' (t, y))
    (hr' : ∀ x, r (BordismB.inCollar f (halfLineMk 0, x)) = BordismB.outCollar f' (halfLineMk 0, x))
    {W : TwoBordism (cylinder X.as) (glue f f')}
    {q : Icc (0 : ℝ) 1 × BordismB.carrier f → W.carrier}
    (hW : Class.mk W = η) (hq : IsFoldMap r W q) {b : 𝟙 Y ⟶ g ≫ g'}
    (hb : IsFold (S := g) (S' := g') b) :
    IsFold (S := f ≫ g) (S' := g' ≫ f') (η ≫ f ◁ (λ_ f').inv ≫ f ◁ b ▷ f' ≫
      f ◁ (α_ g g' f').hom ≫ (α_ f g (g' ≫ f')).inv) := by
  obtain ⟨r', hi, ho, V, p, hV, hp⟩ := hb
  obtain ⟨R, hRl, hRr⟩ := exists_homeomorph_glue r r' (fun y => hr _ y) hi
  refine ⟨R, fun x => ?_, fun z => ?_, ?_⟩
  · refine (congrArg R ((isGluing_glueL_glueR f g).inCollar_zero x).symm).trans ((hRl _).trans ?_)
    rw [hr']
    exact (isGluing_glueL_glueR g' f').outCollar_zero x
  · refine (congrArg R ((isGluing_glueL_glueR f g).outCollar_zero z).symm).trans ((hRr _).trans ?_)
    rw [ho]
    exact (isGluing_glueL_glueR g' f').inCollar_zero z
  · obtain ⟨U, u, hU, hu⟩ := exists_isFoldMap_comp hr hr' hi hq hp hRl hRr
    refine ⟨U, u, hU.trans ?_, hu⟩
    subst hW hV
    change _ = Class.vcomp (Class.mk W) (Class.vcomp
      (Class.hglue (Class.id f) (Class.ofDiffeo (leftUnitDiffeo f' 1 one_pos).symm)) (Class.vcomp
        (Class.hglue (Class.id f) (Class.hglue (Class.mk V) (Class.id f'))) (Class.vcomp
          (Class.hglue (Class.id f) (Class.ofDiffeo (assocDiffeo g g' f')))
          (Class.ofDiffeo (assocDiffeo f g (glue g' f')).symm))))
    rw [Class.vcomp_assoc]
    congr 1
    rw [← Class.vcomp_assoc (Class.hglue (Class.id f) (Class.ofDiffeo _)), ← Class.hglue_vcomp,
      Class.vcomp_id, ← Class.ofDiffeo_refl f, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo]
    rfl

/-- **The 2-cell `split n` is a fold** of the coproduct and the product with `n` factors. -/
theorem isFold_split {I : BuildInput} (hI : I.IsCircleInput) :
    ∀ n, IsFold (S := coproduct I.data n) (S' := product I.data n) (split I.data n)
  | 0 => by
    obtain ⟨W, q, hW, hq⟩ := hI.mu
    let U : BordismB (.empty 1) circle := I.unit
    let r : U.carrier ≃ₜ (BordismB.reverse U).carrier := Homeomorph.refl U.carrier
    exact ⟨r.symm, fun _ => rfl, fun _ => rfl, _, _,
      (classTimeReverse_mk W).symm.trans (congrArg classTimeReverse hW),
      IsCofoldMap.timeReverse r (fun _ => rfl) (fun _ => rfl) hq⟩
  | n + 1 => by
    obtain ⟨W, q, hW, hq⟩ := hI.epsilon
    let U : BordismB (circle.sum circle) circle := I.mul
    let r : U.carrier ≃ₜ (BordismB.reverse U).carrier := Homeomorph.refl U.carrier
    rw [show split I.data (n + 1) = _ from split_step _ _ (split I.data n)]
    have : Nonempty (circleObj.as.carrier ⊕
        ((BordismBicat 1).monoidal.tensorObj I.data.obj (power I.data n)).as.carrier) :=
      ⟨.inl (1 : Circle)⟩
    exact IsFold.comp (r := r.symm) (fun _ _ => rfl) (fun _ => rfl)
      ((classTimeReverse_mk W).symm.trans (congrArg classTimeReverse hW))
      (IsCofoldMap.timeReverse r (fun _ => rfl) (fun _ => rfl) hq)
      ((isFold_split hI n).leftTensorUnit circleObj)

end FurtherProofs.PlanarBook
