import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Parallel
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.HalfStrip
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.Injective
import Canon.Other.Proofs.Lemmas.Skein.Stated.Embedding
import Canon.Other.Proofs.Lemmas.Skein.StripModel.StraightArc

/-!
# The arcs of the bigon in the model triangle

Under the embedding of the bigon as half of the model triangle one horizontal arc becomes a
vertical corner arc from the bottom to the side `y > 0` of the top. A homomorphism on the stated
skein algebra of the triangle whose values on such arcs are the entries of one copy of
`O_q(SL(2))` therefore shows that the map from `O_{q²}(SL(2))` onto the arcs of the bigon is
injective.

## Main results

* `Canon.Skein.BigonSkeinAlgebra.injective_fromEntries_of_cornerValues`
-/

noncomputable section

open Set Function MulOpposite TensorProduct
open scoped Manifold ContDiff Topology

namespace Canon.Skein

namespace Bigon

open StripModel (surface coordAt stripSet)

/-- The place of the image of one horizontal arc in coordinates of the triangle. -/
def cornerPlace : ℝ := Real.exp (-stripPos (arcPos 1 0))

lemma cornerPlace_ne_zero : cornerPlace ≠ 0 := (Real.exp_pos _).ne'

lemma parallelHeight_one (t : ℝ) : parallelHeight 1 t 0 = 1 / 3 + t / 3 := by
  norm_num [parallelHeight, endHeight]
  ring

/-- The image of the arc with given signs in the triangle. -/
abbrev cornerTangle (ν μ : ℤˣ) : StatedTangle (surface false).punctured :=
  StripModel.straightArc cornerPlace_ne_zero ν μ

/-- The embedding carries the arc onto the corner arc. -/
lemma tangentMap_halfTriangle_parallelTangle_arc (η μ : Fin 1 → ℤˣ) (i : Fin 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    tangentMap thickeningModel thickeningModel (Prod.map halfTriangle id)
        ((parallelTangle η μ).arc i t) = StripModel.frameOf false
            (StripModel.straightBand cornerPlace (.inr i) t) := by
  have hm := (StripModel.isBand_straightBand cornerPlace_ne_zero).mem (.inr i) t ht
  refine framedPoint_ext (StripModel.coordAt_injective false ?_) ?_
  · show coordAt false (halfTriangle ((parallelTangle η μ).arc i t).proj.1,
      ((parallelTangle η μ).arc i t).proj.2) = coordAt false (StripModel.pointAt false _)
    have e : spotOf ((parallelTangle η μ).arc i t).proj = _ :=
      congrArg Prod.fst (frameCoord_parallelTangle_arc η μ i ht)
    rw [StripModel.coordAt_pointAt hm, coordAt_halfTriangle, e, Subsingleton.elim i 0,
      parallelHeight_one]
    rfl
  · refine Eq.trans ?_ (StripModel.pointDeriv_vertical hm 1).symm
    show mfderiv thickeningModel thickeningModel (Prod.map halfTriangle id)
      ((parallelTangle η μ).arc i t).proj ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = _
    rw [mfderiv_prodMap (contMDiff_halfTriangle.mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    exact Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) halfTriangle _)) rfl

lemma support_cornerTangle (ν μ : ℤˣ) :
    (cornerTangle ν μ).support =
      tangentMap thickeningModel thickeningModel (Prod.map halfTriangle id) ''
        (parallelTangle (fun _ : Fin 1 => ν) fun _ => μ).support := by
  simp only [Tangle.support, image_union, image_iUnion, image_image, ← range_comp]
  exact congrArg₂ (· ∪ ·) ((iUnion_eq_empty.2 fun i => Fin.elim0 i).trans
      (iUnion_eq_empty.2 fun i => Fin.elim0 i).symm)
    (iUnion_congr fun i => image_congr fun t ht =>
      (tangentMap_halfTriangle_parallelTangle_arc _ _ i ht).symm)

lemma statedEnds_cornerTangle (ν μ : ℤˣ) :
    (cornerTangle ν μ).statedEnds = (fun q : (bigon.punctured × ℝ) × ℤˣ =>
      ((halfTriangle q.1.1, q.1.2), q.2)) ''
        (parallelTangle (fun _ : Fin 1 => ν) fun _ => μ).statedEnds := by
  refine Eq.trans ?_ (range_comp _ _)
  refine congrArg range (funext fun p => Prod.ext ?_ rfl)
  exact (congrArg (·.proj)
    (tangentMap_halfTriangle_parallelTangle_arc (fun _ => ν) (fun _ => μ) p.1
      (endTime_mem p.2)) :).symm

end Bigon

namespace BigonSkeinAlgebra

open QuantumTrace StripModel

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- A homomorphism on the stated skein algebra of the triangle with the entries of one copy of
`O_q(SL(2))` as values of the corner arcs from the bottom to the side `y > 0`, the products
reversed, makes the map onto the arcs of the bigon injective. -/
theorem injective_fromEntries_of_cornerValues
    (g : StatedSkeinAlgebra (surface false).puncturedOrientation u →ₐ[R]
      (Module.End R (CoordinateSL2 (u⁻¹ ^ 4) ⊗[R] CoordinateSL2 (u⁻¹ ^ 4)))ᵐᵒᵖ)
    (hg : ∀ (α : StatedTangle (surface false).punctured) (p q : α.End), α.IsVerticalArc → p ≠ q →
      (coordAt false (α.endPoint p).proj).1 = 0 → (coordAt false (α.endPoint q).proj).1 = 1 →
      0 < (coordAt false (α.endPoint q).proj).2.1 →
      unop (g (StatedSkeinAlgebra.mk _ u α)) =
        squareLeft u⁻¹ (standardEntry (u⁻¹ ^ 4) (α.state q) (α.state p))) :
    Function.Injective (fromEntries u) := by
  obtain ⟨j, hj⟩ := StatedSkeinAlgebra.exists_embeddingHom (R := R) u
    Bigon.isOpenEmbedding_halfTriangle Bigon.contMDiff_halfTriangle
    Bigon.isOrientationPreserving_halfTriangle fun _ _ => Bigon.sameBoundaryEdge_of_halfTriangle
  refine injective_fromEntries_of_values (g.comp j) fun ν μ => ?_
  rw [AlgHom.comp_apply, show j (arc u ν μ) = _ from
    hj _ _ (Bigon.support_cornerTangle ν μ) (Bigon.statedEnds_cornerTangle ν μ)]
  refine unop_injective (hg (Bigon.cornerTangle ν μ) ((0 : Fin 1), false) ((0 : Fin 1), true)
    (StripModel.isVerticalArc_straightArc _ ν μ) (fun h => Bool.false_ne_true (congrArg (·.2) h))
    ?_ ?_ ?_)
  all_goals rw [StripModel.coordAt_endPoint_straightArc]
  exacts [rfl, rfl, Real.exp_pos _]

end BigonSkeinAlgebra

end Canon.Skein

end
