import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketRecursion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.ColouredValue

/-!
# The bracket as a value read from codes

The bracket of framed links in space is read from their codes, all components having the one
colour: the curl factor is `-A³` and the skein coefficients are `A`, `A⁻¹` and `-(A² + A⁻²)`.
-/

noncomputable section

open Function LaurentPolynomial

namespace Canon

/-- The coloured code of a smoothing is, without colours and directions, the smoothed code. -/
theorem LinkDiagram.IsBypassCode.isIso_smooth {κ : Type} {D E : LinkDiagram} [D.Colouring κ]
    [E.Colouring κ] {k₀ : κ} {c : Fin D.numCrossings} {b : Bool}
    {e : {x // x ≠ c} ≃ Fin E.numCrossings} {r : Fin D.numCrossings × Bool → Bool}
    (h : D.IsBypassCode E k₀ c b e r) :
    (D.toUnorientedDiagram.smooth c b).IsIso E.toUnorientedDiagram := by
  refine ⟨?_, (skipEquiv c).symm.trans e, fun i => r (((skipEquiv c).symm i).1, false), fun x => ?_⟩
  · show D.numFreeCircles + D.loopsAt c b = E.numFreeCircles
    rw [← E.card_circleColours, h.circles, Multiset.card_add, Multiset.card_replicate,
      D.card_circleColours]
  · obtain ⟨y, rfl⟩ := (D.slotsAway c).surjective x
    have he : (D.toUnorientedDiagram.smooth c b).edge (D.slotsAway c y) =
        D.slotsAway c (D.bypassPerm c b y) :=
      congrArg (fun z => D.slotsAway c (D.bypassPerm c b z))
        ((D.slotsAway c).symm_apply_apply y)
    have hslot : ∀ z : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c},
        (((skipEquiv c).symm.trans e) (D.slotsAway c z).1,
          (D.slotsAway c z).2 +
            if r (((skipEquiv c).symm (D.slotsAway c z).1).1, false) then 2 else 0) =
          LinkDiagram.movedSlot e r z := fun z => by
      simp [UnorientedDiagram.slotsAway, LinkDiagram.movedSlot,
        Equiv.prodSubtypeFstEquivSubtypeProd]
    dsimp only
    erw [he, hslot, hslot]
    exact (h.edge y).symm

namespace Skein.SpaceBracket

open FrameParity WritheForm

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The bracket of links in space is read from their codes. -/
theorem isDiagrammaticValue_linkValue :
    IsDiagrammaticValue () (fun L _ => linkValue A L)
      (fun D _ => evalAt A D.toUnorientedDiagram.kauffmanBracket) (curlFactor A) (A : R)
      (↑A⁻¹ : R) (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) where
  step h := linkValue_eq_of_isIsotopic A h.isIsotopic
  frame := by
    classical
    intro n b b' hb hb' h f
    have e : colourShift () hb hb' f =
        orientedWrithe ⟨n, b, hb⟩ 1 - orientedWrithe ⟨n, b', hb'⟩ 1 := by
      rw [orientedWrithe_sub_eq_sum hb hb' h]
      simp only [colourShift, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => if_pos trivial
    refine (Units.mul_right_inj (curlFactor A ^ (-orientedWrithe ⟨n, b, hb⟩ 1))).1 ?_
    rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, e,
      show -orientedWrithe ⟨n, b, hb⟩ 1 +
        (orientedWrithe ⟨n, b, hb⟩ 1 - orientedWrithe ⟨n, b', hb'⟩ 1) =
        -orientedWrithe ⟨n, b', hb'⟩ 1 by ring]
    exact linkValue_of_curve_eq A hb hb' h
  code := by
    intro D inst M h c hc f hD
    exact linkValue_verticalLink A hD.1 (UnorientedDiagram.isIso_refl _)
  skein := by
    intro D inst c _ _ EA instA EB instB eA rA eB rB hA hB
    rw [D.toUnorientedDiagram.kauffmanBracket_eq_smooth c, hA.isIso_smooth.kauffmanBracket_eq,
      hB.isIso_smooth.kauffmanBracket_eq, map_add, map_mul, map_mul, evalAt_T, evalAt_T, zpow_one,
      zpow_neg, zpow_one]
    rfl
  circle := by
    intro D inst inst' _ _ _
    show evalAt A D.toUnorientedDiagram.addCircle.kauffmanBracket = _
    rw [UnorientedDiagram.kauffmanBracket_addCircle, map_mul, smul_eq_mul]
    congr 1
    rw [Canon.circleValue, map_sub, map_neg, evalAt_T, evalAt_T, zpow_neg, zpow_ofNat, ← inv_pow,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    ring

end Skein.SpaceBracket

end Canon
