import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Colours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Drawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.MovedCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Space
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Substitution
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsVector

/-!
# Pants are associative in the theory

The two iterated pants from three spheres to one act alike on every state: they are diffeomorphic
to cobordisms that lie in space in one region and differ there inside one cube, where they show
two sliced diagrams with one value.

## Main results

* `Canon.IsStatePairing.vector_eq_of_pants_assoc`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface Canon.Manifold
open Skein (RibbonPicture SpacePicture)
open RoundPants

variable {r : ℕ} [r.AtLeastTwo]

/-- The radii along the collars of the inner spheres start at one quarter, increase and are not
below those of the collar of round pants shrunk four times. -/
private theorem nestRadius_spec {ρ : Fin 3 → ℝ → ℝ}
    (h : ∀ i, ρ i = RadialCollar.radius (1 / 4) (1 / 4) ∨
      ρ i = fun u ↦ shellRadius (collarProfile u)) :
    (∀ i, ρ i 0 = 1 / 4) ∧ (∀ i, Differentiable ℝ (ρ i)) ∧ (∀ i u, 0 < deriv (ρ i) u) ∧
      ∀ i u, 0 ≤ u → RadialCollar.radius (1 / 4) (1 / 4) u ≤ ρ i u := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i u ↦ ?_, fun i u hu ↦ ?_⟩ <;>
    rcases h i with e | e <;> rw [e]
  · exact RadialCollar.radius_zero
  · exact shellProfile_zero
  · exact RadialCollar.differentiable_radius
  · exact differentiable_shellProfile
  · rw [RadialCollar.deriv_radius]
    have := deriv_collarProfile_pos u
    positivity
  · exact deriv_shellProfile_pos u
  · exact le_shellProfile hu

/-- Pants composed with pants in the second place, the target of any equal degree. -/
private theorem exists_nestRight_degree {k l p n : ℤ} (hn : n = k + (l + p)) :
    ∃ (M : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r (l + p)))
        (gradingSphere r n))
      (R : DecoratedCobordism ((gradingSphere r k).disjointUnion
        ((gradingSphere r l).disjointUnion (gradingSphere r p))) (gradingSphere r n))
      (ι : R.Carrier → EuclideanSpace ℝ (Fin 3)),
      M.IsPants k (l + p) ∧
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum (cobordism l p r)) M R ∧
      R.IsPlanarIn (closedBall 0 4 \ ⋃ i, ball (planePoint (rightCentres i) 0) (1 / 4)) ι ∧
      R.weight = 0 ∧ R.HasAdaptedCollar ∧ R.HasAdaptedInCollar ∧
      ((RibbonPicture.ofGraph R.graph).map ι : SpacePicture _ _) = nestRightPicture k l p r ∧
      (∀ q z, ι (R.bordism.inCollar (q, z)) =
        planePoint (rightCentres (nestHole ((Equiv.sumAssoc _ _ _).symm q)).1) 0 +
          rightRates (nestHole ((Equiv.sumAssoc _ _ _).symm q)).1 (halfLineCoord z) •
            ((nestHole ((Equiv.sumAssoc _ _ _).symm q)).2 : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ y, ι (R.bordism.outCollar y) = RadialCollar.halfCollar 0 (-1 / 4) 4 y := by
  subst hn
  obtain ⟨R, ι, h⟩ := exists_nestRight r k l p
  exact ⟨cobordism k (l + p) r, R, ι, isPants_cobordism k (l + p) r, h⟩

variable {P : StatePairing r}

/-- The two iterated pants give one vector after composition with any state. -/
theorem IsStatePairing.vector_eq_of_pants_assoc (hr : ¬ 4 ∣ r) (hP : IsStatePairing P)
    {k l p kl lp n : ℤ} {B : DecoratedSurface r}
    {Q₁ : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r kl)}
    {Q₂ : DecoratedCobordism ((gradingSphere r kl).disjointUnion (gradingSphere r p))
      (gradingSphere r n)}
    {Q₁' : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r p))
      (gradingSphere r lp)}
    {Q₂' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r lp))
      (gradingSphere r n)} {R R'}
    (h₁ : Q₁.IsPants k l) (h₂ : Q₂.IsPants kl p) (h₁' : Q₁'.IsPants l p)
    (h₂' : Q₂'.IsPants k lp)
    (hR : IsComposite (Q₁.disjointSum (gradingSphere r p).identityCylinder) Q₂ R)
    (hR' : IsComposite ((gradingSphere r k).identityCylinder.disjointSum Q₁') Q₂' R')
    {W X X'} (hX : IsComposite W (B.identityCylinder.disjointSum R) X)
    (hX' : IsComposite W (B.identityCylinder.disjointSum
      (R'.relabelIn (Relabelling.sumAssoc _ _ _))) X') :
    universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
      universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X' := by
  obtain rfl : kl = k + l := h₁.1
  obtain rfl : lp = l + p := h₁'.1
  have hn : n = k + (l + p) := h₂'.1
  obtain rfl : n = k + l + p := h₂.1
  obtain ⟨R₀, ι, hc₀, hι, hw, ha, ha', hpic, hin, hout⟩ := exists_nestLeft r k l p
  obtain ⟨M, R₁, ι', hM, hc₁, hι', hw', hb, hb', hpic', hin', hout'⟩ :=
    exists_nestRight_degree (r := r) hn
  have hK : R.IsDiffeomorphic R₀ :=
    ((hR.of_isDiffeomorphic ((h₁.isDiffeomorphic (isPants_cobordism k l r)).disjointSum
      (isDiffeomorphic_refl _)) (h₂.isDiffeomorphic (isPants_cobordism (k + l) p r))
        (isDiffeomorphic_refl R))).isDiffeomorphic hc₀
  have hK' : (R'.relabelIn (Relabelling.sumAssoc _ _ _)).IsDiffeomorphic
      (R₁.relabelIn (Relabelling.sumAssoc _ _ _)) :=
    IsDiffeomorphic.relabelIn ((hR'.of_isDiffeomorphic ((isDiffeomorphic_refl _).disjointSum
      (h₁'.isDiffeomorphic (isPants_cobordism l p r))) (h₂'.isDiffeomorphic hM)
        (isDiffeomorphic_refl R')).isDiffeomorphic hc₁) _
  obtain ⟨φ, δ, x, x', A, A', hδ, hφ, hm, hz, hA, hA', hoff, hcp⟩ :=
    exists_nest_drawing k l p r
  let R₁' := R₁.relabelIn (Relabelling.sumAssoc (gradingSphere r k) (gradingSphere r l)
    (gradingSphere r p))
  let ι'' : R₁'.Carrier → EuclideanSpace ℝ (Fin 3) := ι'
  have hi' : ∀ q z, ι'' (R₁'.bordism.inCollar (q, z)) =
      planePoint (rightCentres (nestHole q).1) 0 +
        rightRates (nestHole q).1 (halfLineCoord z) •
          ((nestHole q).2 : EuclideanSpace ℝ (Fin 3)) := fun q z ↦ by
    rcases q with (q | q) | q
    exacts [hin' (.inl q) z, hin' (.inr (.inl q)) z, hin' (.inr (.inr q)) z]
  obtain ⟨hρ0, hρ, hρd, hρle⟩ := nestRadius_spec (ρ := leftRates)
    (by intro i; fin_cases i <;> first | exact .inl rfl | exact .inr rfl)
  obtain ⟨hρ0', hρ', hρd', hρle'⟩ := nestRadius_spec (ρ := rightRates)
    (by intro i; fin_cases i <;> first | exact .inl rfl | exact .inr rfl)
  have hL : ((RibbonPicture.ofGraph R₀.graph).map (leftMove ∘ ι) : SpacePicture _ _) =
      (nestLeftPicture k l p r).map leftMove :=
    ((RibbonPicture.map_map _ (hι.1.mdifferentiable (by simp))
      (leftMove.mdifferentiable (by simp))).symm).trans (congrArg (RibbonPicture.map leftMove) hpic)
  have hR₁ : ((RibbonPicture.ofGraph R₁'.graph).map (rightMove ∘ ι'') : SpacePicture _ _) =
      (nestRightPicture k l p r).map rightMove :=
    ((RibbonPicture.map_map _ (hι'.1.mdifferentiable (by simp))
      (rightMove.mdifferentiable (by simp))).symm).trans
        (congrArg (RibbonPicture.map rightMove) hpic')
  rw [← hL] at hA hoff hcp
  rw [← hR₁] at hA' hoff
  have hΦ := fun i (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ ≤ 29 / 100) ↦
    leftMove_centre_add i hw
  have hΦ' := fun i (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ ≤ 29 / 100) ↦
    rightMove_centre_add i hw
  exact vector_eq_of_nest (R' := R₁') (ι' := ι'') hr hP hι (hι'.relabelIn _) (hw.trans hw'.symm)
    (nontrivial_strandColour (σ := true) hpic)
    (moved_inFace hΦ hρ0 hin) (moved_outFace (fun _ ↦ leftMove_of_far) hout)
    (moved_inFace hΦ' hρ0' hi') (moved_outFace (fun _ ↦ rightMove_of_far) hout')
    ⟨ha, ha'⟩ ⟨hb.relabelIn _, hb'.relabelIn _⟩
    (exists_outCollar_moved hι.1 (fun _ ↦ leftMove_of_far) hout)
    (exists_inCollar_moved hι.1 hΦ hρ0 hin hρ hρd hρle)
    (exists_outCollar_moved hι'.1 (fun _ ↦ rightMove_of_far) hout')
    (exists_inCollar_moved hι'.1 hΦ' hρ0' hi' hρ' hρd' hρle')
    hφ hm hz
    (UnrolledWeightModule.eval_nest_eq r _ _ _ _ k l p _ _ rfl rfl)
    ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_singleton_self _))), by
        simpa using UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0⟩
    hδ hA hA' hoff hcp hK hK' hX hX'

end Canon

end
