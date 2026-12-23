import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Substitution
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Cap
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Drawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakePictureExists
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakeTwin
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.StraightDrawing

/-!
# The snake of opposite spheres

A pair of opposite spheres created beside a sphere, whose first two spheres are closed by pants and
the cap, lies in space in a round shell as the snake. There it differs from the straight cylinder
inside one cube, where the two show diagrams with proportional values, so it acts as a non-zero
multiple of the identity.

## Main results

* `Canon.IsStatePairing.exists_snake`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface Canon.Manifold
open Skein (RibbonPicture SpacePicture closedBox columnBox IsPositiveEmbedding)
open RoundPants (leftCentre)
open PantsShell

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- The colours of round pants are nonzero modules. -/
private theorem nontrivial_colour (k l : ℤ) (i : Fin 6) :
    Nontrivial (RoundPants.colour k l r i).obj := by
  have h1 : Nontrivial (UnrolledWeightModule.highestWeightModule r 0).obj :=
    inferInstanceAs (Nontrivial (Fin r → ℂ))
  have h2 : ∀ j : ℤ, Nontrivial ((UnrolledWeightModule.periodicity r).obj ⟨j⟩).obj :=
    fun _ ↦ inferInstanceAs (Nontrivial ℂ)
  fin_cases i
  exacts [h1, h1, h1, h2 _, h2 _, h2 _]

/-- The colours of the marked points of a grading sphere are nonzero modules. -/
private theorem nontrivial_point (l : ℤ) (i : Fin (gradingSphere r l).numPoints) :
    Nontrivial ((gradingSphere r l).colour i).obj := by
  show Nontrivial (gradingColour r l ((gradingSlots l).get i)).obj
  generalize (gradingSlots l).get i = m
  fin_cases m
  · exact inferInstanceAs (Nontrivial (Fin r → ℂ))
  · exact inferInstanceAs (Nontrivial ℂ)
  · exact inferInstanceAs (Nontrivial (Fin r → ℂ))

/-- The strands of a snake picture are coloured by nonzero modules. -/
private theorem nontrivial_strandColour {l : ℤ}
    {S : DecoratedCobordism (gradingSphere r l) ((empty r).disjointUnion (gradingSphere r l))}
    {ι : S.Carrier → E3} (h : IsSnakePicture S ι) (e : S.graph.Strand) :
    Nontrivial (S.graph.strandColour e).obj := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ S.graph.domain e := by
    rcases e with i | i
    exacts [⟨0, mem_univ _⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩]
  obtain ⟨q, hq, hc⟩ : ∃ q ∈ S.graph.strandsAlong (𝓡 3) ι univ, q.1 = S.graph.strandColour e :=
    ⟨_, ⟨e, t, ht, mem_univ _, rfl⟩, rfl⟩
  rw [← hc]
  rcases h.strands q hq with ⟨i, w, -, rfl⟩ | (⟨i, u, -, -, hq, -⟩ | ⟨u, -, -, hq, -⟩) |
    (⟨i, u, -, -, hq, -⟩ | ⟨u, -, -, hq, -⟩)
  · exact nontrivial_point l i
  all_goals rw [hq]; exact nontrivial_colour l (-l) _

/-- On the southern pole the left shells lie strictly below the plane. -/
private theorem leftShell_south (w : ℝ) : leftShell w (SphereCurves.southPole : E3) 2 < 0 := by
  have hv : ‖(SphereCurves.southPole : E3)‖ = 1 := norm_eq_of_mem_sphere _
  have hN : 0 < ‖leftCentre + (SphereCurves.southPole : E3) - focus‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (left_add_ne_focus hv))) 2
  have e : leftShell w (SphereCurves.southPole : E3) 2 = Real.exp (w + sphereHeight) *
      (2 * √3 / ‖leftCentre + (SphereCurves.southPole : E3) - focus‖ ^ 2 *
        (SphereCurves.southPole : E3) 2) := by
    simp [leftShell, toShell, middle, flip_apply]
    simp [focus, leftCentre_eq]
  rw [e]
  refine mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_pos_of_neg
    (div_pos (by positivity) hN) ?_)
  simp [SphereCurves.southPole]

/-- The chart of the snake puts its cube in the closed upper half. -/
private theorem snakeChart_two_nonneg {z : E3} (hz : z ∈ closedBox) : 0 ≤ snakeChart z 2 := by
  have h0 := (abs_le.1 (hz 0)).2
  have h := one_add_laneSq_pos (snakeCoords z)
  simp only [snakeChart, chart, PiLp.smul_apply, smul_eq_mul]
  refine mul_nonneg (div_nonneg (Real.exp_pos _).le h.le) ?_
  simp [snakeCoords]
  linarith

/-- For `l ≠ 0` a pair of spheres of degrees `-l` and `l` created beside one of degree `l`, whose
first two are closed by pants and the cap, acts as a non-zero multiple of the identity. -/
theorem IsStatePairing.exists_snake (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) {l : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (gradingSphere r 0)}
    (hl : l ≠ 0) (hQ : Q.IsPants l (-l)) :
    ∃ (E : DecoratedCobordism (empty r)
        ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
      ∀ {R S}, IsComposite Q (DoubledBall.cap r) R →
        IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
            (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)
          ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
            (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
              (gradingSphere r l)).symm) S →
        ActsAs P a S ((gradingSphere r l).identityCylinder.relabel
          (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l))) := by
  obtain ⟨R₀, ιR, hR₀, hshell⟩ := exists_isShellPicture hl hQ
  obtain ⟨E, ιE, hE, hw⟩ := hshell.exists_isCreationPicture
  obtain ⟨S₀, ι, hS₀, hpic, hw₀⟩ := exists_isSnakePicture hshell hE hw
  obtain ⟨M, ψ, hM, hMa, hMa', hMw, hψ, hψin, hψout, hψpic, hMpl⟩ :=
    exists_straightTwin hpic hw₀
  let d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (snakeEnds l r) (snakeEnds l r) := ⟨snakeSlices l r, isPath_snakeSlices hl⟩
  obtain ⟨a, ha, hd⟩ := exists_eval_snake hl d rfl
  refine ⟨E, a, ha, fun {R S} hR hS B W X X' hX hX' ↦ ?_⟩
  have hSS : S.IsDiffeomorphic S₀ :=
    (hS.of_isDiffeomorphic (isDiffeomorphic_refl _)
      (((hR.isDiffeomorphic hR₀).disjointSum (isDiffeomorphic_refl _)).relabelIn _)
        (isDiffeomorphic_refl S)).isDiffeomorphic hS₀
  obtain ⟨hι₁, hι₂, hι₃, hι₄, hι₅, -⟩ := id hpic.isPlanarIn
  obtain ⟨hg₁, hg₂, hg₃, -, -, -, -, hzero⟩ := id hMpl
  obtain ⟨χ, hχ, hval⟩ := RoundPants.exists_lift_chart (o := S₀.bordism.orientation) hι₁ hι₂ hι₃
    hι₄ isPositiveEmbedding_snakeChart
    (by
      rw [hι₅]
      rintro _ ⟨z, rfl⟩
      exact snakeRegion.inner_subset_closed (snakeChart_mem_inner z))
  obtain ⟨⟨A, hA, hrow, hrow', hres⟩, hoff, hcp⟩ :=
    exists_snakeDrawing hl hpic d rfl one_pos
  obtain ⟨A', hA', hrowA, hrowA', hresA⟩ := exists_straightDrawing (r := r) hl one_pos
  rw [← hψpic] at hoff hresA
  have hbox : ι ⁻¹' (snakeChart '' closedBox) = χ '' closedBox := by
    rw [← show ι ∘ χ = snakeChart from funext hval, image_comp, hι₂.preimage_image]
  have hnorm : ∀ (u v : ℝ) (p : UnitSphere 2 × Icc (0 : ℝ) 1),
      ‖cylinderMap u v p‖ = Real.exp (shellHeight u v p.2) :=
    fun u v p ↦ norm_cylinderMap u v p
  have hin : ∀ y : UnitSphere 2, ι (S₀.bordism.inFace y) =
      cylinderMap snakeLow (-sphereHeight) (y, 0) := fun y ↦
    (hpic.inCollar_eq y 0).trans
      (congrArg (cylinderMap _ _) ((gradingSphere r l).identityBordism_inFace y))
  have hout : ∀ y : UnitSphere 2, ι (S₀.bordism.outFace (Sum.inr y)) =
      cylinderMap (3 * sphereHeight) snakeHigh (y, 1) := fun y ↦
    (hpic.outCollar_eq y 0).trans
      (congrArg (cylinderMap _ _) ((gradingSphere r l).identityBordism_outFace y))
  have hb : ∀ x ∈ (collarModel 2).boundary S₀.Carrier, ι x ∉ snakeRegion.inner := by
    intro x hx h
    rw [RoundRegion.mem_inner] at h
    rw [S₀.bordism.boundary_eq] at hx
    rcases hx with ⟨⟨(y : UnitSphere 2), u⟩, rfl : u = 0, rfl⟩ | ⟨⟨y, u⟩, rfl : u = 0, rfl⟩
    · have h' := h.2 (0 : Fin 1)
      rw [show ι (S₀.bordism.inCollar (y, 0)) = _ from hin y] at h'
      simp [snakeRegion, hnorm, shellHeight_zero] at h'
    · rcases y with y | (y : UnitSphere 2)
      · exact isEmptyElim y
      have h' := h.1
      rw [show ι (S₀.bordism.outCollar (Sum.inr y, 0)) = _ from hout y] at h'
      simp [snakeRegion, hnorm, shellHeight_one] at h'
  have hbase : ∀ x ∈ S₀.basePoints, ι x 2 < 0 := by
    rintro x (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · refine (congrArg (fun v : E3 ↦ v 2) (hin _)).trans_lt ?_
      exact leftShell_south _
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i
      · exact i.elim0
      rw [show ((empty r).disjointUnion (gradingSphere r l)).basePoint
          (finSumFinEquiv (Sum.inr i)) = Sum.inr SphereCurves.southPole by
        simp [DecoratedSurface.disjointUnion, DecoratedSurface.sumBasePoint]
        rfl]
      refine (congrArg (fun v : E3 ↦ v 2) (hout _)).trans_lt ?_
      exact leftShell_south _
  have hcol : ∀ e u u', UnrolledWeightModule.weightDegree u (S₀.graph.strandColour e) →
      UnrolledWeightModule.weightDegree u' (S₀.graph.strandColour e) → u = u' := by
    intro e u u' h h'
    have := nontrivial_strandColour hpic e
    exact UnrolledWeightModule.weightDegree_inj (X := S₀.graph.strandColour e) h h'
  have hvar : S₀.IsVariation M ψ (χ '' closedBox) := by
    refine hpic.isPlanarIn.isVariation_of_picture hb (by simp [snakeRegion])
      (fun _ ↦ by simp [snakeRegion]) hbase hcol hψ hMw hψin hψout hχ
      (fun w hw' ↦ (snakeChart_two_nonneg hw').trans_eq
        (congrArg (fun v : E3 ↦ v 2) (hval w).symm)) ?_ ?_ hzero
    · rw [← hbox]
      refine RibbonPicture.eq_of_map_eq (J := 𝓡 3) hι₂.injOn (fun z _ ↦ hι₃ z) (subset_univ _)
        (subset_univ _) ?_ (fun e he ↦ RibbonPicture.proj_direction_ofGraph _ e he.1) ?_
      · rintro _ ⟨⟨e, he, rfl⟩, -⟩
        exact congrArg ψ (RibbonPicture.proj_direction_ofGraph _ e he)
      · rw [← preimage_compl, ← RibbonPicture.restrict_map, ← RibbonPicture.restrict_map,
          RibbonPicture.map_map _ (ψ.mdifferentiable (by simp)) (hι₁.mdifferentiable (by simp))]
        exact hoff.symm
    · intro c q hq
      rw [← hbox]
      exact hcp _ ⟨(fun u : Icc (0 : ℝ × ℝ) 1 ↦ S₀.graph.coupon c u, _), ⟨c, rfl⟩, rfl⟩ ⟨q, hq⟩
  have hψχ : IsPositiveEmbedding M.bordism.orientation (ψ.symm ∘ χ) :=
    hχ.comp ψ.symm.contMDiff ψ.symm.injective hψ.symm_diffeomorph
  exact hP.vector_eq_smul_of_showsInCube (M₀ := S₀) (M₁ := M) hr hχ hvar
    (RoundPants.showsInCube_of_space hι₁ hι₂ hι₃ hχ hval rfl hres hA hrow hrow')
    (RoundPants.showsInCube_of_space hg₁ hg₂ hg₃ hψχ
      (fun z ↦ (congrArg ι (ψ.apply_symm_apply _)).trans (hval z)) rfl hresA hA' hrowA hrowA')
    one_pos
    ⟨_, List.mem_append_left _ List.mem_cons_self, by
      simpa [RoundPants.colour] using
        UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0⟩
    (hd.trans (congrArg (a • ·) (SlicedTangle.eval_id _ _ _).symm))
    hpic.hasAdaptedCollar hpic.hasAdaptedInCollar hMa hMa' hSS hM.symm hX hX'

end Canon

end
