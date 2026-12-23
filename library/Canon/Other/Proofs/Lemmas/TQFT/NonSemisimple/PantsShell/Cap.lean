import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.InSpacePlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.LowerShell
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.PantsSide

/-!
# Pants of opposite degrees with their cap are drawn in the shell

Pants of opposite non-zero degrees and the ball with one arc read backwards, each drawn in the
shell with collars radial in space at the large sphere, fit smoothly along that sphere: their
composite is the shell picture.

## Main results

* `Canon.PantsShell.exists_isShellPicture`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.PantsShell

open RoundPants (slot leftCentre rightCentre region)
open DecoratedSurface (gradingSphere)
open Canon.Manifold

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The lowest points of the two small spheres are joined below in the round pants to that of the
large one. -/
private theorem joinedIn_south {c : E3} (hc : c = leftCentre ∨ c = rightCentre) :
    JoinedIn (region ∩ {v : E3 | v 2 ≤ 0}) (c + (SphereCurves.southPole : E3))
      ((4 : ℝ) • (SphereCurves.southPole : E3)) := by
  refine JoinedIn.of_segment_subset ?_
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  obtain rfl : b = 1 - a := by linarith
  have key : ∀ d : ℝ, d ^ 2 = 4 → ∀ v : E3, v 0 = a * d → v 1 = 0 → v 2 = -(4 - 3 * a) →
      v ∈ region ∩ {v : E3 | v 2 ≤ 0} := fun d hd v h0 h1 h2 ↦ by
    have hd' : d = 2 ∨ d = -2 := by
      rcases mul_eq_zero.1 (show (d - 2) * (d + 2) = 0 by linear_combination hd) with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    refine ⟨RoundPants.mem_region.2 ⟨?_, ?_, ?_⟩, show v 2 ≤ 0 by rw [h2]; linarith⟩ <;>
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    · rw [norm_sq, h0, h1, h2]
      rcases hd' with rfl | rfl <;> nlinarith
    · rw [RoundPants.norm_sq_sub_leftCentre, h0, h1, h2]
      rcases hd' with rfl | rfl <;> nlinarith
    · rw [RoundPants.norm_sq_sub_rightCentre, h0, h1, h2]
      rcases hd' with rfl | rfl <;> nlinarith
  rcases hc with rfl | rfl
  · exact key (-2) (by norm_num) _ (by simp [leftCentre, SphereCurves.southPole])
      (by simp [leftCentre, SphereCurves.southPole])
      (by simp [leftCentre, SphereCurves.southPole]; ring)
  · exact key 2 (by norm_num) _ (by simp [rightCentre, SphereCurves.southPole])
      (by simp [rightCentre, SphereCurves.southPole])
      (by simp [rightCentre, SphereCurves.southPole]; ring)

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

/-- In the shell too the base points of the pants are joined below to that of the large
sphere. -/
private theorem joinedIn_basePoint
    {P : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (gradingSphere r 0)} {ι : P.Carrier → E3}
    (hfl : ∀ y, ι (P.bordism.inFace (Sum.inl y)) = toShell (leftCentre + Subtype.val y))
    (hfr : ∀ y, ι (P.bordism.inFace (Sum.inr y)) = toShell (rightCentre + Subtype.val y))
    (hfo : ∀ y, ι (P.bordism.outFace y) = toShell ((4 : ℝ) • Subtype.val y)) :
    ∀ p ∈ P.basePoints, ι p 2 ≤ 0 → ∃ i, JoinedIn
      (toShell '' region ∩ {v : E3 | v 2 ≤ 0}) (ι p)
      (ι (P.bordism.outFace ((gradingSphere r 0).basePoint i))) := by
  have hlow : ∀ x ∈ region ∩ {v : E3 | v 2 ≤ 0},
      toShell x ∈ toShell '' region ∩ {v : E3 | v 2 ≤ 0} := fun x hx ↦
    ⟨⟨x, hx.1, rfl⟩, not_lt.1 fun h ↦
      (show x 2 ≤ 0 from hx.2).not_gt ((toShell_two_pos_iff (ne_focus_of_mem_region hx.1)).1 h)⟩
  have hjoin : ∀ {c : E3}, c = leftCentre ∨ c = rightCentre →
      JoinedIn (toShell '' region ∩ {v : E3 | v 2 ≤ 0})
        (toShell (c + (SphereCurves.southPole : E3)))
        (toShell ((4 : ℝ) • (SphereCurves.southPole : E3))) := fun hc ↦
    ((joinedIn_south hc).map_continuousOn fun x hx ↦
      (contDiffAt_toShell (ne_focus_of_mem_region hx.1)).continuousAt.continuousWithinAt).mono
      (image_subset_iff.2 hlow)
  have hsum : ∀ k, (∃ i, ((gradingSphere r l).disjointUnion (gradingSphere r (-l))).basePoint k =
      Sum.inl ((gradingSphere r l).basePoint i)) ∨
      ∃ i, ((gradingSphere r l).disjointUnion (gradingSphere r (-l))).basePoint k =
      Sum.inr ((gradingSphere r (-l)).basePoint i) := fun k ↦ by
    show (∃ i, Sum.map _ _ (finSumFinEquiv.symm k) = _) ∨ ∃ i, Sum.map _ _ _ = _
    rcases finSumFinEquiv.symm k with i | i
    exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]
  rintro _ (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩) -
  · refine ⟨⟨0, Nat.one_pos⟩, ?_⟩
    rw [hfo]
    obtain ⟨i, h⟩ | ⟨i, h⟩ := hsum k <;> rw [h]
    · rw [hfl]; exact hjoin (.inl rfl)
    · rw [hfr]; exact hjoin (.inr rfl)
  · refine ⟨k, JoinedIn.refl ?_⟩
    rw [hfo]
    exact (hjoin (.inl rfl)).target_mem

/-- Pants of opposite non-zero degrees followed by the cap are drawn as the shell picture. -/
theorem exists_isShellPicture (hl : l ≠ 0)
    {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (gradingSphere r 0)} (hQ : Q.IsPants l (-l)) :
    ∃ R ι, DecoratedCobordism.IsComposite Q (DoubledBall.cap r) R ∧ IsShellPicture R ι := by
  obtain ⟨P, ι₁, hQP, hP, hPo, hPi, hfl, hfr, hfo, hcl, hcr, hco, himg₁, hcp₁, hstr₁⟩ :=
    exists_pantsSide hl hQ
  obtain ⟨C, ι₂, hC, hC0, hCpl, hCi, hCf, hCc, himg₂, hstr₂⟩ := exists_capSide r
  obtain ⟨R, φ, hG⟩ := DecoratedCobordism.exists_isCollarGluing P C hPo hCi
  let σ : UnitSphere 2 × ℝ → E3 := fun p ↦
    toShell (RadialCollar.radius 1 4 p.2 • (p.1 : E3))
  have hne : ∀ y : UnitSphere 2, RadialCollar.radius 1 4 0 • (y : E3) ≠ focus := fun y e ↦ by
    have := congrArg norm e
    rw [RadialCollar.radius_zero, norm_smul, norm_eq_of_mem_sphere y,
      show ‖focus‖ = √3 by simp [focus, EuclideanSpace.norm_eq, Fin.sum_univ_three]] at this
    norm_num at this
    linarith [sqrt_three_lt_two]
  have hσ : ∀ y, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ σ (y, 0) := fun y ↦ by
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hρ : ContDiff ℝ ∞ (RadialCollar.radius 1 4) :=
      contDiff_const.mul (((contDiff_const.mul contDiff_collarProfile).div_const 4).exp)
    have hv : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
        fun p : UnitSphere 2 × ℝ ↦ RadialCollar.radius 1 4 p.2 • (p.1 : E3) :=
      (hρ.contMDiff.comp contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst)
    exact ContMDiffAt.comp (f := fun p : UnitSphere 2 × ℝ ↦
      RadialCollar.radius 1 4 p.2 • (p.1 : E3)) (y, (0 : ℝ))
      (contDiffAt_toShell (hne y)).contMDiffAt (hv _)
  have hσ₁ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      ι₁ (P.bordism.outCollar p) = σ (p.1, -halfLineCoord p.2) := fun y ↦ by
    have hsmall : ∀ᶠ p : UnitSphere 2 × EuclideanHalfSpace 1 in 𝓝 (y, 0),
        halfLineCoord p.2 < 1 / 16 :=
      ((contMDiff_halfLineCoord (n := 1)).continuous.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (by simp))
    filter_upwards [hco y, hsmall] with p hp hs
    rw [hp]
    simp only [σ, RadialCollar.radius, collarProfile_of_le hs.le,
      collarProfile_of_le (show -halfLineCoord p.2 ≤ 1 / 16 by
        linarith [halfLineCoord_nonneg p.2])]
    congr 4
    ring
  have hmeet : ∀ p q, ι₁ p = ι₂ q → ∃ y, p = P.bordism.outFace y := fun p q h ↦ by
    obtain ⟨x, hx, hx'⟩ := hP.2.2.2.2.1.subset ⟨p, rfl⟩
    obtain ⟨v, hv, hv'⟩ := hCpl.2.2.2.2.1.subset ⟨q, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    obtain ⟨hv1, rfl⟩ := eq_of_toShell_eq_outside hx hv (hx'.trans (h.trans hv'.symm))
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv1⟩,
      hP.2.1 (hx'.symm.trans (hfo ⟨v, mem_sphere_zero_iff_norm.2 hv1⟩).symm)⟩
  have hsc : IsSimplyConnected
      ((toShell '' region ∪ outside '' closedBall 0 1) ∩ {v : E3 | v 2 ≤ 0}) := by
    rw [image_union_image_outside]
    exact isSimplyConnected_lowerShell two_sub_sqrt_three_pos
      (by linarith [Real.sqrt_nonneg (3 : ℝ)])
  have hj₁ := joinedIn_basePoint hfl hfr hfo
  have hj₂ : ∀ q ∈ C.basePoints, ι₂ q 2 ≤ 0 → ∃ i, JoinedIn
      (outside '' closedBall 0 1 ∩ {v : E3 | v 2 ≤ 0}) (ι₂ q)
      (ι₂ (C.bordism.inFace ((gradingSphere r 0).basePoint i))) := by
    rintro _ (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩) h
    · exact ⟨k, JoinedIn.refl ⟨hCpl.2.2.2.2.1.subset ⟨_, rfl⟩, h⟩⟩
    · exact k.elim0
  have hmid : ∀ i j, ι₁ (P.bordism.outFace ((gradingSphere r 0).basePoint i)) 2 ≤ 0 →
      ι₁ (P.bordism.outFace ((gradingSphere r 0).basePoint j)) 2 ≤ 0 → Relation.ReflTransGen
        (fun i j ↦ JoinedIn (toShell '' region ∩ {v : E3 | v 2 ≤ 0})
              (ι₁ (P.bordism.outFace ((gradingSphere r 0).basePoint i)))
              (ι₁ (P.bordism.outFace ((gradingSphere r 0).basePoint j))) ∨
            JoinedIn (outside '' closedBall 0 1 ∩ {v : E3 | v 2 ≤ 0})
              (ι₂ (C.bordism.inFace ((gradingSphere r 0).basePoint i)))
              (ι₂ (C.bordism.inFace ((gradingSphere r 0).basePoint j)))) i j :=
    fun i j _ _ ↦ by
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      exact .refl
  obtain ⟨ι, hιl, hιr, hpl⟩ := DecoratedCobordism.IsCollarGluing.exists_isPlanarIn_union hG hP hCpl
    hsc hj₁ hj₂ hmid hmeet hσ hσ₁ hCc
  rw [image_union_image_outside] at hpl
  obtain ⟨hpic, hcoup, hstr⟩ := DecoratedCobordism.IsCollarGluing.picture_inSpace hG
    (hpl.1.mdifferentiable (by simp)) hιl hιr
  have hin : ∀ p, ι (R.bordism.inCollar p) = ι₁ (P.bordism.inCollar p) := fun p ↦
    (congrArg ι (hG.inCollar p)).trans (hιl _)
  refine ⟨R, ι, ⟨P, C, R, hQP, hC, DecoratedCobordism.isDiffeomorphic_refl _, hG.isGluing⟩,
    ⟨hpl, hG.hasAdaptedInCollar hPi, fun y ↦ (hin _).trans (hfl y), fun y ↦ (hin _).trans (hfr y),
      fun y ↦ (hcl y).mono fun p hp ↦ (hin _).trans hp,
      fun y ↦ (hcr y).mono fun p hp ↦ (hin _).trans hp, ?_, ?_, ?_⟩⟩
  · rw [hpic, himg₁, himg₂, ← image_union]
  · have : IsEmpty (Fin C.graph.numCoupons) := by rw [hC0]; infer_instance
    rw [hcoup, hcp₁, show C.graph.couponsAlong ι₂ = ∅ from range_eq_empty _, union_empty]
  · intro q hq
    exact (hstr.subset hq).imp (hstr₁ q) (hstr₂ q)

end Canon.PantsShell

end
