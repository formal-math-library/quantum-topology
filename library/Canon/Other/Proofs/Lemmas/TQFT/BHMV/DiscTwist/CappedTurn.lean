import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeColour
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.RoundTwist

/-!
# The twist polynomial on a tube twists what passes through it

Turned above the slit and then, by a family of rotations about the axis, by the rest of a whole
turn, space is moved only inside a cylinder about the round tube, where each level is rotated by
an angle rising from none to a whole turn. So the tube coloured by the twist polynomial beside a
link is the link with what passes through the tube twisted once, and the same holds in every
positive chart of space, which an ambient isotopy straightens on the cylinder.

## Main definitions

* `Canon.RoundTube.cappedTurn`: the twist of the cylinder;
* `Canon.RoundTube.chartTurn`: the twist in a chart;
* `Canon.RoundTube.chartCores`: parallel cores of the tube in a chart.

## Main results

* `Canon.RoundTube.exists_union_chart`: the blow-down in a chart.
-/

noncomputable section

open Set Function Real Polynomial
open scoped Manifold ContDiff

namespace Canon.RoundTube

open BHMVPlanar (slitTurn slitCompl)
open BHMVPlanar.LongitudeColour (slab place mem_slab_of_mem_tube)
open Skein.Torus (threaded)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The rotation by `θ` about the axis of the tube. -/
def axisRotation (θ : ℝ) (q : E3) : E3 :=
  !₂[3 + ((q 0 - 3) * cos θ - q 1 * sin θ), (q 0 - 3) * sin θ + q 1 * cos θ, q 2]

/-- Rotations about the axis add. -/
lemma axisRotation_axisRotation (θ φ : ℝ) (q : E3) :
    axisRotation θ (axisRotation φ q) = axisRotation (θ + φ) q := by
  ext i
  fin_cases i <;> simp [axisRotation, cos_add, sin_add] <;> ring

/-- A rotation by whole turns is the identity. -/
lemma axisRotation_int_mul_two_pi (m : ℤ) (q : E3) : axisRotation (m * (2 * π)) q = q := by
  have h : sin (m * (2 * π)) = 0 := by simpa using sin_periodic.int_mul m 0
  ext i
  fin_cases i <;> simp [axisRotation, cos_int_mul_two_pi, h]

/-- The squared distance from the axis. -/
def axisSq (q : E3) : ℝ := (q 0 - 3) ^ 2 + q 1 ^ 2

@[simp] lemma axisSq_axisRotation (θ : ℝ) (q : E3) : axisSq (axisRotation θ q) = axisSq q := by
  simp [axisSq, axisRotation]
  linear_combination ((q 0 - 3) ^ 2 + q 1 ^ 2) * sin_sq_add_cos_sq θ

@[simp] lemma axisRotation_apply_two (θ : ℝ) (q : E3) : axisRotation θ q 2 = q 2 := by
  simp [axisRotation]

/-- The share of a turn made at the distance of a point from the axis. -/
def radialStep (q : E3) : ℝ := smoothTransition ((axisSq q - 25 / 16) / (3 / 2))

@[simp] lemma radialStep_axisRotation (θ : ℝ) (q : E3) :
    radialStep (axisRotation θ q) = radialStep q := by
  simp [radialStep]

/-- The turn above the slit is a rotation about the axis. -/
lemma slitTurn_eq_axisRotation (q : E3) :
    slitTurn 0 (1 / 2) 1 q = axisRotation (if 1 / 2 < q 2 then 2 * π * radialStep q else 0) q := by
  simp only [slitTurn]
  split_ifs with h
  · ext i
    fin_cases i <;>
      simp [StandardSurface.turn, StandardSurface.angle, StandardSurface.sqDist,
        StandardSurface.innerRadius, StandardSurface.outerRadius, StandardSurface.centreBetween,
        axisRotation, radialStep, axisSq] <;>
      norm_num
  · simpa using (axisRotation_int_mul_two_pi 0 q).symm

/-- The rest of a whole turn, by the share `s`. -/
def capShift (σ : ℝ → ℝ) (s : ℝ) (q : E3) : E3 :=
  axisRotation (s * (2 * π * σ (q 2) * (1 - radialStep q))) q

/-- The twist of the cylinder about the tube. -/
def cappedTurn (σ : ℝ → ℝ) (q : E3) : E3 := capShift σ 1 (slitTurn 0 (1 / 2) 1 q)

/-- The cylinder outside which nothing is moved. -/
def cylinder : Set E3 := {q | axisSq q ≤ 4 ∧ |q 2 - 1 / 2| ≤ 1 / 2}

/-- The cylinder is compact. -/
lemma isCompact_cylinder : IsCompact cylinder := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_closedBall.subset
    (s := cylinder) (t := Metric.closedBall 0 6) fun q hq => ?_)
  · exact (isClosed_le (by unfold axisSq; fun_prop : Continuous axisSq) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous fun q : E3 => |q 2 - 1 / 2|) continuous_const)
  · obtain ⟨h1, h2⟩ := hq
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    simp only [axisSq] at h1
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
    refine ⟨by norm_num, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    obtain ⟨h5, h6⟩ := abs_le.1 (abs_le_of_sq_le_sq (show (q 0 - 3) ^ 2 ≤ 2 ^ 2 by
      nlinarith [sq_nonneg (q 1)]) zero_le_two)
    nlinarith

variable {σ : ℝ → ℝ}

lemma contDiff_capShift (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun p : ℝ × E3 => capShift σ p.1 p.2 := by
  have hq : ∀ i, ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun p : ℝ × E3 => radialStep p.2 :=
    smoothTransition.contDiff.comp
      ((((((hq 0).sub contDiff_const).pow 2).add ((hq 1).pow 2)).sub contDiff_const).div_const _)
  have hθ : ContDiff ℝ ∞ fun p : ℝ × E3 => p.1 * (2 * π * σ (p.2 2) * (1 - radialStep p.2)) :=
    contDiff_fst.mul ((contDiff_const.mul (hσ.comp (hq 2))).mul (contDiff_const.sub hr))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [capShift, axisRotation]
  · exact contDiff_const.add ((((hq 0).sub contDiff_const).mul (contDiff_cos.comp hθ)).sub
      ((hq 1).mul (contDiff_sin.comp hθ)))
  · exact (((hq 0).sub contDiff_const).mul (contDiff_sin.comp hθ)).add
      ((hq 1).mul (contDiff_cos.comp hθ))
  · exact hq 2

lemma capShift_neg_capShift (s : ℝ) (q : E3) : capShift σ (-s) (capShift σ s q) = q := by
  simp only [capShift, axisRotation_apply_two, radialStep_axisRotation, axisRotation_axisRotation]
  convert axisRotation_int_mul_two_pi 0 q using 2
  simp

lemma contDiff_capShift_apply (hσ : ContDiff ℝ ∞ σ) (s : ℝ) : ContDiff ℝ ∞ (capShift σ s) :=
  (contDiff_capShift hσ).comp (contDiff_const.prodMk contDiff_id)

lemma injective_mfderiv_capShift (hσ : ContDiff ℝ ∞ σ) (s : ℝ) (q : E3) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (capShift σ s) q) := by
  have hd : ∀ t : ℝ, ∀ x : E3, MDifferentiableAt (𝓡 3) (𝓡 3) (capShift σ t) x := fun t x =>
    (contDiff_capShift_apply hσ t).contMDiff.mdifferentiableAt (by simp)
  refine LeftInverse.injective (g := mfderiv (𝓡 3) (𝓡 3) (capShift σ (-s)) (capShift σ s q))
    fun v => ?_
  have h := mfderiv_comp q (hd (-s) _) (hd s q)
  rw [show capShift σ (-s) ∘ capShift σ s = id from funext (capShift_neg_capShift s),
    mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- Inside the hole of the tube the twist rotates each level by its angle. -/
lemma cappedTurn_of_le {q : E3} (h : axisSq q ≤ 25 / 16) :
    cappedTurn σ q = axisRotation (2 * π * σ (q 2)) q := by
  have hr : radialStep q = 0 := smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  rw [cappedTurn, capShift, slitTurn_eq_axisRotation]
  simp [axisRotation_axisRotation, hr]

variable (h0 : ∀ z ≤ 1 / 8, σ z = 0) (h1 : ∀ z, 7 / 8 ≤ z → σ z = 1)
include h0 h1

/-- Outside the cylinder nothing is moved. -/
lemma cappedTurn_of_notMem {q : E3} (hq : q ∉ cylinder) : cappedTurn σ q = q := by
  simp only [cappedTurn, capShift, slitTurn_eq_axisRotation, axisRotation_apply_two,
    radialStep_axisRotation, axisRotation_axisRotation, one_mul]
  by_cases h : axisSq q ≤ 4
  · have hz : q 2 < 0 ∨ 1 < q 2 := by
      by_contra hc
      push Not at hc
      exact hq ⟨h, abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
    rcases hz with hz | hz
    · rw [if_neg (by linarith), h0 _ (by linarith)]
      convert axisRotation_int_mul_two_pi 0 q using 2
      simp
    · rw [if_pos (by linarith), h1 _ (by linarith)]
      convert axisRotation_int_mul_two_pi 1 q using 2
      push_cast
      ring
  · have hr : radialStep q = 1 := smoothTransition.one_of_one_le
      ((one_le_div (by norm_num)).2 (by linarith))
    rw [hr]
    split_ifs
    · convert axisRotation_int_mul_two_pi 1 q using 2; simp
    · convert axisRotation_int_mul_two_pi 0 q using 2; simp

omit h0 h1 in
/-- The twist keeps the cylinder. -/
lemma cappedTurn_mem {q : E3} (hq : q ∈ cylinder) : cappedTurn σ q ∈ cylinder := by
  rw [cappedTurn, capShift, slitTurn_eq_axisRotation]
  simpa [cylinder] using hq

/-! ### In a chart -/

/-- The twist of the cylinder in a chart, the identity outside it. -/
def chartTurn (Γ : E3 → E3) (σ : ℝ → ℝ) : E3 → E3 := extend Γ (Γ ∘ cappedTurn σ) id

/-- The parallel cores of the tube, framed away from the axis, in a chart. -/
def chartCores (Γ : E3 → E3) (n : ℕ) : Set (TangentBundle (𝓡 3) E3) :=
  ⋃ i : Fin n, range fun t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Γ ∘ tube)
    (SolidTorus.coverPoint (SolidTorus.windingCurve 1 0 (i : ℕ) t)
      (SolidTorus.windingFraming 0 0 Complex.I t))

omit h0 h1 in
/-- The closed tube lies in the slab of the round tube. -/
lemma closure_range_tube_subset : closure (range tube) ⊆ slab 3 (1 / 2) 1 := fun q hq => by
  have h := mem_slab_of_mem_tube 3 (1 / 2) one_pos hq
  have e : place 3 (1 / 2) (one_pos : (0 : ℝ) < 1).ne' q = q := by
    rw [BHMVPlanar.LongitudeColour.place_apply]
    ext i
    fin_cases i <;> simp
  rwa [e] at h

omit h0 h1 in
/-- The slab lies in the cylinder. -/
lemma slab_subset_cylinder : slab 3 (1 / 2) 1 ⊆ cylinder := fun q ⟨_, hq, hz⟩ =>
  ⟨by simp only [axisSq]; linarith, by linarith⟩

variable {Γ : E3 → E3} (hΓ : Skein.IsPositiveEmbedding (standardOrientation 3) Γ)
include hΓ

/-- An isotopy that straightens the chart on the cylinder conjugates the twist to that in the
chart. -/
lemma conj_cappedTurn {ψ : AmbientIsotopy} (hψ : ∀ q ∈ cylinder, ψ.toFun 1 (Γ q) = q) :
    (fun x => ψ.invFun 1 (cappedTurn σ (ψ.toFun 1 x))) = chartTurn Γ σ := by
  have hcyl : ∀ {x : E3}, ψ.toFun 1 x ∈ cylinder → x = Γ (ψ.toFun 1 x) := fun {x} h =>
    ψ.injective_toFun 1 (hψ _ h).symm
  funext x
  by_cases hx : x ∈ range Γ
  · obtain ⟨q, rfl⟩ := hx
    rw [chartTurn, hΓ.1.injective.extend_apply, comp_apply]
    by_cases hq : q ∈ cylinder
    · rw [hψ q hq]
      exact ψ.injective_toFun 1 (by rw [ψ.right_inv, hψ _ (cappedTurn_mem hq)])
    · have hn : ψ.toFun 1 (Γ q) ∉ cylinder := fun h => hq (by
        rw [hΓ.1.injective (hcyl h)]; exact h)
      rw [cappedTurn_of_notMem h0 h1 hn, ψ.left_inv, cappedTurn_of_notMem h0 h1 hq]
  · rw [chartTurn, extend_apply' _ _ _ (by simpa [mem_range] using hx), id_eq,
      cappedTurn_of_notMem h0 h1 (fun h => hx ⟨_, (hcyl h).symm⟩), ψ.left_inv]

/-- Off the slab of the tube the twist in a chart is differentiable. -/
lemma mdifferentiableAt_chartTurn (hσ : ContDiff ℝ ∞ σ) {x : E3}
    (hx : x ∉ Γ '' slab 3 (1 / 2) 1) : MDifferentiableAt (𝓡 3) (𝓡 3) (chartTurn Γ σ) x := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id hΓ isCompact_cylinder
  rw [← conj_cappedTurn h0 h1 hΓ hψ]
  have hm : ψ.toFun 1 x ∈ slitCompl 0 (1 / 2) := mem_slitCompl_of_mem_outside fun hc => by
    have hs := closure_range_tube_subset hc
    exact hx ⟨_, hs, ψ.injective_toFun 1 (hψ _ (slab_subset_cylinder hs))⟩
  exact (((ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).contMDiff.mdifferentiableAt
    (by simp)).comp _ (((contDiff_capShift_apply hσ 1).contMDiff.mdifferentiableAt (by simp)).comp _
      ((BHMVPlanar.contMDiffAt_slitTurn hm).mdifferentiableAt (by simp)))).comp x
    ((ψ.contDiff_toFun 1).contMDiff.mdifferentiableAt (by simp))

variable {K : Type*} [Field K] {B : Kˣ} {r : ℕ}

open SkeinModule in
/-- At a primitive `4r`-th root of unity the tube of a chart coloured by the twist polynomial,
beside a link which misses the slab of the tube, is the link twisted in the chart. -/
theorem exists_union_chart (hσ : ContDiff ℝ ∞ σ) (hA : IsPrimitiveRoot B (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (Z : FramedLink (𝓡 3) E3)
    (hZ : Disjoint Z.image (Γ '' slab 3 (1 / 2) 1)) :
    ∃ (W : FramedLink (𝓡 3) E3)
      (Ψ : SkeinAlgebra Skein.Torus.orientation K B →ₗ[K] SkeinModule (standardOrientation 3) K B),
      W.support = tangentMap (𝓡 3) (𝓡 3) (chartTurn Γ σ) '' Z.support ∧
      Ψ (aeval (threaded B 1 0) (Skein.twistPolynomial B r)) = mk _ K B W ∧
      ∀ (n : ℕ) (U : FramedLink (𝓡 3) E3), U.support = chartCores Γ n ∪ Z.support →
        mk _ K B U = Ψ (threaded B 1 0 ^ n) := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id hΓ isCompact_cylinder
  set χ := ψ.toFun 1
  have hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ χ := (ψ.contDiff_toFun 1).contMDiff
  have hχ' : ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ.invFun 1) :=
    (ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  -- the straightened link misses the tube
  set Z₀ := Skein.SpaceBracket.moved ψ Z with hZ₀def
  have hZ₀ : Disjoint Z₀.image (slab 3 (1 / 2) 1) := by
    rw [Skein.SpaceBracket.image_moved]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hs
    exact disjoint_left.1 hZ hx
      ⟨χ x, hs, ψ.injective_toFun 1 (hψ _ (slab_subset_cylinder hs))⟩
  obtain ⟨rest, hrest⟩ := FramedLink.exists_map_eq (contMDiff_subtype_val (U := outside))
    Subtype.val_injective (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _) Z₀
    (fun q hq => ⟨⟨q, fun hc => disjoint_left.1 hZ₀ hq (closure_range_tube_subset hc)⟩, rfl⟩)
  have hrest' : tangentMap (𝓡 3) (𝓡 3) (Subtype.val : outside → E3) '' rest.support = Z₀.support :=
    by rw [← hrest, FramedLink.support_map]
  -- the turned link, moved back
  have hshift := contDiff_capShift hσ
  have hs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (capShift σ s ∘ turnOutside) := fun s =>
    (contDiff_capShift_apply hσ s).contMDiff.comp contMDiff_turnOutside
  have hi : ∀ s, Injective (capShift σ s ∘ turnOutside) := fun s =>
    (LeftInverse.injective (capShift_neg_capShift s)).comp turnOutside_injective
  have hd : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (capShift σ s ∘ turnOutside) x) := fun s x => by
    rw [mfderiv_comp x ((contDiff_capShift_apply hσ s).contMDiff.mdifferentiableAt (by simp))
      (contMDiff_turnOutside.mdifferentiableAt (by simp))]
    exact (injective_mfderiv_capShift hσ s _).comp (injective_mfderiv_turnOutside x)
  have hχ'd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (ψ.invFun 1) x) := fun x => by
    refine LeftInverse.injective (g := mfderiv (𝓡 3) (𝓡 3) χ (ψ.invFun 1 x)) fun v => ?_
    have h := mfderiv_comp x (hχ.mdifferentiableAt (by simp)) (hχ'.mdifferentiableAt (by simp))
    rw [show χ ∘ ψ.invFun 1 = id from funext (ψ.right_inv 1), mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  set W₁ := rest.map (hs 1) (hi 1) (hd 1) with hW₁
  set W := W₁.map hχ' (LeftInverse.injective (ψ.right_inv 1)) hχ'd with hWdef
  refine ⟨W, ((union₂ K B contMDiff_tube tube_injective isOrientationPreserving_tube
      contMDiff_subtype_val Subtype.val_injective
      (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) outside)
      disjoint_range_tube_outside).flip (mk _ K B rest)).comp (LensSpace.shellMap K B),
    ?_, ?_, fun n U hU => ?_⟩
  · rw [hWdef, FramedLink.support_map, hW₁, FramedLink.support_map, image_image]
    calc (fun v => tangentMap (𝓡 3) (𝓡 3) (ψ.invFun 1)
          (tangentMap (𝓡 3) (𝓡 3) (capShift σ 1 ∘ turnOutside) v)) '' rest.support
        = (fun v => tangentMap (𝓡 3) (𝓡 3) (ψ.invFun 1 ∘ cappedTurn σ)
          (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : outside → E3) v)) '' rest.support :=
          image_congr' fun v => by
            have hc : MDifferentiableAt (𝓡 3) (𝓡 3) (cappedTurn σ) v.proj.1 :=
              ((contDiff_capShift_apply hσ 1).contMDiff.mdifferentiableAt (by simp)).comp _
                ((BHMVPlanar.contMDiffAt_slitTurn
                  (mem_slitCompl_of_mem_outside v.proj.2)).mdifferentiableAt (by simp))
            rw [← tangentMap_comp_at v (hχ'.mdifferentiableAt (by simp))
                ((hs 1).mdifferentiableAt (by simp)),
              ← tangentMap_comp_at v ((hχ'.mdifferentiableAt (by simp)).comp _ hc)
                ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
            rfl
      _ = tangentMap (𝓡 3) (𝓡 3) (ψ.invFun 1 ∘ cappedTurn σ) ''
          (tangentMap (𝓡 3) (𝓡 3) χ '' Z.support) := by
          rw [← image_image, hrest', hZ₀def, Skein.SpaceBracket.support_moved]; rfl
      _ = _ := by
          rw [image_image, ← conj_cappedTurn h0 h1 hΓ hψ]
          refine image_congr fun v hv => ?_
          have hm : χ v.proj ∈ slitCompl 0 (1 / 2) := mem_slitCompl_of_mem_outside (fun hc =>
            disjoint_left.1 hZ₀ (by
              rw [Skein.SpaceBracket.image_moved]; exact ⟨_, mem_image_of_mem _ hv, rfl⟩)
              (closure_range_tube_subset hc))
          exact (tangentMap_comp_at v ((hχ'.mdifferentiableAt (by simp)).comp _
            (((contDiff_capShift_apply hσ 1).contMDiff.mdifferentiableAt (by simp)).comp _
              ((BHMVPlanar.contMDiffAt_slitTurn hm).mdifferentiableAt (by simp))))
            (hχ.mdifferentiableAt (by simp))).symm
  · have hback : (Skein.SpaceBracket.moved ψ W).support = W₁.support := by
      rw [Skein.SpaceBracket.support_moved, hWdef, FramedLink.support_map, image_image]
      refine (image_congr' fun v => ?_).trans (image_id _)
      show tangentMap _ _ χ (tangentMap (𝓡 3) (𝓡 3) (ψ.invFun 1) v) = v
      rw [← tangentMap_comp_at v (hχ.mdifferentiableAt (by simp))
        (hχ'.mdifferentiableAt (by simp)), show χ ∘ ψ.invFun 1 = id from funext (ψ.right_inv 1),
        tangentMap_id]
      rfl
    rw [LinearMap.comp_apply, LinearMap.flip_apply, mk_twist_union hA hr hrr]
    refine mk_eq_mk_of_isIsotopic (.trans _ W₁ _ (.rel _ _ ?_)
      (.trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
        (.symm _ _ (Skein.SpaceBracket.isIsotopic_moved ψ W))))
    · exact rest.isotopyStep_map_family (g := fun s => capShift σ s ∘ turnOutside)
        (hshift.contMDiff.comp
          (contMDiff_fst.prodMk_space (contMDiff_turnOutside.comp contMDiff_snd)))
        hi hd (funext fun x => by simpa [capShift] using axisRotation_int_mul_two_pi 0 _) rfl
        _ (hs 1) _ (hi 1) _ (hd 1)
    · exact hback.symm
  · have hr' : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) := fun i i' e => by simpa using e
    rw [LinearMap.comp_apply, LinearMap.flip_apply, SolidTorus.shellMap_pow,
      ← SolidTorus.mk_parallel K B 0 hr' (w := fun _ => Complex.I) (fun _ => Complex.I_ne_zero),
      union₂_mk]
    refine mk_eq_mk_of_isIsotopic (.trans _ (Skein.SpaceBracket.moved ψ U) _
      (Skein.SpaceBracket.isIsotopic_moved ψ U) (FramedLink.isIsotopic_of_support_eq ?_))
    rw [Skein.SpaceBracket.support_moved, hU, image_union, FramedLink.support_union,
      FramedLink.support_map, FramedLink.support_map, hrest', hZ₀def,
      Skein.SpaceBracket.support_moved, chartCores, image_iUnion, SolidTorus.support_coverLink,
      image_iUnion]
    congr 1
    refine iUnion_congr fun i => ?_
    rw [← range_comp, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    simp only [comp_apply, Skein.SpaceBracket.push]
    rw [← tangentMap_comp_at _ (hχ.mdifferentiableAt (by simp))
      ((hΓ.2.1.comp contMDiff_tube).mdifferentiableAt (by simp))]
    exact congrArg (fun φ => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) φ _) (funext fun x =>
      hψ _ (slab_subset_cylinder (closure_range_tube_subset (subset_closure (mem_range_self x)))))

end Canon.RoundTube

end
