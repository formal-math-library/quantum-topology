import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridianUnique
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.Glue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.DoubledGraph
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology

/-!
# A triple as the sum of itself and a doubled ball

The three-sphere with the doubled graph of two capped balls is a piece whose sum with a triple that
shows the second ball is this triple again, with the class pulled back along the radial push of the
complement of the graph into the ball about the pole.

## Main results

* `Canon.ColouredTriple.IsBallChart.exists_unitPiece`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The sphere less the standard unit ball is the ball of radius four about the pole. -/
lemma compl_image_closedBall_one_eq :
    (toSphereThree '' closedBall (0 : E3) 1)ᶜ = turnChart '' ball (0 : E3) 4 := by
  ext p
  constructor
  · intro hp
    rcases eq_or_ne p SphereThree.northPole with rfl | hn
    · exact ⟨0, mem_ball_self four_pos, turnChart_zero⟩
    obtain ⟨w, rfl⟩ : ∃ w, toSphereThree w = p := ⟨_, toSphereThree_ofSphereThree hn⟩
    have h1 : 1 < ‖w‖ := not_le.1 fun h => hp ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
    refine ⟨sphereTurn w, ?_, (toSphereThree_eq_turnChart h1.le).1.symm⟩
    rw [mem_ball_zero_iff, norm_sphereTurn, div_lt_iff₀ (by linarith)]
    linarith
  · rintro ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    have hw1 := mem_closedBall_zero_iff.1 hw
    rcases le_or_gt ‖v‖ 1 with h | h
    · exact turnChart_ne_of_norm_lt (w := w) (by linarith) (mem_closedBall_zero_iff.2 h) hwv.symm
    · have hv0 : v ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith
      rw [turnChart_eq hv0] at hwv
      rw [toSphereThree_injective hwv, norm_sphereTurn, div_le_iff₀ (by linarith)] at hw1
      linarith [mem_ball_zero_iff.1 hv]

/-- The chart of the pole covers all but the origin of space. -/
lemma range_turnChart : range turnChart = {toSphereThree (0 : E3)}ᶜ := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩ (e : turnChart v = _)
    rcases eq_or_ne v 0 with rfl | hv
    · rw [turnChart_zero] at e
      exact toSphereThree_ne_northPole _ e.symm
    · rw [turnChart_eq hv] at e
      have hn := congrArg norm (toSphereThree_injective e)
      rw [norm_sphereTurn, norm_zero] at hn
      simp [hv] at hn
  · intro hp
    rcases eq_or_ne p SphereThree.northPole with rfl | hn
    · exact ⟨0, turnChart_zero⟩
    obtain ⟨w, rfl⟩ : ∃ w, toSphereThree w = p := ⟨_, toSphereThree_ofSphereThree hn⟩
    have hw : w ≠ 0 := fun e => hp (congrArg toSphereThree e)
    refine ⟨sphereTurn w, ?_⟩
    rw [turnChart_eq (norm_ne_zero_iff.1 (by rw [norm_sphereTurn]; simp [hw])),
      sphereTurn_sphereTurn]

/-- The inverse of the chart of the pole is a positive local diffeomorphism on its range. -/
lemma isLocalDiffeomorphAt_invFun_turnChart (v : E3) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFun turnChart) (turnChart v) ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) (standardOrientation 3)
        (invFun turnChart) (turnChart v) := by
  obtain ⟨hd, ho⟩ := isLocalDiffeomorphAt_invFunOn_of_injOn (o := standardOrientation 3)
    (o' := ManifoldOrientation.sphere 3) isOpen_univ
    (fun x _ => isLocalDiffeomorph_turnChart x) turnChart_injective.injOn (mem_univ v)
  have he : invFunOn turnChart univ = invFun turnChart := funext fun p => by
    by_cases hp : ∃ v, turnChart v = p
    · obtain ⟨w, rfl⟩ := hp
      rw [leftInverse_invFun turnChart_injective w,
        turnChart_injective.injOn.leftInvOn_invFunOn (mem_univ w)]
    · simp [invFunOn, invFun, hp]
  exact ⟨he ▸ hd, he ▸ ho (isOrientationPreserving_turnChart v)⟩

lemma invFun_turnChart (v : E3) : invFun turnChart (turnChart v) = v :=
  leftInverse_invFun turnChart_injective v

/-- A point of the sphere other than the origin of space is one of the chart of the pole. -/
lemma turnChart_invFun {p : SphereThree} (hp : p ≠ toSphereThree (0 : E3)) :
    turnChart (invFun turnChart p) = p :=
  invFun_eq (range_turnChart.ge hp)

lemma sphereTurn_smul {v : E3} {k : ℝ} (hk : k ≠ 0) :
    sphereTurn (k • v) = k⁻¹ • sphereTurn v := by
  rw [sphereTurn, sphereTurn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, map_smul, smul_smul,
    smul_smul]
  congr 1
  field_simp

/-- The radius to which the radial push takes a radius. -/
private def pushRadius (n : ℝ) : ℝ := if n ≤ 2 then n else 4 - 4 / n

private lemma pushRadius_of_le {n : ℝ} (h : n ≤ 2) : pushRadius n = n := if_pos h

private lemma pushRadius_mem {n : ℝ} (h : 2 < n) : pushRadius n ∈ Ioo (2 : ℝ) 4 := by
  rw [pushRadius, if_neg h.not_ge]
  have h4 : 4 / n < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have h0 : 0 < 4 / n := div_pos four_pos (by linarith)
  constructor <;> linarith

private lemma pushRadius_lt_four (n : ℝ) : pushRadius n < 4 := by
  rcases le_or_gt n 2 with h | h
  · rw [pushRadius_of_le h]; linarith
  · exact (pushRadius_mem h).2

private lemma continuousOn_pushRadius : ContinuousOn pushRadius (Ioi 0) := by
  refine ContinuousOn.if (fun n hn => ?_) continuousOn_id
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun n hn => ?_))
  · obtain rfl : n = 2 :=
      frontier_le_subset_eq (f := fun b : ℝ => b) continuous_id continuous_const hn.2
    norm_num
  · exact (hn.1 : (0 : ℝ) < n).ne'

namespace ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- A strand of a graph in the sphere comes into the ball about the pole, if the ribbons of the
standard ball rise in the unit ball from the height of its coupons. -/
private theorem exists_mem_poleBall {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree} (hT : T.numEnds = 0)
    {G₁ : SpaceRibbonGraph r}
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      ((RibbonPicture.ofGraph G₁.1).restrict (ball 0 4)).map toSphereThree)
    {h₀ : ℝ} (hlow : ∀ d ∈ (RibbonPicture.ofGraph G₁.1).ribbons, ‖d.framed.proj‖ ≤ 1 →
      coord 1 d.direction ≠ 0 ∧
        ((∃ c, d.framed.proj ∈ G₁.1.coupon c '' Icc 0 1) → d.framed.proj 1 = h₀))
    (e : T.Strand) :
    ∃ s ∈ interior (T.domain e), T.curve e s ∈ turnChart '' ball 0 4 := by
  by_contra hno
  push Not at hno
  rw [← compl_image_closedBall_one_eq] at hno
  simp only [notMem_compl_iff] at hno
  have hdom : T.domain e ⊆ closure (interior (T.domain e)) := by
    rcases e with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · simp [EmbeddedRibbonGraph.domain, closure_Ioo]
  have hall : ∀ s ∈ T.domain e, T.curve e s ∈ toSphereThree '' closedBall (0 : E3) 1 :=
    fun s hs => (((isCompact_closedBall _ 1).image continuous_toSphereThree).isClosed.closure_subset
      (closure_mono (s := T.curve e '' interior (T.domain e))
        (t := toSphereThree '' closedBall (0 : E3) 1) (image_subset_iff.2 hno)
        ((ContinuousOn.mono (T.contMDiffOn_curve e).continuousOn (closure_minimal interior_subset
          (by rcases e with i | i <;>
            simp [EmbeddedRibbonGraph.domain, isClosed_Icc]))).image_closure
          (mem_image_of_mem _ (hdom hs)))))
  have hd₀ : ∀ s ∈ T.domain e, ∃ d ∈ (RibbonPicture.ofGraph G₁.1).ribbons,
      ‖d.framed.proj‖ ≤ 1 ∧ toSphereThree d.framed.proj = T.curve e s ∧
      differential (𝓡 3) (𝓡 3) toSphereThree d.framed.proj d.direction.2 = T.velocity e s := by
    intro s hs
    obtain ⟨w, hw, hws⟩ := hall s hs
    have hd : (T.band e s, (⟨T.curve e s, (1 : ℝ) • T.velocity e s⟩ :
        TangentBundle (𝓡 3) SphereThree), T.strandColour e) ∈
        ((RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4)).ribbons :=
      ⟨⟨e, s, hs, 1, one_pos, rfl⟩, w, closedBall_subset_ball (by norm_num) hw, hws⟩
    rw [hin] at hd
    obtain ⟨d, ⟨hd, -⟩, he⟩ := hd
    have hp : toSphereThree d.framed.proj = T.curve e s :=
      congrArg (fun q => q.framed.proj) he
    have hdw : d.framed.proj = w := toSphereThree_injective (hp.trans hws.symm)
    refine ⟨d, hd, hdw ▸ mem_closedBall_zero_iff.1 hw, hp, ?_⟩
    have h' := congrArg (fun q => (q.direction.2 : E3)) he
    rw [← RibbonPicture.direction_proj G₁.1 d hd]
    simp [tangentMap, differential] at h' ⊢
    exact h'
  set g : ℝ → ℝ := fun s => ofSphereThree (T.curve e s) 1 with hg
  have hgc : ContinuousOn g (T.domain e) := fun s hs => by
    obtain ⟨d, -, -, hp, -⟩ := hd₀ s hs
    exact (EuclideanSpace.proj (1 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
      ((isLocalDiffeomorphAt_ofSphereThree (hp ▸ toSphereThree_ne_northPole _)).1.contMDiffAt
        |>.continuousAt.comp_continuousWithinAt ((T.contMDiffOn_curve e).continuousOn s hs))
  have hder : ∀ s ∈ interior (T.domain e), ∃ a ≠ 0, HasDerivAt g a s := by
    intro s hs
    obtain ⟨d, hd, hn, hp, hv⟩ := hd₀ s (interior_subset hs)
    refine ⟨_, (hlow d hd hn).1, ?_⟩
    have hl := (isLocalDiffeomorphAt_ofSphereThree
      (hp ▸ toSphereThree_ne_northPole d.framed.proj)).1.mdifferentiableAt (x := T.curve e s)
      (by simp)
    have hc : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (T.curve e) s
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (T.curve e) (T.domain e) s) :=
      (((T.contMDiffOn_curve e) s (interior_subset hs)).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt.hasMFDerivAt (mem_interior_iff_mem_nhds.1 hs)
    have hfd : HasFDerivAt (𝕜 := ℝ) (ofSphereThree ∘ T.curve e)
        (((differential (𝓡 3) (𝓡 3) ofSphereThree (T.curve e s) :) ∘L
          (mfderivWithin 𝓘(ℝ) (𝓡 3) (T.curve e) (T.domain e) s :)) :
            ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) s :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hl.hasMFDerivAt.comp s hc)
    have h := hfd.hasDerivAt
    have hid : differential (𝓡 3) (𝓡 3) ofSphereThree (toSphereThree d.framed.proj)
        (differential (𝓡 3) (𝓡 3) toSphereThree d.framed.proj d.direction.2) =
          d.direction.2 := by
      have e := mfderiv_comp d.framed.proj
        ((isLocalDiffeomorphAt_ofSphereThree
          (toSphereThree_ne_northPole d.framed.proj)).1.mdifferentiableAt (by simp))
        ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree _).mdifferentiableAt (by simp))
      rw [show ofSphereThree ∘ toSphereThree = id from funext ofSphereThree_toSphereThree,
        mfderiv_id] at e
      exact (DFunLike.congr_fun e d.direction.2).symm
    rw [hp, hv] at hid
    refine ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      h).congr_deriv ?_
    exact congrArg (fun z : E3 => z 1) hid
  rcases e with i | i
  · -- a loop would have a highest point
    have hper : Periodic g 1 := fun s =>
      congrArg (fun p => ofSphereThree p 1)
        (congrArg Bundle.TotalSpace.proj (T.isFramedLinkBand.periodic i s))
    obtain ⟨s, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (nonempty_Icc.2 zero_le_one) (hgc.mono (subset_univ _))
    have hglob : IsLocalMax g s := Eventually.of_forall fun u => by
      obtain ⟨u', hu', e⟩ := hper.exists_mem_Ico₀ one_pos u
      exact e ▸ hmax ⟨hu'.1, hu'.2.le⟩
    obtain ⟨a, ha, hd⟩ := hder s (by simp [EmbeddedRibbonGraph.domain])
    exact ha (hglob.hasDerivAt_eq_zero hd)
  · -- an edge would have both ends at the height of the coupons
    have hend : ∀ b : Fin 2, g ((b : ℕ) : ℝ) = h₀ := fun b => by
      have hb : ((b : ℕ) : ℝ) ∈ T.domain (.inr i) := by
        fin_cases b <;> simp [EmbeddedRibbonGraph.domain]
      obtain ⟨d, hd, hn, hp, -⟩ := hd₀ _ hb
      obtain ⟨⟨k, q⟩, hkq⟩ := T.exists_endpoint_eq_inl hT (i, b)
      obtain ⟨-, -, hat, -⟩ := T.attached i b k q hkq
      have hq := (T.label k).portPoint_mem q
      have hc : (_, _) ∈ ((RibbonPicture.ofGraph T).restrict
          (toSphereThree '' ball 0 4)).coupons :=
        ⟨⟨k, rfl⟩, ⟨_, hq⟩, d.framed.proj,
          mem_ball_zero_iff.2 (lt_of_le_of_lt hn (by norm_num)), hp.trans hat⟩
      rw [hin] at hc
      obtain ⟨_, ⟨⟨k₀, rfl⟩, -⟩, hk₀⟩ := hc
      have hpt : toSphereThree (G₁.1.coupon k₀ ((T.label k).portPoint q)) =
          T.coupon k ((T.label k).portPoint q) :=
        congrFun (congrArg Prod.fst hk₀) ⟨_, hq⟩
      show ofSphereThree (T.curve (.inr i) _) 1 = h₀
      rw [← hp, ofSphereThree_toSphereThree]
      exact (hlow d hd hn).2 ⟨k₀, _, hq,
        toSphereThree_injective (hpt.trans (hat.symm.trans hp.symm))⟩
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_zero zero_lt_one
      (hgc.mono (fun s hs => hs)) (by simpa using (hend 0).trans (hend 1).symm)
    obtain ⟨a, ha, hd⟩ := hder c (by simpa [EmbeddedRibbonGraph.domain] using hc)
    exact ha (hd.deriv.symm.trans hcd)

/-- The class of a triple pulled back along the radial push of the complement of a doubled graph
into the ball about the pole is its pullback on the loops outside the standard unit ball. -/
private theorem exists_pushedClass {Y₂ : ColouredTriple r} {φ₂ : E3 → Y₂.manifold.carrier}
    (hφ : Continuous φ₂) {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree}
    (hzero : turnChart 0 ∈ T.image) (hsouth : toSphereThree (0 : E3) ∈ T.image)
    (hpush : ∀ v : E3, turnChart v ∉ T.image → ∀ m : ℝ, 2 < m → m < 4 → 2 < ‖v‖ →
      turnChart ((m / ‖v‖) • v) ∉ T.image)
    (hiff : ∀ v ∈ ball (0 : E3) 4, φ₂ v ∈ Y₂.graph.image ↔ turnChart v ∈ T.image) :
    ∃ θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      ∀ (f : C(↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ, ↥Y₂.graph.imageᶜ))
        (j : C(↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ, ↥T.imageᶜ)),
        (∀ p, (f p : Y₂.manifold.carrier) = φ₂ (invFun turnChart p)) →
        (∀ p, (j p : SphereThree) = p) →
          ∀ z, Y₂.omega (singularHomologyMap 1 f z) = θ (singularHomologyMap 1 j z) := by
  set inv : SphereThree → E3 := invFun turnChart with hinv
  -- off the graph
  have hoff : ∀ p : ↥T.imageᶜ, ∃ v, inv p = v ∧ turnChart v = p ∧ 0 < ‖v‖ := fun p => by
    have hp : (p : SphereThree) ≠ toSphereThree (0 : E3) := fun e => p.2 (e ▸ hsouth)
    refine ⟨_, rfl, turnChart_invFun hp, norm_pos_iff.2 fun e => p.2 ?_⟩
    rw [← turnChart_invFun hp, show invFun turnChart (p : SphereThree) = 0 from e]
    exact hzero
  set ρ : E3 → E3 := fun v => (pushRadius ‖v‖ / ‖v‖) • v with hρ
  have hρn : ∀ v : E3, 0 < ‖v‖ → ‖ρ v‖ < 4 := fun v hv => by
    rw [hρ, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hv.ne']
    refine abs_lt.2 ⟨?_, pushRadius_lt_four _⟩
    rcases le_or_gt ‖v‖ 2 with h | h
    · rw [pushRadius_of_le h]; linarith
    · linarith [(pushRadius_mem h).1]
  have hρoff : ∀ p : ↥T.imageᶜ, φ₂ (ρ (inv p)) ∉ Y₂.graph.image := fun p hm => by
    obtain ⟨v, hv, hvp, hv0⟩ := hoff p
    rw [hv, hiff _ (mem_ball_zero_iff.2 (hρn v hv0))] at hm
    rcases le_or_gt ‖v‖ 2 with h | h
    · simp only [hρ, pushRadius_of_le h, div_self hv0.ne', one_smul, hvp] at hm
      exact p.2 hm
    · exact hpush v (by rw [hvp]; exact p.2) _ (pushRadius_mem h).1 (pushRadius_mem h).2 h hm
  have hinvc : ∀ p : ↥T.imageᶜ, ContinuousAt inv p := fun p => by
    obtain ⟨v, -, hvp, -⟩ := hoff p
    exact hvp ▸ (isLocalDiffeomorphAt_invFun_turnChart v).1.contMDiffAt.continuousAt
  have hρc : Continuous fun p : ↥T.imageᶜ => ρ (inv p) := by
    have hi : Continuous fun p : ↥T.imageᶜ => inv p := continuous_iff_continuousAt.2 fun p =>
      (hinvc p).comp continuous_subtype_val.continuousAt
    have hn : ∀ p : ↥T.imageᶜ, 0 < ‖inv p‖ := fun p => by
      obtain ⟨v, hv, -, hv0⟩ := hoff p
      rwa [hv]
    exact ((continuousOn_pushRadius.comp_continuous hi.norm hn).div hi.norm
      fun p => (hn p).ne').smul hi
  let F : C(↥T.imageᶜ, ↥Y₂.graph.imageᶜ) :=
    ⟨fun p => ⟨φ₂ (ρ (inv p)), hρoff p⟩,
      (hφ.comp hρc).subtype_mk _⟩
  refine ⟨Y₂.omega.comp (singularHomologyMap 1 F), fun f j hf hj z => ?_⟩
  have hv : ∀ p : ↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ,
      0 < ‖inv p‖ ∧ ‖inv p‖ < 4 ∧ turnChart (inv p) = p := fun p => by
    obtain ⟨v, hv, hvp⟩ := compl_image_closedBall_one_eq.subset fun h => p.2 (.inr h)
    have e : inv p = v := hvp ▸ invFun_turnChart v
    rw [e]
    refine ⟨norm_pos_iff.2 fun e0 => p.2 (.inl ?_), mem_ball_zero_iff.1 hv, hvp⟩
    rw [← hvp, e0]
    exact hzero
  have hci : Continuous fun p : ↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ => inv p :=
    continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := inv) (f := Subtype.val)
      (hj p ▸ hinvc (j p) : ContinuousAt inv p) continuous_subtype_val.continuousAt
  show Y₂.omega (singularHomologyMap 1 f z) =
    Y₂.omega (singularHomologyMap 1 F (singularHomologyMap 1 j z))
  rw [← singularHomologyMap_comp]
  refine congrArg Y₂.omega (Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ?_ z)
  let R : unitInterval × ↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ → ℝ :=
    fun q => (1 - (q.1 : ℝ)) * ‖inv q.2‖ + q.1 * pushRadius ‖inv q.2‖
  have hR : ∀ q, (‖inv q.2‖ ≤ 2 → R q = ‖inv q.2‖) ∧
      (2 < ‖inv q.2‖ → R q ∈ Ioo (2 : ℝ) 4) ∧ 0 ≤ R q ∧ R q < 4 := fun q => by
    obtain ⟨h0, h4, -⟩ := hv q.2
    have q0 : (0 : ℝ) ≤ q.1 := q.1.2.1
    have q1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    rcases le_or_gt ‖inv q.2‖ 2 with h | h
    · have e : R q = ‖inv q.2‖ := by simp only [R, pushRadius_of_le h]; ring
      exact ⟨fun _ => e, fun h' => absurd h h'.not_ge, by linarith, by linarith⟩
    · obtain ⟨p2, p4⟩ := pushRadius_mem h
      have hR2 : 2 < R q ∧ R q < 4 := by
        simp only [R]
        rcases q1.lt_or_eq with h1 | h1
        · constructor
          · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h), mul_nonneg q0 (sub_nonneg.2 p2.le)]
          · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h4), mul_nonneg q0 (sub_nonneg.2 p4.le)]
        · rw [h1]; constructor <;> linarith
      obtain ⟨hR2, hR4⟩ := hR2
      exact ⟨fun h' => absurd h' h.not_ge, fun _ => ⟨hR2, hR4⟩, by linarith, hR4⟩
  have hRoff : ∀ q, φ₂ ((R q / ‖inv q.2‖) • inv q.2) ∉ Y₂.graph.image := fun q hm => by
    obtain ⟨h0, -, e⟩ := hv q.2
    obtain ⟨ha, hb, hc, hd⟩ := hR q
    have hb4 : (R q / ‖inv q.2‖) • inv q.2 ∈ ball (0 : E3) 4 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hc h0.le),
        div_mul_cancel₀ _ h0.ne']
      exact hd
    rw [hiff _ hb4] at hm
    rcases le_or_gt ‖inv q.2‖ 2 with h | h
    · rw [ha h, div_self h0.ne', one_smul, e] at hm
      exact q.2.2 (.inl hm)
    · exact hpush _ (by rw [e]; exact fun hm' => q.2.2 (.inl hm')) _ (hb h).1 (hb h).2 h hm
  have hn : Continuous fun q : unitInterval ×
      ↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ => ‖inv q.2‖ :=
    (hci.comp continuous_snd).norm
  have hRc : Continuous R :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hn).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuousOn_pushRadius.comp_continuous hn fun q => (hv q.2).1))
  refine ⟨{ toFun := fun q => ⟨φ₂ ((R q / ‖inv q.2‖) • inv q.2), hRoff q⟩
            continuous_toFun := (hφ.comp
              ((hRc.div hn fun q => (hv q.2).1.ne').smul
                (hci.comp continuous_snd))).subtype_mk _
            map_zero_left := fun p => Subtype.ext ?_
            map_one_left := fun p => Subtype.ext ?_ }⟩
  · show φ₂ ((R (0, p) / ‖inv p‖) • inv p) = (f p : Y₂.manifold.carrier)
    rw [hf p]
    simp [R, div_self (hv p).1.ne']
  · show φ₂ ((R (1, p) / ‖inv p‖) • inv p) = φ₂ (ρ (inv (j p)))
    rw [hj p]
    simp [R, hρ]

/-- The points of the line of a meridian chart lie in a closed set that contains the others. -/
private lemma forall_mem_of_off_axis {M : Type*} [TopologicalSpace M] {φ : E3 → M}
    (hφ : Continuous φ) {C : Set M} (hC : IsClosed C)
    (h : ∀ x : E3, ¬(x 0 = 0 ∧ x 1 = 0) → φ x ∈ C) (x : E3) : φ x ∈ C := by
  have hlim : Tendsto
      (fun n : ℕ => x + (1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      atTop (𝓝 x) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add x
  by_cases hx : x 0 = 0 ∧ x 1 = 0
  · refine (hC.preimage hφ).mem_of_tendsto hlim (Eventually.of_forall fun n => h _ fun hn => ?_)
    have := hn.1
    simp [hx.1] at this
    norm_cast at this
  · exact h x hx

/-- A class on the complement of a graph in the sphere that is, outside the standard unit ball, that
of a compatible triple showing the same in the ball about the pole is compatible on every strand
that comes into that ball. -/
private theorem weightDegree_of_mem_poleBall {Y₂ : ColouredTriple r}
    {φ₂ : E3 → Y₂.manifold.carrier} (h₂ : Y₂.IsBallChart φ₂) (hY₂ : Y₂.IsCompatible)
    {G₂ : SpaceRibbonGraph r} {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree}
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      ((RibbonPicture.ofGraph G₂.1).restrict (ball 0 4)).map turnChart)
    (hpic : ((RibbonPicture.ofGraph G₂.1).restrict (ball 0 4)).map φ₂ =
      (RibbonPicture.ofGraph Y₂.graph).restrict (φ₂ '' ball 0 4))
    (hiff : ∀ v ∈ ball (0 : E3) 4, φ₂ v ∈ Y₂.graph.image ↔ turnChart v ∈ T.image)
    {θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ : ∀ (f : C(↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ, ↥Y₂.graph.imageᶜ))
      (j : C(↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ, ↥T.imageᶜ)),
      (∀ p, (f p : Y₂.manifold.carrier) = φ₂ (invFun turnChart p)) →
      (∀ p, (j p : SphereThree) = p) →
        ∀ z, Y₂.omega (singularHomologyMap 1 f z) = θ (singularHomologyMap 1 j z))
    {e : T.Strand} {γ : C(Circle, ↥T.imageᶜ)}
    (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3) T.image (T.curve e) (T.domain e) γ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ interior (T.domain e))
    (hs₀U : T.curve e s₀ ∈ turnChart '' ball 0 4) :
    weightDegree (θ (loopHomologyClass γ)) (T.strandColour e) := by
  obtain ⟨v₀, hv₀, hv₀e⟩ := hs₀U
  set R : ℝ := (‖v₀‖ + 4) / 2 with hR
  have hR4 : R < 4 := by linarith [mem_ball_zero_iff.1 hv₀]
  have hR0 : ‖v₀‖ < R := by linarith [mem_ball_zero_iff.1 hv₀]
  have hop : ∀ U : Set E3, IsOpen U → IsOpen (turnChart '' U) :=
    isLocalDiffeomorph_turnChart.isOpenMap
  obtain ⟨φ, s, hφ, -, hrange, hint⟩ := T.exists_meridianChart (ManifoldOrientation.sphere 3) hs₀
    ((hop _ isOpen_ball).mem_nhds
      (hv₀e ▸ mem_image_of_mem turnChart (mem_ball_zero_iff.2 hR0)) :
        turnChart '' ball (0 : E3) R ∈ 𝓝 (T.curve e s₀))
  obtain ⟨μ, hμ, hμw⟩ := hφ.exists_loop
  set C : Set SphereThree := (turnChart '' ball (0 : E3) R)ᶜ with hC
  have hsub : ∀ x, φ x ∉ C := fun x => not_not.2 (hrange (mem_range_self x))
  let μC : C(Circle, ↥(T.image ∪ C)ᶜ) :=
    ⟨fun w => ⟨μ w, fun h => h.elim (μ w).2 fun h => hsub _ (hμw w ▸ h)⟩,
      (continuous_subtype_val.comp μ.continuous).subtype_mk _⟩
  -- a meridian of a strand of the turned graph
  have hmC : IsMeridianLoop (ManifoldOrientation.sphere 3) (T.image ∪ C) (T.curve e)
      {u ∈ T.domain e | T.curve e u ∈ turnChart '' ball 0 R} μC :=
    ⟨φ, hφ.localDiffeomorph, hφ.injective, hφ.oriented,
      fun x => (or_iff_left (hsub x)).trans (hφ.mem_iff x),
      ⟨s, hφ.strictMono, hφ.continuous_param, fun z => ⟨⟨interior_subset (hint z),
        hφ.axis z ▸ hrange (mem_range_self _)⟩, hφ.axis z⟩⟩, hμw⟩
  have himm₂ : ∀ x : E3, Injective (mfderiv (𝓡 3) (𝓡 3) turnChart x) := fun x =>
    (bijective_differential (isLocalDiffeomorph_turnChart x) (by simp)).injective
  obtain ⟨e', hcol₂, φ', hl', hi', ho', hK', ⟨σ, hσ, hσc, hσa⟩, hw'⟩ :=
    hmC.exists_strand_covering
      (T := G₂.1.map isLocalDiffeomorph_turnChart.contMDiff turnChart_injective himm₂)
      (fun u hu => hu.1) (fun u hu' => by
        obtain ⟨hu, v, hv, hvu⟩ := hu'
        have hd : (T.band e u, (⟨T.curve e u, (1 : ℝ) • T.velocity e u⟩ :
            TangentBundle (𝓡 3) SphereThree), T.strandColour e) ∈
            ((RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4)).ribbons :=
          ⟨⟨e, u, hu, 1, one_pos, rfl⟩, v, ball_subset_ball hR4.le hv, hvu⟩
        rw [hout] at hd
        obtain ⟨_, ⟨⟨e₂, u₂, hu₂, k, hk, rfl⟩, -⟩, he⟩ := hd
        refine ⟨e₂, u₂, by rcases e₂ with i | i <;> exact hu₂, ?_, ?_, k, hk, ?_⟩
        · exact (G₂.1.curve_map _ _ _ e₂ u₂).trans (congrArg (fun q => q.framed.proj) he)
        · exact Eq.trans (by rcases e₂ with i | i <;> rfl)
            (congrArg RibbonPoint.colour he :)
        · rw [EmbeddedRibbonGraph.velocity_map _ _ _ _ e₂ hu₂]
          have h' := congrArg (fun q => (q.direction.2 : E3)) he
          simp [tangentMap] at h'
          exact h'.symm.trans (map_smul _ _ _))
  set e₂ : G₂.1.Strand := e' with he₂
  -- it lies in the larger ball about the pole
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.2 fun x =>
    (hl' x).contMDiffAt.continuousAt
  have hclosed : IsClosed (turnChart '' closedBall (0 : E3) R) :=
    ((isCompact_closedBall _ R).image isLocalDiffeomorph_turnChart.contMDiff.continuous).isClosed
  have hin' : ∀ x, φ' x ∈ turnChart '' ball (0 : E3) 4 := fun x =>
    image_mono (closedBall_subset_ball hR4) (forall_mem_of_off_axis hφ'c hclosed
      (fun y hy => image_mono ball_subset_closedBall
        (not_not.1 fun h => hy ((hK' y).1 (.inr h)))) x)
  -- pushed into the triple
  set ψ : E3 → Y₂.manifold.carrier := φ₂ ∘ invFun turnChart ∘ φ' with hψ
  have hψ' : ∀ x, ∃ v ∈ ball (0 : E3) 4, turnChart v = φ' x ∧ ψ x = φ₂ v := fun x => by
    obtain ⟨v, hv, hvx⟩ := hin' x
    exact ⟨v, hv, hvx, by simp only [hψ, Function.comp_apply, ← hvx, invFun_turnChart]⟩
  have hinv : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFun turnChart) (φ' x) ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) (standardOrientation 3)
        (invFun turnChart) (φ' x) := fun x => by
    obtain ⟨v, -, hvx, -⟩ := hψ' x
    exact hvx ▸ isLocalDiffeomorphAt_invFun_turnChart v
  have hψY : ∀ x, ψ x ∈ Y₂.graph.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    obtain ⟨v, hv, hvx, hx⟩ := hψ' x
    rw [hx, hiff v hv, hvx]
    refine ⟨fun h => (hK' x).1 (.inl h), fun h => ?_⟩
    rcases (hK' x).2 h with h' | h'
    · exact h'
    · -- a point of the line outside the smaller ball is on the turned graph
      obtain ⟨u, hu, hux⟩ : ∃ u ∈ G₂.1.domain e₂, φ' x = turnChart (G₂.1.curve e₂ u) := by
        refine ⟨σ (x 2), ?_, ?_⟩
        · have := (hσa (x 2)).1
          rcases e₂ with i | i <;> exact this
        · rw [← G₂.1.curve_map (J := 𝓡 3) isLocalDiffeomorph_turnChart.contMDiff
            turnChart_injective himm₂, ← (hσa (x 2)).2]
          congr 1
          ext i; fin_cases i <;> simp [h.1, h.2]
      have hvu : v = G₂.1.curve e₂ u := turnChart_injective (hvx.trans hux)
      have hm : turnChart v ∈ ((RibbonPicture.ofGraph T).restrict
          (turnChart '' ball 0 4)).points := by
        rw [hout, RibbonPicture.points_map]
        exact mem_image_of_mem _ (.inl ⟨_, ⟨⟨e₂, u, hu, 1, one_pos, rfl⟩,
          (hvu ▸ hv : G₂.1.curve e₂ u ∈ ball (0 : E3) 4)⟩, hvu.symm⟩)
      rw [← RibbonPicture.points_ofGraph, ← hvx]
      exact RibbonPicture.points_restrict_subset _ _ hm
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x =>
    h₂.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
      (ContinuousAt.comp (hinv x).1.contMDiffAt.continuousAt hφ'c.continuousAt)
  let p : Circle → E3 := fun w => !₂[(w : ℂ).re, (w : ℂ).im, 0]
  have hp : Continuous p :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
  have hp0 : ∀ w, ¬((p w) 0 = 0 ∧ (p w) 1 = 0) := fun w ⟨a, b⟩ => by
    simp [p] at a b
    exact Circle.coe_ne_zero w (Complex.ext a b)
  let γ₂ : C(Circle, ↥Y₂.graph.imageᶜ) :=
    ⟨fun w => ⟨ψ (p w), fun h => hp0 w ((hψY _).1 h)⟩, (hψc.comp hp).subtype_mk _⟩
  have himmφ : ∀ x : E3, Injective (mfderiv (𝓡 3) (𝓡 3) φ₂ x) := fun x =>
    (bijective_differential (h₂.isLocalDiffeomorph x) (by simp)).injective
  have hm₂ : IsMeridianLoop Y₂.manifold.orientation Y₂.graph.image
      ((G₂.1.map h₂.isLocalDiffeomorph.contMDiff h₂.injective himmφ).curve e₂)
      {u ∈ G₂.1.domain e₂ | G₂.1.curve e₂ u ∈ ball (0 : E3) 4} γ₂ := by
    refine ⟨ψ, fun x => ((hl' x).comp (hg := (hinv x).1)).comp (hg := h₂.isLocalDiffeomorph _),
      fun a b hab => ?_, fun x => ?_, hψY,
      ⟨σ, hσ, hσc, fun z => ?_⟩, fun w => rfl⟩
    · obtain ⟨va, -, hva, ha⟩ := hψ' a
      obtain ⟨vb, -, hvb, hb⟩ := hψ' b
      rw [ha, hb] at hab
      exact hi' (hva ▸ hvb ▸ congrArg turnChart (h₂.injective hab))
    · exact PreservesOrientationAt.comp (h₂.positive _)
        (PreservesOrientationAt.comp (hinv x).2 (ho' x)
          ((hinv x).1.mdifferentiableAt (by simp)) ((hl' x).mdifferentiableAt (by simp)))
        ((h₂.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        (((hl' x).comp (hg := (hinv x).1)).mdifferentiableAt (by simp))
    · obtain ⟨v, hv, hvz, hz⟩ := hψ' !₂[0, 0, z]
      have hvu : v = G₂.1.curve e₂ (σ z) := turnChart_injective
        (hvz.trans ((hσa z).2.trans (G₂.1.curve_map _ _ _ e₂ _)))
      refine ⟨⟨?_, hvu ▸ hv⟩, ?_⟩
      · have := (hσa z).1
        rcases e₂ with i | i <;> exact this
      · rw [hz, hvu, EmbeddedRibbonGraph.curve_map]
  obtain ⟨e'', he'', hm''⟩ := hm₂.exists_strand_covering (T := Y₂.graph)
    (fun u hu => by rcases e₂ with i | i <;> exact hu.1) (fun u hu' => by
      obtain ⟨hu, huv⟩ := hu'
      have hd : (G₂.1.band e₂ u, (⟨G₂.1.curve e₂ u, (1 : ℝ) • G₂.1.velocity e₂ u⟩ :
          TangentBundle (𝓡 3) E3), G₂.1.strandColour e₂) ∈
          ((RibbonPicture.ofGraph G₂.1).restrict (ball 0 4)).ribbons :=
        ⟨⟨e₂, u, hu, 1, one_pos, rfl⟩, huv⟩
      have hm := (congrArg RibbonPicture.ribbons hpic).subset ⟨_, hd, rfl⟩
      obtain ⟨⟨e₃, u₃, hu₃, k, hk, he⟩, -⟩ := hm
      refine ⟨e₃, u₃, hu₃, ?_, ?_, k, hk, ?_⟩
      · exact (congrArg (fun q => q.framed.proj) he).symm.trans
          (G₂.1.curve_map (J := 𝓡 3) h₂.isLocalDiffeomorph.contMDiff h₂.injective himmφ
            e₂ u).symm
      · exact (congrArg RibbonPoint.colour he :).symm.trans (by rcases e₂ with i | i <;> rfl)
      · rw [EmbeddedRibbonGraph.velocity_map _ _ _ _ e₂ hu]
        have h' := congrArg (fun q => (q.direction.2 : E3)) he
        simp [tangentMap] at h'
        exact h')
  have hdeg := hY₂ e'' γ₂ hm''
  have hcol : Y₂.graph.strandColour e'' = T.strandColour e :=
    he''.trans (Eq.trans (by rcases e₂ with i | i <;> rfl) hcol₂)
  -- the class of the meridian
  have hμB : ∀ w, (μ w : SphereThree) ∉ toSphereThree '' closedBall (0 : E3) 1 := fun w =>
    compl_image_closedBall_one_eq.superset
      (image_mono (ball_subset_ball hR4.le) (hμw w ▸ hrange (mem_range_self _)))
  let μB : C(Circle, ↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ) :=
    ⟨fun w => ⟨μ w, fun h => h.elim (μ w).2 (hμB w)⟩,
      (continuous_subtype_val.comp μ.continuous).subtype_mk _⟩
  let j : C(↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ, ↥T.imageᶜ) :=
    ⟨fun q => ⟨q, fun h => q.2 (.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hfv : ∀ q : ↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ,
      φ₂ (invFun turnChart q) ∉ Y₂.graph.image ∧
        ContinuousAt (invFun turnChart) (q : SphereThree) := fun q => by
    obtain ⟨v, hv, hvq⟩ := compl_image_closedBall_one_eq.subset fun h => q.2 (.inr h)
    rw [← hvq, invFun_turnChart, hiff v hv, hvq]
    exact ⟨fun hm => q.2 (.inl hm),
      hvq ▸ (isLocalDiffeomorphAt_invFun_turnChart v).1.contMDiffAt.continuousAt⟩
  let f : C(↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ, ↥Y₂.graph.imageᶜ) :=
    ⟨fun q => ⟨φ₂ (invFun turnChart q), (hfv q).1⟩,
      (h₂.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_iff_continuousAt.2 fun q =>
        (hfv q).2.comp continuous_subtype_val.continuousAt)).subtype_mk _⟩
  have key := hθ f j (fun _ => rfl) (fun _ => rfl) (loopHomologyClass μB)
  have hfμ : f.comp μB = γ₂ := ContinuousMap.ext fun w => Subtype.ext
    (congrArg (φ₂ ∘ invFun turnChart) (hw' w))
  have hjμ : j.comp μB = μ := ContinuousMap.ext fun w => Subtype.ext rfl
  rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass, hfμ, hjμ]
    at key
  have hμ' : IsMeridianLoop (ManifoldOrientation.sphere 3) T.image (T.curve e) (T.domain e) μ :=
    ⟨φ, hφ.localDiffeomorph, hφ.injective, hφ.oriented, hφ.mem_iff,
      ⟨s, hφ.strictMono, hφ.continuous_param,
        fun z => ⟨interior_subset (hint z), hφ.axis z⟩⟩, hμw⟩
  rw [T.loopHomologyClass_meridian_eq e hγ hμ', ← key, ← hcol]
  exact hdeg

/-- **The unit piece.** A triple with a capped ball is the sum, along the sphere of the ball, of
itself and the sphere with a graph that shows this ball about the pole and a row in the standard
ball, when the ribbons of the standard ball rise in the unit ball from the height of its coupons. -/
theorem IsBallChart.exists_unitPiece {Y₂ : ColouredTriple r} {φ₂ : E3 → Y₂.manifold.carrier}
    (h₂ : Y₂.IsBallChart φ₂) (hY₂ : Y₂.IsCompatible) (G₁ G₂ : SpaceRibbonGraph r)
    {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
    (hrow : IsRadialRow ((RibbonPicture.ofGraph G₁.1).restrict collarShell) t x)
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree} (hT : T.numEnds = 0)
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      ((RibbonPicture.ofGraph G₁.1).restrict (ball 0 4)).map toSphereThree)
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      ((RibbonPicture.ofGraph G₂.1).restrict (ball 0 4)).map turnChart)
    (hcenter : (0 : E3) ∈ G₁.1.image)
    (hstar : ∀ v ∈ ball (0 : E3) 4, v ∈ G₁.1.image → ∀ s ∈ Icc (0 : ℝ) 1, s • v ∈ G₁.1.image)
    (hsat : ∀ v ∈ G₂.1.image, ‖v‖ = 1 → ∀ s ∈ Ioo (1 : ℝ) 4, s • v ∈ G₂.1.image)
    (hlow : ∃ h₀ : ℝ, ∀ d ∈ (RibbonPicture.ofGraph G₁.1).ribbons, ‖d.framed.proj‖ ≤ 1 →
      coord 1 d.direction ≠ 0 ∧
        ((∃ c, d.framed.proj ∈ G₁.1.coupon c '' Icc 0 1) → d.framed.proj 1 = h₀))
    (hpic : ((RibbonPicture.ofGraph G₂.1).restrict (ball 0 4)).map φ₂ =
      (RibbonPicture.ofGraph Y₂.graph).restrict (φ₂ '' ball 0 4)) :
    ∃ θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      IsCompatible ⟨GreatCircle.sphereManifold, T, hT, θ⟩ ∧
        IsSphereSum Y₂ ⟨GreatCircle.sphereManifold, T, hT, θ⟩ Y₂ toSphereThree φ₂
          (φ₂ ∘ invFun turnChart) id t x := by
  -- the points of the three pictures
  have hmem : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
      {f : E3 → M} {G : SpaceRibbonGraph r} {S : EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) M} {U : Set E3}, Injective f →
      (RibbonPicture.ofGraph S).restrict (f '' U) =
        (((RibbonPicture.ofGraph G.1).restrict U).map f : RibbonPicture _ _ (𝓡 3) M) →
      ∀ v ∈ U, f v ∈ S.image ↔ v ∈ G.1.image := by
    intro M _ _ _ f G S U hf hS v hv
    rw [← RibbonPicture.points_ofGraph, ← RibbonPicture.points_ofGraph]
    constructor
    · intro h
      have : f v ∈ ((RibbonPicture.ofGraph S).restrict (f '' U)).points := by
        rcases h with ⟨d, hd, he⟩ | h
        · exact .inl ⟨d, ⟨hd, v, hv, he.symm⟩, he⟩
        · obtain ⟨c, hc, p, hp⟩ := mem_iUnion₂.1 h
          exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, v, hv, hp.symm⟩, p, hp⟩)
      rw [hS, RibbonPicture.points_map] at this
      exact RibbonPicture.points_restrict_subset _ _ (hf.mem_set_image.1 this)
    · intro h
      have hm : v ∈ ((RibbonPicture.ofGraph G.1).restrict U).points := by
        rcases h with ⟨d, hd, rfl⟩ | h
        · exact .inl ⟨d, ⟨hd, hv⟩, rfl⟩
        · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 h
          exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, hv⟩, p, rfl⟩)
      have : f v ∈ ((RibbonPicture.ofGraph S).restrict (f '' U)).points := by
        rw [hS, RibbonPicture.points_map]
        exact mem_image_of_mem f hm
      exact RibbonPicture.points_restrict_subset _ _ this
  have hT₁ := fun v hv => hmem toSphereThree_injective hin v hv
  have hT₂ := fun v hv => hmem turnChart_injective hout v hv
  have hY := fun v hv => hmem h₂.injective hpic.symm v hv
  -- rays in the collar
  have hray : ∀ w ∈ G₁.1.image, w ∈ collarShell → ∀ k : ℝ, 0 < k → ‖k • w‖ < 4 →
      k • w ∈ G₁.1.image := by
    intro w hw hwc k hk hk4
    rcases le_or_gt k 1 with h | h
    · exact hstar w (mem_ball_zero_iff.2 hwc.2) hw k ⟨hk.le, h⟩
    · have hw' : w ∈ ((RibbonPicture.ofGraph G₁.1).restrict collarShell).ribbonSet := by
        rw [← RibbonPicture.points_ofGraph] at hw
        rcases hw with ⟨d, hd, rfl⟩ | hw
        · exact ⟨d, ⟨hd, hwc⟩, rfl⟩
        · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 hw
          exact (hrow.coupons ▸ (⟨hc, p, hwc⟩ :
            c ∈ ((RibbonPicture.ofGraph G₁.1).restrict collarShell).coupons) :
              c ∈ (∅ : Set _)).elim
      obtain ⟨d, hd, rfl⟩ := hw'
      obtain ⟨-, j, s, c, hs, he, -⟩ := hrow.straight d hd
      show k • d.framed.proj ∈ _
      change ‖k • d.framed.proj‖ < 4 at hk4
      rw [show d.framed.proj = _ from he, smul_smul] at hk4 ⊢
      have hs' : (k * s) • (!₂[x j, -1, 0] : E3) ∈ collarShell := by
        refine ⟨?_, hk4⟩
        have h1 : 1 < ‖d.framed.proj‖ := hd.2.1
        rw [show d.framed.proj = _ from he] at h1
        rw [norm_smul, Real.norm_of_nonneg hs.le] at h1
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
        nlinarith [norm_nonneg (!₂[x j, -1, 0] : E3)]
      obtain ⟨d', hd', hp⟩ := hrow.covered j _ (mul_pos hk hs) hs'
      exact hp ▸ RibbonPicture.points_ofGraph G₁.1 ▸ .inl ⟨d', hd'.1, rfl⟩
  -- the push does not meet the graph
  have hpush : ∀ v : E3, turnChart v ∉ T.image → ∀ m : ℝ, 2 < m → m < 4 → 2 < ‖v‖ →
      turnChart ((m / ‖v‖) • v) ∉ T.image := by
    intro v hv m hm2 hm4 hv2 hmem'
    set u := (m / ‖v‖) • v with hu
    have hv0 : 0 < ‖v‖ := by linarith
    have hun : ‖u‖ = m := by
      rw [hu, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le),
        div_mul_cancel₀ _ hv0.ne']
    have huc : u ∈ collarShell := ⟨by linarith [hun], by linarith [hun]⟩
    have hu0 : u ≠ 0 := fun e => by rw [e, norm_zero] at hun; linarith
    have hvne : v ≠ 0 := norm_pos_iff.1 hv0
    rw [turnChart_eq hu0, hT₁ _ (mem_ball_zero_iff.2 (sphereTurn_mem_collarShell huc).2)] at hmem'
    have hk : sphereTurn v = (m / ‖v‖) • sphereTurn u := by
      rw [hu, sphereTurn_smul (ne_of_gt (div_pos (by linarith) hv0)), smul_smul,
        mul_inv_cancel₀ (ne_of_gt (div_pos (by linarith) hv0)), one_smul]
    have h4 : ‖sphereTurn v‖ < 4 := by
      rw [norm_sphereTurn, div_lt_iff₀ hv0]; linarith
    refine hv ?_
    rw [turnChart_eq hvne, hT₁ _ (mem_ball_zero_iff.2 h4), hk]
    exact hray _ hmem' (sphereTurn_mem_collarShell huc) _ (div_pos (by linarith) hv0) (hk ▸ h4)
  have hzero : turnChart 0 ∈ T.image :=
    (hT₂ 0 (mem_ball_self four_pos)).2 ((hY 0 (mem_ball_self four_pos)).1 h₂.center_mem)
  have hsouth : toSphereThree (0 : E3) ∈ T.image :=
    (hT₁ 0 (mem_ball_self four_pos)).2 hcenter
  obtain ⟨θ, hθ⟩ := exists_pushedClass h₂.isLocalDiffeomorph.contMDiff.continuous hzero hsouth
    hpush fun v hv => (hY v hv).trans (hT₂ v hv).symm
  refine ⟨θ, ?_, ?_⟩
  swap
  · -- the sum
    have hB : ∀ p, p ∉ toSphereThree '' closedBall (0 : E3) 1 → ∃ v ∈ ball (0 : E3) 4,
        turnChart v = p := fun p hp => compl_image_closedBall_one_eq.subset hp
    have hturn : ∀ v ∈ collarShell, φ₂ (invFun turnChart (toSphereThree v)) = φ₂ (sphereTurn v) :=
      fun v hv => by
      rw [(toSphereThree_eq_turnChart hv.1.le).1, invFun_turnChart]
    have him : (φ₂ ∘ invFun turnChart) '' (toSphereThree '' closedBall
      (0 : E3) 1)ᶜ = φ₂ '' ball 0 4 := by
      rw [compl_image_closedBall_one_eq, image_image]
      simp [invFun_turnChart]
    refine
      { chart₁ :=
          { isLocalDiffeomorph := fun w => CircleSurgery.isLocalDiffeomorphAt_toSphereThree w
            injective := toSphereThree_injective
            positive := preservesOrientationAt_toSphereThree
            center_mem := hsouth
            star := ?_ }
        chart₂ := h₂
        row := ⟨_, hrow, ?_⟩
        exterior₁ :=
          { isLocalDiffeomorphAt := fun p hp => ?_
            positive := fun p hp => ?_
            picture := ?_
            omega := ?_ }
        exterior₂ :=
          { isLocalDiffeomorphAt := fun p _ =>
              (Diffeomorph.refl (𝓡 3) Y₂.manifold.carrier ∞).isLocalDiffeomorph p
            positive := fun p _ => preservesOrientationAt_id p
            picture := ?_
            omega := ⟨⟨fun p => ⟨p, fun h => p.2 (.inl h)⟩, continuous_subtype_val.subtype_mk _⟩,
              ⟨fun p => ⟨p, fun h => p.2 (.inl h)⟩, continuous_subtype_val.subtype_mk _⟩,
              fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ }
        injOn₁ := ?_
        injOn₂ := injective_id.injOn
        turn := hturn
        cover := ?_
        overlap := ?_ }
    · intro v hv hm s hs
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
      · exact (hT₁ _ (mem_ball_zero_iff.2 (by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans_lt h))).2
            (hstar v (mem_ball_zero_iff.2 h) ((hT₁ v (mem_ball_zero_iff.2 h)).1 hm) s hs)
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · rwa [one_smul]
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [zero_smul]; exact hsouth
        have h1 : ‖sphereTurn v‖ = 1 := by rw [norm_sphereTurn, h]; norm_num
        rw [(toSphereThree_eq_turnChart (by linarith)).1,
          hT₂ _ (mem_ball_zero_iff.2 (by linarith))] at hm
        have key : ∀ k ∈ Ioo (1 / 4 : ℝ) 1, toSphereThree (k • v) ∈ T.image := fun k hk => by
          have hn : 1 ≤ ‖k • v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [hk.1]), h]; linarith [hk.1]
          have hk0 : 0 < k := by linarith [hk.1]
          rw [(toSphereThree_eq_turnChart hn).1, sphereTurn_smul hk0.ne']
          refine (hT₂ _ ?_).2 (hsat _ hm h1 _ ⟨one_lt_inv_iff₀.2 ⟨hk0, hk.2⟩, ?_⟩)
          · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk0.le), h1,
              mul_one, inv_lt_iff_one_lt_mul₀ hk0]
            linarith [hk.1]
          · rw [inv_lt_iff_one_lt_mul₀ hk0]; linarith [hk.1]
        rcases le_or_gt s (1 / 2) with hs2 | hs2
        · have hmid : ‖(1 / 2 : ℝ) • v‖ < 4 := by rw [norm_smul, h]; norm_num
          have := (hT₁ _ (mem_ball_zero_iff.2 hmid)).1 (key (1 / 2) (by norm_num))
          have h' := hstar _ (mem_ball_zero_iff.2 hmid) this (2 * s) ⟨by linarith, by linarith⟩
          rw [smul_smul, show 2 * s * (1 / 2) = s by ring] at h'
          exact (hT₁ _ (mem_ball_zero_iff.2 (by
            rw [norm_smul, Real.norm_of_nonneg hs0.le, h]; linarith))).2 h'
        · exact key s ⟨by linarith, hs1⟩
    · show (RibbonPicture.ofGraph T).restrict (toSphereThree '' collarShell) = _
      have hsub : toSphereThree '' collarShell ⊆ toSphereThree '' ball (0 : E3) 4 :=
        image_mono fun v hv => mem_ball_zero_iff.2 hv.2
      rw [← RibbonPicture.restrict_restrict _ hsub, hin, RibbonPicture.restrict_map,
        toSphereThree_injective.preimage_image,
        RibbonPicture.restrict_restrict _ fun v hv => mem_ball_zero_iff.2 hv.2]
    · obtain ⟨v, -, rfl⟩ := hB p hp
      exact (isLocalDiffeomorphAt_invFun_turnChart v).1.comp (hg := h₂.isLocalDiffeomorph _)
    · obtain ⟨v, -, rfl⟩ := hB p hp
      exact PreservesOrientationAt.comp (h₂.positive _) (isLocalDiffeomorphAt_invFun_turnChart v).2
        ((h₂.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_invFun_turnChart v).1.mdifferentiableAt (by simp))
    · rw [him]
      show ((RibbonPicture.ofGraph T).restrict _).map (φ₂ ∘ invFun turnChart) = _
      rw [compl_image_closedBall_one_eq, hout, ← hpic]
      exact RibbonPicture.map_map_of_eventuallyEq
        (fun q hq => RibbonPicture.direction_proj G₂.1 q hq.1)
        (fun z _ => Eventually.of_forall fun y => congrArg φ₂ (invFun_turnChart y))
        (fun z _ => (isLocalDiffeomorph_turnChart z).mdifferentiableAt (by simp))
        (fun z _ => ((isLocalDiffeomorphAt_invFun_turnChart z).1.comp (hg :=
          h₂.isLocalDiffeomorph _)).mdifferentiableAt
          (by simp))
    · -- the class
      have hv : ∀ p : ↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ,
          φ₂ (invFun turnChart p) ∉ Y₂.graph.image ∧ ContinuousAt (invFun turnChart)
            (p : SphereThree) :=
        fun p => by
          obtain ⟨v, hv, hvp⟩ := hB p fun h => p.2 (.inr h)
          rw [← hvp, invFun_turnChart, hY v hv, ← hT₂ v hv, hvp]
          exact ⟨fun hm => p.2 (.inl hm),
            hvp ▸ (isLocalDiffeomorphAt_invFun_turnChart v).1.contMDiffAt.continuousAt⟩
      let j : C(↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ, ↥T.imageᶜ) :=
        ⟨fun p => ⟨p, fun h => p.2 (.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
      let f : C(↥(T.image ∪ toSphereThree '' closedBall (0 : E3) 1)ᶜ, ↥Y₂.graph.imageᶜ) :=
        ⟨fun p => ⟨φ₂ (invFun turnChart p), (hv p).1⟩,
          (h₂.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_iff_continuousAt.2 fun p =>
            (hv p).2.comp continuous_subtype_val.continuousAt)).subtype_mk _⟩
      exact ⟨f, j, fun _ => rfl, fun _ => rfl, hθ f j (fun _ => rfl) fun _ => rfl⟩
    · show (((RibbonPicture.ofGraph Y₂.graph).restrict _).map id :
        RibbonPicture _ _ (𝓡 3) Y₂.manifold.carrier) = _
      rw [RibbonPicture.map_id_self, image_id]
    · intro p hp q hq hpq
      obtain ⟨v, -, rfl⟩ := hB p hp
      obtain ⟨w, -, rfl⟩ := hB q hq
      change φ₂ (invFun turnChart (turnChart v)) = φ₂ (invFun turnChart (turnChart w)) at hpq
      rw [invFun_turnChart, invFun_turnChart] at hpq
      exact congrArg turnChart (h₂.injective hpq)
    · rw [him, image_id, ← univ_subset_iff]
      intro y _
      by_cases hy : y ∈ φ₂ '' closedBall 0 1
      · exact .inl (image_mono (closedBall_subset_ball (by norm_num)) hy)
      · exact .inr hy
    · rintro _ ⟨hy₁, hy₂⟩
      rw [him] at hy₁
      obtain ⟨v, hv, rfl⟩ := hy₁
      rw [image_id] at hy₂
      have hvc : v ∈ collarShell := ⟨not_le.1 fun h => hy₂ ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩,
        mem_ball_zero_iff.1 hv⟩
      refine ⟨toSphereThree (sphereTurn v), ⟨_, sphereTurn_mem_collarShell hvc, rfl⟩, ?_⟩
      rw [Function.comp_apply, hturn _ (sphereTurn_mem_collarShell hvc), sphereTurn_sphereTurn]
  · -- compatibility: every strand comes into the ball about the pole
    intro e γ hγ
    obtain ⟨h₀, hlow⟩ := hlow
    obtain ⟨s₀, hs₀, hs₀U⟩ := exists_mem_poleBall hT hin hlow e
    exact weightDegree_of_mem_poleBall h₂ hY₂ hout hpic
      (fun v hv => (hY v hv).trans (hT₂ v hv).symm) hθ hγ hs₀ hs₀U

end ColouredTriple

end Canon

end
