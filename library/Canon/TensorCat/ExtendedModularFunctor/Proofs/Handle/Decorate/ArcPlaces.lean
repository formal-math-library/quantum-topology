/-
The coordinates about the arc of a handle space, read at its feet.
-/
import Canon.DGGPR.Proofs.Operations.Basic
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Verticals

/-!
# The coordinates about the arc at its feet

The values of the coordinates about the arc of a handle space lie over the two glued discs, and
at the feet they are the coordinates about the verticals: the column reads the axis to the vertical
and the first direction to the framing.

## Main results

* `BordismPresentation.ModularFunctor.exists_arcMap_eq`.
* `BordismPresentation.ModularFunctor.IsHandleMap.pushPoint_foot`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface DGGPR RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}

variable (q) in
/-- The values of the coordinates about the arc lie over the glued discs. -/
theorem exists_arcMap_eq {w : ℂ × ℝ} (hw : w ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 2) :
    ∃ i ∈ ({a, b} : Set S.index), ∃ z ∈ closedBall (0 : ℂ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      arcMap X a b q w = q (X.disc i z, t) := by
  obtain ⟨h1, h2, h3⟩ := hw
  by_cases h : w.2 ≤ 1
  · exact ⟨a, Or.inl rfl, w.1, ball_subset_closedBall h1, w.2, ⟨h2.le, h⟩, if_pos h⟩
  · refine ⟨b, Or.inr rfl, seamReflection w.1, ?_, 2 - w.2, ⟨by linarith, by linarith⟩, if_neg h⟩
    rw [mem_closedBall_zero_iff, norm_seamReflection]
    exact (mem_ball_zero_iff.1 h1).le

/-- **A map which is the coordinate of a vertical** carries the direction `l (-i)` of the plane
and `m` of the height to `l` times the framing and `m` times the velocity of the vertical. -/
theorem IsHandleMap.mfderiv_eq_vertical (hq : IsHandleMap G X Y B q r) (i : S.index) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) {φ : ℝ × ℝ × ℝ → B.carrier} {A : ℝ × ℝ × ℝ → ℂ × ℝ}
    {A' : ℝ × ℝ × ℝ →L[ℝ] ℂ × ℝ} {p v : ℝ × ℝ × ℝ} (hA : HasFDerivAt A A' p)
    (hA₀ : A p = (0, u)) (hφ : φ =ᶠ[𝓝 p] fun x => q (X.disc i (A x).1, (A x).2)) {l m : ℝ}
    (hv : A' v = (l • -Complex.I, m)) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p v : EuclideanSpace ℝ (Fin (2 + 1))) =
      l • (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q (x, u)) (X.disc i 0) (X.framing i) :
        EuclideanSpace ℝ (Fin (2 + 1))) +
      m • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) u 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) := by
  set ψ : ℂ × ℝ → B.carrier := fun w => q (X.disc i w.1, w.2)
  have hψ : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ψ (0, u) :=
    (hq.regular_disc i (p := ((0 : ℂ), u)) ⟨mem_ball_self hq.radius_pos, hu⟩).mdifferentiableAt
      (n := ∞) (by simp)
  set L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ψ (0, u)
  have hvel : L (0, 1) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) u 1 := by
    have hc : HasFDerivAt (fun s : ℝ => ((0 : ℂ), s))
        (ContinuousLinearMap.inr ℝ ℂ ℝ) u := (ContinuousLinearMap.inr ℝ ℂ ℝ).hasFDerivAt
    show _ = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (ψ ∘ fun s : ℝ => ((0 : ℂ), s)) u 1
    rw [mfderiv_comp u hψ hc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hc.fderiv]
    rfl
  have hframe : L (-Complex.I, 0) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q (x, u)) (X.disc i 0) (X.framing i) := by
    have hc : HasFDerivAt (fun z : ℂ => (z, u)) (ContinuousLinearMap.inl ℝ ℂ ℝ) (0 : ℂ) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have hz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => q (X.disc i z, u)) 0 :=
      MDifferentiableAt.comp (g := ψ) (f := fun z : ℂ => (z, u)) (0 : ℂ) hψ
        hc.differentiableAt.mdifferentiableAt
    have hdisc := X.smooth i 0 (mem_ball_self (by norm_num))
    have hinv : hdisc.localInverse (X.disc i 0) = 0 :=
      hdisc.localInverse_left_inv hdisc.localInverse_mem_target
    have hx : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q (x, u)) (X.disc i 0) := by
      refine ((hinv.symm ▸ hz).comp (X.disc i 0)
        (hdisc.localInverse_isLocalDiffeomorphAt.mdifferentiableAt (n := ∞) (by simp))
          ).congr_of_eventuallyEq ?_
      filter_upwards [hdisc.localInverse_eventuallyEq_right] with y hy
      exact congrArg (fun x => q (x, u)) hy.symm
    refine Eq.trans ?_ (congrArg (fun F => F (-Complex.I : ℂ))
      (mfderiv_comp (0 : ℂ) hx (hdisc.mdifferentiableAt (n := ∞) (by simp))))
    show L (-Complex.I, 0) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (ψ ∘ fun z : ℂ => (z, u)) 0 (-Complex.I : ℂ)
    rw [mfderiv_comp (0 : ℂ) hψ hc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hc.fderiv]
    rfl
  rw [show (fun x => q (X.disc i (A x).1, (A x).2)) = ψ ∘ A from rfl] at hφ
  rw [hφ.mfderiv_eq, mfderiv_comp p (hA₀.symm ▸ hψ) hA.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, hA.fderiv]
  show (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ψ (A p) (A' v) : EuclideanSpace ℝ (Fin (2 + 1))) = _
  rw [hA₀, hv, show ((l • -Complex.I, m) : ℂ × ℝ) = l • (-Complex.I, (0 : ℝ)) + m • (0, 1) by
    simp]
  show L _ = _
  rw [map_add, map_smul, map_smul, hvel, hframe]
  rfl

/-- The circle at a foot of the arc. -/
def footIndex (a b : S.index) (upper : Bool) : S.index :=
  bif upper then b else a

/-- The height in the vertical of a foot of the column at the height `t`. -/
def footHeight (upper : Bool) (t : ℝ) : ℝ :=
  bif upper then 5 / 4 - t / 2 else 3 / 4 + t / 2

/-- **The column at the feet.**  It reads the axis to the vertical of the foot and the first
direction to the framing there. -/
theorem IsHandleMap.pushPoint_foot (hq : IsHandleMap G X Y B q (1 / 4)) (upper : Bool) {t : ℝ}
    (ht : footHeight upper t ∈ Ioo (0 : ℝ) 1) {C : Type u} (α β γ : ℝ) (V : C) :
    pushPoint (arcChart X a b q (1 / 4)) ((1 / 2, 1 / 2, t), (0, 0, α), (β, 0, γ), V) =
      ⟨q (X.disc (footIndex a b upper) 0, footHeight upper t),
        (outward (!upper) / 2 * α) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => q (X.disc (footIndex a b upper) 0, s)) (footHeight upper t) 1,
        (β / 16) • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q (x, footHeight upper t))
            (X.disc (footIndex a b upper) 0) (X.framing (footIndex a b upper)) +
          (outward (!upper) / 2 * γ) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
            (fun s => q (X.disc (footIndex a b upper) 0, s)) (footHeight upper t) 1, V⟩ := by
  set p : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, t)
  obtain ⟨hP, hP'⟩ := hasFDerivAt_tubePlace (1 / 4 / 4) (1 / 2, 1 / 2) (1 / 2) (3 / 4) p
  rw [← arcPlace_eq_tubePlace] at hP hP'
  have h0 : arcPlace (1 / 4) p = (0, 3 / 4 + t / 2) := by
    simp [arcPlace_eq_tubePlace, tubePlace, p]
    ring
  obtain ⟨A, A', hA, hA₀, hev, hd⟩ :
      ∃ (A : ℝ × ℝ × ℝ → ℂ × ℝ) (A' : ℝ × ℝ × ℝ →L[ℝ] ℂ × ℝ), HasFDerivAt A A' p ∧
        A p = (0, footHeight upper t) ∧
        arcChart X a b q (1 / 4) =ᶠ[𝓝 p]
          (fun x => q (X.disc (footIndex a b upper) (A x).1, (A x).2)) ∧
        ∀ x z : ℝ, A' (x, 0, z) = ((x / 16) • -Complex.I, outward (!upper) / 2 * z) := by
    cases upper
    · refine ⟨arcPlace (1 / 4), _, hP, h0, ?_, fun x z => ?_⟩
      · have hlt : (arcPlace (1 / 4) p).2 < 1 := by
          rw [h0]
          exact ht.2
        filter_upwards [hP.continuousAt.eventually
          ((isOpen_Iio.preimage continuous_snd).mem_nhds hlt)] with x hx
        exact if_pos (le_of_lt hx)
      · rw [hP']
        simp [outward]
        ring
    · let R : ℂ × ℝ →L[ℝ] ℂ × ℝ := ((-(Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp
        (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod (-ContinuousLinearMap.snd ℝ ℂ ℝ)
      have hR : HasFDerivAt (fun w : ℂ × ℝ => (seamReflection w.1, 2 - w.2)) R
          (arcPlace (1 / 4) p) :=
        ((-(Complex.conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt.comp _ hasFDerivAt_fst).prodMk
          (hasFDerivAt_snd.const_sub 2)
      refine ⟨_, _, hR.comp p hP, ?_, ?_, fun x z => ?_⟩
      · simp only [Function.comp_apply, h0, seamReflection, map_zero, neg_zero, footHeight, cond]
        exact Prod.ext rfl (by ring)
      · have hgt : 1 < (arcPlace (1 / 4) p).2 := by
          rw [h0]
          have := ht.2
          simp only [footHeight, cond] at this
          linarith
        filter_upwards [hP.continuousAt.eventually
          ((isOpen_Ioi.preimage continuous_snd).mem_nhds hgt)] with x hx
        exact if_neg (not_le.2 hx)
      · simp only [ContinuousLinearMap.comp_apply, hP', R, ContinuousLinearMap.prod_apply,
          neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, outward]
        refine Prod.ext ?_ (by simp; ring)
        simp [map_ofNat]
        ring
  have hd₁ := hq.mfderiv_eq_vertical _ ht hA hA₀ hev (v := (0, 0, α)) (hd 0 α)
  have hd₂ := hq.mfderiv_eq_vertical _ ht hA hA₀ hev (v := (β, 0, γ)) (hd β γ)
  refine figurePoint_ext ?_ (hd₁.trans ?_) hd₂ V
  · simp only [hev.self_of_nhds, hA₀]
  · rw [zero_div, zero_smul, zero_add]

end BordismPresentation.ModularFunctor

end
