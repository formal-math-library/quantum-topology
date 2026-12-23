import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabClearBox
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLoop
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Relabel

/-!
# A trivial circle beside a slab band

A slab band with a trivial circle in a ball that misses it has the value of the band times
`-(ω⁴ + ω⁻⁴)`: the circle is carried to a clear straight box, along the line of sight out of the
band and then to the right of it, where it adds a free circle to the code and no turns.

## Main results

* `Canon.QuantumTrace.slabValue_of_unknotModel`
-/

noncomputable section

open Set Function Filter

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

open Skein.SpaceBracket (HasTail)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

section

open scoped ContDiff

/-- A smooth family of bands and a moving circle that misses them give a homotopy. -/
theorem IsSlabFamily.homotopic_addLoop {F G : Fin a ⊕ Fin l → ℝ × ℝ → E}
    (h : IsSlabFamily e F G) {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ u, ε ≤ c u 2) (h1 : ∀ u, c u 2 + ε ≤ 1)
    (hd : ∀ u k, ∀ s ∈ slabTimes k, ∀ t, F k (u, s) ≠ boxCircle (c u) ε t) :
    SlabHomotopic e
      (Canon.addLoop (fun k t => F k (0, t)) (boxCircle (c 0) ε),
        Canon.addLoop (fun k t => G k (0, t)) fun _ => ε • sightVector)
      (Canon.addLoop (fun k t => F k (1, t)) (boxCircle (c 1) ε),
        Canon.addLoop (fun k t => G k (1, t)) fun _ => ε • sightVector) := by
  refine ⟨_, _, h.addLoop (P := fun x => boxCircle (c x.1) ε x.2)
    (Q := fun _ => ε • sightVector) (contDiff_boxCircle ε (hc.comp contDiff_fst) contDiff_snd)
    contDiff_const (fun u => isSlabLoop_boxCircle hε (h0 u) (h1 u)) hd, fun k t _ => ?_⟩
  rcases addLoop_component_cases k with rfl | ⟨k, rfl⟩ <;> simp [addLoop_map]

/-- The points of a family over the unit interval of time are bounded. -/
theorem IsSlabFamily.exists_bound {F G : Fin a ⊕ Fin l → ℝ × ℝ → E} (h : IsSlabFamily e F G) :
    ∃ M : ℝ, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ slabTimes k, ‖F k (u, t)‖ ≤ M := by
  have hk : ∀ k, ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖F k x‖ ≤ M := fun k =>
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((h.smooth k).continuousOn.mono (prod_mono (subset_univ _) (Icc_subset_slabTimes k)))
  choose M hM using hk
  refine ⟨∑ k, |M k|, fun k u hu t ht => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ k))
  obtain ⟨s, hs, he⟩ : ∃ s ∈ Icc (0 : ℝ) 1, F k (u, s) = F k (u, t) := by
    rcases k with i | i
    · exact ⟨t, ht, rfl⟩
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      have := ((h.band u).periodic i).sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one] at this
  rw [← he]
  exact (hM k (u, s) ⟨hu, hs⟩).trans (le_abs_self _)

end

namespace QuantumTrace

open UnorientedVirtualTangleDiagram VirtualTangleDiagram

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- One more free circle multiplies the matrix of a code by the value of a loop. -/
theorem biangleMatrix_addFreeCircle (D : UnorientedVirtualTangleDiagram (n + m)) :
    biangleMatrix ω { D with numFreeCircles := D.numFreeCircles + 1 } =
      PlanarMatching.loopValue (cupWeight ω) (capWeight ω) • biangleMatrix ω D := by
  simp only [biangleMatrix, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  simp only [pairingSum, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun B _ => ?_
  set D' : UnorientedVirtualTangleDiagram (n + m) :=
    { D with numFreeCircles := D.numFreeCircles + 1 }
  have hs : D'.smoothPartner B = D.smoothPartner B := funext fun x => by cases x <;> rfl
  have hn : D'.numClosed (D'.smoothPartner B) = D.numClosed (D.smoothPartner B) := by
    rw [hs]; rfl
  by_cases hB : ∀ i, generatedSetoid D.edge (D.smoothPartner B) (.inr i)
      (.inr ((toEndPairing P).1 i))
  · rw [if_pos hB, if_pos (by rw [hs]; exact hB), hn, ← add_assoc, pow_succ]
    ring
  · rw [if_neg hB, if_neg (by rw [hs]; exact hB)]

/-- A band with a circle far to its right has `-(ω⁴ + ω⁻⁴)` times the value. -/
theorem slabValue_addLoop_far (h : IsStraightBand e γ W) (hg : h.tangle.IsGeneric) {c : E} {ε : ℝ}
    (hε : 0 < ε) (h0 : ε ≤ c 2) (h1 : c 2 + ε ≤ 1)
    (hfar : ∀ k, ∀ s ∈ slabTimes k, γ k s 0 < c 0 - ε) :
    slabValue ω e (addLoop γ (boxCircle c ε), addLoop W fun _ => ε • sightVector) =
      -((ω : R) ^ 4 + ((ω⁻¹ : Rˣ) : R) ^ 4) • slabValue ω e (γ, W) := by
  obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
  obtain ⟨G, hG⟩ := h.exists_hasTurns hg
  have hsep : ∀ k, ∀ s ∈ slabTimes k, ∀ t, γ k s 0 ≠ boxCircle c ε t 0 := fun k s hs t he => by
    have := (abs_le.1 (abs_boxCircle_le c hε.le t).1).1
    linarith [hfar k s hs]
  have hL := h.addLoop (isSlabLoop_boxCircle hε h0 h1)
    fun k s hs t he => hsep k s hs t (congrArg (fun x : E => x 0) he)
  have hd : ∀ t, HasDerivAt (fun t => (boxCircle c ε t 0, boxCircle c ε t 2))
      (-(ε * Real.pi * Skein.Closure.sn t), ε * Real.pi * Skein.Closure.cn t) t := fun t => by
    have hc := hasDerivAt_boxCircle c ε t
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hc).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hc)
  have himm : ∀ t, (-(ε * Real.pi * Skein.Closure.sn t), ε * Real.pi * Skein.Closure.cn t) ≠
      ((0, 0) : ℝ × ℝ) := fun t he => by
    have := Skein.Closure.sn_sq_add_cn_sq t
    simp [hε.ne', Real.pi_ne_zero] at he
    simp [he.1, he.2] at this
  have hDL : D.addFreeCircle.IsProjectionOf hL.tangle :=
    VirtualTangleDiagram.IsProjectionOf.addLoop h hL hD (fun t => (hd t).deriv ▸ himm t)
      (fun s t he => Skein.Closure.exists_eq_add_int
        (by simpa [hε.ne'] using congrArg Prod.snd he)
        (by simpa [hε.ne'] using congrArg Prod.fst he))
      fun k s hs t he => hsep k s hs t (congrArg Prod.fst he)
  have hGL := Tangle.HasTurns.addLoop h hL hG hε.ne' fun t => by
    rw [(hasDerivAt_boxCircle c ε t).deriv]
    simpa [frontProjection_apply] using himm t
  rw [IsSlabCode.slabValue_eq ω (x := (D.addFreeCircle, G))
      ⟨_, _, hL, SlabHomotopic.refl (p := (_, _)) hL.toIsSlabBand, hDL, hGL⟩,
    IsSlabCode.slabValue_eq ω (x := (D, G))
      ⟨γ, W, h, SlabHomotopic.refl (p := (γ, W)) h.toIsSlabBand, hD, hG⟩,
    show D.addFreeCircle.toUnorientedVirtualTangleDiagram =
      { D.toUnorientedVirtualTangleDiagram with numFreeCircles := D.numFreeCircles + 1 } from rfl,
    biangleMatrix_addFreeCircle, loopValue_biangle, smul_comm]

/-- A slab band with a trivial circle in a ball that misses it has `-(ω⁴ + ω⁻⁴)` times its
value. -/
theorem slabValue_of_unknotModel {φ : E → E} (hφ : IsSlabChart φ) (h : IsSlabBand e γ W)
    {a' l' : ℕ} {e' : Fin a' × Fin 2 ≃ Fin n ⊕ Fin m} {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}
    (h' : IsSlabBand e' γ' W')
    (hm : IsSlabModel φ Skein.unknotModel (slabFramedPoints γ W) γ' W') :
    slabValue ω e' (γ', W') =
      -((ω : R) ^ 4 + ((ω⁻¹ : Rˣ) : R) ^ 4) • slabValue ω e (γ, W) := by
  -- both bands in one clear straight box
  have hm0 : IsSlabModel φ ∅ (slabFramedPoints γ W) γ W := ⟨by simp, hm.disjoint⟩
  obtain ⟨p, ε, K, hε, hp0, hp1, hclear, -, hall⟩ := hφ.exists_clearBox h hm0 ∅
  obtain ⟨γ₁, W₁, hb₁, hh₁, hm₁⟩ :=
    hall ⟨fun _ _ => Iff.rfl, fun q hq => hq.elim, fun q hq => hq.elim⟩ h hm0
  obtain ⟨γ₁', W₁', hb₁', hh₁', hm₁'⟩ := hall Skein.SpaceBracket.hasTail_unknot h' hm
  have hK : slabFramedPoints γ₁ W₁ = K := by simpa using hm₁.framedPoints_eq
  rw [slabValue_eq_of_homotopic ω hh₁', slabValue_eq_of_homotopic ω hh₁]
  have hloop : ∀ {c : E}, c 2 = p 2 → IsSlabLoop (boxCircle c ε) fun _ => ε • sightVector :=
    fun hc => isSlabLoop_boxCircle hε (hc ▸ hp0.le) (hc ▸ hp1.le)
  have hclear' : ∀ k, ∀ s ∈ slabTimes k, ∀ (c : E) t, c 0 = p 0 → c 2 = p 2 →
      γ₁ k s ≠ boxCircle c ε t := fun k s hs c t hc0 hc2 he => by
    have hb := abs_boxCircle_le c hε.le t
    rw [← he, hc0, hc2] at hb
    have hmem : (γ₁ k s, W₁ k s) ∈ K := hK ▸ mem_iUnion.2 ⟨k, s, hs, rfl⟩
    rcases hclear _ hmem with hx | hx <;> simp at hx <;> linarith [hb.1, hb.2]
  have hbL := hb₁.addLoop (hloop (c := p) rfl) fun k s hs t => hclear' k s hs p t rfl rfl
  rw [slabValue_eq_of_framedPoints_eq ω hb₁' hbL (by
    rw [hm₁'.framedPoints_eq, slabFramedPoints_addLoop, hK, range_boxCircle])]
  -- a bounded homotopy to a generic straight band
  obtain ⟨γs, Ws, hs, hhs⟩ := hb₁.exists_straight
  obtain ⟨γ₂, W₂, h₂, hh₂, hg⟩ := hs.exists_generic
  rw [slabValue_eq_of_homotopic ω (hhs.trans hh₂)]
  obtain ⟨F₀, G₀, hF₀, hends⟩ := hhs.trans hh₂
  obtain ⟨M, hM⟩ := hF₀.exists_bound
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ (⊤ : ℕ∞) σ := Real.smoothTransition.contDiff
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hF := hF₀.comp_time hσ
  have hcoord : ∀ (x : E) (i : Fin 3), |x i| ≤ ‖x‖ := fun x i => PiLp.norm_apply_le x i
  have hM₁ : ∀ k, ∀ t ∈ slabTimes k, ‖γ₁ k t‖ ≤ M := fun k t ht =>
    (congrArg norm (hends k t ht).1.1).symm.trans_le (hM k 0 (left_mem_Icc.2 zero_le_one) t ht)
  set v : E := EuclideanSpace.single 1 (|M| + |p 1| + 1)
  set w : E := EuclideanSpace.single 0 (|M| + |p 0| + 2 * ε + 1)
  have hfam₁ := (⟨fun k => (hb₁.smooth k).comp contDiff_snd.contDiffOn fun x hx => hx.2,
    fun k => (hb₁.smooth_field k).comp contDiff_snd.contDiffOn fun x hx => hx.2, fun _ => hb₁⟩ :
      IsSlabFamily e (fun k x => γ₁ k x.2) fun k x => W₁ k x.2)
  have hbehind : ∀ k, ∀ s ∈ slabTimes k, ∀ (c : E) t, c 1 = p 1 + (|M| + |p 1| + 1) →
      γ₁ k s ≠ boxCircle c ε t := fun k s hs c t hc he => by
    have h₁ := congrArg (fun x : E => x 1) he
    simp [hc] at h₁
    have := (hcoord (γ₁ k s) 1).trans (hM₁ k s hs)
    rw [h₁] at this
    linarith [le_abs_self (p 1 + (|M| + |p 1| + 1)), neg_abs_le (p 1), le_abs_self M]
  -- along the line of sight
  have hA := hfam₁.homotopic_addLoop (c := fun u => p + σ u • v)
    (contDiff_const.add (hσ.smul contDiff_const)) hε (fun u => by simpa [v] using hp0.le)
    (fun u => by simpa [v] using hp1.le)
    fun u k s hs t => hclear' k s hs _ t (by simp [v]) (by simp [v])
  -- to the right
  have hB := hfam₁.homotopic_addLoop (c := fun u => p + v + σ u • w)
    (contDiff_const.add (hσ.smul contDiff_const)) hε (fun u => by simpa [v, w] using hp0.le)
    (fun u => by simpa [v, w] using hp1.le)
    fun u k s hs t => hbehind k s hs _ t (by simp [v, w])
  -- the homotopy of the band
  have hfar : ∀ k, ∀ u, ∀ s ∈ slabTimes k, F₀ k (σ u, s) 0 < (p + v + w) 0 - ε := by
    intro k u s hs
    have := (le_abs_self _).trans ((hcoord (F₀ k (σ u, s)) 0).trans (hM k _ (hσI u) s hs))
    simp [v, w]
    linarith [neg_abs_le (p 0), le_abs_self M]
  have hC := hF.homotopic_addLoop (c := fun _ => p + v + w) contDiff_const hε
    (fun _ => by simpa [v, w] using hp0.le) (fun _ => by simpa [v, w] using hp1.le)
    fun u k s hs t he => by
      have h₁ := congrArg (fun x : E => x 0) he
      have := (abs_le.1 (abs_boxCircle_le (p + v + w) hε.le t).1).1
      simp only at h₁
      linarith [hfar k u s hs]
  simp only [hσ0, hσ1, zero_smul, one_smul, add_zero] at hA hB hC
  have hb₂ : IsSlabBand e (addLoop γ₂ (boxCircle (p + v + w) ε))
      (addLoop W₂ fun _ => ε • sightVector) :=
    h₂.toIsSlabBand.addLoop (hloop (by simp [v, w])) fun k s hs t he => by
      have := hfar k 1 s hs
      rw [hσ1, (hends k s hs).2.1] at this
      have := (abs_le.1 (abs_boxCircle_le (p + v + w) hε.le t).1).1
      have h₁ := congrArg (fun x : E => x 0) he
      simp only at h₁
      linarith
  have hC' := (SlabHomotopic.of_eqOn (e := e)
    (p := (addLoop γ₂ (boxCircle (p + v + w) ε), addLoop W₂ fun _ => ε • sightVector))
    (q := (addLoop (fun k t => F₀ k (1, t)) (boxCircle (p + v + w) ε),
      addLoop (fun k t => G₀ k (1, t)) fun _ => ε • sightVector)) hb₂ (fun k t ht => ?_)
    fun k t ht => ?_).symm
  · have h0' : SlabHomotopic e
        (addLoop γ₁ (boxCircle (p + v + w) ε), addLoop W₁ fun _ => ε • sightVector)
        (addLoop (fun k t => F₀ k (0, t)) (boxCircle (p + v + w) ε),
          addLoop (fun k t => G₀ k (0, t)) fun _ => ε • sightVector) := by
      refine SlabHomotopic.of_eqOn (p := (_, _)) (hb₁.addLoop (hloop (by simp [v, w])) ?_) ?_ ?_
      · exact fun k s hs t => hbehind k s hs _ t (by simp [v, w])
      all_goals
        intro k t ht
        rcases addLoop_component_cases k with rfl | ⟨k, rfl⟩ <;> simp only [addLoop_map,
          addLoop_last]
      exacts [(hends k t (slabTimes_castSucc k ▸ ht)).1.1,
        (hends k t (slabTimes_castSucc k ▸ ht)).1.2]
    rw [slabValue_eq_of_homotopic ω
      (((hA.trans hB).trans h0').trans (hC.trans hC'))]
    exact slabValue_addLoop_far ω h₂ hg hε (by simpa [v, w] using hp0.le)
      (by simpa [v, w] using hp1.le) fun k s hs => by
        have := hfar k 1 s hs
        rwa [hσ1, (hends k s hs).2.1] at this
  all_goals
    rcases addLoop_component_cases k with rfl | ⟨k, rfl⟩ <;> simp only [addLoop_map, addLoop_last]
  exacts [(hends k t (slabTimes_castSucc k ▸ ht)).2.1,
    (hends k t (slabTimes_castSucc k ▸ ht)).2.2]

end QuantumTrace

end Canon
