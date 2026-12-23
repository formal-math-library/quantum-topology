import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Polygon
import Canon.Other.Proofs.Lemmas.Topology.RotationLift
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Loops of frames of coupons

The frame of a coupon is a pair of independent vectors of space, flat when it is a positive
multiple of the unit vectors of `x` and of the height. A path of frames between flat ones is
deformed, the flat last frame being kept and the first one kept flat, into whole turns of a flat
frame about the vertical: the second vectors are carried to the vertical by rotations, as the
sphere is simply connected, and the first ones then wind in the horizontal plane.

## Main statements

* `Canon.Skein.RibbonLevel.exists_homotopy_turnFrame`
-/

noncomputable section

open Set
open scoped Real RealInnerProductSpace unitInterval

namespace Canon.Skein.RibbonLevel

/-- A frame is flat when its vectors point along `x` and along the height. -/
def IsFlatFrame (f : Point × Point) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ f = (!₂[a, 0, 0], !₂[0, b, 0])

/-- The flat frame of size `a`, `b` turned by the angle `2π m ρ` clockwise in the coordinates `x`
and `z`. -/
def turnFrame (m : ℤ) (a b ρ : ℝ) : Point × Point :=
  (!₂[a * Real.cos (2 * π * m * ρ), 0, -(a * Real.sin (2 * π * m * ρ))], !₂[0, b, 0])

lemma linearIndependent_pair_smul {v u : Point} {b : ℝ} (hv : v = !₂[0, b, 0]) (hb : b ≠ 0)
    (hu : u 0 ≠ 0 ∨ u 2 ≠ 0) : LinearIndependent ℝ ![u, v] := by
  subst hv
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have hs : s = 0 := by
    rcases hu with h | h
    · simpa [h] using congrArg (fun v : Point => v 0) hst
    · simpa [h] using congrArg (fun v : Point => v 2) hst
  refine ⟨hs, ?_⟩
  simpa [hs, hb] using congrArg (fun v : Point => v 1) hst

/-- The vertical unit vector. -/
private def up : Point := EuclideanSpace.single 1 1

private lemma smul_up (c : ℝ) : c • up = !₂[0, c, 0] := by
  ext i; fin_cases i <;> simp [up]

private lemma norm_up : ‖up‖ = 1 := by simp [up]

/-- Frames over the square that extend a path with flat ends, with second vector upwards on the
other three sides. -/
private lemma exists_square {R : ℝ → Point × Point} (hc : Continuous R)
    (hi : ∀ ρ, LinearIndependent ℝ ![(R ρ).1, (R ρ).2]) (h₀ : IsFlatFrame (R 0))
    (h₁ : IsFlatFrame (R 1)) :
    ∃ Q : ℝ × ℝ → Point × Point, Continuous Q ∧
      (∀ p, LinearIndependent ℝ ![(Q p).1, (Q p).2]) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, Q (0, ρ) = R ρ) ∧
      ∀ τ ρ, τ = 1 ∨ ρ = 0 ∨ ρ = 1 → ∃ b, 0 < b ∧ (Q (τ, ρ)).2 = !₂[0, b, 0] := by
  let S := Metric.sphere (0 : Point) 1
  have : SimplyConnectedSpace S := simplyConnectedSpace_sphere (by simp)
  have hne : ∀ ρ, (R ρ).2 ≠ 0 := fun ρ h => (hi ρ).ne_zero 1 (by simpa using h)
  have hend : ∀ ρ : ℝ, ρ = 0 ∨ ρ = 1 → ‖(R ρ).2‖⁻¹ • (R ρ).2 = up := by
    rintro ρ h
    obtain ⟨a, b, -, hb, he⟩ := show IsFlatFrame (R ρ) by rcases h with rfl | rfl <;> assumption
    have hv : (R ρ).2 = b • up := by rw [he, smul_up]
    rw [hv, norm_smul, norm_up, mul_one, Real.norm_of_nonneg hb.le, smul_smul,
      inv_mul_cancel₀ hb.ne', one_smul]
  let top : S := ⟨up, by simp [S, norm_up]⟩
  let γ : Path top top :=
    { toFun := fun ρ => ⟨‖(R ρ).2‖⁻¹ • (R ρ).2, by simp [S, norm_smul, hne]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h : Continuous fun ρ : I => (R ρ).2 := by fun_prop
        exact (h.norm.inv₀ fun ρ => norm_ne_zero_iff.2 (hne _)).smul h
      source' := Subtype.ext (hend _ (Or.inl rfl))
      target' := Subtype.ext (hend _ (Or.inr rfl)) }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ (Path.refl top)
  let G : C(I × (I × I), Point) := ⟨fun q => (H (q.1 * q.2.1, q.2.2) : Point), by fun_prop⟩
  obtain ⟨A, hA, -, hA'⟩ := exists_rotation_lift G fun q => by
    simp only [G, ContinuousMap.coe_mk]
    exact mem_sphere_zero_iff_norm.1 (H _).2
  have hstart : ∀ τ ρ, A (τ, ρ) (γ ρ : Point) = H (τ, ρ) := fun τ ρ => by
    simpa [G] using hA' (τ, ρ)
  -- corrected to be the identity at the start
  let B : I × I → Point → Point := fun q x => A q ((A (0, q.2)).symm x)
  have hfix : ∀ ρ, (A (0, ρ)).symm (γ ρ : Point) = γ ρ := fun ρ => by
    apply (A (0, ρ)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hstart]
    simp
  have hB : ∀ {f : I × I → Point}, Continuous f → Continuous fun q => B q (f q) := fun {f} hf => by
    refine continuous_iff_continuousAt.2 fun q => continuousAt_isometry_apply
      (fun x => (hA.comp (continuous_id.prodMk continuous_const)).continuousAt) ?_
    exact continuousAt_isometry_symm_apply (fun x => (hA.comp
      ((continuous_const.prodMk continuous_snd).prodMk continuous_const)).continuousAt)
      hf.continuousAt
  let P : ℝ → I := projIcc 0 1 zero_le_one
  refine ⟨fun p => (B (P p.1, P p.2) (R (P p.2)).1, B (P p.1, P p.2) (R (P p.2)).2), ?_, ?_, ?_, ?_⟩
  · have hP : Continuous fun p : ℝ × ℝ => (P p.1, P p.2) :=
      (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
    exact ((hB (f := fun q => (R q.2).1) (by fun_prop)).comp hP).prodMk
      ((hB (f := fun q => (R q.2).2) (by fun_prop)).comp hP)
  · intro p
    refine LinearIndependent.pair_iff.2 fun s t hst =>
      LinearIndependent.pair_iff.1 (hi (P p.2)) s t ?_
    simpa [B] using congrArg (fun x => A (0, P p.2) ((A (P p.1, P p.2)).symm x)) hst
  · intro ρ hρ
    simp [P, B, projIcc_of_mem _ hρ, projIcc_left]
  · intro τ ρ h
    have key : (H (P τ, P ρ) : Point) = up := by
      rcases h with rfl | rfl | rfl <;> simp [P, top]
    refine ⟨‖(R (P ρ)).2‖, norm_pos_iff.2 (hne _), ?_⟩
    have hv : (R (P ρ)).2 = ‖(R (P ρ)).2‖ • (γ (P ρ) : Point) := by
      simp [γ, smul_smul, hne]
    simp only [B]
    conv_lhs => rw [hv]
    rw [map_smul, map_smul, hfix, hstart, key, smul_up]

/-- Paths of frames between flat ones are turns about the vertical, up to deformations in which
the last frame is kept and the first one stays flat. -/
theorem exists_homotopy_turnFrame {R : ℝ → Point × Point} (hc : Continuous R)
    (hi : ∀ ρ, LinearIndependent ℝ ![(R ρ).1, (R ρ).2]) (h₀ : IsFlatFrame (R 0)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h₁ : R 1 = (!₂[a, 0, 0], !₂[0, b, 0])) :
    ∃ (m : ℤ) (H : ℝ × ℝ → Point × Point), Continuous H ∧
      (∀ p, LinearIndependent ℝ ![(H p).1, (H p).2]) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, H (0, ρ) = R ρ) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, H (1, ρ) = turnFrame m a b ρ) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, IsFlatFrame (H (τ, 0)) ∧ H (τ, 1) = R 1 := by
  obtain ⟨Q, hQ, hQi, hQ₀, hQv⟩ := exists_square hc hi h₀ ⟨a, b, ha, hb, h₁⟩
  -- the three sides, run through as the first vectors of one path
  let α : ℝ → ℝ := fun ρ => max 0 (min 1 (min (3 * ρ) (3 - 3 * ρ)))
  let β : ℝ → ℝ := fun ρ => max 0 (min 1 (3 * ρ - 1))
  have hside : ∀ ρ ∈ Icc (0 : ℝ) 1, α ρ = 1 ∨ β ρ = 0 ∨ β ρ = 1 := fun ρ hρ => by
    rcases le_or_gt ρ (1 / 3) with h | h
    · exact Or.inr (Or.inl (max_eq_left ((min_le_right _ _).trans (by linarith))))
    rcases le_or_gt ρ (2 / 3) with h' | h'
    · left
      simp only [α]
      rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
    · right; right
      simp only [β]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let c : ℝ → ℝ := fun ρ => max 0 (min 1 ρ)
  have hcI : ∀ ρ, c ρ ∈ Icc (0 : ℝ) 1 := fun ρ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcid : ∀ ρ ∈ Icc (0 : ℝ) 1, c ρ = ρ := fun ρ hρ => by simp [c, hρ.1, hρ.2]
  let H₁ : ℝ × ℝ → Point × Point := fun p =>
    Q (c p.1 * α (c p.2), (1 - c p.1) * c p.2 + c p.1 * β (c p.2))
  have hH₁ : Continuous H₁ := by fun_prop
  have hH₁one : ∀ ρ, H₁ (1, ρ) = Q (α (c ρ), β (c ρ)) := fun ρ => by simp [H₁, c]
  choose bv hbv hv using fun ρ => hQv (α (c ρ)) (β (c ρ)) (hside _ (hcI ρ))
  let z : ℝ → ℂ := fun ρ => ⟨(H₁ (1, ρ)).1 0, (H₁ (1, ρ)).1 2⟩
  have hz : ∀ ρ, z ρ ≠ 0 := fun ρ h => by
    have h0 : (H₁ (1, ρ)).1 0 = 0 := congrArg Complex.re h
    have h2 : (H₁ (1, ρ)).1 2 = 0 := congrArg Complex.im h
    obtain ⟨s, hs⟩ : ∃ s : ℝ, (H₁ (1, ρ)).1 = s • (H₁ (1, ρ)).2 := by
      refine ⟨(H₁ (1, ρ)).1 1 / bv ρ, ?_⟩
      rw [hH₁one, hv ρ]
      rw [hH₁one] at h0 h2
      ext i; fin_cases i <;> simp [h0, h2, (hbv ρ).ne']
    have := LinearIndependent.pair_iff.1 (hQi _) 1 (-s)
      (show (1 : ℝ) • (H₁ (1, ρ)).1 + (-s) • (H₁ (1, ρ)).2 = 0 by simp [hs])
    exact one_ne_zero this.1
  have hH₁b : ∀ ρ, ρ = 0 ∨ ρ = 1 → ∀ τ, H₁ (τ, ρ) = R ρ := by
    rintro ρ (rfl | rfl) τ <;>
      (refine Eq.trans ?_ (hQ₀ _ (by simp)); simp [H₁, α, β, c] <;> norm_num)
  obtain ⟨a₀, b₀, ha₀, hb₀, hR₀⟩ := h₀
  have hzc : Continuous z := by
    have : z = fun ρ =>
        ((H₁ (1, ρ)).1 0 : ℂ) + ((H₁ (1, ρ)).1 2 : ℂ) * Complex.I := by
      funext ρ; simp [z, Complex.ext_iff]
    rw [this]
    fun_prop
  let γ : C(I, {w : ℂ // w ≠ 0}) :=
    ⟨fun ρ => ⟨z ρ, hz ρ⟩, (hzc.comp continuous_subtype_val).subtype_mk _⟩
  have hz0 : z 0 = a₀ := by simp [z, hH₁b 0 (Or.inl rfl), hR₀, Complex.ext_iff]
  have hz1 : z 1 = a := by simp [z, hH₁b 1 (Or.inr rfl), h₁, Complex.ext_iff]
  have hcov : IsCoveringMap fun w : ℂ => (⟨Complex.exp w, w.exp_ne_zero⟩ : {w : ℂ // w ≠ 0}) :=
    Complex.isCoveringMap_exp
  have hγ0 : γ 0 = (fun w : ℂ => (⟨Complex.exp w, w.exp_ne_zero⟩ : {w : ℂ // w ≠ 0}))
      (Real.log a₀ : ℂ) := Subtype.ext (by
    simp [γ, hz0, ← Complex.ofReal_exp, Real.exp_log ha₀])
  let L := hcov.liftPath γ (Real.log a₀ : ℂ) hγ0
  have hL : ∀ ρ : I, Complex.exp (L ρ) = z ρ := fun ρ =>
    congrArg Subtype.val (congrFun (hcov.liftPath_lifts γ _ hγ0) ρ)
  have hL0 : L 0 = Real.log a₀ := hcov.liftPath_zero γ _ hγ0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, L 1 = Real.log a + m * (2 * π * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [hL, Set.Icc.coe_one, hz1, ← Complex.ofReal_exp, Real.exp_log ha]
  let l : ℝ × ℝ → ℂ := fun p => (1 - c p.1 : ℝ) • L (projIcc 0 1 zero_le_one p.2) +
    (c p.1 : ℝ) • ((Real.log a : ℂ) + m * (2 * π * Complex.I) * c p.2)
  have hl : Continuous l := by fun_prop
  let H₂ : ℝ × ℝ → Point × Point := fun p =>
    (!₂[(Complex.exp (l p)).re, (1 - c p.1) * (H₁ (1, p.2)).1 1, (Complex.exp (l p)).im],
      !₂[0, (1 - c p.1) * (H₁ (1, p.2)).2 1 + c p.1 * b, 0])
  have hH₂ : Continuous H₂ := by fun_prop
  have hv1 : ∀ ρ, (H₁ (1, ρ)).2 1 = bv ρ := fun ρ => by rw [hH₁one, hv ρ]; simp
  have hpos : ∀ τ ρ, 0 < (1 - c τ) * (H₁ (1, ρ)).2 1 + c τ * b := fun τ ρ => by
    rw [hv1]
    rcases (hcI τ).2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hbv ρ))
        (mul_nonneg (hcI τ).1 hb.le)
    · rw [h]; linarith
  have hjoin : ∀ ρ ∈ Icc (0 : ℝ) 1, H₂ (0, ρ) = H₁ (1, ρ) := fun ρ hρ => by
    have he : Complex.exp (l (0, ρ)) = z ρ := by
      simp [l, c, projIcc_of_mem _ hρ, hL]
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [H₂, he, z, c]
    · rw [hH₁one, hv ρ]; simp [H₂, c, hv1]
  let H : ℝ × ℝ → Point × Point := fun p =>
    if p.1 ≤ 1 / 2 then H₁ (2 * p.1, c p.2) else H₂ (2 * p.1 - 1, c p.2)
  refine ⟨-m, H, ?_, fun p => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const
      fun p hp => ?_
    rw [hp]
    norm_num
    exact (hjoin _ (hcI _)).symm
  · simp only [H]
    split_ifs
    · exact hQi _
    · refine linearIndependent_pair_smul rfl (hpos _ _).ne' ?_
      by_contra h
      push Not at h
      exact Complex.exp_ne_zero (l (2 * p.1 - 1, c p.2))
        (Complex.ext (by simpa [H₂] using h.1) (by simpa [H₂] using h.2))
  · simp [H, H₁, c, hρ.1, hρ.2, hQ₀ ρ hρ]
  · have he : l (1, ρ) = Real.log a + (2 * π * m * ρ : ℝ) * Complex.I := by
      simp [l, c, hρ.1, hρ.2]; ring
    simp only [H, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num), hcid ρ hρ,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [H₂, he, turnFrame, Complex.exp_re, Complex.exp_im, Real.exp_log ha, c]
  · simp only [H]
    split_ifs
    · rw [hcid 0 (by simp), hH₁b 0 (Or.inl rfl)]
      exact ⟨a₀, b₀, ha₀, hb₀, hR₀⟩
    · rw [hcid 0 (by simp)]
      refine ⟨Real.exp (l (2 * τ - 1, 0)).re, _, Real.exp_pos _, hpos (2 * τ - 1) 0, ?_⟩
      have him : (l (2 * τ - 1, 0)).im = 0 := by simp [l, c, hL0, projIcc_left]
      refine Prod.ext ?_ rfl
      ext i; fin_cases i <;>
        simp [H₂, Complex.exp_re, Complex.exp_im, him, hH₁b 0 (Or.inl rfl), hR₀]
  · simp only [H]
    split_ifs
    · rw [hcid 1 (by simp), hH₁b 1 (Or.inr rfl)]
    · have him : l (2 * τ - 1, 1) = Real.log a + m * (2 * π * Complex.I) := by
        simp [l, c, hm, projIcc_right]; ring
      have he : Complex.exp (l (2 * τ - 1, 1)) = a := by
        rw [him, ← hm, hL, Set.Icc.coe_one, hz1]
      rw [hcid 1 (by simp)]
      refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
        (simp [H₂, he, hH₁b 1 (Or.inr rfl), h₁]; try ring)

end Canon.Skein.RibbonLevel

end
