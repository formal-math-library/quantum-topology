/-
Homeomorphisms of the solid torus whose meridian disc image is clear of the disc are trivial.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Homeomorphisms of the solid torus cut open to a cylinder

Let a homeomorphism of `S¹ × D` fix the boundary and carry the meridian disc at `1` to a disc
meeting it only in the rim.  Its lift to `ℝ × D` then keeps that disc in a strip narrower than a
period.  Squeezing the line onto the period about the strip, while the discs shrink to points at
the two ends, carries the lift to a homeomorphism of the cylinder over the period which fixes the
boundary and agrees with the lift on the disc.  By Alexander's trick it is isotopic to the identity,
and what is left fixes the disc, so is a homeomorphism of a cylinder too.

## Main results

* `SpineCalculus.exists_lift_vanishing_on_boundary`
* `SpineCalculus.isIsotopicToIdRel_of_meridian_clear`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval Real

namespace SpineCalculus

open Canon

/-- The closed unit disc. -/
private abbrev Disc : Set ℂ := closedBall (0 : ℂ) 1

/-- A continuous map of the closed solid torus to the circle that is one on the boundary is the
exponential of a real function vanishing on the boundary. -/
theorem exists_lift_vanishing_on_boundary (d : C(Circle × Disc, Circle))
    (hd : ∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → d x = 1) :
    ∃ L : C(Circle × Disc, ℝ), (∀ x, Circle.exp (L x) = d x) ∧
      ∀ x, ‖(x.2 : ℂ)‖ = 1 → L x = 0 := by
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace
    Circle.exp.continuous
  let D := closedBall (0 : ℂ) 1
  have h1 : (1 : ℂ) ∈ D := mem_closedBall_zero_iff.2 (by simp)
  let seg : C(I × (Circle × D), Circle × D) :=
    ⟨fun q => (q.2.1, ⟨(1 - (q.1 : ℝ)) • (1 : ℂ) + (q.1 : ℝ) • (q.2.2 : ℂ),
      (convex_closedBall _ _) h1 q.2.2.2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)⟩),
      by fun_prop⟩
  have hseg0 : ∀ x, seg (0, x) = (x.1, ⟨1, h1⟩) := fun x =>
    Prod.ext rfl (Subtype.ext (by simp [seg]))
  have hseg1 : ∀ x, seg (1, x) = x := fun x => Prod.ext rfl (Subtype.ext (by simp [seg]))
  let H := d.comp seg
  have H0 : ∀ x, H (0, x) = Circle.exp ((ContinuousMap.const _ (0 : ℝ) : C(Circle × D, ℝ)) x) :=
    fun x => by
    show d (seg (0, x)) = Circle.exp 0
    rw [hseg0, hd _ (by simp), Circle.exp_zero]
  let G := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const _ 0) H0
  have hG : ∀ q, Circle.exp (G q) = H q := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts
    H (ContinuousMap.const _ 0) H0)
  have hG0 : ∀ x, G (0, x) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero
    H (ContinuousMap.const _ 0) H0
  let L : C(Circle × D, ℝ) := G.comp ((ContinuousMap.const _ (1 : I)).prodMk (.id _))
  refine ⟨L, fun x => (hG (1, x)).trans (congrArg d (hseg1 x)), fun x hx => ?_⟩
  -- along the boundary the lift is constant, and it starts at zero
  let b : C(Circle × Circle, Circle × D) :=
    ⟨fun t => (t.1, ⟨t.2, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩), by fun_prop⟩
  have hb : ∀ t t', L (b t) = L (b t') := fun t t' =>
    Circle.isCoveringMap_exp.const_of_comp (g := fun t => L (b t)) (by fun_prop)
      (fun s s' => ((hG (1, b s)).trans (congrArg d (hseg1 _)) |>.trans
        (hd _ (Circle.norm_coe _))).trans
          (((hG (1, b s')).trans (congrArg d (hseg1 _))).trans (hd _ (Circle.norm_coe _))).symm)
      t t'
  let u : Circle := ⟨(x.2 : ℂ), mem_sphere_zero_iff_norm.2 hx⟩
  have hbu : b (x.1, u) = x := Prod.ext rfl (Subtype.ext rfl)
  rw [← hbu, hb _ (x.1, 1)]
  -- over the point one the homotopy stands still
  have hstill : ∀ s s' : I, G (s, b (x.1, 1)) = G (s', b (x.1, 1)) := fun s s' =>
    Circle.isCoveringMap_exp.const_of_comp (g := fun s => G (s, b (x.1, 1))) (by fun_prop)
      (fun r r' => by
        have : ∀ r : I, H (r, b (x.1, 1)) = d (b (x.1, 1)) := fun r => congrArg d
          (Prod.ext rfl (Subtype.ext (by simp [seg, b])))
        rw [hG, hG, this, this]) s s'
  exact (hstill 1 0).trans (hG0 _)

/-- **A homeomorphism of the cylinder over a period descends to one of the solid torus isotopic to
the identity relative to the boundary**, by Alexander's trick. -/
theorem exists_isotopic_of_cylinder (a : ℝ) (k : ℝ × ℂ ≃ₜ ℝ × ℂ)
    (hk : ∀ x ∉ Ioo a (a + 2 * π) ×ˢ ball (0 : ℂ) 1, k x = x) :
    ∃ g : Circle × Disc ≃ₜ Circle × Disc,
      IsIsotopicToIdRel {x : Circle × Disc | ‖(x.2 : ℂ)‖ = 1} g ∧
        ∀ t ∈ Icc a (a + 2 * π), ∀ u : Disc,
          (g (Circle.exp t, u)).1 = Circle.exp (k (t, (u : ℂ))).1 ∧
            ((g (Circle.exp t, u)).2 : ℂ) = (k (t, (u : ℂ))).2 := by
  classical
  have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
  set U : Set (ℝ × ℂ) := Ioo a (a + 2 * π) ×ˢ ball (0 : ℂ) 1
  set B : Set (ℝ × ℂ) := Icc a (a + 2 * π) ×ˢ closedBall (0 : ℂ) 1
  set x₀ : ℝ × ℂ := (a + π, 0)
  have hU : Convex ℝ U := (convex_Ioo _ _).prod (convex_ball _ _)
  have hUB : U ⊆ B := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hx₀ : x₀ ∈ U :=
    ⟨⟨by simp [x₀, Real.pi_pos], by simp only [x₀]; linarith [Real.pi_pos]⟩, mem_ball_self one_pos⟩
  -- the scaled map
  let K : (ℝ × ℂ → ℝ × ℂ) → ℝ → ℝ × ℂ → ℝ × ℂ := fun f r x =>
    x + r • (f (x₀ + r⁻¹ • (x - x₀)) - (x₀ + r⁻¹ • (x - x₀)))
  have hK : ∀ f r x, r ≠ 0 → K f r x = x₀ + r • (f (x₀ + r⁻¹ • (x - x₀)) - x₀) := by
    intro f r x hr
    simp only [K, smul_sub, smul_add, smul_inv_smul₀ hr]
    abel
  have hback : ∀ (r : ℝ) (x : ℝ × ℂ), r ≠ 0 → x₀ + r • ((x₀ + r⁻¹ • (x - x₀)) - x₀) = x :=
      fun r x hr => by
    simp [smul_inv_smul₀ hr]
  have hfixU : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x ∉ U, f x = x) →
      ∀ x ∈ U, f x ∈ U := fun f hf x hx => by
    by_contra h
    exact h (by rwa [f.injective (hf _ h)])
  have hKfix : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x ∉ U, f x = x) → ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∉ U,
      K f r x = x := fun f hf r hr x hx => by
    rcases eq_or_ne r 0 with rfl | h0
    · simp [K]
    have hy : x₀ + r⁻¹ • (x - x₀) ∉ U := fun hy => hx (hback r x h0 ▸
      hU.add_smul_sub_mem hx₀ hy hr)
    rw [hK _ _ _ h0, hf _ hy, hback r x h0]
  have hKB : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x ∉ U, f x = x) → ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ B,
      K f r x ∈ B := fun f hf r hr x hx => by
    rcases eq_or_ne r 0 with rfl | h0
    · simpa [K] using hx
    by_cases hy : x₀ + r⁻¹ • (x - x₀) ∈ U
    · exact hUB (by rw [hK _ _ _ h0]; exact hU.add_smul_sub_mem hx₀ (hfixU f hf _ hy) hr)
    · rwa [hK _ _ _ h0, hf _ hy, hback r x h0]
  have hKinv : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, ∀ r x, K f.symm r (K f r x) = x := fun f r x => by
    rcases eq_or_ne r 0 with rfl | h0
    · simp [K]
    rw [hK _ _ _ h0, hK _ _ _ h0]
    simp only [add_sub_cancel_left, inv_smul_smul₀ h0, add_sub_cancel]
    rw [f.symm_apply_apply, add_sub_cancel_left, smul_inv_smul₀ h0, add_sub_cancel]
  have hk' : ∀ x ∉ U, k.symm x = x := fun x hx => k.symm_apply_eq.2 (hk x hx).symm
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖k x - x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (((isCompact_Icc (a := a) (b := a + 2 * π)).prod
      (isCompact_closedBall (0 : ℂ) 1))).exists_bound_of_continuousOn
        (k.continuous.sub continuous_id).continuousOn
    refine ⟨max M 0, fun x => ?_⟩
    by_cases hx : x ∈ U
    · exact (hM x (hUB hx)).trans (le_max_left _ _)
    · simp [hk x hx]
  have hKc : Continuous fun q : ℝ × (ℝ × ℂ) => K k q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨r, x⟩ => ?_
    rcases eq_or_ne r 0 with rfl | h0
    · have hsmall : Tendsto (fun z : ℝ × (ℝ × ℂ) => z.1 •
          (k (x₀ + z.1⁻¹ • (z.2 - x₀)) - (x₀ + z.1⁻¹ • (z.2 - x₀)))) (𝓝 (0, x)) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun z : ℝ × (ℝ × ℂ) => ‖z.1‖ * M) (fun z => ?_)
          (Continuous.tendsto' (by fun_prop) _ _ (by simp))
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
      simpa [ContinuousAt, K] using (continuous_snd.tendsto ((0 : ℝ), x)).add hsmall
    · have hy : ContinuousAt (fun z : ℝ × (ℝ × ℂ) => x₀ + z.1⁻¹ • (z.2 - x₀)) (r, x) :=
        continuousAt_const.add ((continuousAt_fst.inv₀ h0).smul
          (continuousAt_snd.sub continuousAt_const))
      exact continuousAt_snd.add (continuousAt_fst.smul
        ((k.continuous.continuousAt.comp hy).sub hy))
  -- down on the solid torus
  let t₀ : Circle → ℝ := fun z => toIcoMod h2π a (Complex.arg (z : ℂ))
  have ht₀ : ∀ z, Circle.exp (t₀ z) = z := fun z => by
    rw [show t₀ z = Complex.arg (z : ℂ) - (toIcoDiv h2π a (Complex.arg (z : ℂ)) : ℤ) * (2 * π) by
      rw [← zsmul_eq_mul]; rfl]
    rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_arg]
  have ht₀B : ∀ z (u : Disc), (t₀ z, (u : ℂ)) ∈ B := fun z u =>
    ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico h2π a _), u.2⟩
  let down : ℝ × ℂ → Circle × Disc := fun x =>
    (Circle.exp x.1, if h : x.2 ∈ Disc then ⟨x.2, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩)
  have hdown : ∀ x ∈ B, ((down x).2 : ℂ) = x.2 := fun x hx =>
    congrArg Subtype.val (dif_pos hx.2)
  have hagree : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x ∉ U, f x = x) → ∀ r : I, ∀ x ∈ B,
      down (K f r x) = down (K f r (t₀ (down x).1, ((down x).2 : ℂ))) := by
    rintro f hf r ⟨t, u⟩ ⟨ht, hu⟩
    rw [hdown _ ⟨ht, hu⟩]
    show down (K f r (t, u)) = down (K f r (t₀ (Circle.exp t), u))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ht₀ (Circle.exp t))
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico h2π a (Complex.arg (Circle.exp t : ℂ))
    change a ≤ t₀ (Circle.exp t) at h1
    change t₀ (Circle.exp t) < a + 2 * π at h2
    obtain ⟨ht1, ht2⟩ := mem_Icc.1 ht
    have hm0 : (m : ℝ) < 1 := by
      by_contra h
      nlinarith
    have hm1 : (-2 : ℝ) < m := by
      by_contra h
      nlinarith
    have : m = 0 ∨ m = -1 := by
      have h0 : m < 1 := by exact_mod_cast hm0
      have h' : -2 < m := by exact_mod_cast hm1
      omega
    rcases this with rfl | rfl
    · rw [show t₀ (Circle.exp t) = t by simpa using hm]
    · have e1 : t₀ (Circle.exp t) = t - 2 * π := by rw [hm]; push_cast; ring
      have e2 : t = a + 2 * π := by linarith
      rw [hKfix f hf r r.2 _ fun h => by linarith [h.1.2, e2],
        hKfix f hf r r.2 _ fun h => by linarith [h.1.1, e1, e2]]
      refine Prod.ext ?_ rfl
      show Circle.exp t = Circle.exp (t₀ (Circle.exp t))
      rw [ht₀]
  let Φ : (ℝ × ℂ ≃ₜ ℝ × ℂ) → I → Circle × Disc → Circle × Disc := fun f r x =>
    down (K f r (t₀ x.1, (x.2 : ℂ)))
  have hinv : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x ∉ U, f x = x) → ∀ r, LeftInverse (Φ f.symm r) (Φ f r) :=
    fun f hf r x => by
    have hB := hKB f hf r r.2 _ (ht₀B x.1 x.2)
    have hf' : ∀ y ∉ U, f.symm y = y := fun y hy => f.symm_apply_eq.2 (hf y hy).symm
    show down (K f.symm r (t₀ (down _).1, ((down _).2 : ℂ))) = x
    rw [← hagree f.symm hf' r _ hB, hKinv]
    exact Prod.ext (ht₀ x.1) (Subtype.ext (hdown _ (ht₀B x.1 x.2)))
  let q : I × ↥B → I × (Circle × Disc) := fun p => (p.1, (Circle.exp p.2.1.1, ⟨p.2.1.2, p.2.2.2⟩))
  have : CompactSpace ↥B := isCompact_iff_compactSpace.1
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun p =>
    ⟨(p.1, ⟨(t₀ p.2.1, (p.2.2 : ℂ)), ht₀B _ _⟩), Prod.ext rfl (Prod.ext (ht₀ _) rfl)⟩)
    (continuous_fst.prodMk ((Circle.exp.continuous.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd))).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
  have hqd : ∀ p : I × ↥B, down p.2.1 = (q p).2 := fun p =>
    Prod.ext rfl (Subtype.ext (hdown _ p.2.2))
  have hΦc : Continuous fun p : I × (Circle × Disc) => Φ k p.1 p.2 := by
    rw [hq.continuous_iff]
    have hc : Continuous fun p : I × ↥B => K k (p.1 : ℝ) p.2.1 :=
      hKc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    refine ((Circle.exp.continuous.comp (continuous_fst.comp hc)).prodMk
      ((continuous_snd.comp hc).subtype_mk
        fun p => (hKB k hk p.1 p.1.2 _ p.2.2).2)).congr fun p => ?_
    show _ = Φ k p.1 (q p).2
    rw [show Φ k p.1 (q p).2 = down (K k p.1 (t₀ (q p).2.1, ((q p).2.2 : ℂ))) from rfl, ← hqd,
      ← hagree k hk p.1 _ p.2.2]
    exact Prod.ext rfl (Subtype.ext (hdown _ (hKB k hk p.1 p.1.2 _ p.2.2)).symm)
  have hbij : ∀ r, Bijective (Φ k r) := fun r =>
    bijective_iff_has_inverse.2 ⟨Φ k.symm r, hinv k hk r, fun x => by
      simpa using hinv k.symm hk' r x⟩
  let g : Circle × Disc ≃ₜ Circle × Disc :=
    (show Continuous (Equiv.ofBijective _ (hbij 1)) from
      hΦc.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  refine ⟨g, IsIsotopicToIdRel.of_bijective (Φ k) hΦc hbij (fun x => ?_) (fun _ => rfl)
    (fun r x hx => ?_), fun t ht u => ?_⟩
  · show down (K k ((0 : I) : ℝ) (t₀ x.1, (x.2 : ℂ))) = x
    simp only [Set.Icc.coe_zero, K, zero_smul, add_zero]
    exact Prod.ext (ht₀ x.1) (Subtype.ext (hdown _ (ht₀B x.1 x.2)))
  · show down (K k r (t₀ x.1, (x.2 : ℂ))) = x
    rw [hKfix k hk r r.2 _ fun h => (mem_ball_zero_iff.1 h.2).ne (mem_ofPred_eq ▸ hx :)]
    exact Prod.ext (ht₀ x.1) (Subtype.ext (hdown _ (ht₀B x.1 x.2)))
  · have hx : (t, (u : ℂ)) ∈ B := ⟨ht, u.2⟩
    have hg : g (Circle.exp t, u) = down (K k ((1 : I) : ℝ) (t, (u : ℂ))) := by
      rw [hagree k hk 1 _ hx, hdown _ hx]
      rfl
    have h1 : K k ((1 : I) : ℝ) (t, (u : ℂ)) = k (t, (u : ℂ)) := by simp [K]
    have hB : K k ((1 : I) : ℝ) (t, (u : ℂ)) ∈ B := hKB k hk _ (1 : I).2 _ hx
    refine ⟨?_, ?_⟩
    · rw [hg, h1]
    · rw [hg, hdown _ hB, h1]

/-- The line is squeezed onto a symmetric interval, keeping a smaller one pointwise. -/
theorem exists_squeeze_line {a W : ℝ} (ha : 0 ≤ a) (haW : a < W) :
    ∃ φ ψ : ℝ → ℝ, Continuous φ ∧ ContinuousOn ψ (Ioo (-W) W) ∧ (∀ x, φ x ∈ Ioo (-W) W) ∧
      (∀ x, ψ (φ x) = x) ∧ (∀ x ∈ Ioo (-W) W, φ (ψ x) = x) ∧ (∀ x, |x| ≤ a → φ x = x) ∧
      (∀ x, |x| ≤ a → ψ x = x) ∧ (∀ x, φ (-x) = -φ x) ∧ (∀ x, ψ (-x) = -ψ x) ∧
      (∀ ε > 0, ∃ R, ∀ y, R ≤ y → W - ε < φ y) ∧
      ∀ R, ∃ δ > 0, ∀ x ∈ Ioo (-W) W, W - δ < x → R < ψ x := by
  set b := W - a with hb
  have hb0 : 0 < b := sub_pos.2 haW
  let P : ℝ → ℝ := fun x => max (x - a) 0
  let core : ℝ → ℝ := fun x => max (-a) (min x a)
  let φ : ℝ → ℝ := fun x => core x + b * P x / (b + P x) - b * P (-x) / (b + P (-x))
  let ψ : ℝ → ℝ := fun x => core x + b * P x / (b - P x) - b * P (-x) / (b - P (-x))
  have hup : ∀ {x}, a ≤ x → core x = a ∧ P x = x - a ∧ P (-x) = 0 := fun {x} h => by
    refine ⟨?_, max_eq_left (sub_nonneg.2 h), max_eq_right (by linarith)⟩
    simp only [core, min_eq_right h]
    exact max_eq_right (by linarith)
  have hmid : ∀ {x}, |x| ≤ a → core x = x ∧ P x = 0 ∧ P (-x) = 0 := fun {x} h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    refine ⟨?_, max_eq_right (by linarith), max_eq_right (by linarith)⟩
    simp only [core, min_eq_left h2]
    exact max_eq_right h1
  have hcore : ∀ x, core (-x) = -core x := fun x => by
    simp only [core, max_def, min_def]
    split_ifs <;> linarith
  have hφn : ∀ x, φ (-x) = -φ x := fun x => by
    show core (-x) + b * P (-x) / (b + P (-x)) - b * P (- -x) / (b + P (- -x)) = -_
    rw [hcore, neg_neg]
    ring
  have hψn : ∀ x, ψ (-x) = -ψ x := fun x => by
    show core (-x) + b * P (-x) / (b - P (-x)) - b * P (- -x) / (b - P (- -x)) = -_
    rw [hcore, neg_neg]
    ring
  have hφmid : ∀ x, |x| ≤ a → φ x = x := fun x h => by
    obtain ⟨h1, h2, h3⟩ := hmid h
    simp [φ, h1, h2, h3]
  have hψmid : ∀ x, |x| ≤ a → ψ x = x := fun x h => by
    obtain ⟨h1, h2, h3⟩ := hmid h
    simp [ψ, h1, h2, h3]
  have hφup : ∀ x, a ≤ x → φ x = a + b * (x - a) / (b + (x - a)) := fun x h => by
    obtain ⟨h1, h2, h3⟩ := hup h
    simp [φ, h1, h2, h3]
  have hψup : ∀ x, a ≤ x → ψ x = a + b * (x - a) / (b - (x - a)) := fun x h => by
    obtain ⟨h1, h2, h3⟩ := hup h
    simp [ψ, h1, h2, h3]
  have hφupmem : ∀ x, a ≤ x → a ≤ φ x ∧ φ x < W := fun x h => by
    rw [hφup x h]
    have hd : 0 < b + (x - a) := by linarith
    refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg hb0.le (sub_nonneg.2 h)) hd.le), ?_⟩
    have : b * (x - a) / (b + (x - a)) < b := by
      rw [div_lt_iff₀ hd]
      nlinarith
    linarith
  have htri : ∀ x, a ≤ x ∨ a ≤ -x ∨ |x| ≤ a := fun x => by
    rcases le_or_gt a |x| with h | h
    · rcases le_total 0 x with h' | h'
      · exact .inl (by rwa [abs_of_nonneg h'] at h)
      · exact .inr (.inl (by rwa [abs_of_nonpos h'] at h))
    · exact .inr (.inr h.le)
  have hb' : b ≠ 0 := hb0.ne'
  have hψφup : ∀ x, a ≤ x → ψ (φ x) = x := fun x h => by
    have hd : b + (x - a) ≠ 0 := by linarith
    rw [hψup _ (hφupmem x h).1, hφup x h, add_sub_cancel_left,
      show b - b * (x - a) / (b + (x - a)) = b * b / (b + (x - a)) by field_simp; ring]
    field_simp
    ring
  have hφψup : ∀ x, a ≤ x → x < W → φ (ψ x) = x := fun x h h' => by
    have hd0 : 0 < b - (x - a) := by rw [hb]; linarith
    have hd := hd0.ne'
    have hle : a ≤ ψ x := by
      rw [hψup x h]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hb0.le (sub_nonneg.2 h)) hd0.le)
    rw [hφup _ hle, hψup x h, add_sub_cancel_left,
      show b + b * (x - a) / (b - (x - a)) = b * b / (b - (x - a)) by field_simp; ring]
    field_simp
    ring
  have hφc : Continuous φ := by
    have h0 : ∀ x, b + P x ≠ 0 := fun x =>
      (add_pos_of_pos_of_nonneg hb0 (le_max_right _ _)).ne'
    have hP : Continuous P := (continuous_id.sub continuous_const).max continuous_const
    exact ((continuous_const.max (continuous_id.min continuous_const)).add
      ((continuous_const.mul hP).div (continuous_const.add hP) h0)).sub
      ((continuous_const.mul (hP.comp continuous_neg)).div
        (continuous_const.add (hP.comp continuous_neg)) fun x => h0 (-x))
  refine ⟨φ, ψ, hφc, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, hφmid, hψmid, hφn, hψn,
    fun ε hε => ⟨a + b * b / ε, fun y hy => ?_⟩,
    fun R => ⟨b * b / (b + |R| + a + 1), by positivity, fun x hx hxδ => ?_⟩⟩
  · have hP : Continuous P := (continuous_id.sub continuous_const).max continuous_const
    have h0 : ∀ x ∈ Ioo (-W) W, b - P x ≠ 0 ∧ b - P (-x) ≠ 0 := fun x hx => by
      simp only [P, hb]
      constructor <;> refine (sub_pos.2 (max_lt ?_ (sub_pos.2 haW))).ne' <;> linarith [hx.1, hx.2]
    exact ((continuous_const.max (continuous_id.min continuous_const)).continuousOn.add
      ((continuous_const.mul hP).continuousOn.div (continuous_const.sub hP).continuousOn
        fun x hx => (h0 x hx).1)).sub
      ((continuous_const.mul (hP.comp continuous_neg)).continuousOn.div
        (continuous_const.sub (hP.comp continuous_neg)).continuousOn fun x hx => (h0 x hx).2)
  · rcases htri x with h | h | h
    · exact ⟨by linarith [(hφupmem x h).1], (hφupmem x h).2⟩
    · obtain ⟨h1, h2⟩ := hφupmem _ h
      rw [hφn] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · rw [hφmid x h]
      obtain ⟨h1, h2⟩ := abs_le.1 h
      exact ⟨by linarith, by linarith⟩
  · rcases htri x with h | h | h
    · exact hψφup x h
    · have := hψφup _ h
      rw [hφn, hψn] at this
      linarith
    · rw [hφmid x h, hψmid x h]
  · rcases htri x with h | h | h
    · exact hφψup x h hx.2
    · have := hφψup _ h (by linarith [hx.1])
      rw [hψn, hφn] at this
      linarith
    · rw [hψmid x h, hφmid x h]
  · have hbe : 0 ≤ b * b / ε := by positivity
    have hd : 0 < b + (y - a) := by linarith
    rw [hφup y (by linarith)]
    have : b * b / (b + (y - a)) < ε := by
      rw [div_lt_iff₀ hd]
      have := mul_le_mul_of_nonneg_left (show b * b / ε ≤ y - a by linarith) hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at this
      nlinarith
    have e : b * (y - a) / (b + (y - a)) = b - b * b / (b + (y - a)) := by field_simp; ring
    rw [e, hb]
    linarith
  · have hδ : b * b / (b + |R| + a + 1) < b := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg R]
    have hxa : a ≤ x := by linarith
    have hd : 0 < b - (x - a) := by rw [hb]; linarith [hx.2]
    have hd' : b - (x - a) < b * b / (b + |R| + a + 1) := by rw [hb] at *; linarith
    rw [lt_div_iff₀ (by positivity)] at hd'
    rw [hψup x hxa]
    have : |R| < b * (x - a) / (b - (x - a)) := by
      rw [lt_div_iff₀ hd]
      nlinarith
    linarith [le_abs_self R]

variable {G : ℝ × ℂ ≃ₜ ℝ × ℂ}

/-- **The spindle.**  A homeomorphism of `ℝ × ℂ` which is the identity off the cylinder and moves
the height boundedly is squeezed to one supported in a bounded cylinder, agreeing with it on the
discs which it keeps within a given band. -/
theorem exists_spindle (hout : ∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → G x = x) {N : ℝ}
    (hN : ∀ x : ℝ × ℂ, |(G x).1 - x.1| ≤ N) (c : ℝ) {a W : ℝ} (ha : 0 ≤ a) (haW : a < W) :
    ∃ k : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x ∉ Ioo (c - W) (c + W) ×ˢ ball (0 : ℂ) 1, k x = x) ∧
      ∀ x : ℝ × ℂ, |x.1 - c| ≤ a → ‖x.2‖ ≤ 1 → |(G x).1 - c| ≤ a → k x = G x := by
  classical
  obtain ⟨φ, ψ, hφc, hψc, hφm, hψφ, hφψ, hφa, hψa, hφn, hψn, hφend, hψend⟩ :=
    exists_squeeze_line ha haW
  set b := W - a
  have hb : 0 < b := sub_pos.2 haW
  let rad : ℝ → ℝ := fun t => min 1 ((W - |t - c|) / b)
  have hrad : Continuous rad :=
    continuous_const.min ((continuous_const.sub (continuous_id.sub continuous_const).abs).div_const
      b)
  have hpos : ∀ {t}, |t - c| < W → 0 < rad t := fun h => lt_min one_pos (by
    rw [lt_div_iff₀ hb]; linarith)
  have hone : ∀ {t}, |t - c| ≤ a → rad t = 1 := fun h => min_eq_left (by
    rw [one_le_div hb]; linarith)
  let Kf : ℝ × ℂ → ℝ × ℂ := fun x => (c + φ (x.1 - c), rad (c + φ (x.1 - c)) • x.2)
  let Ki : ℝ × ℂ → ℝ × ℂ := fun x => (c + ψ (x.1 - c), (rad x.1)⁻¹ • x.2)
  have hstrip : ∀ x, |(Kf x).1 - c| < W := fun x => by simpa [Kf] using abs_lt.2 (hφm (x.1 - c))
  have hKiKf : ∀ x, Ki (Kf x) = x := fun x => by
    have h0 := (hpos (hstrip x)).ne'
    simp only [Kf, Ki] at h0 ⊢
    rw [add_sub_cancel_left, hψφ, inv_smul_smul₀ h0, add_sub_cancel]
  have hKfKi : ∀ x : ℝ × ℂ, |x.1 - c| < W → Kf (Ki x) = x := fun x hx => by
    simp only [Kf, Ki]
    rw [add_sub_cancel_left, hφψ _ (abs_lt.1 hx), add_sub_cancel, smul_inv_smul₀ (hpos hx).ne']
  have hKin : ∀ x : ℝ × ℂ, |x.1 - c| < W → ‖(Ki x).2‖ = ‖x.2‖ / rad x.1 := fun x hx => by
    simp only [Ki]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos hx).le, inv_mul_eq_div]
  let Ω : Set (ℝ × ℂ) := {x | |x.1 - c| < W ∧ ‖x.2‖ ≤ rad x.1}
  have hKfΩ : ∀ x : ℝ × ℂ, ‖x.2‖ ≤ 1 → Kf x ∈ Ω := fun x hx => ⟨hstrip x, by
    simp only [Kf]
    rw [norm_smul, Real.norm_of_nonneg (hpos (hstrip x)).le]
    exact mul_le_of_le_one_right (hpos (hstrip x)).le hx⟩
  let k : (ℝ × ℂ ≃ₜ ℝ × ℂ) → ℝ × ℂ → ℝ × ℂ := fun G x => if x ∈ Ω then Kf (G (Ki x)) else x
  have hGin : ∀ G : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → G x = x) → ∀ x : ℝ × ℂ,
      ‖x.2‖ ≤ 1 → ‖(G x).2‖ ≤ 1 := fun G hG x hx => by
    by_contra h
    exact h (by rwa [G.injective (hG _ (not_le.1 h).le)])
  have hinv : ∀ G : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → G x = x) →
      LeftInverse (k G.symm) (k G) := fun G hG x => by
    by_cases hx : x ∈ Ω
    · have h1 : ‖(Ki x).2‖ ≤ 1 := by
        rw [hKin x hx.1, div_le_one (hpos hx.1)]
        exact hx.2
      simp only [k, if_pos hx, if_pos (hKfΩ _ (hGin G hG _ h1)), hKiKf, G.symm_apply_apply,
        hKfKi x hx.1]
    · simp only [k, if_neg hx]
  have hcont : ∀ (G : ℝ × ℂ ≃ₜ ℝ × ℂ), (∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → G x = x) →
      (∀ x : ℝ × ℂ, |(G x).1 - x.1| ≤ N) → Continuous (k G) := fun G hG hN => by
    have hs : IsOpen {x : ℝ × ℂ | |x.1 - c| < W} :=
      isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
    have hrn : Continuous fun x : ℝ × ℂ => rad x.1 := hrad.comp continuous_fst
    have hon : ContinuousOn (k G) {x : ℝ × ℂ | |x.1 - c| < W} := by
      have hf : ContinuousOn (fun x => Kf (G (Ki x))) {x : ℝ × ℂ | |x.1 - c| < W} := by
        refine Continuous.comp_continuousOn (g := fun y => Kf (G y)) ?_ ?_
        · have hφ' : Continuous fun y : ℝ × ℂ => c + φ ((G y).1 - c) := continuous_const.add
            (hφc.comp ((continuous_fst.comp G.continuous).sub continuous_const))
          exact hφ'.prodMk ((hrad.comp hφ').smul (continuous_snd.comp G.continuous))
        · exact (continuousOn_const.add (hψc.comp (continuous_fst.sub continuous_const).continuousOn
            fun x hx => abs_lt.1 hx)).prodMk ((hrn.continuousOn.inv₀ fun x hx =>
              (hpos hx).ne').smul continuousOn_snd)
      refine (ContinuousOn.if (p := fun x : ℝ × ℂ => ‖x.2‖ ≤ rad x.1) ?_
        (hf.mono inter_subset_left) continuousOn_id).congr fun x hx => ?_
      · rintro x ⟨hx, hxf⟩
        have he : ‖x.2‖ = rad x.1 :=
          frontier_le_subset_eq continuous_snd.norm hrn hxf
        rw [hG (Ki x) (le_of_eq (by rw [hKin x hx, he, div_self (hpos hx).ne'])), hKfKi x hx]
        rfl
      · simp only [k, Ω, mem_ofPred_eq, show |x.1 - c| < W from hx, true_and]
        rfl
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : |x.1 - c| < W
    · exact hon.continuousAt (hs.mem_nhds hx)
    have hkx : k G x = x := if_neg fun h => hx h.1
    have hx' : W ≤ |x.1 - c| := not_lt.1 hx
    by_cases hx2 : x.2 = 0
    swap
    · refine (continuousAt_id (x := x)).congr (eventually_of_mem
        ((isOpen_lt hrn continuous_snd.norm).mem_nhds (show rad x.1 < ‖x.2‖ from ?_))
        fun y hy => (if_neg fun h => not_le.2 hy h.2).symm)
      refine lt_of_le_of_lt ((min_le_right _ _).trans ?_) (norm_pos_iff.2 hx2)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
    rw [ContinuousAt, hkx, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ := hφend (min (ε / 2) (b * ε)) (lt_min (half_pos hε) (mul_pos hb hε))
    obtain ⟨δ, hδ, hδR⟩ := hψend (R + N)
    have hnear : ∀ᶠ y in 𝓝 x, dist y x < min (ε / 2) (min δ (W / 2)) :=
      Metric.eventually_nhds_iff.2
        ⟨_, lt_min (half_pos hε) (lt_min hδ (by linarith)), fun y hy => hy⟩
    filter_upwards [hnear] with y hy
    by_cases hyΩ : y ∈ Ω
    swap
    · rw [show k G y = y from if_neg hyΩ]
      exact hy.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
    obtain ⟨hy1, -⟩ := max_lt_iff.1 (Prod.dist_eq (x := y) (y := x) ▸ hy)
    rw [Real.dist_eq, lt_min_iff, lt_min_iff, abs_lt, abs_lt, abs_lt] at hy1
    obtain ⟨⟨he1, he1'⟩, ⟨hd1, hd1'⟩, hw1, hw1'⟩ := hy1
    obtain ⟨hyl, hyr⟩ := abs_lt.1 hyΩ.1
    set v := G (Ki y)
    rw [show k G y = Kf v from if_pos hyΩ]
    obtain ⟨hv, hv'⟩ := abs_le.1
      (show |v.1 - (c + ψ (y.1 - c))| ≤ N from hN (Ki y))
    have h1 : ‖(Ki y).2‖ ≤ 1 := by
      rw [hKin y hyΩ.1, div_le_one (hpos hyΩ.1)]
      exact hyΩ.2
    have key : |(Kf v).1 - x.1| < ε ∧ W - b * ε < |(Kf v).1 - c| := by
      rcases le_abs.1 hx' with h | h
      · have := hδR (y.1 - c) ⟨hyl, hyr⟩ (by linarith)
        have hf := hR (v.1 - c) (by linarith)
        have hf' := (hφm (v.1 - c)).2
        have h1 := min_le_left (ε / 2) (b * ε)
        have h2 := min_le_right (ε / 2) (b * ε)
        simp only [Kf, add_sub_cancel_left]
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩,
          lt_abs.2 (.inl (by linarith))⟩
      · have := hδR (-(y.1 - c)) ⟨by linarith, by linarith⟩ (by linarith)
        rw [hψn] at this
        have hf := hR (-(v.1 - c)) (by linarith)
        have hf' := (hφm (v.1 - c)).1
        rw [hφn] at hf
        have h1 := min_le_left (ε / 2) (b * ε)
        have h2 := min_le_right (ε / 2) (b * ε)
        simp only [Kf, add_sub_cancel_left]
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (.inr (by linarith))⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, hx2, dist_zero_right]
    refine ⟨key.1, (hKfΩ _ (hGin G hG _ h1)).2.trans_lt ((min_le_right _ _).trans_lt ?_)⟩
    rw [div_lt_iff₀ hb]
    linarith [key.2]
  refine ⟨{ toFun := k G, invFun := k G.symm, left_inv := hinv G hout
            right_inv := fun x => ?_
            continuous_toFun := hcont G hout hN
            continuous_invFun := hcont G.symm (fun x hx => G.symm_apply_eq.2 (hout x hx).symm)
              fun x => ?_ }, fun x hx => ?_, fun x hx hx2 hGx => ?_⟩
  · simpa using hinv G.symm (fun y hy => G.symm_apply_eq.2 (hout y hy).symm) x
  · have := hN (G.symm x)
    rwa [G.apply_symm_apply, abs_sub_comm] at this
  · show k G x = x
    by_cases hxΩ : x ∈ Ω
    swap
    · exact if_neg hxΩ
    obtain ⟨h1, h2⟩ := abs_lt.1 hxΩ.1
    have hx1 : 1 ≤ ‖x.2‖ := not_lt.1 fun h => hx ⟨⟨by linarith, by linarith⟩,
      mem_ball_zero_iff.2 h⟩
    have he : ‖x.2‖ = rad x.1 := le_antisymm hxΩ.2 ((min_le_left _ _).trans hx1)
    simp only [k, if_pos hxΩ]
    rw [hout _ (le_of_eq (by rw [hKin x hxΩ.1, he, div_self (hpos hxΩ.1).ne'])), hKfKi x hxΩ.1]
  · show k G x = G x
    have hxΩ : x ∈ Ω := ⟨hx.trans_lt haW, hx2.trans (hone hx).ge⟩
    have hKi : Ki x = x := by simp [Ki, hone hx, hψa _ hx]
    simp only [k, if_pos hxΩ, hKi, Kf]
    rw [hφa _ hGx, add_sub_cancel, hone hGx, one_smul]

/-- A homeomorphism of the solid torus fixing the boundary lifts to a homeomorphism of space over
the line that moves the height boundedly. -/
theorem exists_lift_homeomorph (g : Circle × Disc ≃ₜ Circle × Disc)
    (hg : ∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → g x = x) :
    ∃ (L : C(Circle × Disc, ℝ)) (G : ℝ × ℂ ≃ₜ ℝ × ℂ) (N : ℝ),
      (∀ x, Circle.exp (L x) = (g x).1 * x.1⁻¹) ∧ (∀ x, ‖(x.2 : ℂ)‖ = 1 → L x = 0) ∧
      (∀ s (u : Disc), G (s, (u : ℂ)) = (s + L (Circle.exp s, u), ((g (Circle.exp s, u)).2 : ℂ))) ∧
      (∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → G x = x) ∧ ∀ x : ℝ × ℂ, |(G x).1 - x.1| ≤ N := by
  classical
  have hg' : ∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → g.symm x = x :=
    fun x hx => g.symm_apply_eq.2 (hg x hx).symm
  obtain ⟨L, hL, hL0⟩ := exists_lift_vanishing_on_boundary
    ⟨fun x => (g x).1 * x.1⁻¹, by fun_prop⟩ fun x hx => by simp [hg x hx]
  obtain ⟨L', hL', hL0'⟩ := exists_lift_vanishing_on_boundary
    ⟨fun x => (g.symm x).1 * x.1⁻¹, by fun_prop⟩ fun x hx => by simp [hg' x hx]
  have : CompactSpace (Circle × Disc) := inferInstance
  obtain ⟨N, hN⟩ := (isCompact_univ (X := Circle × Disc)).exists_bound_of_continuousOn
    L.continuous.continuousOn
  let up : C(Circle × Disc, ℝ) → (Circle × Disc → Circle × Disc) → ℝ × ℂ → ℝ × ℂ := fun L f x =>
    if h : x.2 ∈ Disc then
      (x.1 + L (Circle.exp x.1, ⟨x.2, h⟩), ((f (Circle.exp x.1, ⟨x.2, h⟩)).2 : ℂ))
    else x
  have hup : ∀ L f s (u : Disc), up L f (s, (u : ℂ)) =
      (s + L (Circle.exp s, u), ((f (Circle.exp s, u)).2 : ℂ)) := fun L f s u => dif_pos u.2
  have hout : ∀ L f, (∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → L x = 0 ∧ f x = x) →
      ∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → up L f x = x := fun L f h x hx => by
    by_cases hu : x.2 ∈ Disc
    · obtain ⟨h1, h2⟩ := h (Circle.exp x.1, ⟨x.2, hu⟩)
        (le_antisymm (mem_closedBall_zero_iff.1 hu) hx)
      simp only [up, dif_pos hu, h1, h2, add_zero]
    · exact dif_neg hu
  have hcont : ∀ L f, (∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → L x = 0 ∧ f x = x) →
      Continuous f → Continuous (up L f) := fun L f h hf => by
    rw [← continuousOn_univ, show (univ : Set (ℝ × ℂ)) = univ ×ˢ Disc ∪ {x | 1 ≤ ‖x.2‖} from
      (eq_univ_of_forall fun x : ℝ × ℂ => (le_total ‖x.2‖ 1).imp
        (fun hx => ⟨mem_univ _, mem_closedBall_zero_iff.2 hx⟩) id).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr (hout L f h))
      (isClosed_univ.prod isClosed_closedBall) (isClosed_le continuous_const continuous_snd.norm)
    rw [continuousOn_iff_continuous_domRestrict]
    have hp : Continuous fun x : (univ ×ˢ Disc : Set (ℝ × ℂ)) =>
        ((Circle.exp x.1.1, ⟨x.1.2, x.2.2⟩) : Circle × Disc) :=
      (Circle.exp.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (((continuous_fst.comp continuous_subtype_val).add (L.continuous.comp hp)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (hf.comp hp)))).congr fun x =>
        (hup L f x.1.1 ⟨x.1.2, x.2.2⟩).symm
  have hexp : ∀ (L : C(Circle × Disc, ℝ)) (f : Circle × Disc → Circle × Disc),
      (∀ x, Circle.exp (L x) = (f x).1 * x.1⁻¹) → ∀ s u,
        Circle.exp (s + L (Circle.exp s, u)) = (f (Circle.exp s, u)).1 := fun L f h s u => by
    rw [Circle.exp_add, h, mul_comm, inv_mul_cancel_right]
  have : PreconnectedSpace Disc :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hinv : ∀ (f : Circle × Disc ≃ₜ Circle × Disc) (L L' : C(Circle × Disc, ℝ)),
      (∀ x, Circle.exp (L x) = (f x).1 * x.1⁻¹) →
      (∀ x, Circle.exp (L' x) = (f.symm x).1 * x.1⁻¹) →
      (∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → L x = 0 ∧ f x = x) →
      (∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → L' x = 0 ∧ f.symm x = x) →
      LeftInverse (up L' f.symm) (up L f) := fun f L L' hL hL' h h' x => by
    by_cases hu : x.2 ∈ Disc
    swap
    · have hx : 1 ≤ ‖x.2‖ := (not_le.1 fun h => hu (mem_closedBall_zero_iff.2 h)).le
      rw [hout L f h x hx, hout L' f.symm h' x hx]
    obtain ⟨s, u⟩ := x
    lift u to Disc using hu
    have hd : ∀ p : ℝ × Disc, L (Circle.exp p.1, p.2) + L' (f (Circle.exp p.1, p.2)) = 0 := by
      have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
      intro p
      have hc := Circle.isCoveringMap_exp.const_of_comp
        (g := fun p : ℝ × Disc => L (Circle.exp p.1, p.2) + L' (f (Circle.exp p.1, p.2)))
        (by fun_prop) (fun p q => by
          simp only [Circle.exp_add, hL, hL', f.symm_apply_apply]
          simp [mul_comm, mul_left_comm]) p (0, ⟨1, mem_closedBall_zero_iff.2 h1.le⟩)
      refine hc.trans ?_
      rw [(h _ h1).1, (h _ h1).2, (h' _ h1).1, add_zero]
    rw [hup, show ((f (Circle.exp s, u)).2 : ℂ) = (((f (Circle.exp s, u)).2 : Disc) : ℂ) from rfl,
      hup, hexp L f hL, show ((f (Circle.exp s, u)).1, (f (Circle.exp s, u)).2) =
        f (Circle.exp s, u) from rfl, f.symm_apply_apply, add_assoc, hd (s, u), add_zero]
  have hb : ∀ x, ‖(x.2 : ℂ)‖ = 1 → L x = 0 ∧ g x = x := fun x hx => ⟨hL0 x hx, hg x hx⟩
  have hb' : ∀ x, ‖(x.2 : ℂ)‖ = 1 → L' x = 0 ∧ g.symm x = x :=
    fun x hx => ⟨hL0' x hx, hg' x hx⟩
  refine ⟨L, { toFun := up L g
               invFun := up L' g.symm
               left_inv := hinv g L L' hL hL' hb hb'
               right_inv := hinv g.symm L' L hL' (by simpa using hL) hb' (by simpa using hb)
               continuous_toFun := hcont L g hb g.continuous
               continuous_invFun := hcont L' g.symm hb' g.symm.continuous },
    N, hL, hL0, hup L g, hout L g hb, fun x => ?_⟩
  show |(up L g x).1 - x.1| ≤ N
  by_cases hu : x.2 ∈ Disc
  · simp only [up, dif_pos hu, add_sub_cancel_left]
    simpa using hN _ (mem_univ (Circle.exp x.1, ⟨x.2, hu⟩))
  · rw [show up L g x = x from dif_neg hu, sub_self, abs_zero]
    exact (norm_nonneg _).trans (hN _ (mem_univ (1, ⟨0, mem_closedBall_self zero_le_one⟩)))

/-- A homeomorphism of the solid torus fixing the boundary and a meridian disc is isotopic to the
identity relative to the boundary. -/
theorem isIsotopicToIdRel_of_meridian_fixed (g : Circle × Disc ≃ₜ Circle × Disc)
    (hg : ∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → g x = x) (h1 : ∀ u : Disc, g (1, u) = (1, u)) :
    IsIsotopicToIdRel {x : Circle × Disc | ‖(x.2 : ℂ)‖ = 1} g := by
  classical
  obtain ⟨L, G, -, hL, hL0, hG, hGout, -⟩ := exists_lift_homeomorph g hg
  have : PreconnectedSpace Disc :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  let p₁ : Disc := ⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩
  have hL1 : ∀ u : Disc, L (1, u) = 0 := fun u =>
    (Circle.isCoveringMap_exp.const_of_comp (g := fun u : Disc => L (1, u)) (by fun_prop)
      (fun v w => by simp [hL, h1]) u p₁).trans (hL0 _ norm_one)
  have hlid : ∀ (m : ℤ) (v : ℂ), G (m * (2 * π), v) = (m * (2 * π), v) := fun m v => by
    rcases le_total 1 ‖v‖ with hv | hv
    · exact hGout _ hv
    lift v to Disc using mem_closedBall_zero_iff.2 hv
    rw [hG, Circle.exp_int_mul_two_pi, hL1, h1, add_zero]
  set Z : Set (ℝ × ℂ) := Icc 0 (2 * π) ×ˢ univ
  have hlid' : ∀ v, G (0, v) = (0, v) ∧ G (2 * π, v) = (2 * π, v) :=
    fun v => ⟨by simpa using hlid 0 v, by simpa using hlid 1 v⟩
  have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
  -- the lift keeps the slab
  have hkeep : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → f x = x) →
      (∀ v, f (0, v) = (0, v) ∧ f (2 * π, v) = (2 * π, v)) → ∀ x ∈ Z, f x ∈ Z := by
    rintro f hf hl x ⟨⟨hx1, hx2⟩, -⟩
    rcases hx1.eq_or_lt with h | h
    · rw [show x = (0, x.2) from Prod.ext h.symm rfl, (hl _).1]
      exact ⟨⟨le_rfl, h2π.le⟩, mem_univ _⟩
    rcases hx2.eq_or_lt with h' | h'
    · rw [show x = (2 * π, x.2) from Prod.ext h' rfl, (hl _).2]
      exact ⟨⟨h2π.le, le_rfl⟩, mem_univ _⟩
    have hP : IsPreconnected ((fun y => (f y).1) '' (Ioo 0 (2 * π) ×ˢ (univ : Set ℂ))) :=
      (isPreconnected_Ioo.prod isPreconnected_univ).image _
        (continuous_fst.comp f.continuous).continuousOn
    have hπ : π ∈ (fun y => (f y).1) '' (Ioo 0 (2 * π) ×ˢ (univ : Set ℂ)) :=
      ⟨(π, 1), ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, mem_univ _⟩,
        congrArg Prod.fst (hf (π, 1) norm_one.ge)⟩
    have hmem : (f x).1 ∈ (fun y => (f y).1) '' (Ioo 0 (2 * π) ×ˢ (univ : Set ℂ)) :=
      ⟨x, ⟨⟨h, h'⟩, mem_univ _⟩, rfl⟩
    have hne : ∀ t, (∀ v, f (t, v) = (t, v)) → t ∉ Ioo 0 (2 * π) →
        t ∉ (fun y => (f y).1) '' (Ioo 0 (2 * π) ×ˢ (univ : Set ℂ)) := by
      rintro t ht ht' ⟨y, hy, e⟩
      rw [← f.injective ((ht (f y).2).trans (Prod.ext e.symm rfl))] at hy
      exact ht' hy.1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · by_contra h0
      exact hne 0 (fun v => (hl v).1) (fun h => h.1.false)
        (hP.Icc_subset hmem hπ ⟨(not_le.1 h0).le, Real.pi_pos.le⟩)
    · by_contra h0
      exact hne (2 * π) (fun v => (hl v).2) (fun h => h.2.false)
        (hP.Icc_subset hπ hmem ⟨by linarith [Real.pi_pos], (not_le.1 h0).le⟩)
  have hGout' : ∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → G.symm x = x :=
    fun x hx => G.symm_apply_eq.2 (hGout x hx).symm
  have hlid'' : ∀ v, G.symm (0, v) = (0, v) ∧ G.symm (2 * π, v) = (2 * π, v) := fun v =>
    ⟨G.symm_apply_eq.2 (hlid' v).1.symm, G.symm_apply_eq.2 (hlid' v).2.symm⟩
  let k : (ℝ × ℂ ≃ₜ ℝ × ℂ) → ℝ × ℂ → ℝ × ℂ := fun f x => if x ∈ Z then f x else x
  have hkc : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ v, f (0, v) = (0, v) ∧ f (2 * π, v) = (2 * π, v)) →
      Continuous (k f) := fun f hl => by
    refine Continuous.if (fun x hx => ?_) f.continuous continuous_id
    rw [show {y : ℝ × ℂ | y ∈ Z} = Z from rfl, frontier_prod_univ_eq, frontier_Icc h2π.le] at hx
    rcases hx.1 with h | h
    · rw [show x = (0, x.2) from Prod.ext h rfl, (hl _).1]
    · rw [show x = (2 * π, x.2) from Prod.ext h rfl, (hl _).2]
  have hkinv : ∀ f : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x : ℝ × ℂ, 1 ≤ ‖x.2‖ → f x = x) →
      (∀ v, f (0, v) = (0, v) ∧ f (2 * π, v) = (2 * π, v)) → LeftInverse (k f.symm) (k f) :=
    fun f hf hl x => by
    by_cases hx : x ∈ Z
    · simp only [k, if_pos hx, if_pos (hkeep f hf hl x hx), f.symm_apply_apply]
    · simp only [k, if_neg hx]
  let kh : ℝ × ℂ ≃ₜ ℝ × ℂ :=
    { toFun := k G
      invFun := k G.symm
      left_inv := hkinv G hGout hlid'
      right_inv := fun x => by simpa using hkinv G.symm hGout' hlid'' x
      continuous_toFun := hkc G hlid'
      continuous_invFun := hkc G.symm hlid'' }
  obtain ⟨g', hg', hgk⟩ := exists_isotopic_of_cylinder 0 kh fun x hx => by
    show k G x = x
    by_cases hxZ : x ∈ Z
    swap
    · exact if_neg hxZ
    simp only [k, if_pos hxZ]
    by_cases hv : 1 ≤ ‖x.2‖
    · exact hGout x hv
    obtain ⟨⟨h0, h1⟩, -⟩ := hxZ
    rcases h0.eq_or_lt with h | h
    · rw [show x = (0, x.2) from Prod.ext h.symm rfl, (hlid' _).1]
    rcases h1.eq_or_lt with h' | h'
    · rw [show x = (2 * π, x.2) from Prod.ext h' rfl, (hlid' _).2]
    exact absurd ⟨⟨h, by simpa using h'⟩, mem_ball_zero_iff.2 (not_le.1 hv)⟩ hx
  suffices g = g' from this ▸ hg'
  refine Homeomorph.ext fun ⟨z, u⟩ => ?_
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) (0 + 2 * π), Circle.exp t = z :=
    ⟨toIcoMod h2π 0 (Complex.arg (z : ℂ)), Ico_subset_Icc_self (toIcoMod_mem_Ico h2π 0 _), by
      rw [show toIcoMod h2π 0 (Complex.arg (z : ℂ)) = Complex.arg (z : ℂ) -
        (toIcoDiv h2π 0 (Complex.arg (z : ℂ)) : ℤ) * (2 * π) by rw [← zsmul_eq_mul]; rfl,
        Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_arg]⟩
  obtain ⟨e1, e2⟩ := hgk t ht u
  have hk : kh (t, (u : ℂ)) = G (t, (u : ℂ)) := if_pos ⟨by simpa using ht, mem_univ _⟩
  rw [hk, hG] at e1 e2
  refine Prod.ext ?_ (Subtype.ext e2.symm)
  rw [e1, Circle.exp_add, hL, mul_comm, inv_mul_cancel_right]

/-- **A homeomorphism of the solid torus fixing the boundary that carries the meridian disc at one
off this disc inside is isotopic to the identity relative to the boundary.** -/
theorem isIsotopicToIdRel_of_meridian_clear (g : Circle × Disc ≃ₜ Circle × Disc)
    (hg : ∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → g x = x)
    (hclear : ∀ u : Disc, ‖(u : ℂ)‖ < 1 → (g (1, u)).1 ≠ 1) :
    IsIsotopicToIdRel {x : Circle × Disc | ‖(x.2 : ℂ)‖ = 1} g := by
  obtain ⟨L, G, N, hL, hL0, hG, hGout, hN⟩ := exists_lift_homeomorph g hg
  -- the lift of the disc stays in a band narrower than a period
  set P : ℂ → ℝ := fun v => (G (0, v)).1 with hP
  have hPv : ∀ u : Disc, P u = L (1, u) := fun u => by simp [hP, hG]
  have hPne : ∀ v ∈ ball (0 : ℂ) 1, ∀ m : ℤ, P v ≠ m * (2 * π) := fun v hv m h => by
    lift v to Disc using ball_subset_closedBall hv
    refine hclear v (mem_ball_zero_iff.1 hv) ?_
    have := hL (1, v)
    rw [← hPv, h, Circle.exp_int_mul_two_pi] at this
    simpa using this.symm
  have hPc : Continuous P := continuous_fst.comp (G.continuous.comp (by fun_prop))
  have hPb : ∀ v : ℂ, ‖v‖ = 1 → P v = 0 := fun v hv => by simp [hP, hGout (0, v) hv.ge]
  obtain ⟨vmax, hmax, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    (nonempty_closedBall.2 zero_le_one) hPc.continuousOn
  obtain ⟨vmin, hmin, hm⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) hPc.continuousOn
  rw [isMaxOn_iff] at hM
  rw [isMinOn_iff] at hm
  have h11 : (1 : ℂ) ∈ Disc := mem_closedBall_zero_iff.2 norm_one.le
  have hm0 : P vmin ≤ 0 := (hm 1 h11).trans (hPb 1 norm_one).le
  have hM0 : 0 ≤ P vmax := (hPb 1 norm_one).ge.trans (hM 1 h11)
  have hπ := Real.pi_pos
  have hconn : IsPreconnected (P '' ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hPc.continuousOn
  have hint : ∀ v ∈ Disc, P v ≠ 0 → v ∈ ball (0 : ℂ) 1 := fun v hv h0 =>
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).lt_of_ne fun e => h0 (hPb v e))
  have hconn' : ∀ {t}, t ∈ Icc (P vmin) (P vmax) → t ∈ P '' Disc := fun ht =>
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hPc.continuousOn).Icc_subset
      (mem_image_of_mem P hmin) (mem_image_of_mem P hmax) ht
  have hwidth : P vmax - P vmin < 2 * π := by
    by_contra hw
    rcases hm0.eq_or_lt with h0 | h0 <;> rcases hM0.eq_or_lt with h0' | h0'
    · linarith
    · obtain ⟨v, hv, e⟩ := hconn' (t := 2 * π) ⟨by linarith, by linarith⟩
      exact (hPne v (hint v hv (by rw [e]; linarith)) 1) (by rw [e]; simp)
    · obtain ⟨v, hv, e⟩ := hconn' (t := -(2 * π)) ⟨by linarith, by linarith⟩
      exact (hPne v (hint v hv (by rw [e]; linarith)) (-1)) (by rw [e]; simp)
    · obtain ⟨v, hv, e⟩ := hconn.Icc_subset (mem_image_of_mem P (hint _ hmin h0.ne))
        (mem_image_of_mem P (hint _ hmax h0'.ne')) ⟨h0.le, h0'.le⟩
      exact hPne v hv 0 (by simpa using e)
  set a := (P vmax - P vmin) / 2 with ha_def
  set c := (P vmax + P vmin) / 2 with hc_def
  obtain ⟨k, hk, hkG⟩ := exists_spindle hGout hN c (a := a) (W := π)
    (by linarith) (by linarith)
  obtain ⟨g₁, hg₁, hgk⟩ := exists_isotopic_of_cylinder (c - π) k fun x hx => hk x (by
    rwa [show c - π + 2 * π = c + π by ring] at hx)
  have hband : ∀ t, P vmin ≤ t → t ≤ P vmax → |t - c| ≤ a := fun t h h' =>
    abs_le.2 ⟨by linarith, by linarith⟩
  have hsame : ∀ u : Disc, g₁ (1, u) = g (1, u) := fun u => by
    have hkv : k (0, (u : ℂ)) = G (0, (u : ℂ)) := hkG _ (hband _ hm0 hM0)
      (mem_closedBall_zero_iff.1 u.2) (hband _ (hm _ u.2) (hM _ u.2))
    obtain ⟨e1, e2⟩ := hgk 0 ⟨by linarith [hband 0 hm0 hM0, (abs_le.1 (hband 0 hm0 hM0)).2],
      by linarith [(abs_le.1 (hband 0 hm0 hM0)).1]⟩ u
    rw [hkv, hG, zero_add, Circle.exp_zero, hL, inv_one, mul_one] at e1
    rw [hkv, hG, Circle.exp_zero] at e2
    exact Prod.ext e1 (Subtype.ext e2)
  have hfix₁ : ∀ x : Circle × Disc, ‖(x.2 : ℂ)‖ = 1 → g₁ x = x := fun x hx => by
    obtain ⟨F, -, -, h1, hA⟩ := hg₁
    exact congrArg Prod.snd ((h1 x).symm.trans (hA 1 x hx))
  have h := (isIsotopicToIdRel_of_meridian_fixed (g.trans g₁.symm)
    (fun x hx => g₁.symm_apply_eq.2 ((hg x hx).trans (hfix₁ x hx).symm))
    fun u => g₁.symm_apply_eq.2 (hsame u).symm).trans hg₁
  convert h using 1
  exact Homeomorph.ext fun x => by simp

end SpineCalculus

end
