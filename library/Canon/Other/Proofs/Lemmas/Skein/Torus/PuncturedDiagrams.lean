import Canon.Other.Proofs.Lemmas.Skein.CurveWinding
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Product
import Canon.Other.Proofs.Lemmas.Skein.Curve.PeriodicLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedLines

/-!
# The diagrams of loops and parallel lines in the punctured torus

Concentric loops round the puncture together with parallel lines of one primitive slope form a
simple diagram, whose class is a power of the class of the peripheral loop times a power of that of
the line. The number of loops and the number and slope of the lines are invariants of the isotopy
class: a component is a loop exactly if both coordinates have periodic logarithms along it, and a
line of slope `(p, q)` exactly if its slope map, but not both coordinates, has one.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Canon.Skein.Torus

variable {p q : ℤ}

/-- The radii of `k` concentric loops that avoid the lines of slope `(p, q)` with offsets near the
middle. -/
def loopRadius (p q : ℤ) (k : ℕ) (i : Fin k) : ℝ :=
  π / 4 / (|(p : ℝ)| + |(q : ℝ)| + 1) * (((i : ℕ) + 1) / (k + 1))

/-- The radii are small. -/
lemma loopRadius_mul_le (p q : ℤ) (k : ℕ) (i : Fin k) :
    loopRadius p q k i * (|(p : ℝ)| + |(q : ℝ)| + 1) ≤ π / 4 := by
  have h : (((i : ℕ) : ℝ) + 1) / (k + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ i.2.le)
  have hd : (0 : ℝ) < |(p : ℝ)| + |(q : ℝ)| + 1 := by positivity
  calc loopRadius p q k i * (|(p : ℝ)| + |(q : ℝ)| + 1)
      = π / 4 * ((((i : ℕ) : ℝ) + 1) / (k + 1)) := by
        rw [loopRadius]; field_simp
    _ ≤ π / 4 := mul_le_of_le_one_right (by positivity) h

/-- The radii are positive and at most one. -/
lemma loopRadius_mem (p q : ℤ) (k : ℕ) (i : Fin k) : loopRadius p q k i ∈ Ioc (0 : ℝ) 1 := by
  have hpos : 0 < loopRadius p q k i := by rw [loopRadius]; positivity
  refine ⟨hpos, ?_⟩
  have := loopRadius_mul_le p q k i
  have h1 : loopRadius p q k i ≤ loopRadius p q k i * (|(p : ℝ)| + |(q : ℝ)| + 1) :=
    le_mul_of_one_le_right hpos.le (by linarith [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)])
  linarith [Real.pi_le_four]

/-- The offsets of `n` parallel lines near the middle. -/
def lineOffset (p q : ℤ) (n : ℕ) (j : Fin n) : ℝ :=
  punctureValue p q + π + π / 4 * ((j : ℕ) / (n + 1))

/-- The offsets are between half a turn and three quarters of a turn past the puncture. -/
lemma lineOffset_sub_mem (p q : ℤ) (n : ℕ) (j : Fin n) :
    lineOffset p q n j - punctureValue p q ∈ Icc π (π + π / 4) := by
  have h : ((j : ℕ) : ℝ) / (n + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by exact_mod_cast j.2.le.trans n.le_succ)
  have h0 : 0 ≤ π / 4 * (((j : ℕ) : ℝ) / (n + 1)) := by positivity
  have h1 : π / 4 * (((j : ℕ) : ℝ) / (n + 1)) ≤ π / 4 := mul_le_of_le_one_right (by positivity) h
  rw [lineOffset]
  constructor <;> linarith

/-- The offsets avoid the puncture. -/
lemma lineOffset_mem (p q : ℤ) (n : ℕ) (j : Fin n) :
    lineOffset p q n j ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π) := by
  obtain ⟨h1, h2⟩ := lineOffset_sub_mem p q n j
  constructor <;> linarith [pi_pos]

/-- The components: loops, then lines. -/
def latticeComponent (h : IsCoprime p q) (k n : ℕ) :
    Fin (k + n) → SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  Fin.append (fun i => puncturedLoop _ (loopRadius_mem p q k i))
    fun j => offsetLine h _ (lineOffset_mem p q n j)

/-- A loop component is a loop. -/
lemma latticeComponent_castAdd (h : IsCoprime p q) (k n : ℕ) (i : Fin k) :
    latticeComponent h k n (Fin.castAdd n i) = puncturedLoop _ (loopRadius_mem p q k i) :=
  Fin.append_left _ _ i

/-- A line component is a line. -/
lemma latticeComponent_natAdd (h : IsCoprime p q) (k n : ℕ) (j : Fin n) :
    latticeComponent h k n (Fin.natAdd k j) = offsetLine h _ (lineOffset_mem p q n j) :=
  Fin.append_right _ _ j

/-- A loop misses every line. -/
lemma roundLoop_ne_offsetLine (h : IsCoprime p q) {k n : ℕ} (i : Fin k) (j : Fin n) :
    Disjoint (puncturedLoop _ (loopRadius_mem p q k i)).range
      (offsetLine h _ (lineOffset_mem p q n j)).range := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t, rfl⟩ hx
  have hx' := mem_image_of_mem Subtype.val hx
  rw [range_offsetLine] at hx'
  change slopeMap p q (roundLoop (loopRadius p q k i) t) = Circle.exp _ at hx'
  rw [roundLoop, slopeMap_exp] at hx'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hx'
  set r := loopRadius p q k i
  set c := Real.cos (2 * π * t)
  set s := Real.sin (2 * π * t)
  obtain ⟨hd1, hd2⟩ := lineOffset_sub_mem p q n j
  have hr := loopRadius_mul_le p q k i
  have hr0 := (loopRadius_mem p q k i).1
  have hb : |r * (q * c - p * s)| ≤ π / 4 := by
    rw [abs_mul, abs_of_pos hr0]
    refine le_trans ?_ hr
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_cos_le_one (2 * π * t), abs_sin_le_one (2 * π * t), abs_nonneg (q : ℝ),
      abs_nonneg (p : ℝ)]
  have e : (m : ℝ) * (2 * π) = r * (q * c - p * s) - (lineOffset p q n j - punctureValue p q) := by
    simp only [punctureValue] at *
    push_cast at *
    linear_combination -hm
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have h1 : (-1 : ℝ) < m := by nlinarith [pi_pos]
  have h2 : (m : ℝ) < 0 := by nlinarith [pi_pos]
  have h1' : -1 < m := mod_cast h1
  have h2' : m < 0 := mod_cast h2
  omega

/-- The components are pairwise disjoint. -/
lemma pairwise_disjoint_latticeComponent (h : IsCoprime p q) (k n : ℕ) :
    Pairwise fun a b =>
      Disjoint (latticeComponent h k n a).range (latticeComponent h k n b).range := by
  intro a b hab
  induction a using Fin.addCases with
  | left a => induction b using Fin.addCases with
    | left b =>
      simp only [latticeComponent_castAdd]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      have e : roundLoop (loopRadius p q k b) t = roundLoop (loopRadius p q k a) s :=
        congrArg Subtype.val ht
      simp only [roundLoop, Prod.mk.injEq] at e
      have ha := loopRadius_mem p q k a
      have hb := loopRadius_mem p q k b
      have hc := eq_of_exp_pi_add_eq (abs_mul_le_one hb (abs_cos_le_one _))
        (abs_mul_le_one ha (abs_cos_le_one _)) e.1
      have hs := eq_of_exp_pi_add_eq (abs_mul_le_one hb (abs_sin_le_one _))
        (abs_mul_le_one ha (abs_sin_le_one _)) e.2
      have hsq : loopRadius p q k b ^ 2 = loopRadius p q k a ^ 2 := by
        calc loopRadius p q k b ^ 2
            = (loopRadius p q k b * cos (2 * π * t)) ^ 2 +
              (loopRadius p q k b * sin (2 * π * t)) ^ 2 := by
              linear_combination -(loopRadius p q k b ^ 2) * Real.sin_sq_add_cos_sq (2 * π * t)
          _ = loopRadius p q k a ^ 2 := by
              rw [hc, hs]
              linear_combination (loopRadius p q k a ^ 2) * Real.sin_sq_add_cos_sq (2 * π * s)
      have heq := (pow_left_inj₀ hb.1.le ha.1.le two_ne_zero).1 hsq
      simp only [loopRadius] at heq
      have hval : ((b : ℕ) : ℝ) = (a : ℕ) := by
        have := mul_left_cancel₀ (by positivity) heq
        rw [div_left_inj' (by positivity)] at this
        linarith
      exact hab (congrArg _ (Fin.ext (by exact_mod_cast hval.symm)))
    | right b =>
      simp only [latticeComponent_castAdd, latticeComponent_natAdd]
      exact roundLoop_ne_offsetLine h a b
  | right a => induction b using Fin.addCases with
    | left b =>
      simp only [latticeComponent_castAdd, latticeComponent_natAdd]
      exact (roundLoop_ne_offsetLine h b a).symm
    | right b =>
      simp only [latticeComponent_natAdd]
      refine Disjoint.of_image (f := Subtype.val) ?_
      rw [range_offsetLine, range_offsetLine]
      refine Set.disjoint_left.2 fun z hz hz' => hab ?_
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hz.symm.trans hz')
      obtain ⟨a1, a2⟩ := lineOffset_sub_mem p q n a
      obtain ⟨b1, b2⟩ := lineOffset_sub_mem p q n b
      have h1 : (-1 : ℝ) < m := by nlinarith [pi_pos]
      have h2 : (m : ℝ) < 1 := by nlinarith [pi_pos]
      have h1' : -1 < m := mod_cast h1
      have h2' : m < 1 := mod_cast h2
      obtain rfl : m = 0 := by omega
      simp only [lineOffset, Int.cast_zero, zero_mul, add_zero, add_right_inj] at hm
      have h3 := mul_left_cancel₀ (by positivity) hm
      rw [div_left_inj' (by positivity)] at h3
      exact congrArg _ (Fin.ext (by exact_mod_cast h3))

/-- A loop round the puncture bounds no disc in the punctured torus. -/
lemma puncturedLoop_not_boundsDisc {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ¬(puncturedLoop r hr).BoundsDisc := by
  rintro ⟨f, hf, hfr⟩
  have hexp : Continuous Circle.exp := Circle.exp.continuous
  have hr' := hr.2
  have hpi := Real.two_le_pi
  let d : ℝ × ℝ → Metric.closedBall (0 : ℂ) 1 := fun x =>
    ⟨(projIcc (0 : ℝ) 1 zero_le_one x.1 : ℝ) • (Circle.exp (2 * π * x.2) : ℂ),
      SimpleClosedCurve.mem_closedBall_circleExp _ (Subtype.prop _) _⟩
  have hdc : Continuous d := Continuous.subtype_mk (by fun_prop) _
  have hf' : Continuous fun x => (f (d x) : Torus) :=
    continuous_subtype_val.comp (hf.continuous.comp hdc)
  obtain ⟨θ₁, hθ₁, hl₁⟩ := exists_continuous_circleExp_lift
    (show Continuous fun x => (f (d x) : Torus).1 from continuous_fst.comp hf')
  obtain ⟨θ₂, hθ₂, hl₂⟩ := exists_continuous_circleExp_lift
    (show Continuous fun x => (f (d x) : Torus).2 from continuous_snd.comp hf')
  -- the boundary lies on the loop, so one lift of it stays near one lift of the puncture
  have hb : ∀ t, ∃ (u : ℝ) (m₁ m₂ : ℤ), θ₁ (1, t) = π + m₁ * (2 * π) + r * cos (2 * π * u) ∧
      θ₂ (1, t) = π + m₂ * (2 * π) + r * sin (2 * π * u) := fun t => by
    obtain ⟨u, hu⟩ : f (d (1, t)) ∈ (puncturedLoop r hr).range :=
      hfr ▸ ⟨_, by simp [d, -Circle.coe_exp, Circle.norm_coe], rfl⟩
    have e : roundLoop r u = (f (d (1, t)) : Torus) := congrArg Subtype.val hu
    obtain ⟨m₁, h₁⟩ := Circle.exp_eq_exp.1 ((hl₁ (1, t)).trans (congrArg Prod.fst e).symm)
    obtain ⟨m₂, h₂⟩ := Circle.exp_eq_exp.1 ((hl₂ (1, t)).trans (congrArg Prod.snd e).symm)
    exact ⟨u, m₁, m₂, by linear_combination h₁, by linear_combination h₂⟩
  have hsmall : ∀ (x : ℝ) (m : ℤ), |x| ≤ 1 → arcsin (sin (x + m * (2 * π))) = x := fun x m hx => by
    rw [sin_add_int_mul_two_pi]
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    exact arcsin_sin (by linarith) (by linarith)
  have hconst : ∀ (θ : ℝ × ℝ → ℝ), Continuous θ →
      (∀ t, ∃ (x : ℝ) (m : ℤ), |x| ≤ 1 ∧ θ (1, t) = π + m * (2 * π) + x) →
      ∀ t, θ (1, t) - π - arcsin (sin (θ (1, t) - π)) =
        θ (1, 0) - π - arcsin (sin (θ (1, 0) - π)) := fun θ hθ hθb t => by
    refine eq_of_forall_mem_two_pi_multiples
      (f := fun s => θ (1, s) - π - arcsin (sin (θ (1, s) - π))) (by fun_prop) (fun s => ?_) t 0
    obtain ⟨x, m, hx, e⟩ := hθb s
    refine ⟨m, ?_⟩
    rw [e, show π + m * (2 * π) + x - π = x + m * (2 * π) by ring, hsmall x m hx]
    ring
  have hb₁ : ∀ t, ∃ (x : ℝ) (m : ℤ), |x| ≤ 1 ∧ θ₁ (1, t) = π + m * (2 * π) + x := fun t =>
    let ⟨u, m₁, _, e₁, _⟩ := hb t; ⟨_, m₁, abs_mul_le_one hr (abs_cos_le_one _), e₁⟩
  have hb₂ : ∀ t, ∃ (x : ℝ) (m : ℤ), |x| ≤ 1 ∧ θ₂ (1, t) = π + m * (2 * π) + x := fun t =>
    let ⟨u, _, m₂, _, e₂⟩ := hb t; ⟨_, m₂, abs_mul_le_one hr (abs_sin_le_one _), e₂⟩
  obtain ⟨u₀, n₁, n₂, e₁, e₂⟩ := hb 0
  set c₁ := π + n₁ * (2 * π) with hc₁
  set c₂ := π + n₂ * (2 * π) with hc₂
  have hcentre : ∀ t, ∃ u, θ₁ (1, t) - c₁ = r * cos (2 * π * u) ∧
      θ₂ (1, t) - c₂ = r * sin (2 * π * u) := fun t => by
    obtain ⟨u, m₁, m₂, f₁, f₂⟩ := hb t
    have k₁ := hconst θ₁ hθ₁ hb₁ t
    have k₂ := hconst θ₂ hθ₂ hb₂ t
    have s : ∀ (m : ℤ) (x : ℝ), π + m * (2 * π) + x - π = x + m * (2 * π) := fun m x => by ring
    rw [f₁, e₁, hc₁, s, s, hsmall _ _ (abs_mul_le_one hr (abs_cos_le_one _)),
      hsmall _ _ (abs_mul_le_one hr (abs_cos_le_one _))] at k₁
    rw [f₂, e₂, hc₂, s, s, hsmall _ _ (abs_mul_le_one hr (abs_sin_le_one _)),
      hsmall _ _ (abs_mul_le_one hr (abs_sin_le_one _))] at k₂
    exact ⟨u, by linarith, by linarith⟩
  -- the disc misses the lifts of the puncture, so the direction seen from that lift extends
  let w : ℝ × ℝ → ℂ := fun x => ⟨θ₁ x - c₁, θ₂ x - c₂⟩
  have hwc : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hθ₁.sub continuous_const).prodMk
      (hθ₂.sub continuous_const))
  have hw : ∀ x, w x ≠ 0 := fun x h0 => by
    have h1 : θ₁ x = c₁ := sub_eq_zero.1 (congrArg Complex.re h0)
    have h2 : θ₂ x = c₂ := sub_eq_zero.1 (congrArg Complex.im h0)
    refine (f (d x)).2 (show (f (d x) : Torus) = puncture from Prod.ext ?_ ?_)
    · rw [← hl₁ x, h1]; exact Circle.exp_eq_exp.2 ⟨n₁, hc₁⟩
    · rw [← hl₂ x, h2]; exact Circle.exp_eq_exp.2 ⟨n₂, hc₂⟩
  let G : ℝ × ℝ → Circle := fun x => ⟨w x / ‖w x‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hw x))])⟩
  have hG : Continuous G := Continuous.subtype_mk
    (hwc.div (Complex.continuous_ofReal.comp hwc.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw x))) _
  have hper0 : ∀ (θ : ℝ × ℝ → ℝ) (g : Metric.closedBall (0 : ℂ) 1 → Circle), Continuous θ →
      (∀ x, Circle.exp (θ x) = g (d x)) → ∀ s t, θ (s, t + 1) = θ (s, t) := fun θ g hθ hθl s t => by
    have hdper : ∀ a b, d (a, b + 1) = d (a, b) := fun a b =>
      Subtype.ext (by simp [d, mul_add, Circle.exp_add])
    have h0 : ∀ b, d (0, b) = d (0, 0) := fun b => Subtype.ext (by simp [d])
    have hA : ∀ x : ℝ × ℝ, ∃ n : ℤ, θ (x.1, x.2 + 1) - θ x = n * (2 * π) := fun x => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
        (show Circle.exp (θ (x.1, x.2 + 1)) = Circle.exp (θ x) by
        rw [hθl, hθl, hdper])
      exact ⟨n, by linarith⟩
    have hB : ∀ b : ℝ, ∃ n : ℤ, θ (0, b) - θ (0, 0) = n * (2 * π) := fun b => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (show Circle.exp (θ (0, b)) = Circle.exp (θ (0, 0)) by
        rw [hθl, hθl, h0])
      exact ⟨n, by linarith⟩
    have a := eq_of_forall_mem_two_pi_multiples (by fun_prop) hA (s, t) (0, 0)
    have b := eq_of_forall_mem_two_pi_multiples (by fun_prop) hB (0 + 1) 0
    simp only [zero_add] at a b
    linarith
  have hp₁ := hper0 θ₁ (fun z => (f z : Torus).1) hθ₁ hl₁
  have hp₂ := hper0 θ₂ (fun z => (f z : Torus).2) hθ₂ hl₂
  have hGper : ∀ s, Periodic (fun t => G (s, t)) 1 := fun s t => by
    refine Circle.ext ?_
    show w (s, t + 1) / _ = w (s, t) / _
    simp only [w, hp₁, hp₂]
  have hG0 : ∀ t, G (0, t) = G (0, 0) := fun t => by
    have hθ0 : ∀ (θ : ℝ × ℝ → ℝ) (g : Metric.closedBall (0 : ℂ) 1 → Circle), Continuous θ →
        (∀ x, Circle.exp (θ x) = g (d x)) → θ (0, t) = θ (0, 0) := fun θ g hθ hθl => by
      have := eq_of_forall_mem_two_pi_multiples (f := fun b => θ (0, b) - θ (0, 0)) (by fun_prop)
        (fun b => by
          obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (show Circle.exp (θ (0, b)) = Circle.exp (θ (0, 0))
            by rw [hθl, hθl, show d (0, b) = d (0, 0) from Subtype.ext (by simp [d])])
          exact ⟨n, by linarith⟩) t 0
      exact sub_eq_zero.1 (this.trans (sub_self _))
    refine Circle.ext ?_
    show w (0, t) / _ = w (0, 0) / _
    simp only [w, hθ0 θ₁ (fun z => (f z : Torus).1) hθ₁ hl₁,
      hθ0 θ₂ (fun z => (f z : Torus).2) hθ₂ hl₂]
  obtain ⟨η, hη⟩ := exists_periodic_lift_of_homotopy hG hGper (b := 0)
    ⟨fun _ => Complex.arg (G (0, 0)), continuous_const, fun _ => rfl,
      fun t => by rw [Circle.exp_arg, hG0 t]⟩ 1
  refine not_periodic_lift_of_injective_mod ?_ ⟨η, hη⟩
  intro s t hst
  have hw1 : ∀ a, ∃ u, w (1, a) = r * Circle.exp (2 * π * u) ∧
      θ₁ (1, a) - c₁ = r * cos (2 * π * u) ∧ θ₂ (1, a) - c₂ = r * sin (2 * π * u) := fun a => by
    obtain ⟨u, h1, h2⟩ := hcentre a
    refine ⟨u, ?_, h1, h2⟩
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; exact h1
    · rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; exact h2
  obtain ⟨us, hs, hs1, hs2⟩ := hw1 s
  obtain ⟨ut, ht, ht1, ht2⟩ := hw1 t
  have hn : ∀ u : ℝ, ‖(r : ℂ) * (Circle.exp u : ℂ)‖ = r := fun u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg hr.1.le]
  have hst' := congrArg Subtype.val hst
  simp only [G, hs, ht, hn] at hst'
  have hst'' : (Circle.exp (2 * π * us) : ℂ) = Circle.exp (2 * π * ut) := by
    have := (div_left_inj' (Complex.ofReal_ne_zero.2 hr.1.ne')).1 hst'
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') this
  have hcs : cos (2 * π * us) = cos (2 * π * ut) ∧ sin (2 * π * us) = sin (2 * π * ut) := by
    constructor
    · have := congrArg Complex.re hst''
      simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this
    · have := congrArg Complex.im hst''
      simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
  have he : (f (d (1, s)) : Torus) = f (d (1, t)) := by
    refine Prod.ext ?_ ?_
    · rw [← hl₁, ← hl₁]; congr 1; rw [hcs.1] at hs1; linarith
    · rw [← hl₂, ← hl₂]; congr 1; rw [hcs.2] at hs2; linarith
  have hd : d (1, s) = d (1, t) := hf.injective (Subtype.ext he)
  refine SimpleClosedCurve.circleExp_two_pi_injective_mod (Circle.coe_inj.1 ?_)
  simpa [d] using congrArg Subtype.val hd

/-- A primitive line bounds no disc in the punctured torus. -/
lemma offsetLine_not_boundsDisc (h : IsCoprime p q) {c : ℝ}
    (hc : c ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π)) :
    ¬(offsetLine h c hc).BoundsDisc := by
  obtain ⟨u, v, huv⟩ := h
  refine SimpleClosedCurve.not_boundsDisc_of_injOn
    (show Continuous fun z : punctured => slopeMap (-v) u (z : Torus) from
      (continuous_slopeMap _ _).comp continuous_subtype_val) ?_
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ e
  change slopeMap (-v) u (line _ p q s) = slopeMap (-v) u (line _ p q t) at e
  rw [slopeMap_line, slopeMap_line, show u * p - -v * q = 1 by linear_combination huv] at e
  simp only [Int.cast_one, one_mul] at e
  obtain ⟨n, rfl⟩ := SimpleClosedCurve.circleExp_two_pi_injective_mod (mul_left_cancel e)
  exact ((offsetLine _ c hc).periodic.int_mul n s).symm.trans (by simp)

/-- The diagram of `k` loops and `n` lines of slope `(p, q)`. -/
def latticeDiagram (h : IsCoprime p q) (k n : ℕ) :
    SimpleDiagram ((𝓡 1).prod (𝓡 1)) punctured where
  numComponents := k + n
  component := latticeComponent h k n
  disjoint := pairwise_disjoint_latticeComponent h k n
  not_boundsDisc i := by
    induction i using Fin.addCases with
    | left i => rw [latticeComponent_castAdd]; exact puncturedLoop_not_boundsDisc _
    | right j => rw [latticeComponent_natAdd]; exact offsetLine_not_boundsDisc h _

/-- The class of loops and lines is a product of powers. -/
theorem mk_latticeDiagram {R : Type*} [CommRing R] (A : Rˣ) (h : IsCoprime p q) (k n : ℕ) :
    SkeinAlgebra.mk puncturedOrientation R A (latticeDiagram h k n).flatLift =
      SkeinAlgebra.mk puncturedOrientation R A boundaryLoop.flatLift ^ k *
        SkeinAlgebra.mk puncturedOrientation R A (puncturedLine p q h).flatLift ^ n := by
  rw [SimpleDiagram.mk_flatLift_eq_prod]
  show (List.ofFn fun i : Fin (k + n) => SkeinAlgebra.mk puncturedOrientation R A
    (latticeComponent h k n i).flatLift).prod = _
  rw [List.ofFn_add, List.prod_append]
  congr 1
  · rw [← List.prod_replicate, ← List.ofFn_const]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    show SkeinAlgebra.mk puncturedOrientation R A
      (latticeComponent h k n (Fin.castAdd n i)).flatLift = _
    rw [latticeComponent_castAdd]
    exact SkeinAlgebra.mk_eq_of_isIsotopic _ R A (puncturedLoop_isIsotopic _).flatLift
  · rw [← List.prod_replicate, ← List.ofFn_const]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    rw [latticeComponent_natAdd]
    exact SkeinAlgebra.mk_eq_of_isIsotopic _ R A (offsetLine_isIsotopic h _ _).flatLift

/-- Both coordinates have periodic logarithms along the curve. -/
def IsNullClass (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) : Prop :=
  (HasPeriodicLift fun t => ((γ t : punctured) : Torus).1) ∧
    HasPeriodicLift fun t => ((γ t : punctured) : Torus).2

/-- The slope map of `(r, s)` has a periodic logarithm along the curve, but not both coordinates
have one. -/
def HasSlopeClass (r s : ℤ) (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) : Prop :=
  (HasPeriodicLift fun t => slopeMap r s (γ t : Torus)) ∧ ¬IsNullClass γ

/-- Loops are null. -/
lemma isNullClass_puncturedLoop {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsNullClass (puncturedLoop r hr) :=
  ⟨⟨fun t => π + r * cos (2 * π * t), by fun_prop, fun t => by simp [mul_add], fun _ => rfl⟩,
    ⟨fun t => π + r * sin (2 * π * t), by fun_prop, fun t => by simp [mul_add], fun _ => rfl⟩⟩

/-- Lines are not null. -/
lemma not_isNullClass_offsetLine (h : IsCoprime p q) {c : ℝ}
    (hc : c ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π)) :
    ¬IsNullClass (offsetLine h c hc) := by
  rintro ⟨h1, h2⟩
  have key : ∀ (a : Circle) (k : ℤ), HasPeriodicLift (fun t => a * Circle.exp (2 * π * k * t)) →
      k = 0 := fun a k hk => eq_zero_of_hasPeriodicLift (c := a) (k := k) (by
      simpa only [mul_assoc] using hk)
  obtain rfl := key _ _ h1
  obtain rfl := key _ _ h2
  exact not_isCoprime_zero_zero h

/-- The slope map has a periodic logarithm along a line exactly if the determinant vanishes. -/
lemma hasSlopeClass_offsetLine_iff (h : IsCoprime p q) {c : ℝ}
    (hc : c ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π)) (r s : ℤ) :
    HasSlopeClass r s (offsetLine h c hc) ↔ s * p - r * q = 0 := by
  have e : (fun t => slopeMap r s ((offsetLine h c hc t : punctured) : Torus)) = fun t =>
      slopeMap r s (slopePoint p q c) * Circle.exp (2 * π * (((s * p - r * q : ℤ) : ℝ) * t)) :=
    funext fun t => slopeMap_line r s _ p q t
  rw [HasSlopeClass, and_iff_left (not_isNullClass_offsetLine h hc), e]
  refine ⟨eq_zero_of_hasPeriodicLift, fun h0 => ?_⟩
  rw [h0]
  exact ⟨fun _ => (slopeMap r s (slopePoint p q c) : ℂ).arg, continuous_const, fun _ => rfl,
    fun t => by simp [Circle.exp_arg]⟩

/-- The number of null components of a lattice diagram is the number of loops. -/
lemma card_isNullClass_latticeDiagram (h : IsCoprime p q) (k n : ℕ) :
    Nat.card {i // IsNullClass ((latticeDiagram h k n).component i)} = k := by
  have hl : ∀ i : Fin k, IsNullClass ((latticeDiagram h k n).component (Fin.castAdd n i)) :=
    fun i => by
      show IsNullClass (latticeComponent h k n (Fin.castAdd n i))
      rw [latticeComponent_castAdd]; exact isNullClass_puncturedLoop _
  refine (Nat.card_congr ?_).trans (Nat.card_fin k)
  refine (Equiv.ofBijective (fun i : Fin k => ⟨Fin.castAdd n i, hl i⟩) ⟨?_, ?_⟩).symm
  · exact fun a b e => Fin.castAdd_injective _ _ (congrArg Subtype.val e)
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact ⟨i, rfl⟩
    | right j =>
      change IsNullClass (latticeComponent h k n _) at hi
      rw [latticeComponent_natAdd] at hi
      exact absurd hi (not_isNullClass_offsetLine h _)

/-- The components of slope `(r, s)` of a lattice diagram are all lines or none. -/
lemma card_hasSlopeClass_latticeDiagram (h : IsCoprime p q) (k n : ℕ) (r s : ℤ) :
    Nat.card {i // HasSlopeClass r s ((latticeDiagram h k n).component i)} =
      if s * p - r * q = 0 then n else 0 := by
  have hl : ∀ i : Fin k, ¬HasSlopeClass r s (latticeComponent h k n (Fin.castAdd n i)) :=
    fun i hi => by
      rw [latticeComponent_castAdd] at hi
      exact hi.2 (isNullClass_puncturedLoop _)
  have hr : ∀ j : Fin n, HasSlopeClass r s (latticeComponent h k n (Fin.natAdd k j)) ↔
      s * p - r * q = 0 := fun j => by
    rw [latticeComponent_natAdd]; exact hasSlopeClass_offsetLine_iff h _ r s
  split_ifs with h0
  · refine (Nat.card_congr ?_).trans (Nat.card_fin n)
    refine (Equiv.ofBijective (fun j : Fin n => ⟨Fin.natAdd k j, (hr j).2 h0⟩) ⟨?_, ?_⟩).symm
    · exact fun a b e => Fin.natAdd_injective _ _ (congrArg Subtype.val e)
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => exact absurd hi (hl i)
      | right j => exact ⟨j, rfl⟩
  · have : IsEmpty {i // HasSlopeClass r s ((latticeDiagram h k n).component i)} :=
        ⟨fun ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left i => exact hl i hi
      | right j => exact h0 ((hr j).1 hi)⟩
    exact Nat.card_of_isEmpty

/-- Being null is invariant under isotopy. -/
lemma isNullClass_iff {γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured}
    (h : γ.IsIsotopic δ) : IsNullClass γ ↔ IsNullClass δ :=
  and_congr
    (h.hasPeriodicLift_iff (show Continuous fun z : punctured => (z : Torus).1 from
      continuous_fst.comp continuous_subtype_val))
    (h.hasPeriodicLift_iff (show Continuous fun z : punctured => (z : Torus).2 from
      continuous_snd.comp continuous_subtype_val))

/-- Having a slope is invariant under isotopy. -/
lemma hasSlopeClass_iff (r s : ℤ) {γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured}
    (h : γ.IsIsotopic δ) : HasSlopeClass r s γ ↔ HasSlopeClass r s δ :=
  and_congr (h.hasPeriodicLift_iff (show Continuous fun z : punctured => slopeMap r s (z : Torus)
    from (continuous_slopeMap r s).comp continuous_subtype_val)) (not_congr (isNullClass_iff h))

/-- Isotopic lattice diagrams have as many loops and as many lines, of the same slope up to sign
if there is a line. -/
theorem latticeDiagram_rigid {r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s) {k n k' n' : ℕ}
    (e : (latticeDiagram h k n).IsIsotopic (latticeDiagram h' k' n')) :
    k = k' ∧ n = n' ∧ (n = 0 ∨ (r = p ∧ s = q) ∨ (r = -p ∧ s = -q)) := by
  have e1 := e.card_components_eq (P := IsNullClass) fun _ _ hh => isNullClass_iff hh
  rw [card_isNullClass_latticeDiagram, card_isNullClass_latticeDiagram] at e1
  have e2 := e.card_components_eq (P := HasSlopeClass p q) fun _ _ hh => hasSlopeClass_iff p q hh
  have e3 := e.numComponents_eq
  change k + n = k' + n' at e3
  rw [card_hasSlopeClass_latticeDiagram, card_hasSlopeClass_latticeDiagram, if_pos (by ring)] at e2
  refine ⟨e1, by omega, ?_⟩
  by_cases hn : n = 0
  · exact .inl hn
  refine .inr ?_
  have hdet : q * r - p * s = 0 := by
    by_contra hne
    rw [if_neg hne] at e2
    exact hn e2
  obtain ⟨u, v, huv⟩ := h
  have hr : r = (r * u + s * v) * p := by linear_combination -r * huv + v * hdet
  have hs : s = (r * u + s * v) * q := by linear_combination -s * huv - u * hdet
  rcases Int.isUnit_iff.1 (h'.isUnit_of_dvd' (x := r * u + s * v) ⟨p, hr⟩ ⟨q, hs⟩) with h1 | h1
  · exact .inl ⟨by simpa [h1] using hr, by simpa [h1] using hs⟩
  · exact .inr ⟨by simpa [h1] using hr, by simpa [h1] using hs⟩

end Canon.Skein.Torus
