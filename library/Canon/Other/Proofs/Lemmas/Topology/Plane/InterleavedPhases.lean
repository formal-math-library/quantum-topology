import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftAcross
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Interleaved crossings of two phases

Two maps of an annulus to the circle are never both `-1`, and along a loop in the annulus without
a continuous angle both extend over a disc so that they are never both `-1` there. Then on the
outer circle the points where the first is `-1` and crosses do not interleave those of the second:
the pair of angles would wind once about a point of the lattice, and the disc allows no winding.
Likewise one phase separates on the disc the two sides of its crossings.

## Main results

* `Canon.not_interleaved_of_extend`, `Canon.not_connected_across_of_extend`
* `Canon.not_exists_angle_of_isDiscMap`, `Canon.continuousOn_circleExp_arg`
-/

noncomputable section

open Set Metric Filter Topology Real

namespace Canon

/-- A map to the circle on a convex set has a lift. -/
private theorem exists_lift_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} (hC : Convex ℝ C) {f : V → Circle} (hf : ContinuousOn f C) :
    ∃ θ : V → ℝ, ContinuousOn θ C ∧ ∀ v ∈ C, Circle.exp (θ v) = f v := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, continuousOn_empty _, by simp⟩
  have := hC.contractibleSpace hne
  have := hC.locallyPathConnectedSpace
  obtain ⟨L, hL, hLg⟩ := exists_circleExp_lift hf.domRestrict ⟨_, hne.choose_spec⟩
  refine ⟨fun v => if h : v ∈ C then 2 * π * L ⟨v, h⟩ else 0,
    continuousOn_iff_continuous_domRestrict.2 ?_, fun v hv => ?_⟩
  · exact ((continuous_const (y := 2 * π)).mul hL).congr fun x => by simp [x.2]
  · simpa [dif_pos hv] using hLg ⟨v, hv⟩

/-- Lifts of one map on a preconnected set differ by a multiple of the period. -/
private theorem exists_int_sub {X : Type*} [TopologicalSpace X] {g : X → Circle} {S : Set X}
    (hS : IsPreconnected S) {θ θ' : X → ℝ} (hθ : ContinuousOn θ S) (hθ' : ContinuousOn θ' S)
    (h : ∀ y ∈ S, Circle.exp (θ y) = g y) (h' : ∀ y ∈ S, Circle.exp (θ' y) = g y) :
    ∃ n : ℤ, ∀ y ∈ S, θ y - θ' y = n * (2 * π) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, by simp⟩
  obtain ⟨a, ha⟩ := exists_sub_eq_const_of_circleLift hS hθ hθ' h h'
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((h x hx).trans (h' x hx).symm)
  exact ⟨n, fun y hy => by rw [ha y hy, ← ha x hx]; linarith⟩

/-- The angle of a nonzero number is continuous in the circle. -/
theorem continuousOn_circleExp_arg {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℂ}
    (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) :
    ContinuousOn (fun x => Circle.exp (f x).arg) S := by
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
  refine ((continuousOn_iff_continuous_domRestrict.1 hf).div
    (Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.1 hf).norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x x.2))).congr fun x => ?_
  simp only [Set.domRestrict_apply, Pi.div_apply, Function.comp_apply]
  have := Complex.norm_mul_exp_arg_mul_I (f x)
  rw [div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x x.2)))]
  change f x = (Circle.exp (f x).arg : ℂ) * _
  rw [Circle.coe_exp]
  linear_combination -this

/-- The strip over the radii from `r` to one. -/
private abbrev strip (r : ℝ) : Set (ℝ × ℝ) := Icc r 1 ×ˢ univ

/-- A periodic map of a strip whose values along the loop extend over a disc has periodic lifts,
if the loop has no continuous angle. -/
private theorem periodic_of_extend {r : ℝ} {ρ : ℂ → ℂ} (hρ : ContinuousOn ρ (sphere 0 1))
    (hρr : ∀ w ∈ sphere (0 : ℂ) 1, ‖ρ w‖ ∈ Icc r 1)
    (hlog : ¬ ∃ L : ℂ → ℝ, ContinuousOn L (sphere 0 1) ∧
      ∀ w ∈ sphere (0 : ℂ) 1, Circle.exp (L w) = Circle.exp (ρ w).arg)
    {f : ℝ × ℝ → Circle} (hper : ∀ x ∈ strip r, f (x.1, x.2 + 2 * π) = f x)
    {G : ℂ → Circle} (hG : ContinuousOn G (closedBall 0 1))
    {α : ℝ → ℝ} (hα : Continuous α)
    (hαρ : ∀ t, Circle.exp (α t) = Circle.exp (ρ (Circle.exp t)).arg)
    (hGf : ∀ t, G (Circle.exp t) = f (‖ρ (Circle.exp t)‖, α t))
    {θ : ℝ × ℝ → ℝ} (hθ : ContinuousOn θ (strip r))
    (hθf : ∀ x ∈ strip r, Circle.exp (θ x) = f x) :
    ∀ x ∈ strip r, θ (x.1, x.2 + 2 * π) = θ x := by
  have hS : IsPreconnected (strip r) := ((convex_Icc r 1).prod convex_univ).isPreconnected
  have hsh : MapsTo (fun x : ℝ × ℝ => (x.1, x.2 + 2 * π)) (strip r) (strip r) :=
    fun x hx => ⟨hx.1, trivial⟩
  obtain ⟨k, hk⟩ := exists_int_sub hS (hθ.comp (by fun_prop) hsh) hθ
    (fun x hx => (hθf _ (hsh hx)).trans (hper x hx)) hθf
  suffices k = 0 by
    subst this
    exact fun x hx => sub_eq_zero.1 ((hk x hx).trans (by simp))
  have hsph : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hexpc : Continuous fun t : ℝ => (Circle.exp t : ℂ) := by fun_prop
  have hper2 : ∀ t : ℝ, Circle.exp (t + 2 * π) = Circle.exp t := fun t => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- the turning of the loop
  obtain ⟨m, hm⟩ := exists_int_sub (S := univ) (θ := fun t => α (t + 2 * π)) (θ' := α)
    (g := fun t => Circle.exp (ρ (Circle.exp t)).arg) isPreconnected_univ
    (hα.comp (by fun_prop)).continuousOn hα.continuousOn
    (fun t _ => by rw [hαρ, hper2]) fun t _ => hαρ t
  have hexp : ∀ u ∈ sphere (0 : ℂ) 1, (Circle.exp u.arg : ℂ) = u := fun u hu => by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [mem_sphere_zero_iff_norm.1 hu, Complex.ofReal_one, one_mul] at this
    exact (Circle.coe_exp _).trans this
  have hm0 : m ≠ 0 := fun h0 => by
    subst h0
    have hα' : ∀ t s : ℝ, Circle.exp t = Circle.exp s → α t = α s := fun t s hts => by
      obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 hts
      have hp : Function.Periodic α (2 * π) := fun t => by
        have : α (t + 2 * π) - α t = ((0 : ℤ) : ℝ) * (2 * π) := hm t trivial
        simpa [sub_eq_zero] using this
      exact hp.int_mul n s
    refine hlog ⟨fun w => α w.arg, fun w hw => ?_, fun w hw => by rw [hαρ, hexp w hw]⟩
    by_cases hwslit : w ∈ Complex.slitPlane
    · exact ((hα.continuousAt).comp (Complex.continuousAt_arg hwslit)).continuousWithinAt
    have hw' : -w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hwslit
      refine Complex.mem_slitPlane_iff.2 (.inl ?_)
      rcases hwslit.1.lt_or_eq with h | h
      · simpa using h
      · exact absurd (Complex.ext h hwslit.2 : w = 0) (ne_of_mem_of_not_mem hw (by simp))
    have heq : ∀ u ∈ sphere (0 : ℂ) 1, α u.arg = α ((-u).arg + π) := fun u hu => by
      refine hα' _ _ (Circle.ext ?_)
      rw [Circle.exp_add, Circle.coe_mul, hexp _ hu, hexp _ (by simpa using hu), Circle.coe_exp,
        Complex.exp_pi_mul_I]
      simp
    exact ((hα.continuousAt.comp (((Complex.continuousAt_arg hw').comp
      continuous_neg.continuousAt).add continuousAt_const)).continuousWithinAt).congr heq (heq w hw)
  -- the disc
  obtain ⟨L, hL, hLG⟩ := exists_lift_convex (convex_closedBall (0 : ℂ) 1) hG
  have hcurve : ∀ t, ((‖ρ (Circle.exp t)‖, α t) : ℝ × ℝ) ∈ strip r :=
    fun t => ⟨hρr _ (hsph t), trivial⟩
  obtain ⟨c, hc⟩ := exists_int_sub (S := univ) (θ := fun t => θ (‖ρ (Circle.exp t)‖, α t))
    (θ' := fun t => L (Circle.exp t)) (g := fun t => G (Circle.exp t)) isPreconnected_univ
    (hθ.comp_continuous ((hρ.comp_continuous hexpc hsph).norm.prodMk hα) hcurve).continuousOn
    (hL.comp_continuous hexpc fun t => sphere_subset_closedBall (hsph t)).continuousOn
    (fun t _ => (hθf _ (hcurve t)).trans (hGf t).symm)
    fun t _ => hLG _ (sphere_subset_closedBall (hsph t))
  have hmul : ∀ n : ℤ, ∀ x ∈ strip r,
      θ (x.1, x.2 + n * (2 * π)) - θ x = n * (k * (2 * π)) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro x hx
      have h2 : θ (x.1, x.2 + (n : ℤ) * (2 * π) + 2 * π) - θ (x.1, x.2 + (n : ℤ) * (2 * π)) =
          k * (2 * π) := hk (x.1, x.2 + (n : ℤ) * (2 * π)) ⟨hx.1, trivial⟩
      rw [show x.2 + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π) = x.2 + (n : ℤ) * (2 * π) + 2 * π by
        push_cast; ring]
      push_cast at h2 ⊢
      have := ih x hx
      push_cast at this
      linarith
    | pred n ih =>
      intro x hx
      have h2 : θ (x.1, x.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π) -
          θ (x.1, x.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) = k * (2 * π) :=
        hk (x.1, x.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) ⟨hx.1, trivial⟩
      rw [show x.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π =
        x.2 + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) by push_cast; ring] at h2
      have := ih x hx
      push_cast at h2 this ⊢
      linarith
  have h2π := hc (2 * π) trivial
  have h00 := hc 0 trivial
  have hα2 : α (2 * π) = α 0 + m * (2 * π) := by
    have : α (0 + 2 * π) - α 0 = m * (2 * π) := hm 0 trivial
    rw [zero_add] at this
    linarith
  rw [Circle.exp_two_pi, ← Circle.exp_zero, hα2] at h2π
  have hmk : θ (‖ρ (Circle.exp 0)‖, α 0 + m * (2 * π)) - θ (‖ρ (Circle.exp 0)‖, α 0) =
    m * (k * (2 * π)) := hmul m _ (hcurve 0)
  have : (m : ℝ) * (k * (2 * π)) = 0 := by linarith
  simpa [hm0, Real.pi_ne_zero] using this

/-- The value at a zero of a lift of `-1` determines the side of crossing: about a point where the
map is `-1` and its imaginary part changes sign, the lift changes sides of its value there. -/
private theorem exists_sides {g : ℝ → Circle} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθg : ∀ t, Circle.exp (θ t) = g t) {a c : ℝ} (hac : a < c) (hca : c < a + 2 * π)
    (hper : Function.Periodic θ (2 * π)) (ha : g a = Circle.exp π)
    (hc : g c = Circle.exp π)
    (honly : ∀ t ∈ Ioo a c ∪ Ioo c (a + 2 * π), g t ≠ Circle.exp π)
    (hcross : ∃ ε : ℝ, ∀ᶠ t in 𝓝 a, t ≠ a → 0 < ε * (t - a) * (g t : ℂ).im) :
    θ c = θ a ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ t ∈ Ioo a c, 0 < σ * (θ t - θ a)) ∧
      ∀ t ∈ Ioo c (a + 2 * π), σ * (θ t - θ a) < 0 := by
  obtain ⟨na, hna⟩ := Circle.exp_eq_exp.1 ((hθg a).trans ha)
  obtain ⟨nc, hnc⟩ := Circle.exp_eq_exp.1 ((hθg c).trans hc)
  have hoff : ∀ t ∈ Ioo a c ∪ Ioo c (a + 2 * π), ∀ n : ℤ, θ t - θ a ≠ n * (2 * π) :=
    fun t ht n hn => honly t ht <| (hθg t).symm.trans <|
      Circle.exp_eq_exp.2 ⟨n + na, by push_cast; linarith⟩
  -- on an interval without zeros the difference stays in one band
  have hband : ∀ u v : ℝ, Ioo u v ⊆ Ioo a c ∪ Ioo c (a + 2 * π) → ∀ s ∈ Ioo u v, ∀ n : ℤ,
      (n : ℝ) * (2 * π) < θ s - θ a → θ s - θ a < ((n : ℝ) + 1) * (2 * π) →
      ∀ t ∈ Ioo u v, (n : ℝ) * (2 * π) < θ t - θ a ∧ θ t - θ a < ((n : ℝ) + 1) * (2 * π) := by
    intro u v huv s hs n h1 h2 t ht
    have key : ∀ l : ℤ, θ s - θ a < l * (2 * π) → θ t - θ a < l * (2 * π) := fun l hl => by
      by_contra! hle
      obtain ⟨y, hy, hy'⟩ := isPreconnected_Ioo.intermediate_value hs ht
        (hθ.continuousOn.sub continuousOn_const)
        (show (l : ℝ) * (2 * π) ∈ Icc _ _ from ⟨hl.le, hle⟩)
      exact hoff y (huv hy) l hy'
    have key' : ∀ l : ℤ, (l : ℝ) * (2 * π) < θ s - θ a → (l : ℝ) * (2 * π) < θ t - θ a :=
      fun l hl => by
        by_contra! hle
        obtain ⟨y, hy, hy'⟩ := isPreconnected_Ioo.intermediate_value ht hs
          (hθ.continuousOn.sub continuousOn_const)
          (show (l : ℝ) * (2 * π) ∈ Icc _ _ from ⟨hle, hl.le⟩)
        exact hoff y (huv hy) l hy'
    exact ⟨key' n h1, by simpa using key (n + 1) (by simpa using h2)⟩
  obtain ⟨ε, hε⟩ := hcross
  have hnear : ∀ᶠ t in 𝓝 a, |θ t - θ a| < π ∧
      (t ≠ a → ε * (t - a) * Real.sin (θ t - θ a) < 0) := by
    filter_upwards [(hθ.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
      (show |θ a - θ a| < π by simp [Real.pi_pos]), hε] with t ht hεt
    refine ⟨ht, fun hne => ?_⟩
    have := hεt hne
    rw [← hθg t, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show θ t = θ t - θ a + π + (na : ℝ) * (2 * π) by linarith, Real.sin_add_int_mul_two_pi,
      Real.sin_add_pi] at this
    linarith
  obtain ⟨δ, hδ, hδn⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨η, hη, hηd, hηc, hη2⟩ : ∃ η, 0 < η ∧ η < δ ∧ a + η < c ∧ c < a - η + 2 * π := by
    refine ⟨min δ (min (c - a) (a + 2 * π - c)) / 2, ?_, ?_, ?_, ?_⟩
    all_goals
      have h1 := min_le_left δ (min (c - a) (a + 2 * π - c))
      have h2 := min_le_right δ (min (c - a) (a + 2 * π - c))
      have h3 := min_le_left (c - a) (a + 2 * π - c)
      have h4 := min_le_right (c - a) (a + 2 * π - c)
      have h5 : 0 < min δ (min (c - a) (a + 2 * π - c)) :=
        lt_min hδ (lt_min (by linarith) (by linarith))
      linarith
  have hsin : ∀ x : ℝ, |x| < π → (0 < Real.sin x ↔ 0 < x) ∧ (Real.sin x < 0 ↔ x < 0) :=
    fun x hx => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      rcases lt_trichotomy x 0 with h | rfl | h
      · have := Real.sin_neg_of_neg_of_neg_pi_lt h h1
        exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true this h⟩
      · simp
      · have := Real.sin_pos_of_pos_of_lt_pi h h2
        exact ⟨iff_of_true this h, iff_of_false (by linarith) (by linarith)⟩
  obtain ⟨hr1, hr2⟩ := hδn (y := a + η) (by rw [Real.dist_eq]; simp [abs_of_pos hη, hηd])
  obtain ⟨hl1, hl2⟩ := hδn (y := a - η) (by rw [Real.dist_eq]; simp [abs_of_pos hη, hηd])
  have hR := hr2 (by linarith)
  have hL := hl2 (by linarith)
  rw [add_sub_cancel_left] at hR
  rw [sub_sub_cancel_left] at hL
  have hper' : θ (a - η + 2 * π) = θ (a - η) := hper _
  have hopp : (0 < θ (a + η) - θ a ∧ θ (a - η) - θ a < 0) ∨
      (θ (a + η) - θ a < 0 ∧ 0 < θ (a - η) - θ a) := by
    rcases lt_trichotomy (θ (a + η) - θ a) 0 with h | h | h
    · refine .inr ⟨h, (hsin _ hl1).1.1 ?_⟩
      have hs := (hsin _ hr1).2.2 h
      rcases lt_trichotomy (Real.sin (θ (a - η) - θ a)) 0 with h' | h' | h'
      · nlinarith [mul_pos (neg_pos.2 hs) (neg_pos.2 h')]
      · simp [h'] at hL
      · exact h'
    · simp [h] at hR
    · refine .inl ⟨h, (hsin _ hl1).2.1 ?_⟩
      have hs := (hsin _ hr1).1.2 h
      rcases lt_trichotomy (Real.sin (θ (a - η) - θ a)) 0 with h' | h' | h'
      · exact h'
      · simp [h'] at hL
      · nlinarith [mul_pos hs h']
  have hAc : a + η ∈ Ioo a c := ⟨by linarith, hηc⟩
  have hBc : a - η + 2 * π ∈ Ioo c (a + 2 * π) := ⟨hη2, by linarith⟩
  obtain ⟨hr1a, hr1b⟩ := abs_lt.1 hr1
  obtain ⟨hl1a, hl1b⟩ := abs_lt.1 hl1
  obtain ⟨σ, hσ, h1, h2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ t ∈ Ioo a c, 0 < σ * (θ t - θ a) ∧ σ * (θ t - θ a) < 2 * π) ∧
      ∀ t ∈ Ioo c (a + 2 * π), σ * (θ t - θ a) < 0 ∧ -(2 * π) < σ * (θ t - θ a) := by
    rcases hopp with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · refine ⟨1, .inl rfl, fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨i, j⟩ := hband a c subset_union_left _ hAc 0 (by simpa using hA)
          (by push_cast; linarith) t ht
        push_cast at i j
        constructor <;> linarith
      · obtain ⟨i, j⟩ := hband c _ subset_union_right _ hBc (-1)
          (by rw [hper']; push_cast; linarith) (by rw [hper']; push_cast; linarith) t ht
        push_cast at i j
        constructor <;> linarith
    · refine ⟨-1, .inr rfl, fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨i, j⟩ := hband a c subset_union_left _ hAc (-1)
          (by push_cast; linarith) (by push_cast; linarith) t ht
        push_cast at i j
        constructor <;> linarith
      · obtain ⟨i, j⟩ := hband c _ subset_union_right _ hBc 0
          (by rw [hper']; push_cast; linarith) (by rw [hper']; push_cast; linarith) t ht
        push_cast at i j
        constructor <;> linarith
  refine ⟨?_, σ, hσ, fun t ht => (h1 t ht).1, fun t ht => (h2 t ht).1⟩
  have hlim : ∀ {u v : ℝ}, u < v → c ∈ closure (Ioo u v) → ∀ {s : Set ℝ}, IsClosed s →
      (∀ t ∈ Ioo u v, σ * (θ t - θ a) ∈ s) → σ * (θ c - θ a) ∈ s := fun _ hc s hs h =>
    closure_minimal h (hs.preimage (continuous_const.mul (hθ.sub continuous_const))) hc
  have hle := hlim hac (by rw [closure_Ioo hac.ne]; exact right_mem_Icc.2 hac.le)
    (isClosed_Ici (a := (0 : ℝ))) fun t ht => (h1 t ht).1.le
  have hge := hlim hca (by rw [closure_Ioo hca.ne]; exact left_mem_Icc.2 hca.le)
    (isClosed_Iic (a := (0 : ℝ))) fun t ht => (h2 t ht).1.le
  have : σ * (θ c - θ a) = 0 := le_antisymm hge hle
  rcases hσ with rfl | rfl <;> linarith

/-- Crossings of two phases that extend over a disc are not interleaved. -/
theorem not_interleaved_of_extend {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {ρ : ℂ → ℂ}
    (hρ : ContinuousOn ρ (sphere 0 1)) (hρr : ∀ w ∈ sphere (0 : ℂ) 1, ‖ρ w‖ ∈ Icc r 1)
    (hlog : ¬ ∃ L : ℂ → ℝ, ContinuousOn L (sphere 0 1) ∧
      ∀ w ∈ sphere (0 : ℂ) 1, Circle.exp (L w) = Circle.exp (ρ w).arg)
    {g₁ g₂ : ℂ → Circle} (hg₁ : ContinuousOn g₁ (closedBall 0 1 \ ball 0 r))
    (hg₂ : ContinuousOn g₂ (closedBall 0 1 \ ball 0 r))
    (hne : ∀ w ∈ closedBall (0 : ℂ) 1 \ ball 0 r, g₁ w = Circle.exp π → g₂ w ≠ Circle.exp π)
    {G₁ G₂ : ℂ → Circle} (hG₁ : ContinuousOn G₁ (closedBall 0 1))
    (hG₂ : ContinuousOn G₂ (closedBall 0 1))
    (hneG : ∀ w ∈ closedBall (0 : ℂ) 1, G₁ w = Circle.exp π → G₂ w ≠ Circle.exp π)
    (he₁ : ∀ w ∈ sphere (0 : ℂ) 1, G₁ w = g₁ (ρ w))
    (he₂ : ∀ w ∈ sphere (0 : ℂ) 1, G₂ w = g₂ (ρ w))
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π)
    (h₁a : g₁ (Circle.exp a) = Circle.exp π) (h₁c : g₁ (Circle.exp c) = Circle.exp π)
    (h₁ : ∀ t ∈ Ioo a c ∪ Ioo c (a + 2 * π), g₁ (Circle.exp t) ≠ Circle.exp π)
    (hx₁ : ∃ ε : ℝ, ∀ᶠ t in 𝓝 a, t ≠ a → 0 < ε * (t - a) * (g₁ (Circle.exp t) : ℂ).im)
    (h₂b : g₂ (Circle.exp b) = Circle.exp π) (h₂d : g₂ (Circle.exp d) = Circle.exp π)
    (h₂ : ∀ t ∈ Ioo b d ∪ Ioo d (b + 2 * π), g₂ (Circle.exp t) ≠ Circle.exp π)
    (hx₂ : ∃ ε : ℝ, ∀ᶠ t in 𝓝 b, t ≠ b → 0 < ε * (t - b) * (g₂ (Circle.exp t) : ℂ).im) :
    False := by
  have hexpc : Continuous fun t : ℝ => (Circle.exp t : ℂ) := by fun_prop
  have hsph : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hρ0 : ∀ w ∈ sphere (0 : ℂ) 1, ρ w ≠ 0 := fun w hw =>
    norm_pos_iff.1 (hr.trans_le (hρr w hw).1)
  -- polar coordinates
  set p : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) * Circle.exp x.2 with hp
  have hpc : Continuous p := by fun_prop
  have hpA : MapsTo p (strip r) (closedBall 0 1 \ ball 0 r) := fun x hx => by
    have : ‖p x‖ = x.1 := by simp [hp, abs_of_nonneg (hr.le.trans hx.1.1)]
    exact ⟨mem_closedBall_zero_iff.2 (this.le.trans hx.1.2),
      fun h => absurd (this ▸ mem_ball_zero_iff.1 h) hx.1.1.not_gt⟩
  have hpper : ∀ x : ℝ × ℝ, p (x.1, x.2 + 2 * π) = p x := fun x => by
    show (x.1 : ℂ) * Circle.exp (x.2 + 2 * π) = _
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨α, hα, hαρ⟩ := exists_lift_convex convex_univ
    (continuousOn_circleExp_arg (S := (univ : Set ℝ)) (hρ.comp_continuous hexpc hsph).continuousOn
      fun t _ => hρ0 _ (hsph t))
  have hαc : Continuous α := continuousOn_univ.1 hα
  have hαρ' : ∀ t, Circle.exp (α t) = Circle.exp (ρ (Circle.exp t)).arg :=
    fun t => hαρ t trivial
  have hpρ : ∀ t, p (‖ρ (Circle.exp t)‖, α t) = ρ (Circle.exp t) := fun t => by
    show (‖ρ (Circle.exp t)‖ : ℂ) * (Circle.exp (α t) : ℂ) = _
    rw [hαρ' t]
    exact (congrArg _ (Circle.coe_exp _)).trans (Complex.norm_mul_exp_arg_mul_I _)
  have hSc : Convex ℝ (strip r) := (convex_Icc r 1).prod convex_univ
  obtain ⟨θ₁, hθ₁, hθ₁g⟩ := exists_lift_convex hSc (hg₁.comp hpc.continuousOn hpA)
  obtain ⟨θ₂, hθ₂, hθ₂g⟩ := exists_lift_convex hSc (hg₂.comp hpc.continuousOn hpA)
  have hper₁ := periodic_of_extend hρ hρr hlog (fun x _ => congrArg g₁ (hpper x)) hG₁ hαc hαρ'
    (fun t => (he₁ _ (hsph t)).trans (congrArg g₁ (hpρ t).symm)) hθ₁ hθ₁g
  have hper₂ := periodic_of_extend hρ hρr hlog (fun x _ => congrArg g₂ (hpper x)) hG₂ hαc hαρ'
    (fun t => (he₂ _ (hsph t)).trans (congrArg g₂ (hpρ t).symm)) hθ₂ hθ₂g
  obtain ⟨M₁, hM₁, hM₁G⟩ := exists_lift_convex (convex_closedBall (0 : ℂ) 1) hG₁
  obtain ⟨M₂, hM₂, hM₂G⟩ := exists_lift_convex (convex_closedBall (0 : ℂ) 1) hG₂
  have hcurve : ∀ t, ((‖ρ (Circle.exp t)‖, α t) : ℝ × ℝ) ∈ strip r :=
    fun t => ⟨hρr _ (hsph t), trivial⟩
  have hcurvec : Continuous fun t => ((‖ρ (Circle.exp t)‖, α t) : ℝ × ℝ) :=
    (continuousOn_univ.1 ((hρ.comp hexpc.continuousOn fun t _ => hsph t).norm)).prodMk hαc
  have hadj : ∀ {θ : ℝ × ℝ → ℝ} {M : ℂ → ℝ} {g G : ℂ → Circle}, ContinuousOn θ (strip r) →
      (∀ x ∈ strip r, Circle.exp (θ x) = g (p x)) → ContinuousOn M (closedBall 0 1) →
      (∀ w ∈ closedBall (0 : ℂ) 1, Circle.exp (M w) = G w) →
      (∀ w ∈ sphere (0 : ℂ) 1, G w = g (ρ w)) →
      ∃ n : ℤ, ∀ t, θ (‖ρ (Circle.exp t)‖, α t) - M (Circle.exp t) = n * (2 * π) := by
    intro θ M g G hθ hθg hM hMG he
    obtain ⟨n, hn⟩ := exists_int_sub (S := univ) (θ := fun t => θ (‖ρ (Circle.exp t)‖, α t))
      (θ' := fun t => M (Circle.exp t)) (g := fun t => G (Circle.exp t)) isPreconnected_univ
      (hθ.comp hcurvec.continuousOn fun t _ => hcurve t)
      (hM.comp hexpc.continuousOn fun t _ => sphere_subset_closedBall (hsph t))
      (fun t _ => by rw [hθg _ (hcurve t), hpρ, he _ (hsph t)])
      fun t _ => hMG _ (sphere_subset_closedBall (hsph t))
    exact ⟨n, fun t => hn t trivial⟩
  obtain ⟨n₁, hn₁⟩ := hadj hθ₁ hθ₁g hM₁ hM₁G he₁
  obtain ⟨n₂, hn₂⟩ := hadj hθ₂ hθ₂g hM₂ hM₂G he₂
  have hp1 : ∀ t, p (1, t) = Circle.exp t := fun t => by simp [hp]
  have h1S : ∀ t, ((1, t) : ℝ × ℝ) ∈ strip r := fun t => ⟨⟨hr1, le_rfl⟩, trivial⟩
  have hκ₁ : Circle.exp (θ₁ (1, a)) = Circle.exp π := by
    rw [hθ₁g _ (h1S a), Function.comp_apply, hp1, h₁a]
  have hκ₂ : Circle.exp (θ₂ (1, b)) = Circle.exp π := by
    rw [hθ₂g _ (h1S b), Function.comp_apply, hp1, h₂b]
  -- the pair of angles about the point of the lattice
  set Z : ℝ × ℝ → ℂ := fun x => ⟨θ₁ x - θ₁ (1, a), θ₂ x - θ₂ (1, b)⟩ with hZ
  set ZM : ℂ → ℂ := fun w =>
    ⟨M₁ w + n₁ * (2 * π) - θ₁ (1, a), M₂ w + n₂ * (2 * π) - θ₂ (1, b)⟩ with hZM
  have hZc : ContinuousOn Z (strip r) := by
    have : Z = fun x => ((θ₁ x - θ₁ (1, a) : ℝ) : ℂ) +
        ((θ₂ x - θ₂ (1, b) : ℝ) : ℂ) * Complex.I :=
      funext fun x => Complex.ext (by simp [hZ]) (by simp [hZ])
    rw [this]
    fun_prop
  have hZMc : ContinuousOn ZM (closedBall 0 1) := by
    have : ZM = fun w => ((M₁ w + n₁ * (2 * π) - θ₁ (1, a) : ℝ) : ℂ) +
        ((M₂ w + n₂ * (2 * π) - θ₂ (1, b) : ℝ) : ℂ) * Complex.I :=
      funext fun x => Complex.ext (by simp [hZM]) (by simp [hZM])
    rw [this]
    fun_prop
  have hZ0 : ∀ x ∈ strip r, Z x ≠ 0 := fun x hx h0 => by
    rw [hZ, Complex.ext_iff] at h0
    have e1 : θ₁ x = θ₁ (1, a) := sub_eq_zero.1 h0.1
    have e2 : θ₂ x = θ₂ (1, b) := sub_eq_zero.1 h0.2
    exact hne _ (hpA hx) ((hθ₁g x hx).symm.trans (e1 ▸ hκ₁)) ((hθ₂g x hx).symm.trans (e2 ▸ hκ₂))
  have hshift : ∀ (x : ℝ) (n : ℤ), Circle.exp (x + n * (2 * π)) = Circle.exp x := fun x n =>
    Circle.exp_eq_exp.2 ⟨n, rfl⟩
  have hZM0 : ∀ w ∈ closedBall (0 : ℂ) 1, ZM w ≠ 0 := fun w hw h0 => by
    rw [hZM, Complex.ext_iff] at h0
    have e1 : M₁ w + n₁ * (2 * π) = θ₁ (1, a) := sub_eq_zero.1 h0.1
    have e2 : M₂ w + n₂ * (2 * π) = θ₂ (1, b) := sub_eq_zero.1 h0.2
    refine hneG w hw ?_ ?_
    · rw [← hM₁G w hw, ← hshift _ n₁, e1, hκ₁]
    · rw [← hM₂G w hw, ← hshift _ n₂, e2, hκ₂]
  have hfc := continuousOn_circleExp_arg hZc hZ0
  obtain ⟨A, hA, hAf⟩ := exists_lift_convex hSc hfc
  have hperA := periodic_of_extend hρ hρr hlog
    (f := fun x => Circle.exp (Z x).arg) (fun x hx => by simp [hZ, hper₁ x hx, hper₂ x hx])
    (continuousOn_circleExp_arg hZMc hZM0) hαc hαρ'
    (fun t => by
      have e1 := hn₁ t
      have e2 := hn₂ t
      have : ZM (Circle.exp t) = Z (‖ρ (Circle.exp t)‖, α t) := Complex.ext
        (show M₁ (Circle.exp t) + n₁ * (2 * π) - θ₁ (1, a) =
          θ₁ (‖ρ (Circle.exp t)‖, α t) - θ₁ (1, a) by linarith)
        (show M₂ (Circle.exp t) + n₂ * (2 * π) - θ₂ (1, b) =
          θ₂ (‖ρ (Circle.exp t)‖, α t) - θ₂ (1, b) by linarith)
      exact congrArg (fun z => Circle.exp z.arg) this) hA hAf
  -- the signs on the outer circle
  have hline : Continuous fun t : ℝ => ((1, t) : ℝ × ℝ) := by fun_prop
  have hθ₁c : Continuous fun t => θ₁ (1, t) :=
    continuousOn_univ.1 (hθ₁.comp hline.continuousOn fun t _ => h1S t)
  have hθ₂c : Continuous fun t => θ₂ (1, t) :=
    continuousOn_univ.1 (hθ₂.comp hline.continuousOn fun t _ => h1S t)
  obtain ⟨hc₁, σ, hσ, hσ₁, hσ₂⟩ := exists_sides (g := fun t => g₁ (Circle.exp t)) hθ₁c
    (fun t => by simpa [hp1] using hθ₁g _ (h1S t)) (hab.trans hbc) (hcd.trans hda)
    (fun t => hper₁ _ (h1S t)) h₁a h₁c h₁ hx₁
  obtain ⟨hd₂, τ, hτ, hτ₁, hτ₂⟩ := exists_sides (g := fun t => g₂ (Circle.exp t)) hθ₂c
    (fun t => by simpa [hp1] using hθ₂g _ (h1S t)) (hbc.trans hcd) (by linarith)
    (fun t => hper₂ _ (h1S t)) h₂b h₂d h₂ hx₂
  have hya : τ * (θ₂ (1, a) - θ₂ (1, b)) < 0 := by
    have := hτ₂ (a + 2 * π) ⟨hda, by linarith⟩
    rwa [show θ₂ (1, a + 2 * π) = θ₂ (1, a) from hper₂ _ (h1S a)] at this
  have hyc : 0 < τ * (θ₂ (1, c) - θ₂ (1, b)) := hτ₁ c ⟨hbc, hcd⟩
  have hperiod : A (1, a + 2 * π) = A (1, a) := hperA _ (h1S a)
  -- half a turn on each interval
  have hhalf : ∀ {u v ν : ℝ}, (ν = 1 ∨ ν = -1) → u ≤ v →
      (∀ t ∈ Icc u v, 0 ≤ ν * (θ₁ (1, t) - θ₁ (1, a))) →
      A (1, v) - A (1, u) = ((ν : ℂ) * Z (1, v)).arg - ((ν : ℂ) * Z (1, u)).arg := by
    intro u v ν hν huv hpos
    have hν0 : (ν : ℂ) ≠ 0 := by rcases hν with rfl | rfl <;> norm_num
    have hslit : ∀ t ∈ Icc u v, (ν : ℂ) * Z (1, t) ∈ Complex.slitPlane := fun t ht => by
      rcases (hpos t ht).lt_or_eq with h | h
      · exact Complex.mem_slitPlane_iff.2 (.inl (by simpa [hZ] using h))
      · refine Complex.mem_slitPlane_iff.2 (.inr fun him => ?_)
        exact mul_ne_zero hν0 (hZ0 _ (h1S t)) (Complex.ext (by simpa [hZ] using h.symm) him)
    have hargc : ContinuousOn (fun t => ((ν : ℂ) * Z (1, t)).arg) (Icc u v) := fun t ht =>
      ContinuousWithinAt.comp (g := Complex.arg) (t := univ)
        (Complex.continuousAt_arg (hslit t ht)).continuousWithinAt
        ((continuousOn_const.mul (hZc.comp hline.continuousOn fun t _ => h1S t)) t ht)
        (mapsTo_univ _ _)
    have key : ∀ t ∈ Icc u v, Circle.exp (A (1, t) + if ν = 1 then 0 else π) =
        Circle.exp ((ν : ℂ) * Z (1, t)).arg := fun t _ => by
      refine Circle.ext ?_
      rw [Circle.exp_add, Circle.coe_mul, show Circle.exp (A (1, t)) = _ from hAf _ (h1S t)]
      simp only [Circle.coe_exp]
      have hz := hZ0 _ (h1S t)
      have e1 := Complex.norm_mul_exp_arg_mul_I (Z (1, t))
      have e2 := Complex.norm_mul_exp_arg_mul_I ((ν : ℂ) * Z (1, t))
      have hn : ((‖Z (1, t)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      refine mul_left_cancel₀ hn ?_
      rcases hν with rfl | rfl
      · simp at e2 ⊢
      · norm_num at e2 ⊢
        linear_combination -e2
    obtain ⟨a₀, ha₀⟩ := exists_sub_eq_const_of_circleLift isPreconnected_Icc
      ((hA.comp hline.continuousOn fun t _ => h1S t).add continuousOn_const) hargc key
      (fun t _ => rfl)
    have e1 := ha₀ u (left_mem_Icc.2 huv)
    have e2 := ha₀ v (right_mem_Icc.2 huv)
    simp only [Pi.add_apply, Function.comp_apply] at e1 e2
    linarith
  have hI : ∀ {ν y : ℝ}, (0 < ν * y → ((ν : ℂ) * (⟨0, y⟩ : ℂ)).arg = π / 2) ∧
      (ν * y < 0 → ((ν : ℂ) * (⟨0, y⟩ : ℂ)).arg = -(π / 2)) := fun {ν y} =>
    ⟨fun h => Complex.arg_eq_pi_div_two_iff.2 ⟨by simp, by simpa using h⟩,
      fun h => Complex.arg_eq_neg_pi_div_two_iff.2 ⟨by simp, by simpa using h⟩⟩
  have hend : ∀ t, θ₁ (1, t) = θ₁ (1, a) → Z (1, t) = ⟨0, θ₂ (1, t) - θ₂ (1, b)⟩ := fun t ht => by
    simp [hZ, ht]
  have h1 := hhalf (u := a) (v := c) (ν := σ) hσ (hab.trans hbc).le fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp
    · rcases ht.2.eq_or_lt with rfl | h'
      · simp [hc₁]
      · exact (hσ₁ t ⟨h, h'⟩).le
  have h2 := hhalf (u := c) (v := a + 2 * π) (ν := -σ) (by rcases hσ with rfl | rfl <;> simp)
    (hcd.trans hda).le fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [hc₁]
    · rcases ht.2.eq_or_lt with rfl | h'
      · simp [show θ₁ (1, a + 2 * π) = θ₁ (1, a) from hper₁ _ (h1S a)]
      · linarith [hσ₂ t ⟨h, h'⟩]
  rw [hend c hc₁, hend a rfl] at h1
  rw [hend c hc₁, hend (a + 2 * π) (hper₁ _ (h1S a)),
    show θ₂ (1, a + 2 * π) = θ₂ (1, a) from hper₂ _ (h1S a), hperiod] at h2
  have hyac : (σ * (θ₂ (1, c) - θ₂ (1, b)) < 0 ∧ 0 < σ * (θ₂ (1, a) - θ₂ (1, b))) ∨
      (0 < σ * (θ₂ (1, c) - θ₂ (1, b)) ∧ σ * (θ₂ (1, a) - θ₂ (1, b)) < 0) := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact .inr ⟨hyc, hya⟩
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨hyc, hya⟩
  rcases hyac with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [hI.2 e1, hI.1 e2] at h1
    rw [hI.2 (show -σ * (θ₂ (1, a) - θ₂ (1, b)) < 0 by linarith),
      hI.1 (show 0 < -σ * (θ₂ (1, c) - θ₂ (1, b)) by linarith)] at h2
    linarith [Real.pi_pos]
  · rw [hI.1 e1, hI.2 e2] at h1
    rw [hI.1 (show 0 < -σ * (θ₂ (1, a) - θ₂ (1, b)) by linarith),
      hI.2 (show -σ * (θ₂ (1, c) - θ₂ (1, b)) < 0 by linarith)] at h2
    linarith [Real.pi_pos]

/-- The rim of a disc round the origin has no continuous angle. -/
theorem not_exists_angle_of_isDiscMap {p : ℂ → ℂ} (hp : IsDiscMap p)
    (h0 : (0 : ℂ) ∈ p '' ball 0 1) :
    ¬ ∃ L : ℂ → ℝ, ContinuousOn L (sphere 0 1) ∧
      ∀ w ∈ sphere (0 : ℂ) 1, Circle.exp (L w) = Circle.exp (p w).arg := by
  classical
  rintro ⟨L, hL, hLp⟩
  obtain ⟨L', hL'⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := (0 : ℂ)) (ε := 1))
    (⟨(sphere (0 : ℂ) 1).domRestrict L, continuousOn_iff_continuous_domRestrict.1 hL⟩ :
      C(sphere (0 : ℂ) 1, ℝ))
  have hLS : ∀ w ∈ sphere (0 : ℂ) 1, L' w = L w := fun w hw =>
    DFunLike.congr_fun hL' ⟨w, hw⟩
  obtain ⟨M, hM⟩ := hp.isCompact_image.isBounded.subset_closedBall 0
  set M' := max M 0 + 1
  have hMlt : M < M' := by linarith [le_max_left M 0]
  have hM'pos : 0 < M' := by linarith [le_max_right M 0]
  have hopen := hp.isOpen_image_ball hasPlaneCharts_plane
  set K := Function.invFunOn p (closedBall (0 : ℂ) 1)
  -- the angle spreads over the plane
  set f : ℂ → Circle := fun z =>
    if z ∈ p '' closedBall 0 1 then Circle.exp (L' (K z)) else Circle.exp z.arg
  have hfB : EqOn f (fun z => Circle.exp z.arg) (closedBall 0 M' \ p '' ball 0 1) := fun z hz => by
    by_cases h : z ∈ p '' closedBall 0 1
    · obtain ⟨w, hw, rfl⟩ := h
      have hws : w ∈ sphere (0 : ℂ) 1 := by
        rw [← ball_union_sphere] at hw
        exact hw.resolve_left fun hb => hz.2 (mem_image_of_mem p hb)
      simp only [f, if_pos (mem_image_of_mem p (sphere_subset_closedBall hws)), K,
        hp.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hws), hLS w hws, hLp w hws]
    · simp only [f, if_neg h]
  have hf : ContinuousOn f (closedBall 0 M') := by
    have hU : closedBall (0 : ℂ) M' =
        p '' closedBall 0 1 ∪ closedBall 0 M' \ p '' ball 0 1 := by
      refine Subset.antisymm (fun z hz => ?_)
        (union_subset (hM.trans (closedBall_subset_closedBall hMlt.le)) sdiff_subset)
      exact (em (z ∈ p '' ball 0 1)).imp (fun h => image_mono ball_subset_closedBall h)
        fun h => ⟨hz, h⟩
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hp.isCompact_image.isClosed
      (isClosed_closedBall.sdiff hopen)
    · exact (Circle.exp.continuous.comp L'.continuous |>.comp_continuousOn
        (continuousOn_invFunOn (isCompact_closedBall _ _) hp.continuousOn hp.injOn)).congr
          fun z hz => by simp only [f, if_pos hz, Function.comp_apply, K]
    · exact (continuousOn_circleExp_arg continuousOn_id fun z hz h => hz.2 (h.symm ▸ h0)).congr hfB
  obtain ⟨θ, hθ, hθf⟩ := exists_lift_convex (convex_closedBall (0 : ℂ) M') hf
  set e : ℝ → ℂ := fun t => (M' : ℂ) * Circle.exp t
  have hen : ∀ t, ‖e t‖ = M' := fun t => by simp [e, abs_of_pos hM'pos]
  have hem : ∀ t, e t ∈ closedBall (0 : ℂ) M' := fun t => mem_closedBall_zero_iff.2 (hen t).le
  have hfe : ∀ t, f (e t) = Circle.exp t := fun t => by
    have hne : e t ∉ p '' closedBall 0 1 := fun h =>
      hMlt.not_ge ((hen t).ge.trans (mem_closedBall_zero_iff.1 (hM h)))
    simp only [f, if_neg hne]
    refine Circle.ext ?_
    have h1 := Complex.norm_mul_exp_arg_mul_I (e t)
    rw [hen] at h1
    simpa [e, hM'pos.ne'] using h1
  obtain ⟨n, hn⟩ := exists_int_sub (S := univ) (θ := fun t => θ (e t)) (θ' := id)
    (g := fun t => Circle.exp t) isPreconnected_univ
    (hθ.comp (by fun_prop : Continuous e).continuousOn fun t _ => hem t) continuousOn_id
    (fun t _ => by rw [hθf _ (hem t), hfe]) fun t _ => rfl
  have e0 := hn 0 trivial
  have e1 := hn (2 * π) trivial
  rw [show e (2 * π) = e 0 by simp [e]] at e1
  simp only [id] at e0 e1
  linarith [pi_pos]

/-- A phase that extends over a disc separates on it the two sides of its crossings: a connected
part of the disc without crossings does not reach both. -/
theorem not_connected_across_of_extend {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {ρ : ℂ → ℂ}
    (hρ : ContinuousOn ρ (sphere 0 1)) (hρr : ∀ w ∈ sphere (0 : ℂ) 1, ‖ρ w‖ ∈ Icc r 1)
    (hlog : ¬ ∃ L : ℂ → ℝ, ContinuousOn L (sphere 0 1) ∧
      ∀ w ∈ sphere (0 : ℂ) 1, Circle.exp (L w) = Circle.exp (ρ w).arg)
    {g G : ℂ → Circle} (hg : ContinuousOn g (closedBall 0 1 \ ball 0 r))
    (hG : ContinuousOn G (closedBall 0 1)) (he : ∀ w ∈ sphere (0 : ℂ) 1, G w = g (ρ w))
    {a t c t' : ℝ} (hat : a < t) (htc : t < c) (hct : c < t') (hta : t' < a + 2 * π)
    (ha : g (Circle.exp a) = Circle.exp π) (hc : g (Circle.exp c) = Circle.exp π)
    (h₁ : ∀ u ∈ Ioo a c ∪ Ioo c (a + 2 * π), g (Circle.exp u) ≠ Circle.exp π)
    (hx : ∃ ε : ℝ, ∀ᶠ u in 𝓝 a, u ≠ a → 0 < ε * (u - a) * (g (Circle.exp u) : ℂ).im)
    (hseg : ∀ u ∈ ({t, t'} : Set ℝ), ∀ x ∈ Icc r 1,
      g ((x : ℂ) * Circle.exp u) ≠ Circle.exp π)
    {C : Set ℂ} (hC : IsPreconnected C) (hCb : C ⊆ closedBall 0 1)
    (hCG : ∀ w ∈ C, G w ≠ Circle.exp π)
    (hCt : ∀ u ∈ ({t, t'} : Set ℝ), ∀ w ∈ sphere (0 : ℂ) 1,
      Circle.exp (ρ w).arg = Circle.exp u → w ∈ C) :
    False := by
  have hexpc : Continuous fun t : ℝ => (Circle.exp t : ℂ) := by fun_prop
  have hsph : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hρ0 : ∀ w ∈ sphere (0 : ℂ) 1, ρ w ≠ 0 := fun w hw =>
    norm_pos_iff.1 (hr.trans_le (hρr w hw).1)
  set p : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) * Circle.exp x.2 with hp
  have hpA : MapsTo p (strip r) (closedBall 0 1 \ ball 0 r) := fun x hx => by
    have : ‖p x‖ = x.1 := by simp [hp, abs_of_nonneg (hr.le.trans hx.1.1)]
    exact ⟨mem_closedBall_zero_iff.2 (this.le.trans hx.1.2),
      fun h => absurd (this ▸ mem_ball_zero_iff.1 h) hx.1.1.not_gt⟩
  have hpper : ∀ x : ℝ × ℝ, p (x.1, x.2 + 2 * π) = p x := fun x => by
    show (x.1 : ℂ) * Circle.exp (x.2 + 2 * π) = _
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨α, hα, hαρ⟩ := exists_lift_convex convex_univ
    (continuousOn_circleExp_arg (S := (univ : Set ℝ)) (hρ.comp_continuous hexpc hsph).continuousOn
      fun t _ => hρ0 _ (hsph t))
  have hαc : Continuous α := continuousOn_univ.1 hα
  have hαρ' : ∀ t, Circle.exp (α t) = Circle.exp (ρ (Circle.exp t)).arg :=
    fun t => hαρ t trivial
  have hpρ : ∀ t, p (‖ρ (Circle.exp t)‖, α t) = ρ (Circle.exp t) := fun t => by
    show (‖ρ (Circle.exp t)‖ : ℂ) * (Circle.exp (α t) : ℂ) = _
    rw [hαρ' t]
    exact (congrArg _ (Circle.coe_exp _)).trans (Complex.norm_mul_exp_arg_mul_I _)
  have hSc : Convex ℝ (strip r) := (convex_Icc r 1).prod convex_univ
  obtain ⟨θ, hθ, hθg⟩ := exists_lift_convex hSc
    (hg.comp (by fun_prop : Continuous p).continuousOn hpA)
  have hper := periodic_of_extend hρ hρr hlog (fun x _ => congrArg g (hpper x)) hG hαc hαρ'
    (fun t => (he _ (hsph t)).trans (congrArg g (hpρ t).symm)) hθ hθg
  obtain ⟨M, hM, hMG⟩ := exists_lift_convex (convex_closedBall (0 : ℂ) 1) hG
  have hcurve : ∀ t, ((‖ρ (Circle.exp t)‖, α t) : ℝ × ℝ) ∈ strip r :=
    fun t => ⟨hρr _ (hsph t), trivial⟩
  obtain ⟨n, hn⟩ := exists_int_sub (S := univ) (θ := fun t => θ (‖ρ (Circle.exp t)‖, α t))
    (θ' := fun t => M (Circle.exp t)) (g := fun t => G (Circle.exp t)) isPreconnected_univ
    (hθ.comp ((continuousOn_univ.1 ((hρ.comp hexpc.continuousOn fun t _ => hsph t).norm)).prodMk
      hαc).continuousOn fun t _ => hcurve t)
    (hM.comp hexpc.continuousOn fun t _ => sphere_subset_closedBall (hsph t))
    (fun t _ => by rw [hθg _ (hcurve t), Function.comp_apply, hpρ, he _ (hsph t)])
    fun t _ => hMG _ (sphere_subset_closedBall (hsph t))
  have h1S : ∀ t, ((1, t) : ℝ × ℝ) ∈ strip r := fun t => ⟨⟨hr1, le_rfl⟩, trivial⟩
  have hp1 : ∀ t, p (1, t) = Circle.exp t := fun t => by simp [hp]
  obtain ⟨-, σ, hσ, hσ₁, hσ₂⟩ := exists_sides (g := fun t => g (Circle.exp t))
    (continuousOn_univ.1 (hθ.comp (by fun_prop : Continuous fun t : ℝ => ((1, t) : ℝ × ℝ)
      ).continuousOn fun t _ => h1S t))
    (fun t => by simpa [hp1] using hθg _ (h1S t)) (hat.trans htc) (hct.trans hta)
    (fun t => hper _ (h1S t)) ha hc h₁ hx
  -- the rim reaches each ray
  have hdir : ∀ z : ℂ, z ≠ 0 → (Circle.exp z.arg : ℂ) = z / ‖z‖ := fun z hz => by
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Circle.coe_exp]
    linear_combination Complex.norm_mul_exp_arg_mul_I z
  have hray : ∀ u : ℝ, ∃ w ∈ sphere (0 : ℂ) 1, Circle.exp (ρ w).arg = Circle.exp u := by
    intro u
    by_contra! hu
    set k : ℂ := ((Circle.exp (-(u + π)) : Circle) : ℂ)
    have hk : ∀ z : ℂ, z * k * Circle.exp (u + π) = z := fun z => by
      rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
      simp
    refine hlog ⟨fun w => (ρ w * k).arg + (u + π), fun w hw => ?_, fun w hw => ?_⟩
    · refine (ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (Complex.continuousAt_arg ?_) ((hρ w hw).mul continuousWithinAt_const)).add
          continuousWithinAt_const
      refine Complex.mem_slitPlane_iff.2 ?_
      show 0 < (ρ w * k).re ∨ (ρ w * k).im ≠ 0
      by_contra! hneg
      refine hu w hw (Circle.ext ?_)
      have hn : ‖ρ w * k‖ = ‖ρ w‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
      have h2 : ρ w * k = ((-‖ρ w‖ : ℝ) : ℂ) := by
        refine Complex.ext ?_ (by simpa using hneg.2)
        rw [← hn, Complex.ofReal_re, ← Complex.abs_re_eq_norm.2 hneg.2, abs_of_nonpos hneg.1,
          neg_neg]
      have h3 := hk (ρ w)
      rw [h2, Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I] at h3
      push_cast at h3
      have hn0 : ((‖ρ w‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hρ0 w hw))
      rw [hdir _ (hρ0 w hw), div_eq_iff hn0]
      simp at h3
      rw [Circle.coe_exp]; linear_combination -h3
    · refine Circle.ext ?_
      rw [Circle.exp_add, Circle.coe_mul, hdir _ (hρ0 w hw),
        hdir _ (mul_ne_zero (hρ0 w hw) (Circle.coe_ne_zero _)), div_mul_eq_mul_div, hk]
      simp
  set κ := θ (1, a)
  have hκg : Circle.exp κ = Circle.exp π := by rw [hθg _ (h1S a), Function.comp_apply, hp1, ha]
  have hshift : ∀ (x : ℝ) (m : ℤ), Circle.exp (x + m * (2 * π)) = Circle.exp x := fun x m =>
    Circle.exp_eq_exp.2 ⟨m, rfl⟩
  -- the values along the radii and on the part are one interval without the crossing
  set f₀ := fun w => M w + n * (2 * π)
  have hval : ∀ u ∈ ({t, t'} : Set ℝ), ∃ w ∈ C,
      f₀ w ∈ (fun x => θ (x, u)) '' Icc r 1 := by
    intro u hu
    obtain ⟨w, hw, hwu⟩ := hray u
    refine ⟨w, hCt u hu w hw hwu, ‖ρ w‖, hρr w hw, ?_⟩
    have hexp : (Circle.exp w.arg : ℂ) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rw [mem_sphere_zero_iff_norm.1 hw, Complex.ofReal_one, one_mul] at this
      exact (Circle.coe_exp _).trans this
    have e1 := hn w.arg trivial
    simp only [hexp] at e1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (α w.arg) = Circle.exp u by
      rw [hαρ', hexp, hwu])
    have hP : Function.Periodic (fun v => θ (‖ρ w‖, v)) (2 * π) := fun v =>
      hper (‖ρ w‖, v) ⟨hρr w hw, trivial⟩
    have e2 : θ (‖ρ w‖, α w.arg) = θ (‖ρ w‖, u) := by rw [hm]; exact hP.int_mul m u
    show θ (‖ρ w‖, u) = M w + n * (2 * π)
    linarith
  obtain ⟨w₁, hw₁, hv₁⟩ := hval t (by simp)
  obtain ⟨w₂, hw₂, hv₂⟩ := hval t' (by simp)
  set ray := fun u => (fun x => θ (x, u)) '' Icc r 1
  have hrc : ∀ u, IsPreconnected (ray u) := fun u => isPreconnected_Icc.image _
    (hθ.comp (by fun_prop : Continuous fun x : ℝ => (x, u)).continuousOn
      fun x hx => ⟨hx, trivial⟩)
  set V := ray t ∪ f₀ '' C ∪ ray t'
  have hVc : IsPreconnected V :=
    ((hrc t).union _ hv₁ (mem_image_of_mem f₀ hw₁)
      (hC.image f₀ ((hM.mono hCb).add continuousOn_const))).union _
        (.inr (mem_image_of_mem f₀ hw₂)) hv₂ (hrc t')
  have hnot : κ ∉ V := by
    rintro ((⟨x, hx, hxκ⟩ | ⟨w, hw, hwκ⟩) | ⟨x, hx, hxκ⟩)
    · refine hseg t (by simp) x hx ?_
      rw [← hκg, ← hxκ, hθg _ ⟨hx, trivial⟩]
      rfl
    · refine hCG w hw ?_
      rw [← hκg, ← hwκ, hshift, hMG w (hCb hw)]
    · refine hseg t' (by simp) x hx ?_
      rw [← hκg, ← hxκ, hθg _ ⟨hx, trivial⟩]
      rfl
  have hmt : θ (1, t) ∈ V := .inl (.inl ⟨1, ⟨hr1, le_rfl⟩, rfl⟩)
  have hmt' : θ (1, t') ∈ V := .inr ⟨1, ⟨hr1, le_rfl⟩, rfl⟩
  have e1 := hσ₁ t ⟨hat, htc⟩
  have e2 := hσ₂ t' ⟨hct, hta⟩
  simp only [Function.comp_apply] at e1 e2
  rcases hσ with rfl | rfl
  · exact hnot (hVc.Icc_subset hmt' hmt ⟨by linarith, by linarith⟩)
  · exact hnot (hVc.Icc_subset hmt hmt' ⟨by linarith, by linarith⟩)

end Canon

end
