import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Half a turn of the secants of an embedding of the plane

For an embedding `g` near `0` that preserves orientation, the secant from `g w` to
`g (w + ρ exp (θ i))` has a continuous logarithm in the distance, the angle and the point. Turning
by `π` and exchanging the ends adds `π i`: twice that is the full turn of a small circle, which is
one by the local degree.

## Main results

* `Canon.StringNet.PlanarWords.exists_secantLog`: the logarithm with this normalisation.
-/

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace Canon.StringNet.PlanarWords

/-- On a convex open set a function that vanishes nowhere has a continuous logarithm. -/
theorem exists_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty) {g : E → ℂ} (hg : ContinuousOn g U)
    (h0 : ∀ x ∈ U, g x ≠ 0) :
    ∃ L : E → ℂ, ContinuousOn L U ∧ ∀ x ∈ U, Complex.exp (L x) = g x := by
  have := hc.contractibleSpace hne
  have hs : IsSimplyConnected U := SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, hL'⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hU hg
    (by rintro ⟨x, hx, e⟩; exact h0 x hx e)
  exact ⟨L, hL, hL'⟩

/-- Two continuous logarithms of one function on a connected set differ by a constant. -/
theorem sub_eq_of_exp_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f g : X → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, Complex.exp (f x) = Complex.exp (g x)) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    f x - g x = f y - g y := by
  let k : X → ℝ := fun z => ((f z - g z) / (2 * π * I)).re
  have hk : ContinuousOn k s :=
    continuous_re.comp_continuousOn ((hf.sub hg).div_const _)
  have hint : ∀ z ∈ s, ∃ n : ℤ, f z - g z = n * (2 * π * I) ∧ k z = n := fun z hz => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (h z hz)
    refine ⟨n, by rw [hn]; ring, ?_⟩
    simp only [k]
    rw [hn, add_sub_cancel_left, mul_div_assoc, div_self two_pi_I_ne_zero, mul_one]
    simp
  obtain ⟨m, hm, hm'⟩ := hint x hx
  obtain ⟨n, hn, hn'⟩ := hint y hy
  rw [hm, hn]
  suffices m = n by rw [this]
  by_contra hne
  wlog hlt : m < n generalizing x y m n
  · exact this hy hx n hn hn' m hm hm' (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨z, hz, hzk⟩ := hs.intermediate_value hx hy hk
    (show (m : ℝ) + 1 / 2 ∈ Icc (k x) (k y) from ⟨by rw [hm']; linarith, by
      rw [hn']
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      linarith⟩)
  obtain ⟨p, -, hp⟩ := hint z hz
  rw [hp] at hzk
  have h1 : ((m : ℤ) : ℝ) < p := by linarith
  have h2 : ((p : ℤ) : ℝ) < (m + 1 : ℤ) := by push_cast; linarith
  have := Int.cast_lt.1 h1
  have := Int.cast_lt.1 h2
  omega

/-- The point at distance `x.1` and angle `x.2.1` from `x.2.2`. -/
def polarPoint (x : ℝ × ℝ × ℂ) : ℂ :=
  x.2.2 + x.1 * Complex.exp (x.2.1 * I)

theorem continuous_polarPoint : Continuous polarPoint := by
  unfold polarPoint; fun_prop

theorem norm_polarPoint_le (x : ℝ × ℝ × ℂ) : ‖polarPoint x‖ ≤ ‖x.2.2‖ + |x.1| := by
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_exp_ofReal_mul_I]

theorem polarPoint_add_pi (r θ : ℝ) (w : ℂ) :
    polarPoint (r, θ + π, polarPoint (r, θ, w)) = w := by
  simp [polarPoint, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]

/-- The secant from `g w` to `g` of the point at the given distance and angle from `w`. -/
def secant (g : ℂ → ℂ) (x : ℝ × ℝ × ℂ) : ℂ :=
  g (polarPoint x) - g x.2.2

/-- The distances, angles and points for radius `r`. -/
def secantDomain (r : ℝ) : Set (ℝ × ℝ × ℂ) :=
  Ioo 0 (3 * r) ×ˢ (univ ×ˢ ball (0 : ℂ) (3 * r))

/-- The secants of an orientation-preserving embedding have a continuous logarithm in which half
a turn is `π i`. -/
theorem exists_secantLog {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (closedBall 0 R)) (hi : InjOn g (closedBall 0 R))
    (ho : IsPlaneOrientationPreservingAt g 0) :
    ∃ r > 0, 6 * r ≤ R ∧ ∃ L : ℝ × ℝ × ℂ → ℂ, ContinuousOn L (secantDomain r) ∧
      (∀ x ∈ secantDomain r, Complex.exp (L x) = secant g x) ∧
      ∀ θ : ℝ, ∀ w ∈ ball (0 : ℂ) (2 * r),
        L (r, θ + π, polarPoint (r, θ, w)) = L (r, θ, w) + π * I := by
  set e := Complex.orthonormalBasisOneI.repr with he
  have ho' : HasLocalClass (e ∘ g ∘ e.symm) (e 0) (sphereToPunctured 2) := ho
  obtain ⟨r, ⟨G, hG, hG'⟩, hr⟩ :=
    (ho'.and (Ioo_mem_nhdsGT (show (0 : ℝ) < R / 6 by positivity))).exists
  refine ⟨r, hr.1, by linarith [hr.2], ?_⟩
  have hmaps : ∀ x ∈ secantDomain r, polarPoint x ∈ closedBall (0 : ℂ) R ∧
      x.2.2 ∈ closedBall (0 : ℂ) R := fun x hx => by
    obtain ⟨h1, -, h2⟩ := hx
    rw [mem_ball_zero_iff] at h2
    simp only [mem_closedBall_zero_iff]
    have := norm_polarPoint_le x
    rw [abs_of_pos h1.1] at this
    exact ⟨by linarith [h1.2, hr.2, hr.1], by linarith [hr.2, hr.1]⟩
  obtain ⟨L, hL, hL'⟩ := exists_log (U := secantDomain r)
    (isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball))
    ((convex_Ioo _ _).prod (convex_univ.prod (convex_ball _ _)))
    ⟨(r, 0, 0), ⟨hr.1, by linarith [hr.1]⟩, trivial, mem_ball_self (by linarith [hr.1])⟩
    (g := secant g)
    ((hc.comp continuous_polarPoint.continuousOn fun x hx => (hmaps x hx).1).sub
      (hc.comp (continuous_snd.comp continuous_snd).continuousOn fun x hx => (hmaps x hx).2))
    (fun x hx h => by
      have hp := hi (hmaps x hx).1 (hmaps x hx).2 (sub_eq_zero.1 h)
      exact hx.1.1.ne' (by simpa [polarPoint, Complex.exp_ne_zero] using hp))
  refine ⟨L, hL, hL', ?_⟩
  -- the constant by which turning half round adds
  set D : Set (ℝ × ℂ) := univ ×ˢ ball (0 : ℂ) (2 * r)
  have hD₀ : ∀ p ∈ D, (r, p.1, p.2) ∈ secantDomain r := fun p hp =>
    ⟨⟨hr.1, by linarith [hr.1]⟩, trivial, ball_subset_ball (by linarith [hr.1]) hp.2⟩
  have hD₁ : ∀ p ∈ D, (r, p.1 + π, polarPoint (r, p.1, p.2)) ∈ secantDomain r := fun p hp => by
    refine ⟨⟨hr.1, by linarith [hr.1]⟩, trivial, mem_ball_zero_iff.2 ?_⟩
    have h1 := norm_polarPoint_le (r, p.1, p.2)
    have h2 := mem_ball_zero_iff.1 hp.2
    simp only [abs_of_pos hr.1] at h1
    linarith
  have hhalf : ∀ p ∈ D, ∀ q ∈ D,
      L (r, p.1 + π, polarPoint (r, p.1, p.2)) - L (r, p.1, p.2) =
        L (r, q.1 + π, polarPoint (r, q.1, q.2)) - L (r, q.1, q.2) := fun p hp q hq => by
    have := sub_eq_of_exp_eq (s := D) (isPreconnected_univ.prod (convex_ball _ _).isPreconnected)
      (f := fun p => L (r, p.1 + π, polarPoint (r, p.1, p.2)))
      (g := fun p => L (r, p.1, p.2) + π * I)
      (hL.comp (by unfold polarPoint; fun_prop) hD₁)
      ((hL.comp (by fun_prop) hD₀).add continuousOn_const)
      (fun p hp => by
        rw [hL' _ (hD₁ p hp), Complex.exp_add, hL' _ (hD₀ p hp), Complex.exp_pi_mul_I]
        simp only [secant, polarPoint_add_pi]
        ring) hp hq
    linear_combination this
  -- the full turn of the small circle
  let u : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun θ =>
    ⟨e (Complex.exp (θ * I)), by simp [Complex.norm_exp_ofReal_mul_I]⟩
  have hu : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    exact e.continuous.comp (by fun_prop)
  have huper : ∀ θ, u (θ + 2 * π) = u θ := fun θ => Subtype.ext <| by
    show e _ = e _
    congr 1
    rw [ofReal_add, add_mul, Complex.exp_add]
    simp [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring]
  obtain ⟨H⟩ := hG'
  let Φ : ℝ × ℝ → ℂ := fun p => e.symm (H (projIcc 0 1 zero_le_one p.1, u p.2) : EuclideanSpace ℝ
      (Fin 2))
  have hΦ : Continuous Φ := e.symm.continuous.comp (continuous_subtype_val.comp
    (H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk (hu.comp continuous_snd))))
  obtain ⟨M, hM, hM'⟩ := exists_log isOpen_univ convex_univ univ_nonempty hΦ.continuousOn
    fun p _ h => (H (projIcc 0 1 zero_le_one p.1, u p.2)).2
      (by simpa [Φ] using h)
  have hM0 : ∀ θ, Φ (0, θ) = secant g (r, θ, 0) := fun θ => by
    simp only [Φ, projIcc_left]
    rw [show ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)) = (0 : unitInterval) from rfl,
      H.apply_zero, hG]
    simp [u, secant, polarPoint]
  have hM1 : ∀ θ, Φ (1, θ) = Complex.exp (θ * I) := fun θ => by
    simp only [Φ, projIcc_right]
    rw [show ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)) = (1 : unitInterval) from rfl,
      H.apply_one]
    simp [u, sphereToPunctured]
  have hMc : ∀ a : ℝ, ContinuousOn (fun θ => M (a, θ)) univ := fun a =>
    hM.comp (by fun_prop) (mapsTo_univ _ _)
  have e1 : M (1, 2 * π) - M (1, 0) = 2 * π * I := by
    have := sub_eq_of_exp_eq (isPreconnected_univ (α := ℝ)) (hMc 1)
      (g := fun θ : ℝ => θ * I) (by fun_prop)
      (fun θ _ => by rw [hM' _ trivial, hM1]) (mem_univ (2 * π)) (mem_univ 0)
    push_cast at this
    linear_combination this
  have e2 : M (0, 2 * π) - M (0, 0) = M (1, 2 * π) - M (1, 0) :=
    sub_eq_of_exp_eq (isPreconnected_univ (α := ℝ)) (f := fun a => M (a, 2 * π))
      (g := fun a => M (a, 0)) (hM.comp (by fun_prop) (mapsTo_univ _ _))
      (hM.comp (by fun_prop) (mapsTo_univ _ _))
      (fun a _ => by
        rw [hM' _ trivial, hM' _ trivial]
        simp only [Φ]
        rw [show u (2 * π) = u 0 by simpa using huper 0]) (mem_univ _) (mem_univ _)
  have hin : ∀ θ : ℝ, ((θ, (0 : ℂ)) : ℝ × ℂ) ∈ D := fun θ =>
    ⟨trivial, mem_ball_self (by linarith [hr.1])⟩
  have e3 : M (0, 2 * π) - L (r, 2 * π, 0) = M (0, 0) - L (r, 0, 0) :=
    sub_eq_of_exp_eq (isPreconnected_univ (α := ℝ)) (hMc 0)
      (g := fun θ => L (r, θ, 0))
      (hL.comp (by fun_prop) fun θ _ => hD₀ (θ, 0) (hin θ))
      (fun θ _ => by rw [hM' _ trivial, hM0, hL' _ (hD₀ (θ, 0) (hin θ))]) (mem_univ _) (mem_univ _)
  have hpD : (π, polarPoint (r, 0, 0)) ∈ D := ⟨trivial, mem_ball_zero_iff.2
    (lt_of_le_of_lt (norm_polarPoint_le _) (by simp [abs_of_pos hr.1]; linarith [hr.1]))⟩
  have e4 := hhalf (π, polarPoint (r, 0, 0)) hpD (0, 0) (hin 0)
  have hp0 : polarPoint (r, π, polarPoint (r, 0, 0)) = 0 := by
    simpa using polarPoint_add_pi r 0 0
  simp only [zero_add, hp0] at e4
  rw [show π + π = 2 * π by ring] at e4
  intro θ w hw
  have e5 := hhalf (θ, w) ⟨trivial, hw⟩ (0, 0) (hin 0)
  simp only [zero_add] at e5
  linear_combination e5 + (1 / 2 : ℂ) * (e1 + e2 - e3 - e4)

end Canon.StringNet.PlanarWords
