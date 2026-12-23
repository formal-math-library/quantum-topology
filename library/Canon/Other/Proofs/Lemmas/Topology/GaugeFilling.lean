import Canon.Other.Proofs.Lemmas.Topology.GaugePotential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Local gauges across solid tori that fill a space

A space is filled by solid tori when it is the union of an open piece and of the cores of open
solid tori, whose other points lie in the piece. Local gauges on the piece that have a potential
along a meridian of each solid torus extend over the cores, so that on a simply connected filled
space they have a potential.

## Main results

* `Canon.LocalGauges.exists_extension_of_filling`
* `Canon.LocalGauges.exists_potential_of_filling`
-/

noncomputable section

open Topology Filter Set

namespace Canon.LocalGauges

variable {X N G κ ι : Type*} [TopologicalSpace X] [TopologicalSpace N] [Group G]

/-- The solid torus less its core, in the coordinates angle, meridian angle and logarithm of the
radius. -/
def puncturedCoords : C(ℝ × ℝ × ℝ, {p : Circle × ℂ // p.2 ≠ 0}) where
  toFun x := ⟨(Circle.exp x.1, Real.exp x.2.2 * (Circle.exp x.2.1 : ℂ)),
    mul_ne_zero (by simp) (Circle.coe_ne_zero _)⟩
  continuous_toFun := by fun_prop

/-- The angle nearest `s` of a point of the circle. -/
def angleNear (s : ℝ) (z : Circle) : ℝ := s + Complex.arg ((z * (Circle.exp s)⁻¹ : Circle) : ℂ)

theorem exp_angleNear (s : ℝ) (z : Circle) : Circle.exp (angleNear s z) = z := by
  rw [angleNear, Circle.exp_add, Circle.exp_arg, mul_comm z, mul_inv_cancel_left]

theorem continuousAt_angleNear {s : ℝ} {z : Circle}
    (hz : ((z * (Circle.exp s)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) :
    ContinuousAt (angleNear s) z :=
  continuousAt_const.add ((Complex.continuousAt_arg hz).comp
    (f := fun z : Circle => ((z * (Circle.exp s)⁻¹ : Circle) : ℂ)) (by fun_prop))

/-- Local gauges on the open piece of a space filled by solid tori, with a potential along a
meridian of each solid torus, extend over the filled space. -/
theorem exists_extension_of_filling
    (L : LocalGauges X G κ) {j : X → N} (hj : IsOpenEmbedding j) {σ : ι → Circle × ℂ → N}
    (hσ : ∀ i, IsOpenEmbedding (σ i)) (hcover : ∀ y, y ∈ range j ∨ ∃ i z, y = σ i (z, 0))
    (hcore : ∀ i z, σ i (z, 0) ∉ range j)
    (hsep : ∀ i k z z', σ i (z, 0) = σ k (z', 0) → i = k)
    (e : ι → C({p : Circle × ℂ // p.2 ≠ 0}, X)) (he : ∀ i p, j (e i p) = σ i p.1)
    (hmer : ∀ i, ∃ (r : ℝ) (f : C(Circle, {p : Circle × ℂ // p.2 ≠ 0})) (h : Circle → G),
      0 < r ∧ (∀ u, (f u).1 = (1, (r : ℂ) * u)) ∧ (L.comap ((e i).comp f)).IsPotential h) :
    ∃ L' : LocalGauges N G (κ ⊕ ι × ℝ), ∀ k, (j '' L.baseSet k ⊆ L'.baseSet (.inl k)) ∧
      ∀ x, L'.gauge (.inl k) (j x) = L.gauge k x := by
  classical
  choose H hH using fun i => (L.comap ((e i).comp puncturedCoords)).exists_global
  replace hH : ∀ i, (L.comap ((e i).comp puncturedCoords)).IsPotential (H i) := hH
  -- translations that fix the point of the solid torus change a potential by a constant
  have htrans : ∀ i (a : ℝ × ℝ × ℝ), (∀ x, puncturedCoords (x + a) = puncturedCoords x) →
      ∀ x₀ x, H i (x + a) = H i (x₀ + a) * (H i x₀)⁻¹ * H i x := fun i a ha x₀ x => by
    let T : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) := ⟨(· + a), by fun_prop⟩
    have h := (hH i).comp T
    rw [show ((e i).comp puncturedCoords).comp T = (e i).comp puncturedCoords from
      ContinuousMap.ext fun x => congrArg (e i) (ha x)] at h
    exact (hH i).eq_mul h x₀ x
  have hper : ∀ i x, H i (x + (0, 2 * Real.pi, 0)) = H i x := by
    intro i x
    obtain ⟨r, f, h, hr, hf, hh⟩ := hmer i
    let line : C(ℝ, ℝ × ℝ × ℝ) := ⟨fun θ => (0, θ, Real.log r), by fun_prop⟩
    have h₁ := (hH i).comp line
    have h₂ := hh.comp Circle.exp
    rw [show ((e i).comp puncturedCoords).comp line = ((e i).comp f).comp Circle.exp from
      ContinuousMap.ext fun θ => congrArg (e i) (Subtype.ext (Prod.ext (by
        simp [puncturedCoords, line, hf]) (by
        show (Real.exp (Real.log r) : ℂ) * (Circle.exp θ : ℂ) = (f (Circle.exp θ)).1.2
        rw [hf, Real.exp_log hr])))] at h₁
    have e₁ : H i (0, 2 * Real.pi, Real.log r) = H i (0, 0, Real.log r) := by
      simpa [line, Circle.exp_two_pi, Circle.exp_zero] using h₂.eq_mul h₁ 0 (2 * Real.pi)
    rw [htrans i (0, 2 * Real.pi, 0) (fun y => Subtype.ext (by simp [puncturedCoords,
      Circle.exp_add, Circle.exp_two_pi, -Circle.coe_exp])) (0, 0, Real.log r) x]
    simp [e₁]
  have hperInt : ∀ i a u (n : ℤ) θ, H i (a, θ + n * (2 * Real.pi), u) = H i (a, θ, u) := by
    intro i a u n θ
    have : Function.Periodic (fun θ => H i (a, θ, u)) (2 * Real.pi) := fun θ => by
      simpa using hper i (a, θ, u)
    exact this.int_mul n θ
  have hex : ∀ {θ θ' : ℝ}, Circle.exp θ = Circle.exp θ' → ∃ n : ℤ, θ = θ' + n * (2 * Real.pi) :=
    fun h => Circle.exp_eq_exp.1 h
  -- the gauge near the core
  let val : ι → ℝ → Circle × ℂ → G := fun i s p => if p.2 = 0 then H i (angleNear s p.1, 0, 0)
    else H i (angleNear s p.1, Complex.arg p.2, Real.log ‖p.2‖)
  let O : ℝ → Set (Circle × ℂ) := fun s =>
    {p | ((p.1 * (Circle.exp s)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  have hO : ∀ s, IsOpen (O s) := fun s => Complex.isOpen_slitPlane.preimage (by fun_prop)
  -- off the core it differs from the gauges by locally constant factors
  have hval : ∀ i s (p : Circle × ℂ) (hp : p.2 ≠ 0), p ∈ O s → ∀ k,
      e i ⟨p, hp⟩ ∈ L.baseSet k → ∀ᶠ q in 𝓝 p, ∀ x, j x = σ i q →
        val i s q * (L.gauge k x)⁻¹ = val i s p * (L.gauge k (e i ⟨p, hp⟩))⁻¹ := by
    intro i s p hp hpO k hk
    let lift : Circle × ℂ → ℝ × ℝ × ℝ := fun q =>
      (angleNear s q.1, Complex.arg (q.2 / p.2) + Complex.arg p.2, Real.log ‖q.2‖)
    have hd : ContinuousAt (fun q : Circle × ℂ => q.2 / p.2) p := by fun_prop
    have hcont : ContinuousAt lift p := ((continuousAt_angleNear hpO).comp continuousAt_fst).prodMk
      (((Complex.continuousAt_arg (by rw [div_self hp]; exact Complex.one_mem_slitPlane)).comp
        (f := fun q : Circle × ℂ => q.2 / p.2) hd).add continuousAt_const |>.prodMk
        ((continuous_norm.comp continuous_snd).continuousAt.log (norm_ne_zero_iff.2 hp)))
    have hq : ∀ q : Circle × ℂ, q.2 ≠ 0 → (puncturedCoords (lift q)).1 = q := fun q hq => by
      refine Prod.ext (exp_angleNear _ _) ?_
      show (Real.exp (Real.log ‖q.2‖) : ℂ) * (Circle.exp _ : ℂ) = q.2
      rw [Real.exp_log (norm_pos_iff.2 hq), Circle.coe_exp]
      simp only [lift]
      push_cast
      rw [add_mul, Complex.exp_add]
      have h₁ := Complex.norm_mul_exp_arg_mul_I (q.2 / p.2)
      have h₂ := Complex.norm_mul_exp_arg_mul_I p.2
      rw [norm_div] at h₁
      push_cast at h₁
      calc (‖q.2‖ : ℂ) * (Complex.exp ((q.2 / p.2).arg * Complex.I) *
            Complex.exp (p.2.arg * Complex.I))
          = ((‖q.2‖ : ℂ) / ‖p.2‖ * Complex.exp ((q.2 / p.2).arg * Complex.I)) *
              ((‖p.2‖ : ℂ) * Complex.exp (p.2.arg * Complex.I)) := by
            field_simp [norm_ne_zero_iff.2 hp]
        _ = q.2 := by rw [h₁, h₂, div_mul_cancel₀ _ hp]
    have hlift : ∀ q : Circle × ℂ, q.2 ≠ 0 → H i (lift q) = val i s q := fun q hq0 => by
      obtain ⟨n, hn⟩ := hex (θ := Complex.arg (q.2 / p.2) + Complex.arg p.2)
        (θ' := Complex.arg q.2) (by
          refine Subtype.ext (mul_left_cancel₀ (a := (‖q.2‖ : ℂ))
            (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq0)) ?_)
          rw [show (‖q.2‖ : ℂ) * (Circle.exp (Complex.arg q.2) : ℂ) = q.2 by
            rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]]
          have h : (Real.exp (Real.log ‖q.2‖) : ℂ) *
              (Circle.exp (Complex.arg (q.2 / p.2) + Complex.arg p.2) : ℂ) = q.2 :=
            congrArg Prod.snd (hq q hq0)
          rwa [Real.exp_log (norm_pos_iff.2 hq0)] at h)
      simp only [val, if_neg hq0, lift, hn, hperInt]
    have hk' : lift p ∈ (L.comap ((e i).comp puncturedCoords)).baseSet k := by
      show e i (puncturedCoords (lift p)) ∈ L.baseSet k
      rwa [show puncturedCoords (lift p) = ⟨p, hp⟩ from Subtype.ext (hq p hp)]
    filter_upwards [hcont.eventually (hH i k (lift p) hk'),
      continuous_snd.continuousAt.eventually_ne hp] with q hH' hq0 x hx
    change H i (lift q) * (L.gauge k (e i (puncturedCoords (lift q))))⁻¹ =
      H i (lift p) * (L.gauge k (e i (puncturedCoords (lift p))))⁻¹ at hH'
    rw [show puncturedCoords (lift q) = ⟨q, hq0⟩ from Subtype.ext (hq q hq0),
      show puncturedCoords (lift p) = ⟨p, hp⟩ from Subtype.ext (hq p hp), hlift q hq0,
      hlift p hp] at hH'
    rwa [hj.injective (hx.trans (he i ⟨q, hq0⟩).symm)]
  -- two gauges near one core
  have hcomp : ∀ i s t (z : Circle), (z, (0 : ℂ)) ∈ O s → (z, (0 : ℂ)) ∈ O t →
      ∀ᶠ q in 𝓝 (z, (0 : ℂ)), val i s q * (val i t q)⁻¹ =
        val i s (z, 0) * (val i t (z, 0))⁻¹ := by
    intro i s t z hs ht
    obtain ⟨n, hn⟩ := hex ((exp_angleNear s z).trans (exp_angleNear t z).symm)
    have hd : ContinuousAt (fun q : Circle × ℂ => angleNear s q.1 - angleNear t q.1) (z, 0) :=
      ((continuousAt_angleNear hs).comp continuousAt_fst).sub
        ((continuousAt_angleNear ht).comp continuousAt_fst)
    filter_upwards [hd.eventually (Metric.ball_mem_nhds _ Real.pi_pos)] with q hq
    have hn' : angleNear s q.1 = angleNear t q.1 + n * (2 * Real.pi) := by
      obtain ⟨m, hm⟩ := hex ((exp_angleNear s q.1).trans (exp_angleNear t q.1).symm)
      rw [Real.dist_eq, hn, hm, add_sub_cancel_left, add_sub_cancel_left,
        ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hq
      have : |(m : ℝ) - n| < 1 := by nlinarith [Real.pi_pos]
      obtain rfl : m = n := by
        rw [← Int.cast_sub, ← Int.cast_abs] at this
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
      exact hm
    have key : ∀ x : ℝ × ℝ, H i (angleNear s q.1, x) * (H i (angleNear t q.1, x))⁻¹ =
        H i (angleNear s z, 0, 0) * (H i (angleNear t z, 0, 0))⁻¹ := fun x => by
      have ha : ∀ y, puncturedCoords (y + ((n : ℝ) * (2 * Real.pi), 0, 0)) = puncturedCoords y :=
        fun y => Subtype.ext (by simp [puncturedCoords, Circle.exp_add,
          -Circle.coe_exp])
      have h := htrans i _ ha (angleNear t z, 0, 0) (angleNear t q.1, x)
      simp only [Prod.mk_add_mk, ← hn', ← hn, add_zero] at h
      rw [show x + ((0 : ℝ), (0 : ℝ)) = x from add_zero x] at h
      rw [h, mul_inv_cancel_right]
    simp only [val]
    split_ifs <;> simpa using key _
  -- the gauges of the filled space
  let V : κ ⊕ ι × ℝ → Set N := Sum.elim (fun k => j '' L.baseSet k) fun c => σ c.1 '' O c.2
  let g : κ ⊕ ι × ℝ → N → G := Sum.elim
    (fun k y => if h : ∃ x, j x = y then L.gauge k h.choose else 1)
    fun c y => if h : ∃ p, σ c.1 p = y then val c.1 c.2 h.choose else 1
  have hg₁ : ∀ k x, g (.inl k) (j x) = L.gauge k x := fun k x => by
    have h : ∃ x', j x' = j x := ⟨x, rfl⟩
    simp [g, hj.injective h.choose_spec]
  have hg₂ : ∀ i s p, g (.inr (i, s)) (σ i p) = val i s p := fun i s p => by
    have h : ∃ p', σ i p' = σ i p := ⟨p, rfl⟩
    simp [g, (hσ i).injective h.choose_spec]
  have hjin : ∀ i p, σ i p ∈ range j → p.2 ≠ 0 := fun i p h h0 =>
    hcore i p.1 (by rwa [← h0, Prod.mk.eta])
  -- every gauge near a point of the piece against one of the piece
  have hnear : ∀ (c : κ ⊕ ι × ℝ) x, j x ∈ V c → ∀ k, x ∈ L.baseSet k →
      ∀ᶠ y in 𝓝 (j x), g c y * (g (.inl k) y)⁻¹ = g c (j x) * (g (.inl k) (j x))⁻¹ := by
    rintro (l | ⟨i, s⟩) x hc k hk
    · obtain ⟨x', hx', e'⟩ := hc
      rw [← hj.map_nhds_eq, eventually_map]
      obtain rfl := hj.injective e'
      filter_upwards [L.eventually_eq l k x' ⟨hx', hk⟩] with y hy
      rwa [hg₁, hg₁, hg₁, hg₁]
    · obtain ⟨p, hp, e'⟩ := hc
      have hp0 := hjin i p (e' ▸ mem_range_self x)
      obtain rfl : e i ⟨p, hp0⟩ = x := hj.injective ((he i _).trans e')
      rw [he, ← (hσ i).map_nhds_eq, eventually_map]
      filter_upwards [hval i s p hp0 hp k hk, (hO s).mem_nhds hp,
        continuous_snd.continuousAt.eventually_ne hp0] with q hq _ hq0
      rw [← he i ⟨q, hq0⟩, ← he i ⟨p, hp0⟩, hg₁, hg₁, he, he, hg₂, hg₂]
      exact hq _ (he i ⟨q, hq0⟩)
  let L' : LocalGauges N G (κ ⊕ ι × ℝ) :=
    { baseSet := V
      isOpen_baseSet := Sum.rec (fun k => hj.isOpenMap _ (L.isOpen_baseSet k))
        fun c => (hσ c.1).isOpenMap _ (hO c.2)
      exists_mem := fun y => by
        rcases hcover y with ⟨x, rfl⟩ | ⟨i, z, rfl⟩
        · exact let ⟨k, hk⟩ := L.exists_mem x; ⟨.inl k, x, hk, rfl⟩
        · exact ⟨.inr (i, Complex.arg z), (z, 0), by
            show ((z * (Circle.exp _)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
            rw [Circle.exp_arg, mul_inv_cancel, Circle.coe_one]
            exact Complex.one_mem_slitPlane, rfl⟩
      gauge := g
      eventually_eq := fun a b y hy => by
        by_cases hyj : y ∈ range j
        · obtain ⟨x, rfl⟩ := hyj
          obtain ⟨k, hk⟩ := L.exists_mem x
          filter_upwards [hnear a x hy.1 k hk, hnear b x hy.2 k hk] with w h₁ h₂
          have e' : ∀ p q r : G, p * q⁻¹ = p * r⁻¹ * (q * r⁻¹)⁻¹ := fun p q r => by
            simp [mul_assoc]
          rw [e' (g a w) _ (g (.inl k) w), h₁, h₂, ← e']
        · rcases a with k | ⟨i, s⟩
          · exact absurd (image_subset_range _ _ hy.1) hyj
          rcases b with k | ⟨i', t⟩
          · exact absurd (image_subset_range _ _ hy.2) hyj
          obtain ⟨⟨⟨z, w⟩, hz, rfl⟩, ⟨z', w'⟩, hz', e'⟩ := hy
          obtain rfl : w = 0 := by_contra fun h => hyj ⟨_, he i ⟨(z, w), h⟩⟩
          obtain rfl : w' = 0 := by_contra fun h => hyj (e' ▸ ⟨_, he i' ⟨(z', w'), h⟩⟩)
          obtain rfl := hsep _ _ _ _ e'
          obtain rfl : z' = z := congrArg Prod.fst ((hσ i').injective e')
          rw [← (hσ i').map_nhds_eq, eventually_map]
          filter_upwards [hcomp i' s t z' hz hz'] with q hq
          rwa [hg₂, hg₂, hg₂, hg₂] }
  exact ⟨L', fun k => ⟨subset_rfl, hg₁ k⟩⟩

/-- Local gauges on the open piece of a space filled by solid tori, with a potential along a
meridian of each solid torus, have a potential when the space is simply connected. -/
theorem exists_potential_of_filling [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
    (L : LocalGauges X G κ) {j : X → N} (hj : IsOpenEmbedding j) {σ : ι → Circle × ℂ → N}
    (hσ : ∀ i, IsOpenEmbedding (σ i)) (hcover : ∀ y, y ∈ range j ∨ ∃ i z, y = σ i (z, 0))
    (hcore : ∀ i z, σ i (z, 0) ∉ range j)
    (hsep : ∀ i k z z', σ i (z, 0) = σ k (z', 0) → i = k)
    (e : ι → C({p : Circle × ℂ // p.2 ≠ 0}, X)) (he : ∀ i p, j (e i p) = σ i p.1)
    (hmer : ∀ i, ∃ (r : ℝ) (f : C(Circle, {p : Circle × ℂ // p.2 ≠ 0})) (h : Circle → G),
      0 < r ∧ (∀ u, (f u).1 = (1, (r : ℂ) * u)) ∧ (L.comap ((e i).comp f)).IsPotential h) :
    ∃ s, L.IsPotential s := by
  obtain ⟨L', hL⟩ := L.exists_extension_of_filling hj hσ hcover hcore hsep e he hmer
  obtain ⟨S, hS⟩ := L'.exists_global
  refine ⟨fun x => S (j x), fun k x hk => ?_⟩
  have := hj.continuous.continuousAt.eventually
    (hS (.inl k) (j x) ((hL k).1 ⟨x, hk, rfl⟩))
  simpa only [(hL k).2] using this

end Canon.LocalGauges
