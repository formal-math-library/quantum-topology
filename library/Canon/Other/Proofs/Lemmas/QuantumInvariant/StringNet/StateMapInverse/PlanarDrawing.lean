import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarColour

/-!
# The words of a graph drawn in the closed disc are planar

Around a vertex the colour between two neighbouring half-edges is at once the one on the left of
the first and on the right of the second, and so is the colour of the arc of the circle between
two neighbouring ends. So the colours of the sides colour the corners.

## Main results

* `Canon.StringNet.PlanarWords.Drawing.isPlanar`: the words of a drawing in the disc are planar.
-/

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace Canon.StringNet.PlanarWords

/-- Changes along neighbours give the changes around a word with even parity. -/
theorem exists_follows {κ : Type*} {E : κ → Bool} {c : TangleEnd κ → Bool}
    {w : List (TangleEnd κ)} (hp : parity E w = false)
    (hw : ∀ (i : ℕ) (hi : i + 1 < w.length), c w[i + 1] = xor (c w[i]) (E w[i + 1].1)) :
    ∃ x, Follows E c x w x := by
  suffices ∀ (w : List (TangleEnd κ)) (x : Bool),
      (∀ (i : ℕ) (hi : i + 1 < w.length), c w[i + 1] = xor (c w[i]) (E w[i + 1].1)) →
      (∀ h : 0 < w.length, c w[0] = xor x (E w[0].1)) → Follows E c x w (xor x (parity E w)) by
    cases w with
    | nil => exact ⟨true, rfl⟩
    | cons a w =>
      refine ⟨xor (c a) (E a.1), ?_⟩
      have := this (a :: w) (xor (c a) (E a.1)) hw fun _ => by
        simp [Bool.xor_assoc]
      rwa [hp, Bool.xor_false] at this
  intro w
  induction w with
  | nil => exact fun x _ _ => by simp [Follows, parity]
  | cons a w ih =>
    intro x hw h0
    have ha : c a = xor x (E a.1) := h0 (by simp)
    refine ⟨ha, ?_⟩
    have hp : parity E (a :: w) = xor (E a.1) (parity E w) := rfl
    rw [hp, ← Bool.xor_assoc, ← ha]
    exact ih (c a) (fun i hi => hw (i + 1) (by simpa using hi))
      fun h => hw 0 (by simpa using h)

namespace Drawing

variable {κ ι : Type*} {D : Drawing κ ι} [Fintype κ] [Fintype ι] {E : κ → Bool}

/-- Just beside a straight leg at a vertex the colours are those of its sides, and no edge is
there. -/
theorem exists_colour_beside_leg (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) (v : ι)
    {n : ℕ} {x : Fin n → ℝ} (hn : n = (D.word v).length) {hh : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hx : StrictMono x) (hc : ContinuousOn hh (ball 0 δ)) (hi : InjOn hh (ball 0 δ))
    (ho : ∀ z ∈ ball (0 : ℂ) δ, IsPlaneOrientationPreservingAt hh z)
    (hoff : ∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → hh z ∈ D.support →
      ∃ i, ∃ s : ℝ, 0 ≤ s ∧ z = s * ⟨x i, -1⟩)
    (hdisc : ∀ z ∈ ball (0 : ℂ) δ, ‖hh z‖ ≤ 1) (i : Fin n) {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ}
    (hφm : StrictMonoOn φ (Icc 0 ε)) (hφc : ContinuousOn φ (Icc 0 ε))
    (hφ : MapsTo φ (Icc 0 ε) (Icc 0 1))
    (he : ∀ s ∈ Icc (0 : ℝ) ε, D.germ ((D.word v)[i.1]'(hn ▸ i.2)) (φ s) = hh (s * ⟨x i, -1⟩)) :
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ τ > 0, ∃ q : ℂ, q ∈ ball (0 : ℂ) δ ∧ q.im < 0 ∧
      (0 < σ * (q.re + q.im * x i) ∧ σ * (q.re + q.im * x i) < τ * -q.im) ∧
      D.colour E (hh q) =
        (if σ = 1 then D.side E ((D.word v)[i.1]'(hn ▸ i.2))
          else D.side E ((D.word v)[i.1]'(hn ▸ i.2)).flip) := by
  intro σ hσ τ hτ
  set u : ℂ := ⟨x i, -1⟩ with hu
  have hu0 : u ≠ 0 := fun e => by simpa [hu] using congrArg Complex.im e
  have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  obtain ⟨s₀, hs₀, hs₀ε, hs₀δ⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ 2 * s₀ ≤ ε ∧ 2 * s₀ * ‖u‖ < δ :=
    ⟨min (ε / 2)
        (δ / (4 * ‖u‖)), by positivity, by linarith [min_le_left (ε / 2) (δ / (4 * ‖u‖))], by
      have := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (δ / (4 * ‖u‖))) hupos.le
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hupos.ne'] at this
      linarith⟩
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let g : ℂ → ℂ := fun z => hh ((s₀ + σ * z) * u)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) s₀, ((s₀ : ℂ) + σ * z) * u ∈ ball (0 : ℂ) δ := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hupos.le) hs₀δ
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs₀]
    rcases hσ with rfl | rfl <;> simp <;> linarith
  have hgc : ContinuousOn g (closedBall 0 s₀) := hc.comp (by fun_prop) hmem
  have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hgi : InjOn g (closedBall 0 s₀) := fun z hz w hw e => by
    have := mul_right_cancel₀ hu0 (hi (hmem z hz) (hmem w hw) e)
    exact mul_left_cancel₀ hσ0 (add_left_cancel this)
  have hgo : IsPlaneOrientationPreservingAt g 0 := by
    have h0 : ((s₀ : ℂ) + σ * 0) * u ∈ ball (0 : ℂ) δ := hmem 0 (mem_closedBall_self hs₀.le)
    have haff := isPlaneOrientationPreservingAt_affine (mul_ne_zero hσ0 hu0) (s₀ * u) 0
    have hfun : (fun z : ℂ => (σ : ℂ) * u * z + s₀ * u) = fun z => (s₀ + σ * z) * u := by
      funext z; ring
    rw [hfun] at haff
    exact ((SurfaceOrientation.isPositiveAt_plane
      (hc.continuousAt (isOpen_ball.mem_nhds h0)) (ho _ h0)).comp
        (f := fun z : ℂ => ((s₀ : ℂ) + σ * z) * u) haff (by fun_prop)
        (isOpen_ball.mem_nhds h0) hc hi).preserves
  -- the leg, read in the direction for which the wanted side is the left one
  set a := (D.word v)[i.1]'(hn ▸ i.2) with ha
  let b : TangleEnd κ := if σ = 1 then a else a.flip
  let ψ : ℝ → ℝ := fun t => if σ = 1 then φ (s₀ + t) else 1 - φ (s₀ - t)
  have hsub : ∀ t ∈ Icc (-s₀) s₀, s₀ + t ∈ Icc 0 ε ∧ s₀ - t ∈ Icc 0 ε := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hψc : ContinuousOn ψ (Icc (-s₀) s₀) := by
    rcases hσ with rfl | rfl
    · simp only [ψ, if_true]
      exact hφc.comp (by fun_prop) fun t ht => (hsub t ht).1
    · simp only [ψ, show ¬(-1 : ℝ) = 1 by norm_num, if_false]
      exact continuousOn_const.sub (hφc.comp (by fun_prop) fun t ht => (hsub t ht).2)
  have hψm : StrictMonoOn ψ (Icc (-s₀) s₀) := fun t ht t' ht' htt => by
    rcases hσ with rfl | rfl
    · simp only [ψ, if_true]
      exact hφm (hsub t ht).1 (hsub t' ht').1 (by linarith)
    · simp only [ψ, show ¬(-1 : ℝ) = 1 by norm_num, if_false]
      linarith [hφm (hsub t' ht').2 (hsub t ht).2 (by linarith)]
  have hψ : MapsTo ψ (Icc (-s₀) s₀) (Icc 0 1) := fun t ht => by
    have h1 := hφ (hsub t ht).1
    have h2 := hφ (hsub t ht).2
    rcases hσ with rfl | rfl
    · simp only [ψ, if_true]; exact h1
    · simp only [ψ, show ¬(-1 : ℝ) = 1 by norm_num, if_false]
      exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have hgerm : ∀ t ∈ Icc (-s₀) s₀, D.germ b (ψ t) = g t := fun t ht => by
    rcases hσ with rfl | rfl
    · simp only [b, ψ, g, if_true, he _ (hsub t ht).1]
      simp
    · simp only [b, ψ, g, show ¬(-1 : ℝ) = 1 by norm_num, if_false, germ_flip, sub_sub_cancel,
        he _ (hsub t ht).2]
      simp [sub_eq_add_neg]
  -- near the leg no other leg passes
  let q : ℝ → ℂ := fun η => ((s₀ : ℂ) + σ * (η * I)) * u
  have hqre : ∀ η, (q η).re = s₀ * x i + σ * η := fun η => by simp [q, hu]
  have hqim : ∀ η, (q η).im = σ * η * x i - s₀ := fun η => by simp [q, hu]; ring
  have hkey : ∀ η, σ * ((q η).re + (q η).im * x i) = η * (1 + x i ^ 2) := fun η => by
    rw [hqre, hqim]; linear_combination (η * (1 + x i ^ 2)) * hσσ
  have hev : ∀ ρ > 0, ∀ᶠ η : ℝ in 𝓝 0, (q η).im < 0 ∧
      |σ * ((q η).re + (q η).im * x i)| < ρ * -(q η).im := fun ρ hρ => by
    have hqc : Continuous q := by fun_prop
    refine (((continuous_im.comp hqc).tendsto 0).eventually (Iio_mem_nhds ?_)).and ?_
    · simp [hqim, hs₀]
    · have h1 : Continuous fun η : ℝ => |σ * ((q η).re + (q η).im * x i)| := by fun_prop
      have h2 : Continuous fun η : ℝ => ρ * -(q η).im := by fun_prop
      refine (h1.tendsto 0).eventually_lt (h2.tendsto 0) ?_
      rw [hkey, hqim]
      simp
      positivity
  -- closer to the leg than the others
  obtain ⟨ρ, hρ, hρτ, hρx⟩ : ∃ ρ > 0, ρ ≤ τ ∧ ∀ j, j ≠ i → ρ ≤ |x j - x i| := by
    have : ∀ j : Fin n, ∀ᶠ ρ : ℝ in 𝓝[>] 0, j ≠ i → ρ ≤ |x j - x i| := fun j => by
      by_cases hji : j = i
      · exact Eventually.of_forall fun _ h => absurd hji h
      · filter_upwards [Ioc_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 (hx.injective.ne hji)))]
            with ρ hρ _
        exact hρ.2
    obtain ⟨ρ, h1, h2⟩ := ((eventually_all.2 this).and (Ioc_mem_nhdsGT hτ)).exists
    exact ⟨ρ, h2.1, h2.2, h1⟩
  obtain ⟨R, hR, hRs, hRev⟩ : ∃ R > 0, R ≤ s₀ ∧ ∀ η : ℝ, |η| ≤ R → (q η).im < 0 ∧
      |σ * ((q η).re + (q η).im * x i)| < ρ * -(q η).im := by
    obtain ⟨R, hR, hRev⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hev ρ hρ)
    exact ⟨min R s₀, lt_min hR hs₀, min_le_right _ _, fun η hη => hRev (by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hη.trans (min_le_left _ _))⟩
  have hoffq : ∀ η : ℝ, 0 < η → η ≤ R → ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ≠ g (η * I) :=
    fun η hη hηR e t ht he' => by
      obtain ⟨him, hre⟩ := hRev η (by rwa [abs_of_pos hη])
      have hz : ((s₀ : ℂ) + σ * (η * I)) * u ∈ ball (0 : ℂ) δ := hmem _ (by
        simp [abs_of_pos hη]; linarith)
      obtain ⟨j, s, hs, hj⟩ := hoff _ hz
        (fun e0 => him.ne (by show (q η).im = 0; simp only [q]; rw [e0]; simp))
        (Or.inr (mem_iUnion.2 ⟨e, t, ht, he'⟩))
      have hjre : (q η).re + (q η).im * x i = s * (x j - x i) := by
        simp [q, hj]; ring
      have hjim : (q η).im = -s := by simp [q, hj]
      have hkey' := hkey η
      rw [hjre] at hkey' hre
      rw [hjim, neg_neg] at hre
      by_cases hji : j = i
      · subst hji
        simp at hkey'
        rcases hkey' with e0 | e0
        · linarith
        · nlinarith [sq_nonneg (x j)]
      · have h1 : |σ * (s * (x j - x i))| = s * |x j - x i| := by
          rcases hσ with rfl | rfl <;> simp [abs_mul, abs_of_nonneg hs]
        rw [h1] at hre
        nlinarith [hρx j hji, abs_nonneg (x j - x i)]
  have hsubR : closedBall (0 : ℂ) R ⊆ closedBall 0 s₀ := closedBall_subset_closedBall hRs
  have hsubI : Icc (-R) R ⊆ Icc (-s₀) s₀ := Icc_subset_Icc (by linarith) hRs
  have hside := eventually_colour_left h hE b hR (hgc.mono hsubR) (hgi.mono hsubR) hgo
    (hψc.mono hsubI) (hψm.mono hsubI) (hψ.mono_left hsubI) (fun t ht => hgerm t (hsubI ht)) hoffq
    fun η hη hηR => hdisc _ (hmem _ (by simp [abs_of_pos hη]; linarith))
  obtain ⟨η, hη, hηR, hcol⟩ :=
    ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
      ((Filter.Eventually.mono (Ioc_mem_nhdsGT hR) fun η (hη : η ∈ Ioc 0 R) =>
          hη.2).and hside)).exists
  obtain ⟨him, hre⟩ := hRev η (by rwa [abs_of_pos hη])
  refine ⟨q η, hmem _ (by simp [abs_of_pos hη]; linarith), him, ⟨?_, ?_⟩, ?_⟩
  · rw [hkey]; positivity
  · exact (le_abs_self _).trans_lt (hre.trans_le (by nlinarith))
  · rw [show hh (q η) = g (η * I) from rfl, hcol]
    simp only [b]
    split_ifs <;> rfl

/-- Around a vertex the left side of a half-edge is the right side of the next one. -/
theorem side_word (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) (v : ι) (i : ℕ)
    (hi : i + 1 < (D.word v).length) :
    D.side E (D.word v)[i] = D.side E (D.word v)[i + 1].flip := by
  obtain ⟨x, hh, δ, hδ, hx, hc, hinj, ho, h0, hoff, hlegs⟩ := h.star v
  -- a smaller ball that stays in the disc
  obtain ⟨δ', hδ', hδδ, hdisc⟩ : ∃ δ' > 0, δ' ≤ δ ∧ ∀ z ∈ ball (0 : ℂ) δ', ‖hh z‖ ≤ 1 := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ‖hh z‖ < 1 :=
      (hc.continuousAt (ball_mem_nhds _ hδ)).norm.eventually (Iio_mem_nhds (by
        show ‖hh 0‖ < 1
        rw [h0]; exact h.vertex_mem v))
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 hev
    exact ⟨min δ' δ, lt_min hδ' hδ, min_le_right _ _,
      fun z hz => le_of_lt (a := ‖hh z‖) (hsub (ball_subset_ball (min_le_left _ _) hz))⟩
  have hsub : ball (0 : ℂ) δ' ⊆ ball 0 δ := ball_subset_ball hδδ
  let j : Fin (D.word v).length := ⟨i, by omega⟩
  let k : Fin (D.word v).length := ⟨i + 1, hi⟩
  have hjk : x j < x k := hx (Nat.lt_succ_self i)
  have key : ∀ (l : Fin (D.word v).length) (σ : ℝ), σ = 1 ∨ σ = -1 →
      ∃ q : ℂ, q ∈ ball (0 : ℂ) δ' ∧ q.im < 0 ∧
      (0 < σ * (q.re + q.im * x l) ∧ σ * (q.re + q.im * x l) < (x k - x j) / 2 * -q.im) ∧
      D.colour E (hh q) = (if σ = 1 then D.side E (D.word v)[l.1]
        else D.side E (D.word v)[l.1].flip) := fun l σ hσ => by
    obtain ⟨ε, hε, φ, -, hm, hφc, hφ, he⟩ := hlegs l
    exact exists_colour_beside_leg h hE v rfl hδ' hx (hc.mono hsub) (hinj.mono hsub)
      (fun z hz => ho z (hsub hz)) (fun z hz => hoff z (hsub hz)) hdisc l hε hm hφc hφ he σ hσ
      ((x k - x j) / 2) (by linarith)
  obtain ⟨p, hp, hpim, ⟨hp1, hp2⟩, hpc⟩ := key j 1 (.inl rfl)
  obtain ⟨q, hq, hqim, ⟨hq1, hq2⟩, hqc⟩ := key k (-1) (.inr rfl)
  simp only [one_mul] at hp1 hp2
  simp only [neg_one_mul] at hq1 hq2
  let S : Set ℂ := ball 0 δ' ∩ ({z | z.im < 0} ∩
    ({z | -z.im * x j < z.re} ∩ {z | z.re < -z.im * x k}))
  have hS : Convex ℝ S := by
    refine (convex_ball _ _).inter ?_
    intro z hz w hw α β hα hβ hαβ
    simp only [mem_inter_iff, mem_ofPred_eq] at hz hw ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    obtain ⟨z1, z2, z3⟩ := hz
    obtain ⟨w1, w2, w3⟩ := hw
    rcases hα.lt_or_eq with ha | rfl
    · refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · obtain rfl : β = 1 := by linarith
      exact ⟨by linarith, by linarith, by linarith⟩
  have hSoff : ∀ z ∈ hh '' S, ∀ e, E e = true → ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ≠ z := by
    rintro _ ⟨z, ⟨hzb, hzi, hz1, hz2⟩, rfl⟩ e - t ht he
    obtain ⟨l, s, hs, hl⟩ := hoff z (hsub hzb) (fun e0 => by simp [e0] at hzi)
        (Or.inr (mem_iUnion.2 ⟨e, t, ht, he⟩))
    simp only [mem_ofPred_eq, hl, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im] at hzi hz1 hz2
    simp at hzi hz1 hz2
    have h1 : x j < x l := lt_of_mul_lt_mul_left hz1 hs
    have h2 : x l < x k := lt_of_mul_lt_mul_left hz2 hs
    have h3 : i < l.1 := hx.lt_iff_lt.1 h1
    have h4 : l.1 < i + 1 := hx.lt_iff_lt.1 h2
    omega
  have := colour_eq_of_isPreconnected h hE
    (hS.isPreconnected.image hh (hc.mono (inter_subset_left.trans hsub)))
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_closedBall_zero_iff.2 (hdisc z hz.1)) hSoff
    (x := hh p) (y := hh q)
    ⟨p, ⟨hp, hpim, by simp only [mem_ofPred_eq]; nlinarith, by simp only [mem_ofPred_eq]; nlinarith⟩, rfl⟩
    ⟨q, ⟨hq, hqim, by simp only [mem_ofPred_eq]; nlinarith, by simp only [mem_ofPred_eq]; nlinarith⟩, rfl⟩
  rw [hpc, hqc, if_pos rfl, if_neg (by norm_num)] at this
  exact this

/-- The value of the quotient at a turn from a point of the circle. -/
theorem rootProduct_div_rimRoot {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {θ δ : ℝ}
    (h0 : γ 0 = Complex.exp (θ * I)) (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ Complex.exp ((θ + δ) * I)) (hδ : δ ≠ 0) (hδ' : |δ| < π) :
    rootProduct γ 0 1 (Complex.exp ((θ + δ) * I)) =
      (if δ < 0 then I else -I) * Complex.exp ((θ + δ) / 2 * I) *
        (1 - γ 1 * Complex.exp (-(θ + δ) * I)) ^ (1 / 2 : ℂ) *
          rimRoot θ (Complex.exp ((θ + δ) * I)) := by
  set z := Complex.exp ((θ + δ) * I) with hzdef
  set w : ℝ → ℂ := fun t => γ t * Complex.exp (-(θ + δ) * I)
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, 1 - w t ∈ slitPlane := fun t ht => by
    refine one_sub_mem_slitPlane ?_ fun e => hz t ht ?_
    · simp only [w, norm_mul, Complex.norm_exp]; simpa using hn t ht
    · calc γ t = w t * z := by
            simp only [w, hzdef]
            rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = z := by rw [e, one_mul]
  have hρ : RootSign.IsRoot (fun t => γ t - z) 0 1
      fun t => I * Complex.exp ((θ + δ) / 2 * I) * (1 - w t) ^ (1 / 2 : ℂ) := by
    refine ⟨continuousOn_const.mul fun t ht => ?_, fun t ht => ?_⟩
    · exact ContinuousAt.comp_continuousWithinAt (f := fun t => 1 - w t)
        (continuousAt_cpow_const (hw t ht))
        (continuousWithinAt_const.sub ((hγ t ht).mul continuousWithinAt_const))
    · have h1 : z * Complex.exp (-(θ + δ) * I) = 1 := by
        simp only [hzdef]; rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
      rw [mul_pow, mul_pow, I_sq, one_div, Complex.cpow_ofNat_inv_pow _ 2, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * ((θ + δ) / 2 * I) = (θ + δ) * I by push_cast; ring, ← hzdef]
      simp only [w]
      linear_combination γ t * h1
  rw [rootProduct_eq hρ zero_le_one hz]
  -- the value at the circle compared with the root there
  have hw0 : w 0 = Complex.exp (-δ * I) := by
    simp only [w, h0, ← Complex.exp_add]; congr 1; ring
  have hzθ : z * Complex.exp (-θ * I) = Complex.exp (δ * I) := by
    simp only [hzdef, ← Complex.exp_add]; congr 1; ring
  have hrim : rimRoot θ z = Complex.exp (θ / 2 * I) * (1 - Complex.exp (δ * I)) ^ (1 / 2 : ℂ) := by
    rw [rimRoot, hzθ]
  -- the two roots differ by a half turn of `δ`, up to a sign read from the side
  set A := (1 - Complex.exp (-δ * I)) ^ (1 / 2 : ℂ) with hA
  set B := (1 - Complex.exp (δ * I)) ^ (1 / 2 : ℂ) with hB
  have hAB : Complex.exp ((θ + δ) / 2 * I) * A =
      (if δ < 0 then -I else I) * Complex.exp (θ / 2 * I) * B := by
    have hnn : ∀ d : ℝ, 0 < d → d < π →
        (1 - Complex.exp (-d * I)) ^ (1 / 2 : ℂ) =
          I * Complex.exp (-d / 2 * I) * (1 - Complex.exp (d * I)) ^ (1 / 2 : ℂ) := by
      intro d hd hdπ
      have hs : 0 < Real.sin (d / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hform : ∀ e : ℂ, 1 - Complex.exp (e * I) =
          -(2 * Complex.sin (e / 2)) * I * Complex.exp (e / 2 * I) := fun e => by
        have h1 : Complex.exp (e * I) = Complex.exp (e / 2 * I) * Complex.exp (e / 2 * I) := by
          rw [← Complex.exp_add]; congr 1; ring
        have h2 : Complex.exp (-(e / 2) * I) * Complex.exp (e / 2 * I) = 1 := by
          rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
        rw [Complex.sin, h1]
        linear_combination (Complex.exp (-(e / 2) * I) * Complex.exp (e / 2 * I) -
          Complex.exp (e / 2 * I) * Complex.exp (e / 2 * I)) * I_sq - h2
      have harg : ∀ φ : ℝ, -π < φ → φ ≤ π →
          ((2 * Real.sin (d / 2) : ℝ) * Complex.exp (φ * I)) ^ (1 / 2 : ℂ) =
            ((2 * Real.sin (d / 2)) ^ (1 / 2 : ℝ) : ℝ) * Complex.exp (φ / 2 * I) := by
        intro φ h1 h2
        have hpos : 0 < 2 * Real.sin (d / 2) := by positivity
        have he : ((2 * Real.sin (d / 2) : ℝ) : ℂ) * Complex.exp (φ * I) =
            Complex.exp ((Real.log (2 * Real.sin (d / 2)) : ℝ) + φ * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos]
        rw [he, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
          Complex.log_exp (by simpa using h1) (by simpa using h2), Real.rpow_def_of_pos hpos,
          Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have e1 : 1 - Complex.exp (-d * I) =
          (2 * Real.sin (d / 2) : ℝ) * Complex.exp ((π / 2 - d / 2 : ℝ) * I) := by
        rw [hform, show ((π / 2 - d / 2 : ℝ) : ℂ) * I = π / 2 * I + -d / 2 * I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_div_two_mul_I, neg_div, Complex.sin_neg]
        push_cast
        ring
      have e2 : 1 - Complex.exp (d * I) =
          (2 * Real.sin (d / 2) : ℝ) * Complex.exp ((d / 2 - π / 2 : ℝ) * I) := by
        rw [hform, show ((d / 2 - π / 2 : ℝ) : ℂ) * I = -(π / 2 * I) + d / 2 * I by push_cast; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
        push_cast
        ring
      rw [e1, e2, harg _ (by linarith) (by linarith), harg _ (by linarith) (by linarith)]
      rw [mul_left_comm (I * _)]
      congr 1
      rw [mul_assoc, ← Complex.exp_add]
      nth_rewrite 2 [← Complex.exp_pi_div_two_mul_I]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rcases lt_or_gt_of_ne hδ with hd | hd
    · have e := hnn (-δ) (by linarith) (by rw [abs_of_neg hd] at hδ'; linarith)
      push_cast at e
      simp only [neg_neg] at e
      rw [← hA, ← hB] at e
      rw [if_pos hd, e]
      have h2 : Complex.exp ((θ + δ) / 2 * I) = Complex.exp (θ / 2 * I) * Complex.exp
          (δ / 2 * I) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [h2]
      linear_combination (Complex.exp (θ / 2 * I) * Complex.exp (δ / 2 * I) * A) * I_sq
    · have e := hnn δ hd (by rwa [abs_of_pos hd] at hδ')
      rw [← hA, ← hB] at e
      rw [if_neg (by linarith : ¬δ < 0), e]
      have h2 : Complex.exp ((θ + δ) / 2 * I) * Complex.exp (-δ / 2 * I) =
          Complex.exp (θ / 2 * I) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (I * B) * h2
  rw [hw0, ← hA, hrim]
  simp only [w] at *
  split_ifs at hAB ⊢
  · linear_combination (I ^ 2 * Complex.exp ((θ + δ) / 2 * I) *
      (1 - γ 1 * Complex.exp (-(θ + δ) * I)) ^ (1 / 2 : ℂ)) * hAB +
      (-I * Complex.exp (θ / 2 * I) * B * Complex.exp ((θ + δ) / 2 * I) *
        (1 - γ 1 * Complex.exp (-(θ + δ) * I)) ^ (1 / 2 : ℂ)) * I_sq
  · linear_combination (I ^ 2 * Complex.exp ((θ + δ) / 2 * I) *
      (1 - γ 1 * Complex.exp (-(θ + δ) * I)) ^ (1 / 2 : ℂ)) * hAB +
      (I * Complex.exp (θ / 2 * I) * B * Complex.exp ((θ + δ) / 2 * I) *
        (1 - γ 1 * Complex.exp (-(θ + δ) * I)) ^ (1 / 2 : ℂ)) * I_sq

/-- Two half-edges from the circle start at different points. -/
theorem rim_injective (h : D.IsDisc) {a b : TangleEnd κ} (ha : a ∈ D.rim) (hb : b ∈ D.rim)
    (e : D.germ a 0 = D.germ b 0) : a = b := by
  rw [h.germ_rim a ha, h.germ_rim b hb] at e
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hm' : D.angle a = D.angle b + m * (2 * π) := by simpa using congrArg Complex.im hm
  have h1 : (m : ℝ) < (1 : ℤ) := by push_cast; nlinarith [h.rim_turn a ha b hb, Real.pi_pos]
  have h2 : ((-1 : ℤ) : ℝ) < m := by push_cast; nlinarith [h.rim_turn b hb a ha, Real.pi_pos]
  have h0 : m = 0 := by
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  rw [h0, Int.cast_zero, zero_mul, add_zero] at hm'
  by_contra hne
  have : Std.Symm fun a b : TangleEnd κ => D.angle a ≠ D.angle b := ⟨fun _ _ hh => Ne.symm hh⟩
  exact List.Pairwise.forall (R := fun a b : TangleEnd κ => D.angle a ≠ D.angle b)
    (h.rim_sorted.imp fun hlt => hlt.ne') ha hb hne hm'

/-- Just clockwise of an end on the circle the colour is that of the left side of its half-edge,
just anticlockwise that of the right side. -/
theorem eventually_colour_rim (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false)
    {a : TangleEnd κ} (ha : a ∈ D.rim) :
    ∀ᶠ δ : ℝ in 𝓝[≠] 0, D.colour E (Complex.exp ((D.angle a + δ) * I)) =
      (if δ < 0 then D.side E a else D.side E a.flip) := by
  classical
  set θ := D.angle a with hθ
  set γ := D.germ a with hγdef
  have hA := isArc_germ h a
  have hγ : ContinuousOn γ (Icc 0 1) := hA.continuousOn
  have h0 : γ 0 = Complex.exp (θ * I) := h.germ_rim a ha
  have hp1 : ‖Complex.exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hstart : ∀ b : TangleEnd κ, b ≠ a → D.germ b 0 ≠ Complex.exp (θ * I) := fun b hb e => by
    rcases germ_start h b with ⟨v, -, e'⟩ | ⟨hb', -⟩
    · have := h.vertex_mem v
      rw [← e', e, hp1] at this
      exact lt_irrefl _ this
    · exact hb (rim_injective h hb' ha (e.trans (h.germ_rim a ha).symm))
  have h1 : γ 1 ≠ Complex.exp (θ * I) := by
    have := hstart a.flip (flip_ne a)
    rwa [germ_flip, sub_zero] at this
  have hedge : ∀ e, e ≠ a.1 → ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ≠ Complex.exp (θ * I) :=
    fun e he t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | h₀
      · have := hstart (e, true) fun e' => he (congrArg Prod.fst e')
        simpa [germ] using this
      rcases eq_or_lt_of_le ht.2 with rfl | h₁
      · have := hstart (e, false) fun e' => he (congrArg Prod.fst e')
        simpa [germ] using this
      intro e'
      have := (h.edge_mem e t ⟨h₀, h₁⟩).1
      rw [e', hp1] at this
      exact lt_irrefl _ this
  -- the factors that are continuous at the end
  let Den : ℂ → ℂ := fun z => D.vertexRoot E z *
    ∏ b ∈ (D.rimChosen E).erase a, rimRoot (D.angle b) z
  let Rest : ℂ → ℂ := fun z =>
    (∏ e ∈ (chosen E).erase a.1, rootProduct (D.edge e) 0 1 z) / Den z
  have hends : ∀ z, D.endsRoot E z = (if E a.1 then rimRoot θ z else 1) * Den z := fun z => by
    by_cases hEa : E a.1 = true
    · rw [if_pos hEa, endsRoot, ← Finset.mul_prod_erase _ _
        (show a ∈ D.rimChosen E by simp [rimChosen, ha, hEa])]
      simp only [Den, hθ]
      ring
    · rw [if_neg hEa, one_mul, endsRoot]
      simp only [Den]
      rw [Finset.erase_eq_of_notMem (show a ∉ D.rimChosen E by simp [rimChosen, hEa])]
  have hDen : Den (Complex.exp (θ * I)) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (sub_ne_zero.2
      fun e => ?_)) (Finset.prod_ne_zero_iff.2 fun b hb e => ?_)
    · have := h.vertex_mem v
      rw [e, hp1] at this
      exact lt_irrefl _ this
    · obtain ⟨hne, hb⟩ := Finset.mem_erase.1 hb
      have := rimRoot_sq (D.angle b) (Complex.exp (θ * I))
      rw [e, zero_pow two_ne_zero] at this
      refine hstart b hne ?_
      rw [h.germ_rim b (List.mem_toFinset.1 (Finset.mem_filter.1 hb).1)]
      exact sub_eq_zero.1 this.symm
  have hRest : ContinuousWithinAt Rest (closedBall 0 1) (Complex.exp (θ * I)) := by
    refine (tendsto_finsetProd _ fun e he => ?_).div
      ((continuous_vertexRoot.continuousWithinAt.mul (tendsto_finsetProd _ fun b hb => ?_))) hDen
    · exact (continuousAt_rootProduct zero_le_one (h.continuousOn e)
        (hedge e (Finset.ne_of_mem_erase he))).continuousWithinAt
    · obtain ⟨hne, hb⟩ := Finset.mem_erase.1 hb
      refine continuousWithinAt_rimRoot hp1.le fun e => hstart b hne ?_
      rw [h.germ_rim b (List.mem_toFinset.1 (Finset.mem_filter.1 hb).1), ← e]
  let c : ℝ → ℂ := fun δ => I * Complex.exp ((θ + δ) / 2 * I) *
    (1 - γ 1 * Complex.exp (-(θ + δ) * I)) ^ (1 / 2 : ℂ)
  have hc0 : c 0 = I * rimRoot θ (γ 1) := by
    simp only [c, rimRoot, ofReal_zero, add_zero]; ring
  have hγ1 : ‖γ 1‖ ≤ 1 := norm_germ_le h a (by simp)
  have hc : ContinuousAt c 0 := by
    refine
        (by fun_prop : Continuous fun δ : ℝ => I * Complex.exp ((θ + δ) / 2 * I)).continuousAt.mul
      (ContinuousAt.comp' (f := fun δ : ℝ => 1 - γ 1 * Complex.exp (-(θ + δ) * I))
        (continuousAt_cpow_const (one_sub_mem_slitPlane ?_ fun e => h1 ?_))
        (by fun_prop : Continuous fun δ : ℝ => 1 - γ 1 * Complex.exp (-(θ + δ) * I)).continuousAt)
    · simpa [Complex.norm_exp] using hγ1
    · calc γ 1 = γ 1 * Complex.exp (-(θ + (0 : ℝ)) * I) * Complex.exp (θ * I) := by
            rw [mul_assoc, ← Complex.exp_add, ofReal_zero, add_zero, neg_mul, neg_add_cancel,
              Complex.exp_zero, mul_one]
        _ = _ := by rw [e, one_mul]
  set S := D.side E a with hS
  set M : ℝ → ℂ := fun δ => (if E a.1 then c δ else 1) * Rest (Complex.exp ((θ + δ) * I)) with hM
  have hzc : Continuous fun δ : ℝ => Complex.exp ((θ + δ) * I) := by fun_prop
  have hM0 : Tendsto M (𝓝 0) (𝓝 (M 0)) := by
    refine ContinuousAt.mul ?_ ?_
    · split_ifs
      · exact hc
      · exact continuousAt_const
    · have hw : ContinuousWithinAt Rest (closedBall 0 1) (Complex.exp ((θ + (0 : ℝ)) * I)) := by
        simpa using hRest
      have := hw.comp (t := closedBall 0 1) (s := univ)
        (f := fun δ : ℝ => Complex.exp ((θ + δ) * I)) hzc.continuousWithinAt fun δ _ => by
          simp [Complex.norm_exp]
      exact continuousWithinAt_univ _ _ |>.1 this
  -- its value is the colour of the side
  have hMS : M 0 = S := by
    have hM0' : M 0 = (if E a.1 then I * rimRoot θ (γ 1) else 1) * Rest (Complex.exp (θ * I)) := by
      simp only [hM, hc0, ofReal_zero, add_zero]
    rw [hM0']
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    have hgz : Tendsto γ (𝓝[>] 0) (𝓝[closedBall 0 1] (Complex.exp (θ * I))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun s hs =>
        mem_closedBall_zero_iff.2 (germ_mem h a hs).1.le⟩
      rw [← h0]
      exact (hγ 0 (by simp)).tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self))
    have hself : Tendsto (fun s => if E a.1 then sideValue γ s / rimRoot θ (γ s) else 1)
        (𝓝[>] 0) (𝓝 (if E a.1 then I * rimRoot θ (γ 1) else 1)) := by
      split_ifs
      · obtain ⟨hRc, hR2⟩ := hA.secantRoot_spec
        have hp : MapsTo (fun s : ℝ => ((0 : ℝ), s)) (Ioc 0 1) (secantPairs γ) := fun s hs => by
          refine ⟨le_rfl, hs.1, hs.2, ?_⟩
          rcases eq_or_lt_of_le hs.2 with rfl | hs'
          · rw [h0]; exact h1.symm
          · exact hA.ne 0 s le_rfl hs.1 hs.2 (.inr hs')
        have hne : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ≠ Complex.exp (θ * I) := fun s hs e =>
          (hp hs).2.2.2 (h0.trans e.symm)
        have hr0 : ∀ s ∈ Ioc (0 : ℝ) 1, I * rimRoot θ (γ s) ≠ 0 := fun s hs e => by
          have := rimRoot_sq θ (γ s)
          rw [(mul_eq_zero.1 e).resolve_left I_ne_zero, zero_pow two_ne_zero] at this
          exact hne s hs (sub_eq_zero.1 this.symm).symm
        have hrel := isPreconnected_Ioc.eq_or_eq_neg_of_sq_eq
          (f := fun s => secantRoot γ (0, s)) (g := fun s => I * rimRoot θ (γ s))
          (hRc.comp (by fun_prop) hp)
          (continuousOn_const.mul fun s hs => (continuousWithinAt_rimRoot
            (norm_germ_le h a (Ioc_subset_Icc_self hs)) (hne s hs)).comp
              ((hγ s (Ioc_subset_Icc_self hs)).mono Ioc_subset_Icc_self)
              fun t ht => mem_closedBall_zero_iff.2 (norm_germ_le h a (Ioc_subset_Icc_self ht)))
          (fun s hs => by
            simp only [Pi.pow_apply]
            rw [hR2 _ (hp hs), mul_pow, I_sq, rimRoot_sq, ← h0]
            ring)
          (fun {s} hs => hr0 s hs)
        obtain ⟨σ, hσ, hrel⟩ : ∃ σ : ℂ, σ * σ = 1 ∧
            ∀ s ∈ Ioc (0 : ℝ) 1, secantRoot γ (0, s) = σ * (I * rimRoot θ (γ s)) := by
          rcases hrel with e | e
          · exact ⟨1, one_mul 1, fun s hs => by rw [one_mul]; exact e hs⟩
          · exact ⟨-1, by norm_num, fun s hs => by rw [neg_one_mul]; exact e hs⟩
        have hlim : Tendsto (fun s => σ * secantRoot γ (s, 1)) (𝓝[>] 0)
            (𝓝 (σ * secantRoot γ (0, 1))) := by
          refine (((hRc.comp (by fun_prop) (fun s hs => ?_ :
            MapsTo (fun s : ℝ => (s, (1 : ℝ))) (Ico 0 1) (secantPairs γ))) 0
              (left_mem_Ico.2 one_pos)).tendsto.mono_left (nhdsWithin_le_of_mem
              (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Ico_self))).const_mul _
          rcases eq_or_lt_of_le hs.1 with rfl | hs'
          · exact hp (right_mem_Ioc.2 one_pos)
          · exact hA.mem_secantPairs hs.1 hs.2 le_rfl (.inl hs')
        rw [hrel 1 (right_mem_Ioc.2 one_pos), ← mul_assoc, hσ, one_mul] at hlim
        refine hlim.congr' ?_
        filter_upwards [hev] with s hs
        rw [eq_div_iff (right_ne_zero_of_mul (hr0 s ⟨hs.1, hs.2.le⟩)), sideValue,
          hrel s ⟨hs.1, hs.2.le⟩]
        linear_combination (σ * rimRoot θ (γ s) * secantRoot γ (s, 1)) * I_sq
      · exact tendsto_const_nhds
    have hall := hself.mul (hRest.tendsto.comp hgz)
    have heq : ∀ᶠ s : ℝ in 𝓝[>] 0,
        (if E a.1 then sideValue γ s / rimRoot θ (γ s) else 1) * Rest (γ s) = S := by
      filter_upwards [hev] with s hs
      rw [hS, ← sideAt_eq h hE a hs, sideAt, ← hγdef, hends]
      simp only [Rest]
      split_ifs <;> ring
    exact tendsto_nhds_unique hall (tendsto_const_nhds.congr' (heq.mono fun s hs => hs.symm))
  rw [hMS] at hM0
  have hevN : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ ≠ 0 ∧ |δ| < π ∧
      (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ≠ Complex.exp ((θ + δ) * I)) := by
    have hπ : ∀ᶠ δ : ℝ in 𝓝 0, |δ| < π :=
      (continuous_abs.tendsto (0 : ℝ)).eventually (Iio_mem_nhds (by simp [Real.pi_pos]))
    have hb : ∀ b : TangleEnd κ, ∀ᶠ δ : ℝ in 𝓝[≠] 0,
        D.germ b 0 ≠ Complex.exp ((θ + δ) * I) := fun b => by
      by_cases hba : b = a
      · subst hba
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hπ] with δ hδ hδ' e
        rw [show D.germ b 0 = Complex.exp (θ * I) from h0] at e
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
        have hm' : θ = θ + δ + m * (2 * π) := by simpa using congrArg Complex.im hm
        replace hδ : δ ≠ 0 := hδ
        rcases abs_lt.1 hδ' with ⟨l1, l2⟩
        have h1' : (m : ℝ) < (1 : ℤ) := by push_cast; nlinarith [Real.pi_pos]
        have h2' : ((-1 : ℤ) : ℝ) < m := by push_cast; nlinarith [Real.pi_pos]
        have := Int.cast_lt.1 h1'
        have := Int.cast_lt.1 h2'
        obtain rfl : m = 0 := by omega
        simp at hm'
        exact hδ hm'
      · refine nhdsWithin_le_nhds ((hzc.tendsto 0).eventually (IsOpen.mem_nhds isOpen_ne ?_) |>.mono
          fun δ hδ => Ne.symm hδ)
        simpa using (hstart b hba).symm
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hπ, eventually_all.2 hb]
      with δ hδ hδ' hb
    refine ⟨hδ, hδ', fun e t ht => ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h₀
    · simpa [germ] using hb (e, true)
    rcases eq_or_lt_of_le ht.2 with rfl | h₁
    · simpa [germ] using hb (e, false)
    intro e'
    have := (h.edge_mem e t ⟨h₀, h₁⟩).1
    rw [e'] at this
    simp [Complex.norm_exp] at this
  filter_upwards [hevN, nhdsWithin_le_nhds (hM0 (ball_mem_nhds _ one_pos))] with δ hδ hMδ
  obtain ⟨hδ0, hδπ, hoff⟩ := hδ
  set z := Complex.exp ((θ + δ) * I)
  have hcol : D.colour E z = (if E a.1 then (if δ < 0 then 1 else -1) else 1) * M δ := by
    simp only [hM, Rest]
    rw [colour, hends]
    by_cases hEa : E a.1 = true
    · have hr : rimRoot θ z ≠ 0 := fun e => by
        have := rimRoot_sq θ z
        rw [e, zero_pow two_ne_zero, ← h0] at this
        obtain ⟨t, ht, e'⟩ := germ_mem_range (D := D) a (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
        exact hoff _ t ht (e'.trans (sub_eq_zero.1 this.symm))
      have hoffγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z := fun t ht => by
        obtain ⟨t', ht', e'⟩ := germ_mem_range (D := D) a ht
        rw [hγdef, ← e']; exact hoff _ t' ht'
      have hP : rootProduct (D.edge a.1) 0 1 z = rootProduct γ 0 1 z := by
        obtain ⟨e, _ | _⟩ := a
        · exact (rootProduct_reverse (h.continuousOn e) (hoff e)).symm
        · rfl
      rw [← Finset.mul_prod_erase _ _ (show a.1 ∈ chosen E by simp [chosen, hEa]), hP,
        rootProduct_div_rimRoot hγ h0 (fun t ht => norm_germ_le h a ht) hoffγ hδ0 hδπ]
      simp only [if_pos hEa, c]
      rw [show ∀ X R Q N : ℂ, R ≠ 0 → X * R * Q / (R * N) = X * Q / N from
        fun X R Q N hR => by field_simp [hR]]
      · simp only [z]
        split_ifs <;> ring
      · exact hr
    · rw [if_neg hEa, if_neg hEa, if_neg hEa,
        Finset.erase_eq_of_notMem (show a.1 ∉ chosen E by simp [chosen, hEa])]
      simp [z]
  have hsq := colour_sq h hE (z := z) fun e _ => hoff e
  have hSq : S ^ 2 = 1 := by
    have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    exact sideAt_sq h hE a h2
  have hMS' : M δ = S := by
    have hM2 : M δ ^ 2 = 1 := by
      rw [hcol, mul_pow] at hsq
      split_ifs at hsq <;> simpa using hsq
    rcases sq_eq_one_iff.1 hM2 with e | e <;> rcases sq_eq_one_iff.1 hSq with e' | e' <;>
      first
      | (rw [e, e']; done)
      | exfalso
        simp only [mem_preimage, mem_ball, e, e', dist_eq_norm] at hMδ
        norm_num at hMδ
  rw [hcol, hMS', side_flip h hE a, ← hS]
  split_ifs <;> ring

/-- The right side of an end on the circle is the left side of the next one clockwise. -/
theorem side_rim (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) (i : ℕ)
    (hi : i + 1 < D.rim.length) : D.side E D.rim[i] = D.side E D.rim[i + 1].flip := by
  set a := D.rim[i]
  set b := D.rim[i + 1]
  have ha : a ∈ D.rim := List.getElem_mem _
  have hb : b ∈ D.rim := List.getElem_mem _
  have hpw := List.pairwise_iff_getElem.1 h.rim_sorted
  have hab : D.angle b < D.angle a := hpw i (i + 1) (by omega) hi (by omega)
  have hgap : 0 < D.angle a - D.angle b := sub_pos.2 hab
  obtain ⟨x, hx, hxc⟩ := (((eventually_colour_rim h hE ha).filter_mono (nhdsWithin_mono _
      fun _ hx => ne_of_lt (mem_Iio.1 hx))).and
    (Ioo_mem_nhdsLT (show -(D.angle a - D.angle b) < 0 by linarith))).exists
  obtain ⟨y, hy, hyc⟩ := (((eventually_colour_rim h hE hb).filter_mono (nhdsWithin_mono _
      fun _ hy => ne_of_gt (mem_Ioi.1 hy))).and (Ioo_mem_nhdsGT hgap)).exists
  rw [if_pos hxc.2] at hx
  rw [if_neg (not_lt.2 hyc.1.le)] at hy
  rw [← hx, ← hy]
  refine colour_eq_of_isPreconnected h hE
    (s := (fun φ : ℝ => Complex.exp (φ * I)) '' Ioo (D.angle b) (D.angle a))
    (isPreconnected_Ioo.image _ (by fun_prop)) ?_ ?_
    ⟨D.angle a + x, ⟨by linarith [hxc.1], by linarith [hxc.2]⟩, by push_cast; rfl⟩
    ⟨D.angle b + y, ⟨by linarith [hyc.1], by linarith [hyc.2]⟩, by push_cast; rfl⟩
  · rintro _ ⟨φ, -, rfl⟩
    simp [Complex.norm_exp_ofReal_mul_I]
  rintro _ ⟨φ, hφ, rfl⟩ e - t ht e'
  have key : ∀ c : TangleEnd κ, D.germ c 0 ≠ Complex.exp (φ * I) := fun c ec => by
    rcases germ_start h c with ⟨v, -, ev⟩ | ⟨hc, ev⟩
    · have := h.vertex_mem v
      rw [← ev, ec, Complex.norm_exp_ofReal_mul_I] at this
      exact lt_irrefl _ this
    rw [ev] at ec
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 ec
    have hm' : D.angle c = φ + m * (2 * π) := by simpa using congrArg Complex.im hm
    have h1 : (m : ℝ) < (1 : ℤ) := by
      push_cast; nlinarith [h.rim_turn c hc b hb, hφ.1, Real.pi_pos]
    have h2 : ((-1 : ℤ) : ℝ) < m := by
      push_cast; nlinarith [h.rim_turn a ha c hc, hφ.2, Real.pi_pos]
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, zero_mul, add_zero] at hm'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    rcases lt_trichotomy j i with hji | rfl | hji
    · linarith [hpw j i hj (by omega) hji, hφ.2]
    · exact absurd hm' (ne_of_gt hφ.2)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hji) with rfl | hji'
      · exact absurd hm' (ne_of_lt hφ.1)
      · linarith [hpw (i + 1) j hi hj hji', hφ.1]
  rcases eq_or_lt_of_le ht.1 with rfl | h₀
  · exact key (e, true) (by simpa [germ] using e')
  rcases eq_or_lt_of_le ht.2 with rfl | h₁
  · exact key (e, false) (by simpa [germ] using e')
  have := (h.edge_mem e t ⟨h₀, h₁⟩).1
  rw [e', Complex.norm_exp_ofReal_mul_I] at this
  exact lt_irrefl _ this

/-- The words of a drawing in the disc, with that of the circle, are planar. -/
theorem isPlanar (h : D.IsDisc) {l : List ι} (hl : l.Nodup) (hl' : ∀ v, v ∈ l) :
    IsPlanar (l.map D.word ++ [D.rim]) := by
  classical
  have hmem : ∀ a : TangleEnd κ, a ∈ (l.map D.word ++ [D.rim]).flatten := fun a => by
    rcases h.mem a with ha | ⟨v, hv⟩
    · simp [ha]
    · simp only [List.flatten_append, List.mem_append, List.mem_flatten, List.mem_map]
      exact .inl ⟨_, ⟨v, hl' v, rfl⟩, hv⟩
  refine ⟨?_, fun a _ => hmem _, fun E hE => ?_⟩
  · rw [List.flatten_append, List.nodup_append, List.nodup_flatten]
    refine ⟨⟨fun w hw => ?_, List.pairwise_map.2 (hl.imp fun {u v} huv a hu hv => ?_)⟩, ?_, ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
      exact h.nodup_word v
    · exact huv (h.vertex_injective (by rw [← h.germ_word u a hu, ← h.germ_word v a hv]))
    · rw [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact h.rim_sorted.imp fun hab e => hab.ne (congrArg D.angle e).symm
    · intro a ha b hb e
      subst e
      obtain ⟨w, hw, haw⟩ := List.mem_flatten.1 ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
      simp at hb
      have := h.vertex_mem v
      rw [← h.germ_word v a haw, h.germ_rim a hb, Complex.norm_exp_ofReal_mul_I] at this
      exact lt_irrefl _ this
  have hEv : ∀ v, parity E (D.word v) = false := fun v =>
    hE _ (List.mem_append_left _ (List.mem_map.2 ⟨v, hl' v, rfl⟩))
  have hflip : ∀ a, decide (D.side E a.flip = 1) = xor (decide (D.side E a = 1)) (E a.1) :=
    fun a => by
      have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      rw [side_flip h hEv a]
      rcases sq_eq_one_iff.1 (sideAt_sq h hEv a h2) with e | e <;>
        rw [show D.sideAt E a (1 / 2) = D.side E a from rfl] at e <;> cases E a.1 <;> norm_num [e]
  refine ⟨fun a => decide (D.side E a = 1), fun a _ => hflip a, fun w hw => ?_⟩
  refine exists_follows (hE w hw) fun i hi => ?_
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
    simp only [side_word h hEv v i hi, hflip, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · obtain rfl := List.mem_singleton.1 hw
    simp only [side_rim h hEv i hi, hflip, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

end Drawing

end Canon.StringNet.PlanarWords
