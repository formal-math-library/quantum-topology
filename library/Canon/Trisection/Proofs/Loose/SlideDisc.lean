/-
A circle slid over a hole, in three colours.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.CircleBand
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.SlideEdge
import Canon.Trisection.Proofs.Loose.SlideBand
import Canon.Trisection.Proofs.Loose.Value

/-!
# A circle slid over a hole

In a plane chart of the complement of the curves of one colour let a small circle about the origin
go onto one of these curves.  A further circle of the colour which nearly touches it may be
replaced by the edge of the union of the two discs without changing the value.  The curves of the
other colours may cross one another.

## Main results

* `HandleCalculus.IsLooseSystem.option`: a system with a further curve.
* `HandleCalculus.IsLooseSystem.exists_discSlide`.
-/

open Set Function Metric Filter Topology Module Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {I : Type*} {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {col : I → Fin 3} {γ : I → SimpleClosedCurve (𝓡 2) F}

/-- A loose system with a further curve of colour `c` is loose when the curve misses those of its
colour, is transverse to the others and misses their crossings. -/
theorem IsLooseSystem.option (hl : IsLooseSystem col γ) {c : Fin 3}
    {S : SimpleClosedCurve (𝓡 2) F} (hd : ∀ i, col i = c → Disjoint (γ i).range S.range)
    (ht : ∀ i, col i ≠ c → S.IsTransverse (γ i))
    (hc : ∀ i i', col i ≠ c → col i' ≠ c → col i ≠ col i' → ∀ z ∈ S.range,
      z ∈ (γ i).range → z ∉ (γ i').range) :
    IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim S γ) := by
  refine ⟨fun i i' h hne => ?_, fun i i' h => ?_, fun i i' i'' h₁ h₂ h₃ z hz hz' hz'' => ?_⟩
  · rcases i with _ | i <;> rcases i' with _ | i'
    · exact absurd rfl hne
    · exact (hd i' h.symm).symm
    · exact hd i h
    · exact hl.disjoint i i' h fun e' => hne (e' ▸ rfl)
  · rcases i with _ | i <;> rcases i' with _ | i'
    · exact absurd rfl h
    · exact ht i' (Ne.symm h)
    · exact (ht i h).symm
    · exact hl.transverse i i' h
  · rcases i with _ | i <;> rcases i' with _ | i' <;> rcases i'' with _ | i''
    all_goals first
      | exact h₁ rfl
      | exact h₂ rfl
      | exact h₃ rfl
      | exact hl.noTriple i i' i'' h₁ h₂ h₃ z hz hz' hz''
      | exact hc _ _ (Ne.symm h₁) h₃ h₂ z hz hz' hz''
      | exact hc _ _ h₁ (Ne.symm h₂) (Ne.symm h₃) z hz' hz hz''
      | exact hc _ _ (Ne.symm h₃) h₂ h₁ z hz'' hz hz'

universe u

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [Finite I]
  {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R' : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C}

/-- Let `f` map the circle of radius `R` about the origin onto `γ j`, and a set `D`, which has
the outside of this circle near it and the inside of the circle of radius `L - R` about the point
at distance `L` on the axis near it, one to one to the complement of the colour of `j`.  Then a
further circle `S` of this colour about that point and the edge `C` of the union of its disc and
a disc about the origin give the same value. -/
theorem IsLooseSystem.exists_discSlide (hb : IsBracketInput P Q R' ΛA ΛB ΛC)
    (o : ManifoldOrientation (𝓡 2) F) (hl : IsLooseSystem col γ) (j : I)
    {f : EuclideanSpace ℝ (Fin 2) → F} {D : Set (EuclideanSpace ℝ (Fin 2))} {R L δ : ℝ}
    (hR : 0 < R) (hL : 3 * R ≤ L) (hδ : 0 < δ)
    (hfD : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) (hfi : InjOn f D)
    (hDa : ∀ i, col i = col j → ∀ x ∈ D, f x ∉ (γ i).range) (hsph : f '' sphere 0 R = (γ j).range)
    (hsphi : InjOn f (sphere 0 R))
    (hsphd : ∀ x ∈ sphere 0 R, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x)
    (houtD : ∀ x, R < ‖x‖ → ‖x‖ < R + δ → x ∈ D)
    (hinD : ∀ x, L - R - δ < ‖x - turnPolar (0, L)‖ → ‖x - turnPolar (0, L)‖ < L - R → x ∈ D)
    (hp : ∀ i, col i ≠ col j → f (turnPolar (0, R)) ∉ (γ i).range) :
    ∃ (ρ τ : ℝ) (r : ℝ → ℝ) (S C : SimpleClosedCurve (𝓡 2) F), ρ ∈ Ioo (L - R - δ) (L - R) ∧
      0 < ρ ∧ ‖turnPolar (0, L) - turnPolar (0, τ)‖ < ρ ∧
      ContDiff ℝ ∞ r ∧ Periodic r 1 ∧ (∀ t, 0 < r t) ∧
      (∀ t, starPoint (turnPolar (0, τ)) r t ∈ D) ∧
      (∀ t, starPoint (turnPolar (0, τ)) r t ∈ closedBall (turnPolar (0, L)) ρ ∪
        closedBall 0 (R + δ)) ∧
      (∀ t s, r t ≤ s → ρ ≤ ‖turnPolar (0, τ) + turnPolar (t, s) - turnPolar (0, L)‖ ∧
        R < ‖turnPolar (0, τ) + turnPolar (t, s)‖) ∧
      S.range = f '' sphere (turnPolar (0, L)) ρ ∧
      C.range = f '' range (starPoint (turnPolar (0, τ)) r) ∧
      IsLooseSystem (fun i : Option I => i.elim (col j) col) (fun i => i.elim S γ) ∧
      IsLooseSystem (fun i : Option I => i.elim (col j) col) (fun i => i.elim C γ) ∧
      ∀ w, HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim (col j) col)
          (fun i => i.elim C γ) w ↔
        HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim (col j) col)
          (fun i => i.elim S γ) w := by
  classical
  let _ := Fintype.ofFinite I
  set p := turnPolar ((0 : ℝ), R) with hpdef
  set c₂ := turnPolar ((0 : ℝ), L) with hc₂
  have hnp : ‖p‖ = R := by rw [hpdef, norm_turnPolar, abs_of_pos hR]
  -- the band about the hole
  obtain ⟨δ₀, hδ₀, hfA, hfAd⟩ := exists_injOn_annulus hR hsphd hsphi
  set w₁ := δ₀ / 2 with hw₁
  have hw₁0 : 0 < w₁ := half_pos hδ₀.1
  have he := isAnnularBand_comp_turnPolar hδ₀.2.le hw₁0 (by linarith) hfA hfAd 0
  set e : ℝ × ℝ → F := fun q => f (0 + turnPolar (q.1 + 0, R + w₁ * Real.arctan q.2)) with hedef
  have he_eq : ∀ t h, e (t, h) = f (turnPolar (t, R + w₁ * Real.arctan h)) := fun t h => by
    simp [hedef]
  have hrange : (he.parallel 0).range = (γ j).range := by
    rw [← hsph, ← range_starPoint_const _ hR, ← range_comp]
    exact congrArg Set.range (funext fun t => by
      show e (t, 0) = f _
      simp [he_eq, starPoint])
  set γ₀ := Function.update γ j (he.parallel 0) with hγ₀
  have hra : ∀ i, (γ₀ i).range = (γ i).range := fun i => by
    rcases eq_or_ne i j with hi | hi
    · rw [hi, hγ₀, Function.update_self]
      exact hrange
    · rw [hγ₀, Function.update_of_ne hi]
  have hl₀ : IsLooseSystem col γ₀ := hl.of_range_eq hra
  obtain ⟨δ₁, hδ₁, hcopy⟩ := hl₀.exists_isBandCopy o j he
    (fun t => by simp [γ₀]; rfl)
    (fun i hi => by rw [hra i]; simpa [he_eq, ← hpdef] using hp i hi)
  let eB := Fintype.equivFin {i // col i ≠ col j}
  let b : Fin (Fintype.card {i // col i ≠ col j}) → SimpleClosedCurve (𝓡 2) F :=
    fun n => γ (eB.symm n).1
  -- a ball about the point of contact which misses the upper family
  obtain ⟨κ₀, hκ₀, hfree⟩ : ∃ κ₀ > 0, ∀ x ∈ ball p κ₀, ∀ i, f x ∉ (b i).range := by
    have hc : ContinuousAt f p :=
      (hsphd p (mem_sphere_zero_iff_norm.2 hnp)).contMDiffAt.continuousAt
    exact Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun i =>
      hc.eventually ((b i).isCompact_range.isClosed.isOpen_compl.mem_nhds (hp _ (eB.symm i).2)))
  -- the height of the parallel
  obtain ⟨s, hs, η, hηdef, hη, hηδ, hηR, hηL, hηκ⟩ : ∃ s ∈ Ioo 0 δ₁, ∃ η, η = w₁ * Real.arctan s ∧
      0 < η ∧ η < δ ∧ η < R ∧ 2 * L ^ 2 * η < R ^ 3 ∧ √((R + η) ^ 2 - R ^ 2) < κ₀ / 4 := by
    have hη : Continuous fun s => w₁ * Real.arctan s := continuous_const.mul Real.continuous_arctan
    have hlim : ∀ {h : ℝ → ℝ} {B : ℝ}, Continuous h → h 0 < B →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), h (w₁ * Real.arctan s) < B := fun {h B} hh hB =>
      eventually_nhdsWithin_of_eventually_nhds (((hh.comp hη).tendsto 0).eventually
        (gt_mem_nhds (by simpa using hB)))
    have hsmall := (Ioo_mem_nhdsGT hδ₁ : Ioo (0 : ℝ) δ₁ ∈ 𝓝[>] (0 : ℝ))
    obtain ⟨s, hs, h1, h2, h3, h4⟩ := ((eventually_mem_set.2 hsmall).and <|
      (hlim continuous_id hδ).and <| (hlim continuous_id hR).and <|
      (hlim (continuous_const.mul continuous_id) (B := R ^ 3) (h := fun e => 2 * L ^ 2 * e)
        (by simpa using pow_pos hR 3)).and <|
      hlim (h := fun e => √((R + e) ^ 2 - R ^ 2)) (B := κ₀ / 4)
        (((continuous_const.add continuous_id).pow 2).sub continuous_const).sqrt
        (by simpa using hκ₀)).exists
    exact ⟨s, hs, _, rfl, mul_pos hw₁0 (Real.arctan_pos.2 hs.1), h1, h2, h3, h4⟩
  have he_s : ∀ t, e (t, s) = f (turnPolar (t, R + η)) := fun t => by rw [he_eq, hηdef]
  -- the circle about the far point
  have hfA₂ : ∀ x : EuclideanSpace ℝ (Fin 2), |‖x - c₂‖ - (L - R - η / 2)| < η / 2 → x ∈ D :=
    fun x hx => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      exact hinD x (by linarith) (by linarith)
  have he₂ := isAnnularBand_comp_turnPolar (f := f) (c := c₂) (R := L - R - η / 2) (δ := η / 2)
    (w := η / 4) (by linarith) (by positivity) (by linarith) (hfi.mono hfA₂)
    (fun x hx => hfD x (hfA₂ x hx)) (1 / 2)
  obtain ⟨s₂, -, hs₂, hSb⟩ := he₂.exists_isTransverse_parallel b zero_lt_one
    ((hl.finite_crossingSet o).image _)
  set S := he₂.parallel s₂ with hSdef
  set ρ := L - R - η / 2 + η / 4 * Real.arctan s₂ with hρdef
  have hρ : ρ ∈ Ioo (L - (R + η)) (L - R) := by
    have h1 : |η / 4 * Real.arctan s₂| < η / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < η / 4)]
      have : |Real.arctan s₂| < 2 := abs_lt.2
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan s₂, Real.pi_le_four],
          by linarith [Real.arctan_lt_pi_div_two s₂, Real.pi_le_four]⟩
      nlinarith
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    constructor <;> simp only [hρdef] <;> linarith
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hS : ∀ t, S t = f (c₂ + turnPolar (t + 1 / 2, ρ)) := fun t => rfl
  have hρD : ∀ x, ‖x - c₂‖ = ρ → x ∈ D := fun x hx =>
    hinD x (by rw [hx]; linarith [hρ.1]) (hx ▸ hρ.2)
  have hSn : ∀ t, ‖c₂ + turnPolar (t, ρ) - c₂‖ = ρ := fun t => by
    rw [add_sub_cancel_left, norm_turnPolar, abs_of_pos hρ0]
  -- the edge of the union
  obtain ⟨hτR, hτR', hτρ, hκη, hlens, r, hr, hrp, hrle, hrne, hreq, hray⟩ :=
    exists_radius_discSlide (L := L) hR (by linarith) hη (by linarith) hηL hρ.1 hρ.2
      (τ := (L - ρ + (R + η)) / 2) rfl
  set τ := (L - ρ + (R + η)) / 2
  set κ := √((R + η) ^ 2 - R ^ 2) with hκdef
  set z := turnPolar ((0 : ℝ), τ) with hzdef
  set r₁ := rayRadius (turnPolar (0, 0)) z (R + η) with hr₁def
  set r₂ := rayRadius c₂ z ρ with hr₂def
  have hz₁ : ‖turnPolar ((0 : ℝ), (0 : ℝ)) - z‖ < R + η := by
    rwa [hzdef, turnPolar_sub_turnPolar, norm_turnPolar, zero_sub, abs_neg,
      abs_of_pos (hR.trans hτR)]
  have hτL : τ < L := by linarith
  have hz₂ : ‖c₂ - z‖ < ρ := by
    rwa [hzdef, hc₂, turnPolar_sub_turnPolar, norm_turnPolar, abs_of_pos (sub_pos.2 hτL)]
  have hr₂pos := rayRadius_pos hz₂
  have hr₁pos := rayRadius_pos hz₁
  have hrpos : ∀ t, 0 < r t := fun t => (hr₂pos t).trans_le (hrle t).1
  have hzp : ∀ x, ‖x - z‖ ≤ κ → x ∈ ball p κ₀ := fun x hx => by
    have : ‖z - p‖ < η := by
      rw [hzdef, hpdef, turnPolar_sub_turnPolar, norm_turnPolar, abs_of_pos (sub_pos.2 hτR)]
      linarith
    rw [mem_ball_iff_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub x z p]
  have hR₁ : ∀ t, ‖starPoint z r₁ t‖ = R + η := fun t => by
    simpa [r₁, turnPolar_zero_right] using norm_starPoint_rayRadius_sub hz₁ t
  have hR₂ : ∀ t, ‖starPoint z r₂ t - c₂‖ = ρ := norm_starPoint_rayRadius_sub hz₂
  have hfar : ∀ t s, r t ≤ s → ρ ≤ ‖z + turnPolar (t, s) - c₂‖ ∧
      R < ‖z + turnPolar (t, s)‖ := fun t s hs => by
    have hs0 : 0 ≤ s := (hrpos t).le.trans hs
    exact ⟨not_lt.1 fun h => ((norm_add_turnPolar_sub_lt_iff hz₂ hs0).1 h).not_ge
      ((hrle t).1.trans hs), not_le.1 fun h => (hray t s hs0 h).not_ge hs⟩
  have hnear : ∀ t, starPoint z r t ∈ closedBall c₂ ρ ∪ closedBall 0 (R + η) := fun t => by
    have hle := (hrle t).2
    rcases le_max_iff.1 hle with h | h
    · refine .inr (mem_closedBall_zero_iff.2 ?_)
      rcases h.lt_or_eq with h | h
      · have := (norm_add_turnPolar_sub_lt_iff hz₁ (hrpos t).le).2 h
        rw [turnPolar_zero_right, sub_zero] at this
        exact this.le
      · rw [starPoint, h]
        exact (hR₁ t).le
    · refine .inl (mem_closedBall_iff_norm.2 ?_)
      rcases h.lt_or_eq with h | h
      · exact ((norm_add_turnPolar_sub_lt_iff hz₂ (hrpos t).le).2 h).le
      · rw [starPoint, h]
        exact (hR₂ t).le
  have hCD : ∀ t, starPoint z r t ∈ D := fun t => by
    obtain ⟨h1, h2⟩ := hfar t (r t) le_rfl
    rcases hnear t with h | h
    · exact hρD _ ((mem_closedBall_iff_norm.1 h).antisymm h1)
    · exact houtD _ h2 ((mem_closedBall_zero_iff.1 h).trans_lt (by linarith))
  obtain ⟨C₀, hC₀⟩ := exists_curve_starPoint hr hrp hrpos (fun t => hfD _ (hCD t))
    (hfi.mono (range_subset_iff.2 hCD))
  have hC₀' : ∀ t, C₀ t = f (starPoint z r t) := congrFun hC₀
  have hκR : κ < 2 * R := by
    rw [hκdef, Real.sqrt_lt' (by positivity)]
    nlinarith
  obtain ⟨C, hole, φ, ψ, θ, hCr, hC0, hcase, hontoP, hontoS, horder⟩ := exists_slideCurve o
    (b := b) (P := he.parallel s) (S := S) (R' := R + η) (hR.trans hτR) hτR' hτL hτρ
    (by linarith [hρ.2]) (fun t => he_s t) hS hC₀' hlens
    (fun x hx i => hfree x (hzp x hx) i) (fun t => (hrle t).1) (fun t => (hrle t).2) hrne hreq
    (hfi.mono fun x hx => hρD x (mem_sphere_iff_norm.1 hx)) hSb
    (by linarith [hρ.1]) (by linarith [hρ.1])
  have hfib : ∀ i, col i ≠ col j → ∃ n, b n = γ i := fun i hi => ⟨eB ⟨i, hi⟩, by simp [b]⟩
  have hoth : ∀ i, col i ≠ col j → γ₀ i = γ i := fun i hi =>
    Function.update_of_ne (fun h : i = j => hi (congrArg col h)) _ _
  obtain ⟨st, U, V, hcopies⟩ := hcopy s hs
  have hlS : IsLooseSystem (fun i : Option I => i.elim (col j) col) (fun i => i.elim S γ) := by
    refine hl.option (fun i hi => disjoint_right.2 fun x ⟨t, ht⟩ hx => ?_) (fun i hi => ?_)
      fun i i' _ _ hne z ⟨t, ht⟩ hz hz' => hs₂ ⟨z, ⟨i, i', hne, hz, hz'⟩, ?_⟩
    · exact hDa i hi _ (hρD _ (hSn (t + 1 / 2))) (show f _ ∈ _ by rw [← hS]; exact ht ▸ hx)
    · obtain ⟨n, hn⟩ := hfib i hi
      exact hn ▸ hSb n
    · rw [← ht]
      exact he₂.bandHeight_apply (t, s₂)
  have hrS : ∀ T : SimpleClosedCurve (𝓡 2) F, ∀ i : Option I,
      (i.elim T γ₀).range = (i.elim T γ).range := fun T i => by
    rcases i with _ | i
    exacts [rfl, hra i]
  have hlS₀ := hlS.of_range_eq (hrS S)
  have hfollow : IsBandFollower γ₀ col j he s S C hole φ ψ θ := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' t ht t' ht' hm hm' => ?_⟩
    · rw [hra i]
      exact disjoint_right.2 fun x hx hx' => by
        obtain ⟨t, rfl⟩ := hCr.le hx
        exact hDa i hi _ (hCD t) (hC₀' t ▸ hx')
    · rw [hoth i hi]
      obtain ⟨n, hn⟩ := hfib i hi
      rintro _ ⟨⟨w, rfl⟩, hxb⟩ ⟨⟨t, h⟩, ⟨-, hh⟩, hth⟩
      rw [hS] at hth hxb
      rw [he_eq] at hth
      set R'' := R + w₁ * Real.arctan h with hR''
      have h1 : R ≤ R'' ∧ R'' ≤ R + η := by
        simp only [hR'', hηdef]
        constructor
        · linarith [mul_nonneg hw₁0.le (Real.arctan_nonneg.2 hh.1)]
        · linarith [mul_le_mul_of_nonneg_left (Real.arctan_mono hh.2) hw₁0.le]
      have hnorm : ‖turnPolar (t, R'')‖ = R'' := by
        rw [norm_turnPolar, abs_of_nonneg (by linarith)]
      rcases h1.1.lt_or_eq with h2 | h2
      · have hxy := hfi (houtD _ (hnorm.symm ▸ h2) (by rw [hnorm]; linarith)) (hρD _ (hSn _)) hth
        have hball := hlens (a := turnPolar (t, R''))
          ⟨mem_closedBall_iff_norm.2 (by rw [hxy]; exact (hSn _).le),
            mem_closedBall_zero_iff.2 (hnorm.trans_le h1.2)⟩
        exact hfree _ (hzp _ (mem_ball_iff_norm.1 hball).le) n (hn.symm ▸ hxy ▸ hxb)
      · exact hDa j rfl _ (hρD _ (hSn (w + 1 / 2))) (hsph.le ⟨_, mem_sphere_zero_iff_norm.2
          (hnorm.trans h2.symm), hth⟩)
    · rw [hoth i hi]
      obtain ⟨n, hn⟩ := hfib i hi
      intro hmem
      rw [hS, zero_add] at hmem
      refine hfree _ ?_ n (hn.symm ▸ hmem)
      have hcp : c₂ + turnPolar (1 / 2, ρ) - p = turnPolar (0, L - ρ - R) := by
        rw [show (1 / 2 : ℝ) = 0 + 1 / 2 by norm_num, turnPolar_add_half, ← sub_eq_add_neg, hc₂,
          hpdef, turnPolar_sub_turnPolar, turnPolar_sub_turnPolar]
      rw [mem_ball_iff_norm, hcp, norm_turnPolar, abs_of_pos (by linarith [hρ.2])]
      linarith [hρ.1]
    all_goals obtain ⟨n, hn⟩ := hfib i hi
    · rw [hoth i hi, ← hn]; exact hC0 n
    · rw [hoth i hi, ← hn]; exact hcase n
    · rw [hoth i hi, ← hn]; exact hontoP n
    · rw [hoth i hi, ← hn]; exact hontoS n
    · rw [hoth i hi, ← hn] at hm
      obtain ⟨n', hn'⟩ := hfib i' hi'
      rw [hoth i' hi', ← hn'] at hm'
      exact horder t ht t' ht' (mem_iUnion.2 ⟨n, hm⟩) (mem_iUnion.2 ⟨n', hm'⟩)
  have hlC₀ := hfollow.isLooseSystem hl₀ hcopies hlS₀
  have hlC := hlC₀.of_range_eq fun i => (hrS C i).symm
  refine ⟨ρ, τ, r, S, C, ⟨by linarith [hρ.1], hρ.2⟩, hρ0, hz₂, hr, hrp, hrpos, hCD,
    fun t => (hnear t).imp id fun h => closedBall_subset_closedBall (by linarith) h, hfar, ?_,
    ?_, hlS, hlC, fun w => ?_⟩
  · rw [← range_starPoint_const _ hρ0, ← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t + 1 / 2, rfl⟩)
      (range_subset_iff.2 fun t => ⟨t - 1 / 2, ?_⟩)
    rw [hS, sub_add_cancel]
    rfl
  · rw [hCr, ← range_comp, ← hC₀]
    rfl
  · obtain ⟨X, Y, _, _, M, N, pt, pt', left, old, mate, hM, hN, hsl⟩ :=
      hfollow.exists_isSlide o hl₀ (fun t => by simp [γ₀]; rfl) hs.1 hcopies hlS₀
    have hval : N.value P Q R' ΛA ΛB ΛC = M.value P Q R' ΛA ΛB ΛC :=
      hsl.value_eq P Q R' ΛA ΛB ΛC hb.isTriplet hb.cotraceA hb.cotraceB hb.cotraceC
    have hS' : HasLooseValue P Q R' ΛA ΛB ΛC o _ _ (M.value P Q R' ΛA ΛB ΛC) :=
      ⟨X, inferInstance, M, pt, hM, rfl⟩
    have hC' : HasLooseValue P Q R' ΛA ΛB ΛC o _ _ (M.value P Q R' ΛA ΛB ΛC) :=
      ⟨Y, inferInstance, N, pt', hN, hval⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl := (h.congr_range hb hlC (hrS C)).unique hb hlC₀ hC'
      exact hS'.congr_range hb hlS₀ fun i => (hrS S i).symm
    · obtain rfl := (h.congr_range hb hlS (hrS S)).unique hb hlS₀ hS'
      exact hC'.congr_range hb hlC₀ fun i => (hrS C i).symm

end HandleCalculus

end
