import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.RegularHit

/-!
# The box around a regular hit

At a regular hit of a moving curve with a fixed one there are positively embedded boxes in which
the fixed curve runs along the second axis and, at each height, the moving curve at the matching
time runs along the first axis, with the time derivative as vertical vector.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The coordinates of the moving point at horizontal position `p 0` and height `p 2`, shifted by
those of the fixed point at `p 1`. -/
def hitMap (x : M) (Φ : ℝ × ℝ → TangentBundle I M) (k : ℝ → M) (q : ℝ × ℝ × ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : E :=
  (tangentCoord I x (Φ (q.1 + p 2, q.2.1 + p 0))).1 + extChartAt I x (k (q.2.2 + p 1)) -
    extChartAt I x x

/-- A point with small coordinates is close to the origin. -/
lemma dist_zero_lt_of_coord {ε : ℝ} (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ i, |p i| < ε / 2) : dist p 0 < ε := by
  rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h : ∀ i, p i ^ 2 < (ε / 2) ^ 2 := fun i => by
    rw [← sq_abs (p i)]
    exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).2 (hp i)
  nlinarith [h 0, h 1, h 2]

/-- The box around a hit of `Φ` and `k` at `q = (s, t, u)`, with its radius and sign. -/
structure IsHitBox (o : ManifoldOrientation I M) (x : M) (Φ : ℝ × ℝ → TangentBundle I M)
    (k : ℝ → M) (q : ℝ × ℝ × ℝ) (ρ ν : ℝ) : Prop where
  radius_pos : 0 < ρ
  sign : ν = 1 ∨ ν = -1
  positive : ∀ δ μ : ℝ, 0 < δ → 0 < μ → 3 * δ ≤ ρ → 3 * μ ≤ ρ →
    IsPositiveEmbedding o ((extChartAt I x).symm ∘ hitMap I x Φ k q ∘ boxMap δ (ν * μ))
  injOn : InjOn ((extChartAt I x).symm ∘ hitMap I x Φ k q)
    {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < ρ}
  moving : ∀ a c : ℝ, |a| < ρ → |c| < ρ →
    (Φ (q.1 + c, q.2.1 + a)).proj ∈ (extChartAt I x).source
  fixed : ∀ b : ℝ, |b| < ρ → k (q.2.2 + b) ∈ (extChartAt I x).source
  interior : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < ρ) →
    ContDiffAt ℝ ∞ (hitMap I x Φ k q) p ∧
      hitMap I x Φ k q p ∈ interior (extChartAt I x).target

variable {Φ : ℝ × ℝ → TangentBundle I M} {k : ℝ → M} {q : ℝ × ℝ × ℝ} {x : M}

omit [FiniteDimensional ℝ E] in
lemma hasFDerivAt_hitMap (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ) (hk : ContMDiff 𝓘(ℝ) I ∞ k)
    {p : EuclideanSpace ℝ (Fin 3)}
    (h1 : (Φ (q.1 + p 2, q.2.1 + p 0)).proj ∈ (extChartAt I x).source)
    (h2 : k (q.2.2 + p 1) ∈ (extChartAt I x).source) :
    ContDiffAt ℝ ∞ (hitMap I x Φ k q) p ∧ ∀ v, fderiv ℝ (hitMap I x Φ k q) p v =
      v 2 • fderiv ℝ (fun r => (tangentCoord I x (Φ r)).1) (q.1 + p 2, q.2.1 + p 0) (1, 0) +
      v 0 • fderiv ℝ (fun r => (tangentCoord I x (Φ r)).1) (q.1 + p 2, q.2.1 + p 0) (0, 1) +
      v 1 • deriv (extChartAt I x ∘ k) (q.2.2 + p 1) := by
  set C : ℝ × ℝ → E := fun r => (tangentCoord I x (Φ r)).1
  set κ : ℝ → E := extChartAt I x ∘ k
  have hC : ContDiffAt ℝ ∞ C (q.1 + p 2, q.2.1 + p 0) := (contDiffAt_tangentCoord (hΦ _) h1).fst
  have hκ : ContDiffAt ℝ ∞ κ (q.2.2 + p 1) := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp _ (hk _))
  let π₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).prod (EuclideanSpace.proj (𝕜 := ℝ) 0)
  have e₁ : (fun r : EuclideanSpace ℝ (Fin 3) => (q.1 + r 2, q.2.1 + r 0)) =
      fun r => (q.1, q.2.1) + π₁ r := rfl
  have hγ₁ : ContDiff ℝ ∞ fun r : EuclideanSpace ℝ (Fin 3) => (q.1 + r 2, q.2.1 + r 0) := by
    rw [e₁]; exact contDiff_const.add π₁.contDiff
  have hγ₂ : ContDiff ℝ ∞ fun r : EuclideanSpace ℝ (Fin 3) => q.2.2 + r 1 :=
    contDiff_const.add (f := fun _ => q.2.2) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hd₁ : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) => (q.1 + r 2, q.2.1 + r 0)) π₁ p := by
    rw [e₁]; exact π₁.hasFDerivAt.const_add _
  have hd₂ : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) => q.2.2 + r 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.const_add _
  refine ⟨((hC.comp p hγ₁.contDiffAt).add (hκ.comp p hγ₂.contDiffAt)).sub contDiffAt_const,
    fun v => ?_⟩
  have hd : HasFDerivAt (hitMap I x Φ k q)
      ((fderiv ℝ C (q.1 + p 2, q.2.1 + p 0)).comp π₁ +
        (fderiv ℝ κ (q.2.2 + p 1)).comp (EuclideanSpace.proj (𝕜 := ℝ) 1)) p :=
    (((hC.differentiableAt (by simp)).hasFDerivAt.comp p hd₁).add
      ((hκ.differentiableAt (by simp)).hasFDerivAt.comp p hd₂)).sub_const _
  rw [hd.fderiv]
  show fderiv ℝ C _ (v 2, v 0) + fderiv ℝ κ _ (v 1) = _
  rw [show ((v 2, v 0) : ℝ × ℝ) = v 2 • ((1 : ℝ), (0 : ℝ)) + v 0 • ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, map_smul, show v 1 = v 1 • (1 : ℝ) by simp, map_smul,
    fderiv_apply_one_eq_deriv]
  simp only [smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ E] in
/-- At a regular hit the three velocities are independent in the chart at the hit. -/
lemma linearIndependent_coord_of_hit (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ)
    (hk : ContMDiff 𝓘(ℝ) I ∞ k) (hhit : (Φ (q.1, q.2.1)).proj = k q.2.2)
    (hreg : IsRegularHit I Φ k q) :
    LinearIndependent ℝ
      ![fderiv ℝ (fun r => (tangentCoord I (k q.2.2) (Φ r)).1) (q.1, q.2.1) (1, 0),
        fderiv ℝ (fun r => (tangentCoord I (k q.2.2) (Φ r)).1) (q.1, q.2.1) (0, 1),
        deriv (extChartAt I (k q.2.2) ∘ k) q.2.2] := by
  set x := k q.2.2
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx' : (Φ (q.1, q.2.1)).proj ∈ (extChartAt I x).source := hhit ▸ hx
  have hli := (linearIndependent_extChartAt_iff (x := x) hx
    (![curveVelocity I (fun s => (Φ (s, q.2.1)).proj) q.1,
      curveVelocity I (fun t => (Φ (q.1, t)).proj) q.2.1, curveVelocity I k q.2.2] :
      Fin 3 → TangentSpace I x)).2 (hreg hhit).2
  have e₁ := mfderiv_extChartAt_curveVelocity_comp (γ := fun s => (s, q.2.1)) (r := q.1)
    (hΦ (q.1, q.2.1)) (hasDerivAt_slice' q.1 q.2.1) hx'
  have e₂ := mfderiv_extChartAt_curveVelocity_comp (γ := fun t => (q.1, t)) (r := q.2.1)
    (hΦ (q.1, q.2.1)) (hasDerivAt_slice q.1 q.2.1) hx'
  have e₃ := mfderiv_extChartAt_curveVelocity (I := I) (x := x) (γ := k) (t := q.2.2)
    (hk.mdifferentiableAt (by simp)) hx
  rw [hhit] at e₁ e₂
  have key : ∀ {a b c : E} {f : Fin 3 → E}, f 0 = a → f 1 = b → f 2 = c →
      LinearIndependent ℝ f → LinearIndependent ℝ ![a, b, c] := fun {a b c f} h0 h1 h2 h => by
    rwa [show (![a, b, c] : Fin 3 → E) = f from funext fun i => by
      fin_cases i
      exacts [h0.symm, h1.symm, h2.symm]]
  exact key e₁ e₂ e₃ hli

/-- A box depends on the moving family only through its points. -/
lemma IsHitBox.congr {o : ManifoldOrientation I M} {ρ ν : ℝ}
    {Φ' : ℝ × ℝ → TangentBundle I M} (h : IsHitBox o x Φ k q ρ ν)
    (hproj : ∀ p, (Φ' p).proj = (Φ p).proj) : IsHitBox o x Φ' k q ρ ν := by
  have e : hitMap I x Φ' k q = hitMap I x Φ k q :=
    funext fun p => by simp only [hitMap, tangentCoord, hproj]
  exact ⟨h.radius_pos, h.sign, e ▸ h.positive, e ▸ h.injOn,
    fun a c ha hc => (hproj _).symm ▸ h.moving a c ha hc, h.fixed, e ▸ h.interior⟩

/-- Every regular hit has a box. -/
theorem exists_isHitBox (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ) (hk : ContMDiff 𝓘(ℝ) I ∞ k)
    (hhit : (Φ (q.1, q.2.1)).proj = k q.2.2) (hreg : IsRegularHit I Φ k q) :
    ∃ ρ ν : ℝ, IsHitBox o (k q.2.2) Φ k q ρ ν := by
  set x := k q.2.2
  obtain ⟨hint, hli⟩ := hreg hhit
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx' : (Φ (q.1, q.2.1)).proj ∈ (extChartAt I x).source := hhit ▸ hx
  set G := hitMap I x Φ k q
  have h00 : G 0 = extChartAt I x x := by
    have : (tangentCoord I x (Φ (q.1, q.2.1))).1 = extChartAt I x x :=
      congrArg (extChartAt I x) hhit
    simp [G, hitMap, this, x]
  have htgt : G 0 ∈ interior (extChartAt I x).target := by
    rw [h00, mem_interior_iff_mem_nhds]
    have h1 := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1
      ((isInteriorPoint_iff_extChartAt hx).1 hint))] at h1
  obtain ⟨hG0, hD0⟩ := hasFDerivAt_hitMap (x := x) (p := 0) hΦ hk
    (q := q) (by simpa using hx') (by simp [x])
  have hinj0 : Injective (fderiv ℝ G 0) := by
    have hli' := linearIndependent_coord_of_hit hΦ hk hhit hreg
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hD0 v] at hv
    have := Fintype.linearIndependent_iff.1 hli' ![v 2, v 0, v 1] (by
      rw [Fin.sum_univ_three, ← hv]
      simp [x])
    ext i; fin_cases i
    exacts [by simpa using this 1, by simpa using this 2, by simpa using this 0]
  have hbij : ∀ {p}, Injective (fderiv ℝ G p) → Bijective (fderiv ℝ G p) := fun {p} h =>
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ G p).toLinearMap)
      (by rw [finrank_euclideanSpace_fin, hE])).1 h⟩
  obtain ⟨U, hU, hUinj⟩ := exists_injOn_of_bijective_fderiv hG0 (hbij hinj0)
  have hev : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), p ∈ U ∧
      (Φ (q.1 + p 2, q.2.1 + p 0)).proj ∈ (extChartAt I x).source ∧
      k (q.2.2 + p 1) ∈ (extChartAt I x).source ∧ G p ∈ interior (extChartAt I x).target ∧
      Injective (fderiv ℝ G p) := by
    have c1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
        (Φ (q.1 + p 2, q.2.1 + p 0)).proj :=
      ((FiberBundle.continuous_proj E _).comp hΦ.continuous).comp
        (f := fun p : EuclideanSpace ℝ (Fin 3) => (q.1 + p 2, q.2.1 + p 0)) (by fun_prop)
    have c2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => k (q.2.2 + p 1) :=
      hk.continuous.comp (f := fun p : EuclideanSpace ℝ (Fin 3) => q.2.2 + p 1) (by fun_prop)
    have a1 : (Φ (q.1 + (0 : EuclideanSpace ℝ (Fin 3)) 2,
        q.2.1 + (0 : EuclideanSpace ℝ (Fin 3)) 0)).proj ∈ (extChartAt I x).source := by
      simpa using hx'
    have a2 : k (q.2.2 + (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ (extChartAt I x).source := by simp [x]
    filter_upwards [hU, c1.continuousAt.eventually_mem ((isOpen_extChartAt_source x).mem_nhds a1),
      c2.continuousAt.eventually_mem ((isOpen_extChartAt_source x).mem_nhds a2),
      hG0.continuousAt.eventually_mem (isOpen_interior.mem_nhds htgt),
      (hG0.fderiv_right (m := ∞) le_rfl).continuousAt.eventually_mem
        (ContinuousLinearMap.isOpen_injective.mem_nhds hinj0)] with p a b c d e
        using ⟨a, b, c, d, e⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ := ε / 2
  have hcube : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < ρ) → dist p 0 < ε :=
    fun p hp => dist_zero_lt_of_coord hε hp
  have hsm : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < ρ) → ContDiffAt ℝ ∞ G p ∧
      G p ∈ interior (extChartAt I x).target := fun p hp =>
    ⟨(hasFDerivAt_hitMap hΦ hk (hball (hcube p hp)).2.1 (hball (hcube p hp)).2.2.1).1,
      (hball (hcube p hp)).2.2.2.1⟩
  have hFinj : InjOn ((extChartAt I x).symm ∘ G)
      {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < ρ} := fun a ha b hb e =>
    hUinj (hball (hcube a ha)).1 (hball (hcube b hb)).1 <| (extChartAt I x).symm.injOn
      (interior_subset (hsm a ha).2) (interior_subset (hsm b hb).2) e
  obtain ⟨ν, hν, hpos⟩ := exists_sign_isPositiveEmbedding o (ρ := ρ) (by positivity)
    (F := (extChartAt I x).symm ∘ G)
    (fun p hp => (contMDiffAt_symm_comp (hsm p hp).1 (hsm p hp).2).contMDiffWithinAt) hFinj
    fun p hp => bijective_mfderiv_symm_comp (hsm p hp).1 (hsm p hp).2
      (hbij (hball (hcube p hp)).2.2.2.2)
  refine ⟨ρ, ν, by positivity, hν, hpos, hFinj, fun a c ha hc => ?_, fun b hb => ?_, hsm⟩
  · have := (hball (hcube !₂[a, 0, c] fun i => by fin_cases i <;> simp [ha, hc, ρ, hε])).2.1
    simpa using this
  · have := (hball (hcube !₂[0, b, 0] fun i => by fin_cases i <;> simp [hb, ρ, hε])).2.2.1
    simpa using this

end Canon.Skein
