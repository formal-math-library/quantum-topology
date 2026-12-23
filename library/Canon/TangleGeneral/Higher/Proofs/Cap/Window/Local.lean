import Canon.Lemmas.Riemannian.LocalModels
import Canon.TangleGeneral.Higher.Proofs.Cap.Window.Proj

/-!
# The projections near a point of a family of bowls

Where a member is transverse to the kernel of the projection onto the plane at its centre, the
projection is injective on the nearby members and they stay transverse, and where moreover the last
coordinate rises along the ray it does so nearby.  At a centre with positive Hessian all this holds
on a neighbourhood, as the projection is close to the identity and the slope to the Hessian there.

## Main results

* `TangleGeneral.Higher.eventually_transverse_injective`: transversality and injectivity.
* `TangleGeneral.Higher.eventually_radial`: rising along the rays away from the centres.
* `TangleGeneral.Higher.eventually_radial_centre`: rising along the rays near a centre.
-/

open Set Filter Metric HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Higher

variable {n d l : ℕ} {K : Fin (d + 1) → ℕ} {σ : PBordSimplex 0 n (d + 1) K l}
  {c : ExtSimplex l → Fin (d + 1) → ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The point is transverse to the kernel of the projection at the centre of its member. -/
def IsTransverseAt (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (x : Total 0 (d + 1) l) : Prop :=
  ∀ v ∈ verticalSpace σ.M x, centreProj σ c x.2.2 v.2 = 0 → v = 0

/-- Away from the centre the last coordinate rises along the ray through the point. -/
def IsRadialAt (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (x : Total 0 (d + 1) l) : Prop :=
  x.2.1 ≠ c x.2.2 → ∀ v ∈ verticalSpace σ.M x,
    centreProj σ c x.2.2 v.2 = centreProj σ c x.2.2 (x.2.1 - c x.2.2) → 0 < v.2 (Fin.last d)

/-- The differential of the projected graph, read by a linear map. -/
def readDeriv (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (L : (Fin (d + 1) → ℝ) →L[ℝ] G)
    (g : G × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)) (p : G × ExtSimplex l) :
    G →L[ℝ] G :=
  L.comp ((centreProj σ c p.2).comp
    ((ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (d + 1) → ℝ)).comp
      (chartVelocity g (p.1, p.2.1))))

/-- The derivative of a reading is the projected velocity of the chart, read linearly. -/
theorem readDeriv_apply (L : (Fin (d + 1) → ℝ) →L[ℝ] G)
    (g : G × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)) (p : G × ExtSimplex l) (w : G) :
    readDeriv σ c L g p w = L (centreProj σ c p.2 (chartVelocity g (p.1, p.2.1) w).2) :=
  rfl

/-- The differential of a slope in the values of the projection. -/
def chartHessian (g : G × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)) (i : Fin (d + 1))
    (b : G × (Fin (l + 1) → ℝ)) : G →L[ℝ] G →L[ℝ] ℝ :=
  (fderiv ℝ (chartSlope g i) b).comp (ContinuousLinearMap.inl ℝ G (Fin (l + 1) → ℝ))

/-- A slope near the positive form at `u` is positive at vectors near `u`. -/
theorem pos_of_slope_near {B : G →L[ℝ] G →L[ℝ] ℝ} {S : G →L[ℝ] ℝ} {u w : G} {μ η : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) (hμ : ∀ u, μ * ‖u‖ ^ 2 ≤ B u u) (hημ : η * (1 + 4 * (‖B‖ + 1)) < μ)
    (hu : u ≠ 0) (hS : ‖S - B u‖ ≤ η * ‖u‖) (hwu : ‖w - u‖ ≤ η * (‖w‖ + ‖u‖)) : 0 < S w := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hw3 : ‖w‖ ≤ 3 * ‖u‖ := by
    nlinarith [norm_le_insert' w u, norm_nonneg w]
  have hwu4 : ‖w - u‖ ≤ 4 * η * ‖u‖ :=
    hwu.trans (by nlinarith)
  have hSn : ‖S‖ ≤ (‖B‖ + 1) * ‖u‖ := by
    nlinarith [norm_le_insert' S (B u), B.le_opNorm u]
  have h5 : |(S - B u) u| ≤ η * ‖u‖ * ‖u‖ :=
    (Real.norm_eq_abs _ ▸ (S - B u).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hS hun.le)
  have h6 : |S (w - u)| ≤ (‖B‖ + 1) * ‖u‖ * (4 * η * ‖u‖) :=
    (Real.norm_eq_abs _ ▸ S.le_opNorm (w - u)).trans
      (mul_le_mul hSn hwu4 (norm_nonneg _) (by positivity))
  have h7 : S w = B u u + (S - B u) u + S (w - u) := by simp
  rw [h7]
  nlinarith [hμ u, abs_le.1 h5, abs_le.1 h6, mul_lt_mul_of_pos_right hημ (mul_pos hun hun)]

variable {x₀ : Total 0 (d + 1) l} {q : (Fin 0 → ℝ) × (Fin (d + 1) → ℝ) →L[ℝ] G}
  {g : G × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)} {δ ε : ℝ}
  (hg : IsSheetChart σ.M x₀ q g δ ε) (h : IsBowlFamily σ c)

section Chart

include hg

/-- Near the centre of a chart the points of the members are values of the graph. -/
theorem IsSheetChart.eventually_eq_graph :
    ∀ᶠ x : Total 0 (d + 1) l in 𝓝 x₀, x ∈ σ.M →
      (q (x.1, x.2.1), x.2.2.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε ∧
        g (q (x.1, x.2.1), x.2.2.1) = (x.1, x.2.1) := by
  have hq : Continuous fun x : Total 0 (d + 1) l ↦ (q (x.1, x.2.1), x.2.2.1) :=
    (q.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hd : Continuous fun x : Total 0 (d + 1) l ↦ dist (x.1, x.2.1) (x₀.1, x₀.2.1) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).dist continuous_const
  filter_upwards [hq.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hg.pos),
    hd.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show dist (x₀.1, x₀.2.1) (x₀.1, x₀.2.1) < δ by
      simpa using hg.pos.trans_le hg.le))] with x hx hxd hxM
  exact ⟨hx, ((hg.mem_iff x hx hxd).1 hxM).symm⟩

/-- The vertical vectors at a value of the graph are the velocities. -/
theorem IsSheetChart.exists_velocity_eq (hG : Module.finrank ℝ G = n)
    {x : Total 0 (d + 1) l} (hx : (q (x.1, x.2.1), x.2.2.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε)
    (he : g (q (x.1, x.2.1), x.2.2.1) = (x.1, x.2.1))
    {v : (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)} (hv : v ∈ verticalSpace σ.M x) :
    ∃ w, chartVelocity g (q (x.1, x.2.1), x.2.2.1) w = v := by
  have hr := hg.verticalSpace_eq_range hG (s := x.2.2) hx
  rw [he] at hr
  rw [hr] at hv
  exact hv

/-- The read projection of the graph has the read differential as derivative. -/
theorem hasFDerivAt_readProj (L : (Fin (d + 1) → ℝ) →L[ℝ] G) {p : G × ExtSimplex l}
    (hp : (p.1, p.2.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε) :
    HasFDerivAt (fun a ↦ L (centreProj σ c p.2 (g (a, p.2.1)).2)) (readDeriv σ c L g p) p.1 :=
  (((L.comp (centreProj σ c p.2)).comp
    (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (d + 1) → ℝ))).hasFDerivAt.comp p.1
      ((hg.differentiableAt hp).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2.1)))

/-- The slope has the Hessian as derivative in the values. -/
theorem hasFDerivAt_chartSlope (i : Fin (d + 1)) {p : G × ExtSimplex l}
    (hp : (p.1, p.2.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε) :
    HasFDerivAt (fun a ↦ chartSlope g i (a, p.2.1)) (chartHessian g i (p.1, p.2.1)) p.1 :=
  HasFDerivAt.comp (g := chartSlope g i) p.1
    ((((hg.contDiffOn_chartSlope i).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt) (hasFDerivAt_prodMk_left p.1 p.2.1)

/-- Near a centre of a chart the Hessian is near the one there, in a product of a ball of values and
a set of parameters. -/
theorem exists_chartHessian_near (i : Fin (d + 1)) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ᶠ s in 𝓝 x₀.2.2, ∀ a ∈ ball (q (x₀.1, x₀.2.1)) ρ,
      ‖chartHessian g i (a, s.1) - chartHessian g i (q (x₀.1, x₀.2.1), x₀.2.2.1)‖ ≤ η := by
  have hH : ContinuousAt (chartHessian g i) (q (x₀.1, x₀.2.1), x₀.2.2.1) :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).1
      (hg.contDiffOn_chartSlope i)).2.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hg.pos))).clm_comp continuousAt_const
  have hι : Continuous fun p : G × ExtSimplex l ↦ (p.1, p.2.1) := by fun_prop
  have hev : ∀ᶠ p : G × ExtSimplex l in 𝓝 (q (x₀.1, x₀.2.1), x₀.2.2),
      dist (chartHessian g i (p.1, p.2.1))
        (chartHessian g i (q (x₀.1, x₀.2.1), x₀.2.2.1)) < η :=
    (hι.tendsto (q (x₀.1, x₀.2.1), x₀.2.2)).eventually (Metric.tendsto_nhds.1 hH.tendsto η hη)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨ρ, hρ, hρA⟩ := Metric.mem_nhds_iff.1 hA
  exact ⟨ρ, hρ, eventually_of_mem hB fun s hs a ha ↦
    (dist_eq_norm (E := G →L[ℝ] G →L[ℝ] ℝ) _ _).symm.trans_le
      (hAB (mk_mem_prod (hρA ha) hs) :).le⟩

include h

/-- The read differential varies continuously. -/
theorem continuousAt_readDeriv (L : (Fin (d + 1) → ℝ) →L[ℝ] G) {p : G × ExtSimplex l}
    (hp : (p.1, p.2.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε) :
    ContinuousAt (readDeriv σ c L g) p := by
  have hι : Continuous fun p : G × ExtSimplex l ↦ (p.1, p.2.1) := by fun_prop
  have hvel : ContinuousAt (chartVelocity g) (p.1, p.2.1) :=
    ((((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).1 hg.contDiffOn).2.continuousOn
      ).continuousAt (isOpen_ball.mem_nhds hp)).clm_comp continuousAt_const
  exact continuousAt_const.clm_comp ((h.continuous_centreProj.comp continuous_snd).continuousAt
    |>.clm_comp (continuousAt_const.clm_comp
      (ContinuousAt.comp (f := fun p : G × ExtSimplex l ↦ (p.1, p.2.1)) hvel hι.continuousAt)))

/-- Near a point at which the read differential is the identity it is nearly so, in a product of a
ball of values and a set of parameters. -/
theorem exists_readDeriv_near (L : (Fin (d + 1) → ℝ) →L[ℝ] G)
    (h₁ : readDeriv σ c L g (q (x₀.1, x₀.2.1), x₀.2.2) = 1) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ᶠ s in 𝓝 x₀.2.2, ∀ a ∈ ball (q (x₀.1, x₀.2.1)) ρ,
      (a, s.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε ∧ ‖readDeriv σ c L g (a, s) - 1‖ ≤ η := by
  have hι : Continuous fun p : G × ExtSimplex l ↦ (p.1, p.2.1) := by fun_prop
  have hev : ∀ᶠ p : G × ExtSimplex l in 𝓝 (q (x₀.1, x₀.2.1), x₀.2.2),
      (p.1, p.2.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε ∧
        ‖readDeriv σ c L g p - 1‖ ≤ η := by
    have hc : ContinuousAt (fun p ↦ ‖readDeriv σ c L g p - 1‖)
        (q (x₀.1, x₀.2.1), x₀.2.2) :=
      ((continuousAt_readDeriv hg h L (mem_ball_self hg.pos)).sub continuousAt_const).norm
    filter_upwards [hι.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hg.pos),
      hc.preimage_mem_nhds (Iic_mem_nhds (by simpa [h₁] using hη))] with p hp hp'
    exact ⟨hp, hp'⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨ρ, hρ, hρA⟩ := Metric.mem_nhds_iff.1 hA
  exact ⟨ρ, hρ, eventually_of_mem hB fun s hs a ha ↦ hAB (mk_mem_prod (hρA ha) hs)⟩

end Chart

variable [FiniteDimensional ℝ G] (hG : Module.finrank ℝ G = n)
include hg h hG

/-- **Transversality and injectivity** near a point at which the read differential is the
identity. -/
theorem eventually_transverse_injective (L : (Fin (d + 1) → ℝ) →L[ℝ] G)
    (h₁ : readDeriv σ c L g (q (x₀.1, x₀.2.1), x₀.2.2) = 1) :
    ∀ᶠ p : Total 0 (d + 1) l × Total 0 (d + 1) l in 𝓝 (x₀, x₀),
      p.1 ∈ σ.M → p.2 ∈ σ.M → p.1.2.2 = p.2.2.2 →
        IsTransverseAt σ c p.1 ∧ (centreFoot σ c p.1 = centreFoot σ c p.2 → p.1 = p.2) := by
  obtain ⟨ρ, hρ, hev⟩ := exists_readDeriv_near hg h L h₁ (η := 1 / 2) (by norm_num)
  have hq : Continuous fun x : Total 0 (d + 1) l ↦ q (x.1, x.2.1) :=
    q.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hs : ∀ᶠ x : Total 0 (d + 1) l in 𝓝 x₀,
      (∀ a ∈ ball (q (x₀.1, x₀.2.1)) ρ, (a, x.2.2.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε ∧
        ‖readDeriv σ c L g (a, x.2.2) - 1‖ ≤ 1 / 2) ∧
      q (x.1, x.2.1) ∈ ball (q (x₀.1, x₀.2.1)) ρ ∧ (x ∈ σ.M →
        (q (x.1, x.2.1), x.2.2.1) ∈ ball (q (x₀.1, x₀.2.1), x₀.2.2.1) ε ∧
          g (q (x.1, x.2.1), x.2.2.1) = (x.1, x.2.1)) :=
    ((continuous_snd.comp continuous_snd).continuousAt.eventually hev).and
      ((hq.continuousAt.eventually (ball_mem_nhds _ hρ)).and hg.eventually_eq_graph)
  filter_upwards [hs.prod_nhds hs] with p hp hx hy hxy
  obtain ⟨x, y⟩ := p
  obtain ⟨⟨hxd, hxq, hxg⟩, -, hyq, hyg⟩ := hp
  dsimp only at hx hy hxy ⊢
  obtain ⟨hxb, hxe⟩ := hxg hx
  obtain ⟨-, hye⟩ := hyg hy
  change x.2.2 = y.2.2 at hxy
  constructor
  · intro v hv hv0
    obtain ⟨w, rfl⟩ := hg.exists_velocity_eq hG hxb hxe hv
    have hb := ((readDeriv σ c L g (q (x.1, x.2.1), x.2.2) - 1).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hxd _ hxq).2 (norm_nonneg w))
    rw [sub_apply, readDeriv_apply, hv0, map_zero, zero_sub, norm_neg,
      one_apply_eq_self] at hb
    rw [show w = 0 from norm_le_zero_iff.1 (by linarith), map_zero]
  · intro hf
    have hf' : L (centreProj σ c x.2.2 x.2.1) = L (centreProj σ c x.2.2 y.2.1) := by
      simp only [centreFoot, ← hxy, map_sub, add_right_inj, sub_left_inj] at hf
      rw [hf]
    have hmvt := (convex_ball (q (x₀.1, x₀.2.1)) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun a ↦ L (centreProj σ c x.2.2 (g (a, x.2.2.1)).2))
      (f' := fun a ↦ readDeriv σ c L g (a, x.2.2)) (φ := (1 : G →L[ℝ] G))
      (fun a ha ↦ (hasFDerivAt_readProj hg (c := c) L (p := (a, x.2.2)) (hxd a ha).1
        ).hasFDerivWithinAt) (fun a ha ↦ (hxd a ha).2) hxq hyq
    rw [hxe, show g (q (y.1, y.2.1), x.2.2.1) = (y.1, y.2.1) by rw [hxy]; exact hye, hf', sub_self,
      zero_sub, norm_neg, one_apply_eq_self] at hmvt
    have hqe : q (y.1, y.2.1) = q (x.1, x.2.1) :=
      sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
    have hpos : (x.1, x.2.1) = (y.1, y.2.1) := by rw [← hxe, ← hye, hqe, hxy]
    exact Prod.ext (congrArg Prod.fst hpos :) (Prod.ext (congrArg Prod.snd hpos :) hxy)

/-- **Rising along the rays persists** away from the centre. -/
theorem eventually_radial (L : (Fin (d + 1) → ℝ) →L[ℝ] G)
    (h₁ : readDeriv σ c L g (q (x₀.1, x₀.2.1), x₀.2.2) = 1)
    (hne : x₀.2.1 ≠ c x₀.2.2) (hspan : ∀ u, ∃ w, centreProj σ c x₀.2.2
      (chartVelocity g (q (x₀.1, x₀.2.1), x₀.2.2.1) w).2 = centreProj σ c x₀.2.2 u)
    (hrad : IsRadialAt σ c x₀) :
    ∀ᶠ x in 𝓝 x₀, x ∈ σ.M → IsRadialAt σ c x := by
  have hc := h.continuous_centre
  have hpos : Continuous fun x : Total 0 (d + 1) l ↦ x.2.1 := continuous_fst.comp continuous_snd
  have hpar : Continuous fun x : Total 0 (d + 1) l ↦ x.2.2 := continuous_snd.comp continuous_snd
  let P : Total 0 (d + 1) l → G × ExtSimplex l := fun x ↦ (q (x.1, x.2.1), x.2.2)
  have hP : Continuous P :=
    (q.continuous.comp (continuous_fst.prodMk hpos)).prodMk hpar
  let T : Total 0 (d + 1) l → G →L[ℝ] G := fun x ↦ readDeriv σ c L g (P x)
  have hT : ContinuousAt T x₀ :=
    ContinuousAt.comp (f := P) (continuousAt_readDeriv hg h L (mem_ball_self hg.pos))
      hP.continuousAt
  have hU : IsUnit (T x₀) := by
    show IsUnit (readDeriv σ c L g (q (x₀.1, x₀.2.1), x₀.2.2))
    exact h₁ ▸ isUnit_one
  let W : Total 0 (d + 1) l → G := fun x ↦
    Ring.inverse (T x) (L (centreProj σ c x.2.2 (x.2.1 - c x.2.2)))
  obtain ⟨u, hu⟩ := hU
  have hW : ContinuousAt W x₀ :=
    ((hu ▸ NormedRing.inverse_continuousAt u : ContinuousAt Ring.inverse (T x₀)).comp hT).clm_apply
      (L.continuous.comp ((h.continuous_centreProj.comp hpar).clm_apply
        (hpos.sub (hc.comp hpar)))).continuousAt
  let S : Total 0 (d + 1) l → ℝ := fun x ↦
    (chartVelocity g (q (x.1, x.2.1), x.2.2.1) (W x)).2 (Fin.last d)
  have hS : ContinuousAt S x₀ := by
    have hvel : ContinuousAt (fun x : Total 0 (d + 1) l ↦
        chartVelocity g (q (x.1, x.2.1), x.2.2.1)) x₀ := by
      have hv : ContinuousAt (chartVelocity g) (q (x₀.1, x₀.2.1), x₀.2.2.1) :=
        ((((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).1 hg.contDiffOn).2.continuousOn
          ).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hg.pos))).clm_comp continuousAt_const
      exact ContinuousAt.comp (f := fun x : Total 0 (d + 1) l ↦ (q (x.1, x.2.1), x.2.2.1)) hv
        ((q.continuous.comp (continuous_fst.prodMk hpos)).prodMk
          (continuous_subtype_val.comp hpar)).continuousAt
    exact ((continuous_apply (Fin.last d)).comp continuous_snd).continuousAt.comp
      (hvel.clm_apply hW)
  have hS₀ : 0 < S x₀ := by
    obtain ⟨w, hw⟩ := hspan (x₀.2.1 - c x₀.2.2)
    have hW₀ : W x₀ = w := by
      have hTw : T x₀ w = w := by simp [T, P, h₁]
      simp only [W, ← hw]
      rw [show Ring.inverse (T x₀) = 1 by simp [T, P, h₁]]
      exact hTw
    have hb := mem_ball_self (x := ((q (x₀.1, x₀.2.1), x₀.2.2.1) : G × (Fin (l + 1) → ℝ))) hg.pos
    have hmem := hg.velocity_mem (s := x₀.2.2) hb w
    rw [hg.apply_centre] at hmem
    simp only [S, hW₀]
    exact hrad hne _ hmem hw
  filter_upwards [hg.eventually_eq_graph, hS.eventually (eventually_gt_nhds hS₀),
    hT.eventually (hu ▸ u.nhds : {A : G →L[ℝ] G | IsUnit A} ∈ 𝓝 (T x₀))]
    with x hxg hxS hxT hx _ v hv hvp
  obtain ⟨hxb, hxe⟩ := hxg hx
  obtain ⟨w, rfl⟩ := hg.exists_velocity_eq hG hxb hxe hv
  have hw : W x = w := by
    show Ring.inverse (T x) (L (centreProj σ c x.2.2 (x.2.1 - c x.2.2))) = w
    rw [← hvp]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel (T x) hxT) w
  exact hw ▸ hxS

omit h hG [FiniteDimensional ℝ G] in
/-- At a centre the chart reads its own velocities. -/
theorem readDeriv_centre_eq_one (hx₀ : x₀.2.1 = c x₀.2.2) :
    readDeriv σ c (q.comp (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) _)) g
      (q (x₀.1, x₀.2.1), x₀.2.2) = 1 := by
  let b₀ : G × (Fin (l + 1) → ℝ) := (q (x₀.1, x₀.2.1), x₀.2.2.1)
  have hb₀ : b₀ ∈ ball b₀ ε := mem_ball_self hg.pos
  have hcen : g b₀ = ((0 : Fin 0 → ℝ), c x₀.2.2) :=
    hg.apply_centre.trans (Prod.ext (Subsingleton.elim _ _) hx₀)
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hm := hg.velocity_mem (s := x₀.2.2) hb₀ w
  rw [hcen] at hm
  rw [readDeriv_apply, centreProj_of_mem hm, one_apply_eq_self]
  show q (0, (chartVelocity g b₀ w).2) = w
  rw [show ((0 : Fin 0 → ℝ), (chartVelocity g b₀ w).2) = chartVelocity g b₀ w from
    Prod.ext (Subsingleton.elim _ _) rfl]
  exact hg.proj_velocity hb₀ w

/-- **Rising along the rays near a centre** with positive Hessian. -/
theorem eventually_radial_centre (hx₀ : x₀.2.1 = c x₀.2.2)
    (hpos : ∀ w, w ≠ 0 → 0 <
      fderiv ℝ (chartSlope g (Fin.last d)) (q (x₀.1, x₀.2.1), x₀.2.2.1) (w, 0) w) :
    ∀ᶠ x in 𝓝 x₀, x ∈ σ.M → IsRadialAt σ c x := by
  let L : (Fin (d + 1) → ℝ) →L[ℝ] G := q.comp (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) _)
  let last := Fin.last d
  let b₀ : G × (Fin (l + 1) → ℝ) := (q (x₀.1, x₀.2.1), x₀.2.2.1)
  have h₁ := readDeriv_centre_eq_one hg hx₀
  let H := chartHessian g last
  obtain ⟨μ, hμ, hμle⟩ := Riemannian.LocalModels.exists_pos_mul_sq_le (H b₀) hpos
  let C := ‖H b₀‖ + 1
  let η := min (1 / 2) (μ / (1 + 4 * C) / 2)
  have hC : 0 < C := by positivity
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hημ : η * (1 + 4 * C) < μ := by
    have h2 : η ≤ μ / (1 + 4 * C) / 2 := min_le_right _ _
    have h3 : η * (1 + 4 * C) ≤ μ / 2 := by
      calc η * (1 + 4 * C) ≤ μ / (1 + 4 * C) / 2 * (1 + 4 * C) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = μ / 2 := by field_simp
    linarith
  obtain ⟨ρ₁, hρ₁, hev₁⟩ := exists_readDeriv_near hg h L h₁ hη
  obtain ⟨ρ₂, hρ₂, hev₂⟩ := exists_chartHessian_near hg last hη
  let ρ := min ρ₁ ρ₂
  have hqx : Continuous fun x : Total 0 (d + 1) l ↦ q (x.1, x.2.1) :=
    q.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hpar : Continuous fun x : Total 0 (d + 1) l ↦ x.2.2 := continuous_snd.comp continuous_snd
  have hfoot : Continuous fun x : Total 0 (d + 1) l ↦ ((0 : Fin 0 → ℝ), c x.2.2, x.2.2) :=
    continuous_const.prodMk ((h.continuous_centre.comp hpar).prodMk hpar)
  have hfoot₀ : ((0 : Fin 0 → ℝ), c x₀.2.2, x₀.2.2) = x₀ :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext hx₀.symm rfl)
  have hcn : ∀ᶠ x in 𝓝 x₀,
      q ((0 : Fin 0 → ℝ), c x.2.2) ∈ ball (q (x₀.1, x₀.2.1)) ρ ∧
      g (q ((0 : Fin 0 → ℝ), c x.2.2), x.2.2.1) = ((0 : Fin 0 → ℝ), c x.2.2) :=
    (hfoot.tendsto' x₀ x₀ hfoot₀).eventually
      ((hqx.continuousAt.eventually (ball_mem_nhds _ (lt_min hρ₁ hρ₂))).and
        hg.eventually_eq_graph) |>.mono fun x hx ↦ ⟨hx.1, (hx.2 (h.mem x.2.2)).2⟩
  filter_upwards [hg.eventually_eq_graph, hqx.continuousAt.eventually
    (ball_mem_nhds _ (lt_min hρ₁ hρ₂)), hpar.continuousAt.eventually (hev₁.and hev₂), hcn]
    with x hxg hxq hxs ⟨hcq, hce⟩ hx hne v hv hvp
  obtain ⟨hxb, hxe⟩ := hxg hx
  obtain ⟨hxd, hxH⟩ := hxs
  obtain ⟨w, rfl⟩ := hg.exists_velocity_eq hG hxb hxe hv
  set s := x.2.2
  set a := q (x.1, x.2.1) with ha
  set α := q ((0 : Fin 0 → ℝ), c s) with hα
  have hd : ∀ b ∈ ball (q (x₀.1, x₀.2.1)) ρ, (b, s.1) ∈ ball b₀ ε ∧
      ‖readDeriv σ c L g (b, s) - 1‖ ≤ η ∧ ‖H (b, s.1) - H b₀‖ ≤ η := fun b hb ↦
    ⟨(hxd b (ball_subset_ball (min_le_left _ _) hb)).1,
      (hxd b (ball_subset_ball (min_le_left _ _) hb)).2,
      hxH b (ball_subset_ball (min_le_right _ _) hb)⟩
  have hu : a - α ≠ 0 := fun e ↦ hne <| by
    rw [sub_eq_zero] at e
    exact (congrArg Prod.snd (hxe.symm.trans ((congrArg (fun b ↦ g (b, s.1)) e).trans hce)) :)
  have hF : L (centreProj σ c s (x.2.1 - c s)) =
      L (centreProj σ c s (g (a, s.1)).2) - L (centreProj σ c s (g (α, s.1)).2) := by
    rw [hxe, hce, map_sub, map_sub]
  have hmvt := (convex_ball (q (x₀.1, x₀.2.1)) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun b ↦ L (centreProj σ c s (g (b, s.1)).2))
    (f' := fun b ↦ readDeriv σ c L g (b, s)) (φ := (1 : G →L[ℝ] G))
    (fun b hb ↦ (hasFDerivAt_readProj hg L (p := (b, s)) (hd b hb).1).hasFDerivWithinAt)
    (fun b hb ↦ (hd b hb).2.1) hcq hxq
  rw [← hF, ← hvp, one_apply_eq_self] at hmvt
  have hT : ‖readDeriv σ c L g (a, s) w - w‖ ≤ η * ‖w‖ := by
    simpa using ((readDeriv σ c L g (a, s) - 1).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hd a hxq).2.1 (norm_nonneg w))
  have hwu : ‖w - (a - α)‖ ≤ η * (‖w‖ + ‖a - α‖) := by
    calc ‖w - (a - α)‖ ≤ ‖w - readDeriv σ c L g (a, s) w‖ +
          ‖readDeriv σ c L g (a, s) w - (a - α)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η * ‖w‖ + η * ‖a - α‖ := by
          rw [norm_sub_rev w]
          exact add_le_add hT hmvt
      _ = η * (‖w‖ + ‖a - α‖) := (mul_add _ _ _).symm
  have hslope : ∀ b ∈ ball (q (x₀.1, x₀.2.1)) ρ,
      HasFDerivWithinAt (fun b ↦ chartSlope g last (b, s.1)) (H (b, s.1))
        (ball (q (x₀.1, x₀.2.1)) ρ) b := fun b hb ↦
    (hasFDerivAt_chartSlope hg last (p := (b, s)) (hd b hb).1).hasFDerivWithinAt
  have hα0 : chartSlope g last (α, s.1) = 0 := by
    refine (hg.horizontal_iff hG (hd α hcq).1 last).1 ?_
    rw [hce]
    exact fun v hv ↦ h.centre_horizontal s hv
  have hS := (convex_ball (q (x₀.1, x₀.2.1)) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hslope (φ := H b₀) (fun b hb ↦ (hd b hb).2.2) hcq hxq
  rw [hα0, sub_zero] at hS
  show 0 < chartSlope g last (a, s.1) w
  exact pos_of_slope_near hη hη2 hμle hημ hu hS hwu

end TangleGeneral.Higher
