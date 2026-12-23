import Canon.TangleGeneral.Higher.Proofs.Birth.Chart
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked

/-!
# The canonical data of a family with a birth chart

Two birth charts of parts of one family differ by changes of coordinates which keep the coordinate
of the axis.  The axis is where the last time vanishes on the tangent vectors along which this
coordinate does, so the charts have one axis and one profile on it, and their second differentials
across the axis correspond as forms on the tangent spaces.  So a move of the members by maps of
the coordinates which only use the coordinate of the axis and the profile is independent of the
chart.

## Main results

* `TangleGeneral.Higher.IsBirthChart.verticalCoords_eq_range`: the tangent spaces.
* `TangleGeneral.Higher.IsBirthChart.axis_eq`: the charts have one axis coordinate.
* `TangleGeneral.Higher.IsBirthChart.eq_single_iff`: they have one axis.
* `TangleGeneral.Higher.IsBirthChart.axisRestriction_eq`: they have one profile.
* `TangleGeneral.Higher.IsBirthChart.exists_transition`: the smooth changes of coordinates.
* `TangleGeneral.Higher.IsBirthChart.hessian_eq_transition`: the transversal forms correspond.
-/

open Set Filter HigherBord
open CobordismGeneral (axisRestriction)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **The transport of the transversal form**: where the differential of `F'` vanishes on the
vectors without component along the coordinate `p`, a change of coordinates which keeps this
coordinate takes one second differential to the other. -/
theorem fderiv_fderiv_of_comp_eq {p : Fin (n + 1)} {F F' : (Fin (n + 1) → ℝ) → ℝ}
    {σ : Fin (n + 1) → ℝ} {ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hF' : ContDiffAt ℝ 2 F' (ψ σ)) (hψ : ContDiffAt ℝ 2 ψ σ)
    (hp : ∀ᶠ τ in 𝓝 σ, ψ τ p = τ p) (heq : (fun τ ↦ F' (ψ τ)) =ᶠ[𝓝 σ] F)
    (hax : ∀ v, v p = 0 → fderiv ℝ F' (ψ σ) v = 0) (v w : Fin (n + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ F) σ v w =
      fderiv ℝ (fderiv ℝ F') (ψ σ) (fderiv ℝ ψ σ v) (fderiv ℝ ψ σ w) := by
  have hψ₁ : ∀ᶠ τ in 𝓝 σ, DifferentiableAt ℝ ψ τ :=
    (hψ.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  have hF₁ : ∀ᶠ τ in 𝓝 σ, DifferentiableAt ℝ F' (ψ τ) :=
    hψ.continuousAt.eventually
      ((hF'.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero)
  have hd : fderiv ℝ F =ᶠ[𝓝 σ] fun τ ↦ (fderiv ℝ F' (ψ τ)).comp (fderiv ℝ ψ τ) := by
    filter_upwards [heq.eventuallyEq_nhds, hψ₁, hF₁] with τ h₀ h₁ h₂
    rw [← h₀.fderiv_eq]
    exact fderiv_comp τ h₂ h₁
  have hd' : HasFDerivAt (fderiv ℝ F') (fderiv ℝ (fderiv ℝ F') (ψ σ)) (ψ σ) :=
    ((hF'.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hdψ : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) σ) σ :=
    ((hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := (hd'.comp σ (hψ.differentiableAt two_ne_zero).hasFDerivAt).clm_comp hdψ
  rw [(h₂.congr_of_eventuallyEq hd).fderiv]
  have hzero : fderiv ℝ F' (ψ σ) (fderiv ℝ (fderiv ℝ ψ) σ v w) = 0 := by
    refine hax _ ?_
    have hc : (fun τ ↦ fderiv ℝ ψ τ w p) =ᶠ[𝓝 σ] fun _ ↦ w p := by
      filter_upwards [(show (fun τ ↦ ψ τ p) =ᶠ[𝓝 σ] fun τ ↦ τ p from hp).eventuallyEq_nhds,
        hψ₁] with τ h₀ h₁
      have e : fderiv ℝ (fun τ ↦ ψ τ p) τ w = fderiv ℝ ψ τ w p :=
        DFunLike.congr_fun ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
          p).hasFDerivAt.comp τ h₁.hasFDerivAt).fderiv w
      rw [← e, h₀.fderiv_eq]
      exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt.fderiv w
    have hL := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp
      (ContinuousLinearMap.apply ℝ (Fin (n + 1) → ℝ) w)).hasFDerivAt.comp σ hdψ
    exact DFunLike.congr_fun (hL.unique ((hasFDerivAt_const (w p) σ).congr_of_eventuallyEq hc)) v
  simp [hzero]

namespace IsBirthChart

variable {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {dom dom' : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F F' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh sh' : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} {M M' : Set (Total 0 (k + (n + 1)) l)}
  (h : IsBirthChart p M dom φ F sh)
include h

/-- The coordinates which are near a point of the domain, at one parameter, lie in it. -/
theorem eventually_mem {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} (hx : (x, w) ∈ dom) :
    ∀ᶠ y in 𝓝 x, (y, w) ∈ dom :=
  (h.isOpen.preimage (Continuous.prodMk_left w)).mem_nhds hx

/-- The parametrisation of a member is smooth. -/
theorem contDiffAt_slice {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} (hx : (x, w) ∈ dom) :
    ContDiffAt ℝ ∞ (fun y ↦ φ (y, w)) x :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)

/-- **The tangent spaces of the members** are the ranges of the differentials of a chart. -/
theorem verticalCoords_eq_range (hM : M ⊆ σ.M) {x : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (hx : (x, s.1) ∈ dom) :
    verticalCoords σ.M ((0 : Fin 0 → ℝ), φ (x, s.1), s) =
      LinearMap.range (fderiv ℝ (fun y ↦ φ (y, s.1)) x).toLinearMap := by
  have hmem : ((0 : Fin 0 → ℝ), φ (x, s.1), s) ∈ σ.M := hM ((h.mem_iff _ s).2 ⟨x, hx, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨v, rfl⟩
    refine ⟨((0 : Fin 0 → ℝ), fderiv ℝ (fun y ↦ φ (y, s.1)) x v), ?_, rfl⟩
    show ((0, fderiv ℝ (fun y ↦ φ (y, s.1)) x v, 0) : HigherBord.Ambient 0 (k + (n + 1)) l) ∈
      tangentSpace _ _
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun t ↦ ((0 : Fin 0 → ℝ), φ (x + t • v, s.1), s.1))
      ((hasDerivAt_const 0 _).prodMk ((((h.contDiffAt_slice hx).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).prodMk
          (hasDerivAt_const 0 _))) (by simp [Total.toAmbient]) ?_
    filter_upwards [hline.continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v), (y, s.1) ∈ dom by simpa using h.eventually_mem hx)]
      with t ht
    exact ⟨_, hM ((h.mem_iff _ s).2 ⟨_, ht, rfl⟩), rfl⟩
  · rw [finrank_verticalCoords σ hmem,
      LinearMap.finrank_range_of_inj (h.injective_fderiv _ hx), Module.finrank_fin_fun]

/-- The differential of a coordinate which the parametrisation reads off a function. -/
theorem fderiv_coord {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} (hx : (x, w) ∈ dom)
    (r : Fin (k + (n + 1))) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ y, (y, w) ∈ dom → φ (y, w) r = f y) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun y ↦ φ (y, w)) x v r = fderiv ℝ f x v := by
  have e : (fun y ↦ φ (y, w) r) =ᶠ[𝓝 x] f := (h.eventually_mem hx).mono hf
  rw [← e.fderiv_eq]
  exact (DFunLike.congr_fun ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r).hasFDerivAt.comp x
      ((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt).fderiv v).symm

variable (hn : 1 ≤ n)
include hn

/-- The last horizontal coordinate reads the coordinate of the axis. -/
theorem axis_row {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ dom) :
    φ q ⟨k + n + p - ((p : ℕ) + 1), by omega⟩ = q.1 p := by
  rw [h.row_eq q hq p le_rfl (by omega), h.shift_axis, add_zero]

variable (h' : IsBirthChart p M' dom' φ' F' sh') {x x' : Fin (n + 1) → ℝ} {s : ExtSimplex l}
include h'

/-- Two charts read one coordinate of the axis at a point. -/
theorem axis_eq (hx : (x, s.1) ∈ dom) (hx' : (x', s.1) ∈ dom')
    (he : φ (x, s.1) = φ' (x', s.1)) : x p = x' p :=
  (h.axis_row hn hx).symm.trans ((congrFun he _).trans (h'.axis_row hn hx'))

variable (hM : M ⊆ σ.M) (hM' : M' ⊆ σ.M)
include hM hM'

/-- Two charts find a point axial together. -/
theorem fderiv_eq_zero_of_axis (hx : (x, s.1) ∈ dom) (hx' : (x', s.1) ∈ dom')
    (he : φ (x, s.1) = φ' (x', s.1))
    (hax : ∀ v, v p = 0 → fderiv ℝ (fun y ↦ F' (y, s.1)) x' v = 0) (v : Fin (n + 1) → ℝ)
    (hv : v p = 0) : fderiv ℝ (fun y ↦ F (y, s.1)) x v = 0 := by
  have hmem : fderiv ℝ (fun y ↦ φ (y, s.1)) x v ∈
      LinearMap.range (fderiv ℝ (fun y ↦ φ' (y, s.1)) x').toLinearMap := by
    rw [← h'.verticalCoords_eq_range hM' hx', ← he, h.verticalCoords_eq_range hM hx]
    exact ⟨v, rfl⟩
  obtain ⟨v', hv'⟩ := hmem
  have hrow : ∀ (u : Fin (n + 1) → ℝ) (y : Fin (n + 1) → ℝ),
      fderiv ℝ (fun y : Fin (n + 1) → ℝ ↦ y p) y u = u p := fun u y ↦
    DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt.fderiv u
  have hp' : v' p = 0 := by
    rw [← hrow v' x', ← h'.fderiv_coord hx' _ (fun y hy ↦ h'.axis_row hn hy),
      show fderiv ℝ (fun y ↦ φ' (y, s.1)) x' v' = _ from hv',
      h.fderiv_coord hx _ (fun y hy ↦ h.axis_row hn hy), hrow, hv]
  rw [← h.fderiv_coord hx _ (fun y hy ↦ h.last_eq _ hy),
    ← show fderiv ℝ (fun y ↦ φ' (y, s.1)) x' v' = _ from hv',
    h'.fderiv_coord hx' _ (fun y hy ↦ h'.last_eq _ hy)]
  exact hax v' hp'

/-- **Two charts have one axis.** -/
theorem eq_single_iff (hx : (x, s.1) ∈ dom) (hx' : (x', s.1) ∈ dom')
    (he : φ (x, s.1) = φ' (x', s.1)) :
    x = Pi.single p (x p) ↔ x' = Pi.single p (x' p) := by
  have key : ∀ {M M' dom dom' φ φ' F F' sh sh' x x'}, M ⊆ σ.M → M' ⊆ σ.M →
      IsBirthChart p M dom φ F sh → IsBirthChart p M' dom' φ' F' sh' →
      (x, s.1) ∈ dom → (x', s.1) ∈ dom' →
      φ (x, s.1) = φ' (x', s.1) → x' = Pi.single p (x' p) → x = Pi.single p (x p) := by
    intro _ _ _ _ _ _ F F' _ _ x x' hM hM' g g' hx hx' he hax
    refine (g.isAxisFunction s.1).eq_single
      ((g.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top))
      (g.fderiv_eq_zero_of_axis hn g' hM hM' hx hx' he fun v hv ↦ ?_)
    rw [hax]
    exact (g'.isAxisFunction s.1).axis _ v hv
  exact ⟨key hM' hM h' h hx' hx he.symm, key hM hM' h h' hx hx' he⟩

/-- **Two charts have one profile.** -/
theorem axisRestriction_eq {X : ℝ} (hx : (Pi.single p X, s.1) ∈ dom)
    (hmem : ((0 : Fin 0 → ℝ), φ (Pi.single p X, s.1), s) ∈ M') :
    (Pi.single p X, s.1) ∈ dom' ∧
      φ' (Pi.single p X, s.1) = φ (Pi.single p X, s.1) ∧
      axisRestriction (fun y ↦ F' (y, s.1)) p X = axisRestriction (fun y ↦ F (y, s.1)) p X := by
  obtain ⟨x', hx', he⟩ := (h'.mem_iff _ s).1 hmem
  have hp : x' p = X := by
    rw [← h.axis_eq hn h' hx hx' he.symm]
    simp
  obtain rfl : x' = Pi.single p X := by
    have := (h.eq_single_iff hn h' hM hM' hx hx' he.symm).1 (by simp)
    rwa [hp] at this
  refine ⟨hx', he, ?_⟩
  show F' (_, s.1) = F (_, s.1)
  rw [← h'.last_eq _ hx', ← h.last_eq _ hx, he]

/-- **The changes of coordinates are smooth.** -/
theorem exists_transition (hx : (x, s.1) ∈ dom) (hx' : (x', s.1) ∈ dom')
    (he : φ (x, s.1) = φ' (x', s.1)) :
    ∃ ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, ψ x = x' ∧ ContDiffAt ℝ ∞ ψ x ∧
      ∀ᶠ y in 𝓝 x, (ψ y, s.1) ∈ dom' ∧ φ' (ψ y, s.1) = φ (y, s.1) ∧ ψ y p = y p ∧
        F' (ψ y, s.1) = F (y, s.1) := by
  let D := fderiv ℝ (fun y ↦ φ' (y, s.1)) x'
  have hinj : LinearMap.ker D.toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 (h'.injective_fderiv _ hx')
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap hinj
  let L : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := L₀.toContinuousLinearMap
  have hL : ∀ v, L (D v) = v := fun v ↦ LinearMap.congr_fun hL₀ v
  let q := L.comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (k + (n + 1)) → ℝ))
  let z : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), φ' (x', s.1), s)
  have hz : z ∈ σ.M := hM' ((h'.mem_iff _ s).2 ⟨x', hx', rfl⟩)
  have hV := h'.verticalCoords_eq_range hM' hx'
  have hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M z)) := by
    have hsnd : ∀ u ∈ verticalSpace σ.M z, u.2 ∈ LinearMap.range D.toLinearMap := fun u hu ↦ by
      rw [← hV]
      exact ⟨u, hu, rfl⟩
    refine ⟨fun a b hab ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨va, hva⟩ := hsnd a a.2
      obtain ⟨vb, hvb⟩ := hsnd b b.2
      have hab' : L (a : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)).2 =
          L (b : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)).2 := hab
      rw [← hva, ← hvb] at hab'
      obtain rfl : va = vb := (hL va).symm.trans (hab'.trans (hL vb))
      exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (hva.symm.trans hvb))
    · obtain ⟨u, hu, huv⟩ : D v ∈ verticalCoords σ.M z := by
        rw [hV]
        exact ⟨v, rfl⟩
      exact ⟨⟨u, hu⟩, show L u.2 = v by rw [show u.2 = D v from huv, hL]⟩
  obtain ⟨δ, ε, g, hg⟩ := exists_isSheetChart σ hz q hq
  let f := fun y ↦ L (φ' (y, s.1))
  have hf : ContDiffAt ℝ ∞ f x' := L.contDiff.contDiffAt.comp x' (h'.contDiffAt_slice hx')
  have hf' : HasFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] _) x' :=
    (L.hasFDerivAt.comp x' ((h'.contDiffAt_slice hx').differentiableAt
      (by simp)).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext hL)
  let ψ := fun y ↦ hf.localInverse hf' (by simp) (L (φ (y, s.1)))
  have hψx : ψ x = x' := by
    show hf.localInverse hf' _ (L (φ (x, s.1))) = x'
    rw [he]
    exact hf.localInverse_apply_image hf' (by simp)
  have hLφ : ContDiffAt ℝ ∞ (fun y ↦ L (φ (y, s.1))) x :=
    L.contDiff.contDiffAt.comp x (h.contDiffAt_slice hx)
  have hψ : ContDiffAt ℝ ∞ ψ x := by
    refine ContDiffAt.comp x ?_ hLφ
    rw [he]
    exact hf.to_localInverse hf' (by simp)
  have hψc : Tendsto ψ (𝓝 x) (𝓝 x') := hψx ▸ hψ.continuousAt
  have hφc : Tendsto (fun y ↦ ((0 : Fin 0 → ℝ), φ (y, s.1))) (𝓝 x) (𝓝 (z.1, z.2.1)) := by
    show Tendsto _ _ (𝓝 ((0 : Fin 0 → ℝ), φ' (x', s.1)))
    rw [← he]
    exact tendsto_const_nhds.prodMk_nhds (h.contDiffAt_slice hx).continuousAt
  have hφc' : Tendsto (fun y ↦ ((0 : Fin 0 → ℝ), φ' (ψ y, s.1))) (𝓝 x) (𝓝 (z.1, z.2.1)) :=
    tendsto_const_nhds.prodMk_nhds ((h'.contDiffAt_slice hx').continuousAt.tendsto.comp hψc)
  have hwin : ∀ᶠ u in 𝓝 (z.1, z.2.1), (q u, s.1) ∈ Metric.ball (q (z.1, z.2.1), z.2.2.1) ε ∧
      dist u (z.1, z.2.1) < δ :=
    (((q.continuous.tendsto _).prodMk_nhds tendsto_const_nhds).eventually
      (show ∀ᶠ b in 𝓝 (q (z.1, z.2.1), s.1), b ∈ Metric.ball (q (z.1, z.2.1), z.2.2.1) ε from
        Metric.ball_mem_nhds _ hg.pos)).and (Metric.ball_mem_nhds _ (hg.pos.trans_le hg.le))
  have hinv : ∀ᶠ y in 𝓝 x, f (ψ y) = L (φ (y, s.1)) := by
    have := (hf.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
    rw [show f x' = L (φ (x, s.1)) by rw [he]] at this
    exact hLφ.continuousAt.eventually this
  refine ⟨ψ, hψx, hψ, ?_⟩
  filter_upwards [h.eventually_mem hx, hψc.eventually (h'.eventually_mem hx'), hinv,
    hφc.eventually hwin, hφc'.eventually hwin] with y hy hy' hyf hyw hyw'
  have e₁ := (hg.mem_iff ((0 : Fin 0 → ℝ), φ (y, s.1), s) hyw.1 hyw.2).1
    (hM ((h.mem_iff _ s).2 ⟨y, hy, rfl⟩))
  have e₂ := (hg.mem_iff ((0 : Fin 0 → ℝ), φ' (ψ y, s.1), s) hyw'.1 hyw'.2).1
    (hM' ((h'.mem_iff _ s).2 ⟨ψ y, hy', rfl⟩))
  have hφe : φ' (ψ y, s.1) = φ (y, s.1) := by
    refine (Prod.mk.inj (e₂.trans (Eq.trans ?_ e₁.symm))).2
    show g (L (φ' (ψ y, s.1)), s.1) = g (L (φ (y, s.1)), s.1)
    rw [show L (φ' (ψ y, s.1)) = L (φ (y, s.1)) from hyf]
  exact ⟨hy', hφe, h'.axis_eq hn h hy' hy hφe, by rw [← h'.last_eq _ hy', ← h.last_eq _ hy, hφe]⟩

/-- **The transversal forms correspond**: on the axis the second differentials of the height of
two charts are carried to each other by a change of coordinates which keeps the member. -/
theorem hessian_eq_transition {X : ℝ} (hx : (Pi.single p X, s.1) ∈ dom)
    (hmem : ((0 : Fin 0 → ℝ), φ (Pi.single p X, s.1), s) ∈ M') :
    ∃ ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, ψ (Pi.single p X) = Pi.single p X ∧
      (∀ v, fderiv ℝ ψ (Pi.single p X) v p = v p) ∧
      (∀ v, fderiv ℝ (fun y ↦ φ' (y, s.1)) (Pi.single p X) (fderiv ℝ ψ (Pi.single p X) v) =
        fderiv ℝ (fun y ↦ φ (y, s.1)) (Pi.single p X) v) ∧
      ∀ v w, fderiv ℝ (fderiv ℝ fun y ↦ F (y, s.1)) (Pi.single p X) v w =
        fderiv ℝ (fderiv ℝ fun y ↦ F' (y, s.1)) (Pi.single p X)
          (fderiv ℝ ψ (Pi.single p X) v) (fderiv ℝ ψ (Pi.single p X) w) := by
  obtain ⟨hx', he, -⟩ := h.axisRestriction_eq hn h' hM hM' hx hmem
  obtain ⟨ψ, hψx, hψ, hev⟩ := h.exists_transition hn h' hM hM' hx hx' he.symm
  have hψd := (hψ.differentiableAt (by simp)).hasFDerivAt
  refine ⟨ψ, hψx, fun v ↦ ?_, fun v ↦ ?_, fun v w ↦ ?_⟩
  · let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p
    exact DFunLike.congr_fun ((π.hasFDerivAt.comp _ hψd).unique
      (π.hasFDerivAt.congr_of_eventuallyEq (hev.mono fun y hy ↦ hy.2.2.1))) v
  · exact DFunLike.congr_fun (((hψx.symm ▸ ((h'.contDiffAt_slice hx').differentiableAt
      (by simp)).hasFDerivAt : HasFDerivAt (fun y ↦ φ' (y, s.1))
        (fderiv ℝ (fun y ↦ φ' (y, s.1)) (Pi.single p X)) (ψ (Pi.single p X))).comp _ hψd).unique
      (((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
        (hev.mono fun y hy ↦ hy.2.1))) v
  · have hF' : ContDiffAt ℝ 2 (fun y ↦ F' (y, s.1)) (ψ (Pi.single p X)) :=
      ((h'.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffAt
    rw [fderiv_fderiv_of_comp_eq (p := p) hF' (hψ.of_le (WithTop.coe_le_coe.2 le_top))
      (hev.mono fun y hy ↦ hy.2.2.1) (hev.mono fun y hy ↦ hy.2.2.2)
      (fun u hu ↦ by rw [hψx]; exact (h'.isAxisFunction s.1).axis X u hu) v w, hψx]

end IsBirthChart

end TangleGeneral.Higher
