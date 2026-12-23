import Canon.CobordismLow.DimensionTwo.Proofs.Sites.PatchExtension
import Canon.TangleGeneral.Generation.Proofs.StepLocal.StableExtrema

/-!
# Nondegenerate horizontal points in continuous families of every dimension

A member of a family without heights is, near each of its points, a graph over its tangent space
which is smooth along the fibres and continuous in the parameter, and a point is horizontal
exactly when the height has derivative zero on this graph.  When the Hessian of the height at a
horizontal point is injective, each nearby member has at most one horizontal point near it.  When
it is positive, each nearby member has one horizontal point near it, a strict minimum of the
height there, which tends to the point.

## Main results

* `TangleGeneral.Higher.exists_memberGraph`: graphs, with their horizontal points.
* `TangleGeneral.Higher.eventually_subsingleton_horizontal`: isolation.
* `TangleGeneral.Higher.eventually_existsUnique_minimum`: stability of minima.
-/

open Set Filter Metric Canon.Bordism HigherBord
open TangleGeneral.Generation (IsHorizontalIn timeHeight memberTimes isHorizontalIn_iff_span
  isFibrewiseSubmanifold_memberTimes)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {v : P → FamilyMember (k + 1) 1 K}

/-- **Graphs of members**: near a point each member of a family without heights is the graph of a
map over a Euclidean space, smooth along the fibres, and its horizontal points are those at which
the height of the graph is critical. -/
theorem exists_memberGraph (hv : IsMemberFamily n v) (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0)
    {x : P} {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v x).part 0) :
    ∃ (O : Set ((Fin n → ℝ) × P)) (W : Set (Canon.Bordism.Ambient (k + 1) × P))
      (ρ : Canon.Bordism.Ambient (k + 1) →L[ℝ] Fin n → ℝ)
      (g : (Fin n → ℝ) × P → Fin (k + 1) → ℝ),
      IsOpen O ∧ IsOpen W ∧ (e, x) ∈ W ∧ IsSmoothAlongFibres g O ∧
        (∀ q ∈ O, ((0 : ℕ → ℝ), g q) ∈ (v q.2).part 0 ∧ ρ ((0 : ℕ → ℝ), g q) = q.1) ∧
        ∀ y s, (y, s) ∈ W → y ∈ (v s).part 0 → (ρ y, s) ∈ O ∧ g (ρ y, s) = y.2 ∧
          (IsHorizontalIn (v s) y ↔
            fibreDeriv (fun q ↦ g q (Fin.last k)) (ρ y, s) = 0) := by
  have hS := isFibrewiseSubmanifold_memberTimes hv h0
  have hpt : ∀ {y s}, y ∈ (v s).part 0 → (y.2, s) ∈ memberTimes v := fun {y s} hy ↦
    show ((0 : ℕ → ℝ), y.2) ∈ (v s).part 0 from (Prod.ext (h0 s y hy) rfl : y = (0, y.2)) ▸ hy
  let T := Submodule.span ℝ (tangentConeAt ℝ {y | (y, x) ∈ memberTimes v} e.2)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin (k + 1) → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ := hS.exists_graph (hpt he) rfl π hπ
  have hfin : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ T :=
    (Module.finrank_fin_fun ℝ).trans (hS.finrank_span_tangentConeAt (hpt he)).symm
  let L : (Fin n → ℝ) ≃L[ℝ] T := ContinuousLinearEquiv.ofFinrankEq hfin
  let ρ : Canon.Bordism.Ambient (k + 1) →L[ℝ] Fin n → ℝ :=
    (L.symm : T →L[ℝ] Fin n → ℝ).comp (π.comp (ContinuousLinearMap.snd ℝ _ _))
  have hg : IsSmoothAlongFibres (fun q : (Fin n → ℝ) × P ↦ sec (L q.1, q.2))
      {q | (L q.1, q.2) ∈ O} := hsec.comp_right hO (L : (Fin n → ℝ) →L[ℝ] T)
  refine ⟨{q | (L q.1, q.2) ∈ O}, {p | (p.1.2, p.2) ∈ W}, ρ, fun q ↦ sec (L q.1, q.2),
    hO.preimage (by fun_prop), hW.preimage (by fun_prop), hpW, hg,
    fun q hq ↦ ⟨(hval _ hq).1, ?_⟩, fun y s hyW hy ↦ ?_⟩
  · show L.symm (π (sec (L q.1, q.2))) = q.1
    rw [(hval _ hq).2, L.symm_apply_apply]
  obtain ⟨hyO, hys⟩ := huniq (y.2, s) hyW (hpt hy)
  have hL : L (ρ y) = π y.2 := L.apply_symm_apply _
  refine ⟨show (L (ρ y), s) ∈ O from hL.symm ▸ hyO, show sec (L (ρ y), s) = y.2 from hL.symm ▸ hys,
    ?_⟩
  have hd : fibreDeriv (fun q : (Fin n → ℝ) × P ↦ sec (L q.1, q.2) (Fin.last k)) (ρ y, s) =
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).comp
        (fibreDeriv sec (π y.2, s))).comp (L : (Fin n → ℝ) →L[ℝ] T) :=
    (HasFDerivAt.comp (g := fun a ↦ sec (a, s) (Fin.last k)) (ρ y)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
        (Fin.last k)).hasFDerivAt.comp (L (ρ y)) (hsec.hasFDerivAt (q := (L (ρ y), s))
          (hL.symm ▸ hyO))) (L : (Fin n → ℝ) →L[ℝ] T).hasFDerivAt).fderiv.trans (by rw [hL])
  rw [isHorizontalIn_iff_span h0 hy,
    span_tangentConeAt_of_graph π hπ hO hW hsec hval huniq hyW (hpt hy), hd]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun u ↦ h _ ⟨L u, rfl⟩, fun h u ⟨w, hw⟩ ↦ ?_⟩
  rw [← hw]
  simpa using DFunLike.congr_fun h (L.symm w)

/-- The translated graph of a member through one of its points, with the Hessian of its height. -/
theorem memberGraph_chart {O : Set ((Fin n → ℝ) × P)} (hO : IsOpen O)
    {g : (Fin n → ℝ) × P → Fin (k + 1) → ℝ} (hg : IsSmoothAlongFibres g O)
    {ρ : Canon.Bordism.Ambient (k + 1) →L[ℝ] Fin n → ℝ}
    (hval : ∀ q ∈ O, ((0 : ℕ → ℝ), g q) ∈ (v q.2).part 0 ∧ ρ ((0 : ℕ → ℝ), g q) = q.1)
    {a : Fin n → ℝ} {x : P} (ha : (a, x) ∈ O) :
    ContDiffAt ℝ ∞ (fun ξ ↦ g (a + ξ, x)) 0 ∧
      Function.Injective (fderiv ℝ (fun ξ ↦ g (a + ξ, x)) 0) ∧
      (∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), g (a + ξ, x)) ∈ (v x).part 0) ∧
      fderiv ℝ (fun ξ ↦ g (a + ξ, x) (Fin.last k)) 0 =
        fibreDeriv (fun q ↦ g q (Fin.last k)) (a, x) ∧
      fderiv ℝ (fderiv ℝ fun ξ ↦ g (a + ξ, x) (Fin.last k)) 0 =
        fibreDeriv (fibreDeriv fun q ↦ g q (Fin.last k)) (a, x) := by
  have hmem : ∀ᶠ ξ in 𝓝 (0 : Fin n → ℝ), (a + ξ, x) ∈ O :=
    ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt.eventually
      (hO.mem_nhds (by simpa using ha))
  refine ⟨ContDiffAt.comp (g := fun b ↦ g (b, x)) (0 : Fin n → ℝ) (by simpa using hg.1 _ ha)
      (contDiffAt_const.add contDiffAt_id), fun u w huw ↦ ?_, hmem.mono fun ξ hξ ↦ (hval _ hξ).1,
    ?_, ?_⟩
  · have hd : HasFDerivAt (fun ξ ↦ g (a + ξ, x)) (fibreDeriv g (a, x)) 0 := by
      simpa using HasFDerivAt.comp (g := fun b ↦ g (b, x)) (0 : Fin n → ℝ)
        (show HasFDerivAt (fun b ↦ g (b, x)) (fibreDeriv g (a, x)) (a + 0) by
          simpa using hg.hasFDerivAt ha) ((hasFDerivAt_id (0 : Fin n → ℝ)).const_add a)
    let l : (Fin (k + 1) → ℝ) →L[ℝ] Fin n → ℝ := ρ.comp (ContinuousLinearMap.inr ℝ _ _)
    have h1 := l.hasFDerivAt.comp (0 : Fin n → ℝ) hd
    have h2 : HasFDerivAt (fun ξ : Fin n → ℝ ↦ a + ξ) (ContinuousLinearMap.id ℝ _) 0 :=
      (hasFDerivAt_id _).const_add a
    have h := DFunLike.congr_fun
      (h1.unique (h2.congr_of_eventuallyEq (hmem.mono fun ξ hξ ↦ (hval _ hξ).2)))
    rw [hd.fderiv] at huw
    calc u = l (fibreDeriv g (a, x) u) := (h u).symm
      _ = l (fibreDeriv g (a, x) w) := by rw [huw]
      _ = w := h w
  · rw [fderiv_comp_add_left (f := fun b ↦ g (b, x) (Fin.last k)), add_zero]
    rfl
  · rw [show (fderiv ℝ fun ξ ↦ g (a + ξ, x) (Fin.last k)) =
        fun ξ ↦ fderiv ℝ (fun b ↦ g (b, x) (Fin.last k)) (a + ξ) from
        funext fun ξ ↦ fderiv_comp_add_left (f := fun b ↦ g (b, x) (Fin.last k)) a,
      fderiv_comp_add_left (f := fderiv ℝ fun b ↦ g (b, x) (Fin.last k)), add_zero]
    rfl

/-- **Isolation**: near a horizontal point at which the Hessian of the height is injective each
nearby member has at most one horizontal point. -/
theorem eventually_subsingleton_horizontal (hv : IsMemberFamily n v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : IsHorizontalIn (v x) e)
    (hnd : ∀ c : (Fin n → ℝ) → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = e.2 →
      Function.Injective (fderiv ℝ c 0) →
      (∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ (v x).part 0) →
      fderiv ℝ (fun ξ ↦ c ξ (Fin.last k)) 0 = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ (Fin.last k)) 0)) :
    ∃ U ∈ 𝓝 e, ∀ᶠ q in 𝓝 x, ∀ y ∈ U, ∀ y' ∈ U,
      IsHorizontalIn (v q) y → IsHorizontalIn (v q) y' → y = y' := by
  obtain ⟨O, W, ρ, g, hO, hW, heW, hg, hval, huniq⟩ := exists_memberGraph hv h0 he.1
  obtain ⟨ha, hga, hhor⟩ := huniq e x heW he.1
  obtain ⟨hc, hci, hcm, hc₁, hc₂⟩ := memberGraph_chart hO hg hval ha
  have hinj := hnd _ hc (by simpa using hga) hci hcm (hc₁.trans (hhor.1 he))
  rw [hc₂] at hinj
  have hf : IsSmoothAlongFibres (fun q ↦ g q (Fin.last k)) O :=
    hg.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k))
  obtain ⟨U, hU, hUi⟩ :=
    CobordismLow.Sites.exists_injOn_nhds hO (hf.fibreDeriv hO) ha hinj
  have hnhds : ∀ᶠ p in 𝓝 (e, x), (ρ p.1, p.2) ∈ U ∧ p ∈ W :=
    (((ρ.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt.eventually
      (eventually_mem_set.2 hU)).and (hW.mem_nhds heW)
  rw [nhds_prod_eq] at hnhds
  obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.1 hnhds
  refine ⟨{y | pa y}, hpa, hpb.mono fun q hq y hy y' hy' hh hh' ↦ ?_⟩
  obtain ⟨hyU, hyW⟩ := h hy hq
  obtain ⟨hyU', hyW'⟩ := h hy' hq
  obtain ⟨-, hgy, hyh⟩ := huniq y q hyW hh.1
  obtain ⟨-, hgy', hyh'⟩ := huniq y' q hyW' hh'.1
  have heq : (ρ y, q) = (ρ y', q) := hUi hyU hyU' (by simp [hyh.1 hh, hyh'.1 hh'])
  exact Prod.ext ((h0 q y hh.1).trans (h0 q y' hh'.1).symm)
    (hgy.symm.trans ((congrArg g heq).trans hgy'))

/-- Where the Hessian is positive on a convex set a critical point is a strict minimum. -/
theorem lt_of_fderiv_eq_zero_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (hB : Convex ℝ B) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {f'' : E → E →L[ℝ] E →L[ℝ] ℝ} (hf : ∀ a ∈ B, HasFDerivAt f (f' a) a)
    (hf' : ∀ a ∈ B, HasFDerivAt f' (f'' a) a) (hpos : ∀ a ∈ B, ∀ u, u ≠ 0 → 0 < f'' a u u)
    {z b : E} (hz : z ∈ B) (hb : b ∈ B) (hz0 : f' z = 0) (hne : b ≠ z) : f z < f b := by
  let φ : ℝ → ℝ := fun t ↦ f (z + t • (b - z))
  let ψ : ℝ → ℝ := fun t ↦ f' (z + t • (b - z)) (b - z)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (b - z) ∈ B := fun t ht ↦
    hB.add_smul_sub_mem hz hb ht
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ z + t • (b - z)) (b - z) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (b - z)).const_add z
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦
    (hf _ (hmem t ht)).comp_hasDerivAt t (hline t)
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (f'' (z + t • (b - z)) (b - z) (b - z)) t := fun t ht ↦
    ((ContinuousLinearMap.apply ℝ ℝ (b - z)).hasFDerivAt.comp_hasDerivAt t
      ((hf' _ (hmem t ht)).comp_hasDerivAt t (hline t)))
  have hψmono : StrictMonoOn ψ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [(hψ t (interior_subset ht)).deriv]
      exact hpos _ (hmem t (interior_subset ht)) _ (sub_ne_zero.2 hne)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hz0]
  have hφmono : StrictMonoOn φ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [(hφ t (interior_subset ht)).deriv, ← hψ0]
      rw [interior_Icc] at ht
      exact hψmono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  simpa [φ] using hφmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

/-- Positive quadratic forms stay positive nearby. -/
theorem eventually_forall_pos {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Y → E →L[ℝ] E →L[ℝ] ℝ} {y : Y}
    (hH : ContinuousAt H y) (h : ∀ u, u ≠ 0 → 0 < H y u u) :
    ∀ᶠ z in 𝓝 y, ∀ u, u ≠ 0 → 0 < H z u u := by
  have hsphere : ∀ᶠ z in 𝓝 y, ∀ u ∈ sphere (0 : E) 1, 0 < H z u u := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hcont : ContinuousAt (fun z : Y × E ↦ H z.1 z.2 z.2) (y, u) :=
      ((ContinuousAt.comp (g := H) (x := (y, u)) hH continuousAt_fst).clm_apply
        continuousAt_snd).clm_apply continuousAt_snd
    exact hcont.eventually (lt_mem_nhds (h u fun h0 ↦ by simp [h0] at hu))
  refine hsphere.mono fun z hz u hu ↦ ?_
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have := hz (‖u‖⁻¹ • u) (by simp [norm_smul, hu'.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at this
  exact pos_of_mul_pos_right (pos_of_mul_pos_right this (inv_nonneg.2 hu'.le))
    (inv_nonneg.2 hu'.le)

/-- **A minimum on a ball persists**: a function which is less at the centre than on the sphere
keeps, for nearby parameters, a critical point in the ball. -/
theorem eventually_exists_fderiv_eq_zero {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Q] {f : E × Q → ℝ} {a : E} {x : Q} {r : ℝ}
    (hr : 0 < r) (hf : ∀ᶠ q in 𝓝 x, ∀ b ∈ closedBall a r, ContinuousAt f (b, q))
    (hlt : ∀ b ∈ sphere a r, f (a, x) < f (b, x)) :
    ∀ᶠ q in 𝓝 x, ∃ z ∈ ball a r, fderiv ℝ (fun b ↦ f (b, q)) z = 0 := by
  have hedge : ∀ᶠ q in 𝓝 x, ∀ b ∈ sphere a r, f (a, q) < f (b, q) := by
    refine (isCompact_sphere a r).eventually_forall_of_forall_eventually fun b hb ↦ ?_
    exact ContinuousAt.eventually_lt
      (ContinuousAt.comp (g := f) (x := (x, b)) (hf.self_of_nhds a (mem_closedBall_self hr.le))
        (continuousAt_const.prodMk continuousAt_fst))
      (ContinuousAt.comp (g := f) (x := (x, b))
        (hf.self_of_nhds b (sphere_subset_closedBall hb))
        (continuousAt_snd.prodMk continuousAt_fst)) (hlt b hb)
  filter_upwards [hedge, hf] with q hq hqf
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall a r).exists_isMinOn
    ⟨a, mem_closedBall_self hr.le⟩ (f := fun b ↦ f (b, q)) fun b hb ↦
      (ContinuousAt.comp (g := f) (x := b) (hqf b hb)
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hzr : z ∈ ball a r := by
    rcases (mem_closedBall.1 hz).lt_or_eq with h | h
    · exact h
    · exact absurd (hmin (mem_closedBall_self hr.le)) (hq z h).not_ge
  exact ⟨z, hzr, (hmin.isLocalMin (closedBall_mem_nhds_of_mem hzr)).fderiv_eq_zero⟩

/-- **Stability of a minimum**: near a horizontal point at which the Hessian of the height is
positive each nearby member has one horizontal point, which tends to the point and is a strict
minimum of the height there. -/
theorem eventually_existsUnique_minimum (hv : IsMemberFamily n v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : IsHorizontalIn (v x) e)
    (hnd : ∀ c : (Fin n → ℝ) → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = e.2 →
      Function.Injective (fderiv ℝ c 0) →
      (∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ (v x).part 0) →
      fderiv ℝ (fun ξ ↦ c ξ (Fin.last k)) 0 = 0 →
        ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ (Fin.last k)) 0 u u) :
    ∃ U ∈ 𝓝 e,
      (∀ᶠ q in 𝓝 x, ∃ c ∈ U, IsHorizontalIn (v q) c ∧
        ∀ y ∈ U, y ∈ (v q).part 0 → y ≠ c →
          ¬ IsHorizontalIn (v q) y ∧ timeHeight c < timeHeight y) ∧
      ∀ V ∈ 𝓝 e, ∀ᶠ q in 𝓝 x, ∃ c ∈ V, IsHorizontalIn (v q) c := by
  obtain ⟨O, W, ρ, g, hO, hW, heW, hg, hval, huniq⟩ := exists_memberGraph hv h0 he.1
  obtain ⟨ha, hga, hhor⟩ := huniq e x heW he.1
  obtain ⟨hc, hci, hcm, hc₁, hc₂⟩ := memberGraph_chart hO hg hval ha
  set a := ρ e
  have hpos₀ := hnd _ hc (by simpa using hga) hci hcm (hc₁.trans (hhor.1 he))
  rw [hc₂] at hpos₀
  set f : (Fin n → ℝ) × P → ℝ := fun q ↦ g q (Fin.last k)
  have hf : IsSmoothAlongFibres f O :=
    hg.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k))
  have hH : ContinuousOn (fibreDeriv (fibreDeriv f)) O :=
    ((hf.fibreDeriv hO).fibreDeriv hO).continuousOn
  have hpos : ∀ᶠ p in 𝓝 (a, x), ∀ u, u ≠ 0 → 0 < fibreDeriv (fibreDeriv f) p u u :=
    eventually_forall_pos (hH.continuousAt (hO.mem_nhds ha)) hpos₀
  have hback : ∀ᶠ p in 𝓝 (a, x), p ∈ O ∧
      ((((0 : ℕ → ℝ), g p) : Canon.Bordism.Ambient (k + 1)), p.2) ∈ W := by
    refine (eventually_mem_set.2 (hO.mem_nhds ha)).and
      (((continuousAt_const.prodMk (hg.continuousOn.continuousAt (hO.mem_nhds ha))).prodMk
        continuousAt_snd).eventually (hW.mem_nhds ?_))
    show ((((0 : ℕ → ℝ), g (a, x)) : Canon.Bordism.Ambient (k + 1)), x) ∈ W
    rwa [hga, ← (show e = ((0 : ℕ → ℝ), e.2) from Prod.ext (h0 x e he.1) rfl)]
  have hbox := hpos.and hback
  rw [nhds_prod_eq] at hbox
  obtain ⟨pa, hpa, pb, hpb, hbox⟩ := eventually_prod_iff.1 hbox
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  have hbox' : ∀ b ∈ ball a δ, ∀ q, pb q → (∀ u, u ≠ 0 →
      0 < fibreDeriv (fibreDeriv f) (b, q) u u) ∧ (b, q) ∈ O ∧
        ((((0 : ℕ → ℝ), g (b, q)) : Canon.Bordism.Ambient (k + 1)), q) ∈ W :=
    fun b hb q hq ↦ hbox (hδa b hb) hq
  have hstrict : ∀ q, pb q → ∀ z ∈ ball a δ, fibreDeriv f (z, q) = 0 → ∀ b ∈ ball a δ, b ≠ z →
      f (z, q) < f (b, q) := fun q hq z hz hz0 b hb hne ↦
    lt_of_fderiv_eq_zero_of_pos (convex_ball a δ) (f := fun b ↦ f (b, q))
      (f' := fun b ↦ fibreDeriv f (b, q)) (f'' := fun b ↦ fibreDeriv (fibreDeriv f) (b, q))
      (fun c hc ↦ hf.hasFDerivAt (q := (c, q)) (hbox' c hc q hq).2.1)
      (fun c hc ↦ (hf.fibreDeriv hO).hasFDerivAt (q := (c, q)) (hbox' c hc q hq).2.1)
      (fun c hc ↦ (hbox' c hc q hq).1) hz hb hz0 hne
  have hzero : ∀ r, 0 < r → r < δ → ∀ᶠ q in 𝓝 x, ∃ z ∈ ball a r, fibreDeriv f (z, q) = 0 :=
    fun r hr hrδ ↦ eventually_exists_fderiv_eq_zero (f := f) hr
      (hpb.mono fun q hq b hb ↦ hf.continuousOn.continuousAt
        (hO.mem_nhds (hbox' b (closedBall_subset_ball hrδ hb) q hq).2.1))
      fun b hb ↦ hstrict x hpb.self_of_nhds a (mem_ball_self hδ) (hhor.1 he) b
        (closedBall_subset_ball hrδ (sphere_subset_closedBall hb)) fun h ↦ by
          rw [h, mem_sphere, dist_self] at hb
          exact hr.ne hb
  have hpoint : ∀ q, pb q → ∀ z ∈ ball a δ, fibreDeriv f (z, q) = 0 →
      IsHorizontalIn (v q) ((0 : ℕ → ℝ), g (z, q)) := fun q hq z hz hz0 ↦ by
    obtain ⟨-, hzO, hzW⟩ := hbox' z hz q hq
    obtain ⟨-, -, hh⟩ := huniq _ q hzW (hval _ hzO).1
    rw [(hval _ hzO).2] at hh
    exact hh.2 hz0
  have hW' : ∀ᶠ p in 𝓝 (e, x), ρ p.1 ∈ ball a δ ∧ p ∈ W :=
    Eventually.and ((ρ.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds (x := (e, x))
      (ball_mem_nhds a hδ) : ∀ᶠ p in 𝓝 (e, x), ρ p.1 ∈ ball a δ)
      (hW.mem_nhds heW)
  rw [nhds_prod_eq] at hW'
  obtain ⟨pe, hpe, pq, hpq, hW'⟩ := eventually_prod_iff.1 hW'
  have hcV : ∀ V ∈ 𝓝 e, ∀ᶠ q in 𝓝 x, ∃ z ∈ ball a δ, fibreDeriv f (z, q) = 0 ∧
      ((0 : ℕ → ℝ), g (z, q)) ∈ V := fun V hV ↦ by
    have hgV : ∀ᶠ p in 𝓝 (a, x), (((0 : ℕ → ℝ), g p) : Canon.Bordism.Ambient (k + 1)) ∈ V :=
      (continuousAt_const.prodMk (hg.continuousOn.continuousAt (hO.mem_nhds ha))).eventually
        (show V ∈ 𝓝 ((0 : ℕ → ℝ), g (a, x)) by
          rwa [hga, ← (show e = ((0 : ℕ → ℝ), e.2) from Prod.ext (h0 x e he.1) rfl)])
    rw [nhds_prod_eq] at hgV
    obtain ⟨qa, hqa, qb, hqb, hgV⟩ := eventually_prod_iff.1 hgV
    obtain ⟨r, hr, hra⟩ := Metric.eventually_nhds_iff_ball.1 hqa
    filter_upwards [hzero (min r (δ / 2)) (lt_min hr (half_pos hδ))
      ((min_le_right _ _).trans_lt (half_lt_self hδ)), hqb] with q ⟨z, hz, hz0⟩ hqb
    exact ⟨z, ball_subset_ball ((min_le_right _ _).trans (half_le_self hδ.le)) hz, hz0,
      hgV (hra z (ball_subset_ball (min_le_left _ _) hz)) hqb⟩
  refine ⟨{y | pe y}, hpe, ?_, fun V hV ↦ ?_⟩
  · filter_upwards [hpb, hpq, hcV {y | pe y} hpe] with q hq hqW ⟨z, hz, hz0, hzU⟩
    refine ⟨_, hzU, hpoint q hq z hz hz0, fun y hy hyp hne ↦ ?_⟩
    obtain ⟨hyb, hyW⟩ := hW' hy hqW
    obtain ⟨-, hgy, hyh⟩ := huniq y q hyW hyp
    have hyz : ρ y ≠ z := fun h ↦ hne (Prod.ext (h0 q y hyp) (hgy.symm.trans (by rw [h])))
    have hlt : f (z, q) < f (ρ y, q) := hstrict q hq z hz hz0 _ hyb hyz
    refine ⟨fun hh ↦ lt_asymm hlt (hstrict q hq _ hyb (hyh.1 hh) z hz hyz.symm), ?_⟩
    rwa [show f (ρ y, q) = timeHeight y from congrFun hgy _] at hlt
  · filter_upwards [hpb, hcV V hV] with q hq ⟨z, hz, hz0, hzV⟩
    exact ⟨_, hzV, hpoint q hq z hz hz0⟩

end TangleGeneral.Higher
