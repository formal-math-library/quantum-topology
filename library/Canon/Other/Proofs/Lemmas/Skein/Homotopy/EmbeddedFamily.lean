import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Framed links are stable in smooth families

If one member of a family of periodic curves in the tangent bundle, smooth in the parameter and
the variable, is a framed link, so are all members for parameters nearby.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [IsManifold I ∞ M] in
/-- A point of a smooth map into the tangent bundle has a smooth base point. -/
lemma contMDiffAt_proj_comp [IsManifold I ∞ M] {G : P → TangentBundle I M} {p : P}
    (hG : ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ G p) :
    ContMDiffAt 𝓘(ℝ, P) I ∞ (fun q => (G q).proj) p :=
  (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).contMDiffAt.comp p hG

/-- Coordinates of a smooth map into the tangent bundle are smooth. -/
lemma contDiffAt_tangentCoord {G : P → TangentBundle I M} {p : P} {x : M}
    (hG : ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ G p) (hx : (G p).proj ∈ (extChartAt I x).source) :
    ContDiffAt ℝ ∞ (fun q => tangentCoord I x (G q)) p := by
  have h := (contMDiffOn_tangentCoord (I := I) x).contMDiffAt
    (((isOpen_extChartAt_source x).preimage (FiberBundle.continuous_proj E _)).mem_nhds hx)
  exact contMDiffAt_iff_contDiffAt.1 (h.comp p hG)

/-- The velocity in a chart of a curve in a parametrised family of points. -/
lemma mfderiv_extChartAt_curveVelocity_comp {G : P → TangentBundle I M} {x : M} {γ : ℝ → P}
    {γ' : P} {r : ℝ} (hG : ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ G (γ r))
    (hγ : HasDerivAt γ γ' r) (hx : (G (γ r)).proj ∈ (extChartAt I x).source) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x) (G (γ r)).proj
        (curveVelocity I (fun u => (G (γ u)).proj) r) =
      fderiv ℝ (fun q => (tangentCoord I x (G q)).1) (γ r) γ' := by
  refine (mfderiv_extChartAt_curveVelocity (γ := fun u => (G (γ u)).proj) ?_ hx).trans ?_
  rotate_left
  · exact (((contDiffAt_tangentCoord hG hx).fst.differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt r hγ).deriv
  · exact ((contMDiffAt_proj_comp hG).mdifferentiableAt (by simp)).comp r
      hγ.differentiableAt.mdifferentiableAt

section Family

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {U : Set Θ} {n : ℕ}
  {G : Fin n → Θ × ℝ → TangentBundle I M} {θ₀ : Θ}

omit [NormedSpace ℝ Θ] in
lemma hasDerivAt_slice [NormedSpace ℝ Θ] (θ : Θ) (t : ℝ) :
    HasDerivAt (fun u => (θ, u)) ((0 : Θ), (1 : ℝ)) t :=
  (hasDerivAt_const t θ).prodMk (hasDerivAt_id t)

lemma continuousAt_timeDeriv {g : Θ × ℝ → TangentBundle I M} {q : Θ × ℝ} {x : M}
    (hg : ContMDiffAt 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g q) (hx : (g q).proj ∈ (extChartAt I x).source) :
    ContinuousAt (fun r => fderiv ℝ (fun r' => (tangentCoord I x (g r')).1) r (0, 1)) q :=
  (((contDiffAt_tangentCoord hg hx).fst.fderiv_right (m := ∞) le_rfl).clm_apply
    contDiffAt_const).continuousAt

lemma eventually_independent [FiniteDimensional ℝ E] {g : Θ × ℝ → TangentBundle I M}
    (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g (U ×ˢ univ)) (h0 : θ₀ ∈ U)
    {t₀ : ℝ} (h : LinearIndependent ℝ
      ![curveVelocity I (fun u => (g (θ₀, u)).proj) t₀, (g (θ₀, t₀)).2]) :
    ∀ᶠ q in 𝓝 (θ₀, t₀), LinearIndependent ℝ
      ![curveVelocity I (fun u => (g (q.1, u)).proj) q.2, (g q).2] := by
  set x := (g (θ₀, t₀)).proj
  have hS : ∀ q ∈ U ×ˢ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g q := fun q hq =>
    hg.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
  have hcoord : ∀ q ∈ U ×ˢ (univ : Set ℝ), (g q).proj ∈ (extChartAt I x).source →
      (LinearIndependent ℝ ![curveVelocity I (fun u => (g (q.1, u)).proj) q.2, (g q).2] ↔
        LinearIndependent ℝ ![fderiv ℝ (fun r => (tangentCoord I x (g r)).1) q (0, 1),
          (tangentCoord I x (g q)).2]) := by
    intro q hq hx
    rw [← mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (q.1, u)) (r := q.2) (hS q hq)
      (hasDerivAt_slice q.1 q.2) hx,
      ← linearIndependent_extChartAt_pair_iff hx]
    rfl
  have hq₀ : (θ₀, t₀) ∈ U ×ˢ (univ : Set ℝ) := ⟨h0, trivial⟩
  have hx₀ : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hc : ContinuousAt (fun q => (![fderiv ℝ (fun r => (tangentCoord I x (g r)).1) q (0, 1),
      (tangentCoord I x (g q)).2] : Fin 2 → E)) (θ₀, t₀) := by
    refine continuousAt_pi.2 fun j => ?_
    fin_cases j
    · exact continuousAt_timeDeriv (hS _ hq₀) hx₀
    · exact (contDiffAt_tangentCoord (hS _ hq₀) hx₀).snd.continuousAt
  filter_upwards [(hU.prod isOpen_univ).mem_nhds hq₀,
    ((contMDiffAt_proj_comp (hS _ hq₀)).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds hx₀)),
    hc.preimage_mem_nhds (isOpen_setOfPred_linearIndependent.mem_nhds ((hcoord _ hq₀ hx₀).1 h))]
    with q hq hx hli
  exact (hcoord q hq hx).2 hli

lemma eventually_locally_injective [FiniteDimensional ℝ E] {g : Θ × ℝ → TangentBundle I M}
    (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g (U ×ˢ univ)) (h0 : θ₀ ∈ U)
    {t₀ : ℝ} (h : curveVelocity I (fun u => (g (θ₀, u)).proj) t₀ ≠ 0) :
    ∀ᶠ q : Θ × ℝ × ℝ in 𝓝 (θ₀, t₀, t₀),
      (g (q.1, q.2.1)).proj = (g (q.1, q.2.2)).proj → q.2.1 = q.2.2 := by
  set x := (g (θ₀, t₀)).proj
  have hq₀ : (θ₀, t₀) ∈ U ×ˢ (univ : Set ℝ) := ⟨h0, trivial⟩
  have hS : ∀ q ∈ U ×ˢ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g q := fun q hq =>
    hg.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
  have hx₀ : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  set f : Θ × ℝ → E := fun r => (tangentCoord I x (g r)).1 with hf
  have ha : fderiv ℝ f (θ₀, t₀) (0, 1) ≠ 0 := by
    rw [← mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (θ₀, u)) (hS _ hq₀)
      (hasDerivAt_slice θ₀ t₀) hx₀]
    exact fun e => h (injective_mfderiv_extChartAt hx₀ (e.trans (map_zero _).symm))
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) ha
  have hev : ∀ᶠ q in 𝓝 (θ₀, t₀), q ∈ U ×ˢ (univ : Set ℝ) ∧
      (g q).proj ∈ (extChartAt I x).source ∧ 0 < ℓ (fderiv ℝ f q (0, 1)) :=
    ((hU.prod isOpen_univ).eventually_mem hq₀).and <|
      ((contMDiffAt_proj_comp (hS _ hq₀)).continuousAt.eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds hx₀)).and
      ((ℓ.continuous.continuousAt.comp (continuousAt_timeDeriv (hS _ hq₀) hx₀)).eventually_mem
        (Ioi_mem_nhds (by rw [comp_apply, hℓ]; exact one_pos)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Metric.ball_mem_nhds (θ₀, t₀, t₀) hε] with ⟨θ, a, b⟩ hq he
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have hmem : ∀ r ∈ Metric.ball t₀ ε, (θ, r) ∈ Metric.ball (θ₀, t₀) ε := fun r hr => by
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hq.1, hr⟩
  have hd : ∀ r ∈ Metric.ball t₀ ε, HasDerivAt (fun r' => ℓ (f (θ, r')))
      (ℓ (fderiv ℝ f (θ, r) (0, 1))) r := fun r hr => by
    obtain ⟨hqU, hx, -⟩ := hball _ (hmem r hr)
    exact ℓ.hasFDerivAt.comp_hasDerivAt r
      ((((contDiffAt_tangentCoord (hS _ hqU) hx).fst.differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt r
          (hasDerivAt_slice θ r))
  have hmono : StrictMonoOn (fun r => ℓ (f (θ, r))) (Metric.ball t₀ ε) :=
    strictMonoOn_of_deriv_pos (convex_ball t₀ ε)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt) fun r hr => by
        rw [Metric.isOpen_ball.interior_eq] at hr
        rw [(hd r hr).deriv]
        exact (hball _ (hmem r hr)).2.2
  exact hmono.injOn hq.2.1 hq.2.2
    (congrArg (fun y => ℓ (extChartAt I x y)) he)

/-- Near a point of an immersed member and its translate by a period, only translates by that
period have the same image. -/
lemma eventually_eq_add_int [FiniteDimensional ℝ E] {g : Θ × ℝ → TangentBundle I M}
    (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ g (U ×ˢ univ))
    (hper : ∀ θ ∈ U, Periodic (fun t => g (θ, t)) 1) (h0 : θ₀ ∈ U) {s : ℝ}
    (h : curveVelocity I (fun u => (g (θ₀, u)).proj) s ≠ 0) (k : ℤ) :
    ∀ᶠ q : Θ × ℝ × ℝ in 𝓝 (θ₀, s, s + k),
      (g (q.1, q.2.1)).proj = (g (q.1, q.2.2)).proj → q.2.2 = q.2.1 + k := by
  have hshift : Continuous fun q : Θ × ℝ × ℝ => (q.1, q.2.1, q.2.2 - k) := by fun_prop
  filter_upwards [(hshift.tendsto' (θ₀, s, s + k) (θ₀, s, s) (by simp)).eventually
      (eventually_locally_injective hU hg h0 h),
    continuous_fst.continuousAt.eventually_mem (hU.mem_nhds h0)] with ⟨θ, a, b⟩ h hθ hab
  have hb : (g (θ, b - k)).proj = (g (θ, b)).proj := by
    have h' := (hper θ hθ).int_mul k (b - k)
    simp only [mul_one, sub_add_cancel] at h'
    rw [← h']
  have := h (hab.trans hb.symm)
  linarith

/-- The conditions on a framed link at the parameters of `K`: independence there, and injectivity
on pairs of them. -/
structure IsBandOn (b : Fin n → ℝ → TangentBundle I M) (K : Set ℝ) : Prop where
  independent : ∀ i, ∀ t ∈ K,
    LinearIndependent ℝ ![curveVelocity I (fun u => (b i u).proj) t, (b i t).2]
  injective : ∀ i j, ∀ s ∈ K, ∀ t ∈ K, (b i s).proj = (b j t).proj → i = j ∧ ∃ k : ℤ, t = s + k

omit [IsManifold I ∞ M] in
lemma IsBandOn.mono {b : Fin n → ℝ → TangentBundle I M} {K K' : Set ℝ} (h : IsBandOn b K)
    (hK : K' ⊆ K) : IsBandOn b K' :=
  ⟨fun i t ht => h.independent i t (hK ht),
    fun i j s hs t ht => h.injective i j s (hK hs) t (hK ht)⟩

/-- The conditions on a framed link over a compact set of parameters persist in a smooth family of
periodic curves. -/
theorem eventually_isBandOn [FiniteDimensional ℝ E] [T2Space M] (hU : IsOpen U)
    (hG : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ (G i) (U ×ˢ univ))
    (hper : ∀ i, ∀ θ ∈ U, Periodic (fun t => G i (θ, t)) 1) (h0 : θ₀ ∈ U) {K : Set ℝ}
    (hK : IsCompact K) (hband : IsBandOn (fun i t => G i (θ₀, t)) K) :
    ∀ᶠ θ in 𝓝 θ₀, IsBandOn (fun i t => G i (θ, t)) K := by
  have hind : ∀ᶠ θ in 𝓝 θ₀, ∀ i, ∀ t ∈ K,
      LinearIndependent ℝ ![curveVelocity I (fun u => (G i (θ, u)).proj) t, (G i (θ, t)).2] :=
    eventually_all.2 fun i => hK.eventually_forall_of_forall_eventually fun t ht =>
      eventually_independent hU (hG i) h0 (hband.independent i t ht)
  have hinj : ∀ᶠ θ in 𝓝 θ₀, ∀ i j, ∀ p ∈ K ×ˢ K,
      (G i (θ, p.1)).proj = (G j (θ, p.2)).proj → i = j ∧ ∃ k : ℤ, p.2 = p.1 + k := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (hK.prod hK).eventually_forall_of_forall_eventually ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    by_cases he : (G i (θ₀, s)).proj = (G j (θ₀, t)).proj
    · obtain ⟨rfl, k, rfl⟩ := hband.injective i j s hs t ht he
      have hne : curveVelocity I (fun u => (G i (θ₀, u)).proj) s ≠ 0 := fun e =>
        (hband.independent i s hs).ne_zero 0 (by simpa using e)
      filter_upwards [eventually_eq_add_int hU (hG i) (hper i) h0 hne k] with q h hab
        using ⟨rfl, k, h hab⟩
    · have hc : ∀ (l : Fin n) (r : ℝ), ContinuousAt (fun q => (G l q).proj) (θ₀, r) := fun l r =>
        (contMDiffAt_proj_comp ((hG l).contMDiffAt ((hU.prod isOpen_univ).mem_nhds
          ⟨h0, trivial⟩))).continuousAt
      have h2 : ContinuousAt (fun q : Θ × ℝ × ℝ =>
          ((G i (q.1, q.2.1)).proj, (G j (q.1, q.2.2)).proj)) (θ₀, s, t) :=
        ((hc i s).comp_of_eq (f := fun q : Θ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop) rfl).prodMk
          ((hc j t).comp_of_eq (f := fun q : Θ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop) rfl)
      filter_upwards [h2.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds he)]
        with q hq h using absurd h hq
  filter_upwards [hind, hinj] with θ hind hinj
  exact ⟨hind, fun i j s hs t ht e => hinj i j (s, t) ⟨hs, ht⟩ e⟩

end Family

/-- Periodic smooth curves of framed points are a framed link once they satisfy the conditions on
one period. -/
theorem IsBandOn.isFramedLinkBand {n : ℕ} {b : Fin n → ℝ → TangentBundle I M}
    (hsm : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ (b i)) (hper : ∀ i, Periodic (b i) 1)
    (h : IsBandOn b (Icc 0 1)) : IsFramedLinkBand b := by
  have hP : ∀ (i) (t : ℝ) (k : ℤ), b i (t + k) = b i t := fun i t k => by
    simpa using (hper i).int_mul k t
  have hfract : ∀ (i) (t : ℝ), b i (Int.fract t) = b i t := fun i t => by
    conv_rhs => rw [← Int.fract_add_floor t, hP]
  refine ⟨hsm, hper, fun i j s t e => ?_, fun i t => ?_⟩
  · obtain ⟨rfl, k, hk⟩ := h.injective i j (Int.fract s)
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (Int.fract t)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      (by rw [hfract, hfract]; exact e)
    refine ⟨rfl, k + ⌊t⌋ - ⌊s⌋, ?_⟩
    simp only [Int.fract] at hk
    push_cast
    linarith
  · have hv : curveVelocity I (fun u => (b i u).proj) t =
        curveVelocity I (fun u => (b i u).proj) (Int.fract t) := by
      have hd : MDifferentiableAt 𝓘(ℝ) I (fun u => (b i u).proj) (Int.fract t) :=
        (contMDiffAt_proj_comp (hsm i (Int.fract t))).mdifferentiableAt (by simp)
      have he : (fun u => (b i u).proj) =
          (fun u => (b i u).proj) ∘ fun u => u - ⌊t⌋ := funext fun u =>
        congrArg TotalSpace.proj (by simpa [sub_eq_add_neg] using (hP i u (-⌊t⌋)).symm)
      conv_lhs => rw [he, curveVelocity_comp (h := fun u : ℝ => u - ⌊t⌋) hd (by fun_prop)]
      rw [deriv_sub_const, deriv_id'', one_smul]
      rfl
    have := h.independent i (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [hfract] at this
    convert this using 1
    rw [hv]


section Family

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {U : Set Θ} {n : ℕ}
  {G : Fin n → Θ × ℝ → TangentBundle I M} {θ₀ : Θ}

/-- The members of a smooth family near a framed link are framed links. -/
theorem eventually_isFramedLinkBand [FiniteDimensional ℝ E] [T2Space M] (hU : IsOpen U)
    (hG : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ) I.tangent ∞ (G i) (U ×ˢ univ))
    (hper : ∀ i, ∀ θ ∈ U, Periodic (fun t => G i (θ, t)) 1) (h0 : θ₀ ∈ U)
    (hband : IsFramedLinkBand fun i t => G i (θ₀, t)) :
    ∀ᶠ θ in 𝓝 θ₀, IsFramedLinkBand fun i t => G i (θ, t) := by
  filter_upwards [hU.mem_nhds h0, eventually_isBandOn hU hG hper h0 isCompact_Icc
    ⟨fun i t _ => hband.independent i t, fun i j s _ t _ => hband.injective i j s t⟩] with θ hθ h
  exact h.isFramedLinkBand (fun i => (hG i).comp_contMDiff
    (contDiff_const.prodMk contDiff_id).contMDiff fun t => ⟨hθ, trivial⟩) fun i => hper i θ hθ

end Family

end Canon.Skein
