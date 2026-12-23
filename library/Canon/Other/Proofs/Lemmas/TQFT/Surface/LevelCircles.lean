import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelField
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The circles of a regular level

A compact level without critical points of a function on a surface, inside the interior, is a
disjoint union of finitely many circles, each parametrised positively for the orientation of the
surface and the increase of the function.

## Main results

* `exists_local_parameter`: near a moving point of a curve in a level the level is the curve;
* `exists_levelCircles`: the circles.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ}

/-- Near a point where a curve in a level moves and the function is regular, the level is the
curve, and the parameter extends smoothly. -/
theorem exists_local_parameter (hE : finrank ℝ E = 2) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ → M}
    {c : ℝ} {t₀ : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγc : ∀ t, f (γ t) = c)
    (hint : I.IsInteriorPoint (γ t₀))
    (hreg : ¬IsCriticalPoint I f (γ t₀))
    (hvel : differential 𝓘(ℝ, ℝ) I γ t₀ 1 ≠ 0) :
    ∃ (U : Set M) (τ : M → ℝ), IsOpen U ∧ γ t₀ ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ τ U ∧ τ (γ t₀) = t₀ ∧
      (∀ y ∈ U, f y = c → γ (τ y) = y) ∧ ∀ᶠ t in 𝓝 t₀, τ (γ t) = t := by
  set x := γ t₀
  set w : E := differential 𝓘(ℝ, ℝ) I γ t₀ 1
  obtain ⟨l, hlw⟩ : ∃ l : E →L[ℝ] ℝ, l w ≠ 0 := by
    by_contra! h
    exact hvel ((Module.forall_dual_apply_eq_zero_iff ℝ w).1 fun φ =>
      h (LinearMap.toContinuousLinearMap φ))
  set e := extChartAt I x
  set G : M → ℝ := fun y => l (e y)
  set S := e.source
  have hGs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G S :=
    l.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.mono
      (fun y hy => by rw [← extChartAt_source I]; exact hy))
  have hSo : IsOpen S := isOpen_extChartAt_source x
  have hxS : x ∈ S := mem_extChartAt_source x
  have hΘs : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => (G y, f y)) S :=
    hGs.prodMk_space hf.contMDiffOn
  set A : E →L[ℝ] ℝ := differential I 𝓘(ℝ, ℝ) f x
  have hAw : A w = 0 := by
    have hc := differential_comp (g := f) (f := γ) (x := t₀) ((hf.mdifferentiable (by simp)) x)
      (hγ.mdifferentiable (by simp) t₀) (I := 𝓘(ℝ, ℝ)) (K := 𝓘(ℝ, ℝ))
    rw [show f ∘ γ = fun _ => c from funext hγc] at hc
    have h0 : differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => c) t₀ = 0 := mfderiv_const
    rw [h0] at hc
    exact (DFunLike.congr_fun hc 1).symm
  have hA : A.toLinearMap ≠ 0 := fun h =>
    hreg ⟨hf.mdifferentiable (by simp) x, ContinuousLinearMap.coe_injective h⟩
  have hdG : ∀ b : E, differential I 𝓘(ℝ, ℝ) G x b = l b := fun b => by
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, E)) (g := l) (f := e) x
      l.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source _ x))
    rw [mfderiv_extChartAt_self, mfderiv_eq_fderiv, l.fderiv] at h1
    exact DFunLike.congr_fun h1 b
  have hbij : Bijective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, f y)) x) := by
    set D : E →L[ℝ] ℝ × ℝ :=
      differential I 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, f y)) x
    have hΘd : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, f y)) x :=
      (hΘs.contMDiffAt (hSo.mem_nhds hxS)).mdifferentiableAt (by simp)
    have hi : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
      have hb1 : differential I 𝓘(ℝ, ℝ) G x b = 0 := by
        have hc := differential_comp (g := (Prod.fst : ℝ × ℝ → ℝ)) (f := fun y => (G y, f y))
          (x := x) differentiableAt_fst.mdifferentiableAt hΘd (I := I)
          (J := 𝓘(ℝ, ℝ × ℝ)) (K := 𝓘(ℝ, ℝ))
        refine (DFunLike.congr_fun hc b).trans ?_
        show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) _ (D b) = 0
        rw [hb, map_zero]
      have hb2 : A b = 0 := by
        have hc := differential_comp (g := (Prod.snd : ℝ × ℝ → ℝ)) (f := fun y => (G y, f y))
          (x := x) differentiableAt_snd.mdifferentiableAt hΘd (I := I)
          (J := 𝓘(ℝ, ℝ × ℝ)) (K := 𝓘(ℝ, ℝ))
        refine (DFunLike.congr_fun hc b).trans ?_
        show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) _ (D b) = 0
        rw [hb, map_zero]
      rw [hdG] at hb1
      have hker : finrank ℝ A.toLinearMap.ker = 1 := by
        have h1 := A.toLinearMap.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.2 (LinearMap.surjective_iff_ne_zero.2 hA), finrank_top,
          finrank_self, hE] at h1
        omega
      obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' ⟨w, hAw⟩
        (fun h => hvel (congrArg Subtype.val h))).1 hker ⟨b, hb2⟩
      have hk' : k • w = b := congrArg Subtype.val hk
      rw [← hk', map_smul, smul_eq_mul, mul_eq_zero] at hb1
      rcases hb1 with rfl | h
      · rw [← hk', zero_smul]
      · exact absurd h hlw
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank ℝ E = finrank ℝ (ℝ × ℝ) by simp [hE])).1
        (show Injective D.toLinearMap from hi)⟩
  obtain ⟨Φ, hΦx, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint hint
    (hSo.mem_nhds hxS) hΘs hbij
  set β : ℝ → ℝ := G ∘ γ
  set O := γ ⁻¹' S
  have hOo : IsOpen O := hSo.preimage hγ.continuous
  have hβs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ β O := hGs.comp hγ.contMDiffOn fun _ h => h
  have hβd : Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) β t₀) := by
    have hc := differential_comp (g := G) (f := γ) (x := t₀)
      ((hGs.contMDiffAt (hSo.mem_nhds hxS)).mdifferentiableAt (by simp))
      (hγ.mdifferentiable (by simp) t₀) (I := 𝓘(ℝ, ℝ)) (K := 𝓘(ℝ, ℝ))
    have h1 : differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) β t₀ = ContinuousLinearMap.toSpanSingleton ℝ (l w) := by
      refine ContinuousLinearMap.ext_ring ?_
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      exact (DFunLike.congr_fun hc 1).trans (hdG w)
    show Bijective (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) β t₀)
    rw [h1]
    exact ⟨fun a b h => mul_right_cancel₀ hlw h, fun r => ⟨r / l w, div_mul_cancel₀ r hlw⟩⟩
  obtain ⟨Ψ, hΨt, hΨ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    (I := 𝓘(ℝ, ℝ)) BoundarylessManifold.isInteriorPoint (hOo.mem_nhds hxS) hβs hβd
  have hS1 : IsOpen (S ∩ G ⁻¹' Ψ.target) :=
    hGs.continuousOn.isOpen_inter_preimage hSo Ψ.open_target
  have hGx : G x = Ψ t₀ := hΨ hΨt
  set τ := fun y => Ψ.symm (G y)
  have hτs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ τ (S ∩ G ⁻¹' Ψ.target) :=
    Ψ.contMDiffOn_invFun.comp (hGs.mono inter_subset_left) fun y hy => hy.2
  have hxU : x ∈ S ∩ G ⁻¹' Ψ.target := ⟨hxS, by
    show G x ∈ Ψ.target
    rw [hGx]
    exact Ψ.map_source hΨt⟩
  have hτx : τ x = t₀ := by
    show Ψ.symm (G x) = t₀
    rw [hGx]
    exact Ψ.left_inv hΨt
  refine ⟨(S ∩ G ⁻¹' Ψ.target) ∩ (γ ∘ τ) ⁻¹' (Φ.source ∩ S) ∩ Φ.source, τ,
    ((hγ.continuous.comp_continuousOn hτs.continuousOn).isOpen_inter_preimage hS1
      (Φ.open_source.inter hSo)).inter Φ.open_source,
    ⟨⟨hxU, by show γ (τ x) ∈ Φ.source ∩ S; rw [hτx]; exact ⟨hΦx, hxS⟩⟩, hΦx⟩,
    hτs.mono fun y hy => hy.1.1, hτx, fun y hy hyc => ?_, ?_⟩
  · refine Φ.toPartialEquiv.injOn hy.1.2.1 hy.2 ?_
    refine ((hΦ hy.1.2.1).symm.trans ?_).trans (hΦ hy.2)
    refine Prod.ext ?_ ((hγc _).trans hyc.symm)
    show β (τ y) = G y
    rw [hΨ (show τ y ∈ Ψ.source from Ψ.symm.map_source hy.1.1.2)]
    exact Ψ.right_inv hy.1.1.2
  · filter_upwards [Ψ.open_source.mem_nhds hΨt] with t ht
    show Ψ.symm (β t) = t
    rw [hΨ ht]
    exact Ψ.left_inv ht

/-- The circles of a regular interior level, parametrised positively. -/
theorem exists_levelCircles [T2Space M] [SigmaCompactSpace M] (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I M) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hc : IsCompact (f ⁻¹' {c})) (hint : ∀ x, f x = c → I.IsInteriorPoint x)
    (hreg : ∀ x, f x = c → ¬IsCriticalPoint I f x) :
    ∃ (n : ℕ) (j : Fin n → Circle → M),
      (∀ i, ContMDiff (𝓡 1) I ∞ (j i)) ∧
      Injective (fun p : Fin n × Circle => j p.1 p.2) ∧ (∀ i z, f (j i z) = c) ∧
      (∀ x, f x = c → ∃ i z, j i z = x) ∧
      ∀ i s u, 0 < differential I 𝓘(ℝ, ℝ) f (j i (Circle.exp s)) u →
        PreservesOrientation (planeMap (differential 𝓘(ℝ, ℝ) I
            (fun t => j i (Circle.exp t)) s 1) u).toLinearMap
          (prodOrientation realOrientation realOrientation)
          (o.orient (j i (Circle.exp s))) := by
  set K := f ⁻¹' {c}
  have hK : IsClosed K := isClosed_singleton.preimage hf.continuous
  obtain ⟨v, hv, hvf, hvpos⟩ := exists_levelField f hE o hf hK hint
  let vE : M → E := fun x => v x
  have hv1 : ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  have hinv : ∀ (γ : ℝ → M) (t₀ ε : ℝ), γ t₀ ∈ K →
      IsMIntegralCurveOn γ v (Ioo (t₀ - ε) (t₀ + ε)) →
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), γ t ∈ K := by
    intro γ t₀ ε h₀ hγ t ht
    have hd : ∀ u ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt (f ∘ γ) 0 u := fun u hu => by
      have h := ((hf.mdifferentiable (by simp)) (γ u)).hasMFDerivAt.comp u
        ((hγ u hu).hasMFDerivAt (isOpen_Ioo.mem_nhds hu))
      have h1 : HasFDerivAt (f ∘ γ) ((differential I 𝓘(ℝ, ℝ) f (γ u)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (vE (γ u)))) u := hasMFDerivAt_iff_hasFDerivAt.1 h
      have h2 := h1.hasDerivAt
      refine h2.congr_deriv ?_
      show differential I 𝓘(ℝ, ℝ) f (γ u) ((1 : ℝ) • vE (γ u)) = 0
      rw [one_smul]
      exact hvf (γ u)
    have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    show f (γ t) = c
    refine Eq.trans ?_ h₀
    exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hd u hu).deriv)
      ht ht₀
  choose! γ hγ0 hγ hγK using fun x (hx : x ∈ K) => exists_isMIntegralCurve_of_isCompact hv1
    hc hint hinv hx
  have hsm : ∀ x ∈ K, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ x) := fun x hx => (hγ x hx).contMDiff hv
  have hne : ∀ x ∈ K, ∃ u : E, 0 < differential I 𝓘(ℝ, ℝ) f x u := fun x hx => by
    have h0 : (differential I 𝓘(ℝ, ℝ) f x).toLinearMap ≠ 0 := fun h =>
      hreg x hx ⟨hf.mdifferentiable (by simp) x, ContinuousLinearMap.coe_injective h⟩
    obtain ⟨u, hu⟩ := LinearMap.surjective_iff_ne_zero.2 h0 1
    exact ⟨u, by rw [show differential I 𝓘(ℝ, ℝ) f x u = 1 from hu]; exact one_pos⟩
  have hdγ : ∀ x ∈ K, ∀ t, differential 𝓘(ℝ, ℝ) I (γ x) t 1 =
      vE (γ x t) := fun x hx t =>
    (DFunLike.congr_fun (hγ x hx t).mfderiv 1).trans (one_smul ℝ _)
  have hvel : ∀ x ∈ K, ∀ t, differential 𝓘(ℝ, ℝ) I (γ x) t 1 ≠ 0 := by
    intro x hx t h0
    rw [hdγ x hx] at h0
    obtain ⟨u, hu⟩ := hne _ (hγK x hx t)
    obtain ⟨α, -, hαalt, hα⟩ := exists_areaForm hE
      (o.orient (γ x t))
    have : 0 < α (vE (γ x t)) u := (hα _ u).1 (hvpos _ (hγK x hx t) u hu)
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  have hshift : ∀ x ∈ K, ∀ t s, γ (γ x t) s = γ x (s + t) := fun x hx t => congr_fun <|
    isMIntegralCurve_eq_of_contMDiff (t₀ := 0) (fun s => hint _ (hγK _ (hγK x hx t) s)) hv1
      (hγ _ (hγK x hx t)) ((hγ x hx).comp_add t) (by simp [hγ0 _ (hγK x hx t)])
  have hmem : ∀ x ∈ K, ∀ y ∈ K, (range (γ x) ∩ range (γ y)).Nonempty →
      range (γ x) = range (γ y) := by
    have hsame : ∀ x ∈ K, ∀ t, range (γ (γ x t)) = range (γ x) := fun x hx t => by
      rw [show γ (γ x t) = γ x ∘ fun s => s + t from funext (hshift x hx t)]
      exact (Homeomorph.addRight t).surjective.range_comp (γ x)
    rintro x hx y hy ⟨_, ⟨t, rfl⟩, ⟨s, hs⟩⟩
    rw [← hsame x hx t, ← hs, hsame y hy s]
  have hloc : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ K ⊆ range (γ x) := fun x hx => by
    obtain ⟨U, τ, hU, hxU, -, -, hτ, -⟩ := exists_local_parameter hE hf (hsm x hx) (t₀ := 0)
      (hγK x hx) (hint _ (hγK x hx 0)) (hreg _ (hγK x hx 0)) (hvel x hx 0)
    rw [hγ0 x hx] at hxU
    exact ⟨U, hU, hxU, fun y hy => ⟨τ y, hτ y hy.1 hy.2⟩⟩
  choose! U hUo hxU hUK using hloc
  obtain ⟨s, hsK, hs⟩ := hc.elim_nhds_subcover U
    fun x hx => (hUo x hx).mem_nhds (hxU x hx)
  classical
  set R := s.image fun x => range (γ x)
  have hRclosed : ∀ x ∈ K, IsClosed (range (γ x)) := by
    intro x hx
    refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    by_cases hyK : y ∈ K
    · refine mem_of_superset ((hUo y hyK).mem_nhds (hxU y hyK)) fun z hz hzr => hy ?_
      have hzK : z ∈ K := by obtain ⟨t, rfl⟩ := hzr; exact hγK x hx t
      rw [hmem x hx y hyK ⟨z, hzr, hUK y hyK ⟨hz, hzK⟩⟩]
      exact ⟨0, hγ0 y hyK⟩
    · refine mem_of_superset (hK.isOpen_compl.mem_nhds hyK) fun z hz hzr => hz ?_
      obtain ⟨t, rfl⟩ := hzr
      exact hγK x hx t
  have hperiod : ∀ x ∈ K, ∃ T > (0 : ℝ), ∀ a b, γ x a = γ x b ↔ ∃ m : ℤ, a = b + m * T := by
    intro x hx
    set g := γ x
    have hpar : ∀ t, ∃ U τ, IsOpen U ∧ g t ∈ U ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ τ U ∧ τ (g t) = t ∧
        (∀ y ∈ U, f y = c → g (τ y) = y) ∧ ∀ᶠ s in 𝓝 t, τ (g s) = s := fun t =>
      exists_local_parameter hE hf (hsm x hx) (hγK x hx) (hint _ (hγK x hx t))
        (hreg _ (hγK x hx t)) (hvel x hx t)
    have hperiodic : ∀ a b, g a = g b → Periodic g (a - b) := fun a b hab u => by
      have h1 := hshift x hx a (u - b)
      have h2 := hshift x hx b (u - b)
      rw [show γ x a = γ x b from hab, h2] at h1
      rw [sub_add_cancel] at h1
      rw [show u + (a - b) = u - b + a by ring]
      exact h1.symm
    let Gp : AddSubgroup ℝ :=
      { carrier := {T | Periodic g T}
        add_mem' := fun ha hb => ha.add_period hb
        zero_mem' := fun t => by rw [add_zero]
        neg_mem' := fun ha => ha.neg }
    have hnd : ¬Dense (Gp : Set ℝ) := fun hd => by
      obtain ⟨U, τ, -, -, -, hτ0, -, hτ⟩ := hpar 0
      obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 hτ
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo 0 h0O
      obtain ⟨T, hT1, hT2⟩ := hd.inter_open_nonempty (Ioo 0 ε) isOpen_Ioo (nonempty_Ioo.2 hε)
      have := hO T (hεO (by simp [abs_of_pos hT1.1, hT1.2]))
      rw [show g T = g 0 by simpa using hT2 0, hτ0] at this
      exact hT1.1.ne this
    obtain ⟨a, ha⟩ := (AddSubgroup.dense_or_cyclic Gp).resolve_left hnd
    have hGa : ∀ t, Periodic g t ↔ ∃ m : ℤ, t = m * a := fun t => by
      show t ∈ Gp ↔ _
      rw [ha, AddSubgroup.mem_closure_singleton]
      simp [eq_comm]
    have ha0 : a ≠ 0 := fun h => by
      have hinj : Injective g := fun p q hpq => sub_eq_zero.1 <| by
        obtain ⟨m, hm⟩ := (hGa _).1 (hperiodic p q hpq)
        rw [hm, h, mul_zero]
      have hcont : ContinuousOn (invFun g) (range g) := by
        rintro _ ⟨t, rfl⟩
        obtain ⟨U, τ, hU, htU, hτc, hτt, hτK, -⟩ := hpar t
        refine (((hτc _ htU).contMDiffAt (hU.mem_nhds htU)).continuousAt.continuousWithinAt
          ).congr_of_eventuallyEq ?_ ((leftInverse_invFun hinj t).trans hτt.symm)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU), self_mem_nhdsWithin]
          with z hz hzr
        obtain ⟨r, rfl⟩ := hzr
        rw [leftInverse_invFun hinj r]
        exact (hinj (hτK _ hz (hγK x hx r))).symm
      have huniv : invFun g '' range g = univ :=
        eq_univ_of_forall fun t => ⟨g t, mem_range_self t, leftInverse_invFun hinj t⟩
      exact noncompact_univ ℝ
        (huniv ▸ ((hc.of_isClosed_subset (hRclosed x hx)
            (range_subset_iff.2 (hγK x hx))).image_of_continuousOn hcont))
    obtain ⟨T, hT, hGT⟩ : ∃ T > (0 : ℝ), ∀ t, Periodic g t ↔ ∃ m : ℤ, t = m * T := by
      rcases ha0.lt_or_gt with h | h
      · refine ⟨-a, neg_pos.2 h, fun t => (hGa t).trans ⟨?_, ?_⟩⟩ <;>
          exact fun ⟨m, hm⟩ => ⟨-m, by push_cast; rw [hm]; ring⟩
      · exact ⟨a, h, hGa⟩
    refine ⟨T, hT, fun p q => ⟨fun hpq => ?_, ?_⟩⟩
    · obtain ⟨m, hm⟩ := (hGT _).1 (hperiodic p q hpq)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, rfl⟩
      exact ((hGT _).2 ⟨m, rfl⟩) q
  choose! T hT hTiff using hperiod
  let e := R.equivFin.symm
  choose x hx hxR using fun i => Finset.mem_image.1 (e i).2
  have hxK : ∀ i, x i ∈ K := fun i => hsK _ (hx i)
  set k := fun i => T (x i) / (2 * Real.pi)
  have hk : ∀ i, 0 < k i := fun i => div_pos (hT _ (hxK i)) (by positivity)
  let j : Fin R.card → Circle → M := fun i z => γ (x i) (k i * Complex.arg z)
  have hjexp : ∀ i t, j i (Circle.exp t) = γ (x i) (k i * t) := fun i t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    refine (hTiff _ (hxK i) _ _).2 ⟨m, ?_⟩
    rw [hm, mul_add]
    simp only [k]
    field_simp
  have hexpl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp :=
    isLocalDiffeomorph_of_bijective_mfderiv contMDiff_circleExp fun t =>
      (isOrientationPreserving_circleExp t).bijective
  have hmul : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => k i * t := fun i =>
    (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨R.card, j, fun i z => ?_, fun p q h => ?_, fun i z => hγK _ (hxK i) _, fun y hy => ?_,
    fun i t u hu => ?_⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine (hexpl t).contMDiffAt_comp_iff_o.1 ?_
    rw [show j i ∘ Circle.exp = fun t => γ (x i) (k i * t) from funext (hjexp i)]
    exact ((hsm _ (hxK i)).comp (hmul i)) t
  · obtain ⟨i, z⟩ := p
    obtain ⟨i', z'⟩ := q
    have h' : j i z = j i' z' := h
    obtain rfl : i = i' := e.injective <| Subtype.ext <| by
      rw [← hxR i, ← hxR i']
      exact hmem _ (hxK i) _ (hxK i') ⟨j i z, ⟨_, rfl⟩, h' ▸ ⟨_, rfl⟩⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    obtain ⟨b, rfl⟩ := Circle.exp_surjective z'
    rw [hjexp, hjexp] at h'
    obtain ⟨m, hm⟩ := (hTiff _ (hxK i) _ _).1 h'
    refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨m, mul_left_cancel₀ (hk i).ne' ?_⟩)
    rw [hm, mul_add]
    simp only [k]
    field_simp
  · obtain ⟨x', hx's, hyx'⟩ : ∃ x' ∈ s, y ∈ U x' := by simpa using hs hy
    obtain ⟨t, ht⟩ := hUK x' (hsK _ hx's) ⟨hyx', hy⟩
    set i := e.symm ⟨range (γ x'), Finset.mem_image_of_mem _ hx's⟩
    have hi : range (γ (x i)) = range (γ x') := by
      rw [hxR i]
      simp [i]
    obtain ⟨r, hr⟩ : y ∈ range (γ (x i)) := by rw [hi]; exact ⟨t, ht⟩
    exact ⟨i, Circle.exp (r / k i), by rw [hjexp, mul_div_cancel₀ _ (hk i).ne', hr]⟩
  · have hd : differential 𝓘(ℝ, ℝ) I (fun t => j i (Circle.exp t)) t 1 =
        k i • vE (γ (x i) (k i * t)) := by
      rw [show (fun t => j i (Circle.exp t)) = γ (x i) ∘ fun t => k i * t from funext (hjexp i),
        differential_comp ((hsm _ (hxK i)).mdifferentiable (by simp) _)
          ((hmul i).mdifferentiable (by simp) t)]
      have h1 : differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => k i * t) t 1 = k i := by
        have hd : HasDerivAt (fun t : ℝ => k i * t) (k i * 1) t := (hasDerivAt_id t).const_mul (k i)
        show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => k i * t) t 1 = _
        rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
        exact ((one_smul ℝ (k i * 1)).trans (mul_one _) : (1 : ℝ) • (k i * 1) = k i)
      show differential 𝓘(ℝ, ℝ) I (γ (x i)) (k i * t)
        (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => k i * t) t 1) = _
      rw [h1]
      have hlin := (differential 𝓘(ℝ, ℝ) I (γ (x i)) (k i * t)).map_smul (k i)
        (1 : ℝ)
      rw [smul_eq_mul, mul_one, hdγ _ (hxK i)] at hlin
      exact hlin
    obtain ⟨α, -, -, hα⟩ := exists_areaForm hE
      (o.orient (j i (Circle.exp t)))
    rw [hd, hα, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine mul_pos (hk i) ((hα _ u).1 ?_)
    rw [hjexp] at hu ⊢
    exact hvpos _ (hγK _ (hxK i) _) u hu

end Canon.TQFT
