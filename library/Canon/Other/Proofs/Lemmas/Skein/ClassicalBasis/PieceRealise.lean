import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceMerge
import Mathlib.Topology.Order.IntermediateValue

/-!
# The diagrams of systems of pieces

A finite system of pieces becomes a curve diagram: mated pieces are joined until every piece is
either an arc between marked points or is continued by itself, and a piece of the second kind is
read periodically after its parameter is changed near one end. A family of systems becomes a
family of diagrams, since the changes of parameter do not depend on the time.

## Main results

* `Canon.MarkedSurface.PieceFamily.IsSystem.exists_loop`: the loop of a piece continued by itself;
* `Canon.MarkedSurface.PieceFamily.IsSystem.exists_diagram`: the family of diagrams of a family;
* `Canon.MarkedSurface.PieceData.IsSystem.exists_diagram`: the diagram of a system.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The velocity of a closed curve read from a path through a change of parameter. -/
lemma curveVelocityWithin_reparam_loop {c c' : ℝ → S.carrier} {φ : ℝ → ℝ} {t d : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (φ t)) (hφ : HasDerivAt φ d t)
    (hs : φ t ∈ Icc (0 : ℝ) 1) (he : c' =ᶠ[𝓝 t] c ∘ φ) :
    curveVelocityWithin S false c' t = d • curveVelocityWithin S true c (φ t) := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t (ContinuousLinearMap.toSpanSingleton ℝ d) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hφ.hasFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c' t
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c (φ t)).comp (ContinuousLinearMap.toSpanSingleton ℝ d)) :=
    (hc.hasMFDerivAt.comp t hd).congr_of_eventuallyEq he
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c' univ t (1 : ℝ) =
    d • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) (φ t) (1 : ℝ)
  rw [mfderivWithin_univ, h2.mfderiv,
    mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc zero_lt_one _ hs).uniqueMDiffWithinAt hc]
  show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c (φ t) ((1 : ℝ) • d) = _
  rw [one_smul]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c (φ t))
    (smul_eq_mul d (1 : ℝ) ▸ (mul_one d).symm)).trans (map_smul _ d (1 : ℝ))

namespace PieceData

variable {ι : Type} {P : PieceData S ι}

/-- Pieces whose mated ends are their own, read through changes of parameter that make the
continued ones periodic, are the curves of a diagram. -/
lemma IsSystem.exists_of_reading (hP : P.IsSystem) {n : ℕ} (q : ι ≃ Fin n)
    (hself : ∀ e e', P.mate e = some e' → e' = (e.1, !e.2)) {L : Fin n → ℝ → ℝ}
    {A : Fin n → Bool}
    (hper : ∀ i, A i = false → Function.Periodic (L i) 1)
    (hc : ∀ i, ∀ t ∈ paramDomain (A i), L i t ∈ Icc (0 : ℝ) 1 ∧
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun x => P.path (q.symm i) (L i x))
        (paramDomain (A i)) t ∧
      ∃ r : ℝ, r ≠ 0 ∧ curveVelocityWithin S (A i) (fun x => P.path (q.symm i) (L i x)) t =
        r • P.velocity (q.symm i, L i t))
    (hterm : ∀ i, ∀ t ∈ innerDomain (A i), ∀ b, P.mate (q.symm i, b) = none → L i t ≠ endParam b)
    (hnottop : ∀ i, ∀ t ∈ innerDomain (A i), ∀ b, P.mate (q.symm i, b) ≠ none →
      L i t ≠ endParam true)
    (hinj : ∀ i, ∀ s ∈ innerDomain (A i), ∀ t ∈ innerDomain (A i), L i s = L i t →
      ∃ z : ℤ, t = s + z)
    (hceq : ∀ i, A i = true → L i = id) (harc : ∀ i, A i = true → ∀ b, P.mate (q.symm i, b) = none)
    (hsurj : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ paramDomain (A i),
      P.Same (q.symm i, L i t) (q.symm i, x)) :
    ∃ h : IsTransverseMulticurve S A fun i t => P.path (q.symm i) (L i t),
      (⟨n, A, _, h⟩ : CurveDiagram S).image = P.image ∧
      (⟨n, A, _, h⟩ : CurveDiagram S).crossingPoints = P.doublePoints := by
  let M : Fin n → ℝ → ι × ℝ := fun i t => (q.symm i, L i t)
  have hM : ∀ i, ∀ t ∈ innerDomain (A i),
      (M i t).2 ∈ Icc (0 : ℝ) 1 ∧ P.point (M i t) ∉ S.marked := by
    intro i t ht
    have h1 := (hc i t (innerDomain_subset _ ht)).1
    refine ⟨h1, fun hm => ?_⟩
    obtain ⟨⟨k, b⟩, he, hpl⟩ := (hP.mem_marked_iff _ h1).1 hm
    simp only [endPlace, M, Prod.mk.injEq] at hpl
    obtain ⟨rfl, hb⟩ := hpl
    exact hterm i t ht b he hb.symm
  have hsame : ∀ i j, ∀ s ∈ innerDomain (A i), ∀ t ∈ innerDomain (A j),
      P.Same (M i s) (M j t) → i = j ∧ ∃ z : ℤ, t = s + z := by
    intro i j s hs t ht hS
    rcases hS with e | ⟨⟨k, b⟩, e', hm, hpl, hpl'⟩
    · simp only [M, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
      obtain ⟨rfl, e⟩ := e
      exact ⟨rfl, hinj i s hs t ht e⟩
    · obtain rfl := hself _ _ hm
      simp only [endPlace, M, Prod.mk.injEq] at hpl hpl'
      obtain ⟨rfl, hb⟩ := hpl
      exfalso
      cases b
      · exact hnottop j t ht (!false) (by rw [← hpl'.1, P.mate_symm hm]; simp) hpl'.2.symm
      · exact hnottop i s hs true (by rw [hm]; simp) hb.symm
  have hend : ∀ i, A i = true → ∀ b,
      P.path (q.symm i) (L i (endParam b)) = P.point (endPlace (q.symm i, b)) :=
    fun i hi b => by simp [hceq i hi, point, endPlace]
  have hcarc : ∀ i, A i = true → (fun x => P.path (q.symm i) (L i x)) = P.path (q.symm i) :=
    fun i hi => by simp [hceq i hi]
  have htrans : IsTransverseMulticurve S A fun i t => P.path (q.symm i) (L i t) := by
    refine ⟨fun i hi t => congrArg (P.path (q.symm i)) (hper i hi t), fun i t ht => ?_,
      fun i t ht => ?_, fun i hi b => ⟨?_, fun hb => ?_⟩, fun i t ht => ⟨?_, ?_⟩,
      fun i j s hs t ht e hne => ?_, fun i j k r hr s hs t ht e e' => ?_,
      fun i j hi hj a b e hne r hr hv => ?_⟩
    · exact (hc i t ht).2.1
    · obtain ⟨hm, -, r, hr, hv⟩ := hc i t ht
      rw [hv]
      exact smul_ne_zero hr ((hP.isRegularPath _).velocity_ne_zero _ hm)
    · beta_reduce
      rw [hend i hi b]
      exact (hP.mem_marked_iff _ (endParam_mem_Icc b)).2 ⟨_, harc i hi b, rfl⟩
    · beta_reduce at hb ⊢
      rw [hcarc i hi]
      exact hP.endVelocity_ne _ (harc i hi b) (by rwa [← hend i hi b])
    · exact hP.isInteriorPoint (M i t) (hM i t ht).1 (hM i t ht).2
    · exact (hM i t ht).2
    · obtain ⟨r, hr, hv⟩ := (hc i s (innerDomain_subset _ hs)).2.2
      obtain ⟨r', hr', hv'⟩ := (hc j t (innerDomain_subset _ ht)).2.2
      have h := hP.independent (M i s) (M j t) (hM i s hs).1 (hM j t ht).1 e (hM i s hs).2
        fun hS => hne (hsame i j s hs t ht hS)
      rw [LinearIndependent.pair_iff] at h ⊢
      intro x y hxy
      simp only [hv, hv', smul_smul] at hxy
      obtain ⟨h1, h2⟩ := h _ _ hxy
      exact ⟨(mul_eq_zero.1 h1).resolve_right hr, (mul_eq_zero.1 h2).resolve_right hr'⟩
    · exact (hP.noTriple (M i r) (M j s) (M k t) (hM i r hr).1 (hM j s hs).1 (hM k t ht).1 e e'
        (hM i r hr).2).imp (hsame i j r hr s hs)
        (Or.imp (hsame j k s hs t ht) (hsame i k r hr t ht))
    · simp only [hcarc i hi, hcarc j hj] at hv e
      rw [hend i hi a, hend j hj b] at e
      exact hP.end_direction (q.symm i, a) (q.symm j, b) (harc i hi a) (harc j hj b)
        (fun h => hne (by simpa using h)) e r hr hv
  refine ⟨htrans, ?_, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro x hx
      simp only [CurveDiagram.image, CurveDiagram.component, mem_iUnion] at hx
      obtain ⟨i, t, ht, rfl⟩ := hx
      exact mem_iUnion.2 ⟨_, _, (hc i t ht).1, rfl⟩
    · rintro x hx
      obtain ⟨k, y, hy, rfl⟩ := by simpa [PieceData.image] using hx
      obtain ⟨t, ht, hS⟩ := hsurj (q k) y hy
      simp only [Equiv.symm_apply_apply] at hS
      refine mem_iUnion.2 ⟨q k, t, ht, ?_⟩
      show P.path (q.symm (q k)) (L (q k) t) = _
      rw [Equiv.symm_apply_apply]
      exact hP.point_eq hS
  · ext x
    constructor
    · rintro ⟨i, j, s, hs, t, ht, rfl, hjx, hne⟩
      exact ⟨(hM i s hs).2, M i s, M j t, (hM i s hs).1, (hM j t ht).1,
        fun hS => hne (hsame i j s hs t ht hS), rfl, hjx⟩
    · rintro ⟨hx, ⟨k, y⟩, ⟨k', y'⟩, hy, hy', hne, rfl, hbx⟩
      obtain ⟨t, ht, hS⟩ := hsurj (q k) y hy
      obtain ⟨t', ht', hS'⟩ := hsurj (q k') y' hy'
      simp only [Equiv.symm_apply_apply] at hS hS'
      have hi : ∀ {k : ι} {y t : ℝ}, t ∈ paramDomain (A (q k)) →
          P.Same (k, L (q k) t) (k, y) → P.point (k, y) ∉ S.marked →
          P.path (q.symm (q k)) (L (q k) t) = P.point (k, y) ∧ t ∈ innerDomain (A (q k)) := by
        intro k y t ht hS hx
        have h1 : P.path (q.symm (q k)) (L (q k) t) = P.point (k, y) := by
          rw [Equiv.symm_apply_apply]
          exact hP.point_eq hS
        refine ⟨h1, (mem_innerDomain_or_eq_endParam ht).resolve_right ?_⟩
        rintro ⟨ha, b, rfl⟩
        rw [← h1, hend _ ha b] at hx
        exact hx ((hP.mem_marked_iff _ (endParam_mem_Icc b)).2
          ⟨_, harc _ ha b, rfl⟩)
      obtain ⟨h1, h2⟩ := hi ht hS hx
      obtain ⟨h1', h2'⟩ := hi ht' hS' (by rw [hbx]; exact hx)
      refine ⟨q k, q k', t, h2, t', h2', h1, h1'.trans hbx, fun hh => hne ?_⟩
      obtain ⟨hkk, z, hz⟩ := hh
      obtain rfl := q.injective hkk
      cases hA : A (q k)
      · have hLt : L (q k) t' = L (q k) t := by
          rw [hz]; simpa using (hper _ hA).int_mul z t
        rw [hLt] at hS'
        exact hS.symm.trans hS'
      · rw [hA] at h2 h2'
        have : z = 0 := by
          have h3 : (z : ℝ) < 1 := by linarith [h2.1, h2'.2]
          have h4 : (-1 : ℝ) < z := by linarith [h2.2, h2'.1]
          have h3' : z < 1 := by exact_mod_cast h3
          have h4' : -1 < z := by exact_mod_cast h4
          omega
        subst this
        simp only [Int.cast_zero, add_zero] at hz
        subst hz
        exact hS.symm.trans hS'

end PieceData

namespace PieceFamily

open PieceData (endPlace endParam_mem_Icc)

variable {ι : Type} {P : PieceFamily S ι}

/-- A piece continued by itself gives a loop of period one at every time: the piece read through
an increasing change of parameter onto `[0, 1)`, the same at all times. -/
theorem IsSystem.exists_loop (hP : P.IsSystem) {k : ι} (h : P.mate (k, false) = some (k, true)) :
    ∃ L : ℝ → ℝ, Function.Periodic L 1 ∧
      (∀ t, L t ∈ Ico (0 : ℝ) 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ s,
        ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
          (fun z : ℝ × ℝ => P.path z.1 k (L z.2)) (s, t) ∧
        curveVelocityWithin S false (fun x => P.path s k (L x)) t =
          r • (P.stage s).velocity (k, L t)) ∧
      (∀ s t, L s = L t → ∃ z : ℤ, t = s + z) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, ∃ t, L t = x := by
  obtain ⟨u, hu, hue, hud, hev⟩ := hP.exists_germ _ _ (P.mate_symm h)
  simp only [endParam, cond_true, cond_false] at hu hue hev
  replace hud : 0 < deriv u 1 := by simpa [endParam, signOf] using hud
  have hshift : Tendsto (fun τ : ℝ => 1 + τ) (𝓝 0) (𝓝 1) := by
    simpa using (continuous_const_add (1 : ℝ)).tendsto 0
  obtain ⟨T, hT, w, hw, hw0, hwT⟩ := exists_increasing_blend
    (g := fun τ => u (1 + τ)) (f := fun τ => 1 + τ)
    ((hshift.eventually hu).mono fun τ hτ => hτ.comp τ (contDiffAt_const.add contDiffAt_id))
    (.of_forall fun τ => contDiffAt_const.add contDiffAt_id)
    (by rw [deriv_comp_const_add, add_zero]; exact hud)
    (by rw [deriv_const_add, deriv_id'']; exact one_pos) (by simp [hue])
  have hw_0 : w 0 = 0 := hw0.self_of_nhds.trans (by simp [hue])
  have hw_T : w T = 1 := by have := hwT.self_of_nhds; simpa using this
  have hwc : ContinuousOn w (Icc 0 T) :=
    fun τ hτ => (hw τ hτ).1.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn w (Icc 0 T) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hwc
    fun τ hτ => (hw τ (interior_subset hτ)).2
  let L : ℝ → ℝ := fun t => w (T * Int.fract t)
  have hmem : ∀ t : ℝ, T * Int.fract t ∈ Ico 0 T := fun t =>
    ⟨mul_nonneg hT.le (Int.fract_nonneg t),
      (mul_lt_iff_lt_one_right hT).2 (Int.fract_lt_one t)⟩
  have hL : ∀ t, L t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨hw_0 ▸ hmono.monotoneOn ⟨le_rfl, hT.le⟩ (Ico_subset_Icc_self (hmem t)) (hmem t).1,
      hw_T ▸ hmono (Ico_subset_Icc_self (hmem t)) ⟨hT.le, le_rfl⟩ (hmem t).2⟩
  -- one smooth expression near each parameter
  have hloc : ∀ s t : ℝ, ∀ᶠ z in 𝓝 (s, t),
      P.path z.1 k (L z.2) = P.path z.1 k (w (T * (z.2 - ⌊t⌋))) := by
    intro s t
    rcases (Int.floor_le t).lt_or_eq with hlt | heq
    · filter_upwards [(continuous_snd.tendsto (s, t)).eventually
        (Ioo_mem_nhds hlt (Int.lt_floor_add_one t))] with z hz
      have : ⌊z.2⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hz.1.le, hz.2⟩
      simp only [L, Int.fract, this]
    · have h0 : Tendsto (fun z : ℝ × ℝ => T * (z.2 - ⌊t⌋)) (𝓝 (s, t)) (𝓝 0) :=
        (by fun_prop : Continuous fun z : ℝ × ℝ => T * (z.2 - ⌊t⌋)).tendsto' _ _ (by simp [heq])
      have h1 : Tendsto (fun z : ℝ × ℝ => (z.1, 1 + T * (z.2 - ⌊t⌋))) (𝓝 (s, t)) (𝓝 (s, 1)) :=
        (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, 1 + T * (z.2 - ⌊t⌋))).tendsto' _ _
          (by simp [heq])
      filter_upwards [h0.eventually hw0, h0.eventually hwT, h1.eventually (hev s),
        (continuous_snd.tendsto (s, t)).eventually
          (Ioo_mem_nhds (show (⌊t⌋ : ℝ) - 1 < t by linarith) (Int.lt_floor_add_one t))]
        with z hx0 hxT hxu hx
      rcases le_or_gt (⌊t⌋ : ℝ) z.2 with hx' | hx'
      · have : ⌊z.2⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hx', hx.2⟩
        simp only [L, Int.fract, this]
      · have : ⌊z.2⌋ = ⌊t⌋ - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
        simp only [L, Int.fract, this, hx0]
        rw [hxu, ← hxT]
        push_cast
        ring_nf
  refine ⟨L, fun t => by simp [L, Int.fract_add_one], fun t => ?_, fun s t e => ?_, ?_⟩
  · have hτ : T * (t - ⌊t⌋) ∈ Icc 0 T := Ico_subset_Icc_self (hmem t)
    refine ⟨hL t, _, mul_ne_zero (hw _ hτ).2.ne' hT.ne', fun s => ?_⟩
    have hk : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun z : ℝ × ℝ => P.path z.1 k z.2) (s, L t) := by
      rcases (hL t).1.lt_or_eq with h0 | h0
      · exact (hP.contMDiffOn k _ ⟨trivial, h0.le, (hL t).2.le⟩).contMDiffAt
          (prod_mem_nhds univ_mem (Icc_mem_nhds h0 (hL t).2))
      · rw [← h0]
        exact (hP.smooth_end _ _ h s).self_of_nhds
    have hin : ContDiffAt ℝ ∞ (fun x => T * (x - ⌊t⌋)) t :=
      contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)
    have hφ : ContDiffAt ℝ ∞ (fun x => w (T * (x - ⌊t⌋))) t := (hw _ hτ).1.comp t hin
    have hφd : HasDerivAt (fun x => w (T * (x - ⌊t⌋))) (deriv w (T * (t - ⌊t⌋)) * T) t :=
      ((hw _ hτ).1.differentiableAt (by simp)).hasDerivAt.comp t
        (by simpa using ((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_mul T)
    refine ⟨(ContMDiffAt.comp (f := fun z : ℝ × ℝ => (z.1, w (T * (z.2 - ⌊t⌋)))) (s, t) hk
      (contMDiffAt_fst.prodMk (ContMDiffAt.comp (f := Prod.snd) (s, t) hφ.contMDiffAt
        contMDiffAt_snd))).congr_of_eventuallyEq
        (hloc s t), ?_⟩
    exact curveVelocityWithin_reparam_loop (c := P.path s k) (φ := fun x => w (T * (x - ⌊t⌋)))
      ((ContMDiffAt.comp (f := fun x : ℝ => (s, x)) (L t) hk
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)) hφd
      ⟨(hL t).1, (hL t).2.le⟩ (((Continuous.prodMk_right s).tendsto t).eventually (hloc s t))
  · have h1 := mul_left_cancel₀ hT.ne'
      (hmono.injOn (Ico_subset_Icc_self (hmem t)) (Ico_subset_Icc_self (hmem s)) e.symm)
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h1
    exact ⟨z, by linarith⟩
  · intro x hx
    obtain ⟨τ, hτ, hwτ⟩ := intermediate_value_Icc hT.le hwc
      (show x ∈ Icc (w 0) (w T) by rw [hw_0, hw_T]; exact Ico_subset_Icc_self hx)
    have hτT : τ < T := hτ.2.lt_of_ne fun e => hx.2.ne (by rw [← hwτ, e, hw_T])
    refine ⟨τ / T, ?_⟩
    have hf : Int.fract (τ / T) = τ / T :=
      Int.fract_eq_self.2 ⟨div_nonneg hτ.1 hT.le, (div_lt_one hT).2 hτT⟩
    simp only [L, hf, mul_div_cancel₀ _ hT.ne', hwτ]

/-- A finite family of systems in which the mated ends of each piece belong to it is a family of
diagrams. -/
theorem IsSystem.exists_diagram_of_self [Finite ι] (hP : P.IsSystem)
    (hself : ∀ e e', P.mate e = some e' → e' = (e.1, !e.2)) :
    ∃ (n : ℕ) (A : Fin n → Bool) (Γ : Fin n → ℝ → ℝ → S.carrier)
      (hΓ : ∀ s, IsTransverseMulticurve S A fun i => Γ i s),
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => Γ i z.1 z.2)
        (univ ×ˢ paramDomain (A i))) ∧
      ∀ s, (⟨n, A, fun i => Γ i s, hΓ s⟩ : CurveDiagram S).image = (P.stage s).image ∧
        (⟨n, A, fun i => Γ i s, hΓ s⟩ : CurveDiagram S).crossingPoints =
          (P.stage s).doublePoints := by
  classical
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin ι
  let A : Fin n → Bool := fun i => (P.mate (q.symm i, false)).isNone
  have harc : ∀ i, A i = true → ∀ b, P.mate (q.symm i, b) = none := by
    intro i hi b
    simp only [A, Option.isNone_iff_eq_none] at hi
    cases b
    · exact hi
    · rcases hm : P.mate (q.symm i, true) with _ | e'
      · rfl
      · have he' := hself _ _ hm
        subst he'
        have := P.mate_symm hm
        rw [Bool.not_true, hi] at this
        simp at this
  have hloop : ∀ i, A i = false → P.mate (q.symm i, false) = some (q.symm i, true) := by
    intro i hi
    rcases hm : P.mate (q.symm i, false) with _ | e'
    · simp [A, hm] at hi
    · simpa using hself _ _ hm
  have hex : ∀ i, ∃ L : ℝ → ℝ,
      (A i = false → Function.Periodic L 1) ∧
      (∀ t ∈ paramDomain (A i), L t ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ s,
        ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
          (fun z : ℝ × ℝ => P.path z.1 (q.symm i) (L z.2)) (univ ×ˢ paramDomain (A i)) (s, t) ∧
        curveVelocityWithin S (A i) (fun x => P.path s (q.symm i) (L x)) t =
          r • (P.stage s).velocity (q.symm i, L t)) ∧
      (∀ t ∈ innerDomain (A i), ∀ b, P.mate (q.symm i, b) = none → L t ≠ endParam b) ∧
      (∀ t ∈ innerDomain (A i), ∀ b, P.mate (q.symm i, b) ≠ none → L t ≠ endParam true) ∧
      (∀ s ∈ innerDomain (A i), ∀ t ∈ innerDomain (A i), L s = L t → ∃ z : ℤ, t = s + z) ∧
      (A i = true → L = id) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ paramDomain (A i),
        ∀ s, (P.stage s).Same (q.symm i, L t) (q.symm i, x) := by
    intro i
    rcases hA : A i
    · obtain ⟨L, hperL, hγ, hinj, hsurj⟩ := hP.exists_loop (hloop i hA)
      refine ⟨L, fun _ => hperL, fun t _ => ⟨Ico_subset_Icc_self (hγ t).1,
        (hγ t).2.imp fun r hr => ⟨hr.1, fun s => ⟨(hr.2 s).1.contMDiffWithinAt, (hr.2 s).2⟩⟩⟩,
        fun t _ b hb => ?_, fun t _ b _ e => (hγ t).1.2.ne e, fun s _ t _ => hinj s t,
        fun hh => (by simp at hh), fun x hx => ?_⟩
      · cases b
        · rw [hloop i hA] at hb; simp at hb
        · rw [P.mate_symm (hloop i hA)] at hb; simp at hb
      · rcases hx.2.lt_or_eq with h1 | h1
        · obtain ⟨t, ht⟩ := hsurj x ⟨hx.1, h1⟩
          exact ⟨t, trivial, fun _ => .inl (by rw [ht])⟩
        · obtain ⟨t, ht⟩ := hsurj 0 ⟨le_rfl, one_pos⟩
          exact ⟨t, trivial, fun _ => .inr ⟨_, _, hloop i hA, by simp [endPlace, endParam, ht],
            by simp [endPlace, endParam, h1]⟩⟩
    · refine ⟨id, fun hh => (by simp at hh), fun t ht => ⟨ht, 1, one_ne_zero, fun s =>
        ⟨hP.contMDiffOn _ (s, t) ⟨trivial, ht⟩, (one_smul ℝ _).symm⟩⟩,
        fun t ht b _ e => ?_, fun t _ b hb => absurd (harc i hA b) hb,
        fun s _ t _ e => ⟨0, by simpa using e.symm⟩, fun _ => rfl,
        fun x hx => ⟨x, hx, fun _ => .inl rfl⟩⟩
      cases b
      · exact ht.1.ne' e
      · exact ht.2.ne e
  choose L hper hc hterm hnottop hinj hceq hsurj using hex
  choose r hr hv using fun i t ht => (hc i t ht).2
  have key := fun s₀ => (hP.isSystem_stage s₀).exists_of_reading q hself hper
    (fun i t ht => ⟨(hc i t ht).1, (hv i t ht s₀).1.comp t
      (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id) fun x hx => ⟨trivial, hx⟩,
      r i t ht, hr i t ht, (hv i t ht s₀).2⟩)
    hterm hnottop hinj hceq harc fun i x hx => (hsurj i x hx).imp fun t ht => ⟨ht.1, ht.2 s₀⟩
  exact ⟨n, A, fun i s t => P.path s (q.symm i) (L i t), fun s => (key s).choose,
    fun i z hz => (hv i z.2 hz.2 z.1).1, fun s => (key s).choose_spec⟩

/-- A finite family of systems of pieces is a family of diagrams with the same points, whose
crossings are the double points. -/
theorem IsSystem.exists_diagram [Finite ι] (hP : P.IsSystem) :
    ∃ (n : ℕ) (A : Fin n → Bool) (Γ : Fin n → ℝ → ℝ → S.carrier)
      (hΓ : ∀ s, IsTransverseMulticurve S A fun i => Γ i s),
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => Γ i z.1 z.2)
        (univ ×ˢ paramDomain (A i))) ∧
      ∀ s, (⟨n, A, fun i => Γ i s, hΓ s⟩ : CurveDiagram S).image = (P.stage s).image ∧
        (⟨n, A, fun i => Γ i s, hΓ s⟩ : CurveDiagram S).crossingPoints =
          (P.stage s).doublePoints := by
  suffices key : ∀ (n : ℕ) (κ : Type) [Finite κ] (Q : PieceFamily S κ), Nat.card κ = n →
      Q.IsSystem → ∃ (n : ℕ) (A : Fin n → Bool) (Γ : Fin n → ℝ → ℝ → S.carrier)
        (hΓ : ∀ s, IsTransverseMulticurve S A fun i => Γ i s),
        (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => Γ i z.1 z.2)
          (univ ×ˢ paramDomain (A i))) ∧
        ∀ s, (⟨n, A, fun i => Γ i s, hΓ s⟩ : CurveDiagram S).image = (Q.stage s).image ∧
          (⟨n, A, fun i => Γ i s, hΓ s⟩ : CurveDiagram S).crossingPoints =
            (Q.stage s).doublePoints from
    key _ ι P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro κ _ Q hn hQ
    by_cases hc : ∀ e e', Q.mate e = some e' → e' = (e.1, !e.2)
    · exact hQ.exists_diagram_of_self hc
    push Not at hc
    obtain ⟨⟨k, b⟩, ⟨l, b'⟩, hm, hne⟩ := hc
    have hkl : k ≠ l := by
      rintro rfl
      rcases eq_or_ne b b' with rfl | hb
      · exact Q.mate_ne _ hm
      · exact hne (Prod.ext rfl (Bool.eq_not.2 hb.symm))
    obtain ⟨R, hR, hid⟩ := hQ.exists_merge hm hkl
    have hlt : Nat.card {j // j ≠ l} < n :=
      hn ▸ Set.ncard_lt_card (s := {j | j ≠ l}) (by simp [Set.eq_univ_iff_forall])
    obtain ⟨m, A, Γ, hΓ, hs, hD⟩ := ih _ hlt {j // j ≠ l} R rfl hR
    exact ⟨m, A, Γ, hΓ, hs, fun s => ⟨(hD s).1.trans (hid s).1, (hD s).2.trans (hid s).2⟩⟩

end PieceFamily

namespace PieceData

variable {ι : Type} {P : PieceData S ι}

/-- A system of pieces that does not move. -/
lemma IsSystem.isSystem_const (hP : P.IsSystem) :
    (⟨fun _ => P.path, P.mate, P.mate_symm, P.mate_ne⟩ : PieceFamily S ι).IsSystem := by
  refine ⟨fun _ => hP, fun k => (hP.isRegularPath k).contMDiffOn.comp contMDiffOn_snd
    fun z hz => hz.2, fun e e' h s₀ => ?_, fun e e' h => ?_⟩
  · filter_upwards [(continuous_snd.tendsto (s₀, endParam e.2)).eventually (hP.smooth_end e e' h)]
      with z hz
    exact hz.comp z contMDiffAt_snd
  · obtain ⟨u, hu, hue, hud, hev⟩ := hP.exists_germ e e' h
    exact ⟨u, hu, hue, hud, fun s₀ => (continuous_snd.tendsto (s₀, endParam e.2)).eventually hev⟩

/-- A finite system of pieces is a curve diagram with the same points, its crossings being the
double points of the system. -/
theorem IsSystem.exists_diagram [Finite ι] (hP : P.IsSystem) :
    ∃ D : CurveDiagram S, D.image = P.image ∧ D.crossingPoints = P.doublePoints := by
  obtain ⟨n, A, Γ, hΓ, -, hD⟩ := hP.isSystem_const.exists_diagram
  exact ⟨_, (hD 0).1, (hD 0).2⟩

end PieceData

end Canon.MarkedSurface
