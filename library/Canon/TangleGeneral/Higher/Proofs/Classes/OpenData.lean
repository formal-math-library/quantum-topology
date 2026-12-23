import Canon.TangleGeneral.FramedFunctions.Proofs.Reading

/-!
# Open conditions on critical data in every continuous family

In a fibrewise submanifold over any space of parameters, with frames and labels varying
continuously, the points at which every frame chart has allowed critical data form an open set
when the condition on data is open.  The frames need not be tangent: where they are not, there
are no charts, and this happens on an open set.

## Main results

* `TangleGeneral.FramedFunctions.hasDataAt_of_isFrameChart`: one chart decides the data.
* `TangleGeneral.FramedFunctions.isOpen_setOf_hasDataAt`: in the coordinates of the frames.
* `TangleGeneral.FramedFunctions.isOpen_setOf_hasDataAt_prependTimes`: for sets whose first
  times are read as coordinates.
-/

open Set Filter Canon Canon.Bordism CobordismGeneral
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.FramedFunctions

variable {n N : ℕ} {L : Type} [TopologicalSpace L] {P : Type*} [TopologicalSpace P]
  {Q : CriticalData (n + 1) L → Prop}

/-- A frame chart at a point of a graph has the graph's derivatives of the frame as frame, and
factors through the graph. -/
private theorem eq_of_isFrameChart_graph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × P)}
    {π : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] E} {O : Set (E × P)}
    {W : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × P)}
    {sec : E × P → (Fin N → ℝ) × (Fin (n + 1) → ℝ)} (hsec : IsSmoothAlongFibres sec O)
    (hW : IsOpen W) (huniq : ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ sec (π q.1, q.2) = q.1)
    {e : (Fin N → ℝ) × (Fin (n + 1) → ℝ)} {s : P} (hW' : (e, s) ∈ W) (hS' : (e, s) ∈ S)
    {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (inclLinear (n + 1) N '' {y | (y, s) ∈ S}) (inclLinear (n + 1) N e) v c) :
    (fun i ↦ inclLinear (n + 1) N (fibreDeriv sec (π e, s) (π (projLinear (n + 1) N (v i))))) = v ∧
      ∀ᶠ ξ in 𝓝 0,
        c ξ = inclLinear (n + 1) N (sec (π (projLinear (n + 1) N (c ξ)), s)) := by
  have hy : (π e, s) ∈ O ∧ sec (π e, s) = e := huniq _ hW' hS'
  have he : ∀ᶠ ξ in 𝓝 0,
      c ξ = inclLinear (n + 1) N (sec (π (projLinear (n + 1) N (c ξ)), s)) := by
    have hW' : ∀ᶠ ξ in 𝓝 0, (projLinear (n + 1) N (c ξ), s) ∈ W := by
      refine ((((projLinear (n + 1) N).continuous.continuousAt.comp hc.continuousAt).prodMk
        continuousAt_const).eventually (hW.mem_nhds ?_))
      show (projLinear (n + 1) N (c 0), s) ∈ W
      rw [hc.apply_zero, projLinear_inclLinear]
      exact hW'
    filter_upwards [hc.eventually_mem, hW'] with ξ hξ hξW
    obtain ⟨e, he, hce⟩ := hξ
    rw [← hce, projLinear_inclLinear] at hξW ⊢
    exact congrArg _ (huniq _ hξW he).2.symm
  refine ⟨funext fun i ↦ ?_, he⟩
  have hψ := π.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) (hc.hasFDerivAt_projLinear N)
  have h₀ : π (projLinear (n + 1) N (c 0)) = (π e, s).1 := by
    rw [hc.apply_zero, projLinear_inclLinear]
  have hd : HasFDerivAt (fun ξ ↦ sec (π (projLinear (n + 1) N (c ξ)), s))
      ((fibreDeriv sec (π e, s)).comp
        (π.comp (frameMap fun i ↦ projLinear (n + 1) N (v i)))) 0 :=
    HasFDerivAt.comp (g := fun e ↦ sec (e, s)) (0 : Fin (n + 1) → ℝ)
      (h₀.symm ▸ hsec.hasFDerivAt hy.1) hψ
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · let l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp (inclLinear (n + 1) N))
    have h := DFunLike.congr_fun
      ((l.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) hd).congr_of_eventuallyEq
        (he.mono fun ξ hξ ↦ congrArg (fun e ↦ e.1 j) hξ)).fderiv (Pi.single i 1)
    rw [hc.fderiv_fst] at h
    simpa [l, frameMap_apply, Pi.single_apply] using h.symm
  · let l := (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp (inclLinear (n + 1) N)
    have h := DFunLike.congr_fun
      ((l.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) hd).congr_of_eventuallyEq
        (he.mono fun ξ hξ ↦ congrArg Prod.snd hξ)).fderiv (Pi.single i 1)
    rw [hc.fderiv_snd] at h
    simpa [l, frameMap_apply, Pi.single_apply] using h.symm

omit [TopologicalSpace L] in
/-- A critical frame chart at a point of a graph has the critical data of the graph, and gives
them. -/
theorem mem_of_isFrameChart_graph {T : Submodule ℝ ((Fin N → ℝ) × (Fin (n + 1) → ℝ))}
    (hT : Module.finrank ℝ T = n + 1)
    {S : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × P)}
    {π : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] T} {O : Set (T × P)}
    {W : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × P)}
    {sec : T × P → (Fin N → ℝ) × (Fin (n + 1) → ℝ)} (hsec : IsSmoothAlongFibres sec O)
    (hW : IsOpen W) (huniq : ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ sec (π q.1, q.2) = q.1)
    {e : (Fin N → ℝ) × (Fin (n + 1) → ℝ)} {s : P} (hW' : (e, s) ∈ W) (hS' : (e, s) ∈ S)
    {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hv : LinearIndependent ℝ v)
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (inclLinear (n + 1) N '' {y | (y, s) ∈ S}) (inclLinear (n + 1) N e) v c)
    (hc₀ : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) (hQ : IsKernelDetermined Q) (a : L) :
    fderiv ℝ (fun ξ ↦ (planeChart sec (π e, s) (fun i ↦ π (projLinear (n + 1) N (v i))) ξ).2
        (Fin.last n)) 0 = 0 ∧
      (Q (criticalData (planeChart sec (π e, s) fun i ↦ π (projLinear (n + 1) N (v i))) a) →
        Q (criticalData c a)) := by
  obtain ⟨hwv, he⟩ := eq_of_isFrameChart_graph hsec hW huniq hW' hS' hc
  have hu' : LinearIndependent ℝ fun i ↦ π (projLinear (n + 1) N (v i)) :=
    LinearIndependent.of_comp
      ((inclLinear (n + 1) N).comp (fibreDeriv sec (π e, s))).toLinearMap (hwv.symm ▸ hv :)
  exact mem_of_planeChart hsec (huniq _ hW' hS').1 (bijective_frameMap_of_finrank hT hu').2
    hc.contDiffAt_snd (ψ := fun ξ ↦ π (projLinear (n + 1) N (c ξ)))
    (π.contDiff.contDiffAt.comp 0 (hc.contDiffAt_projLinear N))
    (by rw [hc.apply_zero, projLinear_inclLinear])
    ((π.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) (hc.hasFDerivAt_projLinear N)).congr_fderiv
      (ContinuousLinearMap.ext fun ξ ↦ by simp [frameMap_apply]))
    (he.mono fun ξ hξ ↦ (congrArg Prod.snd hξ).trans rfl) hc₀ hQ a

omit [TopologicalSpace L] in
/-- **One chart decides**: in a fibrewise submanifold a condition which reads the cubic term only
on the kernel holds for all critical charts with a frame as soon as for one. -/
theorem hasDataAt_of_isFrameChart (hQ : IsKernelDetermined Q)
    {S : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × P)} (hS : IsFibrewiseSubmanifold (n + 1) S)
    (p : S) {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hv : LinearIndependent ℝ v)
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (inclLinear (n + 1) N '' {e | (e, p.1.2) ∈ S})
      (inclLinear (n + 1) N p.1.1) v c)
    (hc₀ : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) {a : L} (h : Q (criticalData c a)) :
    HasDataAt Q (inclLinear (n + 1) N '' {e | (e, p.1.2) ∈ S}) (inclLinear (n + 1) N p.1.1)
      (v, a) := by
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.1.2) ∈ S} p.1.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  obtain ⟨O, W, sec, -, hW, hpW, hsec, -, huniq⟩ :=
    hS.exists_graph p.2 rfl π₀.toContinuousLinearMap fun y ↦ DFunLike.congr_fun hπ₀ y
  have key := fun {Q : CriticalData (n + 1) L → Prop} (hQ : IsKernelDetermined Q) c hc hc₀ ↦
    mem_of_isFrameChart_graph (hS.finrank_span_tangentConeAt p.2) hsec hW huniq (e := p.1.1)
      (s := p.1.2) hpW p.2 hv (c := c) hc hc₀ hQ a
  exact fun c' hc' hc₀' ↦ (key hQ c' hc' hc₀').2
    (by_contra fun hne ↦ (key hQ.not c hc hc₀).2 hne h)

/-- **An open condition on critical data is open in every continuous family**: in a fibrewise
submanifold over any space, with continuous frames of independent vectors and continuous labels. -/
theorem isOpen_setOf_hasDataAt (hQ : IsOpenCondition Q)
    {S : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × P)} (hS : IsFibrewiseSubmanifold (n + 1) S)
    {f : S → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L} (hf : Continuous f)
    (hv : ∀ p, LinearIndependent ℝ (f p).1) :
    IsOpen {p : S | HasDataAt Q (inclLinear (n + 1) N '' {e | (e, p.1.2) ∈ S})
      (inclLinear (n + 1) N p.1.1) (f p)} := by
  refine isOpen_iff_mem_nhds.2 fun p₀ hp₀ ↦ ?_
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p₀.1.2) ∈ S} p₀.1.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ := hS.exists_graph p₀.2 rfl π hπ
  let Y : Set S := Subtype.val ⁻¹' W
  have hY : IsOpen Y := hW.preimage continuous_subtype_val
  let b : Y → T × P := fun q ↦ (π q.1.1.1, q.1.1.2)
  have hb : Continuous b := by fun_prop
  have hbO : ∀ q, b q ∈ O ∧ sec (b q) = q.1.1.1 := fun q ↦ huniq _ q.2 q.1.2
  -- the frame read on the graph, and the frame of the graph
  let u : Y → Fin (n + 1) → T := fun q i ↦ π (projLinear (n + 1) N ((f q.1).1 i))
  have hu : Continuous u := continuous_pi fun i ↦ π.continuous.comp
    ((projLinear (n + 1) N).continuous.comp
      ((continuous_apply i).comp (continuous_fst.comp (hf.comp continuous_subtype_val))))
  let w : Y → Fin (n + 1) → Canon.Bordism.Ambient (n + 1) :=
    fun q i ↦ inclLinear (n + 1) N (fibreDeriv sec (b q) (u q i))
  have hw : Continuous w := continuous_pi fun i ↦ (inclLinear (n + 1) N).continuous.comp
    (((hsec.fibreDeriv hO).continuousOn.comp_continuous hb fun q ↦ (hbO q).1).clm_apply
      ((continuous_apply i).comp hu))
  have hplane : ∀ q, IsFrameChart (inclLinear (n + 1) N '' {e | (e, q.1.1.2) ∈ S})
      (inclLinear (n + 1) N q.1.1.1) (w q) (planeChart sec (b q) (u q)) := fun q ↦ by
    have h := isFrameChart_planeChart (S := inclLinear (n + 1) N '' {e | (e, q.1.1.2) ∈ S})
      (v := w q) hsec hO (hbO q).1 (fun e he ↦ ⟨_, (hval _ he).1, rfl⟩) fun _ ↦ rfl
    rwa [(hbO q).2] at h
  have hfac : ∀ q c, IsFrameChart (inclLinear (n + 1) N '' {e | (e, q.1.1.2) ∈ S})
      (inclLinear (n + 1) N q.1.1.1) (f q.1).1 c → w q = (f q.1).1 :=
    fun q c hc ↦ (eq_of_isFrameChart_graph hsec hW huniq q.2 q.1.2 hc).1
  obtain ⟨hjet, hcrit⟩ := continuous_chartJet_planeChart hsec hO hb hu
    (lab := fun q : Y ↦ (f q.1).2)
    (hf.comp (continuous_subtype_val : Continuous (Subtype.val : Y → S))).snd
    fun q ↦ (hbO q).1
  have hind := fun (q : Y) c hc hc₀ ↦ mem_of_isFrameChart_graph
    (hS.finrank_span_tangentConeAt p₀.2) hsec hW huniq (e := q.1.1.1) (s := q.1.1.2) q.2 q.1.2
    (hv q.1) (c := c) hc hc₀ hQ.isKernelDetermined (f q.1).2
  let y₀ : Y := ⟨p₀, hpW⟩
  have key : ∀ᶠ q : Y in 𝓝 y₀, HasDataAt Q (inclLinear (n + 1) N '' {e | (e, q.1.1.2) ∈ S})
      (inclLinear (n + 1) N q.1.1.1) (f q.1) := by
    by_cases hw₀ : w y₀ = (f p₀).1
    swap
    · filter_upwards [(isOpen_ne_fun hw (continuous_fst.comp
        (hf.comp continuous_subtype_val))).mem_nhds (show y₀ ∈ {q | w q ≠ (f q.1).1} from hw₀)]
        with q hq c hc
      exact absurd (hfac q c hc) hq
    by_cases h₀ : fderiv ℝ (fun ξ ↦ (planeChart sec (b y₀) (u y₀) ξ).2 (Fin.last n)) 0 = 0
    · have hQ₀ := hp₀ _ (hw₀ ▸ hplane y₀) h₀
      rw [criticalData_eq_ofJet (hplane y₀).contDiffAt_snd] at hQ₀
      filter_upwards [(hQ.isOpen.preimage (hjet.subtype_mk fun q ↦
          chartJet_symm (hplane q).contDiffAt_snd _)).mem_nhds (show y₀ ∈ _ from hQ₀)]
        with q hq c hc hc₀
      refine (hind q c hc hc₀).2 ?_
      rw [criticalData_eq_ofJet (hplane q).contDiffAt_snd]
      exact hq
    · filter_upwards [hcrit.continuousAt.eventually_ne h₀] with q hq c hc hc₀
      exact absurd (hind q c hc hc₀).1 hq
  rw [nhds_subtype_eq_comap, eventually_comap] at key
  filter_upwards [key, hY.mem_nhds hpW] with q hq hqY
  exact hq ⟨q, hqY⟩ rfl

variable {e : ℕ}

/-- Reading the first times as coordinates commutes with the inclusion of finitely many
coordinates. -/
theorem prependTimesEquiv_inclLinear (x : (Fin N → ℝ) × (Fin (e + (n + 1)) → ℝ)) :
    prependTimesEquiv e (n + 1) (inclLinear (e + (n + 1)) N x) =
      inclLinear (n + 1) (e + N) (prependCoordsEquiv e (n + 1) N x) := by
  have h := prependTimesHomeomorph_inclPoint (d := e) (r := n + 1)
    (x, (Classical.arbitrary (TopologicalSimplex 0)))
  rw [inclPoint_eq, inclPoint_eq] at h
  exact congrArg Prod.fst h

/-- **Open conditions on critical data are open in every continuous family** of sets whose first
times are read as coordinates. -/
theorem isOpen_setOf_hasDataAt_prependTimes (hQ : IsOpenCondition Q)
    {S : Set (((Fin N → ℝ) × (Fin (e + (n + 1)) → ℝ)) × P)}
    (hS : IsFibrewiseSubmanifold (n + 1) S)
    {f : S → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L} (hf : Continuous f)
    (hv : ∀ p, LinearIndependent ℝ (f p).1) :
    IsOpen {p : S | HasDataAt Q
      (prependTimesEquiv e (n + 1) '' (inclLinear (e + (n + 1)) N '' {x | (x, p.1.2) ∈ S}))
      (prependTimesEquiv e (n + 1) (inclLinear (e + (n + 1)) N p.1.1)) (f p)} := by
  let E := prependCoordsEquiv e (n + 1) N
  let S' := Prod.map E.symm id ⁻¹' S
  let j : S → S' := fun p ↦ ⟨(E p.1.1, p.1.2), by
    show (E.symm (E p.1.1), p.1.2) ∈ S
    rw [E.symm_apply_apply]
    exact p.2⟩
  let i : S' → S := fun q ↦ ⟨(E.symm q.1.1, q.1.2), q.2⟩
  have hji : ∀ p, i (j p) = p := fun p ↦ Subtype.ext (Prod.ext (E.symm_apply_apply _) rfl)
  have h := (isOpen_setOf_hasDataAt hQ (hS.preimage_continuousLinearEquiv E.symm) (f := f ∘ i)
    (hf.comp (((E.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)) fun q ↦ hv _).preimage
    (f := j) (((E.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  convert h using 1
  ext p
  show HasDataAt Q _ _ _ ↔ HasDataAt Q _ _ (f (i (j p)))
  rw [hji, prependTimesEquiv_inclLinear]
  refine iff_of_eq (congrArg (fun A ↦ HasDataAt Q A _ _) ?_)
  rw [image_image]
  simp only [prependTimesEquiv_inclLinear]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨E x, by show (E.symm (E x), p.1.2) ∈ S; rw [E.symm_apply_apply]; exact hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨E.symm x, hx, congrArg _ (E.apply_symm_apply x)⟩

end TangleGeneral.FramedFunctions
