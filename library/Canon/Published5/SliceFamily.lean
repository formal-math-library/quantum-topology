import Canon.Lemmas.TangleGeneral.SmoothGraph
import Canon.Published5.ManifoldFamily

/-!
# The slices of a submanifold over a parameter space
-/

open Filter Function HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace Published5

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {m : ℕ} {N : Set (V × B)}
  {D : Submodule ℝ B} {x₀ : V} {b₀ : B}

/-- **Slices as graphs.** -/
theorem exists_sliceGraph (h : IsSubmersiveOnAt m N (LinearMap.snd ℝ V B) D (x₀, b₀))
    (hN : ∀ z ∈ N, z.2 - b₀ ∈ D) : ∃ (π : V →L[ℝ] V) (g : V × B → V),
      (∀ x, π (π x) = π x) ∧ (∀ z, π (g z) = 0) ∧ ContDiff ℝ ∞ g ∧
      (∀ v, π v = v ↔ (v, 0) ∈ tangentSpace N (x₀, b₀)) ∧
      ∀ᶠ z in 𝓝 (x₀, b₀), z.2 - b₀ ∈ D → (z ∈ N ↔ π z.1 + g (π z.1, z.2) = z.1) := by
  obtain ⟨hx, c, φ, -, hφ, hmaps, honto⟩ := h
  -- the vertical tangent vectors, and projections to them and to the directions
  let T : Submodule ℝ V := (tangentSpace N (x₀, b₀)).comap (LinearMap.inl ℝ V B)
  have hker : tangentSpace N (x₀, b₀) = LinearMap.ker (fderiv ℝ φ (x₀, b₀)).toLinearMap :=
    tangentSpace_eq_ker hφ hx
  have hT : ∀ v, v ∈ T ↔ fderiv ℝ φ (x₀, b₀) (v, 0) = 0 := fun v => by
    change (v, 0) ∈ tangentSpace N (x₀, b₀) ↔ _
    rw [hker]
    rfl
  obtain ⟨q₀, hq₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  obtain ⟨r₀, hr₀⟩ := LinearMap.exists_leftInverse_of_injective D.subtype D.ker_subtype
  let q : V →L[ℝ] T := q₀.toContinuousLinearMap
  let r : B →L[ℝ] D := r₀.toContinuousLinearMap
  have hq : ∀ v : T, q v = v := fun v => DFunLike.congr_fun hq₀ v
  have hr : ∀ v : D, r v = v := fun v => DFunLike.congr_fun hr₀ v
  let p : V × B →L[ℝ] T × D := q.prodMap r
  have hp : Bijective ((fderiv ℝ φ (x₀, b₀)).prod p) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun e he => ?_, fun w => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
      have he2 : e.2 = 0 := by
        have h := congrArg Subtype.val ((hr ⟨e.2, hmaps e h₁⟩).symm.trans h₄)
        simpa using h
      have he' : e = (e.1, 0) := Prod.ext rfl he2
      rw [he'] at h₁ ⊢
      have h := congrArg Subtype.val ((hq ⟨e.1, (hT _).2 h₁⟩).symm.trans h₃)
      exact Prod.ext h rfl
    · obtain ⟨e₁, he₁⟩ := hφ.2.1 w.1
      obtain ⟨e₂, he₂, he₂'⟩ := honto ((w.2.2 - r e₁.2 : D) : B) (Subtype.coe_prop _)
      let u : T := w.2.1 - q (e₁ + e₂).1
      refine ⟨e₁ + e₂ + ((u : V), 0), ?_⟩
      have h₂ : r e₂.2 = w.2.2 - r e₁.2 := by
        rw [show e₂.2 = _ from he₂', hr]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [map_add, he₁, he₂, (hT u).1 u.2]
      · change q ((e₁ + e₂).1 + u) = w.2.1
        rw [map_add, hq, add_sub_cancel]
      · change r (e₁.2 + e₂.2 + 0) = w.2.2
        rw [add_zero, map_add, h₂, add_sub_cancel]
  obtain ⟨W, U, ψ, hW, hxW, hU, hpU, hψ, -, hsec, huniq⟩ :=
    TangleGeneral.exists_smoothGraph hφ hx p hp
  obtain ⟨F, hF, U', hU', hpU', hU'U, hFψ⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hU hpU
    fun y hy => hψ.contDiffAt (hU.mem_nhds hy)
  let π : V →L[ℝ] V := T.subtypeL.comp q
  have hπ : ∀ x, q (π x) = q x := fun x => hq (q x)
  refine ⟨π, fun z => (F (p z)).1 - π (F (p z)).1, fun x => congrArg Subtype.val (hπ x),
    fun z => ?_, ?_, fun v => ⟨fun hv => ?_, fun hv => congrArg Subtype.val (hq ⟨v, hv⟩)⟩, ?_⟩
  · rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (hπ _).symm
  · have h1 : ContDiff ℝ ∞ fun z => (F (p z)).1 := contDiff_fst.comp (hF.comp p.contDiff)
    exact h1.sub (π.contDiff.comp h1)
  · rw [← hv]
    exact (q v).2
  · filter_upwards [hW.mem_nhds hxW, p.continuous.continuousAt.preimage_mem_nhds
      (hU'.mem_nhds hpU')] with z hzW hzU' hzD
    have hpz : p (π z.1, z.2) = p z := Prod.ext (hπ z.1) rfl
    simp only [hpz, hFψ _ hzU']
    constructor
    · intro hz
      rw [(huniq z ⟨hz, hzW⟩).2, add_sub_cancel]
    · intro hz
      obtain ⟨⟨heN, -⟩, hpe⟩ := hsec _ (hU'U hzU')
      have h1 : π (ψ (p z)).1 = π z.1 := congrArg Subtype.val (congrArg Prod.fst hpe)
      have h2 : (ψ (p z)).2 - z.2 ∈ D := by
        simpa using D.sub_mem (hN _ heN) hzD
      have h3 : (ψ (p z)).2 = z.2 := by
        have h4 : r ((ψ (p z)).2 - z.2) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Prod.snd hpe
        exact sub_eq_zero.1 (congrArg Subtype.val ((hr ⟨_, h2⟩).symm.trans h4))
      rw [h1, add_sub_cancel] at hz
      exact (Prod.ext hz h3 : ψ (p z) = z) ▸ heN

/-- The slices of a submanifold over a parameter space form a continuous family. -/
theorem isGraphFamilyAt_slice {P : Type*} [TopologicalSpace P] {b : P → B} {p₀ : P}
    (hb : ContinuousAt b p₀) (h : IsSubmersiveOnAt m N (LinearMap.snd ℝ V B) D (x₀, b p₀))
    (hN : ∀ z ∈ N, z.2 - b p₀ ∈ D) (hD : ∀ p, b p - b p₀ ∈ D) :
    IsGraphFamilyAt (fun p => {x | (x, b p) ∈ N}) p₀ x₀ := by
  obtain ⟨π, g, hπ, hπg, hg, -, hev⟩ := exists_sliceGraph h hN
  refine ⟨π, fun p x => g (x, b p), hπ, fun p x => hπg _, ?_, ?_⟩
  · have hb' : ContinuousAt (fun p => ((0 : V), b p)) p₀ := continuousAt_const.prodMk hb
    simpa using (IsSmoothFamilyAt.const hg p₀).comp
      ((IsSmoothFamilyAt.const (ContinuousLinearMap.inl ℝ V B).contDiff p₀).add
        (IsSmoothFamilyAt.of_continuousAt hb'))
  · have h1 : Tendsto (fun q : P × V => (q.2, b q.1)) (𝓝 (p₀, x₀)) (𝓝 (x₀, b p₀)) :=
      continuous_snd.continuousAt.prodMk (ContinuousAt.comp (f := Prod.fst) (x := (p₀, x₀)) hb
        continuousAt_fst)
    exact (h1.eventually hev).mono fun q hq => hq (hD q.1)

/-- A slice is a submanifold, and its tangent space consists of the vertical tangent vectors. -/
theorem exists_isLocalEquation_slice
    (h : IsSubmersiveOnAt m N (LinearMap.snd ℝ V B) D (x₀, b₀)) (hN : ∀ z ∈ N, z.2 - b₀ ∈ D) :
    tangentSpace {x | (x, b₀) ∈ N} x₀ = (tangentSpace N (x₀, b₀)).comap (LinearMap.inl ℝ V B) ∧
      ∃ (c : ℕ) (F : V → Fin c → ℝ), IsLocalEquation {x | (x, b₀) ∈ N} x₀ F ∧
        c + Module.finrank ℝ (tangentSpace {x | (x, b₀) ∈ N} x₀) = Module.finrank ℝ V := by
  have hx : x₀ ∈ {x | (x, b₀) ∈ N} := h.1
  obtain ⟨π, g, hπ, hπg, hg, hT, hev⟩ := exists_sliceGraph h hN
  let L : Submodule ℝ V := LinearMap.ker π.toLinearMap
  let P : V →L[ℝ] L := (ContinuousLinearMap.id ℝ V - π).codRestrict L fun x => by simp [L, hπ]
  have hP : ∀ v, (P v : V) = v - π v := fun v => rfl
  let f : V → L := fun x => P (x - g (π x, b₀))
  have hG : ContDiff ℝ ∞ fun x => g (x, b₀) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hf : ContDiff ℝ ∞ f := P.contDiff.comp (contDiff_id.sub (hG.comp π.contDiff))
  have hd : fderiv ℝ f x₀ =
      P.comp (ContinuousLinearMap.id ℝ V - (fderiv ℝ (fun x => g (x, b₀)) (π x₀)).comp π) :=
    (P.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub
      ((hG.differentiable (by simp) _).hasFDerivAt.comp x₀ π.hasFDerivAt))).fderiv
  have hinv : (fderiv ℝ f x₀).comp L.subtypeL = ContinuousLinearMap.id ℝ L := by
    ext v
    have hv : π v = 0 := v.2
    simp [hd, hP, hv]
  have hf0 : ∀ x, f x = 0 ↔ π x + g (π x, b₀) = x := fun x => by
    rw [← Subtype.coe_inj, hP, map_sub, hπg, sub_zero, Submodule.coe_zero, sub_right_comm,
      sub_eq_zero, sub_eq_iff_eq_add', eq_comm]
  have h1 : Tendsto (fun x : V => (x, b₀)) (𝓝 x₀) (𝓝 (x₀, b₀)) :=
    continuousAt_id.prodMk continuousAt_const
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (h1.eventually hev)
  have hsub : IsLocalDefiningSubmersion {x | (x, b₀) ∈ N} x₀ f :=
    ⟨U, hUo, hxU, hf.contDiffOn, Set.ext fun x => and_congr_left fun hx =>
      (hU x hx (by simp)).trans (hf0 x).symm, L.subtypeL, hinv⟩
  have hker := tangentSpace_eq_ker_of_isLocalDefiningSubmersion hsub hx
  -- the dimensions
  have hrank : Module.finrank ℝ L + Module.finrank ℝ (tangentSpace {x | (x, b₀) ∈ N} x₀) =
      Module.finrank ℝ V := by
    have h2 : LinearMap.range (fderiv ℝ f x₀).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 fun w => ⟨w, DFunLike.congr_fun hinv w⟩
    rw [hker, ← LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f x₀).toLinearMap, h2,
      finrank_top]
  refine ⟨Submodule.eq_of_le_of_finrank_eq (fun v hv => ?_) ?_, ?_⟩
  · obtain ⟨ε, hε, γ, -, hγ, h0, hγ'⟩ := hsub.exists_smooth_curve hx
      (by rw [hker] at hv; exact hv)
    exact mem_tangentSpace_of_hasDerivAt (hγ'.prodMk (hasDerivAt_const 0 b₀)) (by rw [h0])
      (eventually_of_mem (Ioo_mem_nhds (by linarith) hε) hγ)
  · have h3 : (tangentSpace N (x₀, b₀)).comap (LinearMap.inl ℝ V B) =
        LinearMap.range π.toLinearMap := by
      ext v
      exact ⟨fun hv => ⟨v, (hT v).2 hv⟩, fun ⟨w, hw⟩ => (hT v).1 (by rw [← hw]; exact hπ w)⟩
    have h4 := LinearMap.finrank_range_add_finrank_ker π.toLinearMap
    rw [h3]
    change _ + Module.finrank ℝ L = _ at h4
    omega
  · obtain ⟨c, F, hF, hFker⟩ := hsub.exists_isLocalEquation
    refine ⟨c, F, hF, ?_⟩
    rw [tangentSpace_eq_ker hF hx]
    have := hF.finrank_ker_add
    omega

end Published5
