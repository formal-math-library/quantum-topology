import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes

/-!
# Changes of framing

In a chart the framing of a family of links may be replaced, near a point of the parameters, by
any vector field independent of the velocity and the old framing. A framing may also be multiplied
by a positive function.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Skein

/-- Independence of a pair stays true along the segment to a vector outside its span. -/
lemma linearIndependent_segment {c w v : E} (h : LinearIndependent ℝ ![c, w, v]) (a : ℝ) :
    LinearIndependent ℝ ![c, (1 - a) • w + a • v] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h3 := Fintype.linearIndependent_iff.1 h ![x, y * (1 - a), y * a] (by
    rw [Fin.sum_univ_three, ← hxy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    module)
  have e0 : x = 0 := by simpa using h3 0
  have e1 : y * (1 - a) = 0 := by simpa using h3 1
  have e2 : y * a = 0 := by simpa using h3 2
  exact ⟨e0, by linarith⟩

section Reframe

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (I) in
/-- The framing moved towards `W` in the chart at `x`, by the fraction `χ`. -/
def reframe (x : M) (χ : P → ℝ) (W : P → E) (Φ : P → TangentBundle I M) (p : P) :
    TangentBundle I M :=
  if χ p = 0 then Φ p
  else tangentPoint I x
    ((tangentCoord I x (Φ p)).1, (1 - χ p) • (tangentCoord I x (Φ p)).2 + χ p • W p)

variable {x : M} {χ : P → ℝ} {W : P → E} {Φ : P → TangentBundle I M}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma reframe_of_mem {p : P} (hp : (Φ p).proj ∈ (extChartAt I x).source) :
    reframe I x χ W Φ p = tangentPoint I x
      ((tangentCoord I x (Φ p)).1, (1 - χ p) • (tangentCoord I x (Φ p)).2 + χ p • W p) := by
  unfold reframe
  split_ifs with h
  · simp [h, tangentPoint_tangentCoord hp]
  · rfl

variable (hsrc : ∀ p ∈ tsupport χ, (Φ p).proj ∈ (extChartAt I x).source)
include hsrc

omit [NormedSpace ℝ P] in
lemma proj_reframe (p : P) : (reframe I x χ W Φ p).proj = (Φ p).proj := by
  by_cases h : χ p = 0
  · simp [reframe, h]
  · rw [reframe_of_mem (hsrc p (subset_closure h)), proj_tangentPoint]
    exact (extChartAt I x).left_inv (hsrc p (subset_closure h))

omit hsrc [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma tangentCoord_reframe {p : P} (hp : (Φ p).proj ∈ (extChartAt I x).source) :
    tangentCoord I x (reframe I x χ W Φ p) =
      ((tangentCoord I x (Φ p)).1, (1 - χ p) • (tangentCoord I x (Φ p)).2 + χ p • W p) := by
  rw [reframe_of_mem hp]
  exact tangentCoord_tangentPoint ((extChartAt I x).map_source hp)

lemma contMDiff_reframe (hΦ : ContMDiff 𝓘(ℝ, P) I.tangent ∞ Φ) (hχ : ContDiff ℝ ∞ χ)
    (hW : ∀ p ∈ tsupport χ, ContDiffAt ℝ ∞ W p) :
    ContMDiff 𝓘(ℝ, P) I.tangent ∞ (reframe I x χ W Φ) := by
  intro p
  by_cases hp : p ∈ tsupport χ
  · have hs := hsrc p hp
    have hc := contDiffAt_tangentCoord (hΦ p) hs
    have hm : ((tangentCoord I x (Φ p)).1,
        (1 - χ p) • (tangentCoord I x (Φ p)).2 + χ p • W p) ∈
          (extChartAt I x).target ×ˢ (univ : Set E) := ⟨(extChartAt I x).map_source hs, trivial⟩
    have hev : ∀ᶠ q in 𝓝 p, (Φ q).proj ∈ (extChartAt I x).source :=
      (contMDiffAt_proj_comp (hΦ p)).continuousAt.eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds hs)
    have h2 : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞ (fun q => ((tangentCoord I x (Φ q)).1,
        (1 - χ q) • (tangentCoord I x (Φ q)).2 + χ q • W q))
          {q | (Φ q).proj ∈ (extChartAt I x).source} p :=
      ((hc.fst.prodMk (((contDiffAt_const.sub hχ.contDiffAt).smul hc.snd).add
        (hχ.contDiffAt.smul (hW p hp)))).contDiffWithinAt).contMDiffWithinAt
    have h3 := ((contMDiffOn_tangentPoint (I := I) x) _ hm).comp p h2
      fun q (hq : (Φ q).proj ∈ (extChartAt I x).source) =>
        show (_ : E × E) ∈ (extChartAt I x).target ×ˢ (univ : Set E) from
          mk_mem_prod ((extChartAt I x).map_source hq) (mem_univ _)
    exact (h3.congr (fun q hq => reframe_of_mem hq) (reframe_of_mem hs)).contMDiffAt hev
  · refine (hΦ p).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
    simp [reframe, hq]

end Reframe

open FramedLink (IsSmoothFamily)

/-- The framing of one component of a family may be replaced near a point of the parameters by a
vector field independent of the velocity and the framing, keeping all curves. -/
theorem exists_reframed_family {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : IsSmoothFamily Φ) (i : Fin n) {x : M} {W : ℝ × ℝ → E} {s₀ t₀ r : ℝ} (hr : 0 < r)
    (hsrc : ∀ p ∈ periodicSquare s₀ t₀ (2 * r), (Φ i p).proj ∈ (extChartAt I x).source)
    (hW : ∀ p ∈ periodicSquare s₀ t₀ (2 * r), ContDiffAt ℝ ∞ W p)
    (hWper : ∀ p ∈ periodicSquare s₀ t₀ (2 * r), W (p.1, p.2 + 1) = W p)
    (hli : ∀ p ∈ periodicSquare s₀ t₀ (2 * r), LinearIndependent ℝ
      ![fderiv ℝ (fun q => (tangentCoord I x (Φ i q)).1) p (0, 1),
        (tangentCoord I x (Φ i p)).2, W p]) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Ψ ∧
      (∀ j p, (Ψ j p).proj = (Φ j p).proj) ∧
      (∀ j, ∀ p : ℝ × ℝ, (j ≠ i ∨ p ∉ periodicSquare s₀ t₀ (2 * r)) → Ψ j p = Φ j p) ∧
      ∀ p ∈ periodicSquare s₀ t₀ r,
        tangentCoord I x (Ψ i p) = ((tangentCoord I x (Φ i p)).1, W p) := by
  classical
  set χ := squareBump s₀ t₀ r hr
  have hsub : tsupport χ ⊆ periodicSquare s₀ t₀ (2 * r) := tsupport_squareBump_subset hr
  have hs : ∀ p ∈ tsupport χ, (Φ i p).proj ∈ (extChartAt I x).source := fun p hp => hsrc p (hsub hp)
  set Ψ : Fin n → ℝ × ℝ → TangentBundle I M := fun j p =>
    if j = i then reframe I x χ W (Φ i) p else Φ j p with hΨ
  have hproj : ∀ j p, (Ψ j p).proj = (Φ j p).proj := fun j p => by
    by_cases h : j = i
    · subst h; simp [Ψ, proj_reframe hs]
    · simp [Ψ, h]
  refine ⟨Ψ, ⟨fun j => ?_, fun s => ⟨fun j => ?_, fun j t => ?_, fun j l a b e => ?_,
    fun j t => ?_⟩⟩, hproj, fun j p h => ?_, fun p hp => ?_⟩
  · by_cases h : j = i
    · subst h
      simpa [Ψ] using contMDiff_reframe hs (hΦ.1 _) (contDiff_squareBump hr)
        fun p hp => hW p (hsub hp)
    · simpa [Ψ, h] using hΦ.1 j
  · have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ j) := by
      by_cases h : j = i
      · subst h
        simpa [Ψ] using contMDiff_reframe hs (hΦ.1 _) (contDiff_squareBump hr)
          fun p hp => hW p (hsub hp)
      · simpa [Ψ, h] using hΦ.1 j
    exact hsm.comp (contDiff_const.prodMk contDiff_id).contMDiff
  · by_cases h : j = i
    · subst h
      have hP : Φ j (s, t + 1) = Φ j (s, t) := (hΦ.2 s).periodic j t
      have hB : χ (s, t + 1) = χ (s, t) := periodic_squareBump hr s t
      by_cases h0 : χ (s, t) = 0
      · simp [Ψ, reframe, hB, hP, h0]
      · simp [Ψ, reframe, hB, hP, hWper (s, t) (hsub (subset_closure h0))]
    · simpa [Ψ, h] using (hΦ.2 s).periodic j t
  · refine (hΦ.2 s).injective j l a b ?_
    rwa [hproj, hproj] at e
  · have hcurve : (fun u => (Ψ j (s, u)).proj) = fun u => (Φ j (s, u)).proj :=
      funext fun u => hproj j (s, u)
    by_cases h : j = i ∧ χ (s, t) ≠ 0
    · obtain ⟨rfl, h0⟩ := h
      have hp := hsub (subset_closure h0)
      have hp' : (Ψ j (s, t)).proj ∈ (extChartAt I x).source := (hproj j (s, t)).symm ▸ hsrc _ hp
      rw [← linearIndependent_extChartAt_pair_iff hp']
      have hv := mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (s, u)) (r := t)
        (hΦ.1 j (s, t)) (hasDerivAt_slice s t) (hsrc _ hp)
      rw [← hproj j (s, t), ← hcurve] at hv
      rw [show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (Ψ j (s, t)).proj
          (curveVelocity I (fun u => (Ψ j (s, u)).proj) t) = _ from hv,
        show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (Ψ j (s, t)).proj (Ψ j (s, t)).2 =
          (tangentCoord I x (Ψ j (s, t))).2 from rfl]
      simp only [Ψ, if_true, tangentCoord_reframe (hsrc _ hp)]
      exact linearIndependent_segment (hli _ hp) _
    · have e : Ψ j (s, t) = Φ j (s, t) := by
        by_cases hj : j = i
        · subst hj
          simp [Ψ, reframe, not_ne_iff.1 fun h0 => h ⟨rfl, h0⟩]
        · simp [Ψ, hj]
      rw [hcurve, e]
      exact (hΦ.2 s).independent j t
  · rcases h with h | h
    · simp [Ψ, h]
    · have h0 : χ p = 0 := by
        by_contra h0
        exact h (hsub (subset_closure h0))
      by_cases hj : j = i
      · subst hj; simp [Ψ, reframe, h0]
      · simp [Ψ, hj]
  · have h1 : χ p = 1 := squareBump_eq_one hr hp
    simp only [Ψ, if_true]
    rw [tangentCoord_reframe (hsrc p ⟨hp.1.trans (by linarith), hp.2.trans (by linarith)⟩), h1]
    simp

end Skein

namespace FramedLink

lemma contMDiffAt_smul_framing (L : FramedLink I M) {i : Fin L.numComponents} {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (p : ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (fun p : ℝ × ℝ => (⟨(L.band i p.2).proj,
      ((1 - Real.smoothTransition p.1) + Real.smoothTransition p.1 * ρ p.2) • (L.band i p.2).2⟩ :
        TangentBundle I M)) p := by
  set f : ℝ × ℝ → ℝ := fun p => (1 - Real.smoothTransition p.1) + Real.smoothTransition p.1 * ρ p.2
  have hfs : ContDiff ℝ ∞ f :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hρ.comp contDiff_snd))
  set x := (L.band i p.2).proj
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun q : ℝ × ℝ => L.band i q.2 :=
    (L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
  have hs : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hc := Skein.contDiffAt_tangentCoord (hb p) hs
  have hev : ∀ᶠ q in 𝓝 p, (L.band i q.2).proj ∈ (extChartAt I x).source :=
    (Skein.contMDiffAt_proj_comp (hb p)).continuousAt.eventually_mem
      ((isOpen_extChartAt_source x).mem_nhds hs)
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E × E) ∞ (fun q =>
      ((Skein.tangentCoord I x (L.band i q.2)).1, f q • (Skein.tangentCoord I x (L.band i q.2)).2))
        {q | (L.band i q.2).proj ∈ (extChartAt I x).source} p :=
    ((hc.fst.prodMk (hfs.contDiffAt.smul hc.snd)).contDiffWithinAt).contMDiffWithinAt
  have h3 := ((Skein.contMDiffOn_tangentPoint (I := I) x) _
    (show _ ∈ (extChartAt I x).target ×ˢ (univ : Set E) from
      ⟨(extChartAt I x).map_source hs, trivial⟩)).comp p h2
      fun q hq => ⟨(extChartAt I x).map_source hq, trivial⟩
  have he : ∀ q : ℝ × ℝ, (L.band i q.2).proj ∈ (extChartAt I x).source →
      (⟨(L.band i q.2).proj, f q • (L.band i q.2).2⟩ : TangentBundle I M) =
        Skein.tangentPoint I x ((Skein.tangentCoord I x (L.band i q.2)).1,
          f q • (Skein.tangentCoord I x (L.band i q.2)).2) := fun q hq => by
    conv_lhs => rw [← Skein.tangentPoint_tangentCoord (p :=
      (⟨(L.band i q.2).proj, f q • (L.band i q.2).2⟩ : TangentBundle I M)) hq]
    congr 1
    exact Prod.ext rfl (map_smul _ _ _)
  exact (h3.congr (fun q hq => he q hq) (he p hs)).contMDiffAt hev

/-- A smooth family with the numbering of a link multiplies its framing by a positive periodic
function. -/
theorem exists_isSmoothFamily_rescale (L : FramedLink I M) {ρ : Fin L.numComponents → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hper : ∀ i, Periodic (ρ i) 1) (hpos : ∀ i t, 0 < ρ i t) :
    ∃ Γ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Γ ∧
      (∀ i t, Γ i (0, t) = L.band i t) ∧
      (∀ i t, Γ i (1, t) = ⟨(L.band i t).proj, ρ i t • (L.band i t).2⟩) ∧
      ∀ i p, (Γ i p).proj = (L.band i p.2).proj := by
  set c : ℝ → ℝ := Real.smoothTransition
  set f : Fin L.numComponents → ℝ × ℝ → ℝ := fun i p => (1 - c p.1) + c p.1 * ρ i p.2
  have hf : ∀ i p, 0 < f i p := fun i p => by
    have h0 := Real.smoothTransition.nonneg p.1
    have h1 := Real.smoothTransition.le_one p.1
    rcases h1.eq_or_lt with h | h
    · simp [f, c, h, hpos]
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg h0 (hpos i p.2).le)
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    ⟨(L.band i p.2).proj, f i p • (L.band i p.2).2⟩
  have hΦ : IsSmoothFamily Φ := by
    refine ⟨fun i p => ?_, fun s => ⟨fun i => ?_, fun i t => ?_,
      fun i j a b e => L.isFramedLinkBand.injective i j a b e, fun i t => ?_⟩⟩
    case refine_1 => exact contMDiffAt_smul_framing L (hρ i) p
    case refine_2 =>
      exact fun t => (contMDiffAt_smul_framing L (hρ i) (s, t)).comp t
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    case refine_3 =>
      have h1 := L.isFramedLinkBand.periodic i t
      have h2 : f i (s, t + 1) = f i (s, t) := by simp [f, hper i t]
      show (⟨_, f i (s, t + 1) • (L.band i (t + 1)).2⟩ : TangentBundle I M) = _
      rw [h2]
      exact congrArg (fun q : TangentBundle I M =>
        (⟨q.proj, f i (s, t) • q.2⟩ : TangentBundle I M)) h1
    case refine_4 =>
      have h := (L.isFramedLinkBand.independent i t).units_smul ![1, Units.mk0 _ (hf i (s, t)).ne']
      convert h using 1
      funext j; fin_cases j <;> simp [Φ]
  refine ⟨Φ, hΦ, fun i t => ?_, fun i t => ?_, fun _ _ => rfl⟩
  · simp [Φ, f, c, Real.smoothTransition.zero]
  · simp [Φ, f, c, Real.smoothTransition.one]

/-- Multiplying the framing by a positive periodic function gives an isotopic link. -/
theorem exists_isIsotopic_rescale (L : FramedLink I M) {ρ : Fin L.numComponents → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hper : ∀ i, Periodic (ρ i) 1) (hpos : ∀ i t, 0 < ρ i t) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ ∃ e : Fin L.numComponents ≃ Fin L'.numComponents,
      ∀ i t, L'.band (e i) t = ⟨(L.band i t).proj, ρ i t • (L.band i t).2⟩ := by
  obtain ⟨Γ, hΓ, h₀, h₁, -⟩ := L.exists_isSmoothFamily_rescale hρ hper hpos
  exact ⟨hΓ.member 1, .trans _ (hΓ.member 0) _ (isIsotopic_of_band_eq (Equiv.refl _) fun i =>
    funext fun t => h₀ i t) hΓ.isIsotopic, Equiv.refl _, h₁⟩

end FramedLink

end Canon
