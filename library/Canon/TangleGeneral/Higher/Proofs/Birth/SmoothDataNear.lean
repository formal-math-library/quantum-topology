import Canon.TangleGeneral.Higher.Proofs.Birth.Data
import Canon.TangleGeneral.Higher.Proofs.Birth.Form
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothData
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothForm
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked

/-!
# Birth charts nearby with the data of the given one

An aligned birth chart of the member of a marked family at one parameter, whose data along the
axis lie in an open condition, extends to an aligned birth chart of the members nearby which has
them along its whole axis.

## Main definitions

* `TangleGeneral.Higher.HasAxisDataAt p Q μ V f X`: the data at one point of the axis.
* `TangleGeneral.Higher.HasAxisValueAt p Q μ V f X c`: those with one second derivative.

## Main results

* `TangleGeneral.Higher.eventually_hasAxisValueAt`, `eventually_hasAxisDataAt`: the data nearby.
* `TangleGeneral.Higher.exists_isBirthChart_near_data`: the chart with the data.
-/

open Set Filter Function Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet)
open scoped ContDiff Topology Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The times of a velocity of positions. -/
def velocityTimes (V : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Coord (n + 1) →L[ℝ] Coord (n + 1) :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (Fin.natAdd k i)).comp V

/-- The vectors at a point of positions of a frame of coordinates. -/
def velocityFrame (V : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (M : Fin (n + 1) → Coord (n + 1)) (i : Fin (n + 1)) : Canon.Bordism.Ambient (n + 1) :=
  prependTimesEquiv k (n + 1) ((0 : ℕ → ℝ), V (M i))

/-- **The data at a point of the axis**: with mark `μ`, velocity `V` and height `f`, in every
orthonormal frame and for each second derivative between zero and its own. -/
def HasAxisDataAt (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (μ : Mark k n) (V : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) (f : Coord (n + 1) → ℝ)
    (X : ℝ) : Prop :=
  ∀ M : Fin (n + 1) → Coord (n + 1), IsOrthoFrame μ.2.1 (velocityFrame V M) →
    ∀ c ∈ uIcc 0 (deriv (deriv (axisRestriction f p)) X),
      Q (ofJet (axisJet f p X (velocityTimes V) M (slopeLabels μ (velocityFrame V M)) c))

/-- **The data at a point of the axis with one second derivative**, in every orthonormal frame. -/
def HasAxisValueAt (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (μ : Mark k n) (V : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) (f : Coord (n + 1) → ℝ)
    (X c : ℝ) : Prop :=
  ∀ M : Fin (n + 1) → Coord (n + 1), IsOrthoFrame μ.2.1 (velocityFrame V M) →
    Q (ofJet (axisJet f p X (velocityTimes V) M (slopeLabels μ (velocityFrame V M)) c))

/-- The data at a point are those with the second derivatives between zero and its own. -/
theorem hasAxisDataAt_iff {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
    {μ : Mark k n} {V : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {f : Coord (n + 1) → ℝ}
    {X : ℝ} : HasAxisDataAt p Q μ V f X ↔
      ∀ c ∈ uIcc 0 (deriv (deriv (axisRestriction f p)) X), HasAxisValueAt p Q μ V f X c :=
  ⟨fun h c hc M hM ↦ h M hM c hc, fun h M hM c hc ↦ h c hc M hM⟩

/-- The coordinates of the vectors of a frame are the velocities. -/
theorem coordVector_velocityFrame (V : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (M : Fin (n + 1) → Coord (n + 1)) (i : Fin (n + 1)) :
    coordVector (velocityFrame V M i) = V (M i) := by
  simp [coordVector, velocityFrame]

section Eventually

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Coord (n + 1) × E → ℝ}
  {O : Set (Coord (n + 1) × E)} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop} (hQ : IsOpenCondition Q)
  {Z : Type} [TopologicalSpace Z] {q : Z → Coord (n + 1) × E} (hq : Continuous q)
  (hqO : ∀ z, q z ∈ O) (hqax : ∀ z, (q z).1 = Pi.single p ((q z).1 p))
  {μ : Z → Mark k n} (hμ : Continuous μ)
  {V : Z → Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hV : Continuous V) {z₀ : Z}
  (hinj : Injective (V z₀))
include hO hF hQ hq hqO hqax hμ hV hinj

/-- **The data nearby with a second derivative nearby.** -/
theorem eventually_hasAxisValueAt {c : Z → ℝ} (hc : Continuous c)
    (h : HasAxisValueAt p Q (μ z₀) (V z₀) (fun u ↦ F (u, (q z₀).2)) ((q z₀).1 p) (c z₀)) :
    ∀ᶠ z in 𝓝 z₀,
      HasAxisValueAt p Q (μ z) (V z) (fun u ↦ F (u, (q z).2)) ((q z).1 p) (c z) := by
  let pr : Fin (k + (n + 1)) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ := fun a ↦
    ContinuousLinearMap.proj a
  let G : Z → Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ := fun z ↦
    ∑ a, ∑ b, (μ z).2.1.1 a b • ((pr a).comp (V z)).smulRight ((pr b).comp (V z))
  have hGd : ∀ z u v, G z u v = weightedDot (μ z).2.1 (V z u) (V z v) := fun z u v ↦ by
    simp [G, pr, weightedDot, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
  have hpr : ∀ a, Continuous fun z ↦ (pr a).comp (V z) := fun a ↦ continuous_const.clm_comp hV
  have hG : Continuous G := continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
    ((continuous_subtype_val.comp (continuous_snd.fst.comp hμ)).matrix_elem a b).smul
      (((ContinuousLinearMap.smulRightL ℝ (Coord (n + 1)) (Coord (n + 1) →L[ℝ] ℝ)).continuous.comp
        (hpr a)).clm_apply (hpr b))
  let L : Z × (Fin (n + 1) → Coord (n + 1)) → FramedLabel (k + n) n := fun z ↦
    slopeLabels (μ z.1) (velocityFrame (V z.1) z.2)
  have hL : Continuous L := continuous_slopeLabels.comp
    ((hμ.comp continuous_fst).prodMk (continuous_pi fun i ↦
      (prependTimesEquiv k (n + 1)).continuous.comp (continuous_const.prodMk
        ((hV.comp continuous_fst).clm_apply ((continuous_apply i).comp continuous_snd)))))
  have hA : Continuous fun z ↦ velocityTimes (k := k) (V z) := by
    have e : (fun z ↦ velocityTimes (k := k) (V z)) = fun z ↦ (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
          (Fin.natAdd k i)).comp (V z) := rfl
    exact e ▸ continuous_const.clm_comp hV
  have key : ∀ z M, IsOrthoFrame (μ z).2.1 (velocityFrame (V z) M) ↔
      ∀ i j, G z (M i) (M j) = if i = j then 1 else 0 := fun z M ↦ by
    refine ⟨fun ho i j ↦ ?_, fun ho ↦ ⟨fun i j hj ↦ ?_, fun i j ↦ ?_⟩⟩
    · rw [hGd, ← coordVector_velocityFrame (V z) M, ← coordVector_velocityFrame (V z) M]
      exact ho.weightedDot_eq i j
    · simp [velocityFrame, prependTimesEquiv_fst, hj.not_gt]
    · rw [coordVector_velocityFrame, coordVector_velocityFrame, ← hGd]
      exact ho i j
  refine (eventually_orthoAxisValue hO hF hQ hq hqO hqax hA hG hL hc (fun u hu ↦ ?_)
    fun M hM ↦ h M ((key z₀ M).2 hM)).mono fun z hz M hM ↦ hz M ((key z M).1 hM)
  rw [hGd]
  exact weightedDot_self_pos fun h0 ↦ hu (hinj (h0.trans (map_zero _).symm))

/-- **The data nearby.** -/
theorem eventually_hasAxisDataAt
    (h : HasAxisDataAt p Q (μ z₀) (V z₀) (fun u ↦ F (u, (q z₀).2)) ((q z₀).1 p)) :
    ∀ᶠ z in 𝓝 z₀, HasAxisDataAt p Q (μ z) (V z) (fun u ↦ F (u, (q z).2)) ((q z).1 p) := by
  let g₂ : Z → ℝ := fun z ↦
    deriv (deriv (axisRestriction (fun y ↦ F (y, (q z).2)) p)) ((q z).1 p)
  have hg₂ : Continuous g₂ := by
    have h2 := (contDiffOn_iteratedDeriv_axisRestriction (p := p) hO hF 2).continuousOn
      |>.comp_continuous (f := fun z ↦ ((q z).1 p, (q z).2))
        (((continuous_apply p).comp hq.fst).prodMk hq.snd) fun z ↦ by
          show ((Pi.single p ((q z).1 p) : Fin (n + 1) → ℝ), (q z).2) ∈ O
          rw [← hqax]
          exact hqO z
    simpa [g₂, iteratedDeriv_succ, Function.comp_def] using h2
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun z r ↦ HasAxisValueAt p Q (μ z) (V z) (fun u ↦ F (u, (q z).2)) ((q z).1 p)
      (r * g₂ z)) fun r hr ↦ eventually_hasAxisValueAt hO hF hQ (Z := Z × ℝ)
        (hq.comp continuous_fst) (fun z ↦ hqO z.1) (fun z ↦ hqax z.1) (hμ.comp continuous_fst)
        (hV.comp continuous_fst) (z₀ := (z₀, r)) hinj (c := fun z ↦ z.2 * g₂ z.1)
        (continuous_snd.mul (hg₂.comp continuous_fst))
        (hasAxisDataAt_iff.1 h _ ?_)).mono fun z hz ↦ hasAxisDataAt_iff.2 fun c hc ↦ ?_
  · rw [← segment_eq_uIcc, segment_eq_image]
    exact ⟨r, hr, by simp [g₂]⟩
  · rw [← segment_eq_uIcc, segment_eq_image] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    simpa [g₂] using hz r hr

end Eventually

variable {K : Fin (k + (n + 1)) → ℕ}

/-- **An aligned birth chart nearby with the data in an open condition.** -/
theorem exists_isBirthChart_near_data (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    {s₀ : ExtSimplex l} {W₀ : Set (Fin (k + (n + 1)) → ℝ)} (hW₀ : IsOpen W₀)
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh₀ : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart p (memberOverPoint σ.M s₀ ∩ {y | y.2.1 ∈ W₀}) dom φ F₀ sh₀)
    {C : Set (Fin (k + (n + 1)) → ℝ)} (hC : IsCompact C) (hCW : C ⊆ W₀)
    (hCM : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s₀) ∈ σ.M) {w : σ.M → Mark k n} (hw : Continuous w)
    {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop} (hQ : IsOpenCondition Q)
    (hdata : ∀ x, (x, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom → x = Pi.single p (x p) →
      ∀ z : σ.M, z.1 = ((0 : Fin 0 → ℝ), φ (x, (ExtSimplex.vertex 0 : ExtSimplex 0).1), s₀) →
        HasAxisDataAt p Q (w z) (sheetVelocity φ (x, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
          (fun u ↦ F₀ (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) (x p)) :
    ∃ (V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ)))
      (dom' : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
      (φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
      (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
      (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ),
      IsOpen V ∧ (∀ y ∈ C, (y, s₀.1) ∈ V) ∧ (∀ z ∈ V, z.1 ∈ W₀) ∧
      IsBirthChart p (σ.M ∩ {y | (y.2.1, y.2.2.1) ∈ V}) dom' φ' F sh ∧
      (∀ u, F (u, s₀.1) = F₀ (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) ∧
      ∀ x (s : ExtSimplex l), (x, s.1) ∈ dom' → x = Pi.single p (x p) →
        ∀ z : σ.M, z.1 = ((0 : Fin 0 → ℝ), φ' (x, s.1), s) →
          HasAxisDataAt p Q (w z) (sheetVelocity φ' (x, s.1)) (fun u ↦ F (u, s.1)) (x p) := by
  obtain ⟨V, B, ψ, F, sh, hV, hCV, hVW, hc, ⟨θ, hθ, hθψ⟩, hFx, -, hψx⟩ :=
    exists_isBirthChart_near σ hW₀ h hC hCW hCM
  set o : Fin 1 → ℝ := (ExtSimplex.vertex 0 : ExtSimplex 0).1
  let ax : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) := {q | q.1 = Pi.single p (q.1 p)}
  let Z := {z : (Fin (n + 1) → ℝ) × ExtSimplex l // (z.1, z.2.1) ∈ B ∧ (z.1, z.2.1) ∈ ax}
  let ι : Z → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) := fun z ↦ (z.1.1, z.1.2.1)
  have hι : Topology.IsInducing ι :=
    (Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal).comp
      Topology.IsInducing.subtypeVal
  let pt : Z → σ.M := fun z ↦
    ⟨((0 : Fin 0 → ℝ), ψ (ι z), z.1.2), ((hc.mem_iff _ _).2 ⟨_, z.2.1, rfl⟩).1⟩
  have hpt : Continuous pt := (continuous_const.prodMk ((hc.contDiffOn.continuousOn.comp_continuous
    hι.continuous fun z ↦ z.2.1).prodMk (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  let vel : Z → Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := fun z ↦ sheetVelocity ψ (ι z)
  have hvel : Continuous vel :=
    (((hc.contDiffOn.continuousOn_fderiv_of_isOpen hc.isOpen (by simp)).comp_continuous
      hι.continuous fun z ↦ z.2.1).clm_comp continuous_const)
  let good : Set Z := {z |
    HasAxisDataAt p Q (w (pt z)) (vel z) (fun u ↦ F (u, z.1.2.1)) (z.1.1 p)}
  have hgood : ∀ z : Z, z.1.2 = s₀ → good ∈ 𝓝 z := fun z hz ↦ by
    have hs : (ι z).2 = s₀.1 := congrArg Subtype.val hz
    obtain ⟨hx, hψz⟩ := hψx (ι z) z.2.1 hs
    have hdiff : DifferentiableAt ℝ φ (z.1.1, o) :=
      (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hvz : vel z = sheetVelocity φ (z.1.1, o) := by
      have h₁ := ((hc.contDiffOn.contDiffAt (hc.isOpen.mem_nhds z.2.1)).differentiableAt
        (by simp)).hasFDerivAt.comp z.1.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1.1 z.1.2.1)
      have h₂ := hdiff.hasFDerivAt.comp z.1.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1.1 o)
      refine h₁.unique (h₂.congr_of_eventuallyEq (eventually_of_mem
        ((hc.isOpen.preimage (Continuous.prodMk_left z.1.2.1)).mem_nhds z.2.1) fun u hu ↦ ?_))
      exact (hψx (u, z.1.2.1) hu hs).2
    have hinj : Injective (vel z) := by
      rw [hvz]
      intro u v huv
      refine h.injective_fderiv (z.1.1, o) hx ?_
      rwa [show fderiv ℝ (fun u ↦ φ (u, o)) z.1.1 = sheetVelocity φ (z.1.1, o) from
        (hdiff.hasFDerivAt.comp z.1.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1.1 o)).fderiv]
    have hfun : (fun u ↦ F (u, z.1.2.1)) = fun u ↦ F₀ (u, o) :=
      funext fun u ↦ by rw [show z.1.2.1 = s₀.1 from hs]; exact hFx u
    have := hdata z.1.1 hx z.2.2 (pt z) (Prod.ext rfl (Prod.ext hψz hz))
    rw [← hvz, ← hfun] at this
    exact eventually_hasAxisDataAt hc.isOpen hc.contDiff_height.contDiffOn hQ hι.continuous
      (fun z ↦ z.2.1) (fun z ↦ z.2.2) (hw.comp hpt) hvel (z₀ := z) hinj this
  obtain ⟨U', hU', hU'Z⟩ := hι.isOpen_iff.1 (isOpen_interior (s := good))
  let U := U' ∪ axᶜ
  have hU : IsOpen U := hU'.union (isClosed_eq continuous_fst
    ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
      ((continuous_apply p).comp continuous_fst))).isOpen_compl
  set V' := {z | (θ z, z.2) ∈ U}
  have hV' : IsOpen V' := hU.preimage (hθ.prodMk continuous_snd)
  refine ⟨V ∩ V', _, ψ, F, sh, hV.inter hV', fun y hy ↦ ⟨hCV y hy, ?_⟩,
    fun z hz ↦ hVW z hz.1, by simpa [inter_assoc, ofPred_and] using hc.inter_open hV', hFx,
    fun x s hx hax z hz ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hc.mem_iff y s₀).1 ⟨hCM y hy, hCV y hy⟩
    show (θ (ψ (x, s₀.1), s₀.1), s₀.1) ∈ U
    rw [hθψ _ hx]
    by_cases hax : (x, s₀.1) ∈ ax
    · have hmem : (⟨(x, s₀), hx, hax⟩ : Z) ∈ interior good :=
        mem_interior_iff_mem_nhds.2 (hgood _ rfl)
      rw [← hU'Z] at hmem
      exact Or.inl hmem
    · exact Or.inr hax
  · have hxU : (θ (ψ (x, s.1), s.1), s.1) ∈ U := hx.2
    rw [hθψ _ hx.1] at hxU
    have hmem : (⟨(x, s), hx.1, hax⟩ : Z) ∈ interior good := by
      rw [← hU'Z]
      exact hxU.resolve_right fun h ↦ h hax
    have := interior_subset hmem
    rwa [show z = pt ⟨(x, s), hx.1, hax⟩ from Subtype.ext hz]

end TangleGeneral.Higher
