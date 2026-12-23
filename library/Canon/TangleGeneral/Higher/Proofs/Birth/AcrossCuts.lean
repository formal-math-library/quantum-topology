import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossBordism
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossShear
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongCuts
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet
import Canon.TangleGeneral.Higher.Proofs.Birth.Inflection

/-!
# The cuts of the contraction across the axis

The velocities of the points at the scales do not depend on the chart, so the cuts of the
contraction across the axis hold once, at each point, those of some chart do.  Off the axis the
height moves across it, so the cuts of the axis and of the last time hold there; on the axis they
are those of the family.  So with the intervals of the last time inside those of the family and
those of the axis clear of the fold in the boxes, only the cuts before the axis need margins.

## Main results

* `TangleGeneral.Higher.IsSheetPatch.exists_velocity_eq`: the velocities of curves in a patch.
* `TangleGeneral.Higher.hasAcrossCuts_of_exists`: **the cuts, from one chart at each point.**
* `TangleGeneral.Higher.hasAcrossCuts_of_before`: **the cuts, given those before the axis.**
-/

open Set Filter Function HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation
open CobordismGeneral.Sites (hasDerivAt_add_smul)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **A curve in a patch moves by the velocities of its sheets.** -/
theorem IsSheetPatch.exists_velocity_eq {k n l : ℕ} {S : Set (Total 0 (k + n) l)}
    {W : Set (Ambient 0 (k + n) l)} {dom : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ))}
    {φ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
    {coord : (Fin (k + n) → ℝ) × ExtSimplex l → Fin n → ℝ} (h : IsSheetPatch S W dom φ coord)
    {y : Fin (k + n) → ℝ} {s : ExtSimplex l} (hy : ((0 : Fin 0 → ℝ), y, s) ∈ S)
    (hW : ((0 : Fin 0 → ℝ), y, s.1) ∈ W) {γ : ℝ → Fin (k + n) → ℝ} {v : Fin (k + n) → ℝ}
    (hγ : HasDerivAt γ v 0) (h0 : γ 0 = y)
    (hS : ∀ᶠ t in 𝓝 (0 : ℝ), ((0 : Fin 0 → ℝ), γ t, s) ∈ S) :
    ∃ u, fderiv ℝ φ (coord (y, s), s.1) (u, 0) = v := by
  set e := euclidVectorL (k + n)
  have hinr : ∀ w, (fun i ↦ e w (Sum.inr i)) = w := fun _ ↦ rfl
  have hfib : ∀ w, ((0 : Fin 0 → ℝ), w, s) ∈ S → e w ∈ fibre S s := fun w hw ↦ by
    show ((fun i ↦ e w (Sum.inl i)), _, s) ∈ S
    rw [hinr, Subsingleton.elim (fun i ↦ e w (Sum.inl i)) 0]
    exact hw
  obtain ⟨-, htan⟩ := h.fibre_isLocalEquation (x := e y) (hfib y hy) (by rwa [hinr])
  have hv := mem_tangentSpace_of_hasDerivAt (M := fibre S s) (e.hasFDerivAt.comp_hasDerivAt 0 hγ)
    (show e (γ 0) = e y by rw [h0]) (hS.mono fun t ht ↦ hfib _ ht)
  rw [htan, hinr] at hv
  obtain ⟨u, hu⟩ := hv
  exact ⟨u, euclidVectorL_injective _ hu⟩

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ} (hroom : IsAcrossRoom p σ J) (hn : 1 ≤ n) (hT : ContDiff ℝ ∞ T)
  (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
include hroom hn hT hT01

/-- **The velocities at the scales do not depend on the chart.** -/
theorem range_fderiv_acrossPath_eq {M M' : Set (Total 0 (k + (n + 1)) l)}
    {dom dom' : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {φ φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F F' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sh sh' : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (hM : M ⊆ σ.M)
    (h : IsBirthChart p M dom φ F sh) (hM' : M' ⊆ σ.M) (h' : IsBirthChart p M' dom' φ' F' sh')
    {x x' : Fin (n + 1) → ℝ} {s : ExtSimplex l} (hx : (x, s.1) ∈ acrossDom p dom T)
    (hx' : (x', s.1) ∈ acrossDom p dom' T)
    (he : acrossPath p φ' F' (T s.1) (x', s.1) = acrossPath p φ F (T s.1) (x, s.1))
    (hbox : (acrossPath p φ F (T s.1) (x, s.1), s) ∈ boxFamily J) :
    LinearMap.range (fderiv ℝ (fun y ↦ acrossPath p φ F (T s.1) (y, s.1)) x).toLinearMap =
      LinearMap.range (fderiv ℝ (fun y ↦ acrossPath p φ' F' (T s.1) (y, s.1)) x').toLinearMap := by
  let z : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), acrossPath p φ F (T s.1) (x, s.1), s)
  have hz : z ∈ acrossSet p σ.M T J := hroom.mem_acrossSet hn h hM (z := z) hbox hx rfl
  obtain ⟨W, M₀, dom₀, φ₀, F₀, sh₀, coord, hW, -, -, hP⟩ :=
    hroom.exists_isSheetPatch hn hT hT01 hz
  set D₀ := (fderiv ℝ (fun q ↦ acrossPath p φ₀ F₀ (T q.2) q) (coord z.2, s.1)).comp
    (ContinuousLinearMap.inl ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ))
  have hinj₀ : Injective D₀ := by
    obtain ⟨hτ, hze⟩ := hP.coord_spec hz hW
    exact hP.injective_velocity _ s hτ
      (show ((0 : Fin 0 → ℝ), acrossPath p φ₀ F₀ (T s.1) (coord z.2, s.1), s.1) ∈ W from
        hze ▸ hW)
  have key : ∀ {M : Set (Total 0 (k + (n + 1)) l)} {dom φ F sh} {u : Fin (n + 1) → ℝ}, M ⊆ σ.M →
      IsBirthChart p M dom φ F sh → (u, s.1) ∈ acrossDom p dom T →
      acrossPath p φ F (T s.1) (u, s.1) = z.2.1 →
      LinearMap.range (fderiv ℝ (fun y ↦ acrossPath p φ F (T s.1) (y, s.1)) u).toLinearMap =
        LinearMap.range D₀.toLinearMap := by
    intro M dom φ F sh u hM h hu hue
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hl : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := hasDerivAt_add_smul _ _ _
      have hγ := (h.differentiableAt_acrossPath (t := T s.1) (w := s.1) hu).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (u + t • v, s.1) ∈ acrossDom p dom T :=
        (Continuous.continuousAt (f := fun t : ℝ ↦ (u + t • v, s.1, T s.1))
          (by fun_prop)).eventually ((isOpen_blowDom p h.isOpen).mem_nhds
            (x := (u + (0 : ℝ) • v, s.1, T s.1)) (by simpa [acrossDom] using hu))
      have hbx : ∀ᶠ t in 𝓝 (0 : ℝ),
          (acrossPath p φ F (T s.1) (u + t • v, s.1), s) ∈ boxFamily J :=
        (hγ.continuousAt.prodMk continuousAt_const).eventually ((isOpen_boxes J).mem_nhds (by
          simp only [Function.comp_apply, zero_smul, add_zero, hue]
          exact hbox))
      obtain ⟨w, hw⟩ := hP.exists_velocity_eq (y := z.2.1) (s := s) hz hW hγ (by simp [hue])
        ((hev.and hbx).mono fun t ht ↦ hroom.mem_acrossSet hn h hM
          (z := ((0 : Fin 0 → ℝ), acrossPath p φ F (T s.1) (u + t • v, s.1), s)) ht.2 ht.1 rfl)
      exact ⟨w, hw⟩
    · rw [LinearMap.finrank_range_of_inj (h.injective_fderiv_acrossPath hn (q := (u, s.1)) hu),
        LinearMap.finrank_range_of_inj hinj₀]
  exact (key hM h hx rfl).trans (key hM' h' hx' he).symm

/-- **The cuts hold once at each point those of some chart do.** -/
theorem hasAcrossCuts_of_exists
    (hex : ∀ z ∈ acrossSet p σ.M T J, ∀ i j, (J i).a j z.2.2 ≤ z.2.1 i →
      z.2.1 i ≤ (J i).b j z.2.2 → ∃ M dom φ F sh, M ⊆ σ.M ∧ IsBirthChart p M dom φ F sh ∧
        ∃ x, (x, z.2.2.1) ∈ acrossDom p dom T ∧
          acrossPath p φ F (T z.2.2.1) (x, z.2.2.1) = z.2.1 ∧
          Surjective fun v (r : {r : Fin (k + (n + 1)) // i ≤ r}) ↦
            fderiv ℝ (fun y ↦ acrossPath p φ F (T z.2.2.1) (y, z.2.2.1)) x v r.1) :
    HasAcrossCuts p σ T J := by
  intro M dom φ F sh hM h x s hx hbox i j h₁ h₂
  obtain ⟨M', dom', φ', F', sh', hM', h', x', hx', he, hs⟩ := hex _
    (hroom.mem_acrossSet hn h hM
      (z := ((0 : Fin 0 → ℝ), acrossPath p φ F (T s.1) (x, s.1), s)) hbox hx rfl) i j h₁ h₂
  intro f
  obtain ⟨v, hv⟩ := hs f
  obtain ⟨u, hu⟩ := (range_fderiv_acrossPath_eq hroom hn hT hT01 hM h hM' h' hx hx' he hbox).ge
    ⟨v, rfl⟩
  exact ⟨u, by rw [← hv]; exact funext fun r ↦ congrFun hu r.1⟩

/-- **The cuts hold once those before the axis do**, with the intervals of the last time inside
those of the family and those of the axis clear of the fold in the boxes. -/
theorem hasAcrossCuts_of_before
    (hlast : ∀ j (s : ExtSimplex l), ∃ c, (σ.I (Fin.last (k + n))).a c s ≤
      (J (Fin.last (k + n))).a j s ∧
        (J (Fin.last (k + n))).b j s ≤ (σ.I (Fin.last (k + n))).b c s)
    (haxis : ∀ (s : ExtSimplex l) (X : ℝ), ∀ a ∈ foldPoints σ (X, s), (a, s) ∈ boxFamily J →
      ∀ j, X ∉ Icc ((J (axisDir k n)).a j s) ((J (axisDir k n)).b j s))
    (hbefore : ∀ z ∈ acrossSet p σ.M T J, ∀ i, i < axisDir k n → ∀ j,
      (J i).a j z.2.2 ≤ z.2.1 i → z.2.1 i ≤ (J i).b j z.2.2 →
        ∃ M dom φ F sh, M ⊆ σ.M ∧ IsBirthChart p M dom φ F sh ∧
          ∃ x, (x, z.2.2.1) ∈ acrossDom p dom T ∧
            acrossPath p φ F (T z.2.2.1) (x, z.2.2.1) = z.2.1 ∧
            Surjective fun v (r : {r : Fin (k + (n + 1)) // i ≤ r}) ↦
              fderiv ℝ (fun y ↦ acrossPath p φ F (T z.2.2.1) (y, z.2.2.1)) x v r.1) :
    HasAcrossCuts p σ T J := by
  refine hasAcrossCuts_of_exists hroom hn hT hT01 fun z hz i j h₁ h₂ ↦ ?_
  rcases lt_or_ge i (axisDir k n) with hi | hi
  · exact hbefore z hz i hi j h₁ h₂
  obtain ⟨W, M, dom, φ, F, sh, coord, hW, hM, h, hP⟩ := hroom.exists_isSheetPatch hn hT hT01 hz
  obtain ⟨hx, hze⟩ := hP.coord_spec hz hW
  set x := coord z.2
  set s := z.2.2
  refine ⟨M, dom, φ, F, sh, hM, h, x, hx, hze.symm, ?_⟩
  have hc := h.across hn hT (M' := {y : Total 0 (k + (n + 1)) l |
    ∃ u, (u, y.2.2.1) ∈ acrossDom p dom T ∧
      acrossPath p φ F (T y.2.2.1) (u, y.2.2.1) = y.2.1}) fun _ _ ↦ Iff.rfl
  have hd := hc.fderiv_slice (q := (x, s.1)) hx
  simp only [hd]
  refine hc.surjective_axis hn hx hi (by_contra fun hne ↦ ?_)
  push Not at hne
  obtain ⟨X, hX⟩ : ∃ X, x = Pi.single p X := ⟨x p, (hc.isAxisFunction s.1).eq_single
    ((hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)) fun v hv ↦ hne v fun _ ↦ hv⟩
  rw [hX] at hx hze hne
  have hax : (Pi.single p X, s.1) ∈ dom := by simpa using hx.1
  have hval : z.2.1 = φ (Pi.single p X, s.1) := by
    rw [hze]
    show acrossPath p φ F (T s.1) (Pi.single p X, s.1) = _
    refine eq_of_horizontal_eq ?_ ?_
    · rw [IsBirthChart.horizontal_acrossPath]
      rcases eq_or_ne (T s.1) 0 with ht | ht
      · simp [ht, axisBlow_zero, axisCross_single]
      · simp [axisBlow_of_ne p ht, axisScale_single]
    · rw [h.last_eq _ hax]
      simp [acrossPath, acrossHeight,
        axisZoom_single p (isSmoothAlongFibres_height h.contDiff_height)]
  have hXz : z.2.1 (axisDir k n) = X := by
    rw [hval, h.part_axisDir hn hax]
    exact Pi.single_eq_same (M := fun _ ↦ ℝ) p X
  by_cases hil : i = Fin.last (k + n)
  · subst hil
    obtain ⟨c, hca, hcb⟩ := hlast j s
    rw [hval] at h₁ h₂
    obtain ⟨-, h0⟩ := h.eq_last_of_surjective_single hn hax
      (h.surjective_of_cut hM hax ⟨hca.trans h₁, h₂.trans hcb⟩)
    refine h0 ?_
    have e := (hc.isAxisFunction s.1).fderiv_single
      ((hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) X
      (Pi.single p 1)
    rw [hne _ fun e ↦ absurd rfl e, Pi.single_eq_same, one_mul] at e
    exact (congrArg (fun f ↦ deriv f X)
      (axisRestriction_acrossHeight h.contDiff_height (T s.1) s.1).symm).trans e.symm
  · obtain rfl : i = axisDir k n := le_antisymm (le_axisDir hil) hi
    rw [hXz] at h₁ h₂
    refine haxis s X z.2.1 ?_ (acrossSet_subset_box hz) j ⟨h₁, h₂⟩
    rw [hval]
    exact ⟨hM ((h.mem_iff _ s).2 ⟨_, hax, rfl⟩), h.isFoldTangent_single hn hM hax,
      by rw [← hval, hXz]⟩

end TangleGeneral.Higher
