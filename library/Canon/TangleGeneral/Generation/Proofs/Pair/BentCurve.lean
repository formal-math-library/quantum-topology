import Canon.Lemmas.TangleGeneral.InflectedProfile
import Canon.TangleGeneral.Generation.Proofs.Pair.ForwardCurve
import Canon.TangleGeneral.Generation.Proofs.Pair.Member
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentPoints

/-!
# Connected bent members with an inflection are pair members

Let a connected member of a family of curves be bent for one horizontal covector, proper onto the
levels between the outer ones and off the intervals in the first directions, have an inflection
in a cell and all its level points in the gap of the cell, and rise somewhere below and somewhere
above the gap.  By horizontal length from the inflection it is a pair curve in the cell.

## Main results

* `TangleGeneral.Generation.isPairMember_of_bent`: the member is a pair member.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}
  {K : Fin (k + 1) → ℕ}

/-- At the point the height rises in the sense of the covector along some parameter. -/
def IsRisingAt (A : Set (Fin (k + 1) → ℝ)) (y w : Fin (k + 1) → ℝ) : Prop :=
  ∃ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 ∧ c 0 = y ∧ deriv c 0 ≠ 0 ∧
    (∀ᶠ t in 𝓝 0, c t ∈ A) ∧ 0 < (w ⬝ᵥ deriv c 0) * deriv c 0 (Fin.last k)

/-- Two parameters of a member at one point have proportional velocities. -/
theorem exists_deriv_eq_smul (hS : IsFibrewiseSubmanifold 1 S) {s : P} {c d : ℝ → Fin (k + 1) → ℝ}
    (hc : ContDiffAt ℝ ∞ c 0) (hcd : deriv c 0 ≠ 0) (hcA : ∀ᶠ t in 𝓝 0, c t ∈ fibreSet S s)
    (hd : ContDiffAt ℝ ∞ d 0) (hdd : deriv d 0 ≠ 0) (hdA : ∀ᶠ t in 𝓝 0, d t ∈ fibreSet S s)
    (he : d 0 = c 0) : ∃ r : ℝ, deriv d 0 = r • deriv c 0 := by
  have hmem : (c 0, s) ∈ S := hcA.self_of_nhds
  obtain ⟨O, W, g, τ, -, -, hpW, hg, -, -, hback, hfac⟩ := exists_lineChart hS hmem
  have hG := (hg.hasFDerivAt (hback _ hpW hmem).1).hasDerivAt
  have key : ∀ e : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ e 0 → e 0 = c 0 → deriv e 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, e t ∈ fibreSet S s) → ∃ r : ℝ, r ≠ 0 ∧
        deriv e 0 = r • fibreDeriv g (τ (c 0), s) 1 := fun e he0 hep hed heA ↦ by
    obtain ⟨hα, hα1, h⟩ := hfac (c 0, s) hpW hmem e he0 hep hed heA
    exact ⟨_, hα1, h.deriv_eq.trans
      ((hG.scomp_of_eq (0 : ℝ) (hα.differentiableAt (by simp)).hasDerivAt
        (congrArg τ hep).symm).deriv)⟩
  obtain ⟨r, hr, hr'⟩ := key c hc rfl hcd hcA
  obtain ⟨q, -, hq'⟩ := key d hd he hdd hdA
  exact ⟨q / r, by rw [hq', hr', smul_smul, div_mul_cancel₀ _ hr]⟩

/-- A curve of unit horizontal speed, translated, is a parameter at each of its times, and the
slope along it is the derivative of its height. -/
theorem unitSpeed_translate {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → Fin (k + 1) → ℝ}
    (hγ : ContDiffOn ℝ ∞ γ D) {A : Set (Fin (k + 1) → ℝ)} (hmem : ∀ v ∈ D, γ v ∈ A)
    (hvel : ∀ v ∈ D, horizontalCoords (deriv γ v) ⬝ᵥ horizontalCoords (deriv γ v) = 1) {v : ℝ}
    (hv : v ∈ D) :
    ContDiffAt ℝ ∞ (fun t ↦ γ (v + t)) 0 ∧ deriv (fun t ↦ γ (v + t)) 0 = deriv γ v ∧
      deriv γ v ≠ 0 ∧ (∀ᶠ t in 𝓝 0, γ (v + t) ∈ A) ∧
      (∀ i, deriv (fun u ↦ γ u i) v = deriv γ v i) ∧
      deriv (pathSlope fun t ↦ γ (v + t)) 0 = deriv (deriv fun u ↦ γ u (Fin.last k)) v ∧
      deriv (deriv (pathSlope fun t ↦ γ (v + t))) 0 =
        deriv (deriv (deriv fun u ↦ γ u (Fin.last k))) v := by
  have hcoord : ∀ u ∈ D, ∀ i, deriv (fun u ↦ γ u i) u = deriv γ u i := fun u hu i ↦
    (hasDerivAt_pi.1 ((hγ.contDiffAt (hD.mem_nhds hu)).differentiableAt
      (by simp)).hasDerivAt i).deriv
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), v + t ∈ D :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (hD.mem_nhds (show v + id 0 ∈ D by simpa using hv))
  have hslope : pathSlope (fun t ↦ γ (v + t)) =ᶠ[𝓝 0]
      fun t ↦ deriv (fun u ↦ γ u (Fin.last k)) (v + t) := by
    filter_upwards [hev] with t ht
    rw [pathSlope, deriv_comp_const_add γ, vectorSlope, hvel _ ht, Real.sqrt_one, div_one,
      hcoord _ ht]
  refine ⟨ContDiffAt.comp (g := γ) (0 : ℝ) (by simpa using hγ.contDiffAt (hD.mem_nhds hv))
    (contDiffAt_const.add contDiffAt_id), by rw [deriv_comp_const_add γ, add_zero], fun h ↦ ?_,
    hev.mono fun t ht ↦ hmem _ ht, hcoord v hv, ?_, ?_⟩
  · have := hvel v hv
    simp [h, horizontalCoords, dotProduct] at this
  · rw [hslope.deriv_eq, deriv_comp_const_add (deriv fun u ↦ γ u (Fin.last k)), add_zero]
  · rw [hslope.deriv.deriv_eq, show deriv (fun t ↦ deriv (fun u ↦ γ u (Fin.last k)) (v + t)) =
      fun t ↦ deriv (deriv fun u ↦ γ u (Fin.last k)) (v + t) from
        funext fun t ↦ deriv_comp_const_add (deriv fun u ↦ γ u (Fin.last k)) v t,
      deriv_comp_const_add (deriv (deriv fun u ↦ γ u (Fin.last k))), add_zero]

/-- At a rising point the height increases along every parameter in the sense of the covector. -/
theorem IsRisingAt.deriv_pos (hS : IsFibrewiseSubmanifold 1 S) {s : P}
    {c : ℝ → Fin (k + 1) → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hcd : deriv c 0 ≠ 0)
    (hcA : ∀ᶠ t in 𝓝 0, c t ∈ fibreSet S s) {w : Fin (k + 1) → ℝ} (hw : 0 < w ⬝ᵥ deriv c 0)
    (hr : IsRisingAt (fibreSet S s) (c 0) w) : 0 < deriv c 0 (Fin.last k) := by
  obtain ⟨d, hd, hd0, hdd, hdA, hpos⟩ := hr
  obtain ⟨r, hr⟩ := exists_deriv_eq_smul hS hc hcd hcA hd hdd hdA hd0
  rw [hr, dotProduct_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm] at hpos
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos (mul_self_nonneg r)) hw.le

/-- A connected set of values off intervals stays in the gap of one of them. -/
theorem mem_gap_of_isPreconnected {n : ℕ} {lo hi : Fin (n + 1) → ℝ} (hlt : ∀ j, lo j < hi j)
    {T : Set ℝ} (hT : IsPreconnected T) (hout : ∀ x ∈ T, ∀ j, x ∉ Icc (lo j) (hi j))
    {c : Fin n} {x₀ : ℝ} (hx₀ : x₀ ∈ T) (hgap : x₀ ∈ Ioo (hi c.castSucc) (lo c.succ)) :
    T ⊆ Ioo (hi c.castSucc) (lo c.succ) := fun x hx ↦ by
  refine ⟨not_le.1 fun h ↦ ?_, not_le.1 fun h ↦ ?_⟩
  · exact hout _ (hT.ordConnected.out hx hx₀ ⟨h, hgap.1.le⟩) c.castSucc ⟨(hlt _).le, le_rfl⟩
  · exact hout _ (hT.ordConnected.out hx₀ hx ⟨hgap.2.le, h⟩) c.succ ⟨le_rfl, (hlt _).le⟩

/-- **Connected bent members with an inflection are pair members.** -/
theorem isPairMember_of_bent (hS : IsFibrewiseSubmanifold 1 S) {s : P}
    {a b : ∀ i, Fin (K i + 1) → ℝ} {w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} {ξ : Fin k → ℝ}
    (hA : IsPreconnected (fibreSet S s))
    (hbent : ∀ y ∈ fibreSet S s, IsBentAt (fibreSet S s) y (w y) ξ)
    (hlt : ∀ i j, a i j < b i j)
    (hbox : ∀ y ∈ fibreSet S s, y (Fin.last k) ∈
      Ioo (a (Fin.last k) 0) (b (Fin.last k) (Fin.last _)))
    (hproper : ∀ p q, a (Fin.last k) 0 < p → q < b (Fin.last k) (Fin.last _) →
      IsCompact (fibreSet S s ∩ {y | y (Fin.last k) ∈ Icc p q}))
    (hspace : ∀ y ∈ fibreSet S s, ∀ (i : Fin k) (j : Fin (K i.castSucc + 1)),
      y i.castSucc ∉ Icc (a i.castSucc j) (b i.castSucc j))
    {y₀ : Fin (k + 1) → ℝ} (hy₀ : y₀ ∈ fibreSet S s) (hinf : IsInflectionAt (fibreSet S s) y₀)
    (c : ∀ i, Fin (K i)) (hcell : ∀ i, y₀ i ∈ Ioo (b i (c i).castSucc) (a i (c i).succ))
    (hcrit : ∀ y ∈ fibreSet S s, ∀ p : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ p 0 → p 0 = y →
      deriv p 0 ≠ 0 → (∀ᶠ t in 𝓝 0, p t ∈ fibreSet S s) → deriv p 0 (Fin.last k) = 0 →
        y (Fin.last k) ∈ Ioo (b (Fin.last k) (c _).castSucc) (a (Fin.last k) (c _).succ))
    (hlow : ∃ y ∈ fibreSet S s, y (Fin.last k) ≤ b (Fin.last k) (c _).castSucc ∧
      IsRisingAt (fibreSet S s) y (w y))
    (hhigh : ∃ y ∈ fibreSet S s, a (Fin.last k) (c _).succ ≤ y (Fin.last k) ∧
      IsRisingAt (fibreSet S s) y (w y)) :
    IsPairMember a b (fibreSet S s) w := by
  set A := fibreSet S s
  obtain ⟨D, γ, hD, hDc, h0D, hγ0, hγ, himg, hinj, hpre, hvel⟩ :=
    exists_forwardCurve (ξ := ξ) hS (s := s) hA hy₀ fun p hp hd hA' hz ↦ by
      have := (hbent (p 0) hA'.self_of_nhds p hp rfl hd hA').1
      rw [hz, mul_zero] at this
      exact lt_irrefl _ this
  have hmem : ∀ v ∈ D, γ v ∈ A := fun v hv ↦
    (himg.subset (mem_image_of_mem γ hv) : γ v ∈ A)
  set h : ℝ → ℝ := fun u ↦ γ u (Fin.last k) with hhdef
  have hpar := fun v hv ↦
    unitSpeed_translate hD hγ hmem (fun v hv ↦ (hvel v hv).1) (v := v) hv
  have hbentγ : ∀ v ∈ D, 0 < w (γ v) ⬝ᵥ deriv γ v ∧
      (deriv (deriv h) v = 0 → 0 < deriv (deriv (deriv h)) v) := fun v hv ↦ by
    obtain ⟨hp, hpd, hne, hpA, -, hs₁, hs₂⟩ := hpar v hv
    obtain ⟨h₁, h₂⟩ := hbent _ (hmem v hv) _ hp (by rw [add_zero]) (by rwa [hpd]) hpA
    rw [hpd] at h₁
    rw [hpd, hs₁, hs₂] at h₂
    have hw : 0 < w (γ v) ⬝ᵥ deriv γ v := pos_of_mul_pos_left h₁ (hvel v hv).2.le
    exact ⟨hw, fun h0 ↦ pos_of_mul_pos_right (h₂ h0) hw.le⟩
  have h2 : deriv (deriv h) 0 = 0 := by
    obtain ⟨hp, hpd, hne, hpA, -, hs₁, -⟩ := hpar 0 h0D
    rw [← hs₁]
    exact hinf _ hp (by rw [zero_add, hγ0]) (by rwa [hpd]) hpA
  have hrise : ∀ y ∈ A, IsRisingAt A y (w y) → ∃ v ∈ D, h v = y (Fin.last k) ∧ 0 < deriv h v :=
    fun y hy hr ↦ by
      obtain ⟨v, hv, rfl⟩ : y ∈ γ '' D := himg.symm ▸ hy
      obtain ⟨hp, hpd, hne, hpA, hco, -, -⟩ := hpar v hv
      have h := IsRisingAt.deriv_pos (c := fun t ↦ γ (v + t)) (w := w (γ v)) hS hp (by rwa [hpd])
        hpA (by rw [hpd]; exact (hbentγ v hv).1) (by simpa only [add_zero] using hr)
      rw [hpd, ← hco] at h
      exact ⟨v, hv, rfl, h⟩
  have hh : ContDiffOn ℝ ∞ h D := (contDiff_apply ℝ ℝ (Fin.last k)).comp_contDiffOn hγ
  obtain ⟨yl, hyl, hyl', hylr⟩ := hlow
  obtain ⟨yh, hyh, hyh', hyhr⟩ := hhigh
  obtain ⟨hprof, hbdd⟩ := IsPairProfile.of_inflected (bot := a (Fin.last k) 0)
    (top := b (Fin.last k) (Fin.last _)) (lo := b (Fin.last k) (c _).castSucc)
    (hi := a (Fin.last k) (c _).succ) hD hDc h0D hh (fun v hv ↦ (hbentγ v hv).2) h2
    (fun v hv ↦ hbox _ (hmem v hv))
    (fun p q hp hq ↦ by
      convert hpre _ inter_subset_left (hproper p q hp hq) using 1
      exact Set.ext fun v ↦ and_congr_right fun hv ↦ ⟨fun h ↦ ⟨hmem v hv, h⟩, And.right⟩)
    (fun v hv h0 ↦ by
      obtain ⟨hp, hpd, hne, hpA, hco, -, -⟩ := hpar v hv
      exact hcrit _ (hmem v hv) _ hp (by rw [add_zero]) (by rwa [hpd]) hpA
        (by rw [hpd, ← hco]; exact h0))
    (by simpa [hhdef, hγ0] using hcell (Fin.last k))
    (let ⟨v, hv, e, hd⟩ := hrise yl hyl hylr; ⟨v, hv, e ▸ hyl', hd⟩)
    (let ⟨v, hv, e, hd⟩ := hrise yh hyh hyhr; ⟨v, hv, e ▸ hyh', hd⟩)
  refine ⟨c, D, γ,
    { isOpen := hD
      ordConnected := hDc
      zero_mem := h0D
      bounded := hbdd
      smooth := hγ
      speed := fun v hv ↦ ?_
      forward := ⟨ξ, fun v hv ↦ ?_⟩
      cell := fun v hv i ↦ ?_
      inside := fun v hv ↦ hbox _ (hmem v hv)
      profile := hprof }, himg, fun v hv ↦ (hbentγ v hv).1⟩
  · simp only [(hpar v hv).2.2.2.2.1, sq]
    exact (hvel v hv).1
  · simp only [(hpar v hv).2.2.2.2.1]
    exact (hvel v hv).2
  · refine mem_gap_of_isPreconnected (hlt i.castSucc) (hA.image (fun y ↦ y i.castSucc)
      (continuous_apply _).continuousOn) ?_ (mem_image_of_mem _ hy₀) (hcell i.castSucc)
      (mem_image_of_mem _ (hmem v hv))
    rintro _ ⟨y, hy, rfl⟩ j
    exact hspace y hy i j

end TangleGeneral.Generation
