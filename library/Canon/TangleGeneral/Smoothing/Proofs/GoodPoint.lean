import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Canon.TangleGeneral.Smoothing.Proofs.PointsOpen

/-!
# Framed heights in continuous families of curves

A set of points in `k + 1` coordinates has framed height at one of its points, for a covector
there, when the height data of every parameter through the point are framed.  Over a marked
smooth family this is the condition of `framedPoint`.  One parameter decides it when the others
factor through it, and in a family of curves continuous in an arbitrary parameter, with a
continuous covector, it holds on an open set of points.

## Main definitions

* `TangleGeneral.Generation.IsFramedAt A y w`: framed height at a point of a set.

## Main results

* `TangleGeneral.Generation.heightData_mem_of_comp`: one parameter decides.
* `TangleGeneral.Generation.isFramedAt_iff_framedPoint`: the condition on smooth families.
* `TangleGeneral.Generation.isOpen_setOf_isFramedAt`: it is open in every continuous family.
-/

open Set Filter Canon.Bordism
open HigherBord (PBordSimplex Total)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- The height of a set of points is framed at one of them for a covector: so are the data of every
parameter in the set through the point. -/
def IsFramedAt (A : Set (Fin (k + 1) → ℝ)) (y w : Fin (k + 1) → ℝ) : Prop :=
  ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y → deriv c 0 ≠ 0 →
    (∀ᶠ t in 𝓝 0, c t ∈ A) → heightData c w ∈ framedHeightData

/-- The condition only sees the set near the point. -/
theorem IsFramedAt.congr_nhds {A A' : Set (Fin (k + 1) → ℝ)} {y w : Fin (k + 1) → ℝ}
    (h : IsFramedAt A y w) (hA : ∀ᶠ z in 𝓝 y, z ∈ A' → z ∈ A) : IsFramedAt A' y w :=
  fun c hc h0 hd hA' ↦ h c hc h0 hd <| by
    filter_upwards [hA', (h0 ▸ hc.continuousAt.tendsto).eventually hA] with t ht hzA
    exact hzA ht

/-- Parameters that factor through one with framed data have framed data. -/
theorem heightData_mem_of_comp {G c : ℝ → Fin (k + 1) → ℝ} {α : ℝ → ℝ} {w : Fin (k + 1) → ℝ}
    (hG : ContDiffAt ℝ ∞ G 0) (hα : ContDiffAt ℝ ∞ α 0) (hα0 : α 0 = 0) (hα1 : deriv α 0 ≠ 0)
    (he : c =ᶠ[𝓝 0] G ∘ α) (h : heightData G w ∈ framedHeightData) :
    heightData c w ∈ framedHeightData := by
  have hH : ContDiffAt ℝ ∞ (fun t ↦ G t (Fin.last k)) (α 0) := by
    rw [hα0]
    exact contDiffAt_pi.1 hG _
  have hHe : (fun t ↦ c t (Fin.last k)) =ᶠ[𝓝 0] (fun t ↦ G t (Fin.last k)) ∘ α :=
    he.mono fun t ht ↦ congrFun ht (Fin.last k)
  have h1 : heightDeriv c 1 = deriv α 0 * heightDeriv G 1 := by
    simp only [heightDeriv, iteratedDeriv_one]
    rw [hHe.deriv_eq, deriv_comp 0 (hH.differentiableAt (by simp))
      (hα.differentiableAt (by simp)), hα0, mul_comm]
  have hv : deriv c 0 = deriv α 0 • deriv G 0 := by
    rw [he.deriv_eq, ((hG.differentiableAt (by simp)).hasDerivAt.scomp_of_eq (0 : ℝ)
      (hα.differentiableAt (by simp)).hasDerivAt hα0.symm).deriv]
  by_cases hG1 : heightDeriv G 1 = 0
  swap
  · exact Or.inl (h1.trans_ne (mul_ne_zero hα1 hG1))
  have h2 : heightDeriv c 2 = deriv α 0 ^ 2 * heightDeriv G 2 := by
    rw [heightDeriv, heightDeriv, hHe.iteratedDeriv_eq 2, iteratedDeriv_comp_two
      (hH.of_le (by norm_cast)) (hα.of_le (by norm_cast)), hα0]
    rw [heightDeriv, iteratedDeriv_one] at hG1
    rw [hG1]
    ring
  have hwv : w ⬝ᵥ deriv c 0 = deriv α 0 * (w ⬝ᵥ deriv G 0) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have ha : 0 < deriv α 0 ^ 2 := by positivity
  rcases h with h | h | ⟨h, hw⟩ | h
  · exact absurd hG1 h
  · exact Or.inr (Or.inl ((mul_pos ha h).trans_eq h2.symm))
  · exact Or.inr (Or.inr (Or.inl ⟨h2.trans_lt (mul_neg_of_pos_of_neg ha h),
      hwv.trans_ne (mul_ne_zero hα1 hw)⟩))
  · obtain hs | hs | hs := lt_trichotomy (heightDeriv G 2) 0
    · exact Or.inr (Or.inr (Or.inl ⟨h2.trans_lt (mul_neg_of_pos_of_neg ha hs),
        hwv.trans_ne (mul_ne_zero hα1 fun h0 ↦ by simp [heightData, h0] at h)⟩))
    · have h3 : heightDeriv c 3 = deriv α 0 ^ 3 * heightDeriv G 3 := by
        rw [heightDeriv, heightDeriv, hHe.iteratedDeriv_eq 3, iteratedDeriv_comp_three
          (hH.of_le (by norm_cast)) (hα.of_le (by norm_cast)), hα0]
        rw [heightDeriv, iteratedDeriv_one] at hG1
        rw [heightDeriv] at hs
        rw [hG1, hs]
        ring
      refine Or.inr (Or.inr (Or.inr ?_))
      change 0 < heightDeriv c 3 * (w ⬝ᵥ deriv c 0)
      rw [h3, hwv, show deriv α 0 ^ 3 * heightDeriv G 3 * (deriv α 0 * (w ⬝ᵥ deriv G 0)) =
        (deriv α 0 ^ 2) ^ 2 * (heightDeriv G 3 * (w ⬝ᵥ deriv G 0)) by ring]
      exact mul_pos (pow_pos ha 2) h
    · exact Or.inr (Or.inl ((mul_pos ha hs).trans_eq h2.symm))

/-- **Over a smooth family** the condition is that of `framedPoint`. -/
theorem isFramedAt_iff_framedPoint {l : ℕ} {kk : Fin (k + 1) → ℕ}
    (σ : PBordSimplex 0 1 (k + 1) kk l) {x : Total 0 (k + 1) l} (hx : x ∈ σ.M)
    (w : Fin (k + 1) → ℝ) :
    IsFramedAt {y | ((x.1, y, x.2.2) : Total 0 (k + 1) l) ∈ σ.M} x.2.1 w ↔
      (IsHorizontal σ.M x → framedPoint σ.M x w) := by
  refine ⟨fun h ↦ ?_, fun h c hc h0 hd hA ↦ (heightData_mem_iff σ hx ⟨hc, h0, hd, hA⟩ w).2 h⟩
  obtain ⟨c, hc, -⟩ := exists_isCurveAt_factor σ hx
  exact (heightData_mem_iff σ hx hc w).1 (h c hc.1 hc.2 hc.3 hc.4)

section Family

variable {P : Type} [TopologicalSpace P] {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {O : Set (B × P)}

/-- The derivatives along the lines of one direction of a function smooth along the fibres are
continuous. -/
theorem continuousOn_iteratedDeriv_fibre_line (hO : IsOpen O) (v : B) (j : ℕ) :
    ∀ {f : B × P → ℝ}, IsSmoothAlongFibres f O →
      ContinuousOn (fun q ↦ iteratedDeriv j (fun t : ℝ ↦ f (q.1 + t • v, q.2)) 0) O := by
  induction j with
  | zero => exact fun {f} hf ↦ by simpa using hf.continuousOn
  | succ j ih =>
    intro f hf
    refine (ih ((hf.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ ℝ v))).congr
      fun q hq ↦ ?_
    have hl : Continuous fun t : ℝ ↦ (q.1 + t • v, q.2) := by fun_prop
    have he : deriv (fun t : ℝ ↦ f (q.1 + t • v, q.2)) =ᶠ[𝓝 0]
        fun t ↦ fibreDeriv f (q.1 + t • v, q.2) v := by
      filter_upwards [hl.continuousAt.eventually (hO.mem_nhds
        (show (q.1 + (0 : ℝ) • v, q.2) ∈ O by simpa using hq))] with t ht
      have hd : HasDerivAt (fun t : ℝ ↦ q.1 + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add q.1
      exact (HasFDerivAt.comp_hasDerivAt (l := fun e ↦ f (e, q.2)) t (hf.hasFDerivAt ht) hd).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq j]
    rfl

end Family

/-- **Framed heights are open in continuous families of curves.** In a family of curves in `k + 1`
coordinates over any space of parameters, with a continuous covector at its points, the points
with framed height form an open set. -/
theorem isOpen_setOf_isFramedAt {P : Type} [TopologicalSpace P]
    {S : Set ((Fin (k + 1) → ℝ) × P)} (hS : IsFibrewiseSubmanifold 1 S)
    {w : S → Fin (k + 1) → ℝ} (hw : Continuous w) :
    IsOpen {p : S | IsFramedAt {y | (y, p.1.2) ∈ S} p.1.1 (w p)} := by
  refine isOpen_iff_mem_nhds.2 fun p₀ hp₀ ↦ ?_
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p₀.1.2) ∈ S} p₀.1.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin (k + 1) → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ := hS.exists_graph p₀.2 rfl π hπ
  obtain ⟨v, hv0, hv⟩ :=
    (finrank_eq_one_iff' (K := ℝ)).1 (hS.finrank_span_tangentConeAt p₀.2 : Module.finrank ℝ T = 1)
  choose φ hφ using hv
  let G : S → ℝ → Fin (k + 1) → ℝ := fun p t ↦ sec (π p.1.1 + t • v, p.1.2)
  let b : S → T × P := fun p ↦ (π p.1.1, p.1.2)
  have hb : Continuous b := by fun_prop
  let Y : Set S := Subtype.val ⁻¹' W
  have hY : IsOpen Y := hW.preimage continuous_subtype_val
  have hYO : ∀ p ∈ Y, b p ∈ O ∧ sec (b p) = p.1.1 := fun p hp ↦ huniq p.1 hp p.2
  have hG : ∀ p ∈ Y, ContDiffAt ℝ ∞ (G p) 0 ∧ G p 0 = p.1.1 ∧ deriv (G p) 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, (G p t, p.1.2) ∈ S := fun p hp ↦ by
    have hl : ContDiff ℝ ∞ fun t : ℝ ↦ π p.1.1 + t • v := by fun_prop
    have hmem : (π p.1.1 + (0 : ℝ) • v, p.1.2) ∈ O := by simpa [b] using (hYO p hp).1
    have hc : ContDiffAt ℝ ∞ (G p) 0 :=
      ContDiffAt.comp (g := fun e ↦ sec (e, p.1.2)) (0 : ℝ) (hsec.1 _ hmem) hl.contDiffAt
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (π p.1.1 + t • v, p.1.2) ∈ O :=
      ((hl.continuous.prodMk continuous_const).continuousAt).eventually (hO.mem_nhds hmem)
    refine ⟨hc, by simpa [G, b] using (hYO p hp).2, fun h0 ↦ ?_,
      hev.mono fun t ht ↦ (hval _ ht).1⟩
    have he : (fun t ↦ π (G p t)) =ᶠ[𝓝 0] fun t ↦ π p.1.1 + t • v :=
      hev.mono fun t ht ↦ (hval _ ht).2
    have h₁ := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc.differentiableAt (by simp)).hasDerivAt
    have h₂ : HasDerivAt (fun t : ℝ ↦ π p.1.1 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (π p.1.1)
    rw [h0, map_zero] at h₁
    exact hv0 (((h₂.congr_of_eventuallyEq he).unique h₁))
  have hdata : ContinuousOn (fun p ↦ heightData (G p) (w p)) Y := by
    have hj : ∀ j, ∀ a, ContinuousOn
        (fun p ↦ iteratedDeriv j (fun t ↦ G p t a) 0) Y := fun j a ↦ by
      have h := (continuousOn_iteratedDeriv_fibre_line hO v j
        (hsec.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) a))).comp
          hb.continuousOn fun p hp ↦ (hYO p hp).1
      exact h
    simp only [heightData, heightDeriv, dotProduct]
    refine ContinuousOn.prodMk (hj 1 (Fin.last k))
      (ContinuousOn.prodMk (hj 2 (Fin.last k)) (ContinuousOn.prodMk (hj 3 (Fin.last k)) ?_))
    refine continuousOn_finsetSum _ fun a _ ↦
      ((continuous_apply a).comp hw).continuousOn.mul ((hj 1 a).congr fun p hp ↦ ?_)
    simp only [iteratedDeriv_one]
    exact ((hasDerivAt_pi.1 ((hG p hp).1.differentiableAt (by simp)).hasDerivAt) a).deriv.symm
  refine mem_of_superset ((hdata.isOpen_inter_preimage hY isOpen_framedHeightData).mem_nhds
    ⟨hpW, hp₀ _ (hG p₀ hpW).1 (hG p₀ hpW).2.1 (hG p₀ hpW).2.2.1 (hG p₀ hpW).2.2.2⟩) ?_
  intro p hp c hc h0 hd hA
  -- another parameter factors through the line of the chart
  have hcd := (hc.differentiableAt (by simp)).hasDerivAt
  let φL : T →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := φ
      map_add' := fun x y ↦ smul_left_injective ℝ hv0 <| by simp [add_smul, hφ]
      map_smul' := fun a x ↦ smul_left_injective ℝ hv0 <| by simp [mul_smul, hφ] }
  let α : ℝ → ℝ := fun t ↦ φL (π (c t) - π p.1.1)
  have hα : ContDiffAt ℝ ∞ α 0 :=
    φL.contDiff.contDiffAt.comp (0 : ℝ) ((π.contDiff.contDiffAt.comp (0 : ℝ) hc).sub
      contDiffAt_const)
  have hα0 : α 0 = 0 := by simp [α, h0]
  have he : c =ᶠ[𝓝 0] G p ∘ α := by
    have hW' : ∀ᶠ t in 𝓝 (0 : ℝ), (c t, p.1.2) ∈ W :=
      (hc.continuousAt.prodMk continuousAt_const).eventually (hW.mem_nhds
        (show (c 0, p.1.2) ∈ W by rw [h0]; exact hp.1))
    filter_upwards [hA, hW'] with t ht htW
    change c t = sec (π p.1.1 + φ (π (c t) - π p.1.1) • v, p.1.2)
    rw [hφ, add_sub_cancel]
    exact (huniq _ htW ht).2.symm
  refine heightData_mem_of_comp (hG p hp.1).1 hα hα0 (fun h1 ↦ hd ?_) he hp.2
  rw [he.deriv_eq, (((hG p hp.1).1.differentiableAt (by simp)).hasDerivAt.scomp_of_eq (0 : ℝ)
    (hα.differentiableAt (by simp)).hasDerivAt hα0.symm).deriv, h1, zero_smul]

end TangleGeneral.Generation
