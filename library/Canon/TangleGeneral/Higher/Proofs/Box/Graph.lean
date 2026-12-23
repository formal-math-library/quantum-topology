import Canon.TangleGeneral.Generation.Proofs.Box.Graph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Families of tangles that are graphs over moving planes

Near a point a family of `n`-dimensional tangles in `ℝ^(k+n)` is a graph over a plane: with a
linear map `u x` to `ℝ^n` for every parameter `x`, the member over `x` consists of the points
`sheet (τ, x)`, whose image under `u x` is `τ`.  Such a graph has local equations, and its tangent
planes are the images of the differentials in `τ`, which are sections of `u x`.

## Main definitions

* `TangleGeneral.Higher.Graph k n l`: the graphs over moving planes.
* `TangleGeneral.Higher.Graph.param`, `Graph.tangentMap`, `Graph.carrier`.

## Main statements

* `TangleGeneral.Higher.Graph.exists_equation`: local equations and their kernels.
-/

open Filter Module Set ContinuousLinearMap
open TangleGeneral.Generation (exists_contDiff_eventuallyEq)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

/-- A family of tangles in `ℝ^(k+n)` given as a graph over a moving plane: a linear map to `ℝ^n`
for each parameter and a sheet of points with prescribed image under this map. -/
structure Graph (k n l : ℕ) where
  /-- The coordinates of the plane at each parameter. -/
  u : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin n → ℝ)
  /-- The point at given coordinates and parameter. -/
  sheet : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The coordinates and parameters at which the graph is given. -/
  dom : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ))
  /-- The coordinates depend smoothly on the parameter. -/
  smooth_u : ContDiff ℝ ∞ u
  /-- The coordinates and parameters form an open set. -/
  isOpen_dom : IsOpen dom
  /-- The points depend smoothly on the coordinates and the parameter. -/
  smooth_sheet : ContDiffOn ℝ ∞ sheet dom
  /-- A point has its coordinates. -/
  pairing : ∀ q ∈ dom, u q.2 (sheet q) = q.1

namespace Graph

variable {k n l : ℕ} (g : Graph k n l)

/-- The coordinates of a point over a parameter. -/
def param (p : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)) : (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
  (g.u p.2 p.1, p.2)

/-- The points on the graph. -/
def carrier : Set ((Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)) :=
  {p | g.param p ∈ g.dom ∧ p.1 = g.sheet (g.param p)}

/-- The differential of the sheet along the plane. -/
def tangentMap (q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)) : (Fin n → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  (fderiv ℝ g.sheet q).comp (inl ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ))

/-- A point of the sheet has its coordinates. -/
theorem param_sheet {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    g.param (g.sheet q, q.2) = q :=
  Prod.ext (g.pairing q hq) rfl

/-- A point of the sheet is on the graph. -/
theorem sheet_mem_carrier {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    (g.sheet q, q.2) ∈ g.carrier := by
  rw [carrier, mem_ofPred_eq, g.param_sheet hq]
  exact ⟨hq, rfl⟩

/-- The coordinates are smooth. -/
theorem contDiff_param : ContDiff ℝ ∞ g.param :=
  ((g.smooth_u.comp contDiff_snd).clm_apply contDiff_fst).prodMk contDiff_snd

/-- The sheet is differentiable. -/
theorem differentiableAt_sheet {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    DifferentiableAt ℝ g.sheet q :=
  (g.smooth_sheet.contDiffAt (g.isOpen_dom.mem_nhds hq)).differentiableAt (by simp)

/-- The differential along the plane is continuous. -/
theorem continuousOn_tangentMap : ContinuousOn g.tangentMap g.dom :=
  (g.smooth_sheet.continuousOn_fderiv_of_isOpen g.isOpen_dom (by simp)).clm_comp continuousOn_const

/-- The derivative of the coordinates. -/
theorem fderiv_param_apply (p v : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)) :
    fderiv ℝ g.param p v = (fderiv ℝ g.u p.2 v.2 p.1 + g.u p.2 v.1, v.2) := by
  have h : HasFDerivAt g.param _ p :=
    (((g.smooth_u.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd).clm_apply
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  simp [add_comm]

/-- The coordinates of the derivative of the sheet. -/
theorem pairing_fderiv {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom)
    (a : (Fin n → ℝ) × (Fin (l + 1) → ℝ)) :
    fderiv ℝ g.u q.2 a.2 (g.sheet q) + g.u q.2 (fderiv ℝ g.sheet q a) = a.1 := by
  have hev : (fun r => g.u r.2 (g.sheet r)) =ᶠ[𝓝 q] Prod.fst :=
    Filter.eventuallyEq_of_mem (g.isOpen_dom.mem_nhds hq) g.pairing
  have h : HasFDerivAt (fun r => g.u r.2 (g.sheet r)) _ q :=
    (((g.smooth_u.differentiable (by simp) q.2).hasFDerivAt).comp q hasFDerivAt_snd).clm_apply
      (g.differentiableAt_sheet hq).hasFDerivAt
  have he := DFunLike.congr_fun (h.unique (hasFDerivAt_fst.congr_of_eventuallyEq hev)) a
  simpa [add_comm] using he

/-- The differential along the plane is a section of the coordinates. -/
theorem u_tangentMap {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) (a : Fin n → ℝ) :
    g.u q.2 (g.tangentMap q a) = a := by
  simpa [tangentMap] using g.pairing_fderiv hq (a, 0)

/-- The differential along the plane is injective. -/
theorem injective_tangentMap {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    Function.Injective (g.tangentMap q) :=
  Function.LeftInverse.injective (g := g.u q.2) (g.u_tangentMap hq)

/-- A linear map to `ℝ^k` that completes the coordinates to a bijection. -/
theorem exists_completion {p : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)} (hp : g.param p ∈ g.dom) :
    ∃ P : (Fin (k + n) → ℝ) →L[ℝ] Fin k → ℝ, Function.Injective (P.prod (g.u p.2)) ∧
      ∀ w, ∃ t, P t = w ∧ g.u p.2 t = 0 := by
  have hsec : ∀ a, g.u p.2 (g.tangentMap (g.param p) a) = a := g.u_tangentMap hp
  let K := LinearMap.ker (g.u p.2).toLinearMap
  have hK : finrank ℝ K = finrank ℝ (Fin k → ℝ) := by
    have h := (g.u p.2).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (fun a => ⟨_, hsec a⟩)] at h
    simp only [finrank_top, finrank_fin_fun] at h ⊢
    change n + finrank ℝ K = k + n at h
    omega
  let e : K ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.ofFinrankEq hK
  let π : (Fin (k + n) → ℝ) →L[ℝ] K :=
    ((ContinuousLinearMap.id ℝ _) - (g.tangentMap (g.param p)).comp (g.u p.2)).codRestrict K
      fun w => by simp [K, hsec]
  refine ⟨(e : K →L[ℝ] (Fin k → ℝ)).comp π, (injective_iff_map_eq_zero _).2 fun w hw => ?_,
    fun w => ⟨e.symm w, ?_, (e.symm w).2⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 hw
    have h₃ : π w = 0 := e.injective (h₁.trans (map_zero e).symm)
    have h₄ : g.u p.2 w = 0 := h₂
    simpa [π, h₄] using congrArg Subtype.val h₃
  · have h : π (e.symm w).1 = e.symm w := Subtype.ext (by
      have : g.u p.2 (e.symm w).1 = 0 := (e.symm w).2
      simp [π, this])
    simp [h]

/-- **Local equations of a graph**: near each of its points it is the zero set of a smooth map to
`ℝ^k` whose derivative is onto along the space directions and kills exactly the derivatives of
the sheet. -/
theorem exists_equation {p : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)} (hp : p ∈ g.carrier) :
    ∃ (F : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → Fin k → ℝ)
      (V : Set ((Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ))),
      ContDiff ℝ ∞ F ∧ IsOpen V ∧ p ∈ V ∧ g.carrier ∩ V = F ⁻¹' {0} ∩ V ∧
      (∀ w, ∃ t, fderiv ℝ F p (t, 0) = w) ∧
      ∀ v, fderiv ℝ F p v = 0 ↔ ∃ a, v.1 = fderiv ℝ g.sheet (g.param p) (a, v.2) := by
  obtain ⟨hpd, hpc⟩ := hp
  obtain ⟨P, hP, hPs⟩ := g.exists_completion hpd
  set O : Set ((Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)) := g.param ⁻¹' g.dom
  have hO : IsOpen O := g.isOpen_dom.preimage g.contDiff_param.continuous
  have hG : ContDiffOn ℝ ∞ (fun r => P (r.1 - g.sheet (g.param r))) O :=
    P.contDiff.comp_contDiffOn (contDiff_fst.contDiffOn.sub
      (g.smooth_sheet.comp g.contDiff_param.contDiffOn fun r hr => hr))
  obtain ⟨F, hF, hFG⟩ := exists_contDiff_eventuallyEq hG hO hpd
  obtain ⟨V, hVev, hVo, hpV⟩ := eventually_nhds_iff.1 hFG
  have hinj : IsOpen {r : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) |
      Function.Injective (P.prod (g.u r.2))} := by
    have hc : Continuous fun r : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) =>
        ((inl ℝ (Fin k → ℝ) (Fin n → ℝ)).comp P : (Fin (k + n) → ℝ) →L[ℝ] _) +
          (inr ℝ (Fin k → ℝ) (Fin n → ℝ)).comp (g.u r.2) :=
      continuous_const.add (continuous_const.clm_comp (g.smooth_u.continuous.comp continuous_snd))
    have he : ∀ r : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ), P.prod (g.u r.2) =
        (inl ℝ (Fin k → ℝ) (Fin n → ℝ)).comp P + (inr ℝ (Fin k → ℝ) (Fin n → ℝ)).comp (g.u r.2) :=
      fun r => ContinuousLinearMap.ext fun w => by simp
    simp only [he]
    exact ContinuousLinearMap.isOpen_injective.preimage hc
  have hd : ∀ v, fderiv ℝ F p v =
      P (v.1 - fderiv ℝ g.sheet (g.param p) (fderiv ℝ g.param p v)) := by
    intro v
    have h : HasFDerivAt (fun r => P (r.1 - g.sheet (g.param r)))
        (P.comp (ContinuousLinearMap.fst ℝ _ _ -
          (fderiv ℝ g.sheet (g.param p)).comp (fderiv ℝ g.param p))) p :=
      P.hasFDerivAt.comp p (hasFDerivAt_fst.sub ((g.differentiableAt_sheet hpd).hasFDerivAt.comp p
        (g.contDiff_param.differentiable (by simp) p).hasFDerivAt))
    rw [(h.congr_of_eventuallyEq hFG).fderiv]
    rfl
  refine ⟨F, V ∩ O ∩ {r | Function.Injective (P.prod (g.u r.2))}, hF, (hVo.inter hO).inter hinj,
    ⟨⟨hpV, hpd⟩, hP⟩, ?_, fun w => ?_, fun v => ?_⟩
  · ext r
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hr, ⟨hrV, hrO⟩, hru⟩ => ⟨?_, ⟨hrV, hrO⟩, hru⟩,
      fun ⟨hr, ⟨hrV, hrO⟩, hru⟩ => ⟨⟨hrO, ?_⟩, ⟨hrV, hrO⟩, hru⟩⟩
    · rw [hVev r hrV]
      exact (congrArg P (sub_eq_zero.2 hr.2)).trans (map_zero P)
    · rw [hVev r hrV] at hr
      refine sub_eq_zero.1 ((injective_iff_map_eq_zero _).1 hru _ (Prod.ext hr ?_))
      change g.u r.2 (r.1 - g.sheet (g.param r)) = 0
      rw [map_sub, show g.u r.2 = g.u (g.param r).2 from rfl, g.pairing _ hrO]
      exact sub_self _
  · obtain ⟨t, ht, hut⟩ := hPs w
    refine ⟨t, ?_⟩
    rw [hd, fderiv_param_apply]
    have h0 : ((0 : Fin n → ℝ), (0 : Fin (l + 1) → ℝ)) = 0 := rfl
    simp [hut, ht, h0]
  · rw [hd]
    have key := g.pairing_fderiv hpd
    constructor
    · intro h
      refine ⟨(fderiv ℝ g.param p v).1, sub_eq_zero.1 ((injective_iff_map_eq_zero _).1 hP _
        (Prod.ext ?_ ?_))⟩
      · rw [fderiv_param_apply] at h ⊢
        exact h
      · have := key ((fderiv ℝ g.param p v).1, v.2)
        rw [← hpc] at this
        simp only [fderiv_param_apply, param] at this ⊢
        change g.u p.2 (v.1 - _) = 0
        rw [map_sub, sub_eq_zero]
        exact (add_left_cancel this).symm
    · rintro ⟨a, ha⟩
      have h1 := key (a, v.2)
      rw [← hpc, ← ha] at h1
      have h2 : fderiv ℝ g.param p v = (a, v.2) := by
        rw [fderiv_param_apply]
        exact Prod.ext h1 rfl
      rw [h2, ← ha, sub_self, map_zero]

end Graph

end TangleGeneral.Higher
