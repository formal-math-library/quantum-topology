import Canon.TangleGeneral.Higher.Proofs.Birth.AlongRows
import Canon.TangleGeneral.Higher.Proofs.Birth.DataMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegPoints
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraph
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift
import Canon.TangleGeneral.Higher.Proofs.Pairs.StartEnd

/-!
# The plane and the form at a point of the axis of a member

At a point of the axis of a member the horizontal velocities of all charts have one image, the
plane, and the Hessians of their heights give one form on it.  Read on all horizontal coordinates
through the orthogonal projection these depend on the member and the point alone, so they commute
with the maps of vertices, and along an inflection they are smooth in the parameter.

## Main definitions

* `TangleGeneral.Higher.axisRead p φ X w`: the horizontal velocity of a chart on the axis.
* `TangleGeneral.Higher.memberAxisPlane`, `memberAxisForm`: **the plane and the form.**

## Main results

* `TangleGeneral.Higher.IsBirthChart.memberAxisPlane_eq`, `memberAxisForm_eq`: **every chart gives
  them.**
* `TangleGeneral.Higher.HasMemberCharts.isSmooth_inflectionPlane`, `isSmooth_inflectionForm`:
  **they are smooth along the inflection.**
-/

open Set Filter Function Matrix HigherBord
open CobordismGeneral (axisRestriction single_eq_smul)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The horizontal velocity of a parametrisation at a point of the axis. -/
def axisRead (p : Fin (n + 1))
    (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ) (X : ℝ)
    (w : Fin (l + 1) → ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  (horizontal k n).comp (fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single p X))

/-- The plane of a velocity: the orthogonal projection onto its image. -/
def velocityPlane (E : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :
    (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  E.comp (leftInverse E)

/-- A form on the coordinates read on all horizontal coordinates through a velocity. -/
def velocityForm (E : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  fun a b ↦ B (leftInverse E (Pi.single a 1)) (leftInverse E (Pi.single b 1))

/-- Its values. -/
theorem dotProduct_velocityForm_mulVec (E : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (u v : Fin (k + n) → ℝ) :
    u ⬝ᵥ velocityForm E B *ᵥ v = B (leftInverse E u) (leftInverse E v) := by
  conv_rhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum,
    dotProduct, mulVec, velocityForm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **The plane fixes the image alone.** -/
theorem velocityPlane_eq_self_iff {E : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hE : Injective E) (y : Fin (k + n) → ℝ) : velocityPlane E y = y ↔ ∃ v, E v = y := by
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨v, rfl⟩
  rw [velocityPlane, ContinuousLinearMap.comp_apply, leftInverse_apply hE]

/-- It is idempotent. -/
theorem velocityPlane_idem {E : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hE : Injective E)
    (y : Fin (k + n) → ℝ) : velocityPlane E (velocityPlane E y) = velocityPlane E y :=
  (velocityPlane_eq_self_iff hE _).2 ⟨_, rfl⟩

/-- It has rank `n + 1`. -/
theorem finrank_range_velocityPlane {E : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hE : Injective E) :
    Module.finrank ℝ (LinearMap.range (velocityPlane E).toLinearMap) = n + 1 := by
  have h : LinearMap.range (velocityPlane E).toLinearMap = LinearMap.range E.toLinearMap := by
    ext y
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨_, hz⟩, fun hy ↦ ⟨y, (velocityPlane_eq_self_iff hE y).2 hy⟩⟩
  rw [h, LinearMap.finrank_range_of_inj (f := E.toLinearMap) hE, Module.finrank_fin_fun]

open Classical in
/-- **The plane of a member at a point of its axis**, zero where it has no chart. -/
def memberAxisPlane (p : Fin (n + 1)) (M₀ : Set (Total 0 (k + (n + 1)) 0)) (X : ℝ) :
    (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  if h : ∃ c : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) ×
      ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ) ×
      ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) × (ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ),
      IsBirthChart p M₀ c.1 c.2.1 c.2.2.1 c.2.2.2
  then velocityPlane (axisRead p h.choose.2.1 X pointParam) else 0

open Classical in
/-- **The form of a member at a point of its axis**: the Hessian of the height on the plane. -/
def memberAxisForm (p : Fin (n + 1)) (M₀ : Set (Total 0 (k + (n + 1)) 0)) (X : ℝ) :
    Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  if h : ∃ c : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) ×
      ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ) ×
      ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) × (ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ),
      IsBirthChart p M₀ c.1 c.2.1 c.2.2.1 c.2.2.2
  then velocityForm (axisRead p h.choose.2.1 X pointParam)
    (fderiv ℝ (fderiv ℝ fun y ↦ h.choose.2.2.1 (y, pointParam)) (Pi.single p X))
  else 0

variable {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} {X : ℝ}

/-- **The horizontal velocity on the axis is injective.** -/
theorem IsBirthChart.injective_axisRead (hn : 1 ≤ n) (h : IsBirthChart p M dom φ F sh)
    {w : Fin (l + 1) → ℝ} (hx : (Pi.single p X, w) ∈ dom) : Injective (axisRead p φ X w) := by
  set D := fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single p X)
  have hd : HasFDerivAt (fun y ↦ φ (y, w)) D (Pi.single p X) :=
    ((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hh : ∀ a : Fin (k + n), D v a.castSucc = 0 := fun a ↦ congrFun hv a
  have hev := h.eventually_mem hx
  let π : Fin (k + (n + 1)) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ := fun a ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) a
  have hvp : v p = 0 := by
    have e := DFunLike.congr_fun (((π (axisDir k n)).hasFDerivAt.comp _ hd).unique
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt
        |>.congr_of_eventuallyEq (hev.mono fun y hy ↦ h.part_axisDir hn hy))) v
    exact e.symm.trans (hh ⟨k + n - 1, by omega⟩)
  have hlast : D v (Fin.last (k + n)) = fderiv ℝ (fun y ↦ F (y, w)) (Pi.single p X) v := by
    refine DFunLike.congr_fun (((π (Fin.last (k + n))).hasFDerivAt.comp _ hd).unique
      (((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) _).hasFDerivAt.congr_of_eventuallyEq
          (hev.mono fun y hy ↦ h.last_eq _ hy))) v
  refine h.injective_fderiv _ hx (?_ : D v = D 0)
  rw [map_zero]
  funext a
  induction a using Fin.lastCases with
  | last => exact hlast.trans ((h.isAxisFunction w).axis X v hvp)
  | cast a => exact hh a

variable {K : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {s : ExtSimplex l}

/-- A chart of a part and the chosen chart of the member give one plane and one form. -/
private theorem exists_axis_eq (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hM : M ⊆ σ.M)
    (h : IsBirthChart p M dom φ F sh) (hx : (Pi.single p X, s.1) ∈ dom) :
    memberAxisPlane p (memberOverPoint σ.M s) X = velocityPlane (axisRead p φ X s.1) ∧
      memberAxisForm p (memberOverPoint σ.M s) X = velocityForm (axisRead p φ X s.1)
        (fderiv ℝ (fderiv ℝ fun y ↦ F (y, s.1)) (Pi.single p X)) := by
  obtain ⟨D, ψ, G, sg, g⟩ := hc s
  have hex : ∃ c : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) ×
      ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ) ×
      ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) × (ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ),
      IsBirthChart p (memberOverPoint σ.M s) c.1 c.2.1 c.2.2.1 c.2.2.2 := ⟨(D, ψ, G, sg), g⟩
  rw [memberAxisPlane, dif_pos hex, memberAxisForm, dif_pos hex]
  obtain ⟨L, hL, -, hLv, hLH⟩ := h.exists_crossMap hn hM hex.choose_spec hx
  set E := axisRead p φ X s.1
  set E' := axisRead p hex.choose.2.1 X pointParam
  have hE : Injective E := h.injective_axisRead hn hx
  have hE' : ∀ v, E' (L v) = E v := fun v ↦ congrArg (horizontal k n) (hLv v)
  have hsurj : Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) hL
  have hE'inj : Injective E' := fun a b e ↦ by
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    rw [hE', hE'] at e
    rw [hE e]
  have hrange : LinearMap.range E.toLinearMap = LinearMap.range E'.toLinearMap := by
    ext y
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨L v, (hE' v).trans hv⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hsurj v
    exact ⟨v, (hE' v).symm.trans hv⟩
  have hP : velocityPlane E' = velocityPlane E := (comp_leftInverse_congr hE hE'inj hrange).symm
  have hleft : ∀ u, L (leftInverse E u) = leftInverse E' u := fun u ↦ hE'inj <| by
    rw [hE']
    exact (DFunLike.congr_fun hP u).symm
  refine ⟨hP, Matrix.ext fun a b ↦ ?_⟩
  show _ = fderiv ℝ (fderiv ℝ fun y ↦ F (y, s.1)) (Pi.single p X) _ _
  rw [hLH, hleft, hleft]
  rfl

/-- **Every chart of a part gives the plane.** -/
theorem IsBirthChart.memberAxisPlane_eq (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hM : M ⊆ σ.M)
    (h : IsBirthChart p M dom φ F sh) (hx : (Pi.single p X, s.1) ∈ dom) :
    memberAxisPlane p (memberOverPoint σ.M s) X = velocityPlane (axisRead p φ X s.1) :=
  (exists_axis_eq hn hc hM h hx).1

/-- **Every chart of a part gives the form.** -/
theorem IsBirthChart.memberAxisForm_eq (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hM : M ⊆ σ.M)
    (h : IsBirthChart p M dom φ F sh) (hx : (Pi.single p X, s.1) ∈ dom) :
    memberAxisForm p (memberOverPoint σ.M s) X = velocityForm (axisRead p φ X s.1)
      (fderiv ℝ (fderiv ℝ fun y ↦ F (y, s.1)) (Pi.single p X)) :=
  (exists_axis_eq hn hc hM h hx).2

namespace HasMemberCharts

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hex : ∀ s, ∃ X, IsFoldInflection σ s X)
include hn hc hex

/-- Near each parameter the velocity and the Hessian at the inflection of a chart are smooth. -/
private theorem exists_local (s : ExtSimplex l) :
    ∃ (E : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
      (B : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ),
      ContDiffAt ℝ ∞ E s.1 ∧ ContDiffAt ℝ ∞ B s.1 ∧ Injective (E s.1) ∧
        ∀ᶠ t in 𝓝 s, memberAxisPlane p (memberOverPoint σ.M t) (foldInflection σ t) =
            velocityPlane (E t.1) ∧
          memberAxisForm p (memberOverPoint σ.M t) (foldInflection σ t) =
            velocityForm (E t.1) (B t.1) := by
  obtain ⟨M, dom, φ, F, sh, hM, h, hs⟩ := hc.exists_inflectionChart hn hex s
  have hO := h.isOpen_inflectionParams.mem_nhds hs
  have hmem := (h.axisInflection_spec hs).1
  have hζ := h.contDiffOn_axisInflection.contDiffAt hO
  have hι : ContDiffAt ℝ ∞ (fun w ↦ ((Pi.single p (axisInflection p F w), w) :
      (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))) s.1 :=
    ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).contDiffAt.comp _ hζ).prodMk
      contDiffAt_id
  have hv : ContDiffAt ℝ ∞ (fun w ↦ sheetVelocity φ (Pi.single p (axisInflection p F w), w)) s.1 :=
    ContDiffAt.comp (g := sheetVelocity φ)
      (f := fun w ↦ ((Pi.single p (axisInflection p F w), w) :
        (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))) s.1
      (((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hmem)).fderiv_right le_rfl).clm_comp
        contDiffAt_const) hι
  have h₁ : ContDiff ℝ ∞ fun z : (ℝ × (Fin (l + 1) → ℝ)) × (Fin (n + 1) → ℝ) ↦
      fderiv ℝ (fun x ↦ F (x, z.1.2)) z.2 :=
    ContDiff.fderiv
      (f := fun (z : (ℝ × (Fin (l + 1) → ℝ)) × (Fin (n + 1) → ℝ)) x ↦ F (x, z.1.2))
      (h.contDiff_height.comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst).snd))
      contDiff_snd le_rfl
  have h₂ : ContDiff ℝ ∞ fun z : ℝ × (Fin (l + 1) → ℝ) ↦
      fderiv ℝ (fderiv ℝ fun x ↦ F (x, z.2)) (Pi.single p z.1) :=
    ContDiff.fderiv (f := fun (z : ℝ × (Fin (l + 1) → ℝ)) y ↦ fderiv ℝ (fun x ↦ F (x, z.2)) y) h₁
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).comp contDiff_fst) le_rfl
  refine ⟨fun w ↦ (horizontal k n).comp
      (sheetVelocity φ (Pi.single p (axisInflection p F w), w)), _, contDiffAt_const.clm_comp hv,
    h₂.contDiffAt.comp s.1 (hζ.prodMk contDiffAt_id), ?_, ?_⟩
  · simp only [h.sheetVelocity_eq_fderiv hmem]
    exact h.injective_axisRead hn hmem
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hO] with t ht
  have ht' := (h.axisInflection_spec ht).1
  rw [(h.foldInflection_eq_axisInflection hn hc hM ht).2, h.memberAxisPlane_eq hn hc hM ht',
    h.memberAxisForm_eq hn hc hM ht', h.sheetVelocity_eq_fderiv ht']
  exact ⟨rfl, rfl⟩

/-- **The plane is smooth along the inflection.** -/
theorem isSmooth_inflectionPlane :
    ExtSimplex.IsSmooth fun s ↦ memberAxisPlane p (memberOverPoint σ.M s) (foldInflection σ s) :=
  isSmooth_of_contDiffAt fun s ↦ by
    obtain ⟨E, B, hE, -, hinj, hev⟩ := exists_local hn hc hex s
    exact ⟨fun w ↦ velocityPlane (E w),
      hE.clm_comp ((contDiffAt_leftInverse hinj).comp s.1 hE),
      hev.mono fun t ht ↦ ht.1.symm⟩

/-- **The form is smooth along the inflection.** -/
theorem isSmooth_inflectionForm (a b : Fin (k + n)) :
    ExtSimplex.IsSmooth fun s ↦
      memberAxisForm p (memberOverPoint σ.M s) (foldInflection σ s) a b :=
  isSmooth_of_contDiffAt fun s ↦ by
    obtain ⟨E, B, hE, hB, hinj, hev⟩ := exists_local hn hc hex s
    have hl := (contDiffAt_leftInverse hinj).comp s.1 hE
    exact ⟨fun w ↦ velocityForm (E w) (B w) a b,
      (hB.clm_apply (hl.clm_apply contDiffAt_const)).clm_apply (hl.clm_apply contDiffAt_const),
      hev.mono fun t ht ↦ by rw [ht.2]⟩

end HasMemberCharts

end TangleGeneral.Higher
