import Canon.TangleGeneral.Generation.Proofs.Pair.BentCurve
import Canon.TangleGeneral.Generation.Proofs.StepLocal.ForwardWindow
import Canon.TangleGeneral.Generation.Proofs.StepLocal.InflectionPoints
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairBoxes

/-!
# Pair members persist in smaller boxes

Let a member of a family of curves with marks be a pair member in a box over which the family is
closed.  Then the nearby members are pair members in each smaller box: there they are connected,
as one covector stays a coordinate on them and their height has no level point outside the gap,
they are bent and have an inflection in the gap.

## Main results

* `TangleGeneral.Generation.eventually_isPairMember_inter_box`: the nearby pair members.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}
  {W : (Fin (k + 1) → ℝ) × P → Fin (k + 1) → ℝ}

/-- What holds near the points of a member in a compact set over which a family is closed holds
on the nearby members there. -/
theorem eventually_forall_fibreSet {B : Set ((Fin (k + 1) → ℝ) × P)} (hB : IsOpen B)
    (hcl : closure S ∩ B ⊆ S) {x : P} {C : Set (Fin (k + 1) → ℝ)} (hC : IsCompact C)
    (hCB : ∀ y ∈ C, (y, x) ∈ B) {R : (Fin (k + 1) → ℝ) × P → Prop}
    (hR : ∀ y ∈ C, (y, x) ∈ S → ∀ᶠ p in 𝓝 (y, x), p ∈ S → R p) :
    ∀ᶠ s in 𝓝 x, ∀ y ∈ C, (y, s) ∈ S → R (y, s) := by
  refine hC.eventually_forall_of_forall_eventually fun y hy ↦ ?_
  refine (continuous_swap.continuousAt (x := ((x, y) : P × (Fin (k + 1) → ℝ)))).eventually
    (p := fun p ↦ p ∈ S → R p) ?_
  by_cases h : (y, x) ∈ S
  · exact hR y hy h
  · exact ((hB.sdiff isClosed_closure).eventually_mem
      ⟨hCB y hy, fun h' ↦ h (hcl ⟨h', hCB y hy⟩)⟩).mono fun p hp hpS ↦
        absurd (subset_closure hpS) hp.2

/-- Near a parameter a family closed in an open set meets a compact set of it compactly. -/
theorem eventually_isCompact_inter_fibreSet {B : Set ((Fin (k + 1) → ℝ) × P)} (hB : IsOpen B)
    (hcl : closure S ∩ B ⊆ S) {x : P} {C : Set (Fin (k + 1) → ℝ)} (hC : IsCompact C)
    (hCB : ∀ y ∈ C, (y, x) ∈ B) : ∀ᶠ s in 𝓝 x, IsCompact (C ∩ fibreSet S s) :=
  (hC.eventually_forall_of_forall_eventually (P := fun s y ↦ (y, s) ∈ B) fun y hy ↦
    (continuous_swap.continuousAt (x := ((x, y) : P × (Fin (k + 1) → ℝ)))).eventually
      (hB.eventually_mem (hCB y hy))).mono fun s hs ↦ by
    have e : C ∩ fibreSet S s = C ∩ (fun y ↦ (y, s)) ⁻¹' closure S := Set.ext fun y ↦
      ⟨fun h ↦ ⟨h.1, subset_closure h.2⟩, fun h ↦ ⟨h.1, hcl ⟨h.2, hs y h.1⟩⟩⟩
    rw [e]
    exact hC.inter_right (isClosed_closure.preimage (Continuous.prodMk_left s))

/-- A member of a family of curves has a parameter at each of its points. -/
theorem exists_parameter (hS : IsFibrewiseSubmanifold 1 S) {p : (Fin (k + 1) → ℝ) × P}
    (hp : p ∈ S) : ∃ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 ∧ c 0 = p.1 ∧ deriv c 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, c t ∈ fibreSet S p.2 := by
  obtain ⟨O, V, g, τ, hO, -, hpV, hg, -, hgS, hback, -⟩ := exists_lineChart hS hp
  obtain ⟨ha, hga⟩ := hback p hpV hp
  have hcont : Continuous fun t : ℝ ↦ ((τ p.1 + t, p.2) : ℝ × P) := by fun_prop
  refine ⟨fun t ↦ g (τ p.1 + t, p.2), ContDiffAt.comp (g := fun a ↦ g (a, p.2)) (0 : ℝ)
    (by rw [add_zero]; exact hg.1 _ ha) (contDiffAt_const.add contDiffAt_id),
    by simpa using hga, ?_, (hcont.continuousAt.eventually (hO.mem_nhds (by simpa using ha))).mono
      fun t ht ↦ (hgS _ ht).1⟩
  rw [deriv_comp_const_add (fun a ↦ g (a, p.2)), add_zero,
    (hg.hasFDerivAt ha).hasDerivAt.deriv]
  exact (hgS _ ha).2

/-- The height rises along a parameter whose slope in the forward sense is positive, seen by a
covector positive on the same velocities. -/
theorem mul_last_pos_of_slope_pos {c : ℝ → Fin (k + 1) → ℝ} {ξ : Fin k → ℝ} {m : ℝ}
    (h : 0 < m * (ξ ⬝ᵥ horizontalCoords (deriv c 0)))
    (hs : 0 < pathSlope c 0 * (ξ ⬝ᵥ horizontalCoords (deriv c 0))) :
    0 < m * deriv c 0 (Fin.last k) := by
  set f := ξ ⬝ᵥ horizontalCoords (deriv c 0)
  have hne : horizontalCoords (deriv c 0) ≠ 0 := fun e ↦ by
    simp [f, e] at h
  have hm : 0 < m * pathSlope c 0 := by
    refine pos_of_mul_pos_left (b := f * f) ?_ (mul_self_nonneg f)
    rw [mul_mul_mul_comm]
    exact mul_pos h hs
  rw [pathSlope, vectorSlope, ← mul_div_assoc] at hm
  exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2 (horizontalCoords_sq_pos hne))).1 hm

/-- Where a curve of a family rises along one parameter for the marks, being bent there, the
nearby members rise along all parameters. -/
theorem eventually_rising (hS : IsFibrewiseSubmanifold 1 S) (hW : ContinuousOn W S)
    {p₀ : (Fin (k + 1) → ℝ) × P} (hp₀ : p₀ ∈ S) {ξ : Fin k → ℝ}
    (hb : IsBentAt (fibreSet S p₀.2) p₀.1 (W p₀) ξ) {c : ℝ → Fin (k + 1) → ℝ}
    (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = p₀.1) (hcd : deriv c 0 ≠ 0)
    (hcA : ∀ᶠ t in 𝓝 0, c t ∈ fibreSet S p₀.2)
    (hpos : 0 < pathSlope c 0 * (ξ ⬝ᵥ horizontalCoords (deriv c 0))) :
    ∀ᶠ p in 𝓝 p₀, p ∈ S → ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = p.1 →
      deriv d 0 ≠ 0 → (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S p.2) →
        0 < (W p ⬝ᵥ deriv d 0) * deriv d 0 (Fin.last k) := by
  obtain ⟨U, hU, hUb, -⟩ := exists_bentWindow hS hW.domRestrict (p₀ := ⟨p₀, hp₀⟩) hb
  obtain ⟨V, hV, g₀, hg₀, hVg, -⟩ := exists_forwardWindow hS hp₀ (ξ := ξ)
    fun d hd hd0 hdd hdA ↦ right_ne_zero_of_mul (hb d hd hd0 hdd hdA).1.ne'
  obtain ⟨e, he, heq⟩ := hVg _ (mem_of_mem_nhds hV) hp₀ c hc hc0 hcd hcA
  rw [heq] at hpos
  filter_upwards [hV, hU, eventually_nhdsWithin_iff.1
      (hg₀.eventually_const_lt (pos_of_mul_pos_right hpos he.le))]
    with p hpV hpU hg hpS d hd hd0 hdd hdA
  obtain ⟨e', he', heq'⟩ := hVg p hpV hpS d hd hd0 hdd hdA
  exact mul_last_pos_of_slope_pos (hUb ⟨p, hpS⟩ hpU d hd hd0 hdd hdA).1
    (heq' ▸ mul_pos he' (hg hpS))

section Forward

variable {B : Set ((Fin (k + 1) → ℝ) × P)} {x : P} {ξ : Fin k → ℝ}

/-- Where a member is forward and the covector is injective on a compact part, the covector stays
injective on this part of the nearby members. -/
theorem eventually_injOn_covector (hS : IsFibrewiseSubmanifold 1 S) (hB : IsOpen B)
    (hcl : closure S ∩ B ⊆ S) {C : Set (Fin (k + 1) → ℝ)} (hC : IsCompact C)
    (hCB : ∀ y ∈ C, (y, x) ∈ B)
    (hfwd : ∀ y ∈ C ∩ fibreSet S x, ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = y →
      deriv d 0 ≠ 0 → (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S x) →
        ξ ⬝ᵥ horizontalCoords (deriv d 0) ≠ 0)
    (hinj : InjOn (fun y ↦ ξ ⬝ᵥ horizontalCoords y) (C ∩ fibreSet S x)) :
    ∀ᶠ s in 𝓝 x, InjOn (fun y ↦ ξ ⬝ᵥ horizontalCoords y) (C ∩ fibreSet S s) := by
  have hφ : Continuous fun y : Fin (k + 1) → ℝ ↦ ξ ⬝ᵥ horizontalCoords y :=
    continuous_dotProduct_horizontalCoords ξ
  suffices h : ∀ᶠ s in 𝓝 x, ∀ z ∈ C ×ˢ C, (z.1, s) ∈ S → (z.2, s) ∈ S →
      ξ ⬝ᵥ horizontalCoords z.1 = ξ ⬝ᵥ horizontalCoords z.2 → z.1 = z.2 from
    h.mono fun s hs y hy y' hy' ↦ hs (y, y') ⟨hy.1, hy'.1⟩ hy.2 hy'.2
  refine (hC.prod hC).eventually_forall_of_forall_eventually fun z hz ↦ ?_
  obtain ⟨y, y'⟩ := z
  have hout : ∀ {y₂ : Fin (k + 1) → ℝ}, y₂ ∈ C → (y₂, x) ∉ S →
      ∀ᶠ p in 𝓝 ((y₂, x) : (Fin (k + 1) → ℝ) × P), p ∉ S := fun {y₂} hy h ↦
    ((hB.sdiff isClosed_closure).eventually_mem
      ⟨hCB _ hy, fun h' ↦ h (hcl ⟨h', hCB _ hy⟩)⟩).mono fun p hp hpS ↦ hp.2 (subset_closure hpS)
  have h₁ : Tendsto (fun q : P × ((Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) ↦ (q.2.1, q.1))
      (𝓝 (x, y, y')) (𝓝 (y, x)) := by
    apply Continuous.tendsto'
    · fun_prop
    · rfl
  have h₂ : Tendsto (fun q : P × ((Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) ↦ (q.2.2, q.1))
      (𝓝 (x, y, y')) (𝓝 (y', x)) := by
    apply Continuous.tendsto'
    · fun_prop
    · rfl
  by_cases hy : (y, x) ∈ S
  swap
  · exact (h₁.eventually (hout hz.1 hy)).mono fun q hq h ↦ absurd h hq
  by_cases hy' : (y', x) ∈ S
  swap
  · exact (h₂.eventually (hout hz.2 hy')).mono fun q hq _ h ↦ absurd h hq
  rcases eq_or_ne y y' with rfl | hne
  · obtain ⟨V, hV, -, -, -, hVinj, -⟩ := exists_forwardWindow hS hy (hfwd y ⟨hz.1, hy⟩)
    filter_upwards [h₁.eventually (eventually_mem_set.2 hV),
      h₂.eventually (eventually_mem_set.2 hV)] with q hq hq' hqS hqS' e
    exact hVinj _ hq _ hq' hqS hqS' rfl e
  · have hc₁ : ContinuousAt (fun q : P × ((Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) ↦
        ξ ⬝ᵥ horizontalCoords q.2.1 - ξ ⬝ᵥ horizontalCoords q.2.2) (x, y, y') :=
      ((hφ.comp (continuous_fst.comp continuous_snd)).sub
        (hφ.comp (continuous_snd.comp continuous_snd))).continuousAt
    filter_upwards [hc₁.eventually_ne (sub_ne_zero.2 fun e ↦ hne (hinj ⟨hz.1, hy⟩ ⟨hz.2, hy'⟩ e))]
      with q hq _ _ e using absurd (sub_eq_zero.2 e) hq

/-- Values of the covector taken at forward points of a member in an open set are taken there on
the nearby members, uniformly for a compact set of values. -/
theorem eventually_exists_covector_eq (hS : IsFibrewiseSubmanifold 1 S) {Q : Set ℝ}
    (hQ : IsCompact Q) {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U)
    (h : ∀ q ∈ Q, ∃ y ∈ U, (y, x) ∈ S ∧ ξ ⬝ᵥ horizontalCoords y = q ∧
      ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = y → deriv d 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S x) → ξ ⬝ᵥ horizontalCoords (deriv d 0) ≠ 0) :
    ∀ᶠ s in 𝓝 x, ∀ q ∈ Q, ∃ y ∈ U, (y, s) ∈ S ∧ ξ ⬝ᵥ horizontalCoords y = q := by
  refine hQ.eventually_forall_of_forall_eventually fun q hq ↦ ?_
  obtain ⟨y, hy, hyS, rfl, hfwd⟩ := h q hq
  obtain ⟨V, -, -, -, -, -, hex⟩ := exists_forwardWindow hS hyS hfwd
  exact (continuous_swap.continuousAt
    (x := ((x, ξ ⬝ᵥ horizontalCoords y) : P × ℝ))).eventually (hex _ (hU.mem_nhds hy))

end Forward

/-- A continuous function which is injective on a compact set and takes there all values of a set
has a continuous inverse on this set. -/
theorem exists_continuousOn_section {X : Type*} [TopologicalSpace X] [Nonempty X] {f : X → ℝ}
    (hf : Continuous f) {T : Set X} (hT : IsCompact T) (hinj : InjOn f T) {Q : Set ℝ}
    (hQ : Q ⊆ f '' T) :
    ∃ ψ : ℝ → X, ContinuousOn ψ Q ∧ (∀ q ∈ Q, ψ q ∈ T ∧ f (ψ q) = q) ∧
      ∀ y ∈ T, f y ∈ Q → ψ (f y) = y := by
  set ψ := Function.invFunOn f T
  have hψ : ∀ q ∈ Q, ψ q ∈ T ∧ f (ψ q) = q := fun q hq ↦
    ⟨Function.invFunOn_mem (hQ hq), Function.invFunOn_eq (hQ hq)⟩
  have hψT : ∀ y ∈ T, f y ∈ Q → ψ (f y) = y := fun y hy hq ↦
    hinj (hψ _ hq).1 hy (hψ _ hq).2
  refine ⟨ψ, continuousOn_iff_isClosed.2 fun t ht ↦ ?_, hψ, hψT⟩
  exact ⟨f '' (T ∩ t), ((hT.inter_right ht).image hf).isClosed, Set.ext fun q ↦
    ⟨fun h ↦ ⟨⟨ψ q, ⟨(hψ q h.2).1, h.1⟩, (hψ q h.2).2⟩, h.2⟩,
      fun ⟨⟨y, hy, hyq⟩, hq⟩ ↦
        ⟨show ψ q ∈ t by rw [← hyq, hψT y hy.1 (hyq ▸ hq)]; exact hy.2, hq⟩⟩⟩

/-- A function without local extrema outside a gap takes the values between levels outside the
gap on an interval. -/
theorem ordConnected_preimage_Ioo {h : ℝ → ℝ} {u v lo hi bot top : ℝ}
    (hh : ContinuousOn h (Icc u v)) (hbot : bot < lo) (htop : hi < top)
    (hext : ∀ q ∈ Ioo u v, h q ∉ Ioo lo hi → ¬ IsLocalExtr h q) :
    (Icc u v ∩ h ⁻¹' Ioo bot top).OrdConnected := ⟨fun a ha b hb q hq ↦ by
  have hsub : Icc a b ⊆ Icc u v := ordConnected_Icc.out ha.1 hb.1
  refine ⟨hsub hq, not_le.1 fun hle ↦ ?_, not_le.1 fun hge ↦ ?_⟩
  · obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨q, hq⟩ (hh.mono hsub)
    have hrq : h r ≤ bot := (hmin hq).trans hle
    have hru : a < r := hr.1.lt_of_ne fun e ↦ (e ▸ hrq).not_gt ha.2.1
    have hrv : r < b := hr.2.lt_of_ne fun e ↦ (e ▸ hrq).not_gt hb.2.1
    exact hext r ⟨ha.1.1.trans_lt hru, hrv.trans_le hb.1.2⟩
      (fun hg ↦ (hrq.trans hbot.le).not_gt hg.1)
      (Or.inl (hmin.isLocalMin (Icc_mem_nhds hru hrv)))
  · obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨q, hq⟩ (hh.mono hsub)
    have hrq : top ≤ h r := hge.trans (hmax hq)
    have hru : a < r := hr.1.lt_of_ne fun e ↦ (e ▸ hrq).not_gt ha.2.2
    have hrv : r < b := hr.2.lt_of_ne fun e ↦ (e ▸ hrq).not_gt hb.2.2
    exact hext r ⟨ha.1.1.trans_lt hru, hrv.trans_le hb.1.2⟩
      (fun hg ↦ (htop.le.trans hrq).not_gt hg.2)
      (Or.inr (hmax.isLocalMax (Icc_mem_nhds hru hrv)))⟩
section Member

variable {s : P} {ξ : Fin k → ℝ} {C : Set (Fin (k + 1) → ℝ)} {q₀ q₁ : ℝ}

omit [TopologicalSpace P] in
/-- Where the covector is injective on a compact part of a member and takes there, inside, all
values between two, it has there a continuous inverse. -/
theorem exists_covectorSection (hC : IsCompact (C ∩ fibreSet S s))
    (hinj : InjOn (fun y ↦ ξ ⬝ᵥ horizontalCoords y) (C ∩ fibreSet S s))
    (hex : ∀ q ∈ Icc q₀ q₁,
      ∃ y ∈ interior C, (y, s) ∈ S ∧ ξ ⬝ᵥ horizontalCoords y = q) :
    ∃ ψ : ℝ → Fin (k + 1) → ℝ, ContinuousOn ψ (Icc q₀ q₁) ∧
      (∀ q ∈ Icc q₀ q₁, ψ q ∈ interior C ∧ (ψ q, s) ∈ S ∧ ξ ⬝ᵥ horizontalCoords (ψ q) = q) ∧
      ∀ y ∈ C, (y, s) ∈ S → ξ ⬝ᵥ horizontalCoords y ∈ Icc q₀ q₁ →
        ψ (ξ ⬝ᵥ horizontalCoords y) = y := by
  obtain ⟨ψ, hψc, hψ, hψT⟩ := exists_continuousOn_section
    (continuous_dotProduct_horizontalCoords ξ) hC hinj (Q := Icc q₀ q₁) fun q hq ↦
      let ⟨y, hy, hyS, hyq⟩ := hex q hq
      ⟨y, ⟨interior_subset hy, hyS⟩, hyq⟩
  refine ⟨ψ, hψc, fun q hq ↦ ?_, fun y hy hyS ↦ hψT y ⟨hy, hyS⟩⟩
  obtain ⟨y, hy, hyS, rfl⟩ := hex q hq
  rw [hψT y ⟨interior_subset hy, hyS⟩ hq]
  exact ⟨hy, hyS, rfl⟩

/-- Where the member rises off a gap for the marks, the height along a section of the covector has
no local extremum off the gap. -/
theorem not_isLocalExtr_covectorSection (hS : IsFibrewiseSubmanifold 1 S)
    {ψ : ℝ → Fin (k + 1) → ℝ}
    (hψ : ∀ q ∈ Icc q₀ q₁, ψ q ∈ interior C ∧ (ψ q, s) ∈ S ∧ ξ ⬝ᵥ horizontalCoords (ψ q) = q)
    (hψT : ∀ y ∈ C, (y, s) ∈ S → ξ ⬝ᵥ horizontalCoords y ∈ Icc q₀ q₁ →
      ψ (ξ ⬝ᵥ horizontalCoords y) = y)
    {lo hi : ℝ} (hrise : ∀ y ∈ C, (y, s) ∈ S → y (Fin.last k) ∈ Ioo lo hi ∨
      ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = y → deriv d 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S s) → 0 < (W (y, s) ⬝ᵥ deriv d 0) * deriv d 0 (Fin.last k))
    {q : ℝ} (hq : q ∈ Ioo q₀ q₁) (hgap : ψ q (Fin.last k) ∉ Ioo lo hi) :
    ¬ IsLocalExtr (fun r ↦ ψ r (Fin.last k)) q := by
  have hqQ : q ∈ Icc q₀ q₁ := Ioo_subset_Icc_self hq
  suffices h : ∀ ε : ℝ, ε ≠ 0 → ¬ IsLocalMin (fun r ↦ ε * ψ r (Fin.last k)) q from
    fun he ↦ he.elim (fun hmin ↦ h 1 one_ne_zero (by simpa only [one_mul] using hmin))
      fun hmax ↦ h (-1) (by norm_num) (by simpa only [neg_one_mul] using hmax.neg)
  intro ε hε hmin
  obtain ⟨d, hd, hd0, hdd, hdA⟩ := exists_parameter hS (p := (ψ q, s)) (hψ q hqQ).2.1
  have hpos := ((hrise _ (interior_subset (hψ q hqQ).1) (hψ q hqQ).2.1).resolve_left hgap)
    d hd hd0 hdd hdA
  have hφd : ContinuousAt (fun t ↦ ξ ⬝ᵥ horizontalCoords (d t)) 0 :=
    (continuous_dotProduct_horizontalCoords ξ).continuousAt.comp hd.continuousAt
  have hd0' : ξ ⬝ᵥ horizontalCoords (d 0) = q := by rw [hd0]; exact (hψ q hqQ).2.2
  have hloc : IsLocalMin (fun t ↦ ε * d t (Fin.last k)) 0 := by
    filter_upwards [hdA, hd.continuousAt.eventually
      (isOpen_interior.mem_nhds (show d 0 ∈ interior C by rw [hd0]; exact (hψ q hqQ).1)),
      hφd.eventually (isOpen_Ioo.mem_nhds (hd0'.symm ▸ hq)),
      hφd.tendsto.eventually (hd0'.symm ▸ hmin :
        IsLocalMin (fun r ↦ ε * ψ r (Fin.last k)) (ξ ⬝ᵥ horizontalCoords (d 0)))]
      with t h₁ h₂ h₃ h₄
    calc ε * d 0 (Fin.last k) = ε * ψ q (Fin.last k) := by rw [hd0]
      _ ≤ ε * ψ (ξ ⬝ᵥ horizontalCoords (d t)) (Fin.last k) := hd0' ▸ h₄
      _ = ε * d t (Fin.last k) := by
        rw [hψT (d t) (interior_subset h₂) h₁ (Ioo_subset_Icc_self h₃)]
  have hz := hloc.deriv_eq_zero
  rw [deriv_const_mul_field,
    (hasDerivAt_pi.1 (hd.differentiableAt (by simp)).hasDerivAt (Fin.last k)).deriv] at hz
  exact (right_ne_zero_of_mul hpos.ne') ((mul_eq_zero.1 hz).resolve_left hε)

variable {K : Fin (k + 1) → ℕ} {a₀ b₀ : ∀ i, Fin (K i + 1) → ℝ} {c : ∀ i, Fin (K i)}

/-- **Pair members by a covector.**  A member is a pair member in a box when, on a compact part
around it, the covector is injective and takes inside all values between two, the member is bent,
stays over the cell and rises off the gap, has in the box only values between the two, passes
both outer levels and has an inflection in the gap. -/
theorem isPairMember_inter_box_of_covector (hS : IsFibrewiseSubmanifold 1 S)
    (hlt : ∀ i j, a₀ i j < b₀ i j) (hma : ∀ i, Monotone (a₀ i)) (hmb : ∀ i, Monotone (b₀ i))
    (hin₀ : ∀ y : Fin (k + 1) → ℝ, (∀ i, y i ∈ Ioo (a₀ i 0) (b₀ i (Fin.last _))) → y ∈ interior C)
    (hC : IsCompact (C ∩ fibreSet S s))
    (hinj : InjOn (fun y ↦ ξ ⬝ᵥ horizontalCoords y) (C ∩ fibreSet S s))
    (hex : ∀ q ∈ Icc q₀ q₁, ∃ y ∈ interior C, (y, s) ∈ S ∧ ξ ⬝ᵥ horizontalCoords y = q)
    (hQ : ∀ y : Fin (k + 1) → ℝ, (∀ i, y i ∈ Ioo (a₀ i 0) (b₀ i (Fin.last _))) → (y, s) ∈ S →
      ξ ⬝ᵥ horizontalCoords y ∈ Ioo q₀ q₁)
    (hbent : ∀ y ∈ C, (y, s) ∈ S → IsBentAt (fibreSet S s) y (W (y, s)) ξ)
    (hrise : ∀ y ∈ C, (y, s) ∈ S →
      y (Fin.last k) ∈ Ioo (b₀ (Fin.last k) (c _).castSucc) (a₀ (Fin.last k) (c _).succ) ∨
      ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = y → deriv d 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S s) → 0 < (W (y, s) ⬝ᵥ deriv d 0) * deriv d 0 (Fin.last k))
    (hcell : ∀ y ∈ C, (y, s) ∈ S → ∀ i : Fin k, y i.castSucc ∈
      Ioo (b₀ i.castSucc (c i.castSucc).castSucc) (a₀ i.castSucc (c i.castSucc).succ))
    (hlow : ∃ y ∈ interior C, (y, s) ∈ S ∧ y (Fin.last k) < a₀ (Fin.last k) 0 ∧
      ξ ⬝ᵥ horizontalCoords y ∈ Icc q₀ q₁)
    (hhigh : ∃ y ∈ interior C, (y, s) ∈ S ∧ b₀ (Fin.last k) (Fin.last _) < y (Fin.last k) ∧
      ξ ⬝ᵥ horizontalCoords y ∈ Icc q₀ q₁)
    (hinfl : ∃ y : Fin (k + 1) → ℝ, (∀ i, y i ∈ Ioo (b₀ i (c i).castSucc) (a₀ i (c i).succ)) ∧
      (y, s) ∈ S ∧ IsInflectionAt (fibreSet S s) y) :
    IsPairMember a₀ b₀
      (fibreSet S s ∩ {y | ∀ i, y i ∈ Ioo (a₀ i 0) (b₀ i (Fin.last _))}) fun y ↦ W (y, s) := by
  obtain ⟨yl, hylC, hylS, hylb, hylQ⟩ := hlow
  obtain ⟨yh, hyhC, hyhS, hyht, hyhQ⟩ := hhigh
  obtain ⟨y₀, hy₀, hy₀S, hy₀i⟩ := hinfl
  obtain ⟨ψ, hψc, hψ, hψT⟩ := exists_covectorSection hC hinj hex
  set box₀ := {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ Ioo (a₀ i 0) (b₀ i (Fin.last _))}
  set m := Fin.last k
  set φ : (Fin (k + 1) → ℝ) → ℝ := fun y ↦ ξ ⬝ᵥ horizontalCoords y
  set Q := Icc q₀ q₁
  set bot := a₀ m 0
  set top := b₀ m (Fin.last _)
  have hbotlo : bot < b₀ m (c m).castSucc := (hlt m 0).trans_le (hmb m (Fin.zero_le _))
  have hhitop : a₀ m (c m).succ < top := (hma m (Fin.le_last _)).trans_lt (hlt m _)
  set h : ℝ → ℝ := fun q ↦ ψ q m
  have hh : ContinuousOn h Q := (continuous_apply m).comp_continuousOn hψc
  have hmem₀ : ∀ q ∈ Q, h q ∈ Ioo bot top → ψ q ∈ box₀ := fun q hq hl ↦
    Fin.lastCases hl fun i ↦
      have hi := hcell _ (interior_subset (hψ q hq).1) (hψ q hq).2.1 i
      ⟨((hlt _ 0).trans_le (hmb _ (Fin.zero_le _))).trans hi.1,
        hi.2.trans ((hma _ (Fin.le_last _)).trans_lt (hlt _ _))⟩
  have hT₀ : ∀ y ∈ fibreSet S s ∩ box₀, y ∈ C ∧ φ y ∈ Q := fun y hy ↦
    ⟨interior_subset (hin₀ y hy.2), Ioo_subset_Icc_self (hQ y hy.2 hy.1)⟩
  have hψ₀ : ∀ y ∈ fibreSet S s ∩ box₀, ψ (φ y) = y := fun y hy ↦
    hψT y (hT₀ y hy).1 hy.1 (hT₀ y hy).2
  have hΩ : (Q ∩ h ⁻¹' Ioo bot top).OrdConnected :=
    ordConnected_preimage_Ioo hh hbotlo hhitop fun q hq hgap ↦
      not_isLocalExtr_covectorSection hS hψ hψT hrise hq hgap
  have hA₀ : fibreSet S s ∩ box₀ = ψ '' (Q ∩ h ⁻¹' Ioo bot top) := Subset.antisymm
    (fun y hy ↦ ⟨φ y, ⟨(hT₀ y hy).2, by
      change ψ (φ y) m ∈ Ioo bot top
      rw [hψ₀ y hy]
      exact hy.2 m⟩, hψ₀ y hy⟩)
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨(hψ q hq.1).2.1, hmem₀ q hq.1 hq.2⟩)
  -- the member in the box is a family of curves by itself
  set S₀ := S ∩ Prod.fst ⁻¹' box₀
  have hbox₀ : IsOpen box₀ := by
    simp only [box₀, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
  have hS₀ : IsFibrewiseSubmanifold 1 S₀ := IsFibrewiseSubmanifold.of_local fun p hp ↦
    ⟨S, _, hS, hp.1, hbox₀.preimage continuous_fst, hp.2, fun q hq ↦ and_iff_left hq⟩
  have hlift : ∀ (d : ℝ → Fin (k + 1) → ℝ), (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S₀ s) →
      ∀ᶠ t in 𝓝 0, d t ∈ fibreSet S s := fun d hd ↦ hd.mono fun _ ht ↦ ht.1
  have hcross : ∀ {q q' l : ℝ}, q ∈ Q → q' ∈ Q → l ∈ uIcc (h q) (h q') → bot < l → l < top →
      ∃ y ∈ fibreSet S₀ s, y m = l := fun {q q' l} hq hq' hl hb ht ↦ by
    obtain ⟨r, hr, rfl⟩ :=
      intermediate_value_uIcc (hh.mono (ordConnected_Icc.uIcc_subset hq hq')) hl
    have hrQ := ordConnected_Icc.uIcc_subset hq hq' hr
    exact ⟨ψ r, ⟨(hψ r hrQ).2.1, hmem₀ r hrQ ⟨hb, ht⟩⟩, rfl⟩
  have hy₀b : y₀ ∈ box₀ := fun i ↦
    ⟨((hlt i 0).trans_le (hmb i (Fin.zero_le _))).trans (hy₀ i).1,
      (hy₀ i).2.trans ((hma i (Fin.le_last _)).trans_lt (hlt i _))⟩
  have hh₀ : h (φ y₀) = y₀ m := congrFun (hψ₀ y₀ ⟨hy₀S, hy₀b⟩) m
  have hhl : ∀ {y : Fin (k + 1) → ℝ}, y ∈ interior C → (y, s) ∈ S → φ y ∈ Q →
      h (φ y) = y m := fun hy hyS hyQ ↦ congrFun (hψT _ (interior_subset hy) hyS hyQ) m
  have hrising : ∀ y ∈ fibreSet S₀ s, y m ∉ Ioo (b₀ m (c m).castSucc) (a₀ m (c m).succ) →
      IsRisingAt (fibreSet S₀ s) y (W (y, s)) := fun y hy hg ↦ by
    obtain ⟨d, hd, hd0, hdd, hdA⟩ := exists_parameter hS₀ (p := (y, s)) hy
    exact ⟨d, hd, hd0, hdd, hdA, ((hrise y (hT₀ y hy).1 hy.1).resolve_left hg) d hd hd0 hdd
      (hlift d hdA)⟩
  have hyQ : φ y₀ ∈ Q := (hT₀ y₀ ⟨hy₀S, hy₀b⟩).2
  obtain ⟨l, hbl, hll⟩ := exists_between hbotlo
  obtain ⟨r, hrr, hrt⟩ := exists_between hhitop
  refine isPairMember_of_bent hS₀ (w := fun y ↦ W (y, s)) (ξ := ξ) ?_ (fun y hy ↦ ?_) hlt
    (fun y hy ↦ hy.2 m) (fun p q hp hq ↦ ?_) (fun y hy i j hj ↦ ?_) (y₀ := y₀) ⟨hy₀S, hy₀b⟩
    (hy₀i.congr_nhds (Eventually.of_forall fun _ hz ↦ hz.1)) c hy₀
    (fun y hy d hd hd0 hdd hdA hz ↦ ?_) ?_ ?_
  · change IsPreconnected (fibreSet S s ∩ box₀)
    rw [hA₀]
    exact hΩ.isPreconnected.image ψ (hψc.mono inter_subset_left)
  · exact (hbent y (hT₀ y hy).1 hy.1).congr_nhds (Eventually.of_forall fun _ hz ↦ hz.1)
  · have e : fibreSet S₀ s ∩ {y | y m ∈ Icc p q} =
        (C ∩ fibreSet S s) ∩ (φ ⁻¹' Q ∩ {y | y m ∈ Icc p q}) := by
      ext y
      refine ⟨fun hy ↦ ⟨⟨(hT₀ y hy.1).1, hy.1.1⟩, (hT₀ y hy.1).2, hy.2⟩,
        fun hy ↦ ⟨⟨hy.1.2, ?_⟩, hy.2.2⟩⟩
      change y ∈ box₀
      rw [← hψT y hy.1.1 hy.1.2 hy.2.1]
      refine hmem₀ _ hy.2.1 ?_
      change ψ (φ y) m ∈ _
      rw [hψT y hy.1.1 hy.1.2 hy.2.1]
      exact ⟨hp.trans_le hy.2.2.1, hy.2.2.2.trans_lt hq⟩
    rw [e]
    exact hC.inter_right ((isClosed_Icc.preimage (continuous_dotProduct_horizontalCoords ξ)).inter
      (isClosed_Icc.preimage (continuous_apply m)))
  · have hi := hcell y (hT₀ y hy).1 hy.1 i
    rcases le_or_gt j (c i.castSucc).castSucc with hjc | hjc
    · exact ((hj.2.trans (hmb _ hjc)).trans_lt hi.1).false
    · exact (hi.2.trans_le ((hma _ (Fin.castSucc_lt_iff_succ_le.1 hjc)).trans hj.1)).false
  · by_contra hg
    exact (right_ne_zero_of_mul (((hrise y (hT₀ y hy).1 hy.1).resolve_left hg)
      d hd hd0 hdd (hlift d hdA)).ne') hz
  · obtain ⟨y, hy, hym⟩ := hcross hylQ hyQ (l := l) (mem_uIcc.2 <| Or.inl
      ⟨by rw [hhl hylC hylS hylQ]; exact (hylb.trans hbl).le,
        by rw [hh₀]; exact (hll.trans (hy₀ m).1).le⟩) hbl
      (hll.trans ((hy₀ m).1.trans ((hy₀ m).2.trans hhitop)))
    exact ⟨y, hy, hym ▸ hll.le, hrising y hy fun hg ↦ (hym ▸ hg.1 : _ < l).not_gt hll⟩
  · obtain ⟨y, hy, hym⟩ := hcross hyQ hyhQ (l := r) (mem_uIcc.2 <| Or.inl
      ⟨by rw [hh₀]; exact ((hy₀ m).2.trans hrr).le,
        by rw [hhl hyhC hyhS hyhQ]; exact (hrt.trans hyht).le⟩)
      (hbotlo.trans ((hy₀ m).1.trans ((hy₀ m).2.trans hrr))) hrt
    exact ⟨y, hy, hym ▸ hrr.le, hrising y hy fun hg ↦ (hym ▸ hg.2 : r < _).not_gt hrr⟩

end Member

variable {K : Fin (k + 1) → ℕ} {a b a₀ b₀ : ∀ i, Fin (K i + 1) → ℝ}

/-- The outer levels of a smaller box are passed at times inside the interval of times. -/
theorem IsPairCurveIn.exists_outerTimes {c : ∀ i, Fin (K i)} {D : Set ℝ}
    {γ : ℝ → Fin (k + 1) → ℝ} (hγ : IsPairCurveIn a b c D γ) (hlt : ∀ i j, a₀ i j < b₀ i j)
    (hma : ∀ i, Monotone (a₀ i)) (hmb : ∀ i, Monotone (b₀ i)) (hla : ∀ i j, a i j < a₀ i j)
    (hlb : ∀ i j, b₀ i j < b i j) :
    ∃ u₀ v₀ v₁ u₁, u₀ < v₀ ∧ v₀ < 0 ∧ 0 < v₁ ∧ v₁ < u₁ ∧ Icc u₀ u₁ ⊆ D ∧
      (∀ v ∈ D, v ≤ v₀ → γ v (Fin.last k) < a₀ (Fin.last k) 0) ∧
      ∀ v ∈ D, v₁ ≤ v → b₀ (Fin.last k) (Fin.last _) < γ v (Fin.last k) := by
  set m := Fin.last k
  set bot := a₀ m 0
  set top := b₀ m (Fin.last _)
  have hbotlo : bot < b₀ m (c m).castSucc := (hlt m 0).trans_le (hmb m (Fin.zero_le _))
  have hhitop : a₀ m (c m).succ < top := (hma m (Fin.le_last _)).trans_lt (hlt m _)
  obtain ⟨v₀, hv₀D, hv₀⟩ := hγ.profile.exit_bot bot (hla m 0)
  obtain ⟨v₁, hv₁D, hv₁⟩ := hγ.profile.exit_top top (hlb m _)
  have hv₀0 : v₀ < 0 := not_le.1 fun h ↦ ((hγ.profile.above v₀ hv₀D h).trans
    (hv₀ v₀ hv₀D le_rfl)).not_gt (hbotlo.trans (hlb m _))
  have hv₁0 : 0 < v₁ := not_le.1 fun h ↦ ((hv₁ v₁ hv₁D le_rfl).trans
    (hγ.profile.below v₁ hv₁D h)).not_gt ((hla m _).trans hhitop)
  obtain ⟨u₀, hu₀, hu₀D⟩ : ∃ u, u < v₀ ∧ u ∈ D :=
    (((hγ.isOpen.eventually_mem hv₀D).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio v₀))).exists.imp fun _ h ↦ ⟨h.2, h.1⟩
  obtain ⟨u₁, hu₁, hu₁D⟩ : ∃ u, v₁ < u ∧ u ∈ D :=
    (((hγ.isOpen.eventually_mem hv₁D).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi v₁))).exists.imp fun _ h ↦ ⟨h.2, h.1⟩
  exact ⟨u₀, v₀, v₁, u₁, hu₀, hv₀0, hv₁0, hu₁, hγ.ordConnected.out hu₀D hu₁D, hv₀, hv₁⟩

/-- Off the gap the nearby members rise for the marks near each point of a pair curve. -/
theorem IsPairCurveIn.eventually_gap_or_rising {c : ∀ i, Fin (K i)} {D : Set ℝ}
    {γ : ℝ → Fin (k + 1) → ℝ} (hγ : IsPairCurveIn a b c D γ) (hS : IsFibrewiseSubmanifold 1 S)
    (hW : ContinuousOn W S) (hla : ∀ i j, a i j < a₀ i j) (hlb : ∀ i j, b₀ i j < b i j) {x : P}
    {ξ : Fin k → ℝ} {v : ℝ} (hv : v ∈ D) (hγS : ∀ u ∈ D, (γ u, x) ∈ S)
    (hb : IsBentAt (fibreSet S x) (γ v) (W (γ v, x)) ξ)
    (hfor : 0 < ξ ⬝ᵥ horizontalCoords (deriv γ v)) :
    ∀ᶠ p in 𝓝 (γ v, x), p ∈ S →
      p.1 (Fin.last k) ∈ Ioo (b₀ (Fin.last k) (c _).castSucc) (a₀ (Fin.last k) (c _).succ) ∨
      ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = p.1 → deriv d 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S p.2) →
          0 < (W p ⬝ᵥ deriv d 0) * deriv d 0 (Fin.last k) := by
  set m := Fin.last k
  by_cases hgap : γ v m ∈ Ioo (b₀ m (c m).castSucc) (a₀ m (c m).succ)
  · exact ((isOpen_Ioo.preimage ((continuous_apply m).comp continuous_fst)).eventually_mem
      (x := (γ v, x)) hgap).mono fun p hp _ ↦ Or.inl hp
  have hd : 0 < deriv (fun u ↦ γ u m) v := by
    rcases not_and_or.1 hgap with h | h
    · exact hγ.profile.deriv_pos_of_le hγ.isOpen hγ.ordConnected hγ.zero_mem hv
        ((not_lt.1 h).trans (hlb m _).le)
    · exact hγ.profile.deriv_pos_of_ge hγ.isOpen hγ.ordConnected hγ.zero_mem hv
        ((hla m _).le.trans (not_lt.1 h))
  obtain ⟨hp, hpd, hpA⟩ := hγ.translate hv
  refine (eventually_rising hS hW (hγS v hv) hb hp (by simp) hpd
    (hpA.mono fun t ht ↦ ?_) ?_).mono fun p hp hpS ↦ Or.inr (hp hpS)
  · obtain ⟨u, hu, hut⟩ := ht
    change (_, x) ∈ S
    rw [← hut]
    exact hγS u hu
  rw [pathSlope, deriv_comp_const_add γ v, add_zero,
    show vectorSlope (deriv γ v) = deriv (fun u ↦ γ u m) v from
      (hγ.pathSlope_eventuallyEq hv).self_of_nhds]
  exact mul_pos hd hfor

/-- The nearby members have an inflection in the gap of a smaller box. -/
theorem IsPairCurveIn.eventually_exists_inflection {c : ∀ i, Fin (K i)} {D : Set ℝ}
    {γ : ℝ → Fin (k + 1) → ℝ} (hγ : IsPairCurveIn a b c D γ) (hS : IsFibrewiseSubmanifold 1 S)
    (hla : ∀ i j, a i j < a₀ i j) (hlb : ∀ i j, b₀ i j < b i j) {x : P}
    {ξ : Fin k → ℝ} (hmem : (γ 0, x) ∈ S)
    (hb : IsBentAt (fibreSet S x) (γ 0) (W (γ 0, x)) ξ)
    (hi : IsInflectionAt (fibreSet S x) (γ 0)) :
    ∀ᶠ s in 𝓝 x, ∃ y ∈ {y : Fin (k + 1) → ℝ | ∀ i,
      y i ∈ Ioo (b₀ i (c i).castSucc) (a₀ i (c i).succ)},
      (y, s) ∈ S ∧ IsInflectionAt (fibreSet S s) y := by
  refine eventually_exists_isInflectionAt hS hmem hb hi ?_
  simp only [ofPred_forall]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)).mem_nhds
    (mem_iInter.2 (Fin.lastCases ?_ ?_))
  · exact ⟨(hlb _ _).trans (hγ.profile.above 0 hγ.zero_mem le_rfl),
      (hγ.profile.below 0 hγ.zero_mem le_rfl).trans (hla _ _)⟩
  · exact fun i ↦ ⟨(hlb _ _).trans (hγ.cell 0 hγ.zero_mem i).1,
      (hγ.cell 0 hγ.zero_mem i).2.trans (hla _ _)⟩

/-- **Pair members persist in smaller boxes.** -/
theorem eventually_isPairMember_inter_box (hS : IsFibrewiseSubmanifold 1 S)
    (hW : ContinuousOn W S) {B : Set ((Fin (k + 1) → ℝ) × P)} (hB : IsOpen B)
    (hcl : closure S ∩ B ⊆ S) {x : P}
    (hxB : ∀ y : Fin (k + 1) → ℝ, (∀ i, y i ∈ Ioo (a i 0) (b i (Fin.last _))) → (y, x) ∈ B)
    (hlt : ∀ i j, a₀ i j < b₀ i j) (hma : ∀ i, Monotone (a₀ i)) (hmb : ∀ i, Monotone (b₀ i))
    (hla : ∀ i j, a i j < a₀ i j) (hlb : ∀ i j, b₀ i j < b i j)
    (hx : IsPairMember a b (fibreSet S x ∩ {y | ∀ i, y i ∈ Ioo (a i 0) (b i (Fin.last _))})
      fun y ↦ W (y, x)) :
    ∀ᶠ s in 𝓝 x, IsPairMember a₀ b₀
      (fibreSet S s ∩ {y | ∀ i, y i ∈ Ioo (a₀ i 0) (b₀ i (Fin.last _))}) fun y ↦ W (y, s) := by
  set w : S → Fin (k + 1) → ℝ := fun p ↦ W p.1
  have hw : Continuous w := hW.domRestrict
  set box := {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ Ioo (a i 0) (b i (Fin.last _))} with hboxdef
  set box₀ := {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ Ioo (a₀ i 0) (b₀ i (Fin.last _))}
  have hbox : IsOpen box := by
    simp only [hboxdef, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
  obtain ⟨ξ, hbentA, -, -⟩ := IsPairMember.bent hx
  obtain ⟨c, D, γ, hγ, himg, hwγ⟩ := hx
  set m := Fin.last k
  set φ : (Fin (k + 1) → ℝ) → ℝ := fun y ↦ ξ ⬝ᵥ horizontalCoords y with hφdef
  have hφ : Continuous φ := continuous_dotProduct_horizontalCoords ξ
  have hA : ∀ y ∈ box, (y, x) ∈ S → ∃ v ∈ D, γ v = y := fun y hy hyS ↦ himg.superset ⟨hyS, hy⟩
  have hγA : ∀ v ∈ D, (γ v, x) ∈ S ∧ γ v ∈ box := fun v hv ↦
    himg.subset (mem_image_of_mem γ hv)
  have hbx : ∀ y ∈ box, ∀ h : (y, x) ∈ S, IsBentAt (fibreSet S x) y (w ⟨(y, x), h⟩) ξ :=
    fun y hy h ↦ (hbentA y ⟨h, hy⟩).congr_nhds
      (eventually_of_mem (hbox.mem_nhds hy) fun z hz hzS ↦ ⟨hzS, hz⟩)
  -- along the curve at the parameter the covector increases
  have hforγ : ∀ v ∈ D, 0 < ξ ⬝ᵥ horizontalCoords (deriv γ v) := fun v hv ↦ by
    obtain ⟨hp, hd, hpA⟩ := hγ.translate hv
    have h := (hbentA (γ v) ⟨(hγA v hv).1, (hγA v hv).2⟩ _ hp (by simp) hd (himg ▸ hpA)).1
    rw [deriv_comp_const_add γ v, add_zero] at h
    exact pos_of_mul_pos_right h (hwγ v hv).le
  have hmono : StrictMonoOn (fun v ↦ φ (γ v)) D := hγ.strictMonoOn_forward (ξ := ξ) fun v hv ↦ by
    simp only [hγ.deriv_coord hv]
    exact hforγ v hv
  -- times beyond the outer levels of the smaller box
  obtain ⟨u₀, v₀, v₁, u₁, hu₀, hv₀0, hv₁0, hu₁, hJ, hv₀, hv₁⟩ :=
    hγ.exists_outerTimes hlt hma hmb hla hlb
  have huu : u₀ ≤ u₁ := ((hu₀.trans hv₀0).trans (hv₁0.trans hu₁)).le
  have hu₀D := hJ (left_mem_Icc.2 huu)
  have hu₁D := hJ (right_mem_Icc.2 huu)
  have hv₀J : v₀ ∈ Icc u₀ u₁ := ⟨hu₀.le, ((hv₀0.trans hv₁0).trans hu₁).le⟩
  have hv₁J : v₁ ∈ Icc u₀ u₁ := ⟨((hu₀.trans hv₀0).trans hv₁0).le, hu₁.le⟩
  -- a compact part of the box around the arc and the smaller box
  have hclosed : univ.pi (fun i ↦ Icc (a₀ i 0) (b₀ i (Fin.last _))) ⊆ box := fun y hy i ↦
    ⟨(hla i 0).trans_le (hy i trivial).1, (hy i trivial).2.trans_lt (hlb i _)⟩
  obtain ⟨C, hC, hinC, hCbox⟩ := exists_compact_between
    ((isCompact_Icc.image_of_continuousOn (hγ.smooth.continuousOn.mono hJ)).union
      (isCompact_univ_pi fun i ↦ isCompact_Icc (a := a₀ i 0) (b := b₀ i (Fin.last _))))
    hbox (union_subset (by rintro _ ⟨v, hv, rfl⟩; exact (hγA v (hJ hv)).2) hclosed)
  have hev : ∀ {R : (Fin (k + 1) → ℝ) × P → Prop},
      (∀ v ∈ D, ∀ᶠ p in 𝓝 (γ v, x), p ∈ S → R p) →
        ∀ᶠ s in 𝓝 x, ∀ y ∈ C, (y, s) ∈ S → R (y, s) := fun hR ↦
    eventually_forall_fibreSet hB hcl hC (fun y hy ↦ hxB y (hCbox hy)) fun y hy hyS ↦
      (hA y (hCbox hy) hyS).elim fun v hv ↦ hv.2 ▸ hR v hv.1
  set Q := Icc (φ (γ u₀)) (φ (γ u₁))
  have hfwd : ∀ v ∈ D, ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = γ v →
      deriv d 0 ≠ 0 → (∀ᶠ t in 𝓝 0, (d t, x) ∈ S) → φ (deriv d 0) ≠ 0 :=
    fun v hv d hd hd0 hdd hdA e ↦ by
      have := (hbx (γ v) (hγA v hv).2 (hγA v hv).1 d hd hd0 hdd hdA).1
      rw [show ξ ⬝ᵥ horizontalCoords (deriv d 0) = 0 from e, mul_zero] at this
      exact lt_irrefl _ this
  -- what persists
  have F₁ : ∀ᶠ s in 𝓝 x, ∀ y ∈ C, (y, s) ∈ S →
      IsBentAt (fibreSet S s) y (W (y, s)) ξ :=
    hev (R := fun p ↦ IsBentAt (fibreSet S p.2) p.1 (W p) ξ) fun v hv ↦ by
    obtain ⟨V, hV, hVb, -⟩ := exists_bentWindow hS hw (p₀ := ⟨(γ v, x), (hγA v hv).1⟩)
      (hbx _ (hγA v hv).2 (hγA v hv).1)
    filter_upwards [hV] with p hp hpS using hVb ⟨p, hpS⟩ hp
  have F₂ : ∀ᶠ s in 𝓝 x, ∀ y ∈ C, (y, s) ∈ S →
      y m ∈ Ioo (b₀ m (c m).castSucc) (a₀ m (c m).succ) ∨
        ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = y → deriv d 0 ≠ 0 →
          (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S s) → 0 < (W (y, s) ⬝ᵥ deriv d 0) * deriv d 0 m :=
    hev (R := fun p ↦ p.1 m ∈ Ioo (b₀ m (c m).castSucc) (a₀ m (c m).succ) ∨
      ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = p.1 → deriv d 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S p.2) → 0 < (W p ⬝ᵥ deriv d 0) * deriv d 0 m) fun v hv ↦
      hγ.eventually_gap_or_rising hS hW hla hlb hv (fun u hu ↦ (hγA u hu).1)
        (hbx _ (hγA v hv).2 (hγA v hv).1) (hforγ v hv)
  have F₃ : ∀ᶠ s in 𝓝 x, ∀ y ∈ C, (y, s) ∈ S → ∀ i : Fin k,
      y i.castSucc ∈
        Ioo (b₀ i.castSucc (c i.castSucc).castSucc) (a₀ i.castSucc (c i.castSucc).succ) :=
    hev (R := fun p ↦ ∀ i : Fin k, p.1 i.castSucc ∈
      Ioo (b₀ i.castSucc (c i.castSucc).castSucc) (a₀ i.castSucc (c i.castSucc).succ))
      fun v hv ↦ by
      have hmem : ∀ i : Fin k, γ v i.castSucc ∈
          Ioo (b₀ i.castSucc (c i.castSucc).castSucc) (a₀ i.castSucc (c i.castSucc).succ) :=
        fun i ↦ ⟨(hlb _ _).trans (hγ.cell v hv i).1, (hγ.cell v hv i).2.trans (hla _ _)⟩
      filter_upwards [eventually_all.2 fun i : Fin k ↦ (isOpen_Ioo.preimage
        ((continuous_apply i.castSucc).comp continuous_fst)).eventually_mem (x := (γ v, x))
          (hmem i)]
        with p hp _ using hp
  have hfwdC : ∀ y ∈ C ∩ fibreSet S x, ∀ d : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ d 0 → d 0 = y →
      deriv d 0 ≠ 0 → (∀ᶠ t in 𝓝 0, d t ∈ fibreSet S x) → φ (deriv d 0) ≠ 0 := fun y hy ↦ by
    obtain ⟨v, hv, rfl⟩ := hA y (hCbox hy.1) hy.2
    exact hfwd v hv
  have F₄ : ∀ᶠ s in 𝓝 x, InjOn φ (C ∩ fibreSet S s) :=
    eventually_injOn_covector hS hB hcl hC (fun y hy ↦ hxB y (hCbox hy)) hfwdC
      fun y hy y' hy' e ↦ by
        obtain ⟨v, hv, rfl⟩ := hA y (hCbox hy.1) hy.2
        obtain ⟨v', hv', rfl⟩ := hA y' (hCbox hy'.1) hy'.2
        rw [hmono.injOn hv hv' e]
  have harc : ∀ v ∈ Icc u₀ u₁, γ v ∈ interior C := fun v hv ↦
    hinC (Or.inl (mem_image_of_mem γ hv))
  have F₅ : ∀ᶠ s in 𝓝 x, ∀ q ∈ Q, ∃ y ∈ interior C, (y, s) ∈ S ∧ φ y = q := by
    refine eventually_exists_covector_eq hS isCompact_Icc isOpen_interior fun q hq ↦ ?_
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc huu
      (hφ.comp_continuousOn (hγ.smooth.continuousOn.mono hJ)) hq
    exact ⟨γ v, harc v hv, (hγA v (hJ hv)).1, rfl, hfwd v (hJ hv)⟩
  have hin₀ : ∀ y ∈ box₀, y ∈ interior C := fun y hy ↦
    hinC (Or.inr fun i _ ↦ Ioo_subset_Icc_self (hy i))
  have F₆ : ∀ᶠ s in 𝓝 x, ∀ y ∈ univ.pi (fun i ↦ Icc (a₀ i 0) (b₀ i (Fin.last _))),
      (y, s) ∈ S → φ y ∈ Ioo (φ (γ u₀)) (φ (γ u₁)) := by
    refine eventually_forall_fibreSet (R := fun p ↦ φ p.1 ∈ Ioo (φ (γ u₀)) (φ (γ u₁))) hB hcl
      (isCompact_univ_pi fun i ↦ isCompact_Icc) (fun y hy ↦ hxB y (hclosed hy)) fun y hy hyS ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hA y (hclosed hy) hyS
    have hv₀' : v₀ < v := not_le.1 fun h ↦ (hv₀ v hv h).not_ge (hy m trivial).1
    have hv₁' : v < v₁ := not_le.1 fun h ↦ (hv₁ v hv h).not_ge (hy m trivial).2
    exact ((isOpen_Ioo.preimage (hφ.comp continuous_fst)).eventually_mem (x := (γ v, x))
      ⟨hmono hu₀D hv (hu₀.trans hv₀'), hmono hv hu₁D (hv₁'.trans hu₁)⟩).mono fun p hp _ ↦ hp
  have hend : ∀ v ∈ Icc u₀ u₁, ∀ U, IsOpen U → γ v ∈ U →
      ∀ᶠ s in 𝓝 x, ∃ y ∈ interior C ∩ U, (y, s) ∈ S ∧ φ y = φ (γ v) := fun v hv U hU hvU ↦
    (eventually_exists_covector_eq hS isCompact_singleton (isOpen_interior.inter hU)
      fun q hq ↦ ⟨γ v, ⟨harc v hv, hvU⟩, (hγA v (hJ hv)).1, hq.symm, hfwd v (hJ hv)⟩).mono
        fun s hs ↦ hs _ rfl
  have F₇ := hend v₀ hv₀J {y | y m < a₀ m 0}
    (isOpen_Iio.preimage (continuous_apply m)) (hv₀ v₀ (hJ hv₀J) le_rfl)
  have F₈ := hend v₁ hv₁J {y | b₀ m (Fin.last _) < y m}
    (isOpen_Ioi.preimage (continuous_apply m)) (hv₁ v₁ (hJ hv₁J) le_rfl)
  have F₉ := hγ.eventually_exists_inflection hS hla hlb (hγA 0 hγ.zero_mem).1
    (hbx _ (hγA 0 hγ.zero_mem).2 (hγA 0 hγ.zero_mem).1)
    (hγ.isInflectionAt_zero.congr_nhds (eventually_of_mem
      (hbox.mem_nhds (hγA 0 hγ.zero_mem).2) fun z hz hzS ↦ himg.superset ⟨hzS, hz⟩))
  have F₀ := eventually_isCompact_inter_fibreSet hB hcl hC fun y hy ↦ hxB y (hCbox hy)
  filter_upwards [F₀, F₁, F₂, F₃, F₄, F₅, F₆, F₇, F₈, F₉] with s hTc hbent hrise hcell hinj hex
    hQ ⟨yl, ⟨hylC, hylb⟩, hylS, hylq⟩ ⟨yh, ⟨hyhC, hyht⟩, hyhS, hyhq⟩ ⟨y₀, hy₀, hy₀S, hy₀i⟩
  refine isPairMember_inter_box_of_covector hS hlt hma hmb hin₀ hTc hinj hex
    (fun y hy ↦ hQ y fun i _ ↦ Ioo_subset_Icc_self (hy i)) hbent hrise hcell
    ⟨yl, hylC, hylS, hylb, ?_⟩ ⟨yh, hyhC, hyhS, hyht, ?_⟩ ⟨y₀, hy₀, hy₀S, hy₀i⟩
  · change φ yl ∈ Q
    rw [hylq]
    exact ⟨(hmono hu₀D (hJ hv₀J) hu₀).le,
      (hmono (hJ hv₀J) hu₁D ((hv₀0.trans hv₁0).trans hu₁)).le⟩
  · change φ yh ∈ Q
    rw [hyhq]
    exact ⟨(hmono hu₀D (hJ hv₁J) ((hu₀.trans hv₀0).trans hv₁0)).le,
      (hmono (hJ hv₁J) hu₁D hu₁).le⟩

end TangleGeneral.Generation
