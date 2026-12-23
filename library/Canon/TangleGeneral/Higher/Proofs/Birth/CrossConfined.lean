import Canon.TangleGeneral.Higher.Proofs.Birth.ChartCoordinates
import Canon.TangleGeneral.Higher.Proofs.Birth.ChartFold
import Canon.TangleGeneral.Higher.Proofs.Birth.CrossMargin
import Canon.TangleGeneral.Higher.Proofs.Birth.RowGap

/-!
# Points near the axis in the rows and the last time lie in the tube

A height with a fold along the axis is convex in the coordinates after it and, when the axis is the
last coordinate, concave in those before it, on all of the space.  So in a chart of a whole member
the points at a level near the profile with given rows have connected coordinates.  A tube of a
chart around a core whose wall is off the level holds one of them, so it holds them all: a point
of the member with rows and last time near those of the fold in the core has all its horizontal
coordinates within the bound of the tube of it, in proportion to how near it is.

## Main results

* `TangleGeneral.Higher.IsBirthChart.eventually_member_coord`: coordinates in a member.
* `TangleGeneral.Higher.IsBirthChart.exists_eq_of_isPreconnected`: confinement to a compact part.
* `TangleGeneral.Higher.IsCrossNarrow.abs_sub_lt_scaled`: **the horizontal coordinates are near.**
-/

open Set Filter Metric HigherBord
open Canon.Bordism (IsSmoothAlongFibres fibreDeriv)
open CobordismGeneral (IsAxisFunction)
open CobordismGeneral.Generation (axisBlow axisBlow_of_ne blowDom axisScale axisScale_apply
  axisCross axisCross_apply axisZoom axisZoom_one tangent_le_axisZoom
  axisZoom_le_tangent axisZoom_nonpos sq_mul_axisZoom)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {s : ExtSimplex l}

section Chart

variable {W₀ : Set (Fin (k + (n + 1)) → ℝ)} (hW₀ : IsOpen W₀)
  {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) D ψ F sg)
include hW₀ g

/-- **A chart of an open part of a member covers the nearby points** with nearby coordinates. -/
theorem IsBirthChart.eventually_member_coord {x : Fin (n + 1) → ℝ} (hx : (x, pointParam) ∈ D)
    {N : Set (Fin (n + 1) → ℝ)} (hN : N ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (ψ (x, pointParam)), ((0 : Fin 0 → ℝ), y, s) ∈ σ.M →
      ∃ τ ∈ N, (τ, pointParam) ∈ D ∧ ψ (τ, pointParam) = y := by
  obtain ⟨hxM, hxW⟩ : ((0 : Fin 0 → ℝ), ψ (x, pointParam), s) ∈ σ.M ∧ ψ (x, pointParam) ∈ W₀ :=
    (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨x, hx, rfl⟩
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, -, hCV, -, h₁, -, -, -, hφ₁⟩ :=
    exists_isBirthChart_near σ hW₀ g isCompact_singleton (singleton_subset_iff.2 hxW)
      fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hxM
  obtain ⟨x₁, hx₁, hx₁e⟩ := (h₁.mem_iff _ s).1 ⟨hxM, hCV _ (mem_singleton _)⟩
  obtain ⟨hx₁D, he₁⟩ := hφ₁ _ hx₁ rfl
  obtain rfl : x₁ = x :=
    (Prod.mk.inj (g.injOn hx₁D hx (Prod.ext (he₁.symm.trans hx₁e) rfl))).1
  have hev := h₁.eventually_exists_coord inter_subset_left hx₁
    (continuous_fst.continuousAt.preimage_mem_nhds (x := (x₁, s.1)) hN)
  rw [hx₁e] at hev
  filter_upwards [(Continuous.prodMk_left s).continuousAt.eventually hev] with y hy hyM
  obtain ⟨τ, hτN, hτ, hτe⟩ := hy hyM
  obtain ⟨hτD, hτe'⟩ := hφ₁ _ hτ rfl
  exact ⟨τ, hτN, hτD, hτe'.symm.trans hτe⟩

variable {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (h : IsBirthChart p (memberOverPoint σ.M s) dom φ G sh)
include h

/-- **Confinement**: where a preconnected set of coordinates of a whole member has a point read in
a compact set of coordinates of an open part, and the compact set holds every coordinate of the
part near such a point which reads one of the set, it reads all of them. -/
theorem IsBirthChart.exists_eq_of_isPreconnected {S C : Set (Fin (n + 1) → ℝ)}
    (hS : IsPreconnected S) (hC : IsCompact C) (hCD : ∀ v ∈ C, (v, pointParam) ∈ D)
    (hne : ∃ v ∈ C, ∃ x ∈ S, (x, pointParam) ∈ dom ∧ φ (x, pointParam) = ψ (v, pointParam))
    (hopen : ∀ v ∈ C, ∀ x ∈ S, (x, pointParam) ∈ dom → φ (x, pointParam) = ψ (v, pointParam) →
      ∀ᶠ v' in 𝓝 v, (∃ x' ∈ S, (x', pointParam) ∈ dom ∧ (v', pointParam) ∈ D ∧
        φ (x', pointParam) = ψ (v', pointParam)) → v' ∈ C)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ S) :
    ∃ v ∈ C, (x, pointParam) ∈ dom ∧ φ (x, pointParam) = ψ (v, pointParam) := by
  have h' : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ univ}) dom φ G sh := by
    simpa using h
  have hmem : ∀ v ∈ C, ∃ u, (u, pointParam) ∈ dom ∧ φ (u, pointParam) = ψ (v, pointParam) :=
    fun v hv ↦ (h.mem_iff _ (ExtSimplex.vertex 0)).1
      ((g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨v, hCD v hv, rfl⟩).1
  choose! c hc hce using hmem
  -- the coordinates read there form a compact set
  have hcC : ContinuousOn c C := fun v hv N hN ↦ by
    have hcont : ContinuousAt (fun u ↦ ψ (u, pointParam)) v :=
      (g.contDiffAt_slice (hCD v hv)).continuousAt
    have hev := h'.eventually_member_coord isOpen_univ (hc v hv) hN
    rw [hce v hv] at hev
    show c ⁻¹' N ∈ 𝓝[C] v
    filter_upwards [(hcont.continuousWithinAt (s := C)).eventually hev, self_mem_nhdsWithin]
      with u hu huC
    obtain ⟨τ, hτN, hτ, hτe⟩ := hu ((g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨u, hCD u huC, rfl⟩).1
    rw [mem_preimage, show c u = τ from (Prod.mk.inj (h.injOn (hc u huC) hτ
      (Prod.ext ((hce u huC).trans hτe.symm) rfl))).1]
    exact hτN
  have hclosed : IsClosed (c '' C) := (hC.image_of_continuousOn hcC).isClosed
  have hchar : ∀ u, u ∈ c '' C ↔
      ∃ v ∈ C, (u, pointParam) ∈ dom ∧ φ (u, pointParam) = ψ (v, pointParam) := fun u ↦
    ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hc v hv, hce v hv⟩, fun ⟨v, hv, hu, he⟩ ↦ ⟨v, hv,
      (Prod.mk.inj (h.injOn (hc v hv) hu (Prod.ext ((hce v hv).trans he.symm) rfl))).1⟩⟩
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hopen' : IsOpen (Subtype.val ⁻¹' (c '' C) : Set S) := isOpen_iff_mem_nhds.2 fun u hu ↦ by
    obtain ⟨v, hv, hud, hue⟩ := (hchar u.1).1 hu
    obtain ⟨hvM, hvW⟩ := (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨v, hCD v hv, rfl⟩
    have hev := g.eventually_member_coord hW₀ (hCD v hv) (hopen v hv u.1 u.2 hud hue)
    rw [← hue] at hev
    have hcont := ((h.contDiffAt_slice hud).continuousAt).comp
      (continuous_subtype_val.continuousAt (x := u))
    filter_upwards [hcont.eventually hev, (continuous_subtype_val.continuousAt (x := u)).eventually
      (h.eventually_mem hud)] with u' hu' hud'
    obtain ⟨τ, hτ, hτD, hτe⟩ := hu' ((h.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hud', rfl⟩)
    exact (hchar _).2 ⟨τ, hτ ⟨_, u'.2, hud', hτD, hτe.symm⟩, hud', hτe.symm⟩
  obtain ⟨v, hv, x₀, hx₀, hx₀d, hx₀e⟩ := hne
  have huniv := IsClopen.eq_univ ⟨hclosed.preimage continuous_subtype_val, hopen'⟩
    ⟨⟨x₀, hx₀⟩, (hchar x₀).2 ⟨v, hv, hx₀d, hx₀e⟩⟩
  exact (hchar x).1 (huniv.ge (mem_univ (⟨x, hx⟩ : S)))

end Chart

/-- The sublevels of a height with a fold along the axis are convex in the coordinates after it,
and the superlevels in those before it when there are none after it. -/
theorem convex_fold_level {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hA : ∀ w, IsAxisFunction (fun x ↦ G (x, w)) p) (x₀ : Fin (n + 1) → ℝ) (c : ℝ) :
    Convex ℝ {u | (∀ i, i ≤ p → u i = x₀ i) ∧ G (u, pointParam) ≤ c} ∧
      ((p : ℕ) = n → Convex ℝ {u | u p = x₀ p ∧ c ≤ G (u, pointParam)}) := by
  have hS := isSmoothAlongFibres_height (N := n + 1) hG
  have hz : ∀ u, axisZoom p G (u, pointParam, 1) =
      G (u, pointParam) - G (Pi.single p (u p), pointParam) := fun u ↦
    axisZoom_one p hS hA u pointParam
  refine ⟨fun u hu v hv a b ha hb hab ↦ ?_, fun hpn u hu v hv a b ha hb hab ↦ ?_⟩
  · set z := a • u + b • v
    have hzi : ∀ i, i ≤ p → z i = x₀ i := fun i hi ↦ by
      simp [z, hu.1 i hi, hv.1 i hi, ← add_mul, hab]
    have e₁ := tangent_le_axisZoom p hS hA (x := z) (y := u) pointParam 1 fun i hi ↦ by
      simp [hzi i hi, hu.1 i hi]
    have e₂ := tangent_le_axisZoom p hS hA (x := z) (y := v) pointParam 1 fun i hi ↦ by
      simp [hzi i hi, hv.1 i hi]
    have e : a • (u - z) + b • (v - z) = 0 := by
      simp only [smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, z, sub_self]
    have el := congrArg (fibreDeriv (axisZoom p G) (z, pointParam, 1)) e
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at el
    refine ⟨hzi, ?_⟩
    rw [hz, hz, hu.1 p le_rfl, hzi p le_rfl] at e₁
    rw [hz, hz, hv.1 p le_rfl, hzi p le_rfl] at e₂
    nlinarith [mul_le_mul_of_nonneg_left e₁ ha, mul_le_mul_of_nonneg_left e₂ hb,
      mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hb]
  · set z := a • u + b • v
    have hzp : z p = x₀ p := by simp [z, hu.1, hv.1, ← add_mul, hab]
    have hlast : ∀ {w : Fin (n + 1) → ℝ}, w p = x₀ p → ∀ i, p ≤ i → (w - z) i = 0 :=
      fun {w} hw i hi ↦ by
        obtain rfl : i = p := Fin.ext (by have := Fin.le_def.1 hi; omega)
        simp [hw, hzp]
    have e₁ := axisZoom_le_tangent p hS hA (x := z) (y := u) pointParam 1 (hlast hu.1)
    have e₂ := axisZoom_le_tangent p hS hA (x := z) (y := v) pointParam 1 (hlast hv.1)
    have e : a • (u - z) + b • (v - z) = 0 := by
      simp only [smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, z, sub_self]
    have el := congrArg (fibreDeriv (axisZoom p G) (z, pointParam, 1)) e
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at el
    refine ⟨hzp, ?_⟩
    rw [hz, hz, hu.1, hzp] at e₁
    rw [hz, hz, hv.1, hzp] at e₂
    nlinarith [mul_le_mul_of_nonneg_left e₁ ha, mul_le_mul_of_nonneg_left e₂ hb,
      mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hb]

/-- A vector of the tube of size `δ` at the scale `t`. -/
theorem exists_axisScale_eq {X t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ) {v : Fin (n + 1) → ℝ}
    (hv : v p = X) (hb : ∀ j, j ≠ p → |v j| ≤ t * δ) :
    ∃ w : Fin (n + 1) → ℝ, w p = 0 ∧ ‖w‖ ≤ δ ∧ (∀ j, j ≠ p → w j = t⁻¹ * v j) ∧
      axisScale p t (Pi.single p X + w) = v := by
  refine ⟨t⁻¹ • axisCross p v, by simp, (pi_norm_le_iff_of_nonneg hδ).2 fun j ↦ ?_,
    fun j hj ↦ by simp [axisCross_apply, hj], ?_⟩
  · rcases eq_or_ne j p with rfl | hj
    · simp [hδ]
    · simp only [Pi.smul_apply, axisCross_apply, if_neg hj, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_of_pos ht]
      exact (inv_mul_le_iff₀ ht).2 (hb j hj)
  · ext j
    rcases eq_or_ne j p with rfl | hj <;>
      simp [CobordismGeneral.Generation.axisScale_apply_apply, axisCross_apply, *, ht.ne']

/-- The scaled height across the axis at a vector of the tube. -/
theorem sq_mul_axisZoom_tube {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hA : ∀ w, IsAxisFunction (fun x ↦ F (x, w)) p) (X t : ℝ) {w : Fin (n + 1) → ℝ}
    (hw : w p = 0) :
    t ^ 2 * axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ F (q.1, pointParam))
        (Pi.single p X + w, (), t) =
      F (axisScale p t (Pi.single p X + w), pointParam) - F (Pi.single p X, pointParam) := by
  have hf : ContDiff ℝ ∞ fun u ↦ F (u, pointParam) :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  rw [sq_mul_axisZoom p (isSmoothAlongFibres_const_slice hf) (fun _ ↦ hA _),
    show ((Pi.single p X : Fin (n + 1) → ℝ) + w) p = X by simp [hw]]

/-- **At the level a steep tube has no point on its wall**: the coordinates after the axis, or,
when there are none, those before it, are within its size. -/
theorem abs_lt_of_level {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hA : ∀ w, IsAxisFunction (fun x ↦ F (x, w)) p) {lo hi r δ X t : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hrows : IsRowSteep p lo hi r δ 1 fun u ↦ F (u, pointParam))
    (hsides : IsSideSteep p lo hi r δ r 1 fun u ↦ F (u, pointParam)) (hX : X ∈ uIcc lo hi)
    (ht : t ∈ Ioc (0 : ℝ) 1) {v : Fin (n + 1) → ℝ} (hv : v p = X)
    (hb : ∀ j, j ≠ p → |v j| ≤ t * δ)
    (hlev : if (p : ℕ) < n then (∀ j, j < p → |v j| ≤ t * r) ∧
        2 * (F (v, pointParam) - F (Pi.single p X, pointParam)) ≤ t ^ 2 * r
      else -(t ^ 2 * r) ≤ 2 * (F (v, pointParam) - F (Pi.single p X, pointParam)))
    {j : Fin (n + 1)} (hj : j ≠ p) (hfree : (p : ℕ) < n → p < j) : |v j| < t * δ := by
  obtain ⟨ht₀, ht₁⟩ := ht
  obtain ⟨w, hw, -, hwj, e⟩ := exists_axisScale_eq ht₀ hδ.le hv hb
  have hz := sq_mul_axisZoom_tube hF hA X t hw
  rw [e] at hz
  have hf : ContDiff ℝ ∞ fun u ↦ F (u, pointParam) :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hup : ((Pi.single p X : Fin (n + 1) → ℝ) + w) p = X := by simp [hw]
  have hne : ∀ i, i ≠ p → ((Pi.single p X : Fin (n + 1) → ℝ) + w) i = t⁻¹ * v i :=
    fun i hi ↦ by simp [hi, hwj i hi]
  suffices |t⁻¹ * v j| < δ by
    rwa [abs_mul, abs_inv, abs_of_pos ht₀, inv_mul_lt_iff₀ ht₀] at this
  rw [← hne j hj]
  have ht2 : (0 : ℝ) < t ^ 2 := pow_pos ht₀ 2
  split_ifs at hlev with hpn
  · refine IsSteepSides.abs_lt (isSmoothAlongFibres_const_slice hf) (fun _ ↦ hA _) hsides hδ hr
      hr.le (by norm_num) (u := Pi.single p X + w) (t := t) (by rwa [hup]) ⟨ht₀.le, ht₁⟩
      (fun i hi ↦ ?_) ?_ (hfree hpn)
    · rw [hne i hi.ne, abs_mul, abs_inv, abs_of_pos ht₀, inv_mul_le_iff₀ ht₀]
      exact hlev.1 i hi
    · exact le_of_mul_le_mul_left (by linarith [hlev.2]) ht2
  · refine IsSteepRows.abs_lt (isSmoothAlongFibres_const_slice hf) (fun _ ↦ hA _) hrows hδ
      (u := Pi.single p X + w) (t := t) (i := j) (by rwa [hup]) ⟨ht₀.le, ht₁⟩ (fun v hv ↦ ?_) ?_
      (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hj; have := j.isLt; omega))
    · rw [show v = 0 from funext fun i ↦ hv i (Fin.le_def.2 (by omega)), map_zero]
    · exact le_of_mul_le_mul_left (by linarith) ht2

section Member

variable {W₀ : Set (Fin (k + (n + 1)) → ℝ)} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) D ψ F sg)
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (hc : IsBirthChart p (memberOverPoint σ.M s) dom φ G sh) (hn : 1 ≤ n) (hW₀ : IsOpen W₀)
  {y a : Fin (k + (n + 1)) → ℝ} (ha : a ∈ foldPoints σ (y (axisDir k n), s)) (haW : a ∈ W₀)
include g hc hn hW₀ ha haW

/-- Two charts with the point of the fold read the axis, the height and the rows alike. -/
theorem IsBirthChart.coord_eq_of_eq {u v : Fin (n + 1) → ℝ} (hu : (u, pointParam) ∈ dom)
    (hv : (v, pointParam) ∈ D) (huv : φ (u, pointParam) = ψ (v, pointParam)) :
    v p = u p ∧ G (u, pointParam) = F (v, pointParam) ∧
      (u p = y (axisDir k n) → ∀ j, j < p → (p : ℕ) + 1 ≤ n + j → v j = u j) := by
  have hvu : v p = u p := by
    have e := congrFun huv (axisDir k n)
    rw [hc.part_axisDir hn hu, g.part_axisDir hn hv] at e
    exact e.symm
  obtain ⟨haD, haψ⟩ := g.exists_eq_single_of_mem_foldPoints hn hW₀ ha haW
  obtain ⟨had, haφ⟩ := (mem_foldPoints_iff hn hc).1 ha
  refine ⟨hvu, by rw [← hc.last_eq _ hu, huv, g.last_eq _ hv], fun hup j hj hj' ↦ ?_⟩
  have hvp := hvu.trans hup
  have e₁ := congrFun huv ⟨k + n + j - ((p : ℕ) + 1), by have := Fin.lt_def.1 hj; omega⟩
  have e₂ := congrFun (haφ.trans haψ.symm)
    ⟨k + n + j - ((p : ℕ) + 1), by have := Fin.lt_def.1 hj; omega⟩
  rw [hc.row_eq _ hu j hj.le hj', g.row_eq _ hv j hj.le hj'] at e₁
  rw [hc.row_eq _ had j hj.le hj', g.row_eq _ haD j hj.le hj'] at e₂
  simp only [hup, hvp, Pi.single_eq_same, Pi.single_eq_of_ne hj.ne, zero_add] at e₁ e₂
  linarith

/-- **A point of the member near the fold in rows and last time is read in the tube.** -/
theorem IsBirthChart.exists_tube_coord {lo hi r δ t : ℝ} (hr : 0 < r) (hδ : r < δ)
    (hrows : IsRowSteep p lo hi r δ 1 fun u ↦ F (u, pointParam))
    (hsides : IsSideSteep p lo hi r δ r 1 fun u ↦ F (u, pointParam))
    (hy : ((0 : Fin 0 → ℝ), y, s) ∈ σ.M) (hX : y (axisDir k n) ∈ uIcc lo hi)
    (ht : t ∈ Ioc (0 : ℝ) 1)
    (htube : ∀ w : Fin (n + 1) → ℝ, ‖w‖ ≤ δ → w p = 0 →
      (axisScale p t (Pi.single p (y (axisDir k n)) + w), pointParam) ∈ D)
    (hrow : ∀ i, IsNarrowRow k n p i → |y i - a i| ≤ t * r)
    (hlast : 2 * |y (Fin.last (k + n)) - a (Fin.last (k + n))| ≤ t ^ 2 * r) :
    ∃ w : Fin (n + 1) → ℝ, w p = 0 ∧ ‖w‖ ≤ δ ∧
      ψ (axisScale p t (Pi.single p (y (axisDir k n)) + w), pointParam) = y := by
  obtain ⟨x, hx, hxe⟩ := (hc.mem_iff y (ExtSimplex.vertex 0)).1 hy
  obtain ⟨haD, haψ⟩ := g.exists_eq_single_of_mem_foldPoints hn hW₀ ha haW
  obtain ⟨had, haφ⟩ := (mem_foldPoints_iff hn hc).1 ha
  have ht₀ := ht.1
  have hδ₀ : 0 < δ := hr.trans hδ
  set X := y (axisDir k n)
  have hxp : x p = X := by
    rw [show X = φ (x, pointParam) (axisDir k n) from (congrFun hxe _).symm]
    exact (hc.part_axisDir hn hx).symm
  have haG : G (Pi.single p X, pointParam) = a (Fin.last (k + n)) := by
    rw [← haφ, hc.last_eq _ had]
  have haF : F (Pi.single p X, pointParam) = a (Fin.last (k + n)) := by
    rw [← haψ, g.last_eq _ haD]
  have hrowx : ∀ j, j < p → (p : ℕ) + 1 ≤ n + j → |x j| ≤ t * r := fun j hj hj' ↦ by
    have hjl := Fin.lt_def.1 hj
    have := hrow ⟨k + n + j - ((p : ℕ) + 1), by omega⟩
      ⟨show k ≤ _ by simp only; omega, show _ < k + n by simp only; omega,
        show k + n ≤ _ by simp only; omega⟩
    rw [← hxe, ← haφ, hc.row_eq _ hx j hj.le hj', hc.row_eq _ had j hj.le hj'] at this
    simpa [hj.ne, hxp] using this
  -- the coordinates of the tube, with the rows of the point where some follow the axis
  let C : Set (Fin (n + 1) → ℝ) := {v | v p = X ∧
    (∀ j, (p : ℕ) < n → j < p → v j = x j) ∧ ∀ j, j ≠ p → |v j| ≤ t * δ}
  have hCD : ∀ v ∈ C, (v, pointParam) ∈ D := fun v ⟨hv, _, hvb⟩ ↦ by
    obtain ⟨w, hw, hwb, -, e⟩ := exists_axisScale_eq ht₀ hδ₀.le hv hvb
    exact e ▸ htube w hwb hw
  have hCc : IsCompact C := by
    refine (isCompact_closedBall (0 : Fin (n + 1) → ℝ) (max |X| (t * δ))).of_isClosed_subset ?_
      fun v ⟨hv, _, hvb⟩ ↦ mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun j ↦ ?_)
    · simp only [C, ofPred_and, ofPred_forall]
      exact (isClosed_eq (continuous_apply p) continuous_const).inter
        ((isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_apply j) continuous_const).inter
        (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const))
    · rcases eq_or_ne j p with rfl | hj
      · exact hv ▸ le_max_left _ _
      · exact (hvb j hj).trans (le_max_right _ _)
  let S : Set (Fin (n + 1) → ℝ) :=
    {u | if (p : ℕ) < n then (∀ j, j ≤ p → u j = x j) ∧
        G (u, pointParam) ≤ a (Fin.last (k + n)) + t ^ 2 * r / 2
      else u p = x p ∧ a (Fin.last (k + n)) - t ^ 2 * r / 2 ≤ G (u, pointParam)}
  have hSdef : ∀ u, u ∈ S ↔ if (p : ℕ) < n then (∀ j, j ≤ p → u j = x j) ∧
      G (u, pointParam) ≤ a (Fin.last (k + n)) + t ^ 2 * r / 2
    else u p = x p ∧ a (Fin.last (k + n)) - t ^ 2 * r / 2 ≤ G (u, pointParam) := fun _ ↦ Iff.rfl
  have hxS : x ∈ S := (hSdef x).2 (by
    obtain ⟨hlow, hhigh⟩ := abs_le.1
      (show |2 * (G (x, pointParam) - a (Fin.last (k + n)))| ≤ t ^ 2 * r by
        rwa [← hc.last_eq _ hx, hxe, abs_mul, abs_two])
    split_ifs with hpn
    exacts [⟨fun _ _ ↦ rfl, by linarith⟩, ⟨rfl, by linarith⟩])
  have hSc : IsPreconnected S := by
    obtain ⟨hconv, -⟩ := convex_fold_level (p := p) hc.contDiff_height hc.isAxisFunction x
      (a (Fin.last (k + n)) + t ^ 2 * r / 2)
    obtain ⟨-, hconv'⟩ := convex_fold_level (p := p) hc.contDiff_height hc.isAxisFunction x
      (a (Fin.last (k + n)) - t ^ 2 * r / 2)
    by_cases hpn : (p : ℕ) < n
    · simpa only [S, if_pos hpn] using hconv.isPreconnected
    · simpa only [S, if_neg hpn] using (hconv' (by omega)).isPreconnected
  have hup : ∀ {u}, u ∈ S → u p = X := fun {u} hu ↦ by
    have := (hSdef u).1 hu
    split_ifs at this with hpn
    exacts [(this.1 p le_rfl).trans hxp, this.1.trans hxp]
  -- it holds a point read in the tube
  have hbase : ∃ v ∈ C, ∃ u ∈ S, (u, pointParam) ∈ dom ∧
      φ (u, pointParam) = ψ (v, pointParam) := by
    let v₀ : Fin (n + 1) → ℝ := fun j ↦
      if j = p then X else if (p : ℕ) < n ∧ j < p then x j else 0
    have hv₀ : v₀ ∈ C := ⟨by simp [v₀], fun j hpn hj ↦ by simp [v₀, hj.ne, hpn, hj], fun j hj ↦ by
      by_cases hjp : (p : ℕ) < n ∧ j < p
      · simp only [v₀, if_neg hj, if_pos hjp]
        exact (hrowx j hjp.2 (by omega)).trans (mul_le_mul_of_nonneg_left hδ.le ht₀.le)
      · simp [v₀, hj, hjp, mul_nonneg ht₀.le hδ₀.le]⟩
    obtain ⟨hv₀M, -⟩ := (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨v₀, hCD _ hv₀, rfl⟩
    obtain ⟨u, hu, hue⟩ := (hc.mem_iff _ (ExtSimplex.vertex 0)).1 hv₀M
    obtain ⟨hvu, hGF, hrd⟩ := g.coord_eq_of_eq hc hn hW₀ ha haW hu (hCD _ hv₀) hue
    have hupX : u p = X := hvu.symm.trans hv₀.1
    refine ⟨v₀, hv₀, u, (hSdef u).2 ?_, hu, hue⟩
    rw [hGF]
    split_ifs with hpn
    · refine ⟨fun j hj ↦ ?_, ?_⟩
      · rcases hj.eq_or_lt with rfl | hj
        · exact hupX.trans hxp.symm
        · rw [← hrd hupX j hj (by omega), hv₀.2.1 j hpn hj]
      · obtain ⟨w, hw, -, hwj, e⟩ := exists_axisScale_eq ht₀ hδ₀.le hv₀.1 hv₀.2.2
        have hz := sq_mul_axisZoom_tube g.contDiff_height g.isAxisFunction X t hw
        rw [e, haF] at hz
        have hneg := axisZoom_nonpos
          (F := fun q : (Fin (n + 1) → ℝ) × Unit ↦ F (q.1, pointParam)) p
          (isSmoothAlongFibres_const_slice
            (g.contDiff_height.comp (contDiff_id.prodMk contDiff_const)))
          (fun _ ↦ g.isAxisFunction _) (u := Pi.single p X + w) (s := ()) (c := t)
          fun j hj ↦ by simp [hj.ne', hwj j hj.ne', v₀, hj.not_gt]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hneg,
          mul_nonneg (sq_nonneg t) hr.le]
    · have hv₀' : v₀ = Pi.single p X := funext fun j ↦ by
        rcases eq_or_ne j p with rfl | hj
        · simp [v₀]
        · simp [v₀, hj, hpn]
      rw [hv₀', haF]
      exact ⟨hupX.trans hxp.symm, by nlinarith [mul_nonneg (sq_nonneg t) hr.le]⟩
  -- and near such a point only such
  have hopen : ∀ v ∈ C, ∀ u ∈ S, (u, pointParam) ∈ dom → φ (u, pointParam) = ψ (v, pointParam) →
      ∀ᶠ v' in 𝓝 v, (∃ u' ∈ S, (u', pointParam) ∈ dom ∧ (v', pointParam) ∈ D ∧
        φ (u', pointParam) = ψ (v', pointParam)) → v' ∈ C := by
    intro v hv u hu hud huv
    obtain ⟨-, hGF, -⟩ := g.coord_eq_of_eq hc hn hW₀ ha haW hud (hCD v hv) huv
    have hlev := (hSdef u).1 hu
    rw [hGF] at hlev
    have hstrict : ∀ j, j ≠ p → ((p : ℕ) < n → p < j) → |v j| < t * δ := fun j hj hfree ↦ by
      refine abs_lt_of_level g.contDiff_height g.isAxisFunction hr hδ₀ hrows hsides hX ht hv.1
        hv.2.2 ?_ hj hfree
      rw [haF]
      split_ifs at hlev ⊢ with hpn
      · exact ⟨fun i hi ↦ (hv.2.1 i hpn hi).symm ▸ hrowx i hi (by omega), by linarith [hlev.2]⟩
      · linarith [hlev.2]
    have hev : ∀ᶠ v' in 𝓝 v, ∀ j, j ≠ p → ((p : ℕ) < n → p < j) → |v' j| < t * δ :=
      eventually_all.2 fun j ↦ by
        by_cases hj : j ≠ p ∧ ((p : ℕ) < n → p < j)
        · exact ((continuous_abs.comp (continuous_apply j)).continuousAt.eventually_lt
            continuousAt_const (hstrict j hj.1 hj.2)).mono fun _ h _ _ ↦ h
        · exact Eventually.of_forall fun _ h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hj
    filter_upwards [hev] with v' hv' ⟨u', hu', hu'd, hv'd, he⟩
    obtain ⟨hvu, -, hrd⟩ := g.coord_eq_of_eq hc hn hW₀ ha haW hu'd hv'd he
    have hrows' : ∀ j, (p : ℕ) < n → j < p → v' j = x j := fun j hpn hj ↦ by
      have h' := (hSdef u').1 hu'
      rw [if_pos hpn] at h'
      rw [hrd (hup hu') j hj (by omega), h'.1 j hj.le]
    refine ⟨hvu.trans (hup hu'), hrows', fun j hj ↦ ?_⟩
    by_cases hfree : (p : ℕ) < n → p < j
    · exact (hv' j hj hfree).le
    · obtain ⟨hpn, hjp⟩ := Classical.not_imp.1 hfree
      have hjp' : j < p := lt_of_le_of_ne (not_lt.1 hjp) hj
      rw [hrows' j hpn hjp']
      exact (hrowx j hjp' (by omega)).trans (mul_le_mul_of_nonneg_left hδ.le ht₀.le)
  obtain ⟨v, hv, -, hve⟩ := g.exists_eq_of_isPreconnected hW₀ hc hSc hCc hCD hbase hopen hxS
  obtain ⟨w, hw, hwb, -, e⟩ := exists_axisScale_eq ht₀ hδ₀.le hv.1 hv.2.2
  exact ⟨w, hw, hwb, by rw [e, ← hve, hxe]⟩

end Member

variable {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} {lo hi eps r : ℝ}

/-- **The horizontal coordinates are near in proportion**: a point of a member whose rows are
within `t` times the size and twice whose last time is within its square times the size of those
of the fold in the core over it has all horizontal coordinates within `t` times the bound of it. -/
theorem IsCrossNarrow.abs_sub_lt_scaled (h : IsCrossNarrow p σ Z s lo hi eps r) (hn : 1 ≤ n)
    (hcharts : HasMemberCharts σ p) {y a : Fin (k + (n + 1)) → ℝ}
    (hy : ((0 : Fin 0 → ℝ), y, s) ∈ σ.M) (hX : y (axisDir k n) ∈ uIcc lo hi)
    (ha : a ∈ foldPoints σ (y (axisDir k n), s)) (haZ : (a, s) ∈ Z) {t : ℝ} (ht : t ∈ Ioc 0 1)
    (hrow : ∀ i, IsNarrowRow k n p i → |y i - a i| ≤ t * r)
    (hlast : 2 * |y (Fin.last (k + n)) - a (Fin.last (k + n))| ≤ t ^ 2 * r)
    {i : Fin (k + (n + 1))} (hi' : i ≠ Fin.last (k + n)) : |y i - a i| < t * eps := by
  obtain ⟨hr, δ, hδ, W₀, D, ψ, F, sg, hW₀, g, hgZ, hrows, hsides, htube⟩ := h
  obtain ⟨dom, φ, G, sh, hc⟩ := hcharts s
  have htube' : ∀ w : Fin (n + 1) → ℝ, ‖w‖ ≤ δ → w p = 0 →
      ((Pi.single p (y (axisDir k n)) + w : Fin (n + 1) → ℝ), pointParam, t) ∈ blowDom p D ∧
        ‖axisBlow p (fun q ↦ horizontal k n (ψ q))
          (Pi.single p (y (axisDir k n)) + w, pointParam, t)‖ < eps := fun w hw hw' ↦
    htube _ hX t ⟨ht.1.le, ht.2⟩ w (mem_closedBall_zero_iff.2 hw) hw'
  obtain ⟨w, hw, hwb, hwy⟩ := g.exists_tube_coord hc hn hW₀ ha (hgZ _ ha.1 haZ) hr hδ hrows
    hsides hy hX ht (fun w hw hw' ↦ (htube' w hw hw').1.2) hrow hlast
  obtain ⟨haD, haψ⟩ := g.exists_eq_single_of_mem_foldPoints hn hW₀ ha (hgZ _ ha.1 haZ)
  induction i using Fin.lastCases with
  | last => exact absurd rfl hi'
  | cast i =>
    have hb := (norm_le_pi_norm _ i).trans_lt (htube' w hwb hw).2
    rw [axisBlow_of_ne p ht.1.ne',
      show ((Pi.single p (y (axisDir k n)) : Fin (n + 1) → ℝ) + w) p = y (axisDir k n) by
        simp [hw], haψ, hwy] at hb
    simp only [horizontal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_of_pos ht.1, inv_mul_lt_iff₀ ht.1] at hb
    exact hb

end TangleGeneral.Higher
