/-
Natural coordinates at removed points with two prongs.
-/
import Canon.Lemmas.Surface.LocallyAffine
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Sets.Opens

/-!
# Coordinates at removed points with two prongs

Let `F` be a transverse pair of measured foliations on the surface less some finitely many
points, the surface itself being `S` and the rest an open subset `U`.  A coordinate `H` at a
removed point whose square is locally the square of the natural coordinates up to translation is
natural away from its centre: it differs from each natural coordinate by `z ↦ ± z + c`.  With the
old coordinates these form the atlas of the surface with those points filled in.

## Main definitions

* `Surface.IsTwoProngChart F q H`: the coordinate `H` at `q`.
* `Surface.liftChart`, `Surface.fillingCharts`: the atlas.

## Main results

* `Surface.exists_sign_of_mem_fillingCharts`: on `U` the atlas is compatible with the old one.
* `Surface.exists_linear_at_centre`: a map which is affine in coordinates round a centre is affine
  at the centre.
-/

open Complex Filter Set Topology TopologicalSpace

noncomputable section

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {U : Opens S}

/-- Near a point of an open subset, a property holds on the subset when it holds on the space. -/
theorem eventually_val_iff {x : U} {p : S → Prop} :
    (∀ᶠ w : U in 𝓝 x, p w) ↔ ∀ᶠ w in 𝓝 (x : S), p w := by
  rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
  exact Iff.rfl

variable (F : TransverseMeasuredFoliations fun x : U => ι x)

/-- The coordinate `H` is centred at the removed point `q`, covers besides it regular points
only, and near them its square is that of a natural coordinate less a constant. -/
def IsTwoProngChart (q : S) (H : OpenPartialHomeomorph S ℂ) : Prop :=
  q ∉ U ∧ q ∈ H.source ∧ H q = 0 ∧
    (∀ x ∈ H.source, x ≠ q → ∃ hx : x ∈ U, (⟨x, hx⟩ : U) ∉ F.singular) ∧
    ∀ e ∈ F.charts, ∀ x ∈ e.source, (x : S) ∈ H.source →
      ∃ a : ℂ, ∀ᶠ w : U in 𝓝 x, (e w - a) ^ 2 = H w ^ 2

variable [Nonempty U]

/-- A coordinate of the open subset as a coordinate of the surface. -/
def liftChart (e : OpenPartialHomeomorph U ℂ) : OpenPartialHomeomorph S ℂ :=
  OpenPartialHomeomorph.trans
    (U.openPartialHomeomorphSubtypeCoe (inferInstance : Nonempty U)).symm e

theorem liftChart_apply (e : OpenPartialHomeomorph U ℂ) (x : U) : liftChart e x = e x := by
  have h := (U.openPartialHomeomorphSubtypeCoe (inferInstance : Nonempty U)).left_inv (mem_univ x)
  simp only [Opens.openPartialHomeomorphSubtypeCoe_coe] at h
  simp [liftChart, h]

theorem coe_mem_liftChart_source (e : OpenPartialHomeomorph U ℂ) (x : U) :
    (x : S) ∈ (liftChart e).source ↔ x ∈ e.source := by
  have h := (U.openPartialHomeomorphSubtypeCoe (inferInstance : Nonempty U)).left_inv (mem_univ x)
  simp only [Opens.openPartialHomeomorphSubtypeCoe_coe] at h
  simp [liftChart, h]

theorem mem_of_mem_liftChart_source {e : OpenPartialHomeomorph U ℂ} {x : S}
    (hx : x ∈ (liftChart e).source) : x ∈ U := by
  simp [liftChart] at hx
  exact hx.1

/-- The old coordinates and those at the removed points with two prongs. -/
def fillingCharts : Set (OpenPartialHomeomorph S ℂ) :=
  {C | (∃ e ∈ F.charts, C = liftChart e) ∨ ∃ q, IsTwoProngChart F q C}

variable {F} {C C' : OpenPartialHomeomorph S ℂ}

/-- The atlas covers regular points only. -/
theorem notMem_singular_of_mem_fillingCharts (hC : C ∈ fillingCharts F) {x : U}
    (hx : (x : S) ∈ C.source) : x ∉ F.singular := by
  rcases hC with ⟨e, he, rfl⟩ | ⟨q, hq, -, -, hreg, -⟩
  · exact disjoint_left.1 (F.disjoint_singular e he) ((coe_mem_liftChart_source e x).1 hx)
  · obtain ⟨h, hsing⟩ := hreg x hx fun e => hq (e ▸ x.2)
    exact hsing

/-- A coordinate of the atlas round a removed point is centred there. -/
theorem isTwoProngChart_of_mem_fillingCharts (hC : C ∈ fillingCharts F) {x : S}
    (hxU : x ∉ U) (hx : x ∈ C.source) : IsTwoProngChart F x C := by
  rcases hC with ⟨e, -, rfl⟩ | ⟨q, hq⟩
  · exact absurd (mem_of_mem_liftChart_source hx) hxU
  · rcases eq_or_ne x q with rfl | hne
    · exact hq
    · exact absurd (hq.2.2.2.1 x hx hne).1 hxU

/-- On the open subset the atlas differs from the old coordinates by `z ↦ ± z + c`. -/
theorem exists_sign_of_mem_fillingCharts (hC : C ∈ fillingCharts F) {x : U}
    (hx : (x : S) ∈ C.source) {e : OpenPartialHomeomorph U ℂ} (he : e ∈ F.charts)
    (hxe : x ∈ e.source) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ w : U in 𝓝 x, C w = ((σ : ℤ) : ℂ) * e w + c := by
  rcases hC with ⟨e', he', rfl⟩ | ⟨q, hq, hqs, hq0, -, hrel⟩
  · obtain ⟨σ, c, h⟩ := F.compatible e he e' he' x ⟨hxe, (coe_mem_liftChart_source e' x).1 hx⟩
    exact ⟨σ, c, h.mono fun w hw => (liftChart_apply e' w).trans hw⟩
  · obtain ⟨a, ha⟩ := hrel e he x hxe hx
    have h0 : C x ≠ 0 := fun h => hq (by
      rw [← C.injOn hx hqs (h.trans hq0.symm)]
      exact x.2)
    have hC : ContinuousAt (fun w : U => C w) x :=
      ContinuousAt.comp (f := fun w : U => (w : S)) (C.continuousAt hx)
        continuous_subtype_val.continuousAt
    have hec : ContinuousAt e x := e.continuousAt hxe
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha.self_of_nhds with h | h
    · have hev : ∀ᶠ w : U in 𝓝 x, e w - a + C w ≠ 0 := by
        refine ((hec.sub continuousAt_const).add hC).eventually_ne ?_
        show e x - a + C x ≠ 0
        rw [h]
        exact fun h2 => h0 (by linear_combination h2 / 2)
      refine ⟨1, -a, (ha.and hev).mono fun w hw => ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw.1 with hw' | hw'
      · simp only [Units.val_one, Int.cast_one]
        linear_combination -hw'
      · exact absurd (by linear_combination hw') hw.2
    · have hev : ∀ᶠ w : U in 𝓝 x, e w - a - C w ≠ 0 := by
        refine ((hec.sub continuousAt_const).sub hC).eventually_ne ?_
        show e x - a - C x ≠ 0
        rw [h]
        exact fun h2 => h0 (by linear_combination -h2 / 2)
      refine ⟨-1, a, (ha.and hev).mono fun w hw => ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw.1 with hw' | hw'
      · exact absurd (by linear_combination hw') hw.2
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        linear_combination hw'

omit [Nonempty U] in
/-- If in coordinates centred at `q` and at `φ q` the map `φ` is affine near the other points,
with linear parts in a given set, it is linear near `q`. -/
theorem exists_linear_at_centre {q : S} (φ : S ≃ₜ S) (hC : IsTwoProngChart F q C)
    (hq' : φ q ∈ C'.source) (hq0 : C' (φ q) = 0) (s : Set (ℂ →L[ℝ] ℂ))
    (h : ∀ x : U, (x : S) ∈ C.source → φ x ∈ C'.source →
      ∃ L ∈ s, ∃ b, ∀ᶠ w : U in 𝓝 x, C' (φ w) = L (C w) + b) :
    ∃ L ∈ s, ∀ᶠ w in 𝓝 q, C' (φ w) = L (C w) := by
  obtain ⟨hqU, hqs, hC0, hreg, -⟩ := hC
  have hV : IsOpen (φ ⁻¹' C'.source) := C'.open_source.preimage φ.continuous
  have ht : C.target ∩ C.symm ⁻¹' (φ ⁻¹' C'.source) ∈ 𝓝 (0 : ℂ) := by
    refine (C.symm.isOpen_inter_preimage hV).mem_nhds ⟨hC0 ▸ C.map_source hqs, ?_⟩
    rw [mem_preimage, ← hC0, C.left_inv hqs]
    exact hq'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hk : ContinuousAt (fun v => C' (φ (C.symm v))) 0 := by
    have h0 := hball (Metric.mem_ball_self hr)
    exact ContinuousAt.comp (f := fun v => φ (C.symm v)) (C'.continuousAt h0.2)
      (φ.continuous.continuousAt.comp (C.continuousAt_symm h0.1))
  obtain ⟨L, hL, hLk⟩ := exists_forall_eq_of_locally_affine hr hk s fun z hz => by
    obtain ⟨hzt, hzs⟩ := hball hz.1
    have hne : C.symm z ≠ q := fun he => hz.2 (by
      rw [mem_singleton_iff, ← hC0, ← he, C.right_inv hzt])
    obtain ⟨hU, -⟩ := hreg _ (C.map_target hzt) hne
    obtain ⟨L, hL, b, hb⟩ := h ⟨_, hU⟩ (C.map_target hzt) hzs
    refine ⟨L, hL, b, ?_⟩
    have hb' : ∀ᶠ w in 𝓝 (C.symm z), C' (φ w) = L (C w) + b :=
      eventually_val_iff (p := fun w => C' (φ w) = L (C w) + b) |>.1 hb
    filter_upwards [(C.continuousAt_symm hzt).eventually hb', C.open_target.mem_nhds hzt]
      with v hv hvt
    rw [hv, C.right_inv hvt]
  refine ⟨L, hL, ?_⟩
  have hev : ∀ᶠ w in 𝓝 q, C w ∈ Metric.ball (0 : ℂ) r :=
    (C.continuousAt hqs).preimage_mem_nhds (by rw [hC0]; exact Metric.ball_mem_nhds 0 hr)
  filter_upwards [hev, C.open_source.mem_nhds hqs] with w hw hws
  have := hLk _ hw
  rw [C.left_inv hws, ← hC0, C.left_inv hqs, hq0, add_zero] at this
  exact this

/-- The atlas is compatible. -/
theorem compatible_fillingCharts {e e' : OpenPartialHomeomorph S ℂ} (he : e ∈ fillingCharts F)
    (he' : e' ∈ fillingCharts F) {x : S} (hx : x ∈ e.source ∩ e'.source) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c := by
  have key : ∀ y : U, (y : S) ∈ e.source → (y : S) ∈ e'.source →
      ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ w : U in 𝓝 y, e' w = ((σ : ℤ) : ℂ) * e w + c := by
    intro y hy hy'
    obtain ⟨E, hE, hyE⟩ := F.exists_chart y (notMem_singular_of_mem_fillingCharts he hy)
    obtain ⟨σ, c, h⟩ := exists_sign_of_mem_fillingCharts he hy hE hyE
    obtain ⟨σ', c', h'⟩ := exists_sign_of_mem_fillingCharts he' hy' hE hyE
    refine ⟨σ' * σ, c' - ((σ' * σ : ℤˣ) : ℤ) * c, (h.and h').mono fun w hw => ?_⟩
    rw [hw.1, hw.2]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      · simp
        ring
  by_cases hxU : x ∈ U
  · obtain ⟨σ, c, h⟩ := key ⟨x, hxU⟩ hx.1 hx.2
    exact ⟨σ, c, eventually_val_iff (p := fun w => e' w = ((σ : ℤ) : ℂ) * e w + c) |>.1 h⟩
  · obtain ⟨L, ⟨σ, rfl⟩, h⟩ := exists_linear_at_centre (C := e) (C' := e') (Homeomorph.refl S)
      (isTwoProngChart_of_mem_fillingCharts he hxU hx.1) hx.2
      (isTwoProngChart_of_mem_fillingCharts he' hxU hx.2).2.2.1
      (range fun σ : ℤˣ => diagMap ((σ : ℤ) : ℝ) ((σ : ℤ) : ℝ)) fun y hy hy' => by
        obtain ⟨σ, c, hσ⟩ := key y hy hy'
        exact ⟨_, ⟨σ, rfl⟩, c, hσ.mono fun w hw => by
          simpa [diagMap_self] using hw⟩
    refine ⟨σ, 0, h.mono fun w hw => ?_⟩
    simpa [diagMap_self] using hw

end Surface

end
