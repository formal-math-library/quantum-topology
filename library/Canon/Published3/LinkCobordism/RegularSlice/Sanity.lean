/-
Tests for regular projections of the time slices of a link cobordism.
-/
import Canon.Published3.LinkCobordism.RegularSlice
import Canon.Published3.Knot.RegularProjection.Sanity
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.Links3.LinkCobordism.LinkSlice

/-!
# Tests for the time slices of link cobordisms

* The slices at the ends are the two links; the slices of the cap are empty, then one point, then
  round circles.
* Where the slice is a link and the surface is not horizontal, transverse crossings and regular
  projections are those of the link.
* The slices of the cap have a regular projection except over its apex; the cylinders over a knot
  with a cusp in its projection, over two circles with touching projections, and over a knot with a
  triple point have no regular slice.
-/

namespace Published3.LinkCobordism

open scoped Manifold ContDiff Topology

open Set

variable {n₀ n₁ n : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {S : Knot.LinkCobordism L₀ L₁} {t : ℝ}

/-! ### Slices -/

/-- Up to the time `0` the slice is the first link. -/
theorem timeSlice_of_nonpos (S : Knot.LinkCobordism L₀ L₁) (ht : t ≤ 0) :
    timeSlice S t = L₀.carrier := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  exact Set.ext (h t (ht.trans_lt hε)).1

/-- From the time `1` on the slice is the second link. -/
theorem timeSlice_of_one_le (S : Knot.LinkCobordism L₀ L₁) (ht : 1 ≤ t) :
    timeSlice S t = L₁.carrier := by
  obtain ⟨ε, hε, h⟩ := S.top'
  exact Set.ext (h t (by linarith)).1

/-- Every slice of the cylinder over a link is the link. -/
theorem timeSlice_cylinder (t : ℝ) : timeSlice (Knot.LinkCobordism.cylinder L) t = L.carrier := rfl

/-- Before the time `1 / 2` the cap has no point. -/
theorem timeSlice_capCobordism_of_lt (ht : t < 1 / 2) : timeSlice Knot.capCobordism t = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h : x 0 ^ 2 + x 1 ^ 2 = Knot.capProfile t := hx.2
  nlinarith [Knot.capProfile_neg ht, sq_nonneg (x 0), sq_nonneg (x 1)]

/-- At the time `1 / 2` the slice of the cap is one point, its apex. -/
theorem timeSlice_capCobordism_half : timeSlice Knot.capCobordism (1 / 2) = {0} := by
  have h0 : Knot.capProfile (1 / 2) = 0 := by
    rw [Knot.capProfile_of_le (by norm_num)]
    norm_num
  ext x
  constructor
  · rintro ⟨h2, h⟩
    have h2 : x 2 = 0 := h2
    have h : x 0 ^ 2 + x 1 ^ 2 = Knot.capProfile (1 / 2) := h
    rw [h0] at h
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext k
    fin_cases k
    · exact hx0
    · exact hx1
    · exact h2
  · rintro rfl
    exact ⟨rfl, by rw [h0]; simp⟩

/-- After the time `1 / 2` the slices of the cap are round horizontal circles. -/
theorem timeSlice_capCobordism_of_gt (ht : 1 / 2 < t) :
    ∃ r > 0, timeSlice Knot.capCobordism t = {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = r} :=
  ⟨_, Knot.capProfile_pos ht, rfl⟩

/-! ### Crossings -/

/-- The two points of a crossing play the same role. -/
theorem IsTransverseCrossing.symm {x y : EuclideanSpace ℝ (Fin 3)}
    (h : IsTransverseCrossing S t x y) : IsTransverseCrossing S t y x := by
  obtain ⟨hx, hy, hne, hp, hl⟩ := h
  refine ⟨hy, hx, hne.symm, hp.symm, fun v hv w hw hv0 hw0 => ?_⟩
  have := hl w hw v hv hw0 hv0
  rw [LinearIndependent.pair_iff] at this ⊢
  exact fun a b hab => (this b a (by rw [add_comm]; exact hab)).symm

/-- If the slice is the link `L`, along which the surface is nowhere horizontal, then its tangent
lines are spanned by the velocity of `L`. -/
theorem mem_sliceTangent_iff (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0) (i : Fin n) (s : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ sliceTangent S t (L i s) ↔ ∃ a : ℝ, v = a • deriv (L i) s :=
  mem_sliceTangent_link_iff h hS i s

/-- If the slice is the link `L`, along which the surface is nowhere horizontal, then two points of
`L` form a transverse crossing exactly if they are different, have the same projection, and the
velocities of the projected link there are linearly independent. -/
theorem isTransverseCrossing_iff (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0) {i j : Fin n}
    {s u : ℝ} :
    IsTransverseCrossing S t (L i s) (L j u) ↔ L i s ≠ L j u ∧
      LinkProjection.shadow L i s = LinkProjection.shadow L j u ∧
      LinearIndependent ℝ
        ![deriv (LinkProjection.shadow L i) s, deriv (LinkProjection.shadow L j) u] :=
  isTransverseCrossing_link_iff h hS

/-- At a transverse crossing the tangent planes of the surface are not horizontal. -/
theorem IsTransverseCrossing.exists_ne_zero {x y : EuclideanSpace ℝ (Fin 3)}
    (h : IsTransverseCrossing S t x y) : ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0 := by
  by_contra! hcon
  have key : ∀ a b : ℝ, ∃ r : ℝ × ℝ, r ≠ 0 ∧ r.1 * a + r.2 * b = 0 := fun a b => by
    by_cases ha : a = 0
    · exact ⟨(1, 0), by simp, by simp [ha]⟩
    · exact ⟨(b, -a), fun h => ha (by simpa using congrArg Prod.snd h), by ring⟩
  have hT : ∀ x ∈ timeSlice S t, ∃ D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ,
      Function.Injective D ∧ tangentConeAt ℝ S.carrier (x, t) = range D := fun x hx => by
    obtain ⟨V, φ, hφ, q, hq, hqx⟩ := S.exists_chart' _ hx
    exact ⟨_, hφ.injective_fderiv hq, hqx ▸ tangentConeAt_eq_range_fderiv hφ hq⟩
  have hD : ∀ (D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ) (r : ℝ × ℝ),
      D r = r.1 • D (1, 0) + r.2 • D (0, 1) := fun D r => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  obtain ⟨hx, hy, -, -, hl⟩ := h
  obtain ⟨D, hDi, hDx⟩ := hT x hx
  obtain ⟨D', hDi', hDy⟩ := hT y hy
  obtain ⟨r, hr, hr0⟩ := key (D' (1, 0)).2 (D' (0, 1)).2
  have hw : ((D' r).1, (0 : ℝ)) = D' r := Prod.ext rfl (by rw [hD]; exact hr0.symm)
  set w := (D' r).1 with hwdef
  have hw0 : w ≠ 0 := fun h0 => hr (hDi' (by rw [← hw, h0, map_zero]; rfl))
  obtain ⟨a, ha, ha0⟩ := key
    (Diagram.planeDet (Diagram.vertProj (D (1, 0)).1) (Diagram.vertProj w))
    (Diagram.planeDet (Diagram.vertProj (D (0, 1)).1) (Diagram.vertProj w))
  have hv : ((D a).1, (0 : ℝ)) = D a := Prod.ext rfl (hcon _ (hDx ▸ mem_range_self a)).symm
  have hv0 : (D a).1 ≠ 0 := fun h0 => ha (hDi (by rw [← hv, h0, map_zero]; rfl))
  have hva : (D a).1 ∈ sliceTangent S t x := by
    show ((D a).1, (0 : ℝ)) ∈ tangentConeAt ℝ S.carrier (x, t)
    rw [hv, hDx]
    exact mem_range_self a
  have hwr : w ∈ sliceTangent S t y := by
    show (w, (0 : ℝ)) ∈ tangentConeAt ℝ S.carrier (y, t)
    rw [hw, hDy]
    exact mem_range_self r
  have h1 := hl _ hva w hwr hv0 hw0
  refine Diagram.planeDet_ne_zero_of_linearIndependent h1 ?_
  rw [hD]
  simp only [Diagram.planeDet, Diagram.vertProj] at ha0 ⊢
  simp at ha0 ⊢
  linarith

/-! ### Regular projections -/

/-- **If the slice is the link `L`, along which the surface is nowhere horizontal, then it has a
regular projection over the whole plane exactly if `L` has a regular projection.** -/
theorem hasRegularProjectionOver_univ_iff (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0) :
    HasRegularProjectionOver S t univ ↔ LinkProjection.IsRegular L := by
  rw [hasRegularProjectionOver_link_iff h hS, LinkProjection.isRegular_iff_exists_isProjectionOf,
    Diagram.exists_isProjectionOf_iff L (fun i s => Diagram.vertProj (L i s)) fun _ _ => rfl]
  simp only [mem_univ, forall_const]

/-- A slice has a regular projection over a region exactly if it has one over every point of the
region. -/
theorem hasRegularProjectionOver_iff_forall {U : Set (EuclideanSpace ℝ (Fin 2))} :
    HasRegularProjectionOver S t U ↔ ∀ p ∈ U, HasRegularProjectionOver S t {p} := by
  constructor
  · intro h p hp
    exact ⟨fun x hx hxp => h.1 x hx (hxp.symm ▸ hp), fun x hx hxp => h.2 x hx (hxp.symm ▸ hp),
      fun x hx y hy hne he hxp => h.3 x hx y hy hne he (hxp.symm ▸ hp),
      fun q hq => h.4 q (hq.symm ▸ hp)⟩
  · intro h
    exact ⟨fun x hx hxp => (h _ hxp).1 x hx rfl, fun x hx hxp => (h _ hxp).2 x hx rfl,
      fun x hx y hy hne he hxp => (h _ hxp).3 x hx y hy hne he rfl,
      fun q hq => (h q hq).4 q rfl⟩

/-! ### Examples -/

/-- The cylinder over a link is nowhere horizontal. -/
theorem exists_mem_tangentConeAt_cylinder (t : ℝ) : ∀ x ∈ L.carrier,
    ∃ w ∈ tangentConeAt ℝ (Knot.LinkCobordism.cylinder L).carrier (x, t), w.2 ≠ 0 := by
  intro x hx
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  exact ⟨(0, 1), (mem_tangentConeAt_cylinder_iff i s t).2 ⟨0, by simp⟩, one_ne_zero⟩

/-- The slices of the cylinder over a link have a regular projection if the link has one. -/
theorem hasRegularProjectionOver_cylinder_iff :
    HasRegularProjectionOver (Knot.LinkCobordism.cylinder L) t univ ↔ LinkProjection.IsRegular L :=
  hasRegularProjectionOver_univ_iff rfl (exists_mem_tangentConeAt_cylinder t)

/-- **The cap has a regular slice over every region of the plane, except at the time `1 / 2` over
its apex**, where the surface is horizontal. -/
theorem hasRegularProjectionOver_capCobordism_iff {U : Set (EuclideanSpace ℝ (Fin 2))} :
    HasRegularProjectionOver Knot.capCobordism t U ↔ t ≠ 1 / 2 ∨ 0 ∉ U := by
  have hproj : Diagram.vertProj 0 = 0 := Diagram.vertProjL.map_zero
  have hplane : ∀ x ∈ timeSlice Knot.capCobordism t, ∀ y ∈ timeSlice Knot.capCobordism t,
      Diagram.vertProj x = Diagram.vertProj y → x = y := fun x hx y hy h =>
    Diagram.eq_of_vertProj_eq_of_apply_two_eq h ((show x 2 = 0 from hx.1).trans hy.1.symm)
  constructor
  · intro h
    by_contra! hcon
    obtain ⟨rfl, h0⟩ := hcon
    have hx : (0 : EuclideanSpace ℝ (Fin 3)) ∈ timeSlice Knot.capCobordism (1 / 2) := by
      rw [timeSlice_capCobordism_half]
      rfl
    obtain ⟨w, hw, hw0⟩ := h.exists_ne_zero 0 hx (by rwa [hproj])
    have h1 := (eq_of_mem_tangentConeAt_cap hx hw).2
    have h2 : deriv Knot.capProfile (1 / 2) = 4 := by
      have h3 : Knot.capProfile =ᶠ[𝓝 (1 / 2)] fun u => 4 * (u - 1 / 2) := by
        filter_upwards [Iio_mem_nhds (show (1 / 2 : ℝ) < 11 / 20 by norm_num)] with u hu
        exact Knot.capProfile_of_le (le_of_lt hu)
      rw [h3.deriv_eq]
      simp
    rw [h2] at h1
    simp at h1
    exact hw0 h1
  · intro h
    have hreg : ∀ x ∈ timeSlice Knot.capCobordism t, Diagram.vertProj x ∈ U → 1 / 2 < t := by
      intro x hx hxU
      rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
      · rw [timeSlice_capCobordism_of_lt ht] at hx
        exact absurd hx (notMem_empty x)
      · rw [timeSlice_capCobordism_half, mem_singleton_iff] at hx
        rw [hx, hproj] at hxU
        exact (h.elim (fun h => h rfl) fun h => h hxU).elim
      · exact ht
    refine ⟨fun x hx hxU => exists_mem_tangentConeAt_cap hx (hreg x hx hxU),
      fun x hx _ v hv hv0 h0 => hv0 ?_, fun x hx y hy hne hp _ => absurd (hplane x hx y hy hp) hne,
      fun p _ => ?_⟩
    · exact Diagram.eq_of_vertProj_eq_of_apply_two_eq (h0.trans hproj.symm)
        (eq_of_mem_tangentConeAt_cap hx hv).1
    · refine (Set.encard_le_one_iff_subsingleton.2 ?_).trans (by norm_num)
      exact fun x hx y hy => hplane x hx.1 y hy.1 (hx.2.trans hy.2.symm)

/-- The points of the kinked unknot `t ↦ (sin t, sin t cos t, cos t)` with the parameters `0` and
`π` form a transverse crossing of its projection, in every slice of the cylinder over it. -/
theorem isTransverseCrossing_kinkKnot :
    IsTransverseCrossing (Knot.LinkCobordism.cylinder (Knot.kinkKnot 0)) t (Knot.kinkKnot 0 0 0)
      (Knot.kinkKnot 0 0 Real.pi) := by
  refine (isTransverseCrossing_iff rfl (exists_mem_tangentConeAt_cylinder t)).2 ⟨fun h => ?_, ?_, ?_⟩
  · have h2 : Real.cos 0 + 0 = Real.cos Real.pi + 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    norm_num at h2
  · refine LinkProjection.mk_eq_mk_iff.2 ⟨?_, ?_⟩
    · exact Real.sin_zero.trans Real.sin_pi.symm
    · show Real.sin 0 * Real.cos 0 = Real.sin Real.pi * Real.cos Real.pi
      simp
  · show LinearIndependent ℝ ![deriv (fun u => Diagram.vertProj (Knot.kinkKnotCurve 0 u)) 0,
      deriv (fun u => Diagram.vertProj (Knot.kinkKnotCurve 0 u)) Real.pi]
    rw [LinkProjection.deriv_vertProj_mk (Knot.hasDerivAt_kinkKnotCurve 0 0),
      LinkProjection.deriv_vertProj_mk (Knot.hasDerivAt_kinkKnotCurve 0 Real.pi)]
    exact LinkProjection.linearIndependent_of_det_ne_zero (by norm_num)

/-- The slices of the cylinder over a knot with a cusp in its projection are not regular. -/
theorem not_hasRegularProjectionOver_cuspKnot : ¬ HasRegularProjectionOver
    (Knot.LinkCobordism.cylinder LinkProjection.cuspKnot) t univ := fun h =>
  LinkProjection.not_isRegular_cuspKnot.1 (hasRegularProjectionOver_cylinder_iff.1 h)

/-- The slices of the cylinder over a knot whose projection has a triple point are not regular. -/
theorem not_hasRegularProjectionOver_roseKnot : ¬ HasRegularProjectionOver
    (Knot.LinkCobordism.cylinder LinkProjection.roseKnot) t univ := fun h =>
  LinkProjection.not_isRegular_roseKnot.1 (hasRegularProjectionOver_cylinder_iff.1 h)

/-- The circles `t ↦ (cos t, sin t, 0)` and `t ↦ (2 + cos t, sin t, 1)` have no transverse crossing
over the point `(1, 0)`, where their projections touch. -/
theorem not_isTransverseCrossing_tangentLink :
    ¬ IsTransverseCrossing (Knot.LinkCobordism.cylinder LinkProjection.tangentLink) t
      (LinkProjection.tangentLink 0 0) (LinkProjection.tangentLink 1 Real.pi) := fun h =>
  LinkProjection.tangentLink_touch.2.2.2
    ((isTransverseCrossing_iff rfl (exists_mem_tangentConeAt_cylinder t)).1 h).2.2

end Published3.LinkCobordism
