/-
Tests for movies, event times and general position of link cobordisms.
-/
import Canon.Lemmas.Links3.Knot.EventTimeChange
import Canon.Lemmas.Links3.Knot.RaisedCurves
import Canon.Lemmas.Links3.LinkCobordism.MorseSlice
import Canon.Lemmas.Links3.LinkCobordism.MovingSlice
import Canon.Published3.Knot.GenericHomotopy.Sanity
import Canon.Published3.Knot.LinkFamily.Sanity
import Canon.Published3.LinkCobordism.CriticalPoint.Sanity
import Canon.Published3.LinkCobordism.GeneralPosition
import Canon.Published3.LinkCobordism.RegularSlice.Sanity

/-!
# Tests for movies, event times and general position of link cobordisms

* Every moving link is the movie of a link cobordism.  A movie that shows a moving link meets no
  critical point of the time.
* The cap, the cup and the saddle have one Morse event.
* Every event is irregular at one point of the plane only.  Reidemeister events are isolated and no
  Morse events, and nothing happens in the movie of a link at rest.
* The cap, the cup and the saddle are in general position, and so is the cylinder over a link with a
  regular projection; the ends of a surface in general position have regular projections.  Isotopic
  links with regular projections are joined by a surface in general position.
-/

namespace Published3.LinkCobordism

open scoped Manifold ContDiff Topology
open Set Diagram

variable {n₀ n₁ n : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {S : Knot.LinkCobordism L₀ L₁} {a b t e u : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
  {F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### Movies -/

/-- The positions of a moving link are smooth functions of the time and the parameter. -/
theorem contDiff_toFun (F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => F.toFun p.1 i p.2 :=
  Knot.Link.contMDiff_prod_iff_contDiff.1 (F.contMDiff' i)

/-- The frames of a movie are links, and strictly between its ends the surface is nowhere horizontal
along them. -/
theorem IsMovie.exists_link (h : IsMovie S a b F) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ⇑K = F.toFun u ∧ timeSlice S (a + u * (b - a)) = K.carrier ∧ (u ∈ Ioo (0 : ℝ) 1 →
        ∀ x ∈ K.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, a + u * (b - a)), w.2 ≠ 0) := by
  obtain ⟨K, hK⟩ := F.exists_link' u hu
  refine ⟨K, hK, ?_, fun hu' x hx => ?_⟩
  · rw [h.2 u hu, Knot.Link.carrier, hK]
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    rw [hK]
    refine exists_ne_zero_of_family (c := fun u s => F.toFun u i s) h.1 (contDiff_toFun F i)
      (fun v hv s => ?_) hu' s
    rw [h.2 v hv]
    exact mem_iUnion.2 ⟨i, s, rfl⟩

/-- Times of a movie, measured by its own clock. -/
theorem exists_mem_Ioo_eq (hab : a < b) (ht : t ∈ Ioo a b) :
    ∃ u ∈ Ioo (0 : ℝ) 1, a + u * (b - a) = t := by
  have h := sub_pos.2 hab
  refine ⟨(t - a) / (b - a),
    ⟨div_pos (sub_pos.2 ht.1) h, (div_lt_one h).2 (by linarith [ht.2])⟩, ?_⟩
  rw [div_mul_cancel₀ _ h.ne']
  ring

/-- A movie of a moving link meets no critical point of the time. -/
theorem IsMovie.not_isCriticalPoint (h : IsMovie S a b F) (ht : t ∈ Ioo a b) :
    ¬ IsCriticalPoint S (x, t) := by
  obtain ⟨u, hu, rfl⟩ := exists_mem_Ioo_eq h.1 ht
  obtain ⟨K, -, hK, hS⟩ := h.exists_link ⟨hu.1.le, hu.2.le⟩
  intro hc
  have hx := Sanity.mem_carrier_of_isCriticalPoint hc
  obtain ⟨w, hw, hw0⟩ := hS hu x (hK ▸ hx)
  exact hw0 ((isCriticalPoint_iff_tangent hx).1 hc w hw)

/-- The links at the two ends of a movie are isotopic. -/
theorem IsMovie.exists_isotopicB (h : IsMovie S a b F) :
    ∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      timeSlice S a = K.carrier ∧ timeSlice S b = K'.carrier ∧ K.IsotopicB K' := by
  obtain ⟨K, hK, h0, -⟩ := h.exists_link ⟨le_rfl, zero_le_one⟩
  obtain ⟨K', hK', h1, -⟩ := h.exists_link ⟨zero_le_one, le_rfl⟩
  exact ⟨K, K', by simpa using h0, by simpa using h1,
    (LinkFamilySanity.isotopicB_iff K K').2 ⟨F, hK.symm, hK'.symm⟩⟩

/-- The movie of the cylinder over a link shows the link at rest. -/
theorem isMovie_cylinder (hab : a < b) : ∃ F, IsMovie (Knot.LinkCobordism.cylinder L) a b F ∧
    ∀ u, F.toFun u = L :=
  ⟨⟨fun _ => L, fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 ((L.contDiff i).comp contDiff_snd),
    fun _ _ => ⟨L, rfl⟩⟩, ⟨hab, fun _ _ => rfl⟩, fun _ => rfl⟩

/-! ### Morse events -/

/-- On a surface over the plane `x₂ = 0` the Morse events are the nondegenerate critical points of
the time that are alone on their level. -/
theorem isMorseEvent_iff_of_flat (hS : ∀ p ∈ S.carrier, p.1 2 = 0) : IsMorseEvent S e x ↔
    (∃ k, HasMorseIndex S (x, e) k) ∧ ∀ y, IsCriticalPoint S (y, e) → y = x := by
  have hplane : ∀ {y z}, y ∈ timeSlice S e → z ∈ timeSlice S e → vertProj y = vertProj z → y = z :=
    fun hy hz h => eq_of_vertProj_eq_of_apply_two_eq h ((hS _ hy).trans (hS _ hz).symm)
  constructor
  · intro h
    refine ⟨h.exists_hasMorseIndex, fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := h.exists_hasMorseIndex
    by_contra hne
    refine (hasRegularProjectionOver_iff_of_flat hS).1 h.hasRegularProjectionOver y
      (fun h1 => hne ?_) hy
    exact hplane (Sanity.mem_carrier_of_isCriticalPoint hy) (Sanity.mem_carrier_of_isCriticalPoint
      (Sanity.isCriticalPoint_of_hasMorseIndex hk)) h1
  · rintro ⟨⟨k, hk⟩, h⟩
    have hx := Sanity.mem_carrier_of_isCriticalPoint (Sanity.isCriticalPoint_of_hasMorseIndex hk)
    refine ⟨⟨k, hk⟩, fun v hv hv0 h0 => hv0 ?_, fun y hy hyx => hplane hy hx hyx,
      (hasRegularProjectionOver_iff_of_flat hS).2 fun y hy hc => hy (congrArg vertProj (h y hc))⟩
    exact eq_of_vertProj_eq_of_apply_two_eq (h0.trans vertProjL.map_zero.symm)
      (apply_two_eq_zero_of_flat hS hx hv)

/-- The birth of a circle in the cap is a Morse event. -/
theorem isMorseEvent_capCobordism : IsMorseEvent Knot.capCobordism (1 / 2) 0 :=
  (isMorseEvent_iff_of_flat (S := Knot.capCobordism) fun _ hp => hp.1).2
    ⟨⟨0, Sanity.hasMorseIndex_capCobordism⟩, fun _ hy =>
      congrArg Prod.fst (Sanity.isCriticalPoint_capCobordism_iff.1 hy)⟩

/-- The death of a circle in the cup is a Morse event. -/
theorem isMorseEvent_cupCobordism : IsMorseEvent Knot.cupCobordism (1 / 2) 0 :=
  (isMorseEvent_iff_of_flat fun p hp => ((Knot.mem_image_capFlip_iff p.1 p.2).1 hp).1).2
    ⟨⟨2, Sanity.hasMorseIndex_cupCobordism⟩, fun _ hy =>
      congrArg Prod.fst (Sanity.isCriticalPoint_cupCobordism_iff.1 hy)⟩

/-- The saddle, at which two circles are joined to one, is a Morse event. -/
theorem isMorseEvent_saddleCobordism : IsMorseEvent Knot.saddleCobordism (1 / 2) 0 :=
  (isMorseEvent_iff_of_flat (S := Knot.saddleCobordism) fun _ hp => hp.1).2
    ⟨⟨1, Sanity.hasMorseIndex_saddleCobordism⟩, fun _ hy =>
      congrArg Prod.fst (Sanity.isCriticalPoint_saddleCobordism_iff.1 hy)⟩

/-- At a Morse event the surface is horizontal at one point, so that the slice has no regular
projection. -/
theorem IsMorseEvent.not_hasRegularProjectionOver (h : IsMorseEvent S e x) :
    ¬ HasRegularProjectionOver S e univ := by
  obtain ⟨k, hk⟩ := h.exists_hasMorseIndex
  have hc := Sanity.isCriticalPoint_of_hasMorseIndex hk
  have hx := Sanity.mem_carrier_of_isCriticalPoint hc
  intro hr
  obtain ⟨w, hw, hw0⟩ := hr.exists_ne_zero x hx (mem_univ _)
  exact hw0 ((isCriticalPoint_iff_tangent hx).1 hc w hw)

/-- The cylinder over a link has no Morse events. -/
theorem not_isMorseEvent_cylinder : ¬ IsMorseEvent (Knot.LinkCobordism.cylinder L) e x := fun h =>
  let ⟨_, hk⟩ := h.exists_hasMorseIndex
  Sanity.not_isCriticalPoint_cylinder L (Sanity.isCriticalPoint_of_hasMorseIndex hk)

/-- The diffeomorphism of space that exchanges the last two coordinates. -/
private noncomputable def upright : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 1 2)).toContinuousLinearEquiv.toDiffeomorph

/-- The surface at which a circle is born has to be transverse to the direction of the projection:
for the cap in a vertical plane, whose circles are projected to segments, the birth is no Morse
event. -/
theorem exists_vertical_cap : ∃ (K₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 0) (K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1) (S : Knot.LinkCobordism K₀ K₁),
    timeSlice S (1 / 2) = {0} ∧ HasMorseIndex S (0, 1 / 2) 0 ∧ ¬ IsMorseEvent S (1 / 2) 0 := by
  have hmap : ∀ x k, upright x k = x (Equiv.swap 1 2 k) := fun x k => rfl
  have h0 : upright 0 = 0 := by
    ext k
    rw [hmap]
    rfl
  have hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) upright x) := fun x =>
    (upright.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨S, hS⟩ := Knot.LinkCobordism.exists_spaceMap Knot.capCobordism upright
    (L₀' := (Knot.unlink 0).map upright upright.contMDiff upright.injective hd)
    (L₁' := Knot.unknot.map upright upright.contMDiff upright.injective hd)
    (fun _ _ => rfl) fun _ _ => rfl
  have hmem : ∀ x t, x ∈ timeSlice Knot.capCobordism t → upright x ∈ timeSlice S t := by
    intro x t hx
    show (upright x, t) ∈ S.carrier
    rw [hS]
    exact ⟨(x, t), hx, rfl⟩
  have hslice : timeSlice S (1 / 2) = {0} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ?_)
    · obtain ⟨⟨y, t⟩, hy, hyx⟩ : (x, 1 / 2) ∈ Knot.spaceProd upright '' Knot.capCobordism.carrier :=
        hS ▸ hx
      obtain ⟨hyx, ht⟩ : upright y = x ∧ t = 1 / 2 := Prod.ext_iff.1 hyx
      have hy' : y ∈ timeSlice Knot.capCobordism (1 / 2) := ht ▸ hy
      rw [timeSlice_capCobordism_half, mem_singleton_iff] at hy'
      rw [← hyx, hy']
      exact h0
    · rw [← h0]
      exact hmem 0 _ (timeSlice_capCobordism_half ▸ rfl)
  refine ⟨_, _, S, hslice, ?_, fun h => ?_⟩
  · have := Sanity.hasMorseIndex_capCobordism.image upright hS
    rwa [Knot.spaceProd_apply, h0] at this
  · set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with hvdef
    have hγ : HasDerivAt (fun s : ℝ => (s • v, 1 / 2 + s ^ 2 / 4)) (v, (0 : ℝ)) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      · simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4).const_add (1 / 2)
    have hv : v ∈ sliceTangent S (1 / 2) 0 := by
      have h1 := (hγ.hasFDerivAt.hasFDerivWithinAt (s := Ioo (-1 / 4) (1 / 4))).mapsTo_tangent_cone
        (show (1 : ℝ) ∈ tangentConeAt ℝ (Ioo (-1 / 4) (1 / 4)) (0 : ℝ) by
          rw [tangentConeAt_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))]
          exact mem_univ _)
      have h1' : (v, (0 : ℝ)) ∈ tangentConeAt ℝ
          ((fun s : ℝ => (s • v, 1 / 2 + s ^ 2 / 4)) '' Ioo (-1 / 4) (1 / 4)) (0, 1 / 2) := by
        simpa using h1
      refine tangentConeAt_mono ?_ h1'
      rintro _ ⟨s, hs, rfl⟩
      have h2 := hmem (s • EuclideanSpace.single 1 1) (1 / 2 + s ^ 2 / 4) ⟨by simp, by
        rw [Knot.capProfile_of_le (by nlinarith [hs.1, hs.2])]
        simp
        ring⟩
      have h3 : upright (s • EuclideanSpace.single 1 1) = s • v := by
        ext k
        rw [hmap]
        fin_cases k <;> simp [Equiv.swap_apply_def, hvdef]
      rwa [h3] at h2
    refine h.vertProj_ne_zero v hv (by simp [hvdef]) ?_
    ext k
    fin_cases k <;> simp [vertProj, hvdef]

/-- The birth of a circle beside a link at rest is a Morse event exactly if the link has a regular
projection and does not pass above or below the point of birth. -/
theorem isMorseEvent_beside_iff (h : Knot.capCobordism.AvoidsLink L) :
    IsMorseEvent (Knot.capCobordism.beside L h) (1 / 2) 0 ↔
      LinkProjection.IsRegular L ∧ ∀ y ∈ L.carrier, vertProj y ≠ 0 := by
  have hproj : vertProj 0 = 0 := vertProjL.map_zero
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ timeSlice Knot.capCobordism (1 / 2) :=
    timeSlice_capCobordism_half ▸ rfl
  have hcap := hasRegularProjectionOver_beside_iff (U := {0}ᶜ) (t := 1 / 2) h fun x hx => by
    rw [timeSlice_capCobordism_half, mem_singleton_iff] at hx
    simp [hx, hproj]
  have hcyl : (∀ y ∈ L.carrier, vertProj y ≠ 0) →
      (HasRegularProjectionOver (Knot.LinkCobordism.cylinder L) (1 / 2) {0}ᶜ ↔
        LinkProjection.IsRegular L) := fun hL => by
    rw [← hasRegularProjectionOver_cylinder_iff (t := 1 / 2), hasRegularProjectionOver_iff_forall,
      hasRegularProjectionOver_iff_forall (U := univ)]
    refine ⟨fun hr p _ => ?_, fun hr p _ => hr p trivial⟩
    by_cases hp : p = 0
    · have hn : ∀ x ∈ L.carrier, vertProj x ∉ ({p} : Set (EuclideanSpace ℝ (Fin 2))) :=
        fun x hx hxp => hL x hx (hxp.trans hp)
      refine ⟨fun x hx hxp => absurd hxp (hn x hx), fun x hx hxp => absurd hxp (hn x hx),
        fun x hx y _ _ _ hxp => absurd hxp (hn x hx), ?_⟩
      rintro q rfl
      rw [(eq_empty_of_forall_notMem fun x hx => hn x hx.1 hx.2 :
        {x ∈ timeSlice (Knot.LinkCobordism.cylinder L) (1 / 2) | vertProj x = q} = ∅)]
      simp
    · exact hr p hp
  constructor
  · intro hm
    have hL : ∀ y ∈ L.carrier, vertProj y ≠ 0 := fun y hy hy0 =>
      h _ h0 (hm.eq_of_vertProj_eq y (Or.inr hy) (hy0.trans hproj.symm) ▸ hy)
    exact ⟨(hcyl hL).1 (hcap.1 (hproj ▸ hm.hasRegularProjectionOver)), hL⟩
  · rintro ⟨hr, hL⟩
    refine ⟨⟨0, Sanity.hasMorseIndex_capCobordism.beside h⟩, fun v hv hv0 hp => hv0 ?_, ?_, ?_⟩
    · have h1 : (v, (0 : ℝ)) ∈ tangentConeAt ℝ Knot.capCarrier (0, 1 / 2) :=
        tangentConeAt_beside h h0 ▸ hv
      exact eq_of_vertProj_eq_of_apply_two_eq (hp.trans hproj.symm)
        (eq_of_mem_tangentConeAt_cap h0 h1).1
    · rintro y (hy | hy) hy0
      · have hy : y ∈ timeSlice Knot.capCobordism (1 / 2) := hy
        rwa [timeSlice_capCobordism_half] at hy
      · exact absurd (hy0.trans hproj) (hL y hy)
    · rw [hproj]
      exact hcap.2 ((hcyl hL).2 hr)

/-! ### Reidemeister events -/

/-- At a Reidemeister event the slice is irregular over one point of the plane only. -/
theorem IsReidemeisterEvent.exists_irregular_point (h : IsReidemeisterEvent S e) :
    ∃ p, HasRegularProjectionOver S e {p}ᶜ ∧ ¬ HasRegularProjectionOver S e univ := by
  obtain ⟨n, F, a, b, u, h, hu, rfl, he⟩ := h
  obtain ⟨K, hK, hKS, hS⟩ := h.exists_link ⟨hu.1.le, hu.2.le⟩
  have hc : (fun i s => vertProj (F.toFun u i s)) = fun i s => vertProj (K i s) := by rw [hK]
  rcases he with ⟨-, i, s, he⟩ | ⟨-, i, j, s, r, he⟩ | ⟨-, i, j, k, s, r, q, he⟩
  exacts [exists_irregular_point_of_isCuspTime hKS (hS hu) hc he,
    exists_irregular_point_of_isTangencyTime hKS (hS hu) hc he,
    exists_irregular_point_of_isTripleTime hKS (hS hu) hc he]

/-- Shortly before and shortly after a Reidemeister event the slices have regular projections. -/
theorem IsReidemeisterEvent.eventually_hasRegularProjectionOver (h : IsReidemeisterEvent S e) :
    ∀ᶠ t in 𝓝[≠] e, HasRegularProjectionOver S t univ := by
  obtain ⟨n, F, a, b, u, h, hu, rfl, he⟩ := h
  have hab := (sub_pos.2 h.1).ne'
  have h1 : ∀ᶠ v in 𝓝[≠] u, HasRegularProjectionOver S (a + v * (b - a)) univ := by
    filter_upwards [PlaneHomotopy.eventually_isGeneric_of_event he,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hu.1 hu.2)] with v hv hv01
    obtain ⟨K, hK, hKS, hS⟩ := h.exists_link ⟨hv01.1.le, hv01.2.le⟩
    exact (hasRegularProjectionOver_univ_iff_isGeneric hKS (hS hv01)).2 (by rw [hK]; exact hv)
  have h2 : Filter.Tendsto (fun t => (t - a) / (b - a)) (𝓝[≠] (a + u * (b - a))) (𝓝[≠] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Filter.Tendsto (fun t => (t - a) / (b - a)) (𝓝 (a + u * (b - a)))
          (𝓝 ((a + u * (b - a) - a) / (b - a))) := ContinuousAt.tendsto (by fun_prop)
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hab] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht h3
      refine ht (?_ : t = a + u * (b - a))
      rw [← (h3 : (t - a) / (b - a) = u), div_mul_cancel₀ _ hab, add_sub_cancel]
  filter_upwards [h2.eventually h1] with t ht
  rwa [div_mul_cancel₀ _ hab, add_sub_cancel] at ht

/-- A Morse event is no Reidemeister event. -/
theorem IsMorseEvent.not_isReidemeisterEvent (h : IsMorseEvent S e x) :
    ¬ IsReidemeisterEvent S e := by
  rintro ⟨n, F, a, b, u, hM, hu, rfl, -⟩
  obtain ⟨k, hk⟩ := h.exists_hasMorseIndex
  have hab := sub_pos.2 hM.1
  exact hM.not_isCriticalPoint ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    (Sanity.isCriticalPoint_of_hasMorseIndex hk)

/-- At an event time the slice has no regular projection. -/
theorem IsEventTime.not_hasRegularProjectionOver (h : IsEventTime S e) :
    ¬ HasRegularProjectionOver S e univ := by
  rcases h with ⟨x, h⟩ | h
  · exact h.not_hasRegularProjectionOver
  · exact h.exists_irregular_point.choose_spec.2

/-- Nothing happens in the movie of a link at rest, even if its projection is not regular. -/
theorem not_isEventTime_cylinder : ¬ IsEventTime (Knot.LinkCobordism.cylinder L) e := by
  rintro (⟨x, h⟩ | h)
  · exact not_isMorseEvent_cylinder h
  · obtain ⟨t, ht⟩ := h.eventually_hasRegularProjectionOver.exists
    exact h.exists_irregular_point.choose_spec.2
      (hasRegularProjectionOver_cylinder_iff.2 (hasRegularProjectionOver_cylinder_iff.1 ht))

/-! ### General position -/

/-- Near its two ends a surface is nowhere horizontal. -/
theorem exists_ne_zero_of_end (S : Knot.LinkCobordism L₀ L₁) (ht : t ≤ 0 ∨ 1 ≤ t)
    (hx : x ∈ timeSlice S t) : ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0 := by
  have h : ∀ᶠ r in 𝓝 t, x ∈ timeSlice S r := by
    rcases ht with ht | ht
    · obtain ⟨ε, hε, h⟩ := S.bottom'
      filter_upwards [Iio_mem_nhds (ht.trans_lt hε)] with r hr
      exact ((h r hr).1 x).2 (((h t (ht.trans_lt hε)).1 x).1 hx)
    · obtain ⟨ε, hε, h⟩ := S.top'
      have ht' : 1 - ε < t := by linarith
      filter_upwards [Ioi_mem_nhds ht'] with r hr
      exact ((h r hr).1 x).2 (((h t ht').1 x).1 hx)
  refine ⟨(0, 1), ?_, one_ne_zero⟩
  have h1 : HasDerivAt (fun r : ℝ => (x, r)) ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h2 := (h1.hasFDerivAt.hasFDerivWithinAt (s := {r | x ∈ timeSlice S r})).mapsTo_tangent_cone
    (show (1 : ℝ) ∈ tangentConeAt ℝ {r | x ∈ timeSlice S r} t by
      rw [tangentConeAt_of_mem_nhds h]
      exact mem_univ _)
  refine tangentConeAt_mono ?_ (by simpa using h2)
  rintro _ ⟨r, hr, rfl⟩
  exact hr

/-- **The ends of a surface in general position have regular projections.** -/
theorem IsInGeneralPosition.isRegular_ends (h : IsInGeneralPosition S) :
    LinkProjection.IsRegular L₀ ∧ LinkProjection.IsRegular L₁ := by
  obtain ⟨T, -, h⟩ := h
  obtain ⟨t, ht, htT⟩ := (Iio_infinite (0 : ℝ)).exists_notMem_finset T
  obtain ⟨r, hr, hrT⟩ := (Ioi_infinite (1 : ℝ)).exists_notMem_finset T
  have h0 := timeSlice_of_nonpos S (le_of_lt ht)
  have h1 := timeSlice_of_one_le S (le_of_lt hr)
  exact ⟨(hasRegularProjectionOver_univ_iff h0 fun x hx =>
      exists_ne_zero_of_end S (Or.inl (le_of_lt ht)) (h0 ▸ hx)).1 (h t htT),
    (hasRegularProjectionOver_univ_iff h1 fun x hx =>
      exists_ne_zero_of_end S (Or.inr (le_of_lt hr)) (h1 ▸ hx)).1 (h r hrT)⟩

/-- The cylinder over a link is in general position exactly if the link has a regular projection. -/
theorem isInGeneralPosition_cylinder_iff :
    IsInGeneralPosition (Knot.LinkCobordism.cylinder L) ↔ LinkProjection.IsRegular L :=
  ⟨fun h => h.isRegular_ends.1, fun h => ⟨∅, by simp, fun _ _ =>
    hasRegularProjectionOver_cylinder_iff.2 h⟩⟩

/-- A surface over the plane `x₂ = 0` with a single critical level, which is a Morse event, is in
general position. -/
theorem isInGeneralPosition_of_flat (hS : ∀ p ∈ S.carrier, p.1 2 = 0) (he : IsMorseEvent S e x)
    (h : ∀ p, IsCriticalPoint S p → p.2 = e) : IsInGeneralPosition S :=
  ⟨{e}, fun _ ht => Or.inl ⟨x, Finset.mem_singleton.1 ht ▸ he⟩, fun t ht =>
    (hasRegularProjectionOver_iff_of_flat hS).2 fun y _ hc =>
      ht (Finset.mem_singleton.2 (h (y, t) hc))⟩

/-- The cap is in general position. -/
theorem isInGeneralPosition_capCobordism : IsInGeneralPosition Knot.capCobordism :=
  isInGeneralPosition_of_flat (fun _ hp => hp.1) isMorseEvent_capCobordism fun _ hc =>
    congrArg Prod.snd (Sanity.isCriticalPoint_capCobordism_iff.1 hc)

/-- The cup is in general position. -/
theorem isInGeneralPosition_cupCobordism : IsInGeneralPosition Knot.cupCobordism :=
  isInGeneralPosition_of_flat (fun p hp => ((Knot.mem_image_capFlip_iff p.1 p.2).1 hp).1)
    isMorseEvent_cupCobordism fun _ hc =>
      congrArg Prod.snd (Sanity.isCriticalPoint_cupCobordism_iff.1 hc)

/-- The saddle is in general position. -/
theorem isInGeneralPosition_saddleCobordism : IsInGeneralPosition Knot.saddleCobordism :=
  isInGeneralPosition_of_flat (fun _ hp => hp.1) isMorseEvent_saddleCobordism fun _ hc =>
    congrArg Prod.snd (Sanity.isCriticalPoint_saddleCobordism_iff.1 hc)

/-- **A movie of a moving link is in general position if the projections of the link are.** -/
theorem IsMovie.isInGeneralPosition (h : IsMovie S 0 1 F)
    (hF : PlaneHomotopy.IsInGeneralPosition fun u i s => vertProj (F.toFun u i s)) :
    IsInGeneralPosition S := by
  refine ⟨hF.finite_setOf_not_isGeneric.toFinset, fun e he => Or.inr ?_, fun t ht => ?_⟩
  · rw [Set.Finite.mem_toFinset] at he
    obtain ⟨h1, h2⟩ := (hF.2 e he.1).resolve_left he.2
    exact ⟨n, F, 0, 1, e, h, h1, by ring, h2⟩
  · rw [Set.Finite.mem_toFinset] at ht
    obtain ⟨u, hu, htu, hg, hS⟩ : ∃ u ∈ Icc (0 : ℝ) 1, timeSlice S t = timeSlice S u ∧
        Reidemeister.IsGeneric (2 * Real.pi) (fun i s => vertProj (F.toFun u i s)) ∧
          ∀ x ∈ timeSlice S t, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0 := by
      rcases le_or_gt t 0 with h0 | h0
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (timeSlice_of_nonpos S h0).trans
          (timeSlice_of_nonpos S le_rfl).symm, hF.isGeneric_ends.1,
          fun _ => exists_ne_zero_of_end S (Or.inl h0)⟩
      rcases le_or_gt 1 t with h1 | h1
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, (timeSlice_of_one_le S h1).trans
          (timeSlice_of_one_le S le_rfl).symm, hF.isGeneric_ends.2,
          fun _ => exists_ne_zero_of_end S (Or.inr h1)⟩
      refine ⟨t, ⟨h0.le, h1.le⟩, rfl, by_contra fun hg => ht ⟨⟨h0.le, h1.le⟩, hg⟩, fun x hx => ?_⟩
      obtain ⟨K, -, hK, hS⟩ := h.exists_link ⟨h0.le, h1.le⟩
      rw [sub_zero, mul_one, zero_add] at hK hS
      exact hS ⟨h0, h1⟩ x (hK ▸ hx)
    obtain ⟨K, hK, hKS, -⟩ := h.exists_link hu
    rw [sub_zero, mul_one, zero_add, ← htu] at hKS
    exact (hasRegularProjectionOver_univ_iff_isGeneric hKS fun x hx => hS x (hKS ▸ hx)).2
      (by rw [hK]; exact hg)

/-- A circle that is born above or below a strand of a link spoils the general position. -/
theorem not_isInGeneralPosition_beside (h : Knot.capCobordism.AvoidsLink L)
    (hL : ∃ y ∈ L.carrier, vertProj y = 0) :
    ¬ IsInGeneralPosition (Knot.capCobordism.beside L h) := by
  obtain ⟨y, hy, hy0⟩ := hL
  have h0 : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ Knot.capCobordism.carrier :=
    Sanity.mem_carrier_of_isCriticalPoint (Sanity.isCriticalPoint_capCobordism_iff.2 rfl)
  have hc := Sanity.isCriticalPoint_of_hasMorseIndex (Sanity.hasMorseIndex_capCobordism.beside h)
  rintro ⟨T, hT, hr⟩
  have hmem : 1 / 2 ∈ T := by
    by_contra hn
    obtain ⟨w, hw, hw0⟩ := (hr _ hn).exists_ne_zero 0 (Or.inl h0) trivial
    exact hw0 ((isCriticalPoint_iff_tangent (Or.inl h0)).1 hc w hw)
  rcases hT _ hmem with ⟨x, hx⟩ | ⟨m, F, a, b, u, hM, hu, hu', -⟩
  · obtain ⟨k, hk⟩ := hx.exists_hasMorseIndex
    have hxc := Sanity.isCriticalPoint_of_hasMorseIndex hk
    rcases Sanity.mem_carrier_of_isCriticalPoint hxc with hx1 | hx1
    · have hx2 : x ∈ timeSlice Knot.capCobordism (1 / 2) := hx1
      rw [timeSlice_capCobordism_half, mem_singleton_iff] at hx2
      subst hx2
      have h1 := hx.eq_of_vertProj_eq y (Or.inr hy) (hy0.trans vertProjL.map_zero.symm)
      exact h _ h0 (h1 ▸ hy)
    · obtain ⟨w, hw, hw0⟩ := exists_mem_tangentConeAt_cylinder (L := L) (1 / 2) x hx1
      exact hw0 ((isCriticalPoint_iff_tangent (Or.inr hx1)).1 hxc w
        (tangentConeAt_mono subset_union_right hw))
  · have hab := sub_pos.2 hM.1
    exact hM.not_isCriticalPoint ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩ hc

/-- Every moving link is the movie of a link cobordism, with a clock that rests near the two ends.
-/
theorem exists_isMovie
    (G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) :
    ∃ (S : Knot.LinkCobordism (G 0) (G 1)) (F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) n), IsMovie S 0 1 F ∧ ∀ u, F.toFun u = G (clock u) := by
  obtain ⟨hs, S, hS⟩ := exists_timeSlice_eq G hG
  exact ⟨S, ⟨fun u => G (clock u), fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hs i),
    fun u _ => ⟨G (clock u), rfl⟩⟩, ⟨one_pos, fun u _ => by
      rw [sub_zero, mul_one, zero_add, hS]
      rfl⟩, fun _ => rfl⟩

/-- **Isotopic links with regular projections are joined by a surface in general position.** -/
theorem exists_isInGeneralPosition (h : L.IsotopicB L') (hL : LinkProjection.IsRegular L)
    (hL' : LinkProjection.IsRegular L') :
    ∃ S : Knot.LinkCobordism L L', IsInGeneralPosition S := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hreg : ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      LinkProjection.IsRegular K →
        Reidemeister.IsGeneric (2 * Real.pi) fun i s => vertProj (K i s) := fun K hK =>
    (hasRegularProjectionOver_univ_iff_isGeneric (S := Knot.LinkCobordism.cylinder K) (t := 0) rfl
      (exists_mem_tangentConeAt_cylinder 0)).1 (hasRegularProjectionOver_cylinder_iff.2 hK)
  obtain ⟨G, hG, h0, h1, -, hpos⟩ := PlaneHomotopy.exists_isInGeneralPosition F
    (fun i => Knot.Link.contMDiff_prod_iff_contDiff.1 (hF i)) (hreg _ hL) (hreg _ hL') one_pos
  obtain ⟨S, F', hS, hF'⟩ := exists_isMovie G hG
  have key : ∃ S : Knot.LinkCobordism (G 0) (G 1), IsInGeneralPosition S := by
    refine ⟨S, hS.isInGeneralPosition ?_⟩
    simp only [hF']
    exact hpos.comp_time (σ := clock) (Knot.contDiff_smoothStep _ _) (fun u _ => clock_mem u)
      fun u _ hu => deriv_clock_ne_zero hu
  rwa [h0, h1] at key

/-- If the projection of a moving link passes through a cusp, a tangency or a triple point halfway,
then this is a Reidemeister event of a link cobordism. -/
theorem exists_isReidemeisterEvent
    (G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2)
    (h : PlaneHomotopy.IsCuspAt (fun u i s => vertProj (G u i s)) (1 / 2) ∨
      PlaneHomotopy.IsTangencyAt (fun u i s => vertProj (G u i s)) (1 / 2) ∨
        PlaneHomotopy.IsTripleAt (fun u i s => vertProj (G u i s)) (1 / 2)) :
    ∃ S : Knot.LinkCobordism (G 0) (G 1), IsReidemeisterEvent S (1 / 2) ∧
      timeSlice S (1 / 2) = (G (1 / 2)).carrier := by
  obtain ⟨S, F, hS, hF⟩ := exists_isMovie G hG
  have hc := clock_half
  have hd := (deriv_clock_ne_zero (u := 1 / 2) (by rw [hc]; constructor <;> norm_num)).2
  have hs : ContDiff ℝ ∞ clock := Knot.contDiff_smoothStep _ _
  refine ⟨S, ⟨n, F, 0, 1, 1 / 2, hS, by constructor <;> norm_num, by ring, ?_⟩, ?_⟩
  · simp only [hF]
    rw [← hc] at h
    exact h.imp (fun h => h.comp_time hs hd)
      (Or.imp (fun h => h.comp_time hs hd) fun h => h.comp_time hs hd)
  · have h1 := hS.2 (1 / 2) (by constructor <;> norm_num)
    rw [sub_zero, mul_one, zero_add, hF, hc] at h1
    exact h1

/-- First move: limaçons pass through the cardioid, where a loop is born. -/
theorem exists_isReidemeisterEvent_limacon : ∃ (K₀ K₁ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1) (S : Knot.LinkCobordism K₀ K₁), IsReidemeisterEvent S (1 / 2) ∧
    timeSlice S (1 / 2) = K.carrier ∧ ∀ i s, vertProj (K i s) = Limacon.limacon 1 s := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 1 / 2 + Real.smoothTransition u :=
    contDiff_const.add Real.smoothTransition.contDiff
  obtain ⟨G, hG, hGc⟩ := Knot.Link.exists_family_over_limacon hg fun u => by
    linarith [Real.smoothTransition.nonneg u]
  have h1 : 1 / 2 + Real.smoothTransition (1 / 2) = 1 := by
    rw [Real.smoothTransition_half]
    norm_num
  obtain ⟨S, hS, hS'⟩ := exists_isReidemeisterEvent G hG (Or.inl (by
    simp only [hGc]
    refine (PlaneHomotopy.isCuspAt_limacon_iff hg (by rw [h1]; norm_num)).2 ⟨h1, ?_⟩
    rw [(Real.smoothTransition_hasDerivAt_half.const_add (1 / 2)).deriv]
    norm_num))
  exact ⟨_, _, _, S, hS, hS', fun i s => by rw [hGc, h1]⟩

/-- Second move: two circles touch while they pass each other at different heights. -/
theorem exists_isReidemeisterEvent_pair : ∃ (K₀ K₁ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 2) (S : Knot.LinkCobordism K₀ K₁), IsReidemeisterEvent S (1 / 2) ∧
    timeSlice S (1 / 2) = K.carrier ∧ ∀ i s, vertProj (K i s) = MovingCircles.pair 2 i s := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 3 - 2 * u :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  obtain ⟨G, hG, hGc⟩ := Knot.Link.exists_family_over_circlesAt
    (P := fun u => ![(0, 0), (3 - 2 * u, 0)]) fun i => by
      fin_cases i
      exacts [contDiff_const, hg.prodMk contDiff_const]
  obtain ⟨S, hS, hS'⟩ := exists_isReidemeisterEvent G hG (Or.inr (Or.inl (by
    simp only [hGc]
    refine (PlaneHomotopy.isTangencyAt_pair_iff hg (by norm_num)).2 ⟨by norm_num, ?_⟩
    rw [(((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).const_sub 3).deriv]
    norm_num)))
  refine ⟨_, _, _, S, hS, hS', fun i s => ?_⟩
  rw [hGc, show (3 : ℝ) - 2 * (1 / 2) = 2 by norm_num]
  rfl

/-- Third move: one of three circles passes above or below the crossing of the two others. -/
theorem exists_isReidemeisterEvent_three : ∃ (K₀ K₁ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 3) (S : Knot.LinkCobordism K₀ K₁), IsReidemeisterEvent S (1 / 2) ∧
    timeSlice S (1 / 2) = K.carrier ∧ ∀ i s, vertProj (K i s) = MovingCircles.three 1 i s := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 1 / 2 + u := contDiff_const.add contDiff_id
  obtain ⟨G, hG, hGc⟩ := Knot.Link.exists_family_over_circlesAt
    (P := fun u => ![(1, 0), (0, 1), (-(3 / 5 * (1 / 2 + u)), -(4 / 5 * (1 / 2 + u)))]) fun i => by
      fin_cases i
      exacts [contDiff_const, contDiff_const,
        (contDiff_const.mul hg).neg.prodMk (contDiff_const.mul hg).neg]
  obtain ⟨S, hS, hS'⟩ := exists_isReidemeisterEvent G hG (Or.inr (Or.inr (by
    simp only [hGc]
    refine (PlaneHomotopy.isTripleAt_three_iff hg (by norm_num) (by norm_num)).2 ⟨by norm_num, ?_⟩
    rw [((hasDerivAt_id' (1 / 2 : ℝ)).const_add (1 / 2)).deriv]
    norm_num)))
  refine ⟨_, _, _, S, hS, hS', fun i s => ?_⟩
  rw [hGc, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]
  rfl

end Published3.LinkCobordism
