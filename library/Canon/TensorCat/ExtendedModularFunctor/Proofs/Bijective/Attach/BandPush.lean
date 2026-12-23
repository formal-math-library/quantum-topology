/-
The isotopy of a glued surface which moves a band across the seam.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.Radial
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# Moving a band across a seam

In a glued surface the outsides of the unit discs of the planes of the two glued circles form one
punctured plane, with the coordinate `ζ` on the side of the first and `-1 / ζ` on that of the
second.  The radial move of the band there, extended by the identity, is an isotopy which fixes
the closed discs.

## Main definitions

* `BordismPresentation.ModularFunctor.seamPlane G D`: the punctured plane.
* `BordismPresentation.ModularFunctor.bandPush G D`: the isotopy.

## Main results

* `BordismPresentation.ModularFunctor.injOn_seamPlane`.
* `BordismPresentation.ModularFunctor.bandPush_seamPlane`, `bandPush_one_of_mem`, `bandPush_disc`.
* `BordismPresentation.ModularFunctor.bijective_bandPush`, `continuous_bandPush`.
-/

open scoped Topology unitInterval
open BordismB BordismB.ParametrizedSurface Metric Set Function Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
  (D : S.index → ℂ → S.surface.carrier)

/-- The punctured plane about the seam: `ζ` is the point `ζ` of the plane of `a` for `1 ≤ |ζ|` and
the point `-1 / ζ` of the plane of `b` inside. -/
def seamPlane (ζ : ℂ) : T.surface.carrier :=
  if 1 ≤ ‖ζ‖ then G.toFun (D a ζ) else G.toFun (D b (-1 / ζ))

/-- The annulus in which the band moves. -/
def bandRange : Set ℂ :=
  {ζ | ‖ζ‖ ∈ Icc (1 / 31 : ℝ) 31}

open Classical in
/-- The isotopy: the radial move of the band in the punctured plane, the identity elsewhere. -/
def bandPush (p : I × T.surface.carrier) : T.surface.carrier :=
  if p.2 ∈ seamPlane G D '' bandRange then
    seamPlane G D (radialMove bandFactor p.1 (invFunOn (seamPlane G D) bandRange p.2))
  else p.2

theorem seamPlane_of_one_le {ζ : ℂ} (h : 1 ≤ ‖ζ‖) : seamPlane G D ζ = G.toFun (D a ζ) :=
  if_pos h

variable (hD : ∀ j, IsOpenEmbedding (D j)) (hDe : ∀ j, EqOn (D j) (S.disc j) (closedBall 0 1))
  (hDd : Pairwise fun j k => Disjoint (range (D j)) (range (D k)))

theorem norm_neg_one_div (ζ : ℂ) : ‖-1 / ζ‖ = ‖ζ‖⁻¹ := by
  simp

theorem ne_zero_of_mem_bandRange {ζ : ℂ} (h : ζ ∈ bandRange) : ζ ≠ 0 := fun h0 => by
  have := h.1
  norm_num [h0] at this

include hD hDe hDd in
theorem seamPlane_of_le_one {ζ : ℂ} (h : ‖ζ‖ ≤ 1) (h0 : ζ ≠ 0) :
    seamPlane G D ζ = G.toFun (D b (-1 / ζ)) := by
  rcases h.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · have hs : ζ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h
    have e : -starRingEnd ℂ ζ = -1 / ζ := by
      rw [← Complex.inv_eq_conj h]
      field_simp
    have hn : ‖-1 / ζ‖ = 1 := by rw [norm_neg_one_div, h, inv_one]
    rw [seamPlane_of_one_le G D h.ge]
    refine (G.toFun_eq_iff _ (mem_body_of_one_le_norm hD hDe hDd a h.ge) _
      (mem_body_of_one_le_norm hD hDe hDd b hn.ge)).2 (Or.inr (Or.inl ⟨ζ, hs, ?_, ?_⟩))
    · exact hDe a (sphere_subset_closedBall hs)
    · rw [e, hDe b (mem_closedBall_zero_iff.2 hn.le)]

/-- The point over `ζ` in the surface before gluing. -/
def seamLift (ζ : ℂ) : S.surface.carrier :=
  if 1 ≤ ‖ζ‖ then D a ζ else D b (-1 / ζ)

include hD hDe hDd in
theorem seamLift_mem {ζ : ℂ} (h0 : ζ ≠ 0) : seamLift (a := a) (b := b) D ζ ∈ S.body := by
  rw [seamLift]
  split_ifs with h
  · exact mem_body_of_one_le_norm hD hDe hDd a h
  · refine mem_body_of_one_le_norm hD hDe hDd b ?_
    rw [norm_neg_one_div]
    exact (one_le_inv₀ (norm_pos_iff.2 h0)).2 (not_le.1 h).le

theorem seamPlane_eq (ζ : ℂ) : seamPlane G D ζ = G.toFun (seamLift (a := a) (b := b) D ζ) :=
  (apply_ite G.toFun _ _ _).symm

include G hD hDe hDd in
/-- Two points of the two planes off the open discs are glued only on the circles. -/
theorem norm_eq_one_of_seam {i j : S.index} {z w : ℂ} (hi : i = a ∨ i = b) (hj : j = a ∨ j = b)
    (h : S.Seam a b (D i z) (D j w) ∨ S.Seam a b (D j w) (D i z)) :
    ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ i ≠ j := by
  have key : ∀ {k l : S.index} {u v : ℂ}, u ∈ sphere (0 : ℂ) 1 → D k v = S.disc l u →
      k = l ∧ ‖v‖ = 1 := fun {k l u v} hu e => by
    rw [← hDe l (sphere_subset_closedBall hu)] at e
    by_cases hkl : k = l
    · subst hkl
      exact ⟨rfl, by rw [(hD k).injective e]; exact mem_sphere_zero_iff_norm.1 hu⟩
    · exact absurd ⟨u, e.symm⟩ (disjoint_left.1 (hDd hkl) (mem_range_self v))
  rcases h with ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩
  · obtain ⟨rfl, hn⟩ := key hu h1
    obtain ⟨rfl, hn'⟩ := key (by simpa using hu) h2
    exact ⟨hn, hn', G.ne⟩
  · obtain ⟨rfl, hn⟩ := key hu h1
    obtain ⟨rfl, hn'⟩ := key (by simpa using hu) h2
    exact ⟨hn', hn, G.ne.symm⟩

include hD hDe hDd in
/-- **The punctured plane is injective.** -/
theorem injOn_seamPlane : InjOn (seamPlane G D) {0}ᶜ := by
  intro ζ hζ η hη h
  rw [seamPlane_eq, seamPlane_eq,
    G.toFun_eq_iff _ (seamLift_mem D hD hDe hDd hζ) _ (seamLift_mem D hD hDe hDd hη)] at h
  have hlt : ∀ {ξ : ℂ}, ξ ≠ 0 → ¬ 1 ≤ ‖ξ‖ → ‖-1 / ξ‖ ≠ 1 := fun {ξ} _ hξ hn => hξ (by
    rw [norm_neg_one_div, inv_eq_one] at hn
    exact hn.ge)
  simp only [seamLift] at h
  split_ifs at h with h1 h2 h2
  · rcases h with h | h
    · exact (hD a).injective h
    · exact absurd rfl (norm_eq_one_of_seam G D hD hDe hDd (.inl rfl) (.inl rfl) h).2.2
  · rcases h with h | h
    · exact absurd ⟨_, h.symm⟩ (disjoint_left.1 (hDd G.ne) (mem_range_self ζ))
    · exact absurd (norm_eq_one_of_seam G D hD hDe hDd (.inl rfl) (.inr rfl) h).2.1
        (hlt hη h2)
  · rcases h with h | h
    · exact absurd ⟨_, h⟩ (disjoint_left.1 (hDd G.ne) (mem_range_self η))
    · exact absurd (norm_eq_one_of_seam G D hD hDe hDd (.inr rfl) (.inl rfl) h).1
        (hlt hζ h1)
  · rcases h with h | h
    · have := (hD b).injective h
      rw [div_eq_mul_inv, div_eq_mul_inv] at this
      simpa using this
    · exact absurd rfl (norm_eq_one_of_seam G D hD hDe hDd (.inr rfl) (.inr rfl) h).2.2

theorem isCompact_bandRange : IsCompact bandRange :=
  (isCompact_closedBall (0 : ℂ) 31).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    fun _ hζ => mem_closedBall_zero_iff.2 hζ.2

include hD hDe hDd in
theorem continuousOn_seamPlane : ContinuousOn (seamPlane G D) bandRange := by
  have hcov : bandRange = bandRange ∩ {ζ | 1 ≤ ‖ζ‖} ∪ bandRange ∩ {ζ | ‖ζ‖ ≤ 1} := by
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.2 fun ζ _ => le_total 1 ‖ζ‖).symm
  have hc : IsClosed bandRange := isCompact_bandRange.isClosed
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (hc.inter (isClosed_le continuous_const continuous_norm))
    (hc.inter (isClosed_le continuous_norm continuous_const))
  · refine (G.continuousOn_toFun.comp (hD a).continuous.continuousOn fun ζ hζ => ?_).congr
      fun ζ hζ => seamPlane_of_one_le G D hζ.2
    exact mem_body_of_one_le_norm hD hDe hDd a hζ.2
  · refine (G.continuousOn_toFun.comp ((hD b).continuous.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun ζ hζ => ne_zero_of_mem_bandRange hζ.1))
      fun ζ hζ => ?_).congr
      fun ζ hζ => seamPlane_of_le_one G D hD hDe hDd hζ.2 (ne_zero_of_mem_bandRange hζ.1)
    refine mem_body_of_one_le_norm hD hDe hDd b ?_
    show 1 ≤ ‖-1 / ζ‖
    rw [norm_neg_one_div]
    exact (one_le_inv₀ (norm_pos_iff.2 (ne_zero_of_mem_bandRange hζ.1))).2 hζ.2

include hD hDe hDd in
theorem injOn_bandRange : InjOn (seamPlane G D) bandRange :=
  (injOn_seamPlane G D hD hDe hDd).mono fun _ h => ne_zero_of_mem_bandRange h

/-- The move of the band keeps its annulus, and only that. -/
theorem radialMove_mem_bandRange_iff (t : I) (ζ : ℂ) :
    radialMove bandFactor t ζ ∈ bandRange ↔ ζ ∈ bandRange := by
  have ht := t.2
  set s : ℝ → ℝ := fun ρ => ρ * ((1 - (t : ℝ)) + t * bandFactor ρ) with hs
  have hn : ‖radialMove bandFactor t ζ‖ = s ‖ζ‖ := by
    have h0 : 0 ≤ (1 - (t : ℝ)) + t * bandFactor ‖ζ‖ := by
      nlinarith [one_le_bandFactor ‖ζ‖, ht.1, ht.2]
    rw [radialMove, norm_smul, Real.norm_of_nonneg h0, mul_comm]
  have hm : StrictMonoOn s (Ici 0) := by
    intro x hx y hy hxy
    rcases ht.1.eq_or_lt with h0 | h0
    · simpa [hs, ← h0] using hxy
    · simp only [hs]
      nlinarith [mul_lt_mul_of_pos_left (strictMonoOn_mul_bandFactor hx hy hxy) h0, ht.2]
  have e1 : s (1 / 31) = 1 / 31 := by
    simp only [hs, bandFactor_of_le le_rfl]
    ring
  have e2 : s 31 = 31 := by simp [hs, bandFactor_of_ge le_rfl]
  show _ ∧ _ ↔ _ ∧ _
  rw [hn]
  have h1 := hm.le_iff_le (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 31)) (norm_nonneg ζ)
  have h2 := hm.le_iff_le (norm_nonneg ζ) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 31))
  rw [e1] at h1
  rw [e2] at h2
  exact and_congr h1 h2

include hD hDe hDd in
theorem bandPush_apply (t : I) {ζ : ℂ} (hζ : ζ ∈ bandRange) :
    bandPush G D (t, seamPlane G D ζ) = seamPlane G D (radialMove bandFactor t ζ) := by
  rw [bandPush, if_pos (mem_image_of_mem _ hζ),
    (injOn_bandRange G D hD hDe hDd).leftInvOn_invFunOn hζ]

theorem bandPush_of_notMem (t : I) {y : T.surface.carrier}
    (hy : y ∉ seamPlane G D '' bandRange) : bandPush G D (t, y) = y :=
  if_neg hy

include hD hDe hDd in
/-- **The isotopy is the move of the band on the whole punctured plane.** -/
theorem bandPush_seamPlane (t : I) {ζ : ℂ} (hζ : ζ ≠ 0) :
    bandPush G D (t, seamPlane G D ζ) = seamPlane G D (radialMove bandFactor t ζ) := by
  by_cases h : ζ ∈ bandRange
  · exact bandPush_apply G D hD hDe hDd t h
  · have h1 : bandFactor ‖ζ‖ = 1 := by
      rcases le_or_gt (1 / 31) ‖ζ‖ with h' | h'
      · exact bandFactor_of_ge (not_le.1 fun h'' => h ⟨h', h''⟩).le
      · exact bandFactor_of_le h'.le
    rw [radialMove_of_eq_one (t : ℝ) h1]
    refine bandPush_of_notMem G D t fun ⟨η, hη, e⟩ => h ?_
    rwa [← injOn_seamPlane G D hD hDe hDd (ne_zero_of_mem_bandRange hη) hζ e]

include hD hDe hDd in
/-- At the end the band between the radii `1 / 16` and `1` is carried, by the factor `16`, to the
one between `1` and `16`. -/
theorem bandPush_one_of_mem {ζ : ℂ} (h : ‖ζ‖ ∈ Icc (1 / 16 : ℝ) 1) :
    bandPush G D (1, seamPlane G D ζ) = seamPlane G D ((16 : ℝ) • ζ) := by
  have h0 : ζ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h.1)
  rw [bandPush_seamPlane G D hD hDe hDd 1 h0, Icc.coe_one, radialMove_one, bandFactor_of_mem h]

include hD hDe hDd in
theorem bandPush_zero (y : T.surface.carrier) : bandPush G D (0, y) = y := by
  by_cases hy : y ∈ seamPlane G D '' bandRange
  · obtain ⟨ζ, hζ, rfl⟩ := hy
    rw [bandPush_apply G D hD hDe hDd 0 hζ, Icc.coe_zero, radialMove_zero]
  · exact bandPush_of_notMem G D 0 hy

include hD hDe hDd in
theorem bijective_bandPush (t : I) : Bijective fun y => bandPush G D (t, y) := by
  have hb := bijective_radialMove continuous_bandFactor one_le_bandFactor
    (fun _ => bandFactor_of_ge) strictMonoOn_mul_bandFactor t.2
  have hin : ∀ {y}, y ∈ seamPlane G D '' bandRange →
      bandPush G D (t, y) ∈ seamPlane G D '' bandRange := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [bandPush_apply G D hD hDe hDd t hζ]
    exact mem_image_of_mem _ ((radialMove_mem_bandRange_iff t ζ).2 hζ)
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · simp only at h
    by_cases hx : x ∈ seamPlane G D '' bandRange <;> by_cases hy : y ∈ seamPlane G D '' bandRange
    · obtain ⟨ζ, hζ, rfl⟩ := hx
      obtain ⟨η, hη, rfl⟩ := hy
      rw [bandPush_apply G D hD hDe hDd t hζ, bandPush_apply G D hD hDe hDd t hη] at h
      rw [hb.1 (injOn_bandRange G D hD hDe hDd ((radialMove_mem_bandRange_iff t ζ).2 hζ)
        ((radialMove_mem_bandRange_iff t η).2 hη) h)]
    · rw [bandPush_of_notMem G D t hy] at h
      exact absurd (h ▸ hin hx) hy
    · rw [bandPush_of_notMem G D t hx] at h
      exact absurd (h.symm ▸ hin hy) hx
    · rwa [bandPush_of_notMem G D t hx, bandPush_of_notMem G D t hy] at h
  · by_cases hy : y ∈ seamPlane G D '' bandRange
    · obtain ⟨η, hη, rfl⟩ := hy
      obtain ⟨ζ, rfl⟩ := hb.2 η
      exact ⟨seamPlane G D ζ,
        bandPush_apply G D hD hDe hDd t ((radialMove_mem_bandRange_iff t ζ).1 hη)⟩
    · exact ⟨y, bandPush_of_notMem G D t hy⟩

include hD hDe hDd in
/-- A point of the surface in the annulus comes from the planes, at a radius below `31` or on the
boundary of the annulus. -/
theorem seamLift_eq_of_toFun {x : S.surface.carrier} (hx : x ∈ S.body) {ζ : ℂ}
    (hζ : ζ ≠ 0) (h : G.toFun x = seamPlane G D ζ) :
    x = seamLift (a := a) (b := b) D ζ ∨ ∃ j, (j = a ∨ j = b) ∧ x ∈ D j '' closedBall 0 1 := by
  rw [seamPlane_eq, G.toFun_eq_iff x hx _ (seamLift_mem D hD hDe hDd hζ)] at h
  refine h.imp id fun h => ?_
  rcases h with ⟨u, hu, rfl, -⟩ | ⟨u, hu, -, rfl⟩
  · exact ⟨a, .inl rfl, u, sphere_subset_closedBall hu, hDe a (sphere_subset_closedBall hu)⟩
  · have hu' : -starRingEnd ℂ u ∈ closedBall (0 : ℂ) 1 := by
      simpa using sphere_subset_closedBall hu
    exact ⟨b, .inr rfl, _, hu', hDe b hu'⟩

include hD hDe hDd in
/-- A closed disc of the glued surface meets no point of the punctured plane. -/
theorem disc_notMem_seamPlane (j : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    T.disc j z ∉ seamPlane G D '' {0}ᶜ := by
  rintro ⟨ζ, hζ, e⟩
  have hbody : T.disc j z ∈ T.body := by
    rw [← e, seamPlane_eq, ← G.image_body]
    exact mem_image_of_mem _ (seamLift_mem D hD hDe hDd hζ)
  have hs := mem_sphere_of_disc_mem_body j hz hbody
  have hk : ∀ k, k = a ∨ k = b → S.disc (G.keep j) z ∉ range (D k) := fun k hk => by
    have hne : G.keep j ∈ range G.keep := mem_range_self j
    rw [G.range_keep] at hne
    have : G.keep j ≠ k := by rintro rfl; simp [hk] at hne
    exact disjoint_left.1 (hDd this) ⟨z, hDe _ hz⟩
  rw [← G.toFun_disc j z hs] at e
  rcases seamLift_eq_of_toFun G D hD hDe hDd (disc_mem_body_of_mem_sphere _ hs) hζ e.symm with
    h | ⟨k, hk', h⟩
  · rw [seamLift] at h
    split_ifs at h
    exacts [hk a (.inl rfl) ⟨_, h.symm⟩, hk b (.inr rfl) ⟨_, h.symm⟩]
  · exact hk k hk' (image_subset_range _ _ h)

include hD hDe hDd in
theorem bandPush_disc (t : I) (j : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    bandPush G D (t, T.disc j z) = T.disc j z :=
  bandPush_of_notMem G D t fun h => disc_notMem_seamPlane G D hD hDe hDd j hz
    (image_mono (fun _ => ne_zero_of_mem_bandRange) h)

include hD hDe hDd in
/-- A point of the surface off the two planes does not move. -/
theorem bandPush_toFun_of_notMem (t : I) {x : S.surface.carrier} (hx : x ∈ S.body)
    (ha : x ∉ D a '' ball 0 31) (hb : x ∉ D b '' ball 0 31) :
    bandPush G D (t, G.toFun x) = G.toFun x := by
  by_cases hy : G.toFun x ∈ seamPlane G D '' bandRange
  · obtain ⟨ζ, hζ, e⟩ := hy
    rcases seamLift_eq_of_toFun G D hD hDe hDd hx (ne_zero_of_mem_bandRange hζ) e.symm with
      h | ⟨j, hj, h⟩
    · have h1 : bandFactor ‖ζ‖ = 1 := by
        rw [seamLift] at h
        split_ifs at h with h'
        · refine bandFactor_of_ge (not_lt.1 fun hlt => ha ?_)
          exact ⟨ζ, mem_ball_zero_iff.2 hlt, h.symm⟩
        · refine bandFactor_of_le (not_lt.1 fun hlt => hb ?_)
          refine ⟨-1 / ζ, mem_ball_zero_iff.2 ?_, h.symm⟩
          rw [norm_neg_one_div, inv_lt_comm₀ (by linarith) (by norm_num)]
          linarith
      rw [← e, bandPush_apply G D hD hDe hDd t hζ, radialMove_of_eq_one (t : ℝ) h1]
    · have : closedBall (0 : ℂ) 1 ⊆ ball 0 31 := closedBall_subset_ball (by norm_num)
      rcases hj with rfl | rfl
      exacts [absurd (image_mono this h) ha, absurd (image_mono this h) hb]
  · exact bandPush_of_notMem G D t hy

include hD hDe hDd in
/-- **The isotopy is continuous.** -/
theorem continuous_bandPush : Continuous (bandPush G D) := by
  set A : Set T.surface.carrier := seamPlane G D '' bandRange with hA
  set B : Set T.surface.carrier := G.toFun '' (S.body \ (D a '' ball 0 31 ∪ D b '' ball 0 31)) ∪
    ⋃ j, T.disc j '' closedBall 0 1 with hB
  have hAc : IsClosed A :=
    (isCompact_bandRange.image_of_continuousOn (continuousOn_seamPlane G D hD hDe hDd)).isClosed
  have hBc : IsClosed B := by
    have hb : IsClosed S.body := by
      refine IsOpen.isClosed_compl (isOpen_iUnion fun j => ?_)
      rw [← image_congr fun z hz => hDe j (ball_subset_closedBall hz)]
      exact (hD j).isOpenMap _ isOpen_ball
    refine (IsCompact.isClosed ?_).union (isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall 0 1).image_of_continuousOn (T.continuousOn_disc j)).isClosed)
    exact (hb.sdiff (((hD a).isOpenMap _ isOpen_ball).union
      ((hD b).isOpenMap _ isOpen_ball))).isCompact.image_of_continuousOn
      (G.continuousOn_toFun.mono sdiff_subset)
  have hcov : (univ : Set (I × T.surface.carrier)) = univ ×ˢ A ∪ univ ×ˢ B := by
    refine (eq_univ_of_forall fun p => ?_).symm
    simp only [mem_union, mem_prod, mem_univ, true_and]
    by_cases hp : p.2 ∈ T.body
    · rw [← G.image_body] at hp
      obtain ⟨x, hx, e⟩ := hp
      rw [← e]
      have key : ∀ j w, D j w ∈ S.body → 1 ≤ ‖w‖ := fun j w hw => not_lt.1 fun hlt => hw
        (mem_iUnion.2 ⟨j, w, mem_ball_zero_iff.2 hlt,
          (hDe j (mem_closedBall_zero_iff.2 hlt.le)).symm⟩)
      by_cases ha : x ∈ D a '' ball 0 31
      · obtain ⟨w, hw, rfl⟩ := ha
        have h1 := key a w hx
        exact Or.inl ⟨w, ⟨le_trans (by norm_num) h1, (mem_ball_zero_iff.1 hw).le⟩,
          seamPlane_of_one_le G D h1⟩
      by_cases hb : x ∈ D b '' ball 0 31
      · obtain ⟨w, hw, rfl⟩ := hb
        have h1 := key b w hx
        have hn := norm_neg_one_div w
        have hw0 : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le h1)
        have hle : ‖-1 / w‖ ≤ 1 := hn ▸ inv_le_one_of_one_le₀ h1
        refine Or.inl ⟨-1 / w, ⟨?_, hle.trans (by norm_num)⟩, ?_⟩
        · rw [hn, one_div]
          exact inv_anti₀ (by linarith) (mem_ball_zero_iff.1 hw).le
        · rw [seamPlane_of_le_one G D hD hDe hDd hle (div_ne_zero (by norm_num) hw0)]
          congr 2
          field_simp
      exact Or.inr (Or.inl ⟨x, ⟨hx, fun h => h.elim ha hb⟩, rfl⟩)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 (not_not.1 hp)
      exact mem_iUnion.2 ⟨j, z, ball_subset_closedBall hz, e⟩
  rw [← continuousOn_univ, hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hAc) (isClosed_univ.prod hBc)
  · have hinv : ContinuousOn (invFunOn (seamPlane G D) bandRange) A := by
      rw [continuousOn_iff_isClosed]
      intro C hC
      refine ⟨seamPlane G D '' (bandRange ∩ C),
        ((isCompact_bandRange.inter_right hC).image_of_continuousOn
        ((continuousOn_seamPlane G D hD hDe hDd).mono inter_subset_left)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hyC, ζ, hζ, rfl⟩
        rw [mem_preimage, (injOn_bandRange G D hD hDe hDd).leftInvOn_invFunOn hζ] at hyC
        exact ⟨⟨ζ, ⟨hζ, hyC⟩, rfl⟩, ζ, hζ, rfl⟩
      · rintro ⟨⟨ζ, ⟨hζ, hζC⟩, rfl⟩, -⟩
        refine ⟨?_, ζ, hζ, rfl⟩
        rwa [mem_preimage, (injOn_bandRange G D hD hDe hDd).leftInvOn_invFunOn hζ]
    refine (ContinuousOn.comp (continuousOn_seamPlane G D hD hDe hDd)
      ((continuous_radialMove continuous_bandFactor).comp_continuousOn
        ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          (hinv.comp continuous_snd.continuousOn fun p hp => hp.2))) fun p hp => ?_).congr
      fun p hp => if_pos hp.2
    obtain ⟨ζ, hζ, e⟩ := hp.2
    exact (radialMove_mem_bandRange_iff p.1 _).2 (invFunOn_mem ⟨ζ, hζ, e⟩)
  · refine continuous_snd.continuousOn.congr fun p hp => ?_
    rcases hp.2 with ⟨x, ⟨hx, hxD⟩, e⟩ | h
    · rw [show p = (p.1, G.toFun x) from Prod.ext rfl e.symm]
      exact bandPush_toFun_of_notMem G D hD hDe hDd p.1 hx (fun h => hxD (.inl h))
        fun h => hxD (.inr h)
    · obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 h
      rw [show p = (p.1, T.disc j z) from Prod.ext rfl e.symm]
      exact bandPush_disc G D hD hDe hDd p.1 j hz

end BordismPresentation.ModularFunctor

end
