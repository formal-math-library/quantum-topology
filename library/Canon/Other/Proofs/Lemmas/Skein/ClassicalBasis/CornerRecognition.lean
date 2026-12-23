import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.DiscParam
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A disc with a corner as a round disc

Near a marked point on its edge a disc may have a corner. When a slit sector of the plane is
embedded as a neighbourhood of the rest of the disc near that point, with the closed right half
plane as the disc, the sector is filled up by the missing flat points: the free part of the surface
and a flat disc are embedded together as a surface in which the disc is smooth. Hence the disc is
a round disc in coordinates of the plane which are smooth off the corner, and which near the corner
differ from the sector coordinates by a local diffeomorphism of the plane.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The slit sector of radius `R` and half angle `π / 2 + η` about the positive axis. -/
def slitSector (R η : ℝ) : Set ℂ :=
  {v | v ∈ Complex.slitPlane ∧ ‖v‖ < R ∧ |v.arg| < Real.pi / 2 + η}

lemma isOpen_slitSector (R η : ℝ) : IsOpen (slitSector R η) := by
  rw [show slitSector R η = (Complex.slitPlane ∩ Complex.arg ⁻¹' {a | |a| < Real.pi / 2 + η}) ∩
    ball 0 R by ext; simp [slitSector]; tauto]
  exact (ContinuousOn.isOpen_inter_preimage
    (fun z hz => (Complex.continuousAt_arg hz).continuousWithinAt) Complex.isOpen_slitPlane
    (isOpen_lt continuous_abs continuous_const)).inter isOpen_ball

lemma mem_slitSector_of_re_nonneg {R η : ℝ} (hη : 0 < η) {v : ℂ} (hre : 0 ≤ v.re) (h0 : v ≠ 0)
    (hR : ‖v‖ < R) : v ∈ slitSector R η := by
  refine ⟨?_, hR, (Complex.abs_arg_le_pi_div_two_iff.2 hre).trans_lt (by linarith)⟩
  rcases hre.eq_or_lt with h | h
  · exact .inr fun him => h0 (Complex.ext h.symm him)
  · exact .inl h

/-- The part of the closed right half plane in which a disc is seen in sector coordinates. -/
def halfDisc (r : ℝ) : Set ℂ := {v | 0 ≤ v.re ∧ v ≠ 0 ∧ ‖v‖ ≤ r}

/-- Sector coordinates at a corner `m` of the closed disc `f`. -/
structure CornerSector (f : closedBall (0 : ℂ) 1 → S.carrier) (m : S.carrier) where
  /-- The coordinates. -/
  map : ℂ → S.carrier
  /-- The radius of the sector. -/
  radius : ℝ
  /-- The excess of the half angle over a right one. -/
  excess : ℝ
  /-- A closed neighbourhood of the corner. -/
  nhd : Set S.carrier
  radius_pos : 0 < radius
  excess_pos : 0 < excess
  contMDiffAt : ∀ v ∈ slitSector radius excess, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ map v
  injOn : InjOn map (slitSector radius excess)
  injective_mfderiv : ∀ v ∈ slitSector radius excess,
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) map v)
  mem_freePoints : ∀ v ∈ slitSector radius excess, map v ∈ S.freePoints
  isClosed_nhd : IsClosed nhd
  nhd_mem : nhd ∈ 𝓝 m
  map_mem_nhd : ∀ v ∈ slitSector radius excess, ‖v‖ ≤ radius / 2 → map v ∈ nhd
  norm_le : ∀ v ∈ slitSector radius excess, map v ∈ nhd → ‖v‖ ≤ radius / 2
  range_inter : range f ∩ nhd = insert m (map '' halfDisc (radius / 2))
  edge_inter : ∀ v ∈ halfDisc (radius / 2), map v ∈ f '' {z | ‖(z : ℂ)‖ = 1} ↔ v.re = 0

namespace CornerSector

variable {f : closedBall (0 : ℂ) 1 → S.carrier} {m : S.carrier} (T : CornerSector f m)

/-- The domain of the coordinates. -/
abbrev sector : Set ℂ := slitSector T.radius T.excess

/-- The free points off the neighbourhood of the corner and those in the sector. -/
def ambient : Set S.carrier := S.freePoints \ T.nhd ∪ T.map '' T.sector

lemma halfDisc_subset : halfDisc (T.radius / 2) ⊆ T.sector := fun v hv =>
  mem_slitSector_of_re_nonneg T.excess_pos hv.1 hv.2.1 (by linarith [hv.2.2, T.radius_pos])

lemma isOpen_image_sector : IsOpen (T.map '' T.sector) :=
  (isOpen_image_of_injOn (isOpen_slitSector _ _)
    (fun v hv => (T.contMDiffAt v hv).continuousAt.continuousWithinAt) T.injOn).1

lemma isOpen_ambient : IsOpen T.ambient :=
  (isOpen_freePoints.sdiff T.isClosed_nhd).union T.isOpen_image_sector

lemma ambient_subset : T.ambient ⊆ S.freePoints :=
  union_subset sdiff_subset (image_subset_iff.2 T.mem_freePoints)

/-- The sector coordinates of a point of the sector. -/
def coord (x : S.carrier) : ℂ := invFunOn T.map T.sector x

lemma coord_map {v : ℂ} (hv : v ∈ T.sector) : T.coord (T.map v) = v :=
  T.injOn.leftInvOn_invFunOn hv

open Classical in
/-- A bump about the corner: one for radii up to a quarter, zero from three eighths on. -/
def bump (x : S.carrier) : ℝ :=
  if x ∈ T.map '' T.sector then Real.smoothTransition (3 - 8 * ‖T.coord x‖ / T.radius) else 0

lemma bump_map {v : ℂ} (hv : v ∈ T.sector) :
    T.bump (T.map v) = Real.smoothTransition (3 - 8 * ‖v‖ / T.radius) := by
  rw [bump, if_pos (mem_image_of_mem _ hv), T.coord_map hv]

lemma bump_eq_one {v : ℂ} (hv : v ∈ T.sector) (h : ‖v‖ ≤ T.radius / 4) : T.bump (T.map v) = 1 := by
  rw [T.bump_map hv]
  refine Real.smoothTransition.one_of_one_le ?_
  have : 8 * ‖v‖ / T.radius ≤ 2 := by rw [div_le_iff₀ T.radius_pos]; linarith
  linarith

lemma exists_of_bump_ne_zero {x : S.carrier} (h : T.bump x ≠ 0) :
    ∃ v ∈ T.sector, ‖v‖ < 3 * T.radius / 8 ∧ T.map v = x := by
  by_cases hx : x ∈ T.map '' T.sector
  · obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨v, hv, ?_, rfl⟩
    by_contra! hle
    refine h (T.bump_map hv ▸ Real.smoothTransition.zero_of_nonpos ?_)
    have : 3 ≤ 8 * ‖v‖ / T.radius := by rw [le_div_iff₀ T.radius_pos]; linarith
    linarith
  · exact absurd (if_neg hx) h

lemma contMDiffAt_coord {v : ℂ} (hv : v ∈ T.sector) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ T.coord (T.map v) :=
  contMDiffAt_invFunOn (isOpen_slitSector _ _) T.contMDiffAt T.injOn T.injective_mfderiv hv

variable {n : ℕ} (e₀ : S.carrier → EuclideanSpace ℝ (Fin n))

/-- The flat points. -/
def flatMap (v : ℂ) : (ℂ × ℝ) × EuclideanSpace ℝ (Fin n) := ((v, 1), 0)

/-- The embedding that is flat round the corner. -/
def blend (x : S.carrier) : (ℂ × ℝ) × EuclideanSpace ℝ (Fin n) :=
  ((T.bump x • T.coord x, T.bump x), (1 - T.bump x) • e₀ x)

lemma blend_map {v : ℂ} (hv : v ∈ T.sector) (h : ‖v‖ ≤ T.radius / 4) :
    T.blend e₀ (T.map v) = flatMap v := by
  simp [blend, flatMap, T.bump_eq_one hv h, T.coord_map hv]

/-- Where the bump is zero near a point it is constant. -/
lemma eventually_bump_eq_zero {x : S.carrier} (hx : x ∈ T.ambient)
    (hx' : x ∉ T.map '' T.sector) : ∀ᶠ y in 𝓝 x, T.bump y = 0 := by
  have hK : x ∉ T.nhd := (hx.resolve_right hx').2
  filter_upwards [T.isClosed_nhd.isOpen_compl.mem_nhds hK] with y hy
  by_contra h
  obtain ⟨v, hv, hvn, rfl⟩ := T.exists_of_bump_ne_zero h
  exact hy (T.map_mem_nhd v hv (by linarith [T.radius_pos]))

lemma contMDiffAt_blend (he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e₀)
    {x : S.carrier} (hx : x ∈ T.ambient) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, (ℂ × ℝ) × EuclideanSpace ℝ (Fin n)) ∞ (T.blend e₀) x := by
  have h₀ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e₀ x := he x
  by_cases hs : x ∈ T.map '' T.sector
  · obtain ⟨v, hv, rfl⟩ := hs
    have hc := T.contMDiffAt_coord hv
    have hR := T.radius_pos
    have hsm : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (3 - 8 * r / T.radius) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have hnv : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) v :=
      contDiffAt_norm ℝ (Complex.slitPlane_ne_zero hv.1)
    have hb : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ T.bump (T.map v) := by
      refine ((hsm.contDiffAt.comp (f := fun w : ℂ => ‖w‖) _
        (by rw [T.coord_map hv]; exact hnv)).contMDiffAt.comp (T.map v) hc).congr_of_eventuallyEq ?_
      filter_upwards [T.isOpen_image_sector.mem_nhds ⟨v, hv, rfl⟩] with y hy
      exact if_pos hy
    exact ((hb.smul hc).prodMk_space hb).prodMk_space
      ((contMDiffAt_const.sub hb).smul h₀)
  · have hev : T.blend e₀ =ᶠ[𝓝 x] fun y => ((((0 : ℂ)), (0 : ℝ)), e₀ y) :=
      (T.eventually_bump_eq_zero hx hs).mono fun y hy => by simp [blend, hy]
    exact ((contMDiffAt_const (c := ((0 : ℂ), (0 : ℝ)))).prodMk_space h₀).congr_of_eventuallyEq hev

lemma injOn_blend (he : Injective e₀) : InjOn (T.blend e₀) T.ambient := fun x _ y _ h => by
  simp only [blend, Prod.mk.injEq] at h
  obtain ⟨⟨hv, hb⟩, h₀⟩ := h
  by_cases hz : T.bump x = 0
  · rw [← hb, hz, sub_zero, one_smul, one_smul] at h₀
    exact he h₀
  · obtain ⟨v, hv', -, rfl⟩ := T.exists_of_bump_ne_zero hz
    obtain ⟨w, hw', -, rfl⟩ := T.exists_of_bump_ne_zero (hb ▸ hz)
    rw [← hb, T.coord_map hv', T.coord_map hw'] at hv
    rw [smul_right_injective ℂ hz hv]

lemma injective_mfderiv_blend (he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e₀)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e₀ x))
    {x : S.carrier} (hx : x ∈ T.ambient) :
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (ℂ × ℝ) × EuclideanSpace ℝ (Fin n)) (T.blend e₀) x) := by
  have hb := (T.contMDiffAt_blend e₀ he hx).mdifferentiableAt (by simp)
  have hbc : ContinuousAt (fun y => (T.blend e₀ y).1.2) x :=
    (continuous_snd.comp continuous_fst).continuousAt.comp
      (T.contMDiffAt_blend e₀ he hx).continuousAt
  by_cases h1 : T.bump x = 1
  · obtain ⟨v, hv, -, rfl⟩ := T.exists_of_bump_ne_zero (x := x) (by rw [h1]; exact one_ne_zero)
    set ρ : (ℂ × ℝ) × EuclideanSpace ℝ (Fin n) → ℂ := fun p => p.1.2⁻¹ • p.1.1
    have hρ : ContDiffAt ℝ ∞ ρ (T.blend e₀ (T.map v)) :=
      ((contDiffAt_fst.snd).inv (by simp [blend, h1])).smul contDiffAt_fst.fst
    have hmap : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ T.map (ρ (T.blend e₀ (T.map v))) := by
      simpa [ρ, blend, h1, T.coord_map hv] using T.contMDiffAt v hv
    have hne : ∀ᶠ y in 𝓝 (T.map v), T.bump y ≠ 0 :=
      hbc.eventually_ne (show T.bump (T.map v) ≠ 0 by rw [h1]; exact one_ne_zero)
    have hev : (fun y => T.map (ρ (T.blend e₀ y))) =ᶠ[𝓝 (T.map v)] id := hne.mono fun y hy => by
      obtain ⟨w, hw, -, rfl⟩ := T.exists_of_bump_ne_zero hy
      simp only [ρ, blend, T.coord_map hw, inv_smul_smul₀ hy, id]
    have hL := (hmap.comp _ hρ.contMDiffAt).mdifferentiableAt (by simp)
    have hid := mfderiv_comp (T.map v) hL hb
    have h' : mfderiv (𝓡∂ 2) (𝓡∂ 2) ((T.map ∘ ρ) ∘ T.blend e₀) (T.map v) =
        ContinuousLinearMap.id ℝ _ := hev.mfderiv_eq.trans mfderiv_id
    rw [h'] at hid
    intro a b hab
    have ha := DFunLike.congr_fun hid a
    have hb' := DFunLike.congr_fun hid b
    exact ha.trans ((congrArg (mfderiv _ _ (T.map ∘ ρ) _) hab).trans hb'.symm)
  · set ρ : (ℂ × ℝ) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun p => (1 - p.1.2)⁻¹ • p.2
    have hρ : ContDiffAt ℝ ∞ ρ (T.blend e₀ x) :=
      ((contDiffAt_const.sub contDiffAt_fst.snd).inv
        (by simpa [blend, sub_eq_zero] using Ne.symm h1)).smul contDiffAt_snd
    have hne : ∀ᶠ y in 𝓝 x, T.bump y ≠ 1 := hbc.eventually_ne h1
    have hev : (ρ ∘ T.blend e₀) =ᶠ[𝓝 x] e₀ := hne.mono fun y hy => by
      simp [ρ, blend, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm hy))]
    have hid := mfderiv_comp x (hρ.contMDiffAt.mdifferentiableAt (by simp)) hb
    intro a b hab
    refine hd x ?_
    have h' : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e₀ x =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ρ ∘ T.blend e₀) x := hev.symm.mfderiv_eq
    rw [h', hid]
    exact congrArg (mfderiv _ _ ρ _) hab

lemma blend_eq_flatMap_iff {x : S.carrier} {v : ℂ} (hv : ‖v‖ < T.radius / 4) :
    T.blend e₀ x = flatMap v ↔ v ∈ T.sector ∧ T.map v = x := by
  refine ⟨fun h => ?_, fun ⟨hs, he⟩ => he ▸ T.blend_map e₀ hs hv.le⟩
  simp only [blend, flatMap, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  obtain ⟨w, hw, -, rfl⟩ := T.exists_of_bump_ne_zero (x := x) (by rw [h2]; exact one_ne_zero)
  rw [h2, one_smul, T.coord_map hw] at h1
  exact ⟨h1 ▸ hw, congrArg T.map h1.symm⟩

/-- The blended surface over an open part of the ambient one, with the flat disc. -/
def blended (U : Set S.carrier) : Set ((ℂ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
  T.blend e₀ '' U ∪ flatMap '' ball 0 (T.radius / 4)

lemma exists_open_blend_image (he : IsEmbedding e₀) {U V : Set S.carrier} (hV : V ⊆ U)
    (hVo : IsOpen V) :
    ∃ O, IsOpen O ∧ T.blend e₀ '' V = T.blended e₀ U ∩ O := by
  obtain ⟨O₀, hO₀, hO₀V⟩ := he.isInducing.isOpen_iff.1 hVo
  set A : Set ((ℂ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
    {p | 0 < p.1.2} ∩ (fun p => p.1.2⁻¹ • p.1.1) ⁻¹' (T.sector ∩ T.map ⁻¹' V)
  set B : Set ((ℂ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
    {p | p.1.2 < 1} ∩ (fun p => (1 - p.1.2)⁻¹ • p.2) ⁻¹' O₀
  have hA : IsOpen A := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_lt continuous_const (by fun_prop))
      ?_
    · exact ((continuous_snd.comp continuous_fst).continuousOn.inv₀ fun p hp => ne_of_gt hp).smul
        (continuous_fst.comp continuous_fst).continuousOn
    · exact ContinuousOn.isOpen_inter_preimage
        (fun v hv => (T.contMDiffAt v hv).continuousAt.continuousWithinAt)
        (isOpen_slitSector _ _) hVo
  have hB : IsOpen B := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_lt (by fun_prop) continuous_const) hO₀
    exact ((continuous_const.sub (continuous_snd.comp continuous_fst)).continuousOn.inv₀
      fun p hp => sub_ne_zero.2 (ne_of_gt hp)).smul continuous_snd.continuousOn
  refine ⟨A ∪ B, hA.union hB, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨.inl ⟨y, hV hy, rfl⟩, ?_⟩
    by_cases hb : T.bump y = 0
    · refine .inr ⟨?_, ?_⟩
      · simp [blend, hb]
      · simpa [blend, hb] using hO₀V.symm.subset hy
    · obtain ⟨v, hv, -, rfl⟩ := T.exists_of_bump_ne_zero hb
      refine .inl ⟨?_, ?_⟩
      · show 0 < T.bump (T.map v)
        rw [T.bump_map hv] at hb ⊢
        exact lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm hb)
      · simp only [mem_preimage, mem_inter_iff, blend, T.coord_map hv, inv_smul_smul₀ hb]
        exact ⟨hv, hy⟩
  · rintro p ⟨⟨y, hy, rfl⟩ | ⟨v, hv, rfl⟩, hp⟩
    · refine ⟨y, ?_, rfl⟩
      rcases hp with ⟨hp0, -, hpV⟩ | ⟨hp1, hp0⟩
      · have hb : T.bump y ≠ 0 := ne_of_gt hp0
        obtain ⟨v, hv', -, rfl⟩ := T.exists_of_bump_ne_zero hb
        simp only [mem_preimage, blend, T.coord_map hv', inv_smul_smul₀ hb] at hpV
        exact hpV
      · refine hO₀V.subset ?_
        simpa [blend, inv_smul_smul₀ (sub_ne_zero.2 (ne_of_gt (show T.bump y < 1 from hp1)))]
          using hp0
    · rcases hp with ⟨-, hpT⟩ | ⟨hp1, -⟩
      · have hpT' : v ∈ T.sector ∩ T.map ⁻¹' V := by simpa [flatMap] using hpT
        exact ⟨T.map v, hpT'.2, T.blend_map e₀ hpT'.1 (by
          rw [mem_ball_zero_iff] at hv; exact hv.le)⟩
      · simp [flatMap] at hp1

lemma exists_open_flat_image {U : Set S.carrier} {V : Set ℂ}
    (hV : V ⊆ ball 0 (T.radius / 4)) (hVo : IsOpen V) :
    ∃ O, IsOpen O ∧ flatMap '' V = T.blended e₀ U ∩ O := by
  set A : Set ((ℂ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
    {p | 0 < p.1.2} ∩ (fun p => p.1.2⁻¹ • p.1.1) ⁻¹' V
  refine ⟨A, ContinuousOn.isOpen_inter_preimage
    (((continuous_snd.comp continuous_fst).continuousOn.inv₀ fun p hp => ne_of_gt hp).smul
        (continuous_fst.comp continuous_fst).continuousOn)
    (isOpen_lt continuous_const (by fun_prop)) hVo, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨.inr ⟨v, hV hv, rfl⟩, by simp [flatMap], by simpa [flatMap] using hv⟩
  · rintro p ⟨⟨y, hy, rfl⟩ | ⟨v, hv, rfl⟩, hp0, hpV⟩
    · have hb : T.bump y ≠ 0 := ne_of_gt hp0
      obtain ⟨v, hv', -, rfl⟩ := T.exists_of_bump_ne_zero hb
      have hvV : v ∈ V := by
        simp only [mem_preimage, blend, T.coord_map hv', inv_smul_smul₀ hb] at hpV
        exact hpV
      exact ⟨v, hvV, (T.blend_map e₀ hv' (mem_ball_zero_iff.1 (hV hvV)).le).symm⟩
    · exact ⟨v, by simpa [flatMap] using hpV, rfl⟩

end CornerSector

/-- Coordinates of the plane in which a disc with a corner at `m` is the disc of radius one about
`1`, the corner being the origin: smooth off the corner and, near it, joined to the sector
coordinates by a smooth map of the plane. -/
structure CornerParam {f : closedBall (0 : ℂ) 1 → S.carrier} {m : S.carrier}
    (T : CornerSector f m) where
  /-- The coordinates. -/
  map : ℂ → S.carrier
  /-- The change to sector coordinates near the corner. -/
  flat : ℂ → ℂ
  /-- The radius in which the change is valid. -/
  flatRadius : ℝ
  /-- An open set about the disc less its corner, on which the coordinates are smooth. -/
  dom : Set ℂ
  map_zero : map 0 = m
  continuousOn : ContinuousOn map (closedBall 1 1)
  injOn : InjOn map (closedBall 1 1)
  image_closedBall : map '' closedBall 1 1 = range f
  image_sphere : map '' sphere 1 1 = f '' {z | ‖(z : ℂ)‖ = 1}
  isOpen_dom : IsOpen dom
  subset_dom : closedBall 1 1 \ {0} ⊆ dom
  contMDiffAt : ∀ z ∈ dom, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ map z
  injective_mfderiv : ∀ z ∈ dom, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) map z)
  contDiff_flat : ContDiff ℝ ∞ flat
  flat_zero : flat 0 = 0
  injective_fderiv_flat : Injective (fderiv ℝ flat 0)
  flatRadius_pos : 0 < flatRadius
  flat_mem : ∀ z ∈ closedBall (1 : ℂ) 1 ∩ ball 0 flatRadius, z ≠ 0 →
    flat z ∈ halfDisc (T.radius / 4) ∧ map z = T.map (flat z)

namespace CornerSector

variable {f : closedBall (0 : ℂ) 1 → S.carrier} {m : S.carrier} (T : CornerSector f m) {n : ℕ}
  {e₀ : S.carrier → EuclideanSpace ℝ (Fin n)}
  (he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e₀) (hei : IsEmbedding e₀)
  (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e₀ x))
  {U : Set S.carrier} (hU : U ⊆ T.ambient)

/-- Plane coordinates of the surface give patches of the blended surface. -/
def blendPatch {P : ℂ → S.carrier} (h : IsPlaneParam P) (hPU : range P ⊆ U) :
    SurfacePatch (T.blended e₀ U) where
  toFun := T.blend e₀ ∘ P
  contDiff := contMDiff_iff_contDiff.1 fun z =>
    (T.contMDiffAt_blend e₀ he (hU (hPU (mem_range_self z)))).comp z (h.contMDiff z)
  injective a b hab := h.injective
    (T.injOn_blend e₀ hei.injective (hU (hPU (mem_range_self a))) (hU (hPU (mem_range_self b))) hab)
  injective_fderiv z := by
    have hc := mfderiv_comp z
      ((T.contMDiffAt_blend e₀ he (hU (hPU (mem_range_self z)))).mdifferentiableAt (by simp))
      ((h.contMDiff z).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    intro a b hab
    rw [hc] at hab
    exact h.injective_mfderiv z
      (T.injective_mfderiv_blend e₀ he hd (hU (hPU (mem_range_self z))) hab)
  mem z := .inl (mem_image_of_mem _ (hPU (mem_range_self z)))
  exists_open_image W hW := by
    rw [image_comp]
    exact T.exists_open_blend_image e₀ hei ((image_subset_range _ _).trans hPU) (h.isOpen_image hW)

@[simp] lemma blendPatch_apply {P : ℂ → S.carrier} (h : IsPlaneParam P) (hPU : range P ⊆ U)
    (z : ℂ) : T.blendPatch he hei hd hU h hPU z = T.blend e₀ (P z) :=
  rfl

/-- The flat disc as a patch of the blended surface. -/
def flatPatch {χ : ℂ → ℂ} (hχ : IsPlaneEmbedding χ) (hball : range χ ⊆ ball 0 (T.radius / 4)) :
    SurfacePatch (T.blended e₀ U) where
  toFun := flatMap ∘ χ
  contDiff := ((hχ.contDiff.prodMk contDiff_const).prodMk contDiff_const)
  injective a b hab := hχ.injective (congrArg (fun p => p.1.1) hab)
  injective_fderiv z := by
    have hd' : HasFDerivAt (flatMap (n := n) ∘ χ)
        (((fderiv ℝ χ z).prod (0 : ℂ →L[ℝ] ℝ)).prod (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n))) z :=
      (((hχ.contDiff.differentiable (by simp) z).hasFDerivAt).prodMk
        (hasFDerivAt_const (1 : ℝ) z)).prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) z)
    rw [hd'.fderiv]
    exact fun a b hab => hχ.injective_fderiv z (congrArg (fun p => p.1.1) hab)
  mem z := .inr (mem_image_of_mem _ (hball (mem_range_self z)))
  exists_open_image W hW := by
    rw [image_comp]
    exact T.exists_open_flat_image e₀ ((image_subset_range _ _).trans hball) (hχ.isOpenMap W hW)

end CornerSector

lemma range_univBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    range (OpenPartialHomeomorph.univBall c r) = ball c r := by
  rw [← OpenPartialHomeomorph.univBall_target c hr,
    ← (OpenPartialHomeomorph.univBall c r).image_source_eq_target]
  simp

namespace CurveDiagram

variable {D : CurveDiagram S} {i : Fin D.numCurves} {f : closedBall (0 : ℂ) 1 → S.carrier}
  {m : S.carrier}

/-- The points of a disc without marked points bounded by an arc are free, apart from the
corner. -/
lemma range_diff_subset_freePoints (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i)
    (hf0 : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) S.marked)
    (hm : D.component i ∩ S.marked = {m}) : range f \ {m} ⊆ S.freePoints := by
  rintro x ⟨hx, hxm⟩
  rw [range_disc_eq, hfe] at hx
  rcases hx with hx | hx
  · exact ⟨openDisc_subset_interior hf hx, Set.disjoint_left.1 hf0 hx⟩
  · have hx' : x ∉ S.marked := fun h => hxm (hm.subset ⟨hx, h⟩)
    obtain ⟨t, ht, rfl⟩ := hx
    rcases mem_innerDomain_or_eq_endParam ht with ht | ⟨hi, b, rfl⟩
    · exact D.isTransverse.mem_freePoints ht
    · exact absurd (D.isTransverse.end_mem_marked hi b) hx'

/-- **A disc with a corner is a round disc** in coordinates smooth off the corner. -/
theorem nonempty_cornerParam (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i)
    (hf0 : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) S.marked)
    (hm : D.component i ∩ S.marked = {m}) (T : CornerSector f m) :
    Nonempty (CornerParam T) := by
  obtain ⟨hmC, hmm⟩ := hm.symm.subset (mem_singleton m)
  obtain ⟨z₀, hz₀, hfz₀⟩ := hfe.symm.subset hmC
  have hfree := range_diff_subset_freePoints hf hfe hf0 hm
  have hR := T.radius_pos
  have hmmap : ∀ v ∈ T.sector, T.map v ≠ m := fun v hv e =>
    (T.mem_freePoints v hv).2 (by rw [e]; exact hmm)
  have hamb : range f \ {m} ⊆ T.ambient := fun x hx => by
    by_cases hK : x ∈ T.nhd
    · obtain rfl | ⟨v, hv, rfl⟩ := T.range_inter.subset ⟨hx.1, hK⟩
      exacts [absurd rfl hx.2, .inr ⟨v, T.halfDisc_subset hv, rfl⟩]
    · exact .inl ⟨hfree hx, hK⟩
  have hCD : D.component i ⊆ range f := hfe ▸ image_subset_range _ _
  have hline : ∀ U : Set S.carrier, IsOpen U → range f \ {m} ⊆ U → ∀ x ∈ D.component i \ {m},
      ∃ P, IsPlaneParam P ∧ P 0 = x ∧ range P ⊆ U ∧ ∀ z, P z ∈ D.component i ↔ z.im = 0 := by
    intro U hU hfU x hx
    have hxm : x ∉ S.marked := fun h => hx.2 (hm.subset ⟨hx.1, h⟩)
    obtain ⟨⟨s, hs, rfl⟩, -⟩ := id hx
    have hinner : ∀ t ∈ paramDomain (D.isArc i), D.curve i t = D.curve i s →
        t ∈ innerDomain (D.isArc i) := fun t ht e =>
      (mem_innerDomain_or_eq_endParam ht).resolve_right fun ⟨hi, b, hb⟩ =>
        hxm (e ▸ hb ▸ D.isTransverse.end_mem_marked hi b)
    have hs' := hinner s hs rfl
    exact exists_line_param i hs'
      (fun t ht h => exists_int_of_curve_eq hf hfe hs' (hinner t ht h) h.symm)
      (hU.mem_nhds (hfU ⟨hCD hx.1, hx.2⟩))
  choose! P hP hP0 hPU hPl using hline T.ambient T.isOpen_ambient hamb
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ D.component i \ {m} := by
    have hs : (1 / 2 : ℝ) ∈ innerDomain (D.isArc i) := by
      cases D.isArc i
      · simp [innerDomain]
      · simp [innerDomain]; norm_num
    exact ⟨_, ⟨_, innerDomain_subset _ hs, rfl⟩, fun h =>
      D.isTransverse.notMem_marked hs (mem_singleton_iff.1 h ▸ hmm)⟩
  obtain ⟨q, hq, hqf⟩ : ∃ q ∈ range (P x₀), q ∉ range f := by
    rcases (hP x₀ hx₀).side_subset hf (fun z => hfe ▸ hPl x₀ hx₀ z) with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨P x₀ (-Complex.I), mem_range_self _,
        Set.disjoint_left.1 h ⟨-Complex.I, by simp, rfl⟩⟩
    · exact ⟨P x₀ Complex.I, mem_range_self _, Set.disjoint_left.1 h ⟨Complex.I, by simp, rfl⟩⟩
  set W := (range f \ {m}) ∪ ⋃ x ∈ D.component i \ {m}, range (P x)
  have hWamb : W ⊆ T.ambient := union_subset hamb (iUnion₂_subset hPU)
  have hqW : q ∈ W := .inr (mem_iUnion₂.2 ⟨x₀, hx₀, hq⟩)
  have hWopen : IsOpen W := by
    have h : W = f '' {z | ‖(z : ℂ)‖ < 1} ∪ ⋃ x ∈ D.component i \ {m}, range (P x) := by
      refine subset_antisymm (union_subset ?_ subset_union_right) (union_subset_union_left _
        fun x hx => ⟨image_subset_range _ _ hx, fun h =>
          Set.disjoint_left.1 hf0 hx (mem_singleton_iff.1 h ▸ hmm)⟩)
      rintro x ⟨hx, hxm⟩
      rw [range_disc_eq, hfe] at hx
      exact hx.imp id fun h => mem_iUnion₂.2 ⟨x, ⟨h, hxm⟩, 0, hP0 x ⟨h, hxm⟩⟩
    rw [h]
    exact (isOpen_openDisc hf).union (isOpen_biUnion fun x hx =>
      image_univ ▸ (hP x hx).isOpen_image isOpen_univ)
  have hWconn : IsPreconnected W := by
    have hDm : IsPreconnected (range f \ {m}) := by
      rw [← hfz₀, ← image_univ, ← image_singleton, ← image_sdiff hf.injective]
      refine IsPreconnected.image ?_ _ hf.continuous.continuousOn
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_closure (fun z hz => ?_) ?_
      · refine ⟨⟨z, ball_subset_closedBall hz⟩, ⟨trivial, fun h => ?_⟩, rfl⟩
        rw [mem_ball_zero_iff, show z = z₀ from congrArg Subtype.val (mem_singleton_iff.1 h)] at hz
        exact hz.ne hz₀
      · rintro _ ⟨z, -, rfl⟩
        rw [closure_ball _ one_ne_zero]
        exact z.2
    have hunion : W = ⋃ x : ↥(D.component i \ {m}), ((range f \ {m}) ∪ range (P x)) := by
      rw [iUnion_coe_set]
      refine subset_antisymm (union_subset (fun y hy => mem_iUnion₂.2 ⟨x₀, hx₀, .inl hy⟩)
        (iUnion₂_mono fun x _ => subset_union_right)) (iUnion₂_subset fun x hx =>
          union_subset_union_right _ fun y hy => mem_iUnion₂.2 ⟨x, hx, hy⟩)
    rw [hunion]
    refine isPreconnected_iUnion ⟨x₀, mem_iInter.2 fun _ => .inl ⟨hCD hx₀.1, hx₀.2⟩⟩ fun x => ?_
    exact hDm.union (x : S.carrier) ⟨hCD x.2.1, x.2.2⟩ ⟨0, hP0 x x.2⟩
      (isPreconnected_range (hP x x.2).contMDiff.continuous)
  have hcov : ∀ x ∈ W, ∃ g, IsPlaneParam g ∧ range g ⊆ W ∧ x ∈ range g := fun x hx => by
    obtain ⟨g, hg, hg0, hgW⟩ :=
      exists_planeParam (T.ambient_subset (hWamb hx)).1 (hWopen.mem_nhds hx)
    exact ⟨g, hg, hgW, 0, hg0⟩
  obtain ⟨n, e₀, he, hec, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 2) (M := S.carrier)
  have hei : IsEmbedding e₀ := hec.isEmbedding
  set e := T.blend e₀ with he_def
  have heinj : InjOn e W := (T.injOn_blend e₀ hei.injective).mono hWamb
  set o : (ℂ × ℝ) × EuclideanSpace ℝ (Fin n) := CornerSector.flatMap 0
  have hflat : ∀ {x : S.carrier} {v : ℂ}, ‖v‖ < T.radius / 4 → e x = CornerSector.flatMap v →
      v ∈ T.sector ∧ T.map v = x := fun h h' => (T.blend_eq_flatMap_iff e₀ h).1 h'
  have hne_o : ∀ x, e x ≠ o := fun x h =>
    Complex.slitPlane_ne_zero (hflat (by simp [hR]) h).1.1 rfl
  set X₀ := T.blended e₀ W
  have hball₀ : range (OpenPartialHomeomorph.univBall (0 : ℂ) (T.radius / 4)) =
      ball 0 (T.radius / 4) := range_univBall 0 (by linarith)
  have hsurf₀ : IsSmoothSurface X₀ := by
    rintro x (⟨y, hy, rfl⟩ | ⟨v, hv, rfl⟩)
    · obtain ⟨g, hg, hgW, z, rfl⟩ := hcov y hy
      exact ⟨T.blendPatch he hei hd hWamb hg hgW, z, rfl⟩
    · obtain ⟨z, rfl⟩ := hball₀.symm.subset hv
      exact ⟨T.flatPatch (IsPlaneEmbedding.univBall 0 _) hball₀.subset, z, rfl⟩
  set X := X₀ \ {e q}
  have hrestrict : ∀ φ : SurfacePatch X₀, e q ∉ range φ →
      ∃ φ' : SurfacePatch X, ∀ z, φ' z = φ z := fun φ hφ => by
    refine ⟨⟨φ, φ.contDiff, φ.injective, φ.injective_fderiv,
      fun z => ⟨φ.mem z, fun h => hφ ⟨z, h⟩⟩, fun V hV => ?_⟩, fun _ => rfl⟩
    obtain ⟨O, hO, hOe⟩ := φ.exists_open_image V hV
    refine ⟨O, hO, subset_antisymm (fun x hx => ⟨⟨(hOe.subset hx).1, fun h => ?_⟩,
      (hOe.subset hx).2⟩) fun x hx => hOe.symm.subset ⟨hx.1.1, hx.2⟩⟩
    exact hφ (mem_singleton_iff.1 h ▸ image_subset_range _ _ hx)
  have hsurf : IsSmoothSurface X := by
    rintro x ⟨hx, hxq⟩
    obtain ⟨φ, z, rfl⟩ := hsurf₀ x hx
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1
      (φ.continuous.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hxq))
    have hr := range_univBall z hε
    obtain ⟨φ', hφ'⟩ := hrestrict (φ.comp (IsPlaneEmbedding.univBall z ε)) fun ⟨w, hw⟩ =>
      hεsub (hr.subset (mem_range_self w)) (mem_singleton_iff.2 hw)
    exact ⟨φ', 0, by rw [hφ', SurfacePatch.comp_apply, OpenPartialHomeomorph.univBall_apply_zero]⟩
  classical
  let E : closedBall (0 : ℂ) 1 → (ℂ × ℝ) × EuclideanSpace ℝ (Fin n) := fun z =>
    if f z = m then o else e (f z)
  have hEne : ∀ {z}, f z ≠ m → E z = e (f z) ∧ f z ∈ W := fun {z} h =>
    ⟨if_neg h, .inl ⟨mem_range_self z, h⟩⟩
  have hE₀ : E z₀ = o := if_pos hfz₀
  have hEi : Injective E := fun a b hab => by
    by_cases ha : f a = m <;> by_cases hb : f b = m
    · exact hf.injective (ha.trans hb.symm)
    · exact absurd ((hEne hb).1.symm.trans (hab.symm.trans (if_pos ha))) (hne_o _)
    · exact absurd ((hEne ha).1.symm.trans (hab.trans (if_pos hb))) (hne_o _)
    · rw [(hEne ha).1, (hEne hb).1] at hab
      exact hf.injective (heinj (hEne ha).2 (hEne hb).2 hab)
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : f z = m
    · rw [ContinuousAt, show E z = o from if_pos hz, Metric.tendsto_nhds]
      intro ε hε
      set r := min (ε / 2) (T.radius / 8)
      have hr : 0 < r := lt_min (by linarith) (by linarith)
      set A := {v : ℂ | 0 ≤ v.re ∧ r ≤ ‖v‖ ∧ ‖v‖ ≤ T.radius / 2}
      have hAsub : A ⊆ T.sector := fun v hv => T.halfDisc_subset
        ⟨hv.1, norm_pos_iff.1 (hr.trans_le hv.2.1), hv.2.2⟩
      have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) (T.radius / 2)).of_isClosed_subset
        ((isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)))
        fun v hv => mem_closedBall_zero_iff.2 hv.2.2
      have hAm : m ∉ T.map '' A := fun ⟨v, hv, h⟩ => hmmap v (hAsub hv) h
      have hcl : IsClosed (T.map '' A) := (hAc.image_of_continuousOn fun v hv =>
        (T.contMDiffAt v (hAsub hv)).continuousAt.continuousWithinAt).isClosed
      filter_upwards [hf.continuous.continuousAt.eventually_mem
        (show T.nhd ∩ (T.map '' A)ᶜ ∈ 𝓝 (f z) by
          rw [hz]; exact inter_mem T.nhd_mem (hcl.isOpen_compl.mem_nhds hAm))] with w hw
      by_cases hwm : f w = m
      · simp [E, hwm, hε]
      obtain h | ⟨v, hv, hvw⟩ := T.range_inter.subset ⟨mem_range_self w, hw.1⟩
      · exact absurd h hwm
      have hvr : ‖v‖ < r := by
        by_contra! hle
        exact hw.2 ⟨v, ⟨hv.1, hle, hv.2.2⟩, hvw⟩
      rw [(hEne hwm).1, ← hvw, he_def, T.blend_map e₀ (T.halfDisc_subset hv)
        (by linarith [min_le_right (ε / 2) (T.radius / 8)])]
      have : ‖v‖ < ε := by linarith [min_le_left (ε / 2) (T.radius / 8)]
      simpa [o, CornerSector.flatMap, Prod.dist_eq, dist_eq_norm, hε] using this
    · have hev : E =ᶠ[𝓝 z] e ∘ f := mem_of_superset
        ((isClosed_eq hf.continuous continuous_const).isOpen_compl.mem_nhds
          (show z ∈ {w | f w = m}ᶜ from hz)) fun w hw => (hEne hw).1
      exact ((T.contMDiffAt_blend e₀ he (hWamb (hEne hz).2)).continuousAt.comp
        hf.continuous.continuousAt).congr hev.symm
  set Ω := range E
  set C := E '' {z | ‖(z : ℂ)‖ = 1}
  have hΩX : ∀ z, E z ∈ X := fun z => by
    by_cases hz : f z = m
    · rw [show E z = o from if_pos hz]
      exact ⟨.inr ⟨0, mem_ball_self (by linarith), rfl⟩, fun h =>
          hne_o q (mem_singleton_iff.1 h).symm⟩
    · rw [(hEne hz).1]
      exact ⟨.inl ⟨_, (hEne hz).2, rfl⟩, fun h => hqf ⟨z, heinj (hEne hz).2 hqW h⟩⟩
  have hmemΩ : ∀ {x}, x ∈ W → (e x ∈ Ω ↔ x ∈ range f) ∧ (e x ∈ C ↔ x ∈ D.component i) := by
    intro x hx
    have hback : ∀ z, E z = e x → f z = x := fun z hz => by
      have hzm : f z ≠ m := fun h => hne_o x (hz.symm.trans (if_pos h))
      exact heinj (hEne hzm).2 hx ((hEne hzm).1.symm.trans hz)
    have hfwd : ∀ z, f z = x → E z = e x := fun z hz => by
      have hxm : x ≠ m := fun h => (T.ambient_subset (hWamb hx)).2 (h ▸ hmm)
      rw [(hEne (hz ▸ hxm)).1, hz]
    exact ⟨⟨fun ⟨z, hz⟩ => ⟨z, hback z hz⟩, fun ⟨z, hz⟩ => ⟨z, hfwd z hz⟩⟩,
      hfe ▸ ⟨fun ⟨z, h1, hz⟩ => ⟨z, h1, hback z hz⟩, fun ⟨z, h1, hz⟩ => ⟨z, h1, hfwd z hz⟩⟩⟩
  have hmemflat : ∀ v : ℂ, ‖v‖ < T.radius / 4 →
      (CornerSector.flatMap v ∈ Ω ↔ 0 ≤ v.re) ∧ (CornerSector.flatMap v ∈ C ↔ v.re = 0) := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · exact ⟨iff_of_true ⟨z₀, hE₀⟩ le_rfl, iff_of_true ⟨z₀, hz₀, hE₀⟩ rfl⟩
    have hback : ∀ z, E z = CornerSector.flatMap v → v ∈ T.sector ∧ T.map v = f z := fun z hz => by
      have hzm : f z ≠ m := fun h => hv0 (congrArg (fun p => p.1.1) (hz.symm.trans (if_pos h)))
      exact hflat hv ((hEne hzm).1.symm.trans hz)
    have hhalf : ∀ z, E z = CornerSector.flatMap v → v ∈ halfDisc (T.radius / 2) := fun z hz => by
      obtain ⟨hvs, hvf⟩ := hback z hz
      obtain h | ⟨w, hw, hwv⟩ := T.range_inter.subset
        ⟨mem_range_self z, hvf ▸ T.map_mem_nhd v hvs (by linarith)⟩
      · exact absurd (hvf.trans h) (hmmap v hvs)
      · exact T.injOn (T.halfDisc_subset hw) hvs (hwv.trans hvf.symm) ▸ hw
    have hfwd : v ∈ halfDisc (T.radius / 2) → ∀ z, f z = T.map v →
        E z = CornerSector.flatMap v := fun hv' z hz => by
      have hzm : f z ≠ m := hz ▸ hmmap v (T.halfDisc_subset hv')
      rw [(hEne hzm).1, hz, he_def, T.blend_map e₀ (T.halfDisc_subset hv') hv.le]
    refine ⟨⟨fun ⟨z, hz⟩ => (hhalf z hz).1, fun hre => ?_⟩, ⟨?_, fun hre => ?_⟩⟩
    · obtain ⟨z, hz⟩ := (T.range_inter.symm.subset
        (mem_insert_of_mem m (mem_image_of_mem T.map
          (show v ∈ halfDisc (T.radius / 2) from ⟨hre, hv0, by linarith⟩)))).1
      exact ⟨z, hfwd ⟨hre, hv0, by linarith⟩ z hz⟩
    · rintro ⟨z, hz1, hz⟩
      exact (T.edge_inter v (hhalf z hz)).1 ⟨z, hz1, (hback z hz).2.symm⟩
    · have hv' : v ∈ halfDisc (T.radius / 2) := ⟨hre.ge, hv0, by linarith⟩
      obtain ⟨z, hz1, hz⟩ := (T.edge_inter v hv').2 hre
      exact ⟨z, hz1, hfwd hv' z hz⟩
  have hreg : IsRegion X Ω C :=
    { isCompact := isCompact_range hEc
      subset := range_subset_iff.2 hΩX
      isConnected := ⟨⟨_, z₀, rfl⟩,
        have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
          Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
        isPreconnected_range hEc⟩
      isConnected_boundary := ⟨⟨_, z₀, hz₀, rfl⟩, by
        refine IsPreconnected.image ?_ _ hEc.continuousOn
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
        convert isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ) 1
        ext w
        refine ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ mem_sphere_zero_iff_norm.2 hv, fun hw =>
          ⟨⟨w, sphere_subset_closedBall hw⟩, mem_sphere_zero_iff_norm.1 hw, rfl⟩⟩⟩
      boundary_subset := image_subset_range _ _
      exists_lift := fun F => by
        have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
          (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
        have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
          (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
        set H := (hEc.isClosedEmbedding hEi).isEmbedding.toHomeomorph
        obtain ⟨t₀, ht₀⟩ : ∃ t, Circle.exp t = F (H z₀) := ⟨_, Circle.exp_arg _⟩
        obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
          (F.comp ⟨H, H.continuous⟩) z₀ t₀ ht₀
        refine ⟨L.comp ⟨H.symm, H.symm.continuous⟩, fun x => ?_⟩
        simpa using congrFun hL (H.symm x)
      mem_nhdsWithin := by
        rintro _ ⟨z, rfl⟩ hzC
        have hz1 : ‖(z : ℂ)‖ < 1 := ((mem_closedBall_zero_iff.1 z.2).lt_or_eq).resolve_right
          fun h => hzC ⟨z, h, rfl⟩
        have hsub : f '' {z | ‖(z : ℂ)‖ < 1} ⊆ W := fun x hx => .inl ⟨image_subset_range _ _ hx,
          fun h => Set.disjoint_left.1 hf0 hx (mem_singleton_iff.1 h ▸ hmm)⟩
        obtain ⟨O, hO, hOe⟩ := T.exists_open_blend_image e₀ hei hsub (isOpen_openDisc hf)
        have hzm : f z ≠ m := fun h =>
          Set.disjoint_left.1 hf0 (mem_image_of_mem f hz1) (h.symm ▸ hmm)
        have hzO : E z ∈ O :=
          (hOe.subset ⟨f z, mem_image_of_mem f hz1, (hEne hzm).1.symm⟩).2
        refine mem_of_superset (inter_mem_nhdsWithin X (hO.mem_nhds hzO)) ?_
        rintro x ⟨hx, hxO⟩
        obtain ⟨y, hy, rfl⟩ := hOe.symm.subset ⟨hx.1, hxO⟩
        exact (hmemΩ (hsub hy)).1.2 (image_subset_range _ _ hy)
      exists_patch := by
        rintro _ ⟨z, hz, rfl⟩
        by_cases hzm : f z = m
        · rw [show E z = o from if_pos hzm]
          have ho : o ≠ e q := fun h => hne_o q h.symm
          obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1
            ((show Continuous (CornerSector.flatMap (n := n)) by
              unfold CornerSector.flatMap; fun_prop).continuousAt.preimage_mem_nhds
                (isOpen_compl_singleton.mem_nhds ho))
          set r := min ε (T.radius / 4)
          have hr : 0 < r := lt_min hε (by linarith)
          set χ : ℂ → ℂ := fun z => OpenPartialHomeomorph.univBall (0 : ℂ) r (-Complex.I * z)
          have hrot : IsPlaneEmbedding fun z : ℂ => -Complex.I * z :=
            .of_leftInverse (contDiff_const.mul contDiff_id) (g := fun z => Complex.I * z)
              (fun _ => (differentiableAt_id.const_mul _)) fun z => by
                show Complex.I * (-Complex.I * z) = z
                rw [← mul_assoc]; simp
          have hχ : IsPlaneEmbedding χ := (IsPlaneEmbedding.univBall 0 r).comp hrot
          have hχm : ∀ w, ‖χ w‖ < r := fun w => mem_ball_zero_iff.1
            ((range_univBall 0 hr).subset (mem_range_self _))
          have hχb : range χ ⊆ ball 0 (T.radius / 4) := range_subset_iff.2 fun w =>
            mem_ball_zero_iff.2 ((hχm w).trans_le (min_le_right _ _))
          obtain ⟨φ, hφ⟩ := hrestrict (T.flatPatch (e₀ := e₀) (U := W) hχ hχb) fun ⟨w, hw⟩ =>
            hεsub (mem_ball_zero_iff.2 ((hχm w).trans_le (min_le_left _ _))) hw
          refine ⟨φ, ?_, fun w => ?_⟩
          · rw [hφ]
            show CornerSector.flatMap (χ 0) = o
            simp [χ, o, OpenPartialHomeomorph.univBall_apply_zero]
          · have him : ∃ c > (0 : ℝ), (χ w).re = c * w.im := by
              refine ⟨r * (√(1 + ‖-Complex.I * w‖ ^ 2))⁻¹, by positivity, ?_⟩
              simp only [χ, OpenPartialHomeomorph.univBall, dif_pos hr]
              change (r • ((√(1 + ‖-Complex.I * w‖ ^ 2))⁻¹ • (-Complex.I * w)) + (0 : ℂ)).re = _
              simp
              ring
            obtain ⟨c, hc, hcw⟩ := him
            rw [hφ]
            have h := hmemflat (χ w) ((hχm w).trans_le (min_le_right _ _))
            rw [hcw] at h
            exact ⟨h.1.trans (mul_nonneg_iff_of_pos_left hc),
              h.2.trans (mul_eq_zero_iff_left hc.ne')⟩
        · rw [(hEne hzm).1]
          have hU : IsOpen (W \ {q}) := hWopen.sdiff isClosed_singleton
          obtain ⟨Q, hQ, hQ0, hQU, hQl⟩ := hline (W \ {q}) hU
            (fun x hx => ⟨.inl hx, fun h => hqf (mem_singleton_iff.1 h ▸ hx.1)⟩) (f z)
            ⟨hfe.subset ⟨z, hz, rfl⟩, hzm⟩
          have hmem : ∀ w, (e (Q w) ∈ Ω ↔ Q w ∈ range f) ∧ (e (Q w) ∈ C ↔ w.im = 0) := fun w =>
            ⟨(hmemΩ (hQU (mem_range_self w)).1).1,
              (hmemΩ (hQU (mem_range_self w)).1).2.trans (hQl w)⟩
          have hedge : ∀ w : ℂ, w.im = 0 → Q w ∈ range f := fun w hw => hCD ((hQl w).2 hw)
          obtain ⟨φ, hφ⟩ := hrestrict
            (T.blendPatch he hei hd hWamb hQ (hQU.trans sdiff_subset)) fun ⟨w, hw⟩ =>
              (hQU (mem_range_self w)).2 (heinj (hQU (mem_range_self w)).1 hqW hw)
          rcases hQ.side_subset hf (fun w => hfe ▸ hQl w) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · refine ⟨φ, by rw [hφ]; exact congrArg e hQ0, fun w => ?_⟩
            rw [hφ]
            refine ⟨(hmem w).1.trans ⟨fun hw => ?_, fun hw => ?_⟩, (hmem w).2⟩
            · by_contra! hlt
              exact Set.disjoint_left.1 h₂ ⟨w, hlt, rfl⟩ hw
            · rcases hw.eq_or_lt with hw | hw
              exacts [hedge w hw.symm, image_subset_range _ _ (h₁ ⟨w, hw, rfl⟩)]
          · refine ⟨φ.comp isPlaneEmbedding_conj, ?_, fun w => ?_⟩
            · rw [SurfacePatch.comp_apply, map_zero, hφ]
              exact congrArg e hQ0
            rw [SurfacePatch.comp_apply, hφ, CornerSector.blendPatch_apply]
            refine ⟨(hmem _).1.trans ⟨fun hw => ?_, fun hw => ?_⟩, (hmem _).2.trans (by simp)⟩
            · by_contra! hlt
              exact Set.disjoint_left.1 h₂ ⟨_, by simpa using hlt, rfl⟩ hw
            · rcases hw.eq_or_lt with hw | hw
              exacts [hedge _ (by simpa using hw.symm),
                image_subset_range _ _ (h₁ ⟨_, by simpa using hw, rfl⟩)] }
  have hX₀conn : IsPreconnected X₀ := by
    have hbc : ContinuousOn e W := fun x hx =>
      (T.contMDiffAt_blend e₀ he (hWamb hx)).continuousAt.continuousWithinAt
    have h8 : ‖((T.radius / 8 : ℝ) : ℂ)‖ = T.radius / 8 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hv : ((T.radius / 8 : ℝ) : ℂ) ∈ halfDisc (T.radius / 2) :=
      ⟨by simp; linarith, by simp [hR.ne'], by rw [h8]; linarith⟩
    have hvW : T.map (T.radius / 8 : ℝ) ∈ W := .inl ⟨(T.range_inter.symm.subset
      (mem_insert_of_mem m ⟨_, hv, rfl⟩)).1, hmmap _ (T.halfDisc_subset hv)⟩
    exact (hWconn.image e hbc).union (CornerSector.flatMap ((T.radius / 8 : ℝ) : ℂ))
      ⟨_, hvW, T.blend_map e₀ (T.halfDisc_subset hv) (by rw [h8]; linarith)⟩
      ⟨_, mem_ball_zero_iff.2 (by rw [h8]; linarith), rfl⟩
      ((convex_ball (0 : ℂ) (T.radius / 4)).isPreconnected.image _
        (by unfold CornerSector.flatMap; fun_prop))
  have hopen : ∀ K ⊆ X, IsCompact K → K.Nonempty → ∃ x ∈ K, K ∉ 𝓝[X] x := by
    intro K hKX hK hne
    by_contra! hall
    have key : ∀ x ∈ K, K ∈ 𝓝[X₀] x := fun x hx => by
      rw [← nhdsWithin_inter_of_mem'
        (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (hKX hx).2))]
      exact hall x hx
    choose! O hO hxO hOK using fun x hx => _root_.mem_nhdsWithin.1 (key x hx)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hxX, hxU, hxK⟩ := hX₀conn (⋃ x ∈ K, O x) Kᶜ (isOpen_biUnion hO)
      hK.isClosed.isOpen_compl (fun x _ => (em (x ∈ K)).imp (fun h => mem_biUnion h (hxO x h)) id)
      ⟨y, (hKX hy).1, mem_biUnion hy (hxO y hy)⟩
      ⟨e q, .inl ⟨q, hqW, rfl⟩, fun h => (hKX h).2 rfl⟩
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxU
    exact hxK (hOK k hk ⟨hxk, hxX⟩)
  obtain ⟨φ, hφΩ, hφC⟩ := hreg.isClosedDisc hsurf hopen
  obtain ⟨κ₀, hκ₀, hφκ₀⟩ := hφC.subset ⟨z₀, hz₀, hE₀⟩
  have hκ₀1 : ‖κ₀‖ = 1 := mem_sphere_zero_iff_norm.1 hκ₀
  have hκ₀0 : κ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hκ₀1]; exact one_ne_zero)
  set ν : ℂ → ℂ := fun z => κ₀ * (1 - z)
  have hν : IsPlaneEmbedding ν := .of_leftInverse (contDiff_const.mul
      (contDiff_const.sub contDiff_id))
    (g := fun w => 1 - w / κ₀)
    (fun _ => ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const
        κ₀)).restrictScalars ℝ)
    fun z => by simp [ν, mul_div_cancel_left₀ _ hκ₀0]
  set g := φ.comp hν
  have hν_ball : ∀ z, (z ∈ closedBall (1 : ℂ) 1 ↔ ν z ∈ closedBall (0 : ℂ) 1) ∧
      (z ∈ sphere (1 : ℂ) 1 ↔ ν z ∈ sphere (0 : ℂ) 1) := fun z => by
    simp only [ν, mem_closedBall, mem_sphere, dist_eq_norm, sub_zero, norm_mul, hκ₀1, one_mul,
      norm_sub_rev z 1, and_self]
  have hν_surj : ∀ w, ν (1 - w / κ₀) = w := fun w => by simp [ν, mul_div_cancel₀ _ hκ₀0]
  have hg0 : g 0 = o := by
    show φ (ν 0) = o
    simp [ν, hφκ₀]
  have hgΩ : ∀ z ∈ closedBall (1 : ℂ) 1, g z ∈ Ω := fun z hz =>
    hφΩ.symm.subset (mem_image_of_mem φ ((hν_ball z).1.1 hz))
  have : Nonempty S.carrier := ⟨m⟩
  let p : ℂ → S.carrier := fun z => if g z = o then m else invFunOn e W (g z)
  have hp : ∀ {z} w, g z = E w → p z = f w := fun {z} w h => by
    by_cases hw : f w = m
    · rw [hw]; exact if_pos (h.trans (if_pos hw))
    · rw [(hEne hw).1] at h
      show (if g z = o then m else _) = _
      rw [if_neg (h ▸ hne_o _), h, heinj.leftInvOn_invFunOn (hEne hw).2]
  obtain ⟨O₁, hO₁, hO₁e⟩ := T.exists_open_blend_image e₀ hei (subset_refl W) hWopen
  have hgX₀ : ∀ z, g z ∈ X₀ := fun z => (g.mem z).1
  have hdom : ∀ {z}, z ∈ g ⁻¹' O₁ → p z ∈ W ∧ e (p z) = g z := fun {z} hz => by
    obtain ⟨y, hy, hye⟩ := hO₁e.symm.subset ⟨hgX₀ z, hz⟩
    have : p z = y := by
      show (if g z = o then m else _) = _
      rw [if_neg (hye ▸ hne_o y), ← hye, heinj.leftInvOn_invFunOn hy]
    exact this ▸ ⟨hy, hye⟩
  have key : ∀ z ∈ g ⁻¹' O₁, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ p z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) p z) := fun z hz => by
    obtain ⟨Q, hQ, hQW, w, hw⟩ := hcov (p z) (hdom hz).1
    set ψ := T.blendPatch he hei hd hWamb hQ hQW
    have hzψ : g z ∈ range ψ := ⟨w, by rw [← (hdom hz).2, ← hw]; rfl⟩
    have hev : ∀ᶠ y in 𝓝 z, g y ∈ range ψ :=
      (tendsto_nhdsWithin_iff.2 ⟨g.continuous.continuousAt, .of_forall hgX₀⟩).eventually
        (ψ.range_mem_nhdsWithin hzψ)
    have heq : p =ᶠ[𝓝 z] Q ∘ (ψ.inv ∘ g) := by
      filter_upwards [hev, g.continuous.continuousAt.preimage_mem_nhds (hO₁.mem_nhds hz)]
        with y hy hy'
      exact heinj (hdom hy').1 (hQW (mem_range_self _))
        ((hdom hy').2.trans (ψ.apply_inv hy).symm)
    have hc := ψ.contDiffAt_inv_comp g.contDiff.contDiffAt hev
    have hinj := ψ.injective_fderiv_inv_comp g.contDiff.contDiffAt hev (g.injective_fderiv z)
    refine ⟨(ContMDiffAt.comp z (hQ.contMDiff _) hc.contMDiffAt).congr_of_eventuallyEq heq, ?_⟩
    rw [heq.mfderiv_eq, mfderiv_comp z ((hQ.contMDiff _).mdifferentiableAt (by simp))
      (hc.contMDiffAt.mdifferentiableAt (by simp))]
    intro a b hab
    have hab' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ.inv ∘ g) z) a =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ.inv ∘ g) z) b := hQ.injective_mfderiv _ hab
    rw [mfderiv_eq_fderiv] at hab'
    exact hinj hab'
  set h : ℂ → ℂ := fun z => (g z).1.1
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), ‖h z‖ < T.radius / 4 ∧ g z = CornerSector.flatMap (h z) := by
    obtain ⟨O₂, hO₂, hO₂e⟩ := T.exists_open_flat_image e₀ (U := W) subset_rfl isOpen_ball
    have ho : g 0 ∈ O₂ := hg0 ▸ (hO₂e.subset ⟨0, mem_ball_self (by linarith), rfl⟩).2
    filter_upwards [g.continuous.continuousAt.preimage_mem_nhds (hO₂.mem_nhds ho)] with z hz
    obtain ⟨v, hv, hve⟩ := hO₂e.symm.subset ⟨hgX₀ z, hz⟩
    have hhv : h z = v := (congrArg (fun p => p.1.1) hve).symm
    rw [hhv]
    exact ⟨mem_ball_zero_iff.1 hv, hve.symm⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have himg : ∀ s : Set ℂ, ∀ t : Set (closedBall (0 : ℂ) 1), g '' s = E '' t → p '' s = f '' t :=
    fun s t hst => by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hwe⟩ := hst.subset (mem_image_of_mem g hz)
        exact ⟨w, hw, (hp w hwe.symm).symm⟩
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨z, hz, hze⟩ := hst.symm.subset (mem_image_of_mem E hw)
        exact ⟨z, hz, hp w hze⟩
  refine ⟨{
    map := p
    flat := h
    flatRadius := δ
    dom := g ⁻¹' O₁
    map_zero := if_pos hg0
    continuousOn := ?_
    injOn := fun a ha b hb hab => ?_
    image_closedBall := ?_
    image_sphere := ?_
    isOpen_dom := hO₁.preimage g.continuous
    subset_dom := fun z hz => ?_
    contMDiffAt := fun z hz => (key z hz).1
    injective_mfderiv := fun z hz => (key z hz).2
    contDiff_flat := contDiff_fst.fst.comp g.contDiff
    flat_zero := congrArg (fun p => p.1.1) hg0
    injective_fderiv_flat := ?_
    flatRadius_pos := hδ
    flat_mem := fun z hz hz0 => ?_ }⟩
  · set H := (hEc.isClosedEmbedding hEi).isEmbedding.toHomeomorph
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hf.continuous.comp (H.symm.continuous.comp ((g.continuous.comp
      continuous_subtype_val).subtype_mk fun z => hgΩ z z.2))).congr fun z => ?_
    exact (hp _ (congrArg Subtype.val (H.apply_symm_apply ⟨g z, hgΩ z z.2⟩)).symm).symm
  · obtain ⟨w, hw⟩ := hgΩ a ha
    obtain ⟨w', hw'⟩ := hgΩ b hb
    rw [hp w hw.symm, hp w' hw'.symm] at hab
    exact g.injective (hw.symm.trans ((congrArg E (hf.injective hab)).trans hw'))
  · rw [← image_univ]
    refine himg _ _ (Eq.trans ?_ (hφΩ.symm.trans image_univ.symm))
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem φ ((hν_ball z).1.1 hz)
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨1 - w / κ₀, (hν_ball _).1.2 (by rwa [hν_surj]), congrArg φ (hν_surj w)⟩
  · refine himg _ _ (Eq.trans ?_ hφC.symm)
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem φ ((hν_ball z).2.1 hz)
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨1 - w / κ₀, (hν_ball _).2.2 (by rwa [hν_surj]), congrArg φ (hν_surj w)⟩
  · obtain ⟨w, hw⟩ := hgΩ z hz.1
    have hwm : f w ≠ m := fun h => hz.2 (g.injective ((hw.symm.trans (if_pos h)).trans hg0.symm))
    exact (hO₁e.subset ⟨f w, (hEne hwm).2, (hEne hwm).1.symm.trans hw⟩).2
  · have heq : (g : ℂ → _) =ᶠ[𝓝 0] CornerSector.flatMap ∘ h := hnear.mono fun z hz => hz.2
    exact injective_fderiv_of_comp ((contDiff_fst.fst.comp g.contDiff).differentiable (by simp) _)
      (by unfold CornerSector.flatMap; fun_prop) heq (g.injective_fderiv 0)
  · obtain ⟨hn, hgz⟩ := hδsub z hz.2
    obtain ⟨w, hw⟩ := hgΩ z hz.1
    have hne : h z ≠ 0 := fun h0 => hz0 (g.injective ((hgz.trans (by rw [h0])).trans hg0.symm))
    have hwm : f w ≠ m := fun h' =>
      hne (congrArg (fun p => p.1.1) (hgz.symm.trans (hw.symm.trans (if_pos h'))))
    refine ⟨⟨(hmemflat _ hn).1.1 (hgz ▸ hgΩ z hz.1), hne, hn.le⟩, ?_⟩
    rw [hp w hw.symm]
    exact (hflat hn ((hEne hwm).1.symm.trans (hw.trans hgz))).2.symm

end CurveDiagram

end Canon.MarkedSurface

end
