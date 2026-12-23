import Canon.Other.Proofs.Lemmas.Manifold.StraightCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarStretch
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The height one in a collar as a level

A function on a bordism that is one less the height in the outgoing collar up to height two and
constantly minus one from height three. Its zero level is the collar at height one and it is not
negative exactly on the cylinder laid into the collar.

## Main definitions

* `Canon.Bordism.outLevel`;
* `Canon.Bordism.raise`: the homotopy that raises the part of the collar below height one to it.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

open Canon.Manifold CollarStretch

/-- One less the height, bent to minus one from height three. -/
def levelProfile (z : ℝ) : ℝ :=
  (1 - z) * (1 - Real.smoothTransition (z - 2)) - Real.smoothTransition (z - 2)

lemma contDiff_levelProfile : ContDiff ℝ ∞ levelProfile := by
  have h : ContDiff ℝ ∞ fun z : ℝ => Real.smoothTransition (z - 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub h)).sub h

lemma levelProfile_of_le {z : ℝ} (hz : z ≤ 2) : levelProfile z = 1 - z := by
  simp [levelProfile, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hz)]

lemma levelProfile_of_ge {z : ℝ} (hz : 3 ≤ z) : levelProfile z = -1 := by
  simp [levelProfile, Real.smoothTransition.one_of_one_le (show 1 ≤ z - 2 by linarith)]

lemma levelProfile_neg {z : ℝ} (hz : 1 < z) : levelProfile z < 0 := by
  rcases le_or_gt z 2 with h | h
  · rw [levelProfile_of_le h]
    linarith
  · have h0 := Real.smoothTransition.nonneg (z - 2)
    have h1 := Real.smoothTransition.le_one (z - 2)
    have h2 : 0 ≤ (z - 2) * (1 - Real.smoothTransition (z - 2)) :=
      mul_nonneg (by linarith) (by linarith)
    rw [levelProfile]
    nlinarith

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- One less the height in the outgoing collar, bent to minus one. -/
def outLevel : W.carrier → ℝ :=
  Function.extend W.outCollar (fun q => levelProfile (halfLineCoord q.2)) fun _ => -1

lemma outLevel_collar (q : Y.Collar) :
    W.outLevel (W.outCollar q) = levelProfile (halfLineCoord q.2) :=
  W.isOpenEmbedding_outCollar.injective.extend_apply _ _ q

lemma outLevel_of_notMem {m : W.carrier} (hm : m ∉ range W.outCollar) : W.outLevel m = -1 :=
  extend_apply' _ _ _ hm

/-- On the cylinder laid into the collar the level is the height of the cylinder. -/
@[simp]
lemma outLevel_cylinderPart (p : Y.carrier × Icc (0 : ℝ) 1) :
    W.outLevel (cylinderPart W.outCollar p) = (p.2 : ℝ) := by
  show W.outLevel (W.outCollar (p.1, cylinderCoord p.2)) = _
  rw [W.outLevel_collar, halfLineCoord_cylinderCoord,
    levelProfile_of_le (by linarith [p.2.2.1])]
  ring

/-- The level is not negative exactly on the cylinder. -/
lemma outLevel_nonneg_iff {m : W.carrier} :
    0 ≤ W.outLevel m ↔ m ∈ range (cylinderPart W.outCollar) := by
  refine ⟨fun h => ?_, fun ⟨p, hp⟩ => hp ▸ by simpa using p.2.2.1⟩
  by_cases hm : m ∈ range W.outCollar
  · obtain ⟨⟨y, z⟩, rfl⟩ := hm
    rw [W.outLevel_collar] at h
    have hz : halfLineCoord z ≤ 1 := not_lt.1 fun hl => (levelProfile_neg hl).not_ge h
    refine ⟨(y, ⟨1 - halfLineCoord z, by linarith, by linarith [halfLineCoord_nonneg z]⟩), ?_⟩
    show W.outCollar (y, _) = W.outCollar (y, z)
    congr 2
    exact halfLineCoord_injective (by rw [halfLineCoord_cylinderCoord]; ring)
  · rw [W.outLevel_of_notMem hm] at h
    norm_num at h

/-- The zero level is the bottom of the cylinder. -/
lemma outLevel_eq_zero_iff {m : W.carrier} :
    W.outLevel m = 0 ↔ ∃ y, cylinderPart W.outCollar (y, 0) = m := by
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ => hy ▸ by simp⟩
  obtain ⟨⟨y, t⟩, rfl⟩ := W.outLevel_nonneg_iff.1 h.ge
  rw [W.outLevel_cylinderPart] at h
  exact ⟨y, by rw [show t = 0 from Subtype.ext h]⟩

lemma outLevel_inFace_neg (x : X.carrier) : W.outLevel (W.inCollar (x, 0)) < 0 := by
  rw [W.outLevel_of_notMem fun h => disjoint_left.1 W.disjoint_collars ⟨(x, 0), rfl⟩ h]
  norm_num

lemma outLevel_outFace_pos (y : Y.carrier) : 0 < W.outLevel (W.outCollar (y, 0)) := by
  simp [W.outLevel_collar, levelProfile_of_le]

lemma contMDiff_outLevel : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ W.outLevel := by
  intro m
  by_cases hm : m ∈ low W.outCollar
  · obtain ⟨q, -, rfl⟩ := hm
    have : Nonempty Y.carrier := ⟨q.1⟩
    have hr := W.isOpenEmbedding_outCollar.isOpen_range.mem_nhds (mem_range_self q)
    refine ((contDiff_levelProfile.contMDiff _).comp _
      (W.contMDiffOn_height.contMDiffAt hr)).congr_of_eventuallyEq ?_
    filter_upwards [hr] with u ⟨p, hp⟩
    rw [← hp, W.outLevel_collar]
    show _ = levelProfile (halfLineCoord (invFun W.outCollar (W.outCollar p)).2)
    rw [leftInverse_invFun W.isOpenEmbedding_outCollar.injective p]
  · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_low W.isOpenEmbedding_outCollar).isOpen_compl.mem_nhds hm] with u hu
    by_cases h : u ∈ range W.outCollar
    · obtain ⟨p, rfl⟩ := h
      rw [W.outLevel_collar]
      refine levelProfile_of_ge (not_lt.1 fun hl => hu ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩)
      show halfLineCoord p.2 ≤ 5
      linarith
    · exact W.outLevel_of_notMem h

/-- Along the cylinder the level changes as its height. -/
lemma differential_outLevel_cylinderPart (p : Y.carrier × Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel d) 𝓘(ℝ, ℝ) W.outLevel (cylinderPart W.outCollar p)
        (differential (collarModel d) (collarModel d) (cylinderPart W.outCollar) p v) =
      differential (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 v.2 := by
  have h1 := mfderiv_comp p (W.contMDiff_outLevel.mdifferentiableAt (by simp))
    (W.contMDiff_cylinderPart.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp p (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := ∞) (by simp))
    (hasMFDerivAt_snd (I := 𝓡 d) (I' := 𝓡∂ 1) p).mdifferentiableAt
  rw [show W.outLevel ∘ cylinderPart W.outCollar = Subtype.val ∘ Prod.snd from
    funext W.outLevel_cylinderPart, h2,
    (hasMFDerivAt_snd (I := 𝓡 d) (I' := 𝓡∂ 1) p).mfderiv] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The cylinder takes its interior points to interior points. -/
lemma isInteriorPoint_cylinderPart {p : Y.carrier × Icc (0 : ℝ) 1}
    (hp : (collarModel d).IsInteriorPoint p) :
    (collarModel d).IsInteriorPoint (cylinderPart W.outCollar p) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hp ⊢
  intro h
  refine hp (show p ∈ (collarModel d).boundary _ from ?_)
  rw [boundary_cylinder]
  rcases W.boundary_eq.le h with ⟨⟨x, z⟩, -, e⟩ | ⟨⟨y, z⟩, hz, e⟩
  · exact absurd ⟨_, e⟩ fun hr => disjoint_left.1 W.disjoint_collars hr ⟨_, rfl⟩
  · obtain rfl : z = 0 := hz
    have h' := congrArg W.outLevel e
    rw [W.outLevel_collar, W.outLevel_cylinderPart, halfLineCoord_zero,
      levelProfile_of_le zero_le_two, sub_zero] at h'
    refine Or.inr ⟨p.1, ?_⟩
    show cylinderCollarTop Y.carrier (p.1, 0) = p
    rw [cylinderCollarTop_zero]
    exact Prod.ext rfl (Subtype.ext h')

/-- The points of the collar below height `u` moved up to that height. -/
def raise (u : ℝ) : W.carrier → W.carrier :=
  Function.extend W.outCollar
    (fun q => W.outCollar (q.1, halfLineMk (max (halfLineCoord q.2) u))) id

lemma raise_collar (u : ℝ) (q : Y.Collar) :
    W.raise u (W.outCollar q) = W.outCollar (q.1, halfLineMk (max (halfLineCoord q.2) u)) :=
  W.isOpenEmbedding_outCollar.injective.extend_apply _ _ q

lemma raise_of_notMem (u : ℝ) {m : W.carrier} (hm : m ∉ range W.outCollar) : W.raise u m = m :=
  extend_apply' _ _ _ hm

@[simp]
lemma raise_zero (m : W.carrier) : W.raise 0 m = m := by
  by_cases h : m ∈ range W.outCollar
  · obtain ⟨q, rfl⟩ := h
    rw [W.raise_collar, max_eq_left (halfLineCoord_nonneg _), halfLineMk_coord]
  · exact W.raise_of_notMem 0 h

lemma raise_of_notMem_low {u : ℝ} (hu : u ≤ 1) {m : W.carrier} (hm : m ∉ low W.outCollar) :
    W.raise u m = m := by
  by_cases h : m ∈ range W.outCollar
  · obtain ⟨q, rfl⟩ := h
    have hq : 5 < halfLineCoord q.2 := not_le.1 fun hl => hm ⟨q, ⟨mem_univ _, hl⟩, rfl⟩
    rw [W.raise_collar, max_eq_left (by linarith), halfLineMk_coord]
  · exact W.raise_of_notMem u h

/-- On the cylinder the raising keeps the point of the surface. -/
lemma exists_raise_cylinderPart (u : Icc (0 : ℝ) 1) (y : Y.carrier) (t : Icc (0 : ℝ) 1) :
    ∃ t', W.raise u (cylinderPart W.outCollar (y, t)) = cylinderPart W.outCollar (y, t') := by
  refine ⟨⟨min (t : ℝ) (1 - u), le_min t.2.1 (sub_nonneg.2 u.2.2),
    (min_le_left _ _).trans t.2.2⟩, ?_⟩
  show W.raise u (W.outCollar (y, cylinderCoord t)) = W.outCollar (y, cylinderCoord _)
  rw [W.raise_collar]
  congr 2
  refine halfLineCoord_injective ?_
  rw [halfLineCoord_mk, halfLineCoord_cylinderCoord, halfLineCoord_cylinderCoord]
  · show max (max (1 - (t : ℝ)) u) 0 = 1 - min (t : ℝ) (1 - u)
    rw [max_eq_left (le_max_of_le_right u.2.1)]
    rcases le_total (t : ℝ) (1 - u) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring

/-- Below the level nothing is raised. -/
lemma raise_of_outLevel_nonpos {u : ℝ} (hu : u ≤ 1) {m : W.carrier} (hm : W.outLevel m ≤ 0) :
    W.raise u m = m := by
  by_cases h : m ∈ range W.outCollar
  · obtain ⟨q, rfl⟩ := h
    have hq : 1 ≤ halfLineCoord q.2 := not_lt.1 fun hl => by
      rw [W.outLevel_collar, levelProfile_of_le (by linarith)] at hm
      linarith
    rw [W.raise_collar, max_eq_left (hu.trans hq), halfLineMk_coord]
  · exact W.raise_of_notMem u h

/-- Raised to height one everything is below the level. -/
lemma outLevel_raise_one (m : W.carrier) : W.outLevel (W.raise 1 m) ≤ 0 := by
  by_cases h : m ∈ range W.outCollar
  · obtain ⟨q, rfl⟩ := h
    rw [W.raise_collar, W.outLevel_collar, halfLineCoord_mk,
      max_eq_left (zero_le_one.trans (le_max_right _ _))]
    rcases (le_max_right (halfLineCoord q.2) 1).eq_or_lt with h1 | h1
    · rw [← h1, levelProfile_of_le one_le_two, sub_self]
    · exact (levelProfile_neg h1).le
  · rw [W.raise_of_notMem 1 h, W.outLevel_of_notMem h]
    norm_num

/-- Up to height one the raising is a homotopy. -/
lemma continuous_raise :
    Continuous fun p : Icc (0 : ℝ) 1 × W.carrier => W.raise p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, m⟩ => ?_
  have hc := W.isOpenEmbedding_outCollar
  by_cases hm : m ∈ low W.outCollar
  · obtain ⟨q, -, rfl⟩ := hm
    have ho : IsOpenEmbedding (Prod.map id W.outCollar :
        Icc (0 : ℝ) 1 × Y.Collar → Icc (0 : ℝ) 1 × W.carrier) := IsOpenEmbedding.id.prodMap hc
    refine (ho.continuousAt_iff (x := (u, q))).1 ?_
    refine ContinuousAt.congr (f := fun p : Icc (0 : ℝ) 1 × Y.Collar =>
      W.outCollar (p.2.1, halfLineMk (max (halfLineCoord p.2.2) (p.1 : ℝ)))) ?_
      (Eventually.of_forall fun p => (W.raise_collar p.1 p.2).symm)
    exact (hc.continuous.comp (Continuous.prodMk (by fun_prop) (continuous_halfLineMk.comp
      ((continuous_halfLineCoord.comp (by fun_prop)).max (by fun_prop))))).continuousAt
  · refine continuousAt_snd.congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_low hc).isOpen_compl.mem_nhds hm)] with p hp
    exact (W.raise_of_notMem_low p.1.2.2 hp).symm

end Canon.Bordism

end
