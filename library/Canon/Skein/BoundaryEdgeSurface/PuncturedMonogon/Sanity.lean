/-
Tests for punctured monogons.
-/
import Canon.Skein.BoundaryEdgeSurface.PuncturedMonogon
import Canon.Skein.BoundaryEdgeSurface.Sanity
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.Skein.DiscHoles
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Isometry

/-!
# Tests for punctured monogons

* Configurations of holes: no hole; one hole about the centre; two holes; for every `g`, the
  `g` holes of the standard disc with holes `Manifold3.discWithHoles g`, which after a change of
  scale is a disc with holes in the present sense.  A disc of radius zero, a disc counted twice,
  two discs that touch, and a disc that touches the unit circle are not allowed.
* The disc with holes: it is compact; it contains the unit circle and the boundary circle of each
  hole, and these circles are pairwise disjoint; with no hole it is the closed unit disc, which
  is simply connected; with at least one hole it is not simply connected.
* Punctured monogons have exactly one boundary edge; whether a marked surface is one depends
  neither on its orientation nor on the parametrisation of the edge, and a homeomorphism of
  surfaces that carries boundary edges to boundary edges carries punctured monogons to punctured
  monogons.  The surface of an `n`-th punctured monogon is simply connected exactly when
  `n = 0`; it is a surface of genus zero with `n + 1` boundary circles, so that a marked surface
  is an `n`-th punctured monogon for at most one `n`.
* Examples: the closed disc with one boundary edge is a `0`-th punctured monogon, the monogon;
  the closed annulus with one boundary edge is a first punctured monogon.
* Non-examples: the bigon, the annulus with two boundary edges and surfaces without boundary
  edges are not punctured monogons; the annulus is not a `0`-th punctured monogon, and the disc
  is not an `n`-th punctured monogon for `n ≥ 1`.
-/

namespace Skein.PuncturedMonogonSanity

open Metric Set
open scoped Manifold ContDiff

section Model

variable {ι : Type*} {c : ι → ℂ} {r : ι → ℝ}

/-! ### Configurations of holes -/

/-- The empty family is a configuration of holes. -/
theorem isHoleConfiguration_of_isEmpty [IsEmpty ι] (c : ι → ℂ) (r : ι → ℝ) :
    IsHoleConfiguration c r :=
  ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩

/-- One hole of radius `1 / 2` about the centre of the disc. -/
theorem isHoleConfiguration_centre :
    IsHoleConfiguration (fun _ : Fin 1 => (0 : ℂ)) fun _ => 1 / 2 :=
  ⟨fun _ => ⟨by norm_num, closedBall_subset_ball (by norm_num)⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- Two holes of radius `1 / 4` about the points `-1 / 2` and `1 / 2`. -/
theorem isHoleConfiguration_pair :
    IsHoleConfiguration ![(-1 / 2 : ℂ), 1 / 2] ![1 / 4, 1 / 4] := by
  have hsub : ∀ z : ℂ, ‖z‖ = 1 / 2 → closedBall z (1 / 4 : ℝ) ⊆ ball (0 : ℂ) 1 := by
    intro z hz w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hd : Disjoint (closedBall (-1 / 2 : ℂ) (1 / 4 : ℝ)) (closedBall (1 / 2 : ℂ) (1 / 4)) := by
    refine closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    norm_num
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨by norm_num, hsub _ (by norm_num)⟩
    · exact ⟨by norm_num, hsub _ (by norm_num)⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

/-- A disc of radius zero is not a hole. -/
theorem not_isHoleConfiguration_radius_zero :
    ¬ IsHoleConfiguration (fun _ : Fin 1 => (0 : ℂ)) fun _ => 0 :=
  fun h => lt_irrefl _ (h.1 0).1

/-- A hole may not be counted twice. -/
theorem not_isHoleConfiguration_twice :
    ¬ IsHoleConfiguration ![(0 : ℂ), 0] ![1 / 2, 1 / 2] := by
  intro h
  have hd := h.2 (show (0 : Fin 2) ≠ 1 by decide)
  exact Set.disjoint_left.1 hd (mem_closedBall_self (by norm_num)) (mem_closedBall_self
    (by norm_num))

/-- Two holes may not touch: the closed discs of radius `1 / 4` about `-1 / 4` and `1 / 4` have
the point `0` in common. -/
theorem not_isHoleConfiguration_tangent :
    ¬ IsHoleConfiguration ![(-1 / 4 : ℂ), 1 / 4] ![1 / 4, 1 / 4] := by
  intro h
  have hd := h.2 (show (0 : Fin 2) ≠ 1 by decide)
  have h0 : (0 : ℂ) ∈ closedBall (-1 / 4 : ℂ) (1 / 4 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm]
    norm_num
  have h1 : (0 : ℂ) ∈ closedBall (1 / 4 : ℂ) (1 / 4 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm]
    norm_num
  exact Set.disjoint_left.1 hd h0 h1

/-- A hole may not touch the unit circle: the closed disc of radius `1 / 2` about `1 / 2`
contains the point `1`. -/
theorem not_isHoleConfiguration_boundary :
    ¬ IsHoleConfiguration (fun _ : Fin 1 => (1 / 2 : ℂ)) fun _ => 1 / 2 := by
  intro h
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) 1 := (h.1 0).2 (by
    rw [mem_closedBall, dist_eq_norm]
    norm_num)
  rw [mem_ball_zero_iff, norm_one] at h1
  exact lt_irrefl _ h1

/-! ### The disc with holes -/

/-- The disc with no hole is the closed unit disc. -/
theorem discWithHoles_of_isEmpty [IsEmpty ι] (c : ι → ℂ) (r : ι → ℝ) :
    discWithHoles c r = closedBall 0 1 := by
  rw [discWithHoles, iUnion_of_empty, sdiff_empty]

/-- The disc with holes is compact. -/
theorem isCompact_discWithHoles (c : ι → ℂ) (r : ι → ℝ) : IsCompact (discWithHoles c r) :=
  (isCompact_closedBall (0 : ℂ) 1).diff (isOpen_iUnion fun _ => isOpen_ball)

/-- The unit circle lies in the disc with holes: it is its outer boundary circle. -/
theorem sphere_subset_discWithHoles (h : IsHoleConfiguration c r) :
    sphere (0 : ℂ) 1 ⊆ discWithHoles c r := by
  intro z hz
  refine ⟨sphere_subset_closedBall hz, ?_⟩
  rw [mem_iUnion]
  rintro ⟨i, hi⟩
  have h1 := (h.1 i).2 (ball_subset_closedBall hi)
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz] at h1
  exact lt_irrefl _ h1

/-- The boundary circle of each hole lies in the disc with holes. -/
theorem holeSphere_subset_discWithHoles (h : IsHoleConfiguration c r) (i : ι) :
    sphere (c i) (r i) ⊆ discWithHoles c r := by
  intro z hz
  refine ⟨ball_subset_closedBall ((h.1 i).2 (sphere_subset_closedBall hz)), ?_⟩
  rw [mem_iUnion]
  rintro ⟨j, hj⟩
  by_cases hji : j = i
  · subst hji
    rw [mem_ball, mem_sphere.1 hz] at hj
    exact lt_irrefl _ hj
  · exact Set.disjoint_left.1 (h.2 hji) (ball_subset_closedBall hj) (sphere_subset_closedBall hz)

/-- The boundary circle of a hole does not meet the unit circle. -/
theorem disjoint_holeSphere_sphere (h : IsHoleConfiguration c r) (i : ι) :
    Disjoint (sphere (c i) (r i)) (sphere (0 : ℂ) 1) := by
  rw [Set.disjoint_left]
  intro z hz hz1
  have h1 := (h.1 i).2 (sphere_subset_closedBall hz)
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz1] at h1
  exact lt_irrefl _ h1

/-- The boundary circles of two different holes do not meet. -/
theorem disjoint_holeSphere_holeSphere (h : IsHoleConfiguration c r) {i j : ι} (hij : i ≠ j) :
    Disjoint (sphere (c i) (r i)) (sphere (c j) (r j)) :=
  (h.2 hij).mono sphere_subset_closedBall sphere_subset_closedBall

/-- The disc with no hole is simply connected. -/
theorem simplyConnectedSpace_discWithHoles_of_isEmpty [IsEmpty ι] (c : ι → ℂ) (r : ι → ℝ) :
    SimplyConnectedSpace (discWithHoles c r) := by
  have := Complex.simplyConnectedSpace_closedBall
  exact (Homeomorph.setCongr (discWithHoles_of_isEmpty c r)).toHomotopyEquiv.simplyConnectedSpace

/-- A disc with at least one hole is not simply connected. -/
theorem not_simplyConnectedSpace_discWithHoles [Nonempty ι] (h : IsHoleConfiguration c r) :
    ¬ SimplyConnectedSpace (discWithHoles c r) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Complex.not_simplyConnectedSpace_closedBall_diff_iUnion_ball (h.1 i).1 (h.1 i).2
    fun j hj => h.2 (Ne.symm hj)

/-! ### The standard disc with `g` holes -/

/-- The `g` closed discs of radius `1 / (4 (g + 1))` about the points `k / (g + 1)`, `k < g`, are
a configuration of holes: for every number of holes there is one. -/
theorem isHoleConfiguration_standard (g : ℕ) :
    IsHoleConfiguration (fun k : Fin g => (((k : ℕ) / (g + 1 : ℝ) : ℝ) : ℂ))
      fun _ => 1 / (4 * (g + 1 : ℝ)) := by
  have hG : (0 : ℝ) < g + 1 := by positivity
  refine ⟨fun k => ⟨by positivity, fun w hw => ?_⟩, fun k l hkl => ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have hk : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.2
    have hnorm : ‖(((k : ℕ) / (g + 1 : ℝ) : ℝ) : ℂ)‖ = (k : ℕ) / (g + 1 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖w‖ = ‖(w - (((k : ℕ) / (g + 1 : ℝ) : ℝ) : ℂ)) + (((k : ℕ) / (g + 1 : ℝ) : ℝ) : ℂ)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖w - (((k : ℕ) / (g + 1 : ℝ) : ℝ) : ℂ)‖ + ‖(((k : ℕ) / (g + 1 : ℝ) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ 1 / (4 * (g + 1 : ℝ)) + (k : ℕ) / (g + 1 : ℝ) := by rw [hnorm]; linarith
      _ = (1 / 4 + (k : ℕ)) / (g + 1 : ℝ) := by field_simp
      _ < 1 := by rw [div_lt_one hG]; linarith
  · refine closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div,
      abs_div, abs_of_pos hG]
    have hne : ((k : ℕ) : ℝ) - (l : ℕ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast fun h => hkl (Fin.ext h)
    have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by
      have hz : ((k : ℕ) : ℝ) - (l : ℕ) = (((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) := by push_cast; ring
      rw [hz] at hne ⊢
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
    calc 1 / (4 * (g + 1 : ℝ)) + 1 / (4 * (g + 1 : ℝ)) = (1 / 2) / (g + 1 : ℝ) := by
          field_simp; norm_num
      _ < |((k : ℕ) : ℝ) - (l : ℕ)| / (g + 1 : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hG]; linarith

/-- The standard disc with `g` holes `Manifold3.discWithHoles g`, which is the closed disc of
radius `g + 1` without the open discs of radius `1 / 4` about `0, …, g - 1`, becomes the disc
with the holes of `isHoleConfiguration_standard g` after division by `g + 1`. -/
theorem image_discWithHoles_standard (g : ℕ) :
    (fun z : ℂ => z / ((g + 1 : ℝ) : ℂ)) '' Manifold3.discWithHoles g =
      discWithHoles (fun k : Fin g => (((k : ℕ) / (g + 1 : ℝ) : ℝ) : ℂ))
        fun _ => 1 / (4 * (g + 1 : ℝ)) := by
  have hG : (0 : ℝ) < g + 1 := by positivity
  have hGc : ((g + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hG.ne'
  have hdist : ∀ (z : ℂ) (k : ℕ), ‖z / ((g + 1 : ℝ) : ℂ) - ((k / (g + 1 : ℝ) : ℝ) : ℂ)‖ =
      ‖z - k‖ / (g + 1 : ℝ) := by
    intro z k
    rw [Complex.ofReal_div, Complex.ofReal_natCast, ← sub_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hG.le]
  ext w
  simp only [mem_image, Manifold3.discWithHoles, mem_ofPred_eq, discWithHoles, mem_sdiff,
    mem_closedBall_zero_iff, mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
  constructor
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨?_, fun k => ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hG.le, div_le_one hG]
      exact hz
    · rw [hdist]
      calc 1 / (4 * (g + 1 : ℝ)) = (1 / 4) / (g + 1 : ℝ) := by field_simp
        _ ≤ ‖z - ((k : ℕ) : ℂ)‖ / (g + 1 : ℝ) :=
            div_le_div_of_nonneg_right (hk k k.2) hG.le
  · rintro ⟨hw, hk⟩
    have hz : w * ((g + 1 : ℝ) : ℂ) / ((g + 1 : ℝ) : ℂ) = w := mul_div_cancel_right₀ w hGc
    refine ⟨w * ((g + 1 : ℝ) : ℂ), ⟨?_, fun k hkg => ?_⟩, hz⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
      nlinarith
    · have h1 := hk ⟨k, hkg⟩
      have h2 := hdist (w * ((g + 1 : ℝ) : ℂ)) k
      rw [hz] at h2
      rw [h2, le_div_iff₀ hG] at h1
      calc (1 : ℝ) / 4 = 1 / (4 * (g + 1 : ℝ)) * (g + 1 : ℝ) := by field_simp
        _ ≤ ‖w * ((g + 1 : ℝ) : ℂ) - (k : ℂ)‖ := h1

end Model

section General

open BoundaryEdgeSurface BoundaryEdgeSurfaceSanity

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-! ### General properties -/

/-- A punctured monogon has exactly one boundary edge. -/
theorem ncard_eq_one_of_isPuncturedMonogon {M : BoundaryEdgeSurface S A} {n : ℕ}
    (h : M.IsPuncturedMonogon n) : A.ncard = 1 := by
  obtain ⟨⟨a, rfl⟩, -⟩ := h
  exact ncard_singleton a

/-- A surface without boundary edges is not a punctured monogon. -/
theorem not_isPuncturedMonogon_empty (M : BoundaryEdgeSurface S ∅) (n : ℕ) :
    ¬ M.IsPuncturedMonogon n := fun h => by
  have := ncard_eq_one_of_isPuncturedMonogon h
  simp at this

/-- Whether a marked surface is a punctured monogon depends only on the surface and on its set
of boundary edges, not on the orientation or on the parametrisations of the edges. -/
theorem isPuncturedMonogon_congr (M M' : BoundaryEdgeSurface S A) (n : ℕ) :
    M.IsPuncturedMonogon n ↔ M'.IsPuncturedMonogon n := by
  suffices H : ∀ M M' : BoundaryEdgeSurface S A, M.IsPuncturedMonogon n →
      M'.IsPuncturedMonogon n from ⟨H M M', H M' M⟩
  rintro M M' ⟨ha, c, r, h, hc, hh⟩
  refine ⟨ha, c, r, h, hc, fun a t => ?_⟩
  have hm : M'.param a t ∈ range (M.param a) := by
    rw [M.range_param a]
    exact param_mem M' a t
  obtain ⟨t', ht'⟩ := hm
  rw [← ht']
  exact hh a t'

/-- A homeomorphism of surfaces that carries the boundary edges of a marked surface to those of
another one carries punctured monogons to punctured monogons. -/
theorem isPuncturedMonogon_of_homeomorph {S' : Type*} [TopologicalSpace S'] [T2Space S']
    [CompactSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    {A' : Set (Set S')} {M : BoundaryEdgeSurface S A} {M' : BoundaryEdgeSurface S' A'} {n : ℕ}
    (f : S ≃ₜ S') (hf : A' = (fun a => f '' a) '' A) (h : M.IsPuncturedMonogon n) :
    M'.IsPuncturedMonogon n := by
  obtain ⟨⟨a, rfl⟩, c, r, h, hc, hh⟩ := h
  rw [image_singleton] at hf
  refine ⟨⟨f '' a, hf⟩, c, r, f.symm.trans h, hc, fun b t => ?_⟩
  have hb : M'.param b t ∈ f '' a := by
    have h1 := param_mem M' b t
    have h2 : b.1 = f '' a := by
      have h3 : b.1 ∈ ({f '' a} : Set (Set S')) := hf ▸ b.2
      exact h3
    rwa [h2] at h1
  obtain ⟨x, hx, hfx⟩ := hb
  have hx' : x ∈ range (M.param ⟨a, rfl⟩) := by rwa [M.range_param ⟨a, rfl⟩]
  obtain ⟨t', rfl⟩ := hx'
  rw [← hfx, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  exact hh _ t'

/-- The surface of an `n`-th punctured monogon is simply connected exactly when `n = 0`: the
number of punctures is then zero. -/
theorem simplyConnectedSpace_iff_of_isPuncturedMonogon {M : BoundaryEdgeSurface S A} {n : ℕ}
    (h : M.IsPuncturedMonogon n) : SimplyConnectedSpace S ↔ n = 0 := by
  obtain ⟨-, c, r, e, hc, -⟩ := h
  constructor
  · intro hS
    by_contra hn
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    exact not_simplyConnectedSpace_discWithHoles hc e.symm.toHomotopyEquiv.simplyConnectedSpace
  · rintro rfl
    have := simplyConnectedSpace_discWithHoles_of_isEmpty c r
    exact e.toHomotopyEquiv.simplyConnectedSpace

/-- The surface of an `n`-th punctured monogon has genus zero and `n + 1` boundary circles: the
outer circle and one circle around each hole. -/
theorem isOfType_of_isPuncturedMonogon {M : BoundaryEdgeSurface S A} {n : ℕ}
    (h : M.IsPuncturedMonogon n) : Surface.IsOfType S 0 (n + 1) 0 := by
  obtain ⟨-, c, r, e, hc, -⟩ := h
  exact (isOfType_discWithHoles hc).of_homeomorph e.symm

/-- The number of holes is determined by the marked surface: it is an `n`-th punctured monogon
for at most one `n`. -/
theorem eq_of_isPuncturedMonogon {M : BoundaryEdgeSurface S A} {n n' : ℕ}
    (h : M.IsPuncturedMonogon n) (h' : M.IsPuncturedMonogon n') : n = n' :=
  Nat.succ_injective
    ((isOfType_of_isPuncturedMonogon h).boundaryCount_unique (isOfType_of_isPuncturedMonogon h'))

end General

section Disc

open Manifold MarkedDisc BoundaryEdgeSurface BoundaryEdgeSurfaceSanity

/-! ### The monogon: the disc with one boundary edge -/

/-- The homeomorphism from the closed unit ball of the Euclidean plane onto the closed unit disc
of the complex plane that sends the point with the coordinates `(x, y)` to `x + y i`. -/
noncomputable def discComplexHomeomorph : ClosedBall 2 ≃ₜ ↥(closedBall (0 : ℂ) 1) :=
  (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact (congrArg (· ≤ 1)
      (LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm x).symm).to_iff :
    ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ ↥(closedBall (0 : ℂ) 1))

/-- The homeomorphism `discComplexHomeomorph` preserves the norm. -/
theorem norm_discComplexHomeomorph (x : ClosedBall 2) :
    ‖(discComplexHomeomorph x : ℂ)‖ = ‖x.val‖ :=
  LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm x.val

/-- Every marked surface on the closed disc with exactly one boundary edge is a `0`-th
punctured monogon. -/
theorem isPuncturedMonogon_zero_disc {a : Set (ClosedBall 2)}
    (M : BoundaryEdgeSurface (ClosedBall 2) {a}) : M.IsPuncturedMonogon 0 := by
  refine ⟨⟨a, rfl⟩, ![], ![], discComplexHomeomorph.trans
    (Homeomorph.setCongr (discWithHoles_of_isEmpty _ _).symm), isHoleConfiguration_of_isEmpty _ _,
    fun b t => ?_⟩
  have hb : M.param b t ∈ (𝓡∂ 2).boundary (ClosedBall 2) := param_mem_boundary M b t
  rw [ClosedBall.boundary_eq] at hb
  exact (norm_discComplexHomeomorph _).trans hb

/-- **The monogon.**  The closed disc with the arc `edge 0 1` of its boundary circle as its only
boundary edge is a `0`-th punctured monogon. -/
theorem exists_isPuncturedMonogon_zero :
    ∃ M : BoundaryEdgeSurface (ClosedBall 2) {edge 0 1}, M.IsPuncturedMonogon 0 := by
  obtain ⟨M, -⟩ := exists_of_forall_edge (A := {edge 0 1}) (finite_singleton _)
    (fun a ha => ⟨0, 1, zero_lt_one, ha⟩) (pairwiseDisjoint_singleton _ _)
  exact ⟨M, isPuncturedMonogon_zero_disc M⟩

/-- The monogon exists: some marked surface is a `0`-th punctured monogon, so that the case of
no hole is not an empty one. -/
theorem exists_surface_isPuncturedMonogon_zero :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S) (A : Set (Set S))
      (M : BoundaryEdgeSurface S A), M.IsPuncturedMonogon 0 := by
  obtain ⟨M, hM⟩ := exists_isPuncturedMonogon_zero
  exact ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, M, hM⟩

/-- The closed disc is simply connected. -/
theorem simplyConnectedSpace_disc : SimplyConnectedSpace (ClosedBall 2) := by
  have := Complex.simplyConnectedSpace_closedBall
  exact discComplexHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The disc is not an `n`-th punctured monogon for `n ≥ 1`, whatever its boundary edges. -/
theorem not_isPuncturedMonogon_succ_disc {A : Set (Set (ClosedBall 2))}
    (M : BoundaryEdgeSurface (ClosedBall 2) A) (n : ℕ) : ¬ M.IsPuncturedMonogon (n + 1) :=
  fun h => Nat.succ_ne_zero n
    ((simplyConnectedSpace_iff_of_isPuncturedMonogon h).1 simplyConnectedSpace_disc)

/-- The bigon, the disc with two boundary edges, is a marked surface that is not a punctured
monogon. -/
theorem exists_bigon_not_isPuncturedMonogon :
    ∃ M : BoundaryEdgeSurface (ClosedBall 2) {discEdge 0, discEdge 1},
      ∀ n, ¬ M.IsPuncturedMonogon n := by
  obtain ⟨M⟩ := nonempty_bigon
  refine ⟨M, fun n h => ?_⟩
  have h1 := ncard_eq_one_of_isPuncturedMonogon h
  rw [ncard_pair (injective_discEdge.ne (by decide))] at h1
  exact absurd h1 (by decide)

end Disc

section Annulus

open Surface.CutExamples BoundaryEdgeSurface BoundaryEdgeSurfaceSanity

/-! ### The first punctured monogon: the annulus with one boundary edge -/

/-- Every marked surface on the closed annulus whose only boundary edge is an arc of the
boundary circle `circle × {0}` is a first punctured monogon. -/
theorem isPuncturedMonogon_one_annulus {t₀ t₁ : ℝ}
    (M : BoundaryEdgeSurface Annulus {annulusEdge t₀ t₁}) : M.IsPuncturedMonogon 1 := by
  have hset : closedBall (0 : ℂ) 1 \ ball 0 (1 / 2) =
      discWithHoles (fun _ : Fin 1 => (0 : ℂ)) fun _ => 1 / 2 := by
    rw [discWithHoles, iUnion_const]
  refine ⟨⟨_, rfl⟩, fun _ => 0, fun _ => 1 / 2,
    annulusDiscHomeomorph.trans (Homeomorph.setCongr hset), isHoleConfiguration_centre,
    fun b t => ?_⟩
  have hb : M.param b t ∈ annulusEdge t₀ t₁ := by
    have h1 := param_mem M b t
    have h2 : b.1 = annulusEdge t₀ t₁ := b.2
    rwa [h2] at h1
  obtain ⟨u, -, hu⟩ := hb
  rw [← hu]
  exact norm_annulusDiscHomeomorph_annulusPt u

/-- **The first punctured monogon.**  The closed annulus with the arc `annulusEdge 0 1` of one
boundary circle as its only boundary edge is a first punctured monogon. -/
theorem exists_isPuncturedMonogon_one :
    ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}, M.IsPuncturedMonogon 1 := by
  obtain ⟨M, -⟩ := exists_param_eq_annulusEdgeParam zero_lt_one (by norm_num)
  exact ⟨M, isPuncturedMonogon_one_annulus M⟩

/-- The annulus is not a `0`-th punctured monogon, whatever its boundary edges. -/
theorem not_isPuncturedMonogon_zero_annulus {A : Set (Set Annulus)}
    (M : BoundaryEdgeSurface Annulus A) : ¬ M.IsPuncturedMonogon 0 :=
  fun h => not_simplyConnectedSpace_annulus
    ((simplyConnectedSpace_iff_of_isPuncturedMonogon h).2 rfl)

/-- The annulus with two boundary edges on one boundary circle is not a punctured monogon. -/
theorem not_isPuncturedMonogon_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) (n : ℕ) :
    ¬ M.IsPuncturedMonogon n := by
  intro h
  have hne : annulusEdge 0 1 ≠ annulusEdge 2 3 := by
    intro he
    have hd : Disjoint (annulusEdge 0 1) (annulusEdge 2 3) :=
      disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)
    rw [← he, disjoint_self] at hd
    have hm : annulusPt 0 ∈ annulusEdge 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [hd] at hm
    exact hm
  have h1 := ncard_eq_one_of_isPuncturedMonogon h
  rw [ncard_pair hne] at h1
  exact absurd h1 (by decide)

end Annulus

end Skein.PuncturedMonogonSanity
