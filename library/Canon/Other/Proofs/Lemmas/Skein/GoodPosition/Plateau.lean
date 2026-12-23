import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AngleData

/-!
# Bumps on a plateau of data

Data may be constant and upright about a level, with each place in its own gate. A bump then moves
the places at that level to other places in the gates and turns the framings by whole turns. Moves
that keep the order of the heights keep the value.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A smooth bump about `y`: one up to distance `w / 4`, zero from `w / 2` on. -/
def plateauBump (y w x : ℝ) : ℝ :=
  Real.smoothTransition (4 / 3 * (1 - 4 * ((x - y) / w) ^ 2))

/-- The plateau bump is smooth. -/
lemma contDiff_plateauBump (y w : ℝ) : ContDiff ℝ ∞ (plateauBump y w) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
      (((contDiff_id.sub contDiff_const).div_const _).pow 2))))

/-- The plateau bump takes values in the unit interval. -/
lemma plateauBump_mem (y w x : ℝ) : plateauBump y w x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The plateau bump is one on the middle half. -/
lemma plateauBump_eq_one {y w x : ℝ} (hw : 0 < w) (h : x ∈ Icc (y - w / 4) (y + w / 4)) :
    plateauBump y w x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hu : |(x - y) / w| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, abs_le]
    constructor <;> linarith [h.1, h.2]
  nlinarith [sq_abs ((x - y) / w), abs_nonneg ((x - y) / w)]

/-- The plateau bump is zero outside. -/
lemma plateauBump_eq_zero {y w x : ℝ} (hw : 0 < w) (h : x ∉ Ioo (y - w / 2) (y + w / 2)) :
    plateauBump y w x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hu : 1 / 2 ≤ |(x - y) / w| := by
    rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · linarith [neg_le_abs (x - y)]
    · linarith [le_abs_self (x - y)]
  nlinarith [sq_abs ((x - y) / w)]

/-- Where the inner bump is not zero the outer one is one. -/
lemma plateauBump_outer {y w x : ℝ} (hw : 0 < w) (h : plateauBump y (w / 2) x ≠ 0) :
    plateauBump y w x = 1 := by
  have hx : x ∈ Ioo (y - w / 2 / 2) (y + w / 2 / 2) :=
    by_contra fun hx => h (plateauBump_eq_zero (by linarith) hx)
  exact plateauBump_eq_one hw ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The bump of the levels in the models is smooth. -/
lemma contDiff_levelBump (w : ℝ) : ContDiff ℝ ∞ (levelBump w) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_id.div_const _).pow 2)))

/-- The bump of the models takes values in the unit interval. -/
lemma levelBump_mem (w x : ℝ) : levelBump w x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The bump of the models is one at zero. -/
lemma levelBump_zero (w : ℝ) : levelBump w 0 = 1 := by
  simp [levelBump]

/-- The bump of the models is zero outside. -/
lemma levelBump_eq_zero {w x : ℝ} (hw : 0 < w) (h : x ∉ Ioo (-(w / 2)) (w / 2)) :
    levelBump w x = 0 := by
  rw [levelBump, Real.smoothTransition.one_of_one_le, sub_self]
  have hu : 1 / 2 ≤ |x / w| := by
    rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · linarith [neg_le_abs x]
    · linarith [le_abs_self x]
  nlinarith [sq_abs (x / w)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {b : ι → LevelBand F} {e : ι} {N : ℕ}

/-- Allowed data that are constant and upright about a level, each place in its own gate. -/
structure Plateau (S : GraphSite b e N) where
  /-- The data. -/
  data : GraphData N
  allowed : S.Allows data
  /-- The level. -/
  level : ℝ
  /-- Half the width. -/
  width : ℝ
  width_pos : 0 < width
  lower_mem : S.a' ≤ level - width
  upper_mem : level + width ≤ S.c'
  /-- The places. -/
  place : Fin N → ℂ
  flat : ∀ j, ∀ x ∈ Icc (level - width) (level + width),
    data.coordsAt j x = ((x, place j), (0, Complex.I))
  /-- The gates. -/
  gate : Fin N → Set ℂ
  place_mem : ∀ j, place j ∈ gate j
  convex_gate : ∀ j, Convex ℝ (gate j)
  disjoint_gate : Pairwise (Disjoint on gate)
  gate_height : ∀ j, ∀ P ∈ gate j, P.im ∈ Ioo (0 : ℝ) 1

namespace Plateau

variable {S : GraphSite b e N} (A : Plateau S)

/-- The interval of the plateau lies in that of the changes. -/
lemma level_mem_Icc : A.level ∈ Icc (A.level - A.width) (A.level + A.width) :=
  ⟨by linarith [A.width_pos], by linarith [A.width_pos]⟩

/-- Places in their gates are different. -/
lemma injective_of_mem {P : Fin N → ℂ} (h : ∀ j, P j ∈ A.gate j) : Injective P := fun i j e =>
  by_contra fun hne => (A.disjoint_gate hne).notMem_of_mem_left (h i) (e ▸ h j)

/-- The data of the plateau with new places and angles on it. -/
def put (P : Fin N → ℝ → ℂ) (θ : Fin N → ℝ → ℝ) : GraphData N :=
  A.data.patch (GraphData.ofAngle P θ) (A.level - A.width) (A.level + A.width)

/-- The places moved by the bump to `q`. -/
def movedPlace (q : Fin N → ℂ) (j : Fin N) (x : ℝ) : ℂ :=
  A.place j + plateauBump A.level A.width x • (q j - A.place j)

/-- The angles moved by the bump to the turns `k`. -/
def movedAngle (k : Fin N → ℤ) (j : Fin N) (x : ℝ) : ℝ :=
  plateauBump A.level A.width x * (2 * Real.pi * k j)

/-- The data moved by the bump to places `q` and turns `k` at the level. -/
def moved (q : Fin N → ℂ) (k : Fin N → ℤ) : GraphData N :=
  A.put (A.movedPlace q) (A.movedAngle k)

/-- Admissible families of places and angles on the plateau. -/
structure Fits (P : Fin N → ℝ → ℂ) (θ : Fin N → ℝ → ℝ) : Prop where
  contDiff_place : ∀ j, ContDiff ℝ ∞ (P j)
  contDiff_angle : ∀ j, ContDiff ℝ ∞ (θ j)
  outside : ∀ j, ∀ x ∉ Ioo (A.level - A.width / 2) (A.level + A.width / 2),
    P j x = A.place j ∧ θ j x = 0
  injective : ∀ x, Injective fun j => P j x
  height_mem : ∀ x j, (P j x).im ∈ Ioo (0 : ℝ) 1

/-- Near the ends of the plateau fitting data are the old ones. -/
lemma Fits.agree {P : Fin N → ℝ → ℂ} {θ : Fin N → ℝ → ℝ} (h : A.Fits P θ) (j : Fin N) {x : ℝ}
    (hx : x ∈ Icc (A.level - A.width) (A.level + A.width))
    (hx' : x ∉ Icc (A.level - A.width / 2) (A.level + A.width / 2)) :
    (GraphData.ofAngle P θ).coordsAt j x = A.data.coordsAt j x := by
  obtain ⟨h₁, h₂⟩ := h.outside j x fun hm => hx' (Ioo_subset_Icc_self hm)
  rw [A.flat j x hx]
  simp [GraphData.coordsAt, GraphData.ofAngle, h₁, h₂, GraphData.turnedUp_zero]

/-- Fitting data are allowed. -/
lemma Fits.allows {P : Fin N → ℝ → ℂ} {θ : Fin N → ℝ → ℝ} (h : A.Fits P θ) :
    S.Allows (A.put P θ) :=
  A.allowed.patch_ofAngle (by linarith [A.width_pos]) (by linarith [A.width_pos]) A.lower_mem
    A.upper_mem h.contDiff_place h.contDiff_angle (fun j x hx hx' => Fits.agree A h j hx hx')
    (fun x _ => h.injective x) fun x _ j => h.height_mem x j

/-- Fitting data are admissible at the level where the heights differ and the turns are whole. -/
lemma isAdmissibleLevel_put {P : Fin N → ℝ → ℂ} {θ : Fin N → ℝ → ℝ}
    (hh : Injective fun j => (P j A.level).im)
    (hk : ∀ j, ∃ k : ℤ, θ j A.level = 2 * Real.pi * k) :
    (A.put P θ).IsAdmissibleLevel A.level := by
  refine ⟨fun j => ?_, fun i j h => hh ?_⟩
  · obtain ⟨k, hk⟩ := hk j
    rw [put, (GraphData.patch_of_mem _ _ A.level_mem_Icc j).2]
    simp [GraphData.ofAngle, hk, GraphData.turnedUp_two_pi]
  · simpa [put, GraphData.patch_of_mem _ _ A.level_mem_Icc, GraphData.ofAngle] using h

/-- Moved places and angles fit, the targets being in the gates. -/
lemma fits_moved {q : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j) (k : Fin N → ℤ) :
    A.Fits (A.movedPlace q) (A.movedAngle k) := by
  have hmem : ∀ x j, A.movedPlace q j x ∈ A.gate j := fun x j => by
    have hb := plateauBump_mem A.level A.width x
    have := A.convex_gate j (A.place_mem j) (hq j) (by linarith [hb.2] : 0 ≤ 1 - plateauBump _ _ x)
      hb.1 (by ring)
    convert this using 1
    simp only [movedPlace]
    module
  refine ⟨fun j => contDiff_const.add ((contDiff_plateauBump _ _).smul contDiff_const),
    fun j => (contDiff_plateauBump _ _).mul contDiff_const, fun j x hx => ?_,
    fun x => A.injective_of_mem (hmem x), fun x j => A.gate_height j _ (hmem x j)⟩
  simp [movedPlace, movedAngle, plateauBump_eq_zero A.width_pos hx]

/-- At the level the moved data are the targets. -/
lemma moved_level (q : Fin N → ℂ) (k : Fin N → ℤ) (j : Fin N) :
    A.movedPlace q j A.level = q j ∧ A.movedAngle k j A.level = 2 * Real.pi * k j := by
  have := plateauBump_eq_one (y := A.level) (x := A.level) A.width_pos
    ⟨by linarith [A.width_pos], by linarith [A.width_pos]⟩
  simp [movedPlace, movedAngle, this]

/-- Moving nowhere gives the data back. -/
lemma moved_self : A.moved A.place 0 = A.data := by
  simp only [moved, put, GraphData.patch, GraphData.ofAngle]
  congr 1 <;> funext j x <;> split_ifs with hx
  · simpa [movedPlace, GraphData.coordsAt] using (congrArg (fun q => q.1.2) (A.flat j x hx)).symm
  · rfl
  · simpa [movedAngle, GraphData.turnedUp_zero, GraphData.coordsAt] using
      (congrArg Prod.snd (A.flat j x hx)).symm
  · rfl

variable [Finite ι] [DecidableEq ι] {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (b e).range)} {v : StatedTangle F → V}
  (hP : IsStepInvariant b v)
include hP

/-- Fitting data joined by fitting linear homotopies, fixed in angle and ordered in height at the
level, have one value. -/
theorem value_put_eq {P P' : Fin N → ℝ → ℂ} {θ θ' : Fin N → ℝ → ℝ} (h : A.Fits P θ)
    (h' : A.Fits P' θ') (hinj : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x,
      Injective fun j => (1 - l) • P j x + l • P' j x)
    (hheights : ∀ l ∈ Icc (0 : ℝ) 1,
      Injective fun j => ((1 - l) • P j A.level + l • P' j A.level).im)
    (hangle : ∀ j, θ' j A.level = θ j A.level ∧ ∃ k : ℤ, θ j A.level = 2 * Real.pi * k) :
    S.value hb v A.level (A.put P θ) = S.value hb v A.level (A.put P' θ') :=
  GraphSite.value_patch_eq hb hP A.allowed (u' := A.level - A.width / 2)
    (v' := A.level + A.width / 2) (by linarith [A.width_pos]) (by linarith [A.width_pos])
    A.lower_mem A.upper_mem A.level_mem_Icc h.contDiff_place h.contDiff_angle h'.contDiff_place
    h'.contDiff_angle
    (fun j x hx hx' => ⟨Fits.agree A h j hx hx', by
      rw [(h.outside j x fun hm => hx' (Ioo_subset_Icc_self hm)).1,
        (h'.outside j x fun hm => hx' (Ioo_subset_Icc_self hm)).1], by
      rw [(h.outside j x fun hm => hx' (Ioo_subset_Icc_self hm)).2,
        (h'.outside j x fun hm => hx' (Ioo_subset_Icc_self hm)).2]⟩)
    (fun l hl x _ => hinj l hl x) (fun x _ j => ⟨h.height_mem x j, h'.height_mem x j⟩) hheights
    hangle

/-- Targets that keep the order of the heights give one value. -/
theorem value_moved_eq_of_order {q q' : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j)
    (hq' : ∀ j, q' j ∈ A.gate j) (k : Fin N → ℤ)
    (hord : ∀ i j, i ≠ j → (q i).im < (q j).im ∧ (q' i).im < (q' j).im ∨
      (q j).im < (q i).im ∧ (q' j).im < (q' i).im) :
    S.value hb v A.level (A.moved q k) = S.value hb v A.level (A.moved q' k) := by
  have h := A.fits_moved hq k
  have h' := A.fits_moved hq' k
  refine A.value_put_eq hP h h' (fun l hl x => A.injective_of_mem fun j => ?_)
    (fun l hl i j e => ?_)
    fun j => ⟨rfl, k j, (A.moved_level q k j).2⟩
  · have hb := plateauBump_mem A.level A.width x
    have h₁ := A.convex_gate j (A.place_mem j) (A.convex_gate j (hq j) (hq' j)
      (by linarith [hl.2] : 0 ≤ 1 - l) hl.1 (by ring))
      (by linarith [hb.2] : 0 ≤ 1 - plateauBump A.level A.width x) hb.1 (by ring)
    convert h₁ using 1
    simp only [movedPlace]
    module
  · by_contra hne
    simp only [(A.moved_level q k _).1, (A.moved_level q' k _).1, Complex.add_im,
      Complex.smul_im, smul_eq_mul] at e
    rcases hord i j hne with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    · rcases eq_or_lt_of_le hl.1 with h0 | h0
      · rw [← h0] at e; linarith
      · nlinarith [mul_pos h0 (sub_pos.2 h₂), mul_nonneg (sub_nonneg.2 hl.2) (sub_pos.2 h₁).le]

end Plateau

end Canon.Skein
