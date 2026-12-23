import Canon.TangleGeneral.Labels.Proofs.PlaneSides.Height
import Canon.TangleGeneral.Labels.Proofs.StartRetraction

/-!
# The two sides of the height of planes

The planes of height at most one half slide inside their set to the planes orthogonal to the
vector, those of height at least one half lift to the planes containing it, and the planes of
height strictly between zero and one move onto those of height one half.  So the paths starting
in these closed sets are, up to homotopy, those starting in the open ones around them, and those
starting at the two extreme heights.

## Main definitions

* `TangleGeneral.PlaneSides.low u`, `high u`, `band u`: heights up to, from and equal to one half.
* `TangleGeneral.PlaneSides.flat u`, `upright u`: planes orthogonal to and containing `u`.
* `TangleGeneral.PlaneSides.loweringEquiv`, `raisingEquiv`: the equivalences of starts.

## Main results

* `TangleGeneral.PlaneSides.isWeakEquivalence_low`, `isWeakEquivalence_high`,
  `isWeakEquivalence_band`: the closed sets in the open ones.
-/

open CategoryTheory HigherCat HigherTangle CobordismLow unitInterval

noncomputable section

namespace TangleGeneral.PlaneSides

open TangleGeneral.Slices (slidePlane slidePlane_one)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} (u : E)

/-- The planes of height at most one half. -/
def low : Set (RealGrassmannian d E) := {P | height u P ≤ 1 / 2}

/-- The planes of height at least one half. -/
def high : Set (RealGrassmannian d E) := {P | 1 / 2 ≤ height u P}

/-- The planes of height one half. -/
def band : Set (RealGrassmannian d E) := {P | height u P = 1 / 2}

/-- The planes orthogonal to the vector. -/
def flat : Set (RealGrassmannian d E) := {P | P.1 u = 0}

/-- The planes containing the vector. -/
def upright : Set (RealGrassmannian d E) := {P | P.1 u = u}

/-- The planes not containing the vector. -/
def offUpright : Set (RealGrassmannian d E) := {P | P.1 u ≠ u}

/-- The planes not orthogonal to the vector. -/
def offFlat : Set (RealGrassmannian d E) := {P | P.1 u ≠ 0}

/-- The planes not containing the vector form an open set. -/
theorem isOpen_offUpright : IsOpen (offUpright (d := d) u) :=
  isOpen_ne_fun (continuous_subtype_val.clm_apply continuous_const) continuous_const

/-- The planes not orthogonal to the vector form an open set. -/
theorem isOpen_offFlat : IsOpen (offFlat (d := d) u) :=
  isOpen_ne_fun (continuous_subtype_val.clm_apply continuous_const) continuous_const

/-- The two sides meet in the band. -/
theorem low_inter_high : low (d := d) u ∩ high u = band u :=
  Set.ext fun P => (le_antisymm_iff (a := height u P)).symm

variable {u}

/-- Heights on a side that is open. -/
theorem mem_offUpright_iff (hn : ‖u‖ = 1) {P : RealGrassmannian d E} :
    P ∈ offUpright u ↔ height u P < 1 := by
  rw [lt_iff_le_and_ne, and_iff_right (height_le_one hn P)]
  exact (height_eq_one_iff hn P).not.symm

/-- Heights on the other side that is open. -/
theorem mem_offFlat_iff {P : RealGrassmannian d E} : P ∈ offFlat u ↔ 0 < height u P := by
  rw [lt_iff_le_and_ne, and_iff_right (height_nonneg u P)]
  exact (height_eq_zero_iff P).not.symm.trans ⟨Ne.symm, Ne.symm⟩

/-- The two open sides cover all planes. -/
theorem offUpright_union_offFlat (hn : ‖u‖ = 1) :
    offUpright (d := d) u ∪ offFlat u = Set.univ := by
  refine Set.eq_univ_of_forall fun P => ?_
  rcases lt_or_ge (height u P) 1 with h | h
  · exact Or.inl ((mem_offUpright_iff hn).2 h)
  · exact Or.inr (mem_offFlat_iff.2 (zero_lt_one.trans_le h))

/-- Low planes do not contain the vector. -/
theorem low_subset (hn : ‖u‖ = 1) : low (d := d) u ⊆ offUpright u := fun _ hP =>
  (mem_offUpright_iff hn).2 (lt_of_le_of_lt hP (by norm_num))

/-- High planes are not orthogonal to the vector. -/
theorem high_subset : high (d := d) u ⊆ offFlat u := fun _ hP =>
  mem_offFlat_iff.2 (lt_of_lt_of_le (by norm_num) hP)

/-- The band is on both open sides. -/
theorem band_subset (hn : ‖u‖ = 1) : band (d := d) u ⊆ offUpright u ∩ offFlat u := fun _ hP =>
  ⟨low_subset hn (le_of_eq hP), high_subset (ge_of_eq hP)⟩

/-- Flat planes are low. -/
theorem flat_subset_low : flat (d := d) u ⊆ low u := fun P hP => by
  change height u P ≤ 1 / 2
  rw [(height_eq_zero_iff P).2 hP]
  norm_num

/-- Upright planes are high. -/
theorem upright_subset_high (hn : ‖u‖ = 1) : upright (d := d) u ⊆ high u := fun P hP => by
  change 1 / 2 ≤ height u P
  rw [(height_eq_one_iff hn P).2 hP]
  norm_num

/-- The track of lowering a set of planes that do not contain the vector. -/
def lowerTrack {B : Set (RealGrassmannian d E)} (h : B ⊆ offUpright u) : PathsTo.StartTrack B :=
  ⟨(slidePlane u).comp ⟨fun w => (⟨w.2.1, h w.2.2⟩, 1 - (w.1 : ℝ)),
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))⟩,
    fun x => by simp⟩

/-- The track of raising a set of planes that are not orthogonal to the vector. -/
def raiseTrack {B : Set (RealGrassmannian d E)} (h : B ⊆ offFlat u) : PathsTo.StartTrack B :=
  ⟨(liftPlane u).comp ⟨fun w => (⟨w.2.1, h w.2.2⟩, 1 - (w.1 : ℝ)),
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))⟩,
    fun x => by simp⟩

/-- Lowering does not raise heights. -/
theorem height_lowerTrack (hn : ‖u‖ = 1) {B : Set (RealGrassmannian d E)}
    (h : B ⊆ offUpright u) (t : I) (P : B) :
    height u ((lowerTrack h).1 (t, P)) ≤ height u P.1 := by
  refine (height_slidePlane hn ⟨P.1, h P.2⟩ _).trans_le
    (slide_height_le ⟨height_nonneg u _, (mem_offUpright_iff hn).1 (h P.2)⟩ ⟨?_, ?_⟩) <;>
  linarith [t.2.1, t.2.2]

/-- Raising does not lower heights. -/
theorem height_raiseTrack (hn : ‖u‖ = 1) {B : Set (RealGrassmannian d E)}
    (h : B ⊆ offFlat u) (t : I) (P : B) :
    height u P.1 ≤ height u ((raiseTrack h).1 (t, P)) := by
  refine le_of_le_of_eq ?_ (height_liftPlane hn ⟨P.1, h P.2⟩ _).symm
  have hle := slide_height_le (a := 1 - height u P.1) (t := 1 - (t : ℝ))
    ⟨by linarith [height_le_one hn P.1], by linarith [mem_offFlat_iff.1 (h P.2)]⟩
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have e : (1 - (t : ℝ)) ^ 2 * (1 - height u P.1) * (1 - (1 - height u P.1)) /
      (1 - (1 - height u P.1) + (1 - (1 - (t : ℝ))) ^ 2 * (1 - height u P.1)) =
      (1 - (t : ℝ)) ^ 2 * height u P.1 * (1 - height u P.1) /
        (height u P.1 + (1 - (1 - (t : ℝ))) ^ 2 * (1 - height u P.1)) := by ring
  linarith [hle, e]

/-- Lowering ends at a plane orthogonal to the vector. -/
theorem lowerTrack_one (hn : ‖u‖ = 1) {B : Set (RealGrassmannian d E)} (h : B ⊆ offUpright u)
    (P : B) : (lowerTrack h).1 (1, P) ∈ flat u := by
  refine (height_eq_zero_iff _).1 ((height_slidePlane hn ⟨P.1, h P.2⟩ _).trans ?_)
  simp

/-- Raising ends at a plane containing the vector. -/
theorem raiseTrack_one (hn : ‖u‖ = 1) {B : Set (RealGrassmannian d E)} (h : B ⊆ offFlat u)
    (P : B) : (raiseTrack h).1 (1, P) ∈ upright u := by
  refine (height_eq_one_iff hn _).1 ((height_liftPlane hn ⟨P.1, h P.2⟩ _).trans ?_)
  simp

variable {e : RealGrassmannian d E}

/-- **The starts at most one half high are the flat starts**, up to homotopy. -/
def loweringEquiv (hn : ‖u‖ = 1) (e : RealGrassmannian d E) :
    ContinuousMap.HomotopyEquiv (PathsTo.StartsAt e (flat u)) (PathsTo.StartsAt e (low u)) :=
  PathsTo.startsAtHomotopyEquiv flat_subset_low (lowerTrack (low_subset hn))
    (fun t x => (height_lowerTrack hn _ t x).trans x.2) (lowerTrack_one hn _)
    fun t x hx => (height_eq_zero_iff _).1 (le_antisymm
      ((height_lowerTrack hn _ t x).trans_eq ((height_eq_zero_iff x.1).2 hx)) (height_nonneg u _))

/-- **The starts at least one half high are the upright starts**, up to homotopy. -/
def raisingEquiv (hn : ‖u‖ = 1) (e : RealGrassmannian d E) :
    ContinuousMap.HomotopyEquiv (PathsTo.StartsAt e (upright u)) (PathsTo.StartsAt e (high u)) :=
  PathsTo.startsAtHomotopyEquiv (upright_subset_high hn) (raiseTrack high_subset)
    (fun t x => le_trans x.2 (height_raiseTrack hn _ t x)) (raiseTrack_one hn _)
    fun t x hx => (height_eq_one_iff hn _).1 (le_antisymm (height_le_one hn _)
      (((height_eq_one_iff hn x.1).2 hx).symm.trans_le (height_raiseTrack hn _ t x)))

/-- **The low starts are those off the upright planes.** -/
theorem isWeakEquivalence_low (hn : ‖u‖ = 1) (e : RealGrassmannian d E) :
    HigherCat.IsWeakEquivalence (extSing.map (PathsTo.startsAtIncl (e := e) (low_subset hn))) :=
  PathsTo.isWeakEquivalence_startsAtIncl _ (lowerTrack subset_rfl)
    (fun t x => (mem_offUpright_iff hn).2
      ((height_lowerTrack hn _ t x).trans_lt ((mem_offUpright_iff hn).1 x.2)))
    (fun x => flat_subset_low (lowerTrack_one hn _ x))
    fun t x hx => (height_lowerTrack hn _ t x).trans hx

/-- **The high starts are those off the flat planes.** -/
theorem isWeakEquivalence_high (hn : ‖u‖ = 1) (e : RealGrassmannian d E) :
    HigherCat.IsWeakEquivalence
      (extSing.map (PathsTo.startsAtIncl (e := e) (high_subset (u := u)))) :=
  PathsTo.isWeakEquivalence_startsAtIncl _ (raiseTrack subset_rfl)
    (fun t x => mem_offFlat_iff.2
      (lt_of_lt_of_le (mem_offFlat_iff.1 x.2) (height_raiseTrack hn _ t x)))
    (fun x => upright_subset_high hn (raiseTrack_one hn _ x))
    fun t x hx => le_trans hx (height_raiseTrack hn _ t x)

/-- The track to height one half of the planes of intermediate height. -/
def middleTrack (hn : ‖u‖ = 1) :
    PathsTo.StartTrack (offUpright (d := d) u ∩ offFlat u) :=
  ⟨⟨fun w => if 1 / 2 ≤ height u w.2.1 then
      slidePlane u (⟨w.2.1, w.2.2.1⟩, 1 - (w.1 : ℝ) * (1 - halfTime (height u w.2.1)))
    else liftPlane u (⟨w.2.1, w.2.2.2⟩, 1 - (w.1 : ℝ) * (1 - halfTime (1 - height u w.2.1))), by
    have hh : Continuous fun w : I × ↥(offUpright (d := d) u ∩ offFlat u) => height u w.2.1 :=
      (height u).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hp : Continuous fun w : I × ↥(offUpright (d := d) u ∩ offFlat u) => w.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have ht : Continuous fun w : I × ↥(offUpright (d := d) u ∩ offFlat u) => (w.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h₁ : Continuous fun w : I × ↥(offUpright (d := d) u ∩ offFlat u) =>
        halfTime (height u w.2.1) :=
      continuousOn_halfTime.comp_continuous hh fun w =>
        ⟨mem_offFlat_iff.1 w.2.2.2, height_le_one hn _⟩
    have h₂ : Continuous fun w : I × ↥(offUpright (d := d) u ∩ offFlat u) =>
        halfTime (1 - height u w.2.1) :=
      continuousOn_halfTime.comp_continuous (continuous_const.sub hh) fun w =>
        ⟨sub_pos.2 ((mem_offUpright_iff hn).1 w.2.2.1), by linarith [height_nonneg u w.2.1]⟩
    refine Continuous.if_le
      ((slidePlane u).continuous.comp ((hp.subtype_mk _).prodMk
        (continuous_const.sub (ht.mul (continuous_const.sub h₁)))))
      ((liftPlane u).continuous.comp ((hp.subtype_mk _).prodMk
        (continuous_const.sub (ht.mul (continuous_const.sub h₂))))) continuous_const hh
      fun w hw => ?_
    rw [← hw, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, halfTime_half]
    simp⟩, fun x => by
      change (if _ then _ else _) = x.1
      simp⟩

/-- A time between a time of the unit interval and one. -/
theorem mix_mem {T : ℝ} (hT : T ∈ Set.Ioc (0 : ℝ) 1) (t : I) :
    1 - (t : ℝ) * (1 - T) ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor <;> nlinarith [t.2.1, t.2.2, hT.1, hT.2,
    mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hT.2)]

/-- A slide at a positive time keeps positive heights. -/
theorem slide_height_pos {a t : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 < t) :
    0 < t ^ 2 * a * (1 - a) / (1 - a + (1 - t) ^ 2 * a) := by
  have h0 := ha.1
  have h1 : 0 < 1 - a := by linarith [ha.2]
  positivity

/-- The track keeps intermediate heights. -/
theorem middleTrack_mem (hn : ‖u‖ = 1) (t : I) (P : ↥(offUpright (d := d) u ∩ offFlat u)) :
    (middleTrack hn).1 (t, P) ∈ offUpright (d := d) u ∩ offFlat u := by
  rw [Set.mem_inter_iff, mem_offUpright_iff hn, mem_offFlat_iff]
  have h0 := mem_offFlat_iff.1 P.2.2
  have h1 := (mem_offUpright_iff hn).1 P.2.1
  change height u (if _ then _ else _) < 1 ∧ 0 < height u (if _ then _ else _)
  split_ifs with h
  · rw [height_slidePlane hn]
    have hs := mix_mem (halfTime_mem (a := height u P.1) ⟨h, h1.le⟩) t
    exact ⟨lt_of_le_of_lt (slide_height_le ⟨h0.le, h1⟩ ⟨hs.1.le, hs.2⟩) h1,
      slide_height_pos ⟨h0, h1⟩ hs.1⟩
  · rw [height_liftPlane hn]
    have h' : height u P.1 < 1 / 2 := not_le.1 h
    have hs := mix_mem (halfTime_mem (a := 1 - height u P.1) ⟨by linarith, by linarith⟩) t
    set s := 1 - (t : ℝ) * (1 - halfTime (1 - height u P.1))
    have hle := slide_height_le (a := 1 - height u P.1) (t := s) ⟨by linarith, by linarith⟩
      ⟨hs.1.le, hs.2⟩
    have hpos := slide_height_pos (a := 1 - height u P.1) (t := s) ⟨by linarith, by linarith⟩ hs.1
    rw [sub_sub_cancel, mul_right_comm] at hle hpos
    exact ⟨by linarith, by linarith⟩

/-- The track ends at height one half. -/
theorem middleTrack_one (hn : ‖u‖ = 1) (P : ↥(offUpright (d := d) u ∩ offFlat u)) :
    (middleTrack hn).1 (1, P) ∈ band u := by
  have h0 := mem_offFlat_iff.1 P.2.2
  have h1 := (mem_offUpright_iff hn).1 P.2.1
  change height u (if _ then _ else _) = 1 / 2
  split_ifs with h
  · rw [height_slidePlane hn, Set.Icc.coe_one, one_mul, sub_sub_cancel]
    exact slide_height_halfTime ⟨h, h1⟩
  · rw [height_liftPlane hn, Set.Icc.coe_one, one_mul, sub_sub_cancel]
    have h' : height u P.1 < 1 / 2 := not_le.1 h
    have he := slide_height_halfTime (a := 1 - height u P.1) ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel, mul_right_comm] at he
    rw [he]
    norm_num

/-- The track keeps the band. -/
theorem middleTrack_band (hn : ‖u‖ = 1) (t : I) (P : ↥(offUpright (d := d) u ∩ offFlat u))
    (hP : P.1 ∈ band u) : (middleTrack hn).1 (t, P) ∈ band u := by
  have h : height u P.1 = 1 / 2 := hP
  change height u (if _ then _ else _) = 1 / 2
  rw [if_pos h.ge, h, halfTime_half, sub_self, mul_zero, sub_zero, slidePlane_one]
  exact h

/-- **The starts one half high are those strictly between the extremes.** -/
theorem isWeakEquivalence_band (hn : ‖u‖ = 1) (e : RealGrassmannian d E) :
    HigherCat.IsWeakEquivalence (extSing.map (PathsTo.startsAtIncl (e := e) (band_subset hn))) :=
  PathsTo.isWeakEquivalence_startsAtIncl _ (middleTrack hn) (middleTrack_mem hn)
    (middleTrack_one hn) (middleTrack_band hn)

end TangleGeneral.PlaneSides
