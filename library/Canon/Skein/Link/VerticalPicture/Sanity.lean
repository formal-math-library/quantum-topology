/-
Tests for the vertically framed local pictures of a Kauffman triple.
-/
import Canon.Skein.Link.VerticalPicture

/-!
# Tests for `Canon.Skein.Link.VerticalPicture`

Seen from above, the three pictures are the three cores, and each contains its core; they meet
the two sides `x = ±1` of the cube in the same four vertical segments, so that links equal
outside the cube fit all three; in the crossing the strand `y = x / 2` is the upper one; the
A-smoothing avoids the plane `x = 0` and joins the ends with the same sign of `x`, the
B-smoothing avoids `y = 0` and joins the ends with the same sign of `y`; the three pictures
differ, and the bands are not the blackboard ones.
-/

namespace Kauffman.VerticalPictureSanity

open Set

/-- The point of the cube with coordinates `x`, `y`, `z`. -/
noncomputable def pt (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : SkeinCube :=
  ⟨(x, y, z), ⟨⟨(abs_le.1 hx).1, (abs_le.1 hy).1, (abs_le.1 hz).1⟩,
    ⟨(abs_le.1 hx).2, (abs_le.1 hy).2, (abs_le.1 hz).2⟩⟩⟩

/-- The projection of the cube to the square under it. -/
def seenFromAbove (p : SkeinCube) : ℝ × ℝ := (p.1.1, p.1.2.1)

/-- The three cores. -/
def core : Fin 3 → Set SkeinCube := ![crossingCore, aSmoothingCore, bSmoothingCore]

/-- Each picture contains its core, and seen from above it is no wider than the core: the
framing is vertical. -/
theorem seenFromAbove_verticalPicture (i : Fin 3) :
    core i ⊆ verticalPicture i ∧
      seenFromAbove '' verticalPicture i = seenFromAbove '' core i := by
  have key : ∀ C : Set SkeinCube,
      C ⊆ verticalBand C ∧ seenFromAbove '' verticalBand C = seenFromAbove '' C := fun C => by
    have hsub : C ⊆ verticalBand C := fun p hp => ⟨p, hp, rfl, rfl, by norm_num⟩
    refine ⟨hsub, Subset.antisymm ?_ (image_mono hsub)⟩
    rintro _ ⟨p, ⟨q, hq, hx, hy, -⟩, rfl⟩
    exact ⟨q, hq, by simp [seenFromAbove, hx, hy]⟩
  fin_cases i <;> exact key _

/-- Seen from above, the crossing is the two diagonals of slope `±1/2`. -/
theorem seenFromAbove_crossing {p : SkeinCube} (hp : p ∈ verticalPicture 0) :
    p.1.2.1 = p.1.1 / 2 ∨ p.1.2.1 = -(p.1.1 / 2) := by
  obtain ⟨q, hq, hx, hy, -⟩ := hp
  rcases hq with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hx, hy]
  · exact Or.inl h
  · exact Or.inr h

/-- Within the middle of the crossing the strand `y = x / 2` is above height `0` and the other
strand is below. -/
theorem over_strand {p : SkeinCube} (hp : p ∈ verticalPicture 0) (hx : |p.1.1| < 3 / 4)
    (hne : p.1.1 ≠ 0) :
    (p.1.2.1 = p.1.1 / 2 → 0 < p.1.2.2) ∧ (p.1.2.1 = -(p.1.1 / 2) → p.1.2.2 < 0) := by
  obtain ⟨q, hq, hx', hy, hz⟩ := hp
  rw [hx'] at hx hne ⊢
  rw [hy]
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => by rw [h2] at hz1; linarith,
      fun h => absurd (by linarith : q.1.1 = 0) hne⟩
  · exact ⟨fun h => absurd (by linarith : q.1.1 = 0) hne,
      fun _ => by rw [h2] at hz2; linarith⟩

/-- The upper strand passes over the centre at height `1/2`. -/
theorem centre_mem_crossing :
    pt 0 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) ∈ verticalPicture 0 :=
  ⟨_, Or.inl ⟨by norm_num [pt], by norm_num [pt]⟩, rfl, rfl, by norm_num⟩

/-- The middle of the cube is missed by all three pictures. -/
theorem origin_not_mem (i : Fin 3) :
    pt 0 0 0 (by norm_num) (by norm_num) (by norm_num) ∉ verticalPicture i := by
  fin_cases i <;> rintro ⟨q, hq, hx, hy, hz⟩ <;> simp only [pt] at hx hy hz
  · rcases hq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2, ← hx] at hz <;> norm_num at hz
  · rcases hq.2 with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← hx] at h; norm_num at h
    · rw [← hx] at h; norm_num at h
  · have h := hq.2
    rw [← hy] at h
    norm_num at h

/-- On the sides `x = ±1` all three pictures are the same four vertical segments, at
`y = ±1/2` and height at most `1/8`. -/
theorem mem_iff_of_abs_eq_one (i : Fin 3) {p : SkeinCube} (hp : |p.1.1| = 1) :
    p ∈ verticalPicture i ↔ |p.1.2.1| = 1 / 2 ∧ |p.1.2.2| ≤ 1 / 8 := by
  have hb : ∀ t : ℝ, (t = p.1.1 / 2 ∨ t = -(p.1.1 / 2)) ↔ |t| = 1 / 2 := fun t => by
    rw [← abs_eq_abs, abs_div, hp, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  constructor
  · intro h
    obtain ⟨q, hq, hx, hy, hz⟩ : ∃ q ∈ core i, p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧
        |p.1.2.2 - q.1.2.2| ≤ 1 / 8 := by fin_cases i <;> exact h
    rw [hx] at hp hb
    have : |q.1.2.1| = 1 / 2 ∧ q.1.2.2 = 0 := by
      fin_cases i
      · rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(hb _).1 (Or.inl h1), by rw [h2, hp]; norm_num⟩
        · exact ⟨(hb _).1 (Or.inr h1), by rw [h2, hp]; norm_num⟩
      · rcases hq.2 with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [hp] at h1; norm_num at h1
        · exact ⟨h2, hq.1⟩
      · exact ⟨hq.2, hq.1⟩
    rw [hy]
    rw [this.2, sub_zero] at hz
    exact ⟨this.1, hz⟩
  · rintro ⟨hy, hz⟩
    let q := pt p.1.1 p.1.2.1 0 hp.le (by rw [hy]; norm_num) (by norm_num)
    have hq : q ∈ core i := by
      fin_cases i
      · rcases (hb _).2 hy with h | h
        · exact Or.inl ⟨h, by simp [q, pt, hp]⟩
        · exact Or.inr ⟨h, by simp [q, pt, hp]⟩
      · exact ⟨rfl, Or.inr ⟨by simp only [q, pt]; rw [hp]; norm_num, hy⟩⟩
      · exact ⟨rfl, hy⟩
    fin_cases i <;> exact ⟨q, hq, rfl, rfl, by simpa [q, pt] using hz⟩

/-- The A-smoothing keeps off the plane `x = 0`, and joins the two ends on each side of it by a
band over the segment `|x| = 1/2`, `|y| ≤ 1/2`. -/
theorem aSmoothing_joins :
    (∀ p ∈ verticalPicture 1, (1 : ℝ) / 2 ≤ |p.1.1| ∧ |p.1.2.2| ≤ 1 / 8) ∧
      ∀ p : SkeinCube, |p.1.1| = 1 / 2 → |p.1.2.1| ≤ 1 / 2 → |p.1.2.2| ≤ 1 / 8 →
        p ∈ verticalPicture 1 := by
  constructor
  · rintro p ⟨q, ⟨hq0, hq⟩, hx, -, hz⟩
    rw [hx]
    rw [hq0, sub_zero] at hz
    exact ⟨by rcases hq with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith, hz⟩
  · intro p hx hy hz
    exact ⟨pt p.1.1 p.1.2.1 0 (by rw [hx]; norm_num) (hy.trans (by norm_num)) (by norm_num),
      ⟨rfl, Or.inl ⟨hx, hy⟩⟩, rfl, rfl, by simpa [pt] using hz⟩

/-- The B-smoothing keeps off the plane `y = 0`: it is the two bands over the lines
`y = ±1/2`, each joining the two ends on one side of that plane. -/
theorem mem_bSmoothing_iff {p : SkeinCube} :
    p ∈ verticalPicture 2 ↔ |p.1.2.1| = 1 / 2 ∧ |p.1.2.2| ≤ 1 / 8 := by
  constructor
  · rintro ⟨q, ⟨hq0, hq⟩, -, hy, hz⟩
    rw [hy]
    rw [hq0, sub_zero] at hz
    exact ⟨hq, hz⟩
  · rintro ⟨hy, hz⟩
    refine ⟨pt p.1.1 p.1.2.1 0 ?_ (by rw [hy]; norm_num) (by norm_num), ⟨rfl, hy⟩, rfl, rfl,
      by simpa [pt] using hz⟩
    exact abs_le.2 ⟨p.2.1.1, p.2.2.1⟩

/-- The three pictures are different. -/
theorem pairwise_ne :
    verticalPicture 0 ≠ verticalPicture 1 ∧ verticalPicture 0 ≠ verticalPicture 2 ∧
      verticalPicture 1 ≠ verticalPicture 2 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (aSmoothing_joins.1 _ (h ▸ centre_mem_crossing)).1
    norm_num [pt] at this
  · have := (mem_bSmoothing_iff.1 (h ▸ centre_mem_crossing)).1
    norm_num [pt] at this
  · have h0 : pt 0 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) ∈ verticalPicture 2 :=
      mem_bSmoothing_iff.2 ⟨by norm_num [pt], by norm_num [pt]⟩
    have := (aSmoothing_joins.1 _ (h ▸ h0)).1
    norm_num [pt] at this

/-- The bands are not the blackboard ones: a point beside the core at the same height is not in
the band. -/
theorem beside_not_mem :
    pt 0 (9 / 16) 0 (by norm_num) (by norm_num) (by norm_num) ∉ verticalPicture 2 := fun h => by
  have := (mem_bSmoothing_iff.1 h).1
  norm_num [pt] at this

end Kauffman.VerticalPictureSanity
