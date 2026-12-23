import Canon.TangleGeneral.Generation.Proofs.Pair.Families
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.Corner

/-!
# The slide between the caps of the two configurations

About its minimum the standard cubic is a cap over the corner of the configuration of a pair, and
read backwards one over the shifted corner of the mirrored configuration.  While the cuts slide
and the cubic bends over, the caps stay away from the cuts of the faces of the corner.

## Main definitions

* `TangleGeneral.Values.cornerStations`, `cornerSlide`: the sliding intervals over the cube.
* `TangleGeneral.Values.alignedSlideHeight`: the height of the bending cap.

## Main results

* `TangleGeneral.Values.cornerSlide_cut`: a cut during the slide.
* `TangleGeneral.Values.not_mem_cut`: **the bending cap misses the cuts of the corner.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open CobordismLow (MovingGrid)
open CobordismGeneral.Generation (cubePairIndex prefixGrid prefixIndex cubeFaces lastFace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- The middle cut is under the cap. -/
theorem capHeight_middle_pair {v x : ℝ} (hv : 0 ≤ v ∧ v ≤ 1)
    (h₁ : -(1 - 2 * v) * (131 / 128) - 1 / 128 ≤ x)
    (h₂ : x ≤ -(1 - 2 * v) * (131 / 128) + 1 / 128) : capHeight v x < 1 / 8 := by
  suffices key : ∀ b y : ℝ, b ≤ 1 → -1 ≤ b → -b * (131 / 128) - 1 / 128 ≤ y →
      y ≤ -b * (131 / 128) + 1 / 128 → y ≤ 0 → b * y ^ 3 + 3 * y ^ 2 < 17 / 8 by
    rcases le_total x 0 with h | h
    · have := key _ x (by linarith) (by linarith) h₁ h₂ h
      unfold capHeight
      linarith
    · have := key (-(1 - 2 * v)) (-x) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
      unfold capHeight
      nlinarith
  intro b y hb hb' h₁ h₂ hy
  have hy' : -33 / 32 ≤ y := by linarith
  have hb₀ : (-y - 1 / 128) * (128 / 131) ≤ b := by linarith
  have h3 : y ^ 3 ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hy]
  nlinarith [mul_le_mul_of_nonpos_right hb₀ h3, mul_nonneg (neg_nonneg.2 hy) (neg_nonneg.2 hy),
    mul_nonneg (sub_nonneg.2 hy') (neg_nonneg.2 hy),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hy') (neg_nonneg.2 hy)) (neg_nonneg.2 hy)]

/-- Four cuts of space over the three times of the configuration. -/
def stationGrid (lo hi : Fin 4 → ℝ) (h : ∀ i, lo i < hi i) (hlo : Monotone lo)
    (hhi : Monotone hi) : MovingGrid PUnit.{1} fun r ↦ (CobordismLow.Local.pairIndex r).len :=
  CobordismLow.Sites.Exchange.boxGrid PUnit.{1}
    (fun d ↦ match d with
      | 0 => lo
      | 1 => (![-3, 1 / 16, 2] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => hi
      | 1 => (![-2, 1 / 8, 3] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => h
      | 1 => fun j : Fin 3 ↦ by fin_cases j <;> norm_num)
    (fun d ↦ match d with
      | 0 => hlo
      | 1 => CobordismLow.Sites.Exchange.monotone_triple (by norm_num) (by norm_num))
    (fun d ↦ match d with
      | 0 => hhi
      | 1 => CobordismLow.Sites.Exchange.monotone_triple (by norm_num) (by norm_num))

/-- The positions of the cuts during the slide. -/
def cornerStations (k : Fin 4) :
    MovingGrid PUnit.{1} fun r ↦ (CobordismLow.Local.pairIndex r).len :=
  match k with
  | 0 => CobordismLow.Sites.pairGrid PUnit.{1}
  | 1 => stationGrid (![-4, -5 / 8, -1 / 32, 19 / 8]) (![-3, -3 / 8, -1 / 64, 21 / 8])
      (fun i ↦ by fin_cases i <;> norm_num)
      (CobordismLow.Sites.monotone_quad (by norm_num) (by norm_num) (by norm_num))
      (CobordismLow.Sites.monotone_quad (by norm_num) (by norm_num) (by norm_num))
  | 2 => stationGrid (![-4, -21 / 8, 1 / 64, 3 / 8]) (![-3, -19 / 8, 1 / 32, 5 / 8])
      (fun i ↦ by fin_cases i <;> norm_num)
      (CobordismLow.Sites.monotone_quad (by norm_num) (by norm_num) (by norm_num))
      (CobordismLow.Sites.monotone_quad (by norm_num) (by norm_num) (by norm_num))
  | 3 => stationGrid (![-4, -4, 1 / 64, 3 / 8]) (![-3, -3, 1 / 32, 5 / 8])
      (fun i ↦ by fin_cases i <;> norm_num)
      (CobordismLow.Sites.monotone_quad (by norm_num) (by norm_num) (by norm_num))
      (CobordismLow.Sites.monotone_quad (by norm_num) (by norm_num) (by norm_num))

variable (j : ℕ)

/-- The intervals of one position over the cube. -/
def stationIntervals (k : Fin 4) (i : Fin (j + 2)) : IntSimplex (cubePairIndex j i).len 1 :=
  Generation.gridIntervals (prefixGrid (cornerStations k) j) 1 i

/-- **The sliding intervals over the cube.** -/
def cornerSlide (i : Fin (j + 2)) : IntSimplex (cubePairIndex j i).len 1 :=
  IntSimplex.conv ![-2, 1] (IntSimplex.conv ![-1, 2]
    (IntSimplex.conv ![0, 3] (stationIntervals j 0 i) (stationIntervals j 1 i))
      (stationIntervals j 2 i)) (stationIntervals j 3 i)

/-- The bent cap. -/
def alignedSlideHeight (q : ℝ × (Fin 2 → ℝ)) : ℝ :=
  capHeight (slideWeight q.2) (q.1 - (1 - 2 * slideWeight q.2)) / 2

/-- It is smooth. -/
theorem contDiff_alignedSlideHeight : ContDiff ℝ ∞ alignedSlideHeight := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) ↦ slideWeight q.2 :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)).sub contDiff_const)
  unfold alignedSlideHeight capHeight
  fun_prop

variable {j}

/-- Before the last two directions grids over the cube agree. -/
theorem prefixGrid_congr_outside {p : Fin 2 → SimplexCategory} : ∀ (j : ℕ) (i : Fin (j + 2)),
    (i : ℕ) < j → ∀ (x : Fin ((prefixIndex j p i).len + 1))
      (D D' : MovingGrid PUnit.{1} fun r ↦ (p r).len),
        (prefixGrid D j).lo i x PUnit.unit = (prefixGrid D' j).lo i x PUnit.unit ∧
          (prefixGrid D j).hi i x PUnit.unit = (prefixGrid D' j).hi i x PUnit.unit := by
  intro j
  induction j with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i h x D D'
    induction i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact ih i (by simp at h; omega) x D D'

/-- A vertex of a face in one of the last two directions, in all grids at once. -/
theorem exists_lastVertex {p : Fin 2 → SimplexCategory} : ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2),
    (i : ℕ) = j + r → ∀ (G : CobordismLow.Local.Face 1 (prefixIndex j p))
      (x : Fin ((prefixIndex j p i).len + 1)), x ∈ G.1 i →
        ∃ y ∈ (lastFace j G).1 r, ∀ D : MovingGrid PUnit.{1} fun r ↦ (p r).len,
          (prefixGrid D j).lo i x = D.lo r y ∧ (prefixGrid D j).hi i x = D.hi r y := by
  intro j
  induction j with
  | zero =>
    intro i r h G x hx
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨x, hx, fun _ ↦ ⟨rfl, rfl⟩⟩
  | succ j ih =>
    intro i r h G x hx
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega) (fun i' ↦ G.1 i'.succ, G.2) x hx

variable {K : Fin (j + 2) → SimplexCategory} (g : K ⟶ cubePairIndex j)

/-- A cut during the slide. -/
theorem cornerSlide_cut (i : Fin (j + 2)) (r : Fin 2) (hi : (i : ℕ) = j + r)
    (x : Fin ((K i).len + 1)) :
    ∃ y ∈ (lastFace j (labelledFace g.op)).1 r, ∀ s : ExtSimplex 1,
      ((cornerSlide j i).reindex (g i).toOrderHom).a x s =
          (1 - Real.smoothTransition (ExtSimplex.affine ![-2, 1] s)) *
            ((1 - Real.smoothTransition (ExtSimplex.affine ![-1, 2] s)) *
              ((1 - Real.smoothTransition (ExtSimplex.affine ![0, 3] s)) *
                  (cornerStations 0).lo r y PUnit.unit +
                Real.smoothTransition (ExtSimplex.affine ![0, 3] s) *
                  (cornerStations 1).lo r y PUnit.unit) +
              Real.smoothTransition (ExtSimplex.affine ![-1, 2] s) *
                (cornerStations 2).lo r y PUnit.unit) +
            Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) *
              (cornerStations 3).lo r y PUnit.unit ∧
        ((cornerSlide j i).reindex (g i).toOrderHom).b x s =
          (1 - Real.smoothTransition (ExtSimplex.affine ![-2, 1] s)) *
            ((1 - Real.smoothTransition (ExtSimplex.affine ![-1, 2] s)) *
              ((1 - Real.smoothTransition (ExtSimplex.affine ![0, 3] s)) *
                  (cornerStations 0).hi r y PUnit.unit +
                Real.smoothTransition (ExtSimplex.affine ![0, 3] s) *
                  (cornerStations 1).hi r y PUnit.unit) +
              Real.smoothTransition (ExtSimplex.affine ![-1, 2] s) *
                (cornerStations 2).hi r y PUnit.unit) +
            Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) *
              (cornerStations 3).hi r y PUnit.unit := by
  obtain ⟨y, hy, hD⟩ := exists_lastVertex j i r hi (labelledFace g.op) ((g i).toOrderHom x)
    (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  refine ⟨y, hy, fun s ↦ ?_⟩
  simp only [cornerSlide, stationIntervals, IntSimplex.conv, IntSimplex.reindex,
    Generation.gridIntervals, (hD _).1, (hD _).2, and_self]

/-- The times of the positions are those of the configuration. -/
theorem cornerStations_time (k : Fin 4) (y : Fin 3) :
    (cornerStations k).lo 1 y PUnit.unit = (![-3, 1 / 16, 2] : Fin 3 → ℝ) y ∧
      (cornerStations k).hi 1 y PUnit.unit = (![-2, 1 / 8, 3] : Fin 3 → ℝ) y := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

/-- The last two directions of a face of the corner have no top time. -/
theorem lastTime_ne_top {G : CobordismLow.Local.Face 1 (cubePairIndex j)}
    (hG : G ∈ cubeFaces j CobordismLow.Local.pairCorner) {y : Fin 3}
    (hy : y ∈ (lastFace j G).1 1) : y ≠ 2 := fun e ↦
  (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (hG.1.2 (e ▸ hy))

/-- The graph of the bending cap misses the cuts of space of the corner. -/
theorem not_mem_cut (hg : labelledFace g.op ∈ cubeFaces j CobordismLow.Local.pairCorner)
    {y : Fin 4} (hy : y ∈ (lastFace j (labelledFace g.op)).1 0) {u v : Fin 3}
    (hu : u ∈ (lastFace j (labelledFace g.op)).1 1) (hv : v ∈ (lastFace j (labelledFace g.op)).1 1)
    (s : ExtSimplex 1) {X : ℝ}
    (hX : alignedSlideHeight (X, s.1) ∈
      Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) u) ((![-2, 1 / 8, 3] : Fin 3 → ℝ) v)) :
    X < (1 - Real.smoothTransition (ExtSimplex.affine ![-2, 1] s)) *
            ((1 - Real.smoothTransition (ExtSimplex.affine ![-1, 2] s)) *
              ((1 - Real.smoothTransition (ExtSimplex.affine ![0, 3] s)) *
                  (cornerStations 0).lo 0 y PUnit.unit +
                Real.smoothTransition (ExtSimplex.affine ![0, 3] s) *
                  (cornerStations 1).lo 0 y PUnit.unit) +
              Real.smoothTransition (ExtSimplex.affine ![-1, 2] s) *
                (cornerStations 2).lo 0 y PUnit.unit) +
            Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) *
              (cornerStations 3).lo 0 y PUnit.unit ∨
      (1 - Real.smoothTransition (ExtSimplex.affine ![-2, 1] s)) *
            ((1 - Real.smoothTransition (ExtSimplex.affine ![-1, 2] s)) *
              ((1 - Real.smoothTransition (ExtSimplex.affine ![0, 3] s)) *
                  (cornerStations 0).hi 0 y PUnit.unit +
                Real.smoothTransition (ExtSimplex.affine ![0, 3] s) *
                  (cornerStations 1).hi 0 y PUnit.unit) +
              Real.smoothTransition (ExtSimplex.affine ![-1, 2] s) *
                (cornerStations 2).hi 0 y PUnit.unit) +
            Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) *
              (cornerStations 3).hi 0 y PUnit.unit < X := by
  obtain ⟨-, hw', hu₁, hz₀⟩ := slide_weights s
  have hW : 0 ≤ slideWeight s.1 ∧ slideWeight s.1 ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hu' : 0 ≤ Real.smoothTransition (ExtSimplex.affine ![0, 3] s) ∧
      Real.smoothTransition (ExtSimplex.affine ![0, 3] s) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hz' : 0 ≤ Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) ∧
      Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [hw']
  simp only [alignedSlideHeight] at hX
  generalize Real.smoothTransition (ExtSimplex.affine ![0, 3] s) = U at hu₁ hu'
  generalize Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) = Z at hz₀ hz'
  generalize slideWeight s.1 = w at hu₁ hz₀ hX hW
  obtain ⟨hX₀, hX₁⟩ := hX
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hg
  have hv₁ : (![-2, 1 / 8, 3] : Fin 3 → ℝ) v ≤ 1 / 8 := by
    rcases (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) v
      (lastTime_ne_top ⟨⟨h₀, h₁⟩, h₂⟩ hv) with rfl | rfl <;> norm_num
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  obtain ⟨hlo, hhi⟩ := hc
  rcases (by decide : ∀ c : Fin 4, c ∈ ({1, 2, 3} : Finset (Fin 4)) → c = 1 ∨ c = 2 ∨ c = 3) y
    (h₀ hy) with rfl | rfl | rfl
  · change (1 - Z) * ((1 - w) * ((1 - U) * (-5 / 8) + U * (-5 / 8)) + w * (-21 / 8)) + Z * -4 ≤ X
      at hlo
    change X ≤ (1 - Z) * ((1 - w) * ((1 - U) * (-3 / 8) + U * (-3 / 8)) + w * (-19 / 8)) + Z * -3
      at hhi
    have key := (capHeight_outer (x := X - (1 - 2 * w)) hW).1
    rcases eq_or_ne w 1 with rfl | hw
    · have := key (Or.inr ⟨rfl, by nlinarith⟩)
      linarith
    · rw [hz₀ hw] at hlo hhi
      have := key (Or.inl ⟨by linarith, by linarith⟩)
      linarith
  · change (1 - Z) * ((1 - w) * ((1 - U) * (-1 / 32) + U * (-1 / 32)) + w * (1 / 64)) +
      Z * (1 / 64) ≤ X at hlo
    change X ≤ (1 - Z) * ((1 - w) * ((1 - U) * (-1 / 64) + U * (-1 / 64)) + w * (1 / 32)) +
      Z * (1 / 32) at hhi
    have := capHeight_middle_pair hW (x := X - (1 - 2 * w))
      (by
        rcases eq_or_ne w 1 with rfl | hw
        · linarith
        · rw [hz₀ hw] at hlo; linarith)
      (by
        rcases eq_or_ne w 1 with rfl | hw
        · linarith
        · rw [hz₀ hw] at hhi; linarith)
    have hu₀ : u ≠ 0 := by
      rintro rfl
      exact h₂ ⟨(CobordismGeneral.Generation.lastFace_snd j (labelledFace g.op)).symm ▸
          Generation.zero_mem_spannedFace g,
        Finset.singleton_subset_iff.2 hy, Finset.singleton_subset_iff.2 hu⟩
    obtain rfl : u = 1 := by
      have := lastTime_ne_top ⟨⟨h₀, h₁⟩, h₂⟩ hu
      omega
    change (1 / 16 : ℝ) < _ at hX₀
    linarith
  · change (1 - Z) * ((1 - w) * ((1 - U) * 3 + U * (19 / 8)) + w * (3 / 8)) + Z * (3 / 8) ≤ X
      at hlo
    change X ≤ (1 - Z) * ((1 - w) * ((1 - U) * 4 + U * (21 / 8)) + w * (5 / 8)) + Z * (5 / 8)
      at hhi
    have key := (capHeight_outer (x := X - (1 - 2 * w)) hW).2
    rcases eq_or_ne w 0 with rfl | hw
    · rw [hz₀ (by norm_num)] at hlo
      have := key (Or.inr ⟨rfl, by nlinarith⟩)
      linarith
    · rw [hu₁ hw] at hlo hhi
      rcases eq_or_ne w 1 with rfl | hw₁
      · have := key (Or.inl ⟨by linarith, by linarith⟩)
        linarith
      · rw [hz₀ hw₁] at hlo hhi
        have := key (Or.inl ⟨by linarith, by linarith⟩)
        linarith

end TangleGeneral.Values

end
