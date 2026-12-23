import Canon.TangleGeneral.Higher.Proofs.Birth.SlotSide
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomStar
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPath
import Canon.TangleGeneral.Higher.Proofs.Pairs.StartEnd

/-!
# The intervals of the starts before the factors of the squeeze

The intervals of the start of a long box in a slot, divided in the horizontal directions by the
factors of the squeeze of the chosen map at the frames of parameters, are natural in these.
Multiplied by the factors they are standard on the sides of the origin: the axis between three and
four, the last time between two and three and the others between eight and nine.

## Main definitions

* `TangleGeneral.Higher.meetEndSizes`: the factors of the squeeze, one at the last time.
* `TangleGeneral.Higher.meetEndIntervals`: **the intervals.**

## Main results

* `TangleGeneral.Higher.meetEndIntervals_map`: they are natural.
* `TangleGeneral.Higher.startIntervals_bounds`: **the intervals of a start are bounded.**
* `TangleGeneral.Higher.meetEndIntervals_standard`: **times the factors they are standard.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hone : ∃ a, g a = 1)

/-- **The sizes**: the factors of the squeeze of the chosen map, one at the last time. -/
def meetEndSizes {L : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)
    (y : Fin (L.unop.len + 1) → ℝ) : Fin (k + (m + 2)) → ℝ :=
  Fin.snoc (squeezeScale p (meetValue hone z y)) 1

variable {L L' : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)

/-- They are positive. -/
theorem meetEndSizes_pos (y : Fin (L.unop.len + 1) → ℝ) (i : Fin (k + (m + 2))) :
    0 < meetEndSizes hone z y i := by
  induction i using Fin.lastCases with
  | last => exact lt_of_lt_of_eq one_pos (by simp [meetEndSizes])
  | cast r =>
    exact lt_of_lt_of_eq ((exists_isRowPositive_meetValue hone z y).choose_spec.squeezeScale_pos
      r) (by simp [meetEndSizes])

/-- They are smooth. -/
theorem contDiff_meetEndSizes : ContDiff ℝ ∞ (meetEndSizes hone z) :=
  contDiff_pi.2 fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa [meetEndSizes] using contDiff_const (c := (1 : ℝ))
    | cast r =>
      have h : ContDiff ℝ ∞ fun y ↦ squeezeScale p (meetValue hone z y) r :=
        contDiff_iff_contDiffAt.2 fun y ↦
          ContDiffAt.comp (g := fun A ↦ squeezeScale p A r) (f := meetValue hone z) y
            (contDiffAt_squeezeScale (exists_isRowPositive_meetValue hone z y).choose_spec r)
            (contDiff_meetValue hone z).contDiffAt
      simpa [meetEndSizes] using h

variable {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  (c : K.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))

/-- **The intervals of the start divided by the sizes.** -/
def meetEndIntervals : ∀ i, IntSimplex (K.unop i).len L.unop.len :=
  zoomIntervals (b := fun _ ↦ 0) contDiff_const (contDiff_meetEndSizes hone z)
    (fun y ↦ meetEndSizes_pos hone z y) (startIntervals c)

/-- Times the sizes they are those of the start. -/
theorem meetEndSizes_mul_meetEndIntervals (s : ExtSimplex L.unop.len) (i : Fin (k + (m + 2)))
    (j : Fin ((K.unop i).len + 1)) :
    meetEndSizes hone z s.1 i * (meetEndIntervals hone z c i).a j s =
        (startIntervals c i).a j s ∧
      meetEndSizes hone z s.1 i * (meetEndIntervals hone z c i).b j s =
        (startIntervals c i).b j s := by
  have h := (meetEndSizes_pos hone z s.1 i).ne'
  obtain ⟨ea, eb⟩ := zoomIntervals_eq (b := fun _ ↦ 0) contDiff_const
    (contDiff_meetEndSizes hone z) (fun y ↦ meetEndSizes_pos hone z y) (startIntervals c)
    i j s
  simp only [Pi.zero_apply, sub_zero] at ea eb
  rw [meetEndIntervals, ea, eb]
  exact ⟨mul_div_cancel₀ _ h, mul_div_cancel₀ _ h⟩

/-- **They are natural.** -/
theorem meetEndIntervals_map (φ : L ⟶ L') :
    meetEndIntervals hone ((meetFrameSet p g : SSet.{0}).map φ z) c =
      fun i ↦ (meetEndIntervals hone z c i).spatial φ.unop.toOrderHom := by
  funext i
  have e : ∀ s : ExtSimplex L'.unop.len,
      meetEndSizes hone ((meetFrameSet p g : SSet.{0}).map φ z) s.1 =
        meetEndSizes hone z (ExtSimplex.map φ.unop.toOrderHom s).1 := fun s ↦ by
    rw [meetEndSizes, meetEndSizes, meetValue_map]
  ext j s
  · refine mul_left_cancel₀
      (meetEndSizes_pos hone ((meetFrameSet p g : SSet.{0}).map φ z) s.1 i).ne' ?_
    rw [(meetEndSizes_mul_meetEndIntervals hone _ c s i j).1, e]
    exact (meetEndSizes_mul_meetEndIntervals hone z c _ i j).1.symm
  · refine mul_left_cancel₀
      (meetEndSizes_pos hone ((meetFrameSet p g : SSet.{0}).map φ z) s.1 i).ne' ?_
    rw [(meetEndSizes_mul_meetEndIntervals hone _ c s i j).2, e]
    exact (meetEndSizes_mul_meetEndIntervals hone z c _ i j).2.symm

omit [Finite ι] in
/-- **The intervals of a start are bounded**: below the axis by nine, in its direction by four, at
the last time by three. -/
theorem startIntervals_bounds (i : Fin (k + (m + 2))) (j : Fin ((K.unop i).len + 1))
    (s : ExtSimplex L.unop.len) :
    let a := (startIntervals (L := L) c i).a j s
    let b := (startIntervals (L := L) c i).b j s
    ((i : ℕ) < k + m → -9 ≤ a ∧ b ≤ 9) ∧ ((i : ℕ) = k + m → -4 ≤ a ∧ b ≤ 4) ∧
      ((i : ℕ) = k + m + 1 → -3 ≤ a ∧ b ≤ 3) := by
  intro a b
  let g' : K.unop ⟶ CobordismGeneral.Generation.cubeIndex (k + m + 2) :=
    fun i ↦ c i ≫ eqToHom (congrFun (cellIndex_eq_cubeIndex (k + m + 2) :
      HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) =
        CobordismGeneral.Generation.cubeIndex (k + m + 2)) i)
  refine ⟨fun hi ↦ ((pairIntervals_walls (g' ≫ cubeLongMap (k + m)) s).1 i hi j).2, fun hi ↦ ?_,
    fun hi ↦ ?_⟩
  · obtain rfl : i = (Fin.last (k + m)).castSucc := Fin.ext (by simpa using hi)
    exact ((pairIntervals_walls (g' ≫ cubeLongMap (k + m)) s).2 j 0).1
  · obtain rfl : i = Fin.last (k + m + 1) := Fin.ext (by simpa using hi)
    exact ((pairIntervals_walls (g' ≫ cubeLongMap (k + m)) s).2 0 j).2

/-- **Times the factors they are standard** on the sides of the origin. -/
theorem meetEndIntervals_standard (s : ExtSimplex L.unop.len)
    {side : ∀ i, Fin ((K.unop i).len + 1) → Bool}
    (hside : ∀ i, side i = sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals c i)) :
    let S := squeezeScale p (meetValue hone z s.1)
    let lo := fun i j ↦ (meetEndIntervals hone z c i).a j s
    let hi := fun i j ↦ (meetEndIntervals hone z c i).b j s
    (∀ r : Fin (k + (m + 1)), (r : ℕ) + 1 = k + (m + 1) →
      (-4 ≤ S r * lo r.castSucc 0 ∧ S r * hi r.castSucc (Fin.last _) ≤ 4) ∧
        ∀ j, (side r.castSucc j = true → 3 ≤ S r * lo r.castSucc j) ∧
          (side r.castSucc j = false → S r * hi r.castSucc j ≤ -3)) ∧
    ((-3 ≤ lo (Fin.last (k + (m + 1))) 0 ∧ hi (Fin.last (k + (m + 1))) (Fin.last _) ≤ 3) ∧
      ∀ j, (side (Fin.last (k + (m + 1))) j = true → 2 ≤ lo (Fin.last (k + (m + 1))) j) ∧
        (side (Fin.last (k + (m + 1))) j = false → hi (Fin.last (k + (m + 1))) j ≤ -2)) ∧
    ∀ r : Fin (k + (m + 1)), (r : ℕ) + 1 < k + (m + 1) →
      -9 ≤ S r * lo r.castSucc 0 ∧ S r * hi r.castSucc (Fin.last _) ≤ 9 ∧ ∀ j,
        (side r.castSucc j = true → 8 ≤ S r * lo r.castSucc j) ∧
          (side r.castSucc j = false → S r * hi r.castSucc j ≤ -8) := by
  intro S lo hi
  have hS : ∀ (r : Fin (k + (m + 1))) j,
      S r * lo r.castSucc j = (startIntervals (L := L) c r.castSucc).a j s ∧
        S r * hi r.castSucc j = (startIntervals (L := L) c r.castSucc).b j s := fun r j ↦ by
    simpa [meetEndSizes, S, lo, hi] using
      meetEndSizes_mul_meetEndIntervals hone z c s r.castSucc j
  have hT : ∀ j, lo (Fin.last (k + (m + 1))) j =
      (startIntervals (L := L) c (Fin.last (k + (m + 1)))).a j s ∧
        hi (Fin.last (k + (m + 1))) j =
          (startIntervals (L := L) c (Fin.last (k + (m + 1)))).b j s := fun j ↦ by
    simpa [meetEndSizes, lo, hi] using
      meetEndSizes_mul_meetEndIntervals hone z c s (Fin.last (k + (m + 1))) j
  have hsig := fun i j ↦ startIntervals_sides (L := L) c s i j
  have hbd := fun i j ↦ startIntervals_bounds (L := L) c i j s
  simp only [← hside] at hsig
  refine ⟨fun r hr ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · have hv : ((r.castSucc : Fin (k + (m + 2))) : ℕ) = k + m := by simp; omega
    exact ⟨⟨(hS r _).1 ▸ ((hbd r.castSucc 0).2.1 hv).1,
      (hS r _).2 ▸ ((hbd r.castSucc (Fin.last _)).2.1 hv).2⟩, fun j ↦
      ⟨fun e ↦ (hS r j).1 ▸ ((hsig r.castSucc j).1 e).2.1 hv,
        fun e ↦ (hS r j).2 ▸ ((hsig r.castSucc j).2 e).2.1 hv⟩⟩
  · have hv : ((Fin.last (k + (m + 1)) : Fin (k + (m + 2))) : ℕ) = k + m + 1 := by simp; omega
    exact ⟨⟨(hT _).1 ▸ ((hbd _ 0).2.2 hv).1, (hT _).2 ▸ ((hbd _ (Fin.last _)).2.2 hv).2⟩, fun j ↦
      ⟨fun e ↦ (hT j).1 ▸ ((hsig _ j).1 e).2.2 hv, fun e ↦ (hT j).2 ▸ ((hsig _ j).2 e).2.2 hv⟩⟩
  · have hv : ((r.castSucc : Fin (k + (m + 2))) : ℕ) < k + m := by simp; omega
    exact ⟨(hS r _).1 ▸ ((hbd r.castSucc 0).1 hv).1,
      (hS r _).2 ▸ ((hbd r.castSucc (Fin.last _)).1 hv).2, fun j ↦
      ⟨fun e ↦ (hS r j).1 ▸ ((hsig r.castSucc j).1 e).1 hv,
        fun e ↦ (hS r j).2 ▸ ((hsig r.castSucc j).2 e).1 hv⟩⟩

end TangleGeneral.Higher
