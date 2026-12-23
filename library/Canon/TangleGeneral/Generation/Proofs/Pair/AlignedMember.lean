import Canon.TangleGeneral.Generation.Proofs.BirthPath.Naturality
import Canon.TangleGeneral.Generation.Proofs.Pair.Configuration

/-!
# Marked cubics over the second last coordinate

A turn is aligned when it starts along the second last coordinate, in either direction.  A pair of
aligned turns has one of two chiralities: with the first one the cubic is the graph over that
coordinate of the standard one, with the second of the standard one read backwards.  So aligned
turns become turns with signs, and the paths of births along them are placed over all intervals
over which the graphs are.

## Main definitions

* `TangleGeneral.Generation.IsAligned`, `AlignedTurn`: the aligned turns.
* `TangleGeneral.Generation.alignedSigned`: aligned turns with signs, for a chirality.
* `TangleGeneral.Generation.alignedData`, `markedCubic`: the cubics and their marked families.

## Main results

* `TangleGeneral.Generation.hasPoints_markedCubic`: a criterion for their classes.
* `TangleGeneral.Generation.markedCubic_spatial`, `markedCubic_reindex`: naturality.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

variable {m l : ℕ}

/-- The coordinate of the start of a turn along the second last direction. -/
def axisStart : C(Turn 0 (m + 1), ℝ) :=
  ⟨fun γ ↦ ((Turn.start γ).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 2)))
      (Sum.inr (Fin.last m).castSucc),
    (PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp Turn.start.continuous))⟩

/-- A turn starts along the second last direction. -/
def IsAligned (γ : Turn 0 (m + 1)) : Prop :=
  (axisStart γ = 1 ∨ axisStart γ = -1) ∧ ∀ i : Fin (m + 1), i ≠ Fin.last m →
    ((Turn.start γ).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 2))) (Sum.inr i.castSucc) = 0

/-- The turns which start along the second last direction. -/
abbrev AlignedTurn (m : ℕ) : Type :=
  {γ : Turn 0 (m + 1) // IsAligned γ}

/-- Whether an aligned turn starts along the coordinate is locally constant. -/
theorem isLocallyConstant_axisStart_pos :
    IsLocallyConstant fun γ : AlignedTurn m ↦ decide (0 < axisStart γ.1) := by
  have hc : Continuous fun γ : AlignedTurn m ↦ axisStart γ.1 :=
    axisStart.continuous.comp continuous_subtype_val
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro b
  cases b
  · rw [show (fun γ : AlignedTurn m ↦ decide (0 < axisStart γ.1)) ⁻¹' {false} =
        (fun γ : AlignedTurn m ↦ axisStart γ.1) ⁻¹' Iio 0 from ext fun γ ↦ by
      rcases γ.2.1 with h | h <;> simp [h]]
    exact isOpen_Iio.preimage hc
  · rw [show (fun γ : AlignedTurn m ↦ decide (0 < axisStart γ.1)) ⁻¹' {true} =
        (fun γ : AlignedTurn m ↦ axisStart γ.1) ⁻¹' Ioi 0 from ext fun γ ↦ by simp]
    exact isOpen_Ioi.preimage hc

/-- **Aligned turns with signs**: the sign is the chirality times the direction of the start. -/
def alignedSigned (c : Bool) : C(AlignedTurn m, Turn 0 (m + 1) × Bool) :=
  ⟨fun γ ↦ (γ.1, c == decide (0 < axisStart γ.1)),
    continuous_subtype_val.prodMk
      (isLocallyConstant_axisStart_pos.comp (c == ·)).continuous⟩

/-- A chirality as a number. -/
def chirality (c : Bool) : ℝ :=
  if c then 1 else -1

/-- The standard cubic takes the chirality out. -/
theorem pairProfile_chirality (c : Bool) (t X : ℝ) :
    pairProfile t (chirality c * X) = chirality c * pairProfile t X := by
  cases c with
  | false => simp [chirality, pairProfile]; ring
  | true => simp [chirality]

variable (B : C(ExtSimplex l, AlignedTurn m))

/-- The direction in which a family of aligned turns starts, `1` or `-1`. -/
def turnOrientation : ℝ :=
  if decide (0 < axisStart (B (ExtSimplex.vertex 0)).1) then 1 else -1

/-- All turns of a family start in the same direction. -/
theorem axisStart_eq (s : ExtSimplex l) : axisStart (B s).1 = turnOrientation B := by
  have := ExtSimplex.preconnectedSpace l
  have h : decide (0 < axisStart (B (ExtSimplex.vertex 0)).1) = decide (0 < axisStart (B s).1) :=
    (isLocallyConstant_axisStart_pos.comp_continuous B.continuous).apply_eq_of_preconnectedSpace
      (ExtSimplex.vertex 0) s
  rw [turnOrientation, h]
  rcases (B s).2.1 with h | h <;> simp [h]

variable (c : Bool) (T : (Fin (l + 1) → ℝ) → ℝ) (hT : ContDiff ℝ ∞ T)
  (hT₁ : ∀ σ, T σ ∈ Icc (0 : ℝ) 1)

/-- **The cubics of a chirality over aligned turns**, at moving times. -/
def alignedData : BirthPath.Data (m + 1) l where
  turns := (alignedSigned c).comp B
  smooth_start i := by
    convert ExtSimplex.isSmooth_const (l := l)
      (turnOrientation B * (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℝ) i) using 2 with s
    rcases eq_or_ne i (Fin.last m) with rfl | hi
    · rw [Pi.single_eq_same, mul_one]
      exact axisStart_eq B s
    · rw [Pi.single_eq_of_ne hi, mul_zero]
      exact (B s).2.2 i hi
  time := T
  smooth_time := hT
  time_mem := hT₁

/-- Their directions. -/
theorem dir_alignedData (s : ExtSimplex l) (i : Fin (m + 1)) :
    (alignedData B c T hT hT₁).dir s.1 i =
      turnOrientation B * (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℝ) i := by
  rw [BirthPath.Data.dir_val]
  rcases eq_or_ne i (Fin.last m) with rfl | hi
  · rw [Pi.single_eq_same, mul_one]
    exact axisStart_eq B s
  · rw [Pi.single_eq_of_ne hi, mul_zero]
    exact (B s).2.2 i hi

/-- Their signs: the chirality times the direction. -/
theorem sign_alignedData :
    (alignedData B c T hT hT₁).sign = chirality c * turnOrientation B := by
  rw [(alignedData B c T hT hT₁).sign_eq (ExtSimplex.vertex 0)]
  rcases (B (ExtSimplex.vertex 0)).2.1 with h | h <;> cases c <;>
    simp [alignedData, alignedSigned, chirality, turnOrientation, h]

/-- The variable of the graph of the standard cubic at a time of the curve. -/
theorem chirality_mul_abscissa (τ : ℝ) :
    chirality c * (turnOrientation B * τ) = (alignedData B c T hT hT₁).sign * τ := by
  rw [sign_alignedData, mul_assoc]

/-- The second last coordinate of the cubics. -/
theorem alignedData_path_axis (τ : ℝ) (s : ExtSimplex l) :
    (alignedData B c T hT hT₁).member.curve.path (τ, s.1) (Fin.last m).castSucc =
      turnOrientation B * τ := by
  simp [Member.curve_path_castSucc, BirthPath.Data.member, Member.ofTurn, dir_alignedData, mul_comm]

/-- The other horizontal coordinates of the cubics vanish. -/
theorem alignedData_path_of_ne (τ : ℝ) (s : ExtSimplex l) {i : Fin (m + 1)}
    (hi : i ≠ Fin.last m) :
    (alignedData B c T hT hT₁).member.curve.path (τ, s.1) i.castSucc = 0 := by
  simp [Member.curve_path_castSucc, BirthPath.Data.member, Member.ofTurn, dir_alignedData, hi]

/-- Their heights: the standard cubic of the chirality, over the second last coordinate. -/
theorem alignedData_path_height (τ : ℝ) (s : ExtSimplex l) :
    (alignedData B c T hT hT₁).member.curve.path (τ, s.1) (Fin.last (m + 1)) =
      pairProfile (T s.1) (chirality c * (turnOrientation B * τ)) := by
  rw [Member.curve_path_last, chirality_mul_abscissa B c T hT hT₁, BirthPath.Data.member]
  change (alignedData B c T hT hT₁).sign * pairProfile (T s.1) τ = _
  rw [BirthPath.Data.sign]
  exact (pairProfile_chirality _ _ _).symm

variable {kk : Fin (m + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- A point of a cubic in the box is a point of its graph in the box. -/
theorem graphInBox_of_mem {τ : ℝ} {s : ExtSimplex l}
    (h : ((alignedData B c T hT hT₁).member.curve.path (τ, s.1), s) ∈ boxFamily I) :
    GraphInBox I s (turnOrientation B * τ)
      (pairProfile (T s.1) (chirality c * (turnOrientation B * τ))) := by
  refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · have e := h i
    dsimp only at e
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2
      (show i ≠ Fin.last (m + 1) from fun e ↦ by simp [e] at hi)
    rwa [alignedData_path_of_ne B c T hT hT₁ τ s (i := j) fun e' ↦ by simp [e'] at hi] at e
  · have e := h (Fin.last m).castSucc
    dsimp only at e
    rwa [alignedData_path_axis] at e
  · have e := h (Fin.last (m + 1))
    dsimp only at e
    rwa [alignedData_path_height] at e

variable {f : ℝ × ExtSimplex l → ℝ} (hI : IsGraphPlaced I f)
  (hfT : ∀ X s, f (X, s) = pairProfile (T s.1) (chirality c * X))

include hI hfT in
/-- **The cubics are placed where their graphs are.** -/
theorem isPlaced_alignedData : (alignedData B c T hT hT₁).member.curve.IsPlaced I := by
  refine Member.isPlaced_curve _ (fun τ s hbox i j ↦ ?_) fun τ s hbox e j ↦ ?_
  · have hX := graphInBox_of_mem B c T hT hT₁ hbox
    change _ ∨ _ < τ * (alignedData B c T hT hT₁).member.dir s.1 i
    rw [← (alignedData B c T hT hT₁).member.curve_path_castSucc (τ, s.1)]
    rcases eq_or_ne i (Fin.last m) with rfl | hi
    · have h := hI.abscissa_notMem s _ (by rwa [hfT]) j
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      rwa [alignedData_path_axis]
    · have h := hI.zero_notMem i.castSucc (by
        simpa [Fin.lt_def] using Fin.lt_last_iff_ne_last.2 hi) j s
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      rwa [alignedData_path_of_ne _ _ _ _ _ _ _ hi]
  · have e' := ((alignedData B c T hT hT₁).slope_member_eq_zero_iff τ s.1).1 e
    have hd : deriv (fun Y ↦ f (Y, s)) (turnOrientation B * τ) = 0 := by
      simp only [hfT]
      rw [deriv_comp_mul_left, (CobordismLow.Sites.hasDerivAt_pairProfile _ _).deriv,
        chirality_mul_abscissa B c T hT hT₁, mul_pow, pow_two,
        BirthPath.Data.sign_mul_sign, one_mul, e']
      change chirality c • (3 * (1 - 2 * T s.1) / 2 - 3 * (1 - 2 * T s.1) / 2) = 0
      simp
    have h := hI.height_notMem s _ (by rw [hfT]; exact graphInBox_of_mem B c T hT hT₁ hbox) hd j
    rw [hfT, mem_Icc, not_and_or, not_le, not_le, ← alignedData_path_height B c T hT hT₁,
      Member.curve_path_last] at h
    exact h

/-- **The cubics as marked tangles**, marked by the chirality times the coordinate itself. -/
def markedCubic : MarkedSimplex kk l :=
  (alignedData B c T hT hT₁).marked (isPlaced_alignedData B c T hT hT₁ hI hfT)

/-- **The classes of the horizontal points of the cubics**: with the chirality times the abscissa
positive they are minima, negative marked maxima, and zero births. -/
theorem hasPoints_markedCubic (P : PointCondition (m + 1))
    (h : ∀ (s : ExtSimplex l) (X : ℝ),
      GraphInBox I s X (pairProfile (T s.1) (chirality c * X)) →
      deriv (pairProfile (T s.1)) (chirality c * X) = 0 →
      ∀ (M : Set (Total 0 (m + 2) l)) x w, (0 < chirality c * X → IsMinimum M x) →
        (chirality c * X < 0 → IsMaximum M x w) → (chirality c * X = 0 → IsBirth M x w) →
          P M x w) :
    (markedCubic B c T hT hT₁ hI hfT).HasPoints P :=
  (alignedData B c T hT hT₁).hasPoints_marked _ P fun s τ hbox hτ M x w ↦ by
    rw [← chirality_mul_abscissa B c T hT hT₁]
    refine h s (turnOrientation B * τ) (graphInBox_of_mem B c T hT hT₁ hbox) ?_ M x w
    rw [(CobordismLow.Sites.hasDerivAt_pairProfile _ _).deriv,
      chirality_mul_abscissa B c T hT hT₁, mul_pow, pow_two, BirthPath.Data.sign_mul_sign,
      one_mul, hτ]
    change 3 * (1 - 2 * T s.1) / 2 - 3 * (1 - 2 * T s.1) / 2 = 0
    simp

omit hI hfT in
/-- **The marked cubics commute with maps of vertices.** -/
theorem markedCubic_spatial (hI : IsGraphPlaced I f)
    (hfT : ∀ X s, f (X, s) = pairProfile (T s.1) (chirality c * X)) {m' : ℕ}
    (φ : Fin (m' + 1) → Fin (l + 1)) (B' : C(ExtSimplex m', AlignedTurn m))
    (hB : ∀ s, B' s = B (ExtSimplex.map φ s)) (T' : (Fin (m' + 1) → ℝ) → ℝ) (hT' : ContDiff ℝ ∞ T')
    (hT₁' : ∀ σ, T' σ ∈ Icc (0 : ℝ) 1)
    (hTT : ∀ s : ExtSimplex m', T' s.1 = T (ExtSimplex.map φ s).1) {f' : ℝ × ExtSimplex m' → ℝ}
    (hI' : IsGraphPlaced (fun i ↦ (I i).spatial φ) f')
    (hfT' : ∀ X s, f' (X, s) = pairProfile (T' s.1) (chirality c * X)) :
    (markedCubic B c T hT hT₁ hI hfT).spatial φ = markedCubic B' c T' hT' hT₁' hI' hfT' :=
  ((alignedData B c T hT hT₁).marked_spatial (alignedData B' c T' hT' hT₁') φ _
    (isPlaced_alignedData B' c T' hT' hT₁' hI' hfT')
    (fun s ↦ congrArg (alignedSigned c) (hB s)) hTT).symm

omit hI hfT in
/-- **Selecting intervals of the marked cubics.** -/
theorem markedCubic_reindex (hI : IsGraphPlaced I f)
    (hfT : ∀ X s, f (X, s) = pairProfile (T s.1) (chirality c * X)) {kk' : Fin (m + 2) → ℕ}
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) {f' : ℝ × ExtSimplex l → ℝ}
    (hI' : IsGraphPlaced (fun i ↦ (I i).reindex (g i)) f')
    (hfT' : ∀ X s, f' (X, s) = pairProfile (T s.1) (chirality c * X)) :
    (markedCubic B c T hT hT₁ hI hfT).reindex g = markedCubic B c T hT hT₁ hI' hfT' :=
  (alignedData B c T hT hT₁).marked_reindex _ g _

end TangleGeneral.Generation
