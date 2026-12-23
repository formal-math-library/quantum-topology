/-
Tests for Roseman moves: the seven local models and moves between pairs of round spheres.
-/
import Canon.SurfaceKnot.RosemanMove
import Canon.Lemmas.SurfaceKnot.TwoSpheres
import Canon.Lemmas.SurfaceKnot.Contact
import Canon.Lemmas.SurfaceKnot.GenericReparam
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Tests for Roseman moves

* There are seven moves, with one, one, two, two, three, two and four sheets.
* In the models the double curves, triple points and quadruple points appear at the times the
  pictures show.
* Pushing one round sphere into another is a double bubble move, and so is pulling it back.
* A move is an ambient isotopy between generic projections; tangent spheres and the empty surface
  have no move.
-/

noncomputable section

namespace SurfaceKnot

namespace RosemanMoveSanity

open scoped Manifold ContDiff Topology
open Filter TwoSpheres

/-! ### The seven moves -/

/-- There are seven moves, all different. -/
theorem seven_moves : ∃ l : List RosemanMoveType, l.Nodup ∧ l.length = 7 ∧ ∀ T, T ∈ l :=
  ⟨[.branchBubble, .branchSaddle, .doubleBubble, .doubleSaddle, .triplePair,
    .branchThroughSheet, .tetrahedral], by simp, rfl, fun T => by cases T <;> simp⟩

/-- The numbers of sheets taking part in the moves. -/
theorem numSheets_values :
    RosemanMoveType.branchBubble.numSheets = 1 ∧ RosemanMoveType.branchSaddle.numSheets = 1 ∧
    RosemanMoveType.doubleBubble.numSheets = 2 ∧ RosemanMoveType.doubleSaddle.numSheets = 2 ∧
    RosemanMoveType.triplePair.numSheets = 3 ∧
    RosemanMoveType.branchThroughSheet.numSheets = 2 ∧
    RosemanMoveType.tetrahedral.numSheets = 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The models -/

/-- Equality of two points of space by coordinates. -/
theorem triple_eq {a b c a' b' c' : ℝ} :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[a', b', c'] ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h
    exact ⟨by simpa using h' 0, by simpa using h' 1, by simpa using h' 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Equality of two points of the plane by coordinates. -/
theorem plane_eq {p q : EuclideanSpace ℝ (Fin 2)} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  ext i; fin_cases i
  · exact h.1
  · exact h.2

/-- The double points of the branch bubble are pairs `(u, ±v)` on a circle of radius `√(-t)`. -/
theorem branchBubble_eq_iff (i : Fin RosemanMoveType.branchBubble.numSheets) (t : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    RosemanMoveType.branchBubble.model i t p = RosemanMoveType.branchBubble.model i t q ↔
      p = q ∨ (q 0 = p 0 ∧ q 1 = -p 1 ∧ p 0 ^ 2 + p 1 ^ 2 = -t) := by
  simp only [RosemanMoveType.model, triple_eq, plane_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h1 with h | h
    · exact .inl ⟨h0, h⟩
    · by_cases hp : p 1 = 0
      · exact .inl ⟨h0, by linarith⟩
      · refine .inr ⟨h0.symm, by linarith, ?_⟩
        rw [show q 1 = -p 1 by linarith, ← h0] at h2
        have : p 1 * (p 1 ^ 2 + p 0 ^ 2 + t) = 0 := by linear_combination h2 / 2
        linarith [(mul_eq_zero.1 this).resolve_left hp]
  · rintro (⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · simp [h0, h1]
    · refine ⟨h0.symm, by simp [h1], ?_⟩
      rw [h0, h1]
      linear_combination 2 * p 1 * h2

/-- The branch bubble is embedded for positive times. -/
theorem branchBubble_injective {t : ℝ} (ht : 0 < t)
    (i : Fin RosemanMoveType.branchBubble.numSheets) :
    Function.Injective (RosemanMoveType.branchBubble.model i t) := fun p q h => by
  rcases (branchBubble_eq_iff i t p q).1 h with e | ⟨-, -, e⟩
  · exact e
  · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- The branch bubble has double points for negative times. -/
theorem branchBubble_not_injective {t : ℝ} (ht : t < 0)
    (i : Fin RosemanMoveType.branchBubble.numSheets) :
    ¬ Function.Injective (RosemanMoveType.branchBubble.model i t) := fun h => by
  have hs : 0 < √(-t) := Real.sqrt_pos.2 (by linarith)
  have e := h ((branchBubble_eq_iff i t !₂[0, √(-t)] !₂[0, -√(-t)]).2
    (.inr ⟨by simp, by simp, by simp [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ -t)]⟩))
  have := (plane_eq.1 e).2
  simp at this
  linarith

/-- The double points of the branch saddle lie over a hyperbola at every time but `0`. -/
theorem branchSaddle_eq_iff (i : Fin RosemanMoveType.branchSaddle.numSheets) (t : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    RosemanMoveType.branchSaddle.model i t p = RosemanMoveType.branchSaddle.model i t q ↔
      p = q ∨ (q 0 = p 0 ∧ q 1 = -p 1 ∧ p 1 ^ 2 - p 0 ^ 2 = -t) := by
  simp only [RosemanMoveType.model, triple_eq, plane_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h1 with h | h
    · exact .inl ⟨h0, h⟩
    · by_cases hp : p 1 = 0
      · exact .inl ⟨h0, by linarith⟩
      · refine .inr ⟨h0.symm, by linarith, ?_⟩
        rw [show q 1 = -p 1 by linarith, ← h0] at h2
        have : p 1 * (p 1 ^ 2 - p 0 ^ 2 + t) = 0 := by linear_combination h2 / 2
        linarith [(mul_eq_zero.1 this).resolve_left hp]
  · rintro (⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · simp [h0, h1]
    · refine ⟨h0.symm, by simp [h1], ?_⟩
      rw [h0, h1]
      linear_combination 2 * p 1 * h2

/-- The branch saddle has double points at every time. -/
theorem branchSaddle_not_injective (t : ℝ) (i : Fin RosemanMoveType.branchSaddle.numSheets) :
    ¬ Function.Injective (RosemanMoveType.branchSaddle.model i t) := fun h => by
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : (0 : ℝ) ≤ 1 + t ^ 2 + t := by nlinarith [sq_nonneg (t + 1 / 2)]
  have e := h ((branchSaddle_eq_iff i t !₂[√(1 + t ^ 2 + t), √(1 + t ^ 2)]
    !₂[√(1 + t ^ 2 + t), -√(1 + t ^ 2)]).2
    (.inr ⟨by simp, by simp, by
      simp [Real.sq_sqrt h1, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]⟩))
  have := (plane_eq.1 e).2
  simp at this
  linarith

/-- The two sheets of the double bubble meet in a circle of radius `√(-t)`. -/
theorem doubleBubble_eq_iff (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    RosemanMoveType.doubleBubble.model (0 : Fin 2) t p =
        RosemanMoveType.doubleBubble.model (1 : Fin 2) t q ↔
      p = q ∧ p 0 ^ 2 + p 1 ^ 2 = -t := by
  show (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[q 0, q 1, q 0 ^ 2 + q 1 ^ 2 + t] ↔ _
  rw [triple_eq, plane_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, by rw [h0, h1]; linarith⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, by rw [← h0, ← h1]; linarith⟩

/-- The two sheets of the double bubble are disjoint for positive times. -/
theorem doubleBubble_disjoint {t : ℝ} (ht : 0 < t) (p q : EuclideanSpace ℝ (Fin 2)) :
    RosemanMoveType.doubleBubble.model (0 : Fin 2) t p ≠
      RosemanMoveType.doubleBubble.model (1 : Fin 2) t q := fun h => by
  nlinarith [((doubleBubble_eq_iff t p q).1 h).2, sq_nonneg (p 0), sq_nonneg (p 1)]

/-- The two sheets of the double saddle meet in a hyperbola. -/
theorem doubleSaddle_eq_iff (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    RosemanMoveType.doubleSaddle.model (0 : Fin 2) t p =
        RosemanMoveType.doubleSaddle.model (1 : Fin 2) t q ↔
      p = q ∧ p 0 ^ 2 - p 1 ^ 2 = -t := by
  show (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[q 0, q 1, q 0 ^ 2 - q 1 ^ 2 + t] ↔ _
  rw [triple_eq, plane_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, by rw [h0, h1]; linarith⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, by rw [← h0, ← h1]; linarith⟩

/-- The two sheets of the double saddle meet at every time. -/
theorem doubleSaddle_meets (t : ℝ) : ∃ p q, RosemanMoveType.doubleSaddle.model (0 : Fin 2) t p =
    RosemanMoveType.doubleSaddle.model (1 : Fin 2) t q := by
  have h1 : (0 : ℝ) ≤ 1 + t ^ 2 - t := by nlinarith [sq_nonneg (t - 1 / 2)]
  refine ⟨!₂[√(1 + t ^ 2 - t), √(1 + t ^ 2)], _, (doubleSaddle_eq_iff t _ _).2 ⟨rfl, ?_⟩⟩
  simp [Real.sq_sqrt h1, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]

/-- The triple points of the triple pair: two for negative times, none for positive ones. -/
theorem triplePair_triple_iff (t : ℝ) (p q r : EuclideanSpace ℝ (Fin 2)) :
    (RosemanMoveType.triplePair.model (0 : Fin 3) t p =
        RosemanMoveType.triplePair.model (1 : Fin 3) t q ∧
      RosemanMoveType.triplePair.model (1 : Fin 3) t q =
        RosemanMoveType.triplePair.model (2 : Fin 3) t r) ↔
      p 1 = 0 ∧ q = p ∧ r = p ∧ p 0 ^ 2 = -t := by
  show ((!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[q 0, 0, q 1] ∧
    (!₂[q 0, 0, q 1] : EuclideanSpace ℝ (Fin 3)) = !₂[r 0, r 1, r 0 ^ 2 + t - r 1]) ↔ _
  simp only [triple_eq, plane_eq]
  constructor
  · rintro ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩
    refine ⟨a1, ⟨a0.symm, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [show r 0 = p 0 by linarith] at b2
    linarith
  · rintro ⟨h, ⟨q0, q1⟩, ⟨r0, r1⟩, e⟩
    exact ⟨⟨q0.symm, h, by linarith⟩, by linarith, by linarith, by rw [r0]; linarith⟩

/-- The double points of the sheet with the branch point. -/
theorem branchThroughSheet_umbrella_eq_iff (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    RosemanMoveType.branchThroughSheet.model (0 : Fin 2) t p =
        RosemanMoveType.branchThroughSheet.model (0 : Fin 2) t q ↔
      p = q ∨ (p 0 = 0 ∧ q 0 = 0 ∧ q 1 = -p 1) := by
  show (!₂[p 0, p 1 ^ 2, p 0 * p 1] : EuclideanSpace ℝ (Fin 3)) =
    !₂[q 0, q 1 ^ 2, q 0 * q 1] ↔ _
  rw [triple_eq, plane_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    by_cases hp : p 0 = 0
    · rcases eq_or_eq_neg_of_sq_eq_sq _ _ h1 with h | h
      · exact .inl ⟨h0, h⟩
      · exact .inr ⟨hp, h0.symm.trans hp, by linarith⟩
    · rw [← h0] at h2
      exact .inl ⟨h0, mul_left_cancel₀ hp h2⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · simp [h0, h1]
    · simp [h0, h1, h2]

/-- The branch point lies on the passing sheet at the time `0` alone. -/
theorem branchThroughSheet_branch_iff (t : ℝ) :
    (∃ r, RosemanMoveType.branchThroughSheet.model (0 : Fin 2) t 0 =
      RosemanMoveType.branchThroughSheet.model (1 : Fin 2) t r) ↔ t = 0 := by
  constructor
  · rintro ⟨r, h⟩
    change (!₂[(0 : EuclideanSpace ℝ (Fin 2)) 0, (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2,
      (0 : EuclideanSpace ℝ (Fin 2)) 0 * (0 : EuclideanSpace ℝ (Fin 2)) 1] :
        EuclideanSpace ℝ (Fin 3)) = !₂[r 0, t - r 0, r 1] at h
    simp at h
    linarith [h.1, h.2.1]
  · rintro rfl
    refine ⟨0, ?_⟩
    show (!₂[_, _, _] : EuclideanSpace ℝ (Fin 3)) = !₂[_, _, _]
    simp

/-- A triple point is present exactly when the sheet cuts the double line. -/
theorem branchThroughSheet_triple_iff (t : ℝ) :
    (∃ p q r, p ≠ q ∧ RosemanMoveType.branchThroughSheet.model (0 : Fin 2) t p =
        RosemanMoveType.branchThroughSheet.model (0 : Fin 2) t q ∧
      RosemanMoveType.branchThroughSheet.model (0 : Fin 2) t p =
        RosemanMoveType.branchThroughSheet.model (1 : Fin 2) t r) ↔ 0 < t := by
  constructor
  · rintro ⟨p, q, r, hne, h1, h2⟩
    rcases (branchThroughSheet_umbrella_eq_iff t p q).1 h1 with e | ⟨h0, h0', h'⟩
    · exact absurd e hne
    change (!₂[p 0, p 1 ^ 2, p 0 * p 1] : EuclideanSpace ℝ (Fin 3)) =
      !₂[r 0, t - r 0, r 1] at h2
    rw [triple_eq] at h2
    have hp : p 1 ≠ 0 := fun e => hne (plane_eq.2 ⟨h0.trans h0'.symm, by rw [h', e, neg_zero]⟩)
    have := pow_two_pos_of_ne_zero hp
    linarith [h2.1, h2.2.1]
  · intro ht
    refine ⟨!₂[0, √t], !₂[0, -√t], 0, fun e => ?_, ?_, ?_⟩
    · have := (plane_eq.1 e).2
      have hs : 0 < √t := Real.sqrt_pos.2 ht
      simp at this
      linarith
    · exact (branchThroughSheet_umbrella_eq_iff t _ _).2 (.inr ⟨by simp, by simp, by simp⟩)
    · show (!₂[_, _, _] : EuclideanSpace ℝ (Fin 3)) = !₂[_, _, _]
      simp [Real.sq_sqrt ht.le]

/-- The four sheets of the tetrahedral move have a common point at the time `0` alone. -/
theorem tetrahedral_quadruple_iff (t : ℝ) :
    (∃ x : EuclideanSpace ℝ (Fin 3), ∀ i : Fin RosemanMoveType.tetrahedral.numSheets,
      ∃ p, RosemanMoveType.tetrahedral.model i t p = x) ↔ t = 0 := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨p, hp⟩ := h (0 : Fin 4)
    obtain ⟨q, hq⟩ := h (1 : Fin 4)
    obtain ⟨r, hr⟩ := h (2 : Fin 4)
    obtain ⟨s, hs⟩ := h (3 : Fin 4)
    change (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) = x at hp
    change (!₂[q 0, 0, q 1] : EuclideanSpace ℝ (Fin 3)) = x at hq
    change (!₂[0, r 0, r 1] : EuclideanSpace ℝ (Fin 3)) = x at hr
    change (!₂[s 0, s 1, t - s 0 - s 1] : EuclideanSpace ℝ (Fin 3)) = x at hs
    have a := triple_eq.1 (hp.trans hs.symm)
    have b := triple_eq.1 (hq.trans hs.symm)
    have c := triple_eq.1 (hr.trans hs.symm)
    linarith [a.2.2, b.2.1, c.1]
  · rintro rfl
    refine ⟨!₂[0, 0, 0], fun i => ⟨0, ?_⟩⟩
    change Fin 4 at i
    fin_cases i <;> show (!₂[_, _, _] : EuclideanSpace ℝ (Fin 3)) = _ <;> simp

/-- At every time the origin is on the plane `z = 0`, and the planes `y = 0` and `x = 0` meet the
moving plane at `(0, 0, t)`. -/
theorem tetrahedral_triples (t : ℝ) :
    RosemanMoveType.tetrahedral.model (0 : Fin 4) t 0 = !₂[0, 0, 0] ∧
    RosemanMoveType.tetrahedral.model (1 : Fin 4) t !₂[0, t] = !₂[0, 0, t] ∧
    RosemanMoveType.tetrahedral.model (2 : Fin 4) t !₂[0, t] = !₂[0, 0, t] ∧
    RosemanMoveType.tetrahedral.model (3 : Fin 4) t 0 = !₂[0, 0, t] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> show (!₂[_, _, _] : EuclideanSpace ℝ (Fin 3)) = _ <;> simp

/-! ### Properties of moves -/

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
  {T : RosemanMoveType} {K : SurfaceKnot M} {K' : SurfaceKnot N}

/-- The moved surface-knot has the old orientation and the composed map. -/
theorem moved_orientation_toFun (K : SurfaceKnot M)
    (h : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) :
    (K.moved h).orientation = K.orientation ∧ ∀ a, (K.moved h).toFun a = h (K.toFun a) :=
  ⟨rfl, fun _ => rfl⟩

/-- A surface-knot moved by the identity is itself. -/
theorem moved_refl (K : SurfaceKnot M) :
    K.moved (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) = K := by cases K; rfl

/-- A move starts at a generic projection. -/
theorem hasGenericProjection_left (h : IsRosemanMove T K K') : K.HasGenericProjection := by
  obtain ⟨ψ, -, h0, -, hgen, -⟩ := h
  have := hgen 0 ⟨le_rfl, zero_le_one⟩ (by norm_num)
  rwa [h0, moved_refl] at this

/-- A move ends at a generic projection. -/
theorem hasGenericProjection_right (h : IsRosemanMove T K K') : K'.HasGenericProjection := by
  obtain ⟨ψ, -, -, ⟨g, hg, h1⟩, hgen, -⟩ := h
  exact hasGenericProjection_of_comp (K := K.moved (ψ 1)) hg h1
    (hgen 1 ⟨zero_le_one, le_rfl⟩ (by norm_num))

/-- Surface-knots related by a move are ambient isotopic. -/
theorem ambientIsotopic_of_isRosemanMove (h : IsRosemanMove T K K') : K.AmbientIsotopic K' := by
  obtain ⟨ψ, hψ, h0, ⟨g, hg, h1⟩, -, -⟩ := h
  refine ⟨g, hg, inferInstance, inferInstance, ψ, ?_, h0, h1⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hψ.contMDiff

/-- At an event there is one point over it for each sheet of the model. -/
theorem card_over_event {L : ℝ → SurfaceKnot M} {x : EuclideanSpace ℝ (Fin 3)}
    (h : HasEvent L T x) : Nat.card {b // (L (1 / 2)).shadow b = x} = T.numSheets := by
  obtain ⟨a, τ, φ, Φ, ha, hiff, -⟩ := h
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun b => (hiff b))]
  exact (Nat.card_range_of_injective ha).trans (Nat.card_fin _)

/-- At a double bubble event the two sheets are tangent. -/
theorem not_isGenericOver_of_doubleBubble {L : ℝ → SurfaceKnot M} {x : EuclideanSpace ℝ (Fin 3)}
    (h : HasEvent L .doubleBubble x) : ¬ (L (1 / 2)).IsGenericOver x := by
  obtain ⟨a, τ, φ, Φ, ha, hiff, hτ, -, -, -, hΦ, hbij, hφ⟩ := h
  obtain ⟨h0, c0, -, e0⟩ := hφ (0 : Fin 2)
  obtain ⟨h1, c1, -, e1⟩ := hφ (1 : Fin 2)
  have hin : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) ∞
      (fun p : EuclideanSpace ℝ (Fin 2) => ((1 / 2 : ℝ), p)) 0 :=
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hΦ' : DifferentiableAt ℝ (fun q => Φ (1 / 2, q)) 0 :=
    (hΦ.comp (0 : EuclideanSpace ℝ (Fin 3))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hne : φ (0 : Fin 2) (1 / 2, 0) ≠ φ (1 : Fin 2) (1 / 2, 0) := by
    rw [h0, h1]
    intro e
    exact absurd (ha e) (show (0 : Fin 2) ≠ 1 by decide)
  refine not_isGenericOver_of_contact hne ((hiff _).2 ⟨_, h0.symm⟩) ((hiff _).2 ⟨_, h1.symm⟩)
    ((c0.comp 0 hin).mdifferentiableAt (by simp)) ((c1.comp 0 hin).mdifferentiableAt (by simp))
    hΦ' hbij.1 ?_ ?_
  · filter_upwards [(hin.continuousAt.tendsto.eventually e0)] with p hp
    exact hp
  · filter_upwards [(hin.continuousAt.tendsto.eventually e1)] with p hp
    refine hp.trans (congrArg (fun q => Φ (1 / 2, q)) ?_)
    show (!₂[_, _, _] : EuclideanSpace ℝ (Fin 3)) = _
    simpa [one_div] using hτ

/-- The empty surface has no move. -/
theorem not_isRosemanMove_of_isEmpty [IsEmpty M] : ¬ IsRosemanMove T K K' := by
  rintro ⟨ψ, -, -, -, -, x, ⟨a, -⟩, -⟩
  exact isEmptyElim (a ⟨0, by cases T <;> simp [RosemanMoveType.numSheets]⟩)

end General

/-- Whatever its charts, the empty type carries no move. -/
theorem no_move_on_empty : ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Empty]
    (T : RosemanMoveType) (K K' : SurfaceKnot Empty), ¬ IsRosemanMove T K K' := by
  intro _ T K K'
  exact not_isRosemanMove_of_isEmpty

/-! ### Pushing one sphere into another -/

/-- A shear takes a pair of spheres to a pair of spheres. -/
theorem moved_shear (r z : ℝ) : (pair z).moved (shear r) = pair (z + r) :=
  eq_pair rfl (shear_comp_pair r z)

/-- A sphere sliding past the moment of contact has a double bubble event at the origin. -/
theorem hasEvent_pair {z : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h1 : z + f (1 / 2) = -1)
    (h2 : deriv f (1 / 2) ≠ 0) :
    HasEvent (fun s => (pair z).moved (shear (f s))) .doubleBubble 0 := by
  rw [show (fun s => (pair z).moved (shear (f s))) = fun s => pair (z + f s) from
    funext fun s => moved_shear (f s) z]
  exact exists_contact hf h1 h2

/-- A sphere sliding through the moment of contact is a double bubble move. -/
theorem isRosemanMove_pair {z : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (h1 : z + f (1 / 2) = -1) (h2 : deriv f (1 / 2) ≠ 0)
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ 1 / 2 → z + f s < 1 ∧ z + f s ≠ -1) :
    IsRosemanMove .doubleBubble (pair z) (pair (z + f 1)) := by
  refine ⟨fun s => shear (f s), contDiff_shear hf, by simp only [h0, shear_zero],
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, shear_comp_pair _ _⟩,
    fun s hs hne => ?_, 0, hasEvent_pair hf h1 h2, fun y hy => ?_⟩
  · rw [moved_shear]
    exact hasGenericProjection_pair (h3 s hs hne).1 (h3 s hs hne).2
  · rw [moved_shear, h1]
    exact isGenericOver_pair (by norm_num) (.inr hy)

/-- Pushing the lower sphere into the upper one is a double bubble move. -/
theorem isRosemanMove_push : IsRosemanMove .doubleBubble (pair (-3 / 2)) (pair (-1 / 2)) := by
  have h := isRosemanMove_pair (z := -3 / 2) (f := fun s => s) contDiff_id rfl (by norm_num)
    (by simp) fun s hs hne => ⟨by linarith [hs.2], fun e => hne (by linarith)⟩
  norm_num at h ⊢
  exact h

/-- Pulling it back out is a double bubble move as well. -/
theorem isRosemanMove_pull : IsRosemanMove .doubleBubble (pair (-1 / 2)) (pair (-3 / 2)) := by
  have h := isRosemanMove_pair (z := -1 / 2) (f := fun s => -s) contDiff_id.neg neg_zero
    (by norm_num) (by simp) fun s hs hne => ⟨by linarith [hs.1], fun e => hne (by linarith)⟩
  norm_num at h ⊢
  exact h

/-- The pushed pair has a double curve where the first had none. -/
theorem push_creates_double_points :
    Function.Injective (pair (-3 / 2)).shadow ∧ ¬ Function.Injective (pair (-1 / 2)).shadow := by
  have far : ∀ p q : ThreeSpheres.S,
      (-3 / 2 : ℝ) • EuclideanSpace.single 2 1 + p.1 ≠ EuclideanSpace.single 2 1 + q.1 := by
    intro p q h
    have hd : p.1 - q.1 = (5 / 2 : ℝ) • EuclideanSpace.single 2 1 := by
      rw [eq_sub_of_add_eq' h]; module
    have := norm_sub_le p.1 q.1
    rw [hd, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, norm_smul, PiLp.norm_single] at this
    norm_num at this
  refine ⟨fun a b h => ?_, fun h => ?_⟩
  · rw [shadow_pair, shadow_pair] at h
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [centre, pt, Sum.elim_inl, Sum.elim_inr, id_eq] at h
    · exact congrArg Sum.inl (Subtype.ext (add_left_cancel h))
    · exact absurd h (far a b)
    · exact absurd h.symm (far b a)
    · exact congrArg Sum.inr (Subtype.ext (add_left_cancel h))
  · have hn : ∀ σ : ℝ, σ ^ 2 = 1 →
        (!₂[√7 / 4, 0, σ * (3 / 4)] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 := by
      intro σ hσ
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      simp [div_pow, mul_pow, hσ, Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]
      norm_num
    have e := @h (.inl ⟨_, hn 1 (by norm_num)⟩) (.inr ⟨_, hn (-1) (by norm_num)⟩) (by
      rw [shadow_pair, shadow_pair]
      ext i; fin_cases i <;> simp [centre, pt]
      norm_num)
    simp at e

/-- The tangent spheres have no generic projection. -/
theorem not_hasGenericProjection_tangent : ¬ (pair (-1)).HasGenericProjection := by
  intro h
  have hne : lowerCap (1 / 2, 0) ≠ upperCap (1 / 2, 0) := by simp [lowerCap, upperCap]
  obtain ⟨l, hl, hla⟩ := exists_normal_pair (-1) (lowerCap (1 / 2, 0))
  obtain ⟨m, hm, hmb⟩ := exists_normal_pair (-1) (upperCap (1 / 2, 0))
  have hd := (h 0).double _ _ hne ((shadow_pair_eq_zero_iff _).2 (.inl rfl))
    ((shadow_pair_eq_zero_iff _).2 (.inr rfl))
  rw [hla, hmb, LinearIndependent.pair_iff] at hd
  have hp : (pt (upperCap (1 / 2, 0))).1 = -(pt (lowerCap (1 / 2, 0))).1 := by
    simp only [lowerCap, upperCap, pt, Sum.elim_inl, Sum.elim_inr, id_eq,
      (chartPoint_stretch 1 (by norm_num)).self_of_nhds,
      (chartPoint_stretch (-1) (by norm_num)).self_of_nhds]
    ext i; fin_cases i <;> simp
  exact hm (hd m l (by rw [hp]; module)).1

/-- No move starts at the tangent spheres. -/
theorem not_isRosemanMove_tangent (T : RosemanMoveType) (K' : SurfaceKnot Two) :
    ¬ IsRosemanMove T (pair (-1)) K' := fun h =>
  not_hasGenericProjection_tangent (hasGenericProjection_left h)

/-- The touching spheres have no event of four sheets. -/
theorem not_hasEvent_tetrahedral :
    ¬ HasEvent (fun s => (pair (-3 / 2)).moved (shear s)) .tetrahedral 0 := by
  intro h
  have h4 := card_over_event h
  have h2 := card_over_event
    (hasEvent_pair (z := -3 / 2) (f := fun s => s) contDiff_id (by norm_num) (by simp))
  rw [h4] at h2
  simp [RosemanMoveType.numSheets] at h2

/-- Touching spheres have their only double point at the origin. -/
theorem shadow_eq_zero_of_double (c d : Two) (hne : c ≠ d)
    (h : (pair (-1)).shadow c = (pair (-1)).shadow d) : (pair (-1)).shadow c = 0 := by
  have top : ∀ p q : ThreeSpheres.S, (-1 : ℝ) • EuclideanSpace.single 2 1 + p.1 =
      EuclideanSpace.single 2 1 + q.1 → (-1 : ℝ) • EuclideanSpace.single 2 1 + p.1 = 0 := by
    intro p q e
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) e
    simp at e2
    have sq : ∀ r : ThreeSpheres.S, r.1 0 * r.1 0 + r.1 1 * r.1 1 + r.1 2 * r.1 2 = 1 := by
      intro r
      have := EuclideanSpace.norm_sq_eq r.1
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at this
      simp at this
      nlinarith
    have hp : p.1 2 = 1 := by
      nlinarith [sq p, sq q, mul_self_nonneg (p.1 0), mul_self_nonneg (p.1 1),
        mul_self_nonneg (q.1 0), mul_self_nonneg (q.1 1), mul_self_nonneg (p.1 2 - 1),
        mul_self_nonneg (q.1 2 + 1)]
    have h0 : p.1 0 = 0 := by nlinarith [sq p, mul_self_nonneg (p.1 0), mul_self_nonneg (p.1 1)]
    have h1 : p.1 1 = 0 := by nlinarith [sq p, mul_self_nonneg (p.1 0), mul_self_nonneg (p.1 1)]
    ext i; fin_cases i <;> simp [hp, h0, h1]
  rw [shadow_pair, shadow_pair] at h
  rw [shadow_pair]
  rcases c with c | c <;> rcases d with d | d <;>
    simp only [centre, pt, Sum.elim_inl, Sum.elim_inr, id_eq] at h ⊢
  · exact absurd (congrArg Sum.inl (Subtype.ext (add_left_cancel h))) hne
  · exact top c d h
  · exact h.trans (top d c h.symm)
  · exact absurd (congrArg Sum.inr (Subtype.ext (add_left_cancel h))) hne

/-- Spheres that stay in contact have no event: the moving sheet must pass. -/
theorem not_hasEvent_stationary : ¬ HasEvent (fun _ => pair (-1)) .doubleBubble 0 := by
  rintro ⟨a, τ, φ, Φ, ha, -, hτ, -, hτ', -, hΦ, hbij, hφ⟩
  obtain ⟨h0, c0, -, e0⟩ := hφ (0 : Fin 2)
  obtain ⟨h1, c1, -, e1⟩ := hφ (1 : Fin 2)
  refine false_of_stationary_contact shadow_eq_zero_of_double ?_ c0.continuousAt c1.continuousAt
    hτ hτ' hΦ hbij.1 e0 e1
  rw [h0, h1]
  intro e
  exact absurd (ha e) (show (0 : Fin 2) ≠ 1 by decide)

end RosemanMoveSanity

end SurfaceKnot

end
