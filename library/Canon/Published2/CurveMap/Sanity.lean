/-
Tests for `Canon.Published2.CurveMap`.
-/
import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.Links2.CurveMap.Crossing
import Canon.Published2.CurveMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases

/-!
# Tests for combinatorial maps of two families of circles

* The horizontal and vertical circles of a grid on the torus, whose regions are squares, and two
  circles on the sphere that cross twice, whose regions are bigons.
* There are four darts at each vertex and half as many vertices as edges; going straight on at a
  vertex stays in the family.
* A function on the corners is constant on the regions exactly when it comes from a function on the
  faces; a crossing is balanced when the boundary of the 2-chain runs straight through it.  A bigon
  is balanced at no crossing.
-/

namespace Published2.CurveMapSanity

open CombinatorialMapB CurveMap

/-! ### General properties -/

section General

variable {D V E F : Type*} [Finite D] (M : CurveMap D V E F)

/-- Going straight on at a vertex stays in the same family of circles. -/
theorem edge_rot_rot_mem_iff (d : D) : M.edge (M.rot (M.rot d)) ∈ M.first ↔ M.edge d ∈ M.first := by
  rw [M.edge_rot_mem_iff, M.edge_rot_mem_iff, not_not]

/-- The four darts at a vertex. -/
theorem vert_eq_iff (d d' : D) : M.vert d' = M.vert d ↔
    d' = d ∨ d' = M.rot d ∨ d' = M.rot (M.rot d) ∨ d' = M.rot (M.rot (M.rot d)) :=
  vert_eq_iff_four M d d'

/-- No turn of less than a full circle fixes a dart. -/
theorem rot_ne (d : D) : M.rot d ≠ d := fun h => by
  have := M.edge_rot_mem_iff d
  rw [h] at this
  exact (iff_not_self this).elim

/-- There are exactly four darts at each vertex. -/
theorem card_vert (v : V) : Nat.card {d // M.vert d = v} = 4 := by
  obtain ⟨d, rfl⟩ := M.vert_surjective v
  rw [card_darts_at_vert]
  have h₄ : Function.minimalPeriod M.rot d ∣ 2 ^ 2 :=
    Function.IsPeriodicPt.minimalPeriod_dvd (M.rot_four d)
  have h₂ : ¬ Function.minimalPeriod M.rot d ∣ 2 := fun h =>
    M.rot_two_ne d ((Function.isPeriodicPt_minimalPeriod M.rot d).trans_dvd h)
  obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h₄
  rw [h] at h₂ ⊢
  interval_cases k <;> simp_all

/-- If all fibres of a map have `n` elements, its source has `n` times as many elements as its
target. -/
theorem card_eq_mul {A B : Type*} {f : A → B} {n : ℕ} [NeZero n]
    (h : ∀ b, Nat.card {a // f a = b} = n) : Nat.card A = Nat.card B * n := by
  have : ∀ b, Finite {a // f a = b} := fun b => Nat.finite_of_card_ne_zero (h b ▸ NeZero.ne n)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),
    Nat.card_congr (Equiv.sigmaCongrRight fun b => Finite.equivFinOfCardEq (h b)),
    Nat.card_congr (Equiv.sigmaEquivProd B (Fin n)), Nat.card_prod, Nat.card_fin]

include M in
/-- There are twice as many edges as vertices. -/
theorem card_edge : Nat.card E = 2 * Nat.card V := by
  have h₁ := card_eq_mul (card_vert M)
  have h₂ := card_eq_mul (card_darts_of_edge M.toCombinatorialMapB)
  omega

/-- A function on the corners is constant on the regions when it comes from the faces. -/
theorem isRegionConstant_iff (f : D → ℤ) :
    M.IsRegionConstant f ↔ ∃ n : F → ℤ, ∀ d, f d = n (M.face d) := by
  constructor
  · intro h
    refine ⟨fun p => f (M.face_surjective p).choose, fun d => h _ _ ?_⟩
    exact (M.face_surjective _).choose_spec.symm
  · rintro ⟨n, hn⟩ d d' h
    rw [hn, hn, h]

/-- Along the circle of the first family the boundary of the 2-chain has one coefficient before a
crossing and one after it, and it ends there as often as their difference says. -/
theorem firstBoundary_eq (f : D → ℤ) {d : D} (hd : M.edge d ∈ M.first) :
    M.firstBoundary f (M.vert d) =
      (f (M.rot d) - f (M.rot (M.rot d))) - (f d - f (M.rot.symm d)) := by
  rw [firstBoundary_vert M f hd, rot_symm_apply]
  ring

/-- The boundary of a chain has degree zero: its coefficients at the crossings add up to zero. -/
theorem sum_firstBoundary [Fintype V] {f : D → ℤ} (hf : M.IsRegionConstant f) :
    ∑ v, M.firstBoundary f v = 0 := by
  classical
  have := Fintype.ofFinite D
  have h1 (v : V) : M.firstBoundary f v =
      ∑ d with M.vert d = v, if M.edge d ∈ M.first then f (M.rot.symm d) - f d else 0 := by
    rw [firstBoundary, finsum_eq_sum_of_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [finsum_eq_if, ite_and]
    simp
  -- the two ends of an edge cancel each other
  refine (Finset.sum_congr rfl fun v _ => h1 v).trans ((Finset.sum_fiberwise _ M.vert _).trans ?_)
  refine Finset.sum_involution (fun d _ => M.flip d) (fun d _ => ?_) (fun d _ _ => M.flip_ne d)
    (fun d _ => Finset.mem_univ _) fun d _ => M.flip_flip d
  have h2 (d : D) : f (M.rot.symm (M.flip d)) = f d :=
    (hf _ _ ((M.face_eq_iff _ _).2 ⟨1, by simp⟩)).symm
  have h3 : M.edge (M.flip d) = M.edge d := (M.edge_eq_iff _ _).2 (.inr (M.flip_flip d).symm)
  have h4 := h2 (M.flip d)
  rw [M.flip_flip] at h4
  rw [h3, h2, h4]
  split_ifs <;> ring

/-- A crossing is balanced when the boundary of the 2-chain runs straight through it: along the line
through `d` the difference of the coefficients to the left and to the right is the same before and
after the crossing. -/
theorem isBalancedAt_iff (f : D → ℤ) (d : D) : M.IsBalancedAt f (M.vert d) ↔
    f d - f (M.rot.symm d) = f (M.rot d) - f (M.rot (M.rot d)) := by
  rw [isBalancedAt_vert, rot_symm_apply]
  omega

end General

/-! ### A grid on the torus -/

/-- The horizontal and vertical circles of a grid on the torus. -/
def grid (L : ℕ) [NeZero L] : CurveMap (ZMod L × ZMod L × Fin 4) (ZMod L × ZMod L)
    (ZMod L × ZMod L × Fin 2) (ZMod L × ZMod L) where
  __ := squareTorus L
  first := {e | e.2.2 = 0}
  rot_four := by
    rintro ⟨x, y, k⟩
    change (x, y, k + 1 + 1 + 1 + 1) = (x, y, k)
    fin_cases k <;> rfl
  rot_two_ne := by
    rintro ⟨x, y, k⟩
    change (x, y, k + 1 + 1) ≠ (x, y, k)
    fin_cases k <;> simp
  edge_rot_mem_iff := by
    rintro ⟨x, y, k⟩
    change (squareTorusEdge L (x, y, k + 1)).2.2 = 0 ↔ ¬ (squareTorusEdge L (x, y, k)).2.2 = 0
    fin_cases k <;> simp [squareTorusEdge]

/-- All regions of the grid are squares. -/
theorem isSquareAt_grid (L : ℕ) [NeZero L] (d : ZMod L × ZMod L × Fin 4) :
    (grid L).IsSquareAt d := by
  let g : Fin 4 → {d' // (grid L).face d' = (grid L).face d} := fun j =>
    ⟨squareTorusCorner L (squareTorusFace L d) j, squareTorusFace_corner L _ j⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => ?_, fun ⟨d', h⟩ => ⟨d'.2.2, Subtype.ext ?_⟩⟩
    · rw [← squareTorusCorner_snd_snd L (squareTorusFace L d) i,
        ← squareTorusCorner_snd_snd L (squareTorusFace L d) j]
      exact congrArg (fun d => d.1.2.2) h
    · change squareTorusCorner L (squareTorusFace L d) d'.2.2 = d'
      rw [← show squareTorusFace L d' = squareTorusFace L d from h, squareTorusCorner_face]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm.trans (Nat.card_fin 4)

/-! ### Two circles on the sphere -/

/-- The turn by a right angle at the two crossings. -/
def quarterTurn : Equiv.Perm (Fin 2 × Fin 4) := Equiv.prodCongrRight fun _ => Equiv.addRight 1

/-- The other ends of the four arcs between the two crossings of the real line and the unit circle
in the sphere `ℂ ∪ {∞}`: the directions `0, 1, 2, 3` are east, north, west and south. -/
def otherEnd : Equiv.Perm (Fin 2 × Fin 4) :=
  Function.Involutive.toPerm (fun d => (d.1 + 1, ![2, 1, 0, 3] d.2)) (by
    unfold Function.Involutive
    decide)

/-- The real line and the unit circle in the sphere: two circles that cross twice. -/
def twoCircles : CurveMap (Fin 2 × Fin 4) (Fin 2) (Fin 4) (Fin 4) where
  __ := ofTables quarterTurn otherEnd Prod.fst (fun d => if d.1 = 0 then d.2 else ![2, 1, 0, 3] d.2)
    (fun d => if d.1 = 0 then d.2 else ![1, 0, 3, 2] d.2) 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  first := {0, 2}
  rot_four := by decide
  rot_two_ne := by decide
  edge_rot_mem_iff := by decide

/-- The face to the left of a dart of the two circles: `0` and `3` are the upper and the lower half
of the outside of the unit circle, `1` and `2` those of the inside. -/
theorem face_twoCircles (d : Fin 2 × Fin 4) :
    twoCircles.face d = if d.1 = 0 then d.2 else ![1, 0, 3, 2] d.2 :=
  rfl

/-- The four regions of the two circles are bigons. -/
theorem card_face_twoCircles (d : Fin 2 × Fin 4) :
    Nat.card {d' // twoCircles.face d' = twoCircles.face d} = 2 := by
  simp only [face_twoCircles, Nat.card_eq_fintype_card]
  revert d
  decide

/-- So none of them is a square. -/
theorem not_isSquareAt_twoCircles (d : Fin 2 × Fin 4) : ¬ twoCircles.IsSquareAt d := by
  rw [IsSquareAt, card_face_twoCircles]
  decide

/-- The upper half disc as a 2-chain: a bigon with corners `1` and `-1`. -/
def halfDisc (d : Fin 2 × Fin 4) : ℤ := if twoCircles.face d = 1 then 1 else 0

/-- The unit disc as a 2-chain. -/
def disc (d : Fin 2 × Fin 4) : ℤ := if twoCircles.face d = 1 ∨ twoCircles.face d = 2 then 1 else 0

/-- The half disc is a 2-chain.  The part of its boundary on the real line runs from `-1` to `1`. -/
theorem halfDisc_corners : twoCircles.IsRegionConstant halfDisc ∧
    twoCircles.firstBoundary halfDisc 0 = 1 ∧ twoCircles.firstBoundary halfDisc 1 = -1 := by
  refine ⟨fun d d' h => by rw [halfDisc, h, halfDisc], ?_, ?_⟩
  · refine (firstBoundary_vert twoCircles halfDisc (d := (0, 0)) (.inl rfl)).trans ?_
    decide
  · refine (firstBoundary_vert twoCircles halfDisc (d := (1, 0)) (.inr rfl)).trans ?_
    decide

/-- So it is balanced at no crossing. -/
theorem not_isBalancedAt_halfDisc (v : Fin 2) : ¬ twoCircles.IsBalancedAt halfDisc v := by
  fin_cases v
  · exact fun h => one_ne_zero (halfDisc_corners.2.1.symm.trans h)
  · exact fun h => neg_ne_zero.2 one_ne_zero (halfDisc_corners.2.2.symm.trans h)

/-- The disc is a 2-chain without corners. -/
theorem disc_corners :
    twoCircles.IsRegionConstant disc ∧ ∀ v, twoCircles.IsBalancedAt disc v := by
  refine ⟨fun d d' h => by rw [disc, h, disc], fun v => ?_⟩
  have key : ∀ d, disc d + disc (twoCircles.rot (twoCircles.rot d)) =
      disc (twoCircles.rot d) + disc (twoCircles.rot (twoCircles.rot (twoCircles.rot d))) := by
    unfold disc
    decide
  exact (isBalancedAt_vert twoCircles disc (v, 0)).2 (key _)

/-- A single corner of the half disc is no 2-chain. -/
theorem not_isRegionConstant_corner :
    ¬ twoCircles.IsRegionConstant fun d => if d = (0, 1) then 1 else 0 := fun h => by
  have := h (0, 1) (1, 0) rfl
  revert this
  decide

end Published2.CurveMapSanity
