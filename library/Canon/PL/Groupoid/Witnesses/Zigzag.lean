/-
A piecewise-linear homeomorphism of the line with infinitely many pieces.
-/
import Canon.PL.Groupoid.Witnesses.Segment
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The zigzag homeomorphism of the line

The function `x ↦ x + |x - round x| / 2` adds to `x` half its distance to the nearest integer.
It is a homeomorphism of the line whose graph has a corner at every half-integer: on
`[n, n + 1/2]` it is `y ↦ 3/2 * y - n/2` and on `[n + 1/2, n + 1]` it is `y ↦ y/2 + (n + 1)/2`.
On every segment it is affine on the intervals of a finite subdivision, but no finite set of
affine functions gives all its values.
-/

open Set Filter

namespace PL

/-- The zigzag function `x ↦ x + |x - round x| / 2`. -/
noncomputable def zigzagFun (x : ℝ) : ℝ := x + |x - round x| / 2

/-- The distance to the nearest integer is 1-Lipschitz. -/
theorem abs_sub_round_le_add (x y : ℝ) : |x - round x| ≤ |x - y| + |y - round y| :=
  calc |x - round x| ≤ |x - round y| := round_le x (round y)
    _ = |(x - y) + (y - round y)| := by ring_nf
    _ ≤ |x - y| + |y - round y| := abs_add_le _ _

/-- On `[n, n + 1/2]` the nearest integer is at distance `y - n`. -/
theorem abs_sub_round_of_mem_left (n : ℤ) {y : ℝ} (h1 : (n : ℝ) ≤ y) (h2 : y ≤ n + 1 / 2) :
    |y - round y| = y - n := by
  refine le_antisymm ((round_le y n).trans_eq (abs_of_nonneg (by linarith))) ?_
  rcases le_or_gt (round y) n with h | h
  · have : ((round y : ℤ) : ℝ) ≤ n := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (n : ℝ) + 1 ≤ ((round y : ℤ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-- On `[n + 1/2, n + 1]` the nearest integer is at distance `n + 1 - y`. -/
theorem abs_sub_round_of_mem_right (n : ℤ) {y : ℝ} (h1 : (n : ℝ) + 1 / 2 ≤ y) (h2 : y ≤ n + 1) :
    |y - round y| = n + 1 - y := by
  have hle : |y - round y| ≤ n + 1 - y := by
    have h : |y - ((n + 1 : ℤ) : ℝ)| = n + 1 - y := by
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    exact (round_le y (n + 1)).trans_eq h
  refine le_antisymm hle ?_
  rcases le_or_gt (round y) n with h | h
  · have : ((round y : ℤ) : ℝ) ≤ n := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (n : ℝ) + 1 ≤ ((round y : ℤ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-- On `[n, n + 1/2]` the zigzag function is the affine function `y ↦ 3/2 * y - n/2`. -/
theorem zigzagFun_of_mem_left (n : ℤ) {y : ℝ} (h1 : (n : ℝ) ≤ y) (h2 : y ≤ n + 1 / 2) :
    zigzagFun y = 3 / 2 * y - n / 2 := by
  rw [zigzagFun, abs_sub_round_of_mem_left n h1 h2]; ring

/-- On `[n + 1/2, n + 1]` the zigzag function is the affine function `y ↦ 1/2 * y + (n + 1)/2`. -/
theorem zigzagFun_of_mem_right (n : ℤ) {y : ℝ} (h1 : (n : ℝ) + 1 / 2 ≤ y) (h2 : y ≤ n + 1) :
    zigzagFun y = 1 / 2 * y + (n + 1) / 2 := by
  rw [zigzagFun, abs_sub_round_of_mem_right n h1 h2]; ring

/-- The zigzag function is strictly increasing. -/
theorem strictMono_zigzagFun : StrictMono zigzagFun := by
  intro x y hxy
  have h := abs_sub_round_le_add x y
  rw [abs_of_neg (by linarith : x - y < 0)] at h
  unfold zigzagFun
  linarith

/-- The zigzag function is continuous. -/
theorem continuous_zigzagFun : Continuous zigzagFun := by
  have h : LipschitzWith 1 fun x : ℝ => |x - round x| := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    have h1 := abs_sub_round_le_add x y
    have h2 := abs_sub_round_le_add y x
    rw [abs_sub_comm y x] at h2
    constructor <;> linarith
  unfold zigzagFun
  exact continuous_id.add (h.continuous.div_const 2)

/-- The zigzag function takes every real value. -/
theorem surjective_zigzagFun : Function.Surjective zigzagFun := by
  refine continuous_zigzagFun.surjective ?_ ?_
  · refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    have := abs_nonneg (x - round x)
    simp only [id, zigzagFun]
    linarith
  · refine tendsto_atBot_mono (fun x => ?_) (tendsto_atBot_add_const_right atBot (1 / 4) tendsto_id)
    have := abs_sub_round x
    simp only [id, zigzagFun]
    linarith

/-- The zigzag homeomorphism of the line. -/
noncomputable def zigzag : ℝ ≃ₜ ℝ :=
  (strictMono_zigzagFun.orderIsoOfSurjective zigzagFun surjective_zigzagFun).toHomeomorph

/-- The zigzag homeomorphism sends `x` to `x + |x - round x| / 2`. -/
@[simp]
theorem zigzag_apply (x : ℝ) : zigzag x = x + |x - round x| / 2 := rfl

/-- On every segment, the zigzag is affine on the intervals cut out by the half-integers. -/
theorem exists_subdivision_zigzag (a b : ℝ) :
    ∃ T : Finset ℝ, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → (∀ t ∈ T, t ∉ Ioo u v) →
      ∃ α : ℝ →ᵃ[ℝ] ℝ, ∀ y ∈ Icc u v, zigzag y = α y := by
  classical
  refine ⟨(Finset.Icc ⌊2 * a⌋ ⌈2 * b⌉).image fun k : ℤ => (k : ℝ) / 2, fun u v hau huv hvb hT => ?_⟩
  set k : ℤ := ⌊2 * u⌋ with hk
  have hku : (k : ℝ) ≤ 2 * u := Int.floor_le _
  have huk : 2 * u < k + 1 := Int.lt_floor_add_one _
  have hv : v ≤ ((k : ℝ) + 1) / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    refine hT (((k + 1 : ℤ) : ℝ) / 2) (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)) ?_
    · exact (Int.floor_le_floor (show 2 * a ≤ 2 * u by linarith)).trans (by omega)
    · have h1 : ((k + 1 : ℤ) : ℝ) ≤ ⌈2 * b⌉ := by
        have := Int.le_ceil (2 * b)
        push_cast
        linarith
      exact_mod_cast h1
    · push_cast
      exact ⟨by linarith, hcon⟩
  have aff : ∀ c d : ℝ, ∃ α : ℝ →ᵃ[ℝ] ℝ, ∀ y : ℝ, α y = c * y + d := fun c d =>
    ⟨(c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ ℝ d, fun y => by simp⟩
  rcases Int.even_or_odd' k with ⟨n, hn | hn⟩
  · obtain ⟨α, hα⟩ := aff (3 / 2) (-(n : ℝ) / 2)
    refine ⟨α, fun y hy => ?_⟩
    have hkn : (k : ℝ) = 2 * n := by exact_mod_cast hn
    change zigzagFun y = α y
    rw [hα, zigzagFun_of_mem_left n (by linarith [hy.1]) (by linarith [hy.2])]
    ring
  · obtain ⟨α, hα⟩ := aff (1 / 2) (((n : ℝ) + 1) / 2)
    refine ⟨α, fun y hy => ?_⟩
    have hkn : (k : ℝ) = 2 * n + 1 := by exact_mod_cast hn
    change zigzagFun y = α y
    rw [hα, zigzagFun_of_mem_right n (by linarith [hy.1]) (by linarith [hy.2])]

/-- No finite set of affine functions gives all the values of the zigzag: the pieces
`y ↦ 3/2 * y - n/2` on `[n, n + 1/2]` are pairwise different. -/
theorem not_exists_finset_affine_zigzag :
    ¬ ∃ A : Finset (ℝ →ᵃ[ℝ] ℝ), ∀ x : ℝ, ∃ α ∈ A, zigzag x = α x := by
  classical
  rintro ⟨A, hA⟩
  have aff : ∀ n : ℕ, ∃ α : ℝ →ᵃ[ℝ] ℝ, ∀ y : ℝ, α y = 3 / 2 * y - n / 2 := fun n =>
    ⟨((3 / 2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ ℝ (-(n : ℝ) / 2),
      fun y => by simp; ring⟩
  choose α hα using aff
  have hmem : ∀ n : ℕ, α n ∈ A := by
    intro n
    have hfin : (⋃ β ∈ (A : Set (ℝ →ᵃ[ℝ] ℝ)) \ {α n}, {y : ℝ | β y = α n y}).Finite := by
      refine Set.Finite.biUnion (A.finite_toSet.subset sdiff_subset) fun β hβ => ?_
      refine Set.Subsingleton.finite fun s hs t ht => ?_
      by_contra hst
      exact hβ.2 (affine_eq_of_eq_at_two hst hs ht)
    obtain ⟨y, hy, hyn⟩ := ((Icc_infinite (show (n : ℝ) < n + 1 / 2 by linarith)).sdiff
      hfin).nonempty
    obtain ⟨β, hβ, hβy⟩ := hA y
    by_contra hn
    refine hyn (mem_biUnion (show β ∈ (A : Set (ℝ →ᵃ[ℝ] ℝ)) \ {α n} from
      ⟨hβ, fun h => hn (h ▸ hβ)⟩) ?_)
    have hz : zigzagFun y = 3 / 2 * y - ((n : ℤ) : ℝ) / 2 :=
      zigzagFun_of_mem_left (n : ℤ) (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)
    change β y = α n y
    rw [hα, ← hβy]
    change zigzagFun y = _
    rw [hz, Int.cast_natCast]
  have hinj : Function.Injective α := by
    intro m n hmn
    have h := congrArg (fun β : ℝ →ᵃ[ℝ] ℝ => β 0) hmn
    simp only [hα] at h
    have : (m : ℝ) = n := by linarith
    exact_mod_cast this
  exact Set.infinite_of_injective_forall_mem hinj hmem A.finite_toSet

end PL
