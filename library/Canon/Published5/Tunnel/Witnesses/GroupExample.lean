import Canon.Published5.Tunnel
import Canon.Subfactor.Witnesses.EvenPermutations
import Canon.Subfactor.Witnesses.SubgroupIndex

/-!
# Downward Jones projections for subgroups of index two

Let `Λ` be a subgroup of index two of a group `G`, with `L(Λ) ⊆ L(G)` factors of type II₁, and let
`g` be an involution of `G` outside `Λ`. The left translation `λ(g)` is a self-adjoint unitary of
`L(G)` whose expectation onto `L(Λ)` is `0`, so `(1 + λ(g)) / 2` is a projection with expectation
`1 / 2`.
-/

namespace Published5

open GroupVonNeumann VonNeumannAlgebra Subfactor

variable {G : Type*} [Group G]

/-- For an involution `g` outside a subgroup `Λ` of index two, `(1 + λ(g)) / 2` is a downward Jones
projection of `L(Λ) ⊆ L(G)`. -/
theorem isDownwardJonesProjection_leftRegular (Λ : Subgroup G) (hΛ : Λ.index = 2)
    (hN : (groupVN Λ).IsIIOneFactor) (hM : (groupVN (⊤ : Subgroup G)).IsIIOneFactor) {g : G}
    (hg : g ∉ Λ) (hgg : g * g = 1) :
    IsDownwardJonesProjection (groupVN Λ) (groupVN (⊤ : Subgroup G))
      ((2 : ℂ)⁻¹ • (1 + leftRegular G g)) := by
  have : Λ.FiniteIndex := ⟨by rw [hΛ]; exact two_ne_zero⟩
  have hidx := jonesIndex_groupVN_eq_index Λ
  rw [hΛ] at hidx
  have hle : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hgM : leftRegular G g ∈ groupVN (⊤ : Subgroup G) :=
    leftRegular_mem_groupVN (Subgroup.mem_top g)
  have hu : leftRegular G g * leftRegular G g = 1 := by
    rw [← leftRegular_mul, hgg, leftRegular_one]
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hE := hτ.isExpectation_traceExpectation hle
  refine ⟨hN, hM, hle, by rw [hidx]; exact ENNReal.natCast_ne_top 2, ?_, ⟨?_, ?_⟩, _, _,
    hE.isConditionalExpectation hτ fun x hx => hτ.traceExpectation_trace hle hx, ?_⟩
  · exact (groupVN (⊤ : Subgroup G)).smul_mem _ (add_mem (one_mem _) hgM)
  · show (2 : ℂ)⁻¹ • (1 + leftRegular G g) * (2 : ℂ)⁻¹ • (1 + leftRegular G g) = _
    rw [smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, hu, add_comm (leftRegular G g) 1,
      ← two_smul ℂ, smul_smul]
    norm_num
  · show star ((2 : ℂ)⁻¹ • (1 + leftRegular G g)) = _
    rw [star_smul, star_add, star_one, star_leftRegular, inv_eq_of_mul_eq_one_left hgg]
    norm_num
  · rw [hE.map_smul _ (add_mem (one_mem _) hgM), hE.map_add (one_mem _) hgM,
      hE.map_one, traceExpectation_leftRegular_of_notMem Λ hg, add_zero, hidx]
    norm_num

/-- The even finitary permutations have index two. -/
theorem index_evenFinitaryPerm : evenFinitaryPerm.index = 2 := by
  refine Subgroup.index_eq_two_iff.2 ⟨⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩, fun b => ?_⟩
  have h1 := finitarySign_swap (a := 0) (b := 1) zero_ne_one
  rw [mem_evenFinitaryPerm_iff, mem_evenFinitaryPerm_iff, map_mul, h1]
  rcases Int.units_eq_one_or (finitarySign b) with h | h <;> rw [h] <;> decide

/-- **An example.** For the even finitary permutations of `ℕ` in all finitary permutations and the
transposition `g` of `0` and `1`, the projection `(1 + λ(g)) / 2` is a downward Jones projection. -/
theorem isDownwardJonesProjection_swap :
    IsDownwardJonesProjection (groupVN evenFinitaryPerm) (groupVN (⊤ : Subgroup ↥finitaryPerm))
      ((2 : ℂ)⁻¹ • (1 + leftRegular _ ⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩)) :=
  isDownwardJonesProjection_leftRegular _ index_evenFinitaryPerm
    (fixedVN_eq_groupVN evenFinitaryPerm ▸ isIIOneFactor_fixedVN_evenFinitaryPerm)
    isIIOneFactor_groupVN_top_finitaryPerm (swap_notMem_evenFinitaryPerm zero_ne_one)
    (Subtype.ext (Equiv.swap_mul_self 0 1))

end Published5
