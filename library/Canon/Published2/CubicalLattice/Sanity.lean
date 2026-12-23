import Canon.Published2.CubicalLattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the cubical lattice and its dual

The boundary of a boundary vanishes, and on a square the coboundary of a cochain is the sum of its
values around the square. The dual cell of a cube has the same centre. In dimension three the
boundary of the dual cell of a vertical edge runs counterclockwise around it. In all dimensions the
boundary of the dual of a chain is the dual of its coboundary, up to a sign.
-/

namespace Published2.CubicalLatticeTests

open CubicalLattice Finsupp

variable {d : ℕ} (R : Type*) [CommRing R]

/-- The boundary of one cube. -/
theorem boundary_single (Q : (Fin d → ℤ) × Finset (Fin d)) (r : R) :
    boundary R (single Q r) = r • ∑ i ∈ Q.2, (-1 : R) ^ (Q.2.filter (· < i)).card •
      (single (Q.1 + Pi.single i 1, Q.2.erase i) 1 - single (Q.1, Q.2.erase i) 1) :=
  linearCombination_single R r Q

/-- The boundary of an edge is its upper end minus its lower end. -/
theorem boundary_edge (p : Fin d → ℤ) (i : Fin d) :
    boundary R (single (p, {i}) 1) = single (p + Pi.single i 1, ∅) 1 - single (p, ∅) 1 := by
  rw [boundary_single]
  simp [Finset.filter_singleton]

private theorem sign_swap (S : Finset (Fin d)) {i j : Fin d} (hi : i ∈ S) (hij : i < j) :
    (-1 : R) ^ (S.filter (· < i)).card * (-1) ^ ((S.erase i).filter (· < j)).card =
      -((-1) ^ (S.filter (· < j)).card * (-1) ^ ((S.erase j).filter (· < i)).card) := by
  have h₁ : (S.erase j).filter (· < i) = S.filter (· < i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(h.2.trans hij).ne, h.1⟩, h.2⟩⟩
  have h₂ : (S.filter (· < j)).card = ((S.erase i).filter (· < j)).card + 1 := by
    rw [Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hi, hij⟩)]
  rw [h₁, h₂, pow_succ]
  ring

/-- The boundary of a boundary vanishes. -/
theorem boundary_boundary (x : (Fin d → ℤ) × Finset (Fin d) →₀ R) :
    boundary R (boundary R x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single Q r =>
    obtain ⟨p, S⟩ := Q
    rw [boundary_single, map_smul, map_sum]
    let F (v : Fin d → ℤ) (T : Finset (Fin d)) : (Fin d → ℤ) × Finset (Fin d) →₀ R :=
      single (p + v, T) 1
    have key : ∑ i ∈ S, boundary R ((-1 : R) ^ (S.filter (· < i)).card •
          (single (p + Pi.single i 1, S.erase i) 1 - single (p, S.erase i) 1)) =
        ∑ x ∈ S.sigma fun i => S.erase i,
          ((-1 : R) ^ (S.filter (· < x.1)).card * (-1) ^ ((S.erase x.1).filter (· < x.2)).card) •
            (F (Pi.single x.1 1 + Pi.single x.2 1) ((S.erase x.1).erase x.2) +
              F 0 ((S.erase x.1).erase x.2) -
              (F (Pi.single x.1 1) ((S.erase x.1).erase x.2) +
                F (Pi.single x.2 1) ((S.erase x.1).erase x.2))) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_sub, boundary_single, boundary_single, one_smul, one_smul,
        ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F, add_zero]
      rw [← smul_sub, smul_smul, add_assoc]
      congr 1
      abel
    rw [key, smul_eq_zero_of_right r]
    refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x hx => ?_) (fun x hx _ e => ?_)
      (fun x hx => ?_) (fun _ _ => rfl)
    · obtain ⟨i, j⟩ := x
      simp only [Finset.mem_sigma, Finset.mem_erase] at hx
      have hs : (-1 : R) ^ (S.filter (· < i)).card * (-1) ^ ((S.erase i).filter (· < j)).card =
          -((-1) ^ (S.filter (· < j)).card * (-1) ^ ((S.erase j).filter (· < i)).card) := by
        rcases lt_or_gt_of_ne hx.2.1 with h | h
        · rw [sign_swap R S hx.2.2 h, neg_neg]
        · exact sign_swap R S hx.1 h
      have hv : (Pi.single j 1 + Pi.single i 1 : Fin d → ℤ) = Pi.single i 1 + Pi.single j 1 :=
        add_comm _ _
      dsimp only
      rw [hs, Finset.erase_right_comm (a := j), hv, add_comm (F (Pi.single j 1) _), neg_smul,
        neg_add_cancel]
    · simp only [Finset.mem_sigma, Finset.mem_erase] at hx
      exact hx.2.1 (congrArg Sigma.fst e)
    · simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
      exact ⟨hx.2.2, hx.2.1.symm, hx.1⟩

/-- The coboundary of a cochain on edges, at the square with lowest vertex `p` and the directions
`i < j`, is the sum of its values at the four edges in the order in which one runs around the
square. -/
theorem coboundary_square {A : Type*} [AddCommGroup A] (f : (Fin d → ℤ) × Finset (Fin d) → A)
    (p : Fin d → ℤ) {i j : Fin d} (h : i < j) : coboundary f (p, {i, j}) =
      f (p, {i}) + f (p + Pi.single i 1, {j}) - f (p + Pi.single j 1, {i}) - f (p, {j}) := by
  have h₁ : ({i, j} : Finset (Fin d)).filter (· < i) = ∅ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h'⟩
      · exact absurd h' (lt_irrefl _)
      · exact absurd h' h.asymm
    · simp
  have h₂ : ({i, j} : Finset (Fin d)).filter (· < j) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h'⟩
      · rfl
      · exact absurd h' (lt_irrefl _)
    · rintro rfl; exact ⟨Or.inl rfl, h⟩
  have h₃ : ({i, j} : Finset (Fin d)).erase i = {j} := by
    rw [Finset.erase_insert (by simpa using h.ne)]
  have h₄ : ({i, j} : Finset (Fin d)).erase j = {i} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using h.ne')]
  rw [coboundary, Finset.sum_pair h.ne, h₁, h₂, h₃, h₄]
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul]
  abel

/-- The value of a cochain at the boundary of a chain is that of its coboundary at the chain. -/
theorem linearCombination_boundary {A : Type*} [AddCommGroup A]
    (f : (Fin d → ℤ) × Finset (Fin d) → A) (x : (Fin d → ℤ) × Finset (Fin d) →₀ ℤ) :
    linearCombination ℤ f (boundary ℤ x) = linearCombination ℤ (coboundary f) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single Q r =>
    rw [boundary_single, map_smul, map_sum, linearCombination_single, coboundary]
    simp [map_smul, map_sub]

/-- The centre of a cube. -/
noncomputable def centre (Q : (Fin d → ℤ) × Finset (Fin d)) (i : Fin d) : ℚ :=
  Q.1 i + if i ∈ Q.2 then 1 / 2 else 0

/-- The dual of a cube is one cube of the dual lattice, with sign. It has the same centre, as the
dual lattice is moved by `1/2` in each coordinate, and it extends in the remaining directions. -/
theorem dual_single (Q : (Fin d → ℤ) × Finset (Fin d)) : ∃ P ε, dual R (single Q 1) = single P ε ∧
    (ε = 1 ∨ ε = -1) ∧ P.2 = Q.2ᶜ ∧ ∀ i, centre P i + 1 / 2 = centre Q i := by
  refine ⟨_, _, (linearCombination_single R 1 Q).trans (one_smul R _), neg_one_pow_eq_or R _, rfl,
    fun i => ?_⟩
  by_cases h : i ∈ Q.2 <;> simp [centre, h]
  ring

/-- The number of pairs of a direction `a` of a cube and a direction `b` of its dual cell with
`b < a`, when the cube gets one more direction. -/
private theorem card_insert (S : Finset (Fin d)) {i : Fin d} (hi : i ∉ S) :
    ((insert i S ×ˢ (insert i S)ᶜ).filter fun x => x.2 < x.1).card + (S.filter (i < ·)).card =
      ((S ×ˢ Sᶜ).filter fun x => x.2 < x.1).card + (Sᶜ.filter (· < i)).card := by
  have h (T U : Finset (Fin d)) : ((T ×ˢ U).filter fun x => x.2 < x.1).card =
      ∑ a ∈ T, (U.filter (· < a)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  rw [h, h, Finset.sum_insert hi, Finset.compl_insert, Finset.card_filter (i < ·) S, add_assoc,
    ← Finset.sum_add_distrib, Finset.filter_erase, Finset.erase_eq_of_notMem (by simp), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.filter_erase]
  split_ifs with hia
  · exact Finset.card_erase_add_one (by simp [hi, hia])
  · rw [Finset.erase_eq_of_notMem (by simp [hia]), add_zero]

/-- The sign of the orientation of the dual cell of a cube with the directions `S`. -/
private abbrev sgn (S : Finset (Fin d)) : R :=
  (-1) ^ ((S ×ˢ Sᶜ).filter fun x => x.2 < x.1).card

private theorem sgn_insert (S : Finset (Fin d)) {i : Fin d} (hi : i ∉ S) :
    sgn R S * (-1) ^ (Sᶜ.filter (· < i)).card =
      -((-1) ^ (insert i S).card * sgn R (insert i S) *
        (-1) ^ ((insert i S).filter (· < i)).card) := by
  have h₁ : ((insert i S).filter (· < i)).card + (S.filter (i < ·)).card = S.card := by
    rw [Finset.filter_insert, if_neg (lt_irrefl i), ← Finset.card_union_of_disjoint]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
      rcases lt_trichotomy k i with h' | rfl | h'
      · exact Or.inl ⟨h, h'⟩
      · exact absurd h hi
      · exact Or.inr ⟨h, h'⟩
    · exact Finset.disjoint_filter.2 fun k _ h => h.asymm
  have h₂ := card_insert S hi
  rw [← pow_add, ← h₂, Finset.card_insert_of_notMem hi, ← h₁, pow_add, pow_add, pow_add]
  have h₃ : (-1 : R) ^ ((insert i S).filter (· < i)).card *
      (-1) ^ ((insert i S).filter (· < i)).card = 1 := by rw [← mul_pow]; simp
  linear_combination (-(sgn R (insert i S)) * (-1) ^ (S.filter (i < ·)).card) * h₃

/-- The coboundary on finite chains: the cubes that have the given one as a face, with signs. -/
private noncomputable def cofaces :
    ((Fin d → ℤ) × Finset (Fin d) →₀ R) →ₗ[R] ((Fin d → ℤ) × Finset (Fin d) →₀ R) :=
  linearCombination R fun Q => ∑ i ∈ Q.2ᶜ, (-1 : R) ^ ((insert i Q.2).filter (· < i)).card •
    (single (Q.1 - Pi.single i 1, insert i Q.2) 1 - single (Q.1, insert i Q.2) 1)

private theorem coe_cofaces (x : (Fin d → ℤ) × Finset (Fin d) →₀ R) :
    ⇑(cofaces R x) = coboundary ⇑x := by
  induction x using Finsupp.induction_linear with
  | zero => ext; simp [coboundary]
  | add x y hx hy =>
    rw [map_add, coe_add, hx, hy]
    ext P
    simp only [Pi.add_apply, coboundary, coe_add, ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_congr rfl fun i _ => by abel_nf
  | single Q r =>
    ext P
    obtain ⟨p, S⟩ := Q
    obtain ⟨q, T⟩ := P
    rw [cofaces, linearCombination_single, coboundary, ← Finset.sum_ite_mem_eq T,
      ← Finset.sum_ite_mem_eq Sᶜ, Finset.smul_sum, finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∉ S ∧ T = insert i S
    · obtain ⟨hi, rfl⟩ := h
      have h₁ : (p - Pi.single i 1 = q) = (p = q + Pi.single i 1) := propext sub_eq_iff_eq_add
      rw [if_pos (Finset.mem_compl.2 hi), if_pos (Finset.mem_insert_self i S)]
      simp only [Finset.erase_insert hi, smul_apply, sub_apply, single_apply, Prod.mk.injEq,
        and_true, smul_eq_mul, zsmul_eq_mul, h₁]
      push_cast
      split_ifs <;> ring
    · have h₁ : i ∈ Sᶜ → insert i S ≠ T := fun hi e => h ⟨Finset.mem_compl.1 hi, e.symm⟩
      have h₂ : i ∈ T → S ≠ T.erase i := fun hi e =>
        h ⟨e ▸ Finset.notMem_erase i T, by rw [e, Finset.insert_erase hi]⟩
      trans 0
      · split_ifs with hi
        · simp [h₁ hi]
        · simp
      · split_ifs with hi
        · simp [h₂ hi]
        · rfl

/-- The boundary of the dual of a `k`-chain is the dual of its coboundary, up to the sign
`(-1) ^ (k + 1)`: this is Poincaré duality for chains and cochains. -/
theorem dualBoundary_eq {k : ℕ} {x y : (Fin d → ℤ) × Finset (Fin d) →₀ R}
    (hx : ∀ Q ∈ x.support, Q.2.card = k) (hy : ⇑y = coboundary ⇑x) :
    dualBoundary R x = (-1 : R) ^ (k + 1) • dual R y := by
  obtain rfl : y = cofaces R x := DFunLike.coe_injective (hy.trans (coe_cofaces R x).symm)
  conv_lhs => rw [← x.sum_single]
  conv_rhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  obtain ⟨p, S⟩ := Q
  obtain rfl : S.card = k := hx _ hQ
  rw [dualBoundary, LinearMap.comp_apply, dual, linearCombination_single, map_smul, boundary_single,
    cofaces, linearCombination_single, map_smul, map_sum, smul_comm _ (x (p, S))]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_compl] at hi
  rw [map_smul, map_sub, linearCombination_single, linearCombination_single, one_smul, one_smul]
  have h₁ : (fun j => if j ∈ insert i S then (p - Pi.single i 1 : Fin d → ℤ) j else
      (p - Pi.single i 1 : Fin d → ℤ) j - 1) = fun j => if j ∈ S then p j else p j - 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  have h₂ : (fun j => if j ∈ insert i S then p j else p j - 1) =
      (fun j => if j ∈ S then p j else p j - 1) + Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  dsimp only at hi ⊢
  rw [h₁, h₂, Finset.compl_insert, ← smul_single_one _ (_ ^ _), ← smul_single_one _ (_ ^ _),
    ← smul_sub, smul_smul, smul_smul, smul_smul, ← Finset.compl_insert, ← neg_sub (single _ _),
    smul_neg, ← neg_smul]
  congr 1
  refine neg_eq_iff_eq_neg.2 ((sgn_insert R S hi).trans ?_)
  rw [Finset.card_insert_of_notMem hi]
  ring

/-- In `ℝ^3` the dual cell of the vertical edge at the origin is the horizontal square around the
origin, of the lattice moved by `(1/2, 1/2, 1/2)`, with its counterclockwise orientation. -/
theorem dual_vertical :
    dual ℤ (single ((0 : Fin 3 → ℤ), {2}) 1) = single (![-1, -1, 0], {0, 1}) 1 := by
  rw [dual, linearCombination_single, one_smul]
  congr 1
  refine Prod.ext (funext fun i => ?_) (by decide)
  fin_cases i <;> rfl

/-- The dual cell of the edge in the second direction is the square in the first and third
directions with its orientation reversed. -/
theorem dual_second : dual ℤ (single ((0 : Fin 3 → ℤ), {1}) 1) =
    -single (![-1, 0, -1], {0, 2}) 1 := by
  rw [dual, linearCombination_single, one_smul, ← single_neg]
  congr 1
  refine Prod.ext (funext fun i => ?_) (by decide)
  fin_cases i <;> rfl

/-- The boundary of this dual square runs counterclockwise through its four edges: east at the south
side, north at the east side, back at the north side and at the west side. -/
theorem dualBoundary_vertical : dualBoundary ℤ (single ((0 : Fin 3 → ℤ), {2}) 1) =
    single (![-1, -1, 0], {0}) 1 + single (![0, -1, 0], {1}) 1 -
      single (![-1, 0, 0], {0}) 1 - single (![-1, -1, 0], {1}) 1 := by
  rw [dualBoundary, LinearMap.comp_apply, dual_vertical, boundary_single, one_smul]
  have h₁ : (({0, 1} : Finset (Fin 3)).filter (· < 0)).card = 0 := by decide
  have h₂ : (({0, 1} : Finset (Fin 3)).filter (· < 1)).card = 1 := by decide
  have h₃ : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have h₄ : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have h₅ : (![-1, -1, 0] + Pi.single 0 1 : Fin 3 → ℤ) = ![0, -1, 0] := by decide
  have h₆ : (![-1, -1, 0] + Pi.single 1 1 : Fin 3 → ℤ) = ![-1, 0, 0] := by decide
  rw [Finset.sum_pair (by decide), h₁, h₂, h₃, h₄, h₅, h₆, pow_zero, pow_one, one_smul, neg_smul,
    one_smul]
  abel

end Published2.CubicalLatticeTests
