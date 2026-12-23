import Canon.Topology.Knot.Khovanov.CubeComplex

/-!
# Tests for the edges of the cube of resolutions and their signs

The vertices of the cube on a finite set `X` of crossings are the functions `X → Bool`, and an
edge is a labelling of `X` by `0`, `1` and one star, `Option Bool` with `none` for the star.
The tests below compute heights, tails, heads and signs on the cubes of dimension two, three and
four, prove that an edge is the same thing as a vertex together with a coordinate at which it
vanishes, and prove the property for which the signs are chosen: the two ways round a square face
of the cube carry opposite signs.
-/

namespace Khovanov.CubeComplexSanity

open Khovanov

universe u

variable {X : Type u}

/-! ### The height of a vertex -/

/-- The vertex with all coordinates `0` has height `0`. -/
theorem cubeHeight_const_false [Fintype X] : cubeHeight (fun _ : X => false) = 0 := by
  simp [cubeHeight]

/-- The vertex with all coordinates `1` has the number of coordinates as its height. -/
theorem cubeHeight_const_true [Fintype X] : cubeHeight (fun _ : X => true) = Fintype.card X := by
  simp [cubeHeight]

/-- The vertex `101` of the cube of dimension three has height `2`. -/
theorem cubeHeight_101 : cubeHeight ![true, false, true] = 2 := by
  decide

/-- The vertex `0100` of the cube of dimension four has height `1`. -/
theorem cubeHeight_0100 : cubeHeight ![false, true, false, false] = 1 := by
  decide

/-- The height is the sum of the coordinates, read as the numbers `0` and `1`. -/
theorem cubeHeight_eq_sum [Fintype X] (α : X → Bool) : cubeHeight α = ∑ x, (α x).toNat := by
  rw [cubeHeight, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases α x <;> rfl

/-- Turning a coordinate from `0` to `1` raises the height by one. -/
theorem cubeHeight_update_true [Fintype X] [DecidableEq X] (α : X → Bool) {j : X}
    (h : α j = false) : cubeHeight (Function.update α j true) = cubeHeight α + 1 := by
  have e : (Finset.univ.filter fun y => Function.update α j true y = true) =
      insert j (Finset.univ.filter fun y => α y = true) := by
    ext y
    rcases eq_or_ne y j with rfl | hy
    · simp
    · simp [hy]
  rw [cubeHeight, cubeHeight, e, Finset.card_insert_of_notMem (by simp [h])]

/-- The height of a vertex is at most the dimension of the cube. -/
theorem cubeHeight_le_card [Fintype X] (α : X → Bool) : cubeHeight α ≤ Fintype.card X :=
  Finset.card_le_univ _

/-! ### Edges -/

/-- The edge `1⋆1` of the cube of dimension three, the cube of a diagram of the trefoil. -/
def trefoilEdge : CubeEdge (Fin 3) :=
  ⟨![some true, none, some true], 1, by decide⟩

/-- An edge has exactly one star. -/
theorem existsUnique_label_eq_none (ξ : CubeEdge X) : ∃! x, ξ.label x = none :=
  ⟨ξ.star, (ξ.label_eq_none_iff _).2 rfl, fun _ h => (ξ.label_eq_none_iff _).1 h⟩

/-- A labelling without a star is not the labelling of an edge. -/
theorem not_exists_cubeEdge_label_no_star :
    ¬ ∃ ξ : CubeEdge (Fin 2), ξ.label = ![some true, some false] := by
  rintro ⟨ξ, h⟩
  have h1 := (ξ.label_eq_none_iff ξ.star).2 rfl
  rw [h] at h1
  revert h1
  generalize ξ.star = j
  revert j
  decide

/-- A labelling with two stars is not the labelling of an edge. -/
theorem not_exists_cubeEdge_label_two_stars :
    ¬ ∃ ξ : CubeEdge (Fin 2), ξ.label = ![none, none] := by
  rintro ⟨ξ, h⟩
  have h0 := (ξ.label_eq_none_iff 0).1 (by rw [h]; rfl)
  have h1 := (ξ.label_eq_none_iff 1).1 (by rw [h]; rfl)
  exact absurd (h0.trans h1.symm) (by decide)

/-- An edge is determined by its labelling. -/
theorem cubeEdge_eq_of_label_eq {ξ η : CubeEdge X} (h : ξ.label = η.label) : ξ = η := by
  obtain ⟨l, j, hl⟩ := ξ
  obtain ⟨l', j', hl'⟩ := η
  obtain rfl : l = l' := h
  obtain rfl : j = j' := (hl' j).1 ((hl j).2 rfl)
  rfl

/-! ### Tail and head -/

/-- The tail of the edge `1⋆1` is the vertex `101`. -/
theorem tail_trefoilEdge : trefoilEdge.tail = ![true, false, true] := by
  decide

/-- The head of the edge `1⋆1` is the vertex `111`. -/
theorem head_trefoilEdge : trefoilEdge.head = ![true, true, true] := by
  decide

/-- The tail of an edge has the coordinate `0` at the star. -/
theorem tail_star (ξ : CubeEdge X) : ξ.tail ξ.star = false := by
  rw [CubeEdge.tail, (ξ.label_eq_none_iff _).2 rfl]
  rfl

/-- The head of an edge has the coordinate `1` at the star. -/
theorem head_star (ξ : CubeEdge X) : ξ.head ξ.star = true := by
  rw [CubeEdge.head, (ξ.label_eq_none_iff _).2 rfl]
  rfl

/-- Away from the star, the tail and the head of an edge have the same coordinates, those of the
labelling. -/
theorem label_eq_some_tail_and_head (ξ : CubeEdge X) {x : X} (h : x ≠ ξ.star) :
    ξ.label x = some (ξ.tail x) ∧ ξ.label x = some (ξ.head x) := by
  rw [CubeEdge.tail, CubeEdge.head]
  cases hl : ξ.label x with
  | none => exact absurd ((ξ.label_eq_none_iff x).1 hl) h
  | some b => exact ⟨rfl, rfl⟩

/-- The head of an edge is its tail with the coordinate at the star turned to `1`. -/
theorem head_eq_update_tail [DecidableEq X] (ξ : CubeEdge X) :
    ξ.head = Function.update ξ.tail ξ.star true := by
  funext x
  rcases eq_or_ne x ξ.star with rfl | hx
  · rw [head_star, Function.update_self]
  · rw [Function.update_of_ne hx]
    have h := label_eq_some_tail_and_head ξ hx
    exact (Option.some.inj (h.1.symm.trans h.2)).symm

/-- The tail and the head of an edge are different vertices. -/
theorem tail_ne_head (ξ : CubeEdge X) : ξ.tail ≠ ξ.head := fun h => by
  have h1 := congrFun h ξ.star
  rw [tail_star, head_star] at h1
  exact absurd h1 (by decide)

/-- Every edge is the edge out of its tail in the direction of its star. -/
theorem ofTail_tail_star [DecidableEq X] (ξ : CubeEdge X) :
    CubeEdge.ofTail ξ.tail ξ.star = ξ := by
  refine cubeEdge_eq_of_label_eq (funext fun x => ?_)
  rcases eq_or_ne x ξ.star with rfl | hx
  · simp [CubeEdge.ofTail, (ξ.label_eq_none_iff _).2 rfl]
  · simp [CubeEdge.ofTail, Function.update_of_ne hx, (label_eq_some_tail_and_head ξ hx).1]

/-- An edge is determined by its star and its tail. -/
theorem cubeEdge_eq_of_star_eq_of_tail_eq [DecidableEq X] {ξ η : CubeEdge X}
    (hs : ξ.star = η.star) (ht : ξ.tail = η.tail) : ξ = η := by
  rw [← ofTail_tail_star ξ, ← ofTail_tail_star η, hs, ht]

/-- The edges with star `j` and tail `α` exist exactly when `α` vanishes at `j`: an edge of the
cube is a vertex together with one of its coordinates equal to `0`. -/
theorem exists_cubeEdge_star_tail_iff [DecidableEq X] (α : X → Bool) (j : X) :
    (∃ ξ : CubeEdge X, ξ.star = j ∧ ξ.tail = α) ↔ α j = false := by
  constructor
  · rintro ⟨ξ, rfl, rfl⟩
    exact tail_star ξ
  · intro h
    refine ⟨CubeEdge.ofTail α j, rfl, ?_⟩
    funext x
    rcases eq_or_ne x j with rfl | hx
    · rw [h]
      exact tail_star (CubeEdge.ofTail α x)
    · simp [CubeEdge.tail, CubeEdge.ofTail, Function.update_of_ne hx]

/-! ### The height of an edge -/

/-- The edge `1⋆1` has height `2`. -/
theorem height_trefoilEdge : trefoilEdge.height = 2 := by
  decide

/-- The head of an edge is one higher than the edge, whose height is that of its tail. -/
theorem cubeHeight_head [Fintype X] [DecidableEq X] (ξ : CubeEdge X) :
    cubeHeight ξ.head = ξ.height + 1 := by
  rw [head_eq_update_tail, cubeHeight_update_true _ (tail_star ξ), CubeEdge.height]

/-- The height of an edge is less than the dimension of the cube. -/
theorem height_lt_card [Fintype X] [DecidableEq X] (ξ : CubeEdge X) :
    ξ.height < Fintype.card X := by
  have h := cubeHeight_le_card ξ.head
  rw [cubeHeight_head] at h
  exact h

/-! ### The edge out of a vertex -/

/-- The star of the edge out of `α` in the direction `j` is `j`. -/
theorem star_ofTail [DecidableEq X] (α : X → Bool) (j : X) : (CubeEdge.ofTail α j).star = j :=
  rfl

/-- When `α` vanishes at `j`, the edge out of `α` in the direction `j` has tail `α`. -/
theorem tail_ofTail [DecidableEq X] (α : X → Bool) {j : X} (h : α j = false) :
    (CubeEdge.ofTail α j).tail = α := by
  funext x
  rcases eq_or_ne x j with rfl | hx
  · rw [h]
    exact tail_star (CubeEdge.ofTail α x)
  · simp [CubeEdge.tail, CubeEdge.ofTail, Function.update_of_ne hx]

/-- In general the tail of `ofTail α j` is `α` with the coordinate at `j` set to `0`. -/
theorem tail_ofTail_eq_update [DecidableEq X] (α : X → Bool) (j : X) :
    (CubeEdge.ofTail α j).tail = Function.update α j false := by
  funext x
  rcases eq_or_ne x j with rfl | hx
  · rw [Function.update_self]
    exact tail_star (CubeEdge.ofTail α x)
  · simp [CubeEdge.tail, CubeEdge.ofTail, Function.update_of_ne hx]

/-- The head of the edge out of `α` in the direction `j` is `α` with the coordinate at `j` set
to `1`. -/
theorem head_ofTail [DecidableEq X] (α : X → Bool) (j : X) :
    (CubeEdge.ofTail α j).head = Function.update α j true := by
  funext x
  rcases eq_or_ne x j with rfl | hx
  · rw [Function.update_self]
    exact head_star (CubeEdge.ofTail α x)
  · simp [CubeEdge.head, CubeEdge.ofTail, Function.update_of_ne hx]

/-- The edge `1⋆1` is the edge out of the vertex `101` in the middle direction. -/
theorem ofTail_101 : CubeEdge.ofTail ![true, false, true] 1 = trefoilEdge :=
  cubeEdge_eq_of_label_eq (by decide)

/-! ### The sign of an edge -/

/-- The edge `1⋆1` has sign `-1`: one coordinate before the star is `1`. -/
theorem sign_trefoilEdge : trefoilEdge.sign = -1 := by
  decide

/-- The edge `1⋆0` has sign `-1`. -/
theorem sign_ofTail_100 : (CubeEdge.ofTail ![true, false, false] 1).sign = -1 := by
  decide

/-- The edge `0⋆1` has sign `1`: the coordinates after the star do not count. -/
theorem sign_ofTail_001 : (CubeEdge.ofTail ![false, false, true] 1).sign = 1 := by
  decide

/-- The edge `11⋆` has sign `1`: two coordinates before the star are `1`. -/
theorem sign_ofTail_110 : (CubeEdge.ofTail ![true, true, false] 2).sign = 1 := by
  decide

/-- The edge `101⋆` of the cube of dimension four has sign `1`, and the edge `100⋆` has sign
`-1`: it is the coordinates equal to `1` that are counted. -/
theorem sign_ofTail_1010_and_1000 :
    (CubeEdge.ofTail ![true, false, true, false] 3).sign = 1 ∧
      (CubeEdge.ofTail ![true, false, false, false] 3).sign = -1 := by
  decide

/-- The edge `⋆11` has sign `1`: no coordinate comes before the star. -/
theorem sign_ofTail_011 : (CubeEdge.ofTail ![false, true, true] 0).sign = 1 := by
  decide

/-- The sign is `-1` to the power the sum of the coordinates before the star. -/
theorem sign_eq_neg_one_pow_sum_tail [Fintype X] [LinearOrder X] (ξ : CubeEdge X) :
    ξ.sign = (-1) ^ (∑ i ∈ Finset.univ.filter (· < ξ.star), (ξ.tail i).toNat) := by
  have h : ∀ i ∈ Finset.univ.filter (· < ξ.star),
      (ξ.tail i).toNat = if ξ.label i = some true then 1 else 0 := fun i hi => by
    rw [(label_eq_some_tail_and_head ξ (Finset.mem_filter.1 hi).2.ne).1]
    cases ξ.tail i <;> rfl
  rw [Finset.sum_congr rfl h, Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
  rfl

/-- The sign of the edge out of the vertex `α` in the direction `j` is `-1` to the power the
number of coordinates of `α` before `j` that are `1`. -/
theorem sign_ofTail [Fintype X] [LinearOrder X] (α : X → Bool) (j : X) :
    (CubeEdge.ofTail α j).sign = (-1) ^ (Finset.univ.filter fun l => l < j ∧ α l = true).card := by
  have h : ∀ l, l < (CubeEdge.ofTail α j).star ∧ (CubeEdge.ofTail α j).label l = some true ↔
      l < j ∧ α l = true := fun l => by
    simp only [CubeEdge.ofTail]
    constructor <;> rintro ⟨hl, h⟩ <;> refine ⟨hl, ?_⟩ <;>
      simpa [Function.update_of_ne hl.ne] using h
  rw [CubeEdge.sign, Finset.filter_congr fun l _ => h l]

/-- An edge whose star is the first coordinate has sign `1`. -/
theorem sign_eq_one_of_star_le [Fintype X] [LinearOrder X] (ξ : CubeEdge X)
    (h : ∀ x, ξ.star ≤ x) : ξ.sign = 1 := by
  rw [sign_eq_neg_one_pow_sum_tail, Finset.filter_false_of_mem fun x _ => not_lt.2 (h x),
    Finset.sum_empty, pow_zero]

/-- Turning a coordinate before `j` from `0` to `1` changes the sign of the edge in the
direction `j`. -/
theorem sign_ofTail_update_of_lt [Fintype X] [LinearOrder X] (α : X → Bool) {i j : X}
    (hij : i < j) (hi : α i = false) :
    (CubeEdge.ofTail (Function.update α i true) j).sign = -(CubeEdge.ofTail α j).sign := by
  rw [sign_ofTail, sign_ofTail]
  have h1 : (Finset.univ.filter fun l => l < j ∧ Function.update α i true l = true) =
      insert i (Finset.univ.filter fun l => l < j ∧ α l = true) := by
    ext l
    rcases eq_or_ne l i with rfl | hl
    · simp [hij]
    · simp [hl]
  rw [h1, Finset.card_insert_of_notMem (by simp [hi]), pow_succ, mul_neg_one]

/-- Changing a coordinate after `j` does not change the sign of the edge in the direction
`j`. -/
theorem sign_ofTail_update_of_gt [Fintype X] [LinearOrder X] (α : X → Bool) {i j : X}
    (hij : j < i) (b : Bool) :
    (CubeEdge.ofTail (Function.update α i b) j).sign = (CubeEdge.ofTail α j).sign := by
  rw [sign_ofTail, sign_ofTail]
  congr 1
  refine congrArg Finset.card (Finset.filter_congr fun l _ => ?_)
  constructor <;> rintro ⟨hl, h⟩ <;> refine ⟨hl, ?_⟩ <;>
    simpa [Function.update_of_ne (hl.trans hij).ne] using h

/-- The two ways round a square face of the cube carry opposite signs: for distinct coordinates
`i` and `j` at which the vertex `α` vanishes, the product of the signs of the edges from `α` by
`i` and then by `j` is minus the product of the signs by `j` and then by `i`. -/
theorem sign_ofTail_square_anticomm [Fintype X] [LinearOrder X] (α : X → Bool) {i j : X}
    (hij : i ≠ j) (hi : α i = false) (hj : α j = false) :
    (CubeEdge.ofTail α i).sign * (CubeEdge.ofTail (Function.update α i true) j).sign =
      -((CubeEdge.ofTail α j).sign * (CubeEdge.ofTail (Function.update α j true) i).sign) := by
  rcases hij.lt_or_gt with h | h
  · rw [sign_ofTail_update_of_lt α h hi, sign_ofTail_update_of_gt α h, mul_neg, mul_comm]
  · rw [sign_ofTail_update_of_lt α h hj, sign_ofTail_update_of_gt α h, mul_neg, neg_neg, mul_comm]

/-! ### The graded dimension -/

section GradedDim

open Polynomial

/-- A line placed in degree `1` has graded dimension `q`: the coefficient of `q` is `1`, those of
`q⁻¹` and `q²` are `0`. -/
theorem gradedDimSeries_line :
    gradedDimSeries ℚ (fun m : ℤ => if m = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) 1 = 1 ∧
      gradedDimSeries ℚ (fun m : ℤ => if m = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) (-1) = 0 ∧
      gradedDimSeries ℚ (fun m : ℤ => if m = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [gradedDimSeries]

/-- The space `V` of Khovanov homology, with `v₊ = 1` in degree `1` and `v₋ = ε` in degree `-1`,
has graded dimension `q + q⁻¹`. -/
theorem gradedDimSeries_grading (K : Type*) [Field K] (m : ℤ) :
    gradedDimSeries K (grading K) m = if m = 1 ∨ m = -1 then 1 else 0 := by
  unfold gradedDimSeries grading
  by_cases h1 : m = 1
  · subst h1
    simp [finrank_span_singleton]
  · by_cases h2 : m = -1
    · subst h2
      have hε : (DualNumber.eps : DualNumber K) ≠ 0 := fun h => by
        simpa using congrArg TrivSqZeroExt.snd h
      simp [finrank_span_singleton hε]
    · rw [if_neg h1, if_neg h2]
      simp [h1, h2]

/-- The polynomial ring graded by degree has graded dimension `1 + q + q² + ⋯`: the coefficient
of `qᵐ` is `1` for `m ≥ 0` and `0` for `m < 0`. -/
theorem gradedDimSeries_polynomial (K : Type*) [Field K] (m : ℤ) :
    gradedDimSeries K
        (fun m : ℤ => if 0 ≤ m then Submodule.span K {(Polynomial.X : K[X]) ^ m.toNat} else ⊥)
        m = if 0 ≤ m then 1 else 0 := by
  unfold gradedDimSeries
  beta_reduce
  by_cases h : 0 ≤ m
  · rw [if_pos h, if_pos h]
    exact finrank_span_singleton (pow_ne_zero _ (X_ne_zero : (Polynomial.X : K[X]) ≠ 0))
  · rw [if_neg h, if_neg h]
    exact finrank_bot K K[X]

/-- That series has infinitely many non-zero coefficients, so it is not a Laurent polynomial. -/
theorem gradedDimSeries_polynomial_support_infinite (K : Type*) [Field K] :
    (Function.support (gradedDimSeries K (fun m : ℤ =>
      if 0 ≤ m then Submodule.span K {(Polynomial.X : K[X]) ^ m.toNat} else ⊥))).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℤ))
    (fun a b h => by simpa using h) fun n => ?_
  rw [Function.mem_support, gradedDimSeries_polynomial]
  simp

/-- Shifting the grading by `l` multiplies the graded dimension by a power of `q`: the
coefficient of `qᵐ` for the shifted family is the coefficient of `qᵐ⁺ˡ` for the family. -/
theorem gradedDimSeries_gradingShift {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (𝒲 : ℤ → Submodule K W) (l m : ℤ) :
    gradedDimSeries K (fun j => 𝒲 (j + l)) m = gradedDimSeries K 𝒲 (m + l) :=
  rfl

/-- The graded dimension is additive: that of the direct sum of two graded spaces, graded piece
by piece, is the sum of the two. -/
theorem gradedDimSeries_prod {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (𝒲 : ℤ → Submodule K W) (𝒱 : ℤ → Submodule K V) (m : ℤ)
    [FiniteDimensional K (𝒲 m)] [FiniteDimensional K (𝒱 m)] :
    gradedDimSeries K (fun j => (𝒲 j).prod (𝒱 j)) m =
      gradedDimSeries K 𝒲 m + gradedDimSeries K 𝒱 m := by
  unfold gradedDimSeries
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- When only finitely many pieces are non-zero the series is a Laurent polynomial. -/
theorem gradedDimSeries_support_finite {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (𝒲 : ℤ → Submodule K W) (h : {m | 𝒲 m ≠ ⊥}.Finite) :
    (Function.support (gradedDimSeries K 𝒲)).Finite := by
  refine h.subset fun m hm he => hm ?_
  unfold gradedDimSeries
  rw [he, finrank_bot]

/-- For a grading of a finite-dimensional space, that is a decomposition as the internal direct
sum of the pieces, the coefficients of the graded dimension sum to the dimension of the space. -/
theorem finsum_gradedDimSeries {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (𝒲 : ℤ → Submodule K W) (h : DirectSum.IsInternal 𝒲) :
    ∑ᶠ m, gradedDimSeries K 𝒲 m = Module.finrank K W := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, ∀ m, 𝒲 m ≠ ⊥ → m ∈ s :=
    ⟨(WellFoundedGT.finite_ne_bot_of_iSupIndep h.submodule_iSupIndep).toFinset, fun m hm => by
      simpa using hm⟩
  have hsub : Function.support (gradedDimSeries K 𝒲) ⊆ s := fun m hm => hs m fun he => hm (by
    unfold gradedDimSeries
    rw [he, finrank_bot])
  have hind : iSupIndep fun m : s => 𝒲 m :=
    h.submodule_iSupIndep.comp Subtype.val_injective
  have htop : ⨆ m : s, 𝒲 m = ⊤ := by
    rw [← h.submodule_iSup_eq_top]
    refine le_antisymm (iSup_le fun m => le_iSup 𝒲 m.1) (iSup_le fun m => ?_)
    by_cases hm : 𝒲 m = ⊥
    · simp [hm]
    · exact le_iSup (fun m : s => 𝒲 m) ⟨m, hs m hm⟩
  have hint : DirectSum.IsInternal fun m : s => 𝒲 m :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Finset.sum_coe_sort]
  unfold gradedDimSeries
  rw [← Module.finrank_directSum]
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun m : s => 𝒲 m) hint).finrank_eq

end GradedDim

end Khovanov.CubeComplexSanity
