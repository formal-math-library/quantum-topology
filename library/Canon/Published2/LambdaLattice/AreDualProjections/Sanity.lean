/-
Tests of the duality of projections of a λ-lattice.
-/
import Canon.Lemmas.LambdaLattice.TorusLine
import Canon.Lemmas.Links2.LambdaLattice.Duality
import Canon.Published2.LambdaLattice.AreDualProjections
import Canon.Published2.LambdaLattice.Reflection.Sanity

/-!
# Tests of the duality of projections of a λ-lattice

Duality is a bijection between the classes of projections of `A 0 k` and those of `A 0 k`, for even
`k`, or of `A 1 (k + 1)`, for odd `k`. It preserves the trace and the minimal projections, and for
even `k` it is an involution. The unit is dual to the unit.

The λ-lattice of the torus has two vertices at every depth `k ≥ 1`. They stand for the two
characters `n` and `-n` of the circle, which are dual to one another: at depth `2` no vertex is
self-dual.
-/

namespace Published2.LambdaLattice.DualityTest

open _root_.LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  (hL : L.IsStandard) {k : ℕ} {p p' : L.alg 0 k} {q q' : L.alg (k % 2) (k % 2 + k)}

/-- Every projection has a dual one. -/
theorem exists_areDualProjections (hp : IsStarProjection (p : 𝔄)) :
    ∃ q : L.alg (k % 2) (k % 2 + k), IsStarProjection (q : 𝔄) ∧ AreDualProjections L hL p q := by
  have h := isStarProjection_rotation hL p.2 hp
  exact ⟨⟨rotation L k p, rotation_mem k _⟩, h, (areDualProjections_iff hL).2
    ⟨hp, ProjectionEquiv.refl _ (rotation_mem k _) h⟩⟩

/-- An element dual to a projection is a projection. -/
theorem isStarProjection_right (h : AreDualProjections L hL p q) : IsStarProjection (q : 𝔄) := by
  obtain ⟨hp, v, -, h1, h2⟩ := (areDualProjections_iff hL).1 h
  have hr := isStarProjection_rotation hL p.2 hp
  have hv : v * (star v * v) = v := by
    rw [h1]
    exact L.mul_eq_self_of_star_mul_self hr h1
  rw [← h2]
  exact ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc (star v), ← mul_assoc, hv],
    IsSelfAdjoint.mul_star_self v⟩

/-- The dual of a projection is unique up to equivalence. -/
theorem areDualProjections_iff_projectionEquiv (h : AreDualProjections L hL p q) :
    AreDualProjections L hL p q' ↔ ProjectionEquiv (L.alg (k % 2) (k % 2 + k)) (q : 𝔄) q' := by
  have hq := (isStarProjection_right hL h).isIdempotentElem
  obtain ⟨hp, h1⟩ := (areDualProjections_iff hL).1 h
  have hr := (isStarProjection_rotation hL p.2 hp).isIdempotentElem
  refine ⟨fun h' => h1.symm.trans hq (isStarProjection_right hL h').isIdempotentElem
    ((areDualProjections_iff hL).1 h').2, fun h' => (areDualProjections_iff hL).2 ⟨hp, ?_⟩⟩
  obtain ⟨v, hv, h2, h3⟩ := h'
  have hv' : v * (q : 𝔄) = v := L.mul_eq_self_of_star_mul_self (isStarProjection_right hL h) h2
  refine h1.trans hr ?_ ⟨v, hv, h2, h3⟩
  rw [IsIdempotentElem, ← h3, mul_assoc, ← mul_assoc (star v), h2, ← mul_assoc, hv']

/-- Two projections are equivalent exactly when they have the same dual. -/
theorem projectionEquiv_iff (hp' : IsStarProjection (p' : 𝔄)) (h : AreDualProjections L hL p q) :
    AreDualProjections L hL p' q ↔ ProjectionEquiv (L.alg 0 k) (p : 𝔄) p' := by
  obtain ⟨hp, h1⟩ := (areDualProjections_iff hL).1 h
  have hr := (isStarProjection_rotation hL p.2 hp).isIdempotentElem
  have hr' := (isStarProjection_rotation hL p'.2 hp').isIdempotentElem
  rw [areDualProjections_iff, and_iff_right hp', ← projectionEquiv_rotation_iff hL p.2 p'.2]
  exact ⟨fun h' => h1.trans hr hr' h'.symm, fun h' => h'.symm.trans hr'
    (isStarProjection_right hL h).isIdempotentElem h1⟩

/-- The dual of a minimal projection is minimal. -/
theorem isMinimalProjection_right (hp : IsMinimalProjection (L.alg 0 k) (p : 𝔄))
    (h : AreDualProjections L hL p q) :
    IsMinimalProjection (L.alg (k % 2) (k % 2 + k)) (q : 𝔄) :=
  ((isMinimalProjection_rotation_iff hL p.2).2 hp).of_projectionEquiv L
    ((areDualProjections_iff hL).1 h).2

/-- Dual projections have the same trace. -/
theorem tr_eq (h : AreDualProjections L hL p q) : L.tr (p : 𝔄) = L.tr q := by
  rw [← ((areDualProjections_iff hL).1 h).2.tr_eq L, tr_rotation p.2]

/-- For even `k` duality is symmetric. -/
theorem areDualProjections_comm (hk : Even k) (hp' : IsStarProjection (p' : 𝔄)) (hq : (q : 𝔄) = p')
    (hq' : (q' : 𝔄) = p) (h : AreDualProjections L hL p q) : AreDualProjections L hL p' q' := by
  obtain ⟨hp, h1⟩ := (areDualProjections_iff hL).1 h
  refine (areDualProjections_iff hL).2 ⟨hp', ?_⟩
  have hr := rotation_mem_of_even (L := L) hk (p : 𝔄)
  rw [hq, Nat.even_iff.1 hk, Nat.zero_add] at h1
  have h2 := (projectionEquiv_rotation_iff hL hr p'.2).2 h1
  rw [rotation_rotation hL hk p.2] at h2
  rw [hq']
  exact h2.symm

/-- The unit is dual to the unit. -/
theorem areDualProjections_one : AreDualProjections L hL (1 : L.alg 0 k) 1 := by
  have h1 : rotation L k (1 : 𝔄) = 1 :=
    rotation_eq ((Function.iterate_fixed L.shift_one _).trans (L.reflect_one k).symm)
  exact (areDualProjections_iff hL).2 ⟨.one _, by
    rw [OneMemClass.coe_one, OneMemClass.coe_one, h1]
    exact ProjectionEquiv.refl _ (one_mem _) (.one _)⟩

open TensorTower

/-- In the tensor λ-lattice the rank one projections of the first site, which give the vertex of
depth `1`, are dual to the rank one projections of the second site, which give that of the dual
graph. -/
theorem areDualProjections_siteUnit {n : ℕ} [NeZero n] (a b : Fin n) {p : (tensorLattice n).alg 0 1}
    {q : (tensorLattice n).alg (1 % 2) (1 % 2 + 1)} (hp : (p : TensorTower n) = siteUnit 0 a a)
    (hq : (q : TensorTower n) = siteUnit 1 b b) :
    AreDualProjections (tensorLattice n) (tensorLattice_isStandard n) p q := by
  have hr : rotation (tensorLattice n) 1 p = siteUnit 1 a a :=
    rotation_eq ((ReflectionTest.reflection_siteUnit n Nat.zero_lt_one a a p hp).symm.trans
      (coe_reflection _ p))
  have hm : siteUnit 1 b a ∈ (tensorLattice n).alg 1 2 :=
    loc_mono (Finset.singleton_subset_iff.2 (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self 1⟩))
      (siteUnit_mem_loc 1 b a)
  refine (areDualProjections_iff _).2
    ⟨hp ▸ ⟨siteUnit_mul_siteUnit_same 0 a a a, star_siteUnit 0 a a⟩, ?_⟩
  rw [hr, hq]
  exact ⟨siteUnit 1 b a, hm, by rw [star_siteUnit, siteUnit_mul_siteUnit_same],
    by rw [star_siteUnit, siteUnit_mul_siteUnit_same]⟩

/-! ### The torus λ-lattice -/

private theorem coe_asc (i m : ℕ) :
    ((torusLattice.asc i m : torusTop) : TensorTower 2) = (tensorLattice 2).asc i m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (· * jones 2 (i + m + 1)) ih

private theorem coe_shift (x : torusTop) :
    ((torusLattice.shift x : torusTop) : TensorTower 2) = (tensorLattice 2).shift x := by
  obtain ⟨n, hn⟩ := torusLattice.exists_mem_alg x
  have h := torusLattice.isShift_shift hn
  refine ((tensorLattice 2).shift_eq_zero (n := n) (torus_le_interval 0 n hn)
    ⟨torus_le_interval _ _ h.1, ?_⟩).symm
  have h2 := congrArg Subtype.val h.2
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_asc] at h2
  exact h2

private theorem coe_multiJones (k : ℕ) :
    ((torusLattice.multiJones k : torusTop) : TensorTower 2) = (tensorLattice 2).multiJones k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [multiJones_succ, multiJones_succ, ← ih, ← coe_asc]
    rfl

private theorem coe_reflect (k : ℕ) {x : torusTop} (hx : x ∈ torusLattice.alg 0 k) :
    ((torusLattice.reflect k x : torusTop) : TensorTower 2) = (tensorLattice 2).reflect k x := by
  refine ((tensorLattice 2).reflect_eq_of_mul_eq
    (torus_le_interval _ _ (torusLattice.reflect_mem_alg k x)) ?_).symm
  have h := congrArg Subtype.val
    (torusLattice.reflect_mul_multiJones (torusLattice.mem_alg_two_mul hx))
  rwa [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_multiJones] at h

theorem isStandard_torusLattice : torusLattice.IsStandard :=
  fun i j l m h1 h2 h3 x hx y hy => Subtype.ext (interval_commute i j l m (by omega)
    (torus_le_interval i j hx) (torus_le_interval l m hy))

private theorem rotation_torusAlt :
    rotation torusLattice 2 (torusAlt true 2) = torusAlt false 2 := by
  have h1 : ∀ ε, ((torusAlt ε 2 : torusTop) : TensorTower 2) =
      siteUnit 0 (altEntry ε 0) (altEntry ε 0) * siteUnit 1 (altEntry ε 1) (altEntry ε 1) := by
    intro ε
    change 1 * altUnit ε 0 * altUnit ε 1 = _
    rw [one_mul]
    rfl
  have hm : ∀ b, b < 2 → ∀ p, siteUnit b p p ∈ (tensorLattice 2).alg 0 2 := fun b h p =>
    loc_mono (Finset.singleton_subset_iff.2 (Finset.mem_Ico.2 ⟨Nat.zero_le b, h⟩))
      (siteUnit_mem_loc b p p)
  have hr : ∀ b (h : b < 2) (p : Fin 2), (tensorLattice 2).reflect 2 (siteUnit b p p) =
      siteUnit (2 * 2 - 1 - b) p p := fun b h p =>
    (coe_reflection (tensorLattice_isStandard 2) ⟨siteUnit b p p, hm b h p⟩).symm.trans
      (ReflectionTest.reflection_siteUnit 2 h p p _ rfl)
  refine rotation_eq (Subtype.ext ?_)
  change ((torusLattice.shift (torusAlt false 2) : torusTop) : TensorTower 2) =
    ((torusLattice.reflect 2 (torusAlt true 2) : torusTop) : TensorTower 2)
  rw [coe_shift, coe_reflect 2 (torusAlt_mem true 2), h1, h1, LambdaLattice.shift_mul,
    (tensorLattice_isStandard 2).reflect_mul (hm 0 (by norm_num) _) (hm 1 (by norm_num) _),
    hr 0 (by norm_num), hr 1 (by norm_num), ReflectionTest.shift_siteUnit,
    ReflectionTest.shift_siteUnit]
  rfl

/-- At depth `2` the two vertices of the principal graph of the torus λ-lattice are dual to one
another. -/
theorem areDualProjections_torusAlt : AreDualProjections torusLattice isStandard_torusLattice
    (k := 2) ⟨torusAlt true 2, torusAlt_mem true 2⟩ ⟨torusAlt false 2, torusAlt_mem false 2⟩ := by
  refine (areDualProjections_iff _).2 ⟨(isMinimalProjection_torusAlt true 2).2.1, ?_⟩
  rw [rotation_torusAlt]
  exact ProjectionEquiv.refl _ (torusAlt_mem false 2) (isMinimalProjection_torusAlt false 2).2.1

/-- They are not self-dual. -/
theorem not_areDualProjections_torusAlt : ¬ AreDualProjections torusLattice isStandard_torusLattice
    (k := 2) ⟨torusAlt true 2, torusAlt_mem true 2⟩ ⟨torusAlt true 2, torusAlt_mem true 2⟩ := by
  intro h
  have h1 := (areDualProjections_iff_projectionEquiv _ areDualProjections_torusAlt).1 h
  have h2 : torusAlt true 2 = torusAlt false 2 := eq_torusAlt_of_projectionEquiv false 2 h1
  exact torusVertex_ne one_le_two
    (Sigma.ext rfl (heq_of_eq (congrArg (Quot.mk _) (Subtype.ext h2))))

end Published2.LambdaLattice.DualityTest
