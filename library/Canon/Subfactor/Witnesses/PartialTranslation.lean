import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Subfactor.Witnesses.IntervalSystem
import Canon.Lemmas.VonNeumann.TracialGNS
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Partial translations of the unit interval

On the square-summable functions on the real line (as a discrete set), the partial translation by
`s` onto `[a, b)` sends the basis vector at `x` to the one at `x + s` when `a ≤ x + s < b`, and to
zero otherwise. Those that stay inside `[0, 1)` span, with the identity, a `*`-algebra, on which
the integral of the diagonal over `[0, 1)` is a tracial state.

## Main results

* `PartialTranslation.pt`: the partial translations; `pt_mul`, `pt_add`, `star_pt`: their
  calculus.
* `PartialTranslation.intervalAlg`: the algebra of the partial translations of `[0, 1)`.
* `PartialTranslation.intervalData`: this algebra with the integral of the diagonal, as data for
  the Gelfand–Naimark–Segal construction.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder
open GroupVonNeumann MeasureTheory

universe u

namespace PartialTranslation

/-- The real line as a multiplicative group, placed in an arbitrary universe. -/
abbrev Line : Type u := Multiplicative (ULift.{u} ℝ)

/-- The point of the line with a given coordinate. -/
def point (r : ℝ) : Line.{u} := Multiplicative.ofAdd (ULift.up r)

/-- The coordinate of a point of the line. -/
def coord (x : Line.{u}) : ℝ := (Multiplicative.toAdd x).down

/-- The coordinate of the point with coordinate `r` is `r`. -/
theorem coord_point (r : ℝ) : coord (point.{u} r) = r := rfl

/-- Every point is the point of its coordinate. -/
theorem point_coord (x : Line.{u}) : point (coord x) = x := rfl

/-- The group law of the line is the addition of coordinates. -/
theorem point_mul_point (r s : ℝ) : point.{u} r * point s = point (r + s) := rfl

/-- Points with different coordinates are different. -/
theorem point_injective : Function.Injective point.{u} := by
  intro r s h
  have h1 := congrArg coord h
  rwa [coord_point, coord_point] at h1

/-- Cutting a basis vector down to a set of indices. -/
theorem restrictProj_delta {ι : Type*} (S : Set ι) (i : ι) [Decidable (i ∈ S)] :
    restrictProj S (delta i) = if i ∈ S then delta i else 0 := by
  ext k
  by_cases hk : k ∈ S
  · rw [restrictProj_apply_of_mem _ hk]
    by_cases hi : i ∈ S
    · rw [if_pos hi]
    · rw [if_neg hi]
      have hne : k ≠ i := fun h => hi (h ▸ hk)
      rw [delta_apply_ne hne]
      rfl
  · rw [restrictProj_apply_of_notMem _ hk]
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      have hne : k ≠ i := fun h => hk (h ▸ hi)
      rw [delta_apply_ne hne]
    · rw [if_neg hi]
      rfl

/-- The partial translation by `s` onto `[a, b)`: the basis vector at `x` is sent to the basis
vector at `x + s` when `a ≤ x + s < b`, and to zero otherwise. -/
noncomputable def pt (a b s : ℝ) : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u} :=
  restrictProj {x : Line.{u} | a ≤ coord x ∧ coord x < b} * leftRegular Line.{u} (point s)

/-- The action of a partial translation on the basis vectors. -/
theorem pt_delta (a b s x : ℝ) :
    pt.{u} a b s (delta (point x))
      = if a ≤ x + s ∧ x + s < b then delta (point (x + s)) else 0 := by
  classical
  unfold pt
  rw [mul_apply_eq_comp, leftRegular_delta, point_mul_point, restrictProj_delta, add_comm s x]
  rfl

/-- Two bounded operators on the square-summable functions on the line that agree on the basis
vectors are equal. -/
theorem ext_point {A B : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}}
    (h : ∀ x : ℝ, A (delta (point x)) = B (delta (point x))) : A = B :=
  ext_delta (fun i => h (coord i))

/-- A partial translation onto an empty interval vanishes. -/
theorem pt_eq_zero {a b : ℝ} (h : b ≤ a) (s : ℝ) : pt.{u} a b s = 0 := by
  refine ext_point (fun x => ?_)
  rw [pt_delta, zero_apply, if_neg]
  rintro ⟨h1, h2⟩
  linarith

/-- The product of two partial translations is a partial translation. -/
theorem pt_mul (a b s a' b' s' : ℝ) :
    pt.{u} a b s * pt a' b' s' = pt (max a (a' + s)) (min b (b' + s)) (s + s') := by
  refine ext_point (fun x => ?_)
  rw [mul_apply_eq_comp, pt_delta, pt_delta]
  by_cases h1 : a' ≤ x + s' ∧ x + s' < b'
  · rw [if_pos h1, pt_delta]
    by_cases h2 : a ≤ x + s' + s ∧ x + s' + s < b
    · rw [if_pos h2, if_pos]
      · rw [add_assoc, add_comm s' s]
      · refine ⟨max_le (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩
      exact h2 ⟨by linarith [le_max_left a (a' + s)], by linarith [min_le_left b (b' + s)]⟩
  · rw [if_neg h1, map_zero, if_neg]
    rintro ⟨h3, h4⟩
    exact h1 ⟨by linarith [le_max_right a (a' + s)], by linarith [min_le_right b (b' + s)]⟩

/-- Partial translations onto adjacent intervals add up. -/
theorem pt_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (s : ℝ) :
    pt.{u} a b s + pt b c s = pt a c s := by
  refine ext_point (fun x => ?_)
  rw [add_apply, pt_delta, pt_delta, pt_delta]
  by_cases h1 : x + s < b
  · by_cases h2 : a ≤ x + s
    · rw [if_pos ⟨h2, h1⟩, if_neg (fun h => absurd h.1 (not_le.mpr h1)), if_pos ⟨h2, by linarith⟩,
        add_zero]
    · rw [if_neg (fun h => h2 h.1), if_neg (fun h => absurd h.1 (not_le.mpr h1)),
        if_neg (fun h => h2 h.1), add_zero]
  · have h1' : b ≤ x + s := not_lt.mp h1
    by_cases h2 : x + s < c
    · rw [if_neg (fun h => h1 h.2), if_pos ⟨h1', h2⟩, if_pos ⟨by linarith, h2⟩, zero_add]
    · rw [if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2), zero_add]

/-- The inner product of two basis vectors of the line. -/
theorem inner_delta_point (x y : ℝ) :
    ⟪(delta (point.{u} x) : GroupL2 Line.{u}), delta (point y)⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_delta_left]
  by_cases h : x = y
  · rw [if_pos h, h, delta_apply_self]
  · rw [if_neg h, delta_apply_ne]
    exact fun h' => h (point_injective h')

/-- The adjoint of a bounded operator on the square-summable functions on the line is detected
on the basis vectors. -/
theorem star_eq_of_inner_delta {A B : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}}
    (h : ∀ x y : ℝ, ⟪A (delta (point y)), delta (point x)⟫_ℂ
      = ⟪(delta (point y) : GroupL2 Line.{u}), B (delta (point x))⟫_ℂ) : star A = B := by
  refine ext_point (fun x => ?_)
  ext i
  rw [← inner_delta_left, ← inner_delta_left, ← point_coord i, ← h,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The adjoint of a partial translation is a partial translation. -/
theorem star_pt (a b s : ℝ) : star (pt.{u} a b s) = pt (a - s) (b - s) (-s) := by
  refine star_eq_of_inner_delta (fun x y => ?_)
  rw [pt_delta, pt_delta]
  by_cases h1 : a ≤ y + s ∧ y + s < b
  · rw [if_pos h1, inner_delta_point]
    by_cases h2 : y + s = x
    · rw [if_pos h2, if_pos, inner_delta_point, if_pos]
      · linarith
      · subst h2
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rw [if_neg h2]
      by_cases h3 : a - s ≤ x + -s ∧ x + -s < b - s
      · rw [if_pos h3, inner_delta_point, if_neg]
        intro h4
        exact h2 (by linarith)
      · rw [if_neg h3, inner_zero_right]
  · rw [if_neg h1, inner_zero_left]
    by_cases h3 : a - s ≤ x + -s ∧ x + -s < b - s
    · rw [if_pos h3, inner_delta_point, if_neg]
      intro h4
      exact h1 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · rw [if_neg h3, inner_zero_right]

/-- The diagonal entries of a partial translation. -/
theorem inner_delta_pt_delta (a b s x : ℝ) :
    ⟪(delta (point.{u} x) : GroupL2 Line.{u}), pt a b s (delta (point x))⟫_ℂ
      = if s = 0 then (Set.Ico a b).indicator (fun _ => (1 : ℂ)) x else 0 := by
  rw [pt_delta]
  by_cases hs : s = 0
  · subst hs
    rw [if_pos rfl, add_zero]
    by_cases h1 : a ≤ x ∧ x < b
    · rw [if_pos h1, inner_delta_point, if_pos rfl, Set.indicator_of_mem (Set.mem_Ico.mpr h1)]
    · rw [if_neg h1, inner_zero_right, Set.indicator_of_notMem (fun h => h1 (Set.mem_Ico.mp h))]
  · rw [if_neg hs]
    by_cases h1 : a ≤ x + s ∧ x + s < b
    · rw [if_pos h1, inner_delta_point, if_neg]
      intro h
      exact hs (by linarith)
    · rw [if_neg h1, inner_zero_right]

/-- The monoid of the admissible partial translations of `[0, 1)`, together with the
identity. -/
def gens : Submonoid (GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) where
  carrier := {A | A = 1 ∨ ∃ a b s, Adm 1 a b s ∧ A = pt a b s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro A B (rfl | ⟨a, b, s, h, rfl⟩) (rfl | ⟨a', b', s', h', rfl⟩)
    · exact Or.inl (one_mul 1)
    · exact Or.inr ⟨a', b', s', h', one_mul _⟩
    · exact Or.inr ⟨a, b, s, h, mul_one _⟩
    · exact Or.inr ⟨_, _, _, h.mul h', pt_mul _ _ _ _ _ _⟩

/-- The monoid of generators is closed under adjoints. -/
theorem star_mem_gens {A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}} (hA : A ∈ gens) :
    star A ∈ gens := by
  rcases hA with rfl | ⟨a, b, s, h, rfl⟩
  · exact Or.inl (star_one _)
  · exact Or.inr ⟨_, _, _, h.star, star_pt a b s⟩

/-- The `*`-algebra generated by a monoid closed under adjoints is its linear span. -/
theorem mem_adjoin_iff_mem_span {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (S : Submonoid A) (hstar : ∀ x ∈ S, star x ∈ S) (x : A) :
    x ∈ StarAlgebra.adjoin ℂ (S : Set A) ↔ x ∈ Submodule.span ℂ (S : Set A) := by
  have h1 : (S : Set A) ∪ star (S : Set A) = S := by
    refine Set.union_eq_left.mpr ?_
    intro y hy
    have h2 := hstar (star y) hy
    rwa [star_star] at h2
  rw [← StarSubalgebra.mem_toSubalgebra, StarAlgebra.adjoin_toSubalgebra, h1,
    ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]

/-- The algebra of the partial translations of the unit interval: the `*`-algebra generated by
the admissible partial translations of `[0, 1)`. -/
noncomputable def intervalAlg : StarSubalgebra ℂ (GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) :=
  StarAlgebra.adjoin ℂ (gens : Set (GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}))

/-- The algebra of partial translations is the linear span of its generators. -/
theorem mem_intervalAlg_iff {A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}} :
    A ∈ intervalAlg ↔
      A ∈ Submodule.span ℂ (gens : Set (GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u})) :=
  mem_adjoin_iff_mem_span gens (fun _ hx => star_mem_gens hx) A

/-- An admissible partial translation lies in the algebra. -/
theorem pt_mem_intervalAlg {a b s : ℝ} (h : Adm 1 a b s) : pt.{u} a b s ∈ intervalAlg :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨a, b, s, h, rfl⟩)

/-- The diagonal entry at `x` of an operator. -/
noncomputable def diag (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) (x : ℝ) : ℂ :=
  ⟪delta (point x), A (delta (point x))⟫_ℂ

/-- The integral of the diagonal of an operator over the unit interval. -/
noncomputable def trOp (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) : ℂ :=
  ∫ x in Set.Ico (0 : ℝ) 1, diag A x

/-- The diagonal of the identity. -/
theorem diag_one : diag (1 : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) = fun _ => 1 := by
  funext x
  unfold diag
  rw [one_apply_eq_self, inner_delta_point, if_pos rfl]

/-- The diagonal of a partial translation. -/
theorem diag_pt (a b s : ℝ) :
    diag (pt.{u} a b s)
      = fun x => if s = 0 then (Set.Ico a b).indicator (fun _ => (1 : ℂ)) x else 0 :=
  funext (inner_delta_pt_delta a b s)

/-- The diagonal is additive. -/
theorem diag_add (A B : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) :
    diag (A + B) = diag A + diag B := by
  funext x
  unfold diag
  rw [Pi.add_apply, add_apply, inner_add_right]

/-- The diagonal is homogeneous. -/
theorem diag_smul (c : ℂ) (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) :
    diag (c • A) = fun x => c * diag A x := by
  funext x
  unfold diag
  rw [smul_apply, inner_smul_right]

/-- The diagonal of zero. -/
theorem diag_zero : diag (0 : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) = fun _ => 0 := by
  funext x
  unfold diag
  rw [zero_apply, inner_zero_right]

/-- The diagonal of the adjoint. -/
theorem diag_star (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) :
    diag (star A) = fun x => conj (diag A x) := by
  funext x
  unfold diag
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

/-- The diagonal of `A⋆ A`. -/
theorem diag_star_mul_self (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) :
    diag (star A * A) = fun x => ((‖A (delta (point x))‖ ^ 2 : ℝ) : ℂ) := by
  funext x
  unfold diag
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The diagonal of an operator of the algebra is integrable over the unit interval. -/
theorem integrableOn_diag {A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}} (hA : A ∈ intervalAlg) :
    IntegrableOn (diag A) (Set.Ico (0 : ℝ) 1) := by
  rw [mem_intervalAlg_iff] at hA
  induction hA using Submodule.span_induction with
  | mem A hA =>
    rcases hA with rfl | ⟨a, b, s, h, rfl⟩
    · rw [diag_one]
      exact integrableOn_const measure_Ico_lt_top.ne
    · rw [diag_pt]
      by_cases hs : s = 0
      · simp only [if_pos hs]
        exact (integrableOn_const (C := (1 : ℂ)) measure_Ico_lt_top.ne).indicator measurableSet_Ico
      · simp only [if_neg hs]
        exact integrableOn_zero
  | zero =>
    rw [diag_zero]
    exact integrableOn_zero
  | add A B _ _ hA hB =>
    rw [diag_add]
    exact hA.add hB
  | smul c A _ hA =>
    rw [diag_smul]
    exact hA.const_mul c

/-- The integral of the diagonal is additive on the algebra. -/
theorem trOp_add {A B : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}} (hA : A ∈ intervalAlg)
    (hB : B ∈ intervalAlg) : trOp (A + B) = trOp A + trOp B := by
  unfold trOp
  rw [diag_add]
  exact integral_add (integrableOn_diag hA) (integrableOn_diag hB)

/-- The integral of the diagonal is homogeneous. -/
theorem trOp_smul (c : ℂ) (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) :
    trOp (c • A) = c * trOp A := by
  unfold trOp
  rw [diag_smul]
  exact integral_const_mul c _

/-- The integral of the diagonal of the identity. -/
theorem trOp_one : trOp (1 : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) = 1 := by
  unfold trOp
  rw [diag_one, setIntegral_const]
  simp

/-- The integral of the diagonal of an admissible partial translation. -/
theorem trOp_pt {a b s : ℝ} (h : Adm 1 a b s) :
    trOp (pt.{u} a b s) = if s = 0 then ((max (b - a) 0 : ℝ) : ℂ) else 0 := by
  unfold trOp
  rw [diag_pt]
  by_cases hs : s = 0
  · simp only [if_pos hs]
    rw [setIntegral_indicator measurableSet_Ico, setIntegral_const]
    have hsub : Set.Ico (0 : ℝ) 1 ∩ Set.Ico a b = Set.Ico a b := by
      refine Set.inter_eq_right.mpr (fun x hx => ?_)
      exact ⟨le_trans h.1 hx.1, lt_of_lt_of_le hx.2 h.2.1⟩
    rw [hsub, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal']
    simp
  · simp only [if_neg hs]
    exact integral_zero _ _

/-- The integral of the diagonal does not see the order of two admissible partial
translations. -/
theorem trOp_pt_mul_pt {a b s a' b' s' : ℝ} (h : Adm 1 a b s) (h' : Adm 1 a' b' s') :
    trOp (pt.{u} a b s * pt a' b' s') = trOp (pt.{u} a' b' s' * pt a b s) := by
  rw [pt_mul, pt_mul, trOp_pt (h.mul h'), trOp_pt (h'.mul h)]
  by_cases hs : s + s' = 0
  · have hs' : s' + s = 0 := by linarith
    have hs'' : s' = -s := by linarith
    rw [if_pos hs, if_pos hs']
    subst hs''
    have h1 : min b (b' + s) = min b' (b + -s) + s := by
      rw [← min_add_add_right, neg_add_cancel_right, min_comm]
    have h2 : max a (a' + s) = max a' (a + -s) + s := by
      rw [← max_add_add_right, neg_add_cancel_right, max_comm]
    rw [h1, h2, add_sub_add_right_eq_sub]
  · have hs' : ¬ s' + s = 0 := fun h0 => hs (by linarith)
    rw [if_neg hs, if_neg hs']

/-- The integral of the diagonal is tracial on the algebra. -/
theorem trOp_mul_comm {A B : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}} (hA : A ∈ intervalAlg)
    (hB : B ∈ intervalAlg) : trOp (A * B) = trOp (B * A) := by
  have hA' := mem_intervalAlg_iff.mp hA
  have hB' := mem_intervalAlg_iff.mp hB
  refine Submodule.span_induction₂ (p := fun A B _ _ => trOp (A * B) = trOp (B * A))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA' hB'
  · rintro x y (rfl | ⟨a, b, s, h, rfl⟩) (rfl | ⟨a', b', s', h', rfl⟩)
    · rfl
    · rw [one_mul, mul_one]
    · rw [one_mul, mul_one]
    · exact trOp_pt_mul_pt h h'
  · intro y _
    rw [zero_mul, mul_zero]
  · intro x _
    rw [zero_mul, mul_zero]
  · intro x y z hx hy hz h1 h2
    have hx' := mem_intervalAlg_iff.mpr hx
    have hy' := mem_intervalAlg_iff.mpr hy
    have hz' := mem_intervalAlg_iff.mpr hz
    rw [add_mul, mul_add, trOp_add (mul_mem hx' hz') (mul_mem hy' hz'),
      trOp_add (mul_mem hz' hx') (mul_mem hz' hy'), h1, h2]
  · intro x y z hx hy hz h1 h2
    have hx' := mem_intervalAlg_iff.mpr hx
    have hy' := mem_intervalAlg_iff.mpr hy
    have hz' := mem_intervalAlg_iff.mpr hz
    rw [add_mul, mul_add, trOp_add (mul_mem hx' hy') (mul_mem hx' hz'),
      trOp_add (mul_mem hy' hx') (mul_mem hz' hx'), h1, h2]
  · intro r x y _ _ h
    rw [smul_mul_assoc, mul_smul_comm, trOp_smul, trOp_smul, h]
  · intro r x y _ _ h
    rw [smul_mul_assoc, mul_smul_comm, trOp_smul, trOp_smul, h]

/-- The integral of the diagonal sends adjoints to conjugates. -/
theorem trOp_star (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) :
    trOp (star A) = conj (trOp A) := by
  unfold trOp
  rw [diag_star]
  exact integral_conj

/-- The integral of the diagonal of `A⋆ A`. -/
theorem trOp_star_mul_self (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}) :
    trOp (star A * A)
      = ((∫ x in Set.Ico (0 : ℝ) 1, ‖A (delta (point.{u} x))‖ ^ 2 : ℝ) : ℂ) := by
  unfold trOp
  rw [diag_star_mul_self]
  exact integral_ofReal

/-- The squared norms of the images of the basis vectors under an operator of the algebra are
integrable over the unit interval. -/
theorem integrableOn_norm_sq {A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}}
    (hA : A ∈ intervalAlg) :
    IntegrableOn (fun x => ‖A (delta (point.{u} x))‖ ^ 2) (Set.Ico (0 : ℝ) 1) := by
  have h := (integrableOn_diag (mul_mem (star_mem hA) hA)).re
  rw [diag_star_mul_self] at h
  exact h

/-- The integral of the diagonal is bounded with respect to the operator norm. -/
theorem trOp_bound (A : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u})
    {B : GroupL2 Line.{u} →L[ℂ] GroupL2 Line.{u}} (hB : B ∈ intervalAlg) :
    (trOp (star (A * B) * (A * B))).re ≤ ‖A‖ ^ 2 * (trOp (star B * B)).re := by
  rw [trOp_star_mul_self, trOp_star_mul_self, Complex.ofReal_re, Complex.ofReal_re,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => sq_nonneg _))
    ((integrableOn_norm_sq hB).const_mul _) (Filter.Eventually.of_forall (fun x => ?_))
  show ‖(A * B) (delta (point x))‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B (delta (point x))‖ ^ 2
  rw [mul_apply_eq_comp, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

/-- The tracial data of the partial translations of the unit interval: the algebra they
generate, with the integral of the diagonal over the unit interval. -/
noncomputable def intervalData : TracialData (GroupL2 Line.{u}) where
  alg := intervalAlg
  tr :=
    { toFun := fun A => trOp A.1
      map_add' := fun A B => trOp_add A.2 B.2
      map_smul' := fun c A => trOp_smul c A.1 }
  tr_one := trOp_one
  tr_mul_comm := fun A B => trOp_mul_comm A.2 B.2
  tr_star := fun A => trOp_star A.1
  tr_nonneg := fun A => by
    show 0 ≤ trOp (star A.1 * A.1)
    rw [trOp_star_mul_self]
    exact Complex.zero_le_real.mpr (integral_nonneg (fun x => sq_nonneg _))
  tr_bound := fun A B => trOp_bound A.1 B.2

end PartialTranslation
