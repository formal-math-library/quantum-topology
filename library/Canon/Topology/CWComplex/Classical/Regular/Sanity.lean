import Canon.Lemmas.CWComplex.PinnedBag
import Canon.Topology.CWComplex.Classical.Regular
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tests for finite regular cell complexes and strong cellular maps

Examples: finite discrete sets (the point, two points), the interval with its two end points, and
the circle with one vertex and one edge. Properties: compactness, the shape of the skeleta, and
that the line is not a finite complex.
-/

universe u

open Topology

noncomputable section

namespace Topology

section Discrete

variable {X : Type*} [TopologicalSpace X] (D : Set X)

/-- Mathlib's CW structure on a closed discrete set: one `0`-cell per point, nothing else. -/
abbrev discreteCW (hD : IsDiscrete D) (hc : IsClosed D) : CWComplex D :=
  CWComplex.OfDiscreteClosed hD hc

/-- The CW structure on a finite closed discrete set is finite. -/
theorem discreteCW_finite (hD : IsDiscrete D) (hc : IsClosed D) (hf : D.Finite) :
    letI := discreteCW D hD hc; RelCWComplex.Finite D := by
  let _ := discreteCW D hD hc
  have : RelCWComplex.FiniteDimensional D :=
    ⟨Filter.eventually_atTop.2 ⟨1, fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact (inferInstance : IsEmpty PEmpty)⟩⟩
  have : RelCWComplex.FiniteType D :=
    ⟨fun m => by
      cases m with
      | zero => exact hf.to_subtype
      | succ k =>
        exact Finite.intro (n := 0)
          ⟨fun i => PEmpty.elim i, Fin.elim0, fun i => PEmpty.elim i, fun i => Fin.elim0 i⟩⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType D

/-- In the CW structure on a closed discrete set every cell is a point, with empty frontier. -/
theorem discreteCW_cellFrontier_eq (hD : IsDiscrete D) (hc : IsClosed D) :
    letI := discreteCW D hD hc
    ∀ (n : ℕ) (i : RelCWComplex.cell D n), ∃ I : ∀ m, Set (RelCWComplex.cell D m),
      RelCWComplex.cellFrontier n i = ⋃ (m < n) (j ∈ I m), RelCWComplex.closedCell m j := by
  let _ := discreteCW D hD hc
  intro m i
  cases m with
  | zero => exact ⟨fun _ => ∅, by simp [RelCWComplex.cellFrontier_zero_eq_empty]⟩
  | succ k => exact PEmpty.elim i

/-- Every point of a closed discrete set lies in the skeleton of cells of dimension `< k` for
`k ≥ 1`. -/
theorem discreteCW_mem_skeletonLT [T2Space X] (hD : IsDiscrete D) (hc : IsClosed D) {x : X}
    (hx : x ∈ D) {k : ℕ} (hk : 1 ≤ k) :
    letI := discreteCW D hD hc; x ∈ (RelCWComplex.skeletonLT D k : Set X) := by
  let _ := discreteCW D hD hc
  refine RelCWComplex.skeletonLT_mono (Nat.cast_le.2 hk)
    (RelCWComplex.closedCell_subset_skeletonLT (C := D) 0 (⟨x, hx⟩ : D) ?_)
  rw [RelCWComplex.closedCell_zero_eq_singleton]
  rfl

/-- A finite closed discrete subset of `ℝⁿ` as a finite regular cell complex (only `0`-cells). -/
def FiniteRegularCWComplex.ofDiscrete {n : ℕ} (D : Set (Fin n → ℝ)) (hD : IsDiscrete D)
    (hf : D.Finite) : FiniteRegularCWComplex where
  ambientDim := n
  carrier := D
  skeletonLT k := letI := discreteCW D hD hf.isClosed
    (RelCWComplex.skeletonLT D k : Set (Fin n → ℝ))
  exists_cwComplex := ⟨discreteCW D hD hf.isClosed, discreteCW_finite D hD hf.isClosed hf,
    discreteCW_cellFrontier_eq D hD hf.isClosed, fun _ => rfl⟩

end Discrete

namespace FiniteRegularCWComplex

/-- The point `ℝ⁰` with its one `0`-cell. -/
def pointComplex : FiniteRegularCWComplex :=
  ofDiscrete (Set.univ : Set (Fin 0 → ℝ)) Set.subsingleton_of_subsingleton.isDiscrete
    Set.finite_univ

/-- The two points `0, 1` of `ℝ¹`. -/
def twoPoints : Set (Fin 1 → ℝ) := ⋃ b : Bool, {fun _ => if b then 1 else 0}

/-- The points `0, 1` of `ℝ¹` as a complex with two `0`-cells. -/
def twoPointComplex : FiniteRegularCWComplex :=
  ofDiscrete twoPoints
    (IsDiscrete.iUnion (fun _ => Set.subsingleton_singleton.isDiscrete) fun _ => isClosed_singleton)
    (Set.finite_iUnion fun _ => Set.finite_singleton _)

end FiniteRegularCWComplex

namespace RegularInterval

open Set Metric

/-- The endpoints `1` (for `true`) and `-1` (for `false`) of the interval in `ℝ¹`. -/
def endpoint (b : Bool) : Fin 1 → ℝ := fun _ ↦ if b then 1 else -1

/-- On `ℝ¹ = Fin 1 → ℝ` the sup norm is `|x 0|`. -/
theorem norm_fin_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_) ?_
  · rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x 0

/-- A point of `ℝ¹` is determined by its coordinate. -/
theorem ext_fin_one {x y : Fin 1 → ℝ} (h : x 0 = y 0) : x = y :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h

/-- The unit sphere of `ℝ¹` is the pair of endpoints `±1`. -/
theorem mem_sphere_iff {x : Fin 1 → ℝ} : x ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ ∃ b, endpoint b = x := by
  rw [mem_sphere_zero_iff_norm, norm_fin_one]
  constructor
  · intro h
    rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h
    · exact ⟨true, ext_fin_one (by simp [endpoint, h])⟩
    · exact ⟨false, ext_fin_one (by simp [endpoint, h])⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp [endpoint]

/-- The endpoints lie on the unit sphere. -/
theorem endpoint_mem_sphere (b : Bool) : endpoint b ∈ sphere (0 : Fin 1 → ℝ) 1 :=
  mem_sphere_iff.2 ⟨b, rfl⟩

/-- The two endpoints are distinct. -/
theorem endpoint_injective : Function.Injective endpoint := by
  intro a b h
  have h0 := congrFun h 0
  cases a <;> cases b <;> first | rfl | norm_num [endpoint] at h0

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The cells of the interval: two in dimension `0`, one in dimension `1`, none above. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of the interval: the endpoints, and the identity of the ball. -/
def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) (Fin 1 → ℝ)
  | 0, b => PartialEquiv.single ![] (endpoint b)
  | 1, _ => PartialEquiv.ofSet (ball 0 1)
  | _ + 2, i => PEmpty.elim i

/-- The cells of the interval vanish from dimension `2` on. -/
theorem intervalCell_eventually_isEmpty : ∀ᶠ n in Filter.atTop, IsEmpty (intervalCell n) :=
  Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

/-- The interval has finitely many cells in each dimension. -/
theorem intervalCell_finite (n : ℕ) : _root_.Finite (intervalCell n) :=
  match n with
  | 0 => (inferInstance : _root_.Finite Bool)
  | 1 => (inferInstance : _root_.Finite Unit)
  | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1})

/-- An endpoint is not in the open unit ball. -/
theorem endpoint_not_mem_ball (b : Bool) : endpoint b ∉ ball (0 : Fin 1 → ℝ) 1 := fun h ↦
  (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 (endpoint_mem_sphere b))

/-- The standard CW structure on the interval `[-1, 1] ⊆ ℝ¹`: two `0`-cells `±1` and one `1`-cell
whose characteristic map is the identity of the closed ball. -/
@[instance_reducible]
def cw : CWComplex (closedBall (0 : Fin 1 → ℝ) 1) :=
  CWComplex.mkFinite _ intervalCell intervalMap
    (eventually_isEmpty_cell := intervalCell_eventually_isEmpty)
    (finite_cell := intervalCell_finite)
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuousOn_id
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuousOn_id
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun, Set.disjoint_left]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rintro _ ⟨a, -, rfl⟩ ⟨c, -, hc⟩
        refine hne ?_
        have : (i : Bool) = j := endpoint_injective hc.symm
        subst this
        rfl
      · rintro _ ⟨a, -, rfl⟩ ⟨c, hc, hca⟩
        have hca : c = endpoint i := hca
        exact endpoint_not_mem_ball i (hca ▸ hc)
      · exact PEmpty.elim j
      · rintro _ ⟨c, hc, rfl⟩ ⟨a, -, hac⟩
        have hac : endpoint j = c := hac
        exact endpoint_not_mem_ball j (hac ▸ hc)
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        obtain ⟨b, rfl⟩ := mem_sphere_iff.1 hx
        simp only [mem_iUnion, mem_image]
        exact ⟨0, zero_lt_one, (show intervalCell 0 from b), ![], mem_zero_closedBall, rfl⟩
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine subset_antisymm (iUnion_subset fun n ↦ iUnion_subset fun i ↦ ?_) ?_
      · match n, i with
        | 0, b =>
          rintro _ ⟨a, -, rfl⟩
          exact sphere_subset_closedBall (endpoint_mem_sphere b)
        | 1, _ =>
          rintro _ ⟨a, ha, rfl⟩
          exact ha
        | _ + 2, i => exact PEmpty.elim i
      · intro x hx
        exact mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨(show intervalCell 1 from ()), x, hx, rfl⟩⟩)

/-- The CW structure on the interval has finitely many cells. -/
theorem cw_finite :
    letI := cw
    RelCWComplex.Finite (closedBall (0 : Fin 1 → ℝ) 1) := by
  let := cw
  have : RelCWComplex.FiniteDimensional (closedBall (0 : Fin 1 → ℝ) 1) :=
    ⟨intervalCell_eventually_isEmpty⟩
  have : RelCWComplex.FiniteType (closedBall (0 : Fin 1 → ℝ) 1) :=
    ⟨intervalCell_finite⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType _

/-- In the CW structure on the interval the frontier `{±1}` of the `1`-cell is the union of the
two `0`-cells, and the `0`-cells have empty frontier. -/
theorem cw_cellFrontier_eq :
    letI := cw
    ∀ (n : ℕ) (i : RelCWComplex.cell (closedBall (0 : Fin 1 → ℝ) 1) n),
      ∃ I : ∀ m, Set (RelCWComplex.cell (closedBall (0 : Fin 1 → ℝ) 1) m),
        RelCWComplex.cellFrontier n i = ⋃ (m < n) (j ∈ I m), RelCWComplex.closedCell m j := by
  let := cw
  intro n i
  match n, i with
  | 0, _ =>
    exact ⟨fun _ ↦ ∅, by simp [RelCWComplex.cellFrontier_zero_eq_empty]⟩
  | 1, _ =>
    refine ⟨fun _ ↦ univ, ?_⟩
    ext x
    simp only [RelCWComplex.cellFrontier,
      RelCWComplex.closedCell, mem_iUnion, mem_univ, exists_true_left]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, hb⟩ := mem_sphere_iff.1 hy
      exact ⟨0, zero_lt_one, (show intervalCell 0 from b), ![], mem_zero_closedBall, hb⟩
    · rintro ⟨m, hm, j, y, -, rfl⟩
      obtain rfl : m = 0 := by omega
      exact ⟨endpoint j, endpoint_mem_sphere j, rfl⟩
  | _ + 2, i => exact PEmpty.elim i

/-- The interval `[-1, 1] ⊆ ℝ¹` as a finite regular cell complex: two `0`-cells `±1` and one
`1`-cell, with the skeleta of `cw`. -/
def complex : FiniteRegularCWComplex where
  ambientDim := 1
  carrier := closedBall 0 1
  skeletonLT n := letI := cw
    (RelCWComplex.skeletonLT (closedBall (0 : Fin 1 → ℝ) 1) n : Set (Fin 1 → ℝ))
  exists_cwComplex := ⟨cw, cw_finite, cw_cellFrontier_eq, fun _ ↦ rfl⟩

/-- The interval has a `1`-cell, so it is not a discrete complex. -/
theorem nonempty_cell_one :
    letI := cw; Nonempty (RelCWComplex.cell (closedBall (0 : Fin 1 → ℝ) 1) 1) :=
  ⟨(show intervalCell 1 from ())⟩

/-- The skeleton of cells of dimension `< 1` of the interval is the pair of its end points. -/
theorem complex_skeletonLT_one : complex.skeletonLT 1 = Set.range endpoint := by
  let := cw
  show (RelCWComplex.skeletonLT (closedBall (0 : Fin 1 → ℝ) 1) ((1 : ℕ) : ℕ∞) :
    Set (Fin 1 → ℝ)) = _
  rw [RelCWComplex.coe_skeletonLT]
  ext x
  simp only [Set.empty_union, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain rfl : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hm)
    rw [RelCWComplex.closedCell_zero_eq_singleton] at hj
    exact ⟨j, (Set.mem_singleton_iff.1 hj).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨0, by exact_mod_cast zero_lt_one, (show intervalCell 0 from b), ?_⟩
    rw [RelCWComplex.closedCell_zero_eq_singleton]
    rfl

/-- The skeleton of cells of dimension `< 2` of the interval is the whole interval. -/
theorem complex_skeletonLT_two : complex.skeletonLT 2 = closedBall 0 1 := by
  let := cw
  refine subset_antisymm
    (RelCWComplex.skeletonLT (closedBall (0 : Fin 1 → ℝ) 1) ((2 : ℕ) : ℕ∞)).subset_complex
    fun x hx ↦ ?_
  exact RelCWComplex.closedCell_subset_skeletonLT (C := closedBall (0 : Fin 1 → ℝ) 1) 1
    (show intervalCell 1 from ()) ⟨x, hx, rfl⟩

end RegularInterval

namespace RegularCircle

open Set Metric Real

/-- The point of the plane `ℝ²` whose coordinates are the real and imaginary parts of `z`. -/
def ofComplex (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

/-- The complex number `p 0 + p 1 i` of a point `p` of the plane `ℝ²`. -/
def toComplex (p : Fin 2 → ℝ) : ℂ := ⟨p 0, p 1⟩

theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := rfl

theorem ofComplex_toComplex (p : Fin 2 → ℝ) : ofComplex (toComplex p) = p := by
  funext i
  fin_cases i <;> rfl

theorem continuous_ofComplex : Continuous ofComplex :=
  continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im

theorem continuous_toComplex : Continuous toComplex := by
  have h : toComplex = fun p => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [toComplex]
  rw [h]
  fun_prop

/-- The unit circle of the plane `ℝ²`. -/
def circle : Set (Fin 2 → ℝ) := {p | ‖toComplex p‖ = 1}

/-- The base point `(1, 0)` of the circle. -/
def base : Fin 2 → ℝ := ofComplex 1

theorem base_mem_circle : base ∈ circle := by
  show ‖toComplex (ofComplex 1)‖ = 1
  rw [toComplex_ofComplex, norm_one]

/-- A point `x` of `ℝ¹` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- `arg (exp (θ i)) = θ` for `θ` strictly between `-π` and `π`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- A complex number of norm `1` is `exp (arg z · i)`. -/
theorem exp_arg_mul_I_of_norm {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.arg z * Complex.I) = z := by
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- For `z ≠ 1` of norm `1`, the argument of `-z` is not `π`. -/
theorem arg_neg_ne_pi {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : Complex.arg (-z) ≠ π := fun h =>
  h1 <| by
    have := exp_arg_mul_I_of_norm (z := -z) (by rwa [norm_neg])
    rw [h, Complex.exp_pi_mul_I] at this
    simpa using this.symm

/-- The characteristic map of the `1`-cell of the circle: `x ↦ -exp (π x i)`, which wraps the
interval `[-1, 1]` once around the circle and sends both end points to the base point. -/
def wrap (x : Fin 1 → ℝ) : Fin 2 → ℝ := ofComplex (-Complex.exp ((π * x 0 : ℝ) * Complex.I))

theorem wrap_mem_circle (x : Fin 1 → ℝ) : wrap x ∈ circle := by
  show ‖toComplex (ofComplex _)‖ = 1
  rw [toComplex_ofComplex, norm_neg, Complex.norm_exp_ofReal_mul_I]

/-- The end points `±1` of the interval go to the base point. -/
theorem wrap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : wrap x = base := by
  show ofComplex _ = ofComplex 1
  congr 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show ((π * -1 : ℝ) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The characteristic map of the `1`-cell as a partial equivalence between the open interval and
the circle without its base point. -/
def wrapEquiv : PartialEquiv (Fin 1 → ℝ) (Fin 2 → ℝ) where
  toFun := wrap
  invFun p := fun _ => Complex.arg (-toComplex p) / π
  source := ball 0 1
  target := {p | p ∈ circle ∧ p ≠ base}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    refine ⟨wrap_mem_circle x, fun h => ?_⟩
    have h' : -Complex.exp ((π * x 0 : ℝ) * Complex.I) = 1 := by
      have := congrArg toComplex h
      rwa [wrap, base, toComplex_ofComplex, toComplex_ofComplex] at this
    rw [neg_eq_iff_eq_neg] at h'
    have := congrArg Complex.arg h'
    rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      Complex.arg_neg_one] at this
    nlinarith [pi_pos]
  map_target' p hp := by
    rw [mem_ball_fin_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hp.1 ?_)⟩
    intro h
    exact hp.2 (by rw [← ofComplex_toComplex p, h]; rfl)
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i]
    show Complex.arg (-toComplex (ofComplex _)) / π = x 0
    rw [toComplex_ofComplex, neg_neg,
      arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    field_simp [pi_ne_zero]
  right_inv' p hp := by
    show ofComplex (-Complex.exp ((π * (Complex.arg (-toComplex p) / π) : ℝ) * Complex.I)) = p
    rw [mul_div_cancel₀ _ pi_ne_zero, exp_arg_mul_I_of_norm (by rw [norm_neg]; exact hp.1),
      neg_neg, ofComplex_toComplex]

/-- The cells of the circle: one in dimension `0`, one in dimension `1`, none above. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of the circle: the base point, and the wrapping map. -/
def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) (Fin 2 → ℝ)
  | 0, _ => PartialEquiv.single ![] base
  | 1, _ => wrapEquiv
  | _ + 2, i => PEmpty.elim i

/-- The cells of the circle vanish from dimension `2` on. -/
theorem circleCell_eventually_isEmpty : ∀ᶠ n in Filter.atTop, IsEmpty (circleCell n) :=
  Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

/-- The circle has finitely many cells in each dimension. -/
theorem circleCell_finite (n : ℕ) : _root_.Finite (circleCell n) :=
  match n with
  | 0 => (inferInstance : _root_.Finite Unit)
  | 1 => (inferInstance : _root_.Finite Unit)
  | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1})

/-- A point of the unit sphere of `ℝ¹` has coordinate `±1`. -/
theorem abs_eq_one_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    |x 0| = 1 := by
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  exact le_antisymm (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
    (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')

/-- The CW structure on the unit circle of `ℝ²` with one `0`-cell, the base point, and one
`1`-cell, wrapped once around the circle with both end points at the base point. -/
@[instance_reducible]
def cw : CWComplex circle :=
  CWComplex.mkFinite _ circleCell circleMap
    (eventually_isEmpty_cell := circleCell_eventually_isEmpty)
    (finite_cell := circleCell_finite)
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [circleMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine (continuous_ofComplex.comp ?_).continuousOn
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro p hp
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun p : Fin 2 → ℝ ↦ Complex.arg (-toComplex p) / π) p
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_toComplex.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        refine ⟨arg_neg_ne_pi hp.1 fun h ↦ hp.2 ?_, neg_ne_zero.2 fun h ↦ ?_⟩
        · rw [← ofComplex_toComplex p, h]
          rfl
        · have h1 : ‖toComplex p‖ = 1 := hp.1
          rw [h, norm_zero] at h1
          exact zero_ne_one h1
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        exact (wrapEquiv.map_source hb).2 hba
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        exact (wrapEquiv.map_source hb).2 hab.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        simp only [mem_iUnion, mem_image]
        exact ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], RegularInterval.mem_zero_closedBall,
          (wrap_of_abs_eq_one (abs_eq_one_of_mem_sphere hx)).symm⟩
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine subset_antisymm (iUnion_subset fun n ↦ iUnion_subset fun i ↦ ?_) fun p hp ↦ ?_
      · match n, i with
        | 0, _ =>
          rintro _ ⟨a, -, rfl⟩
          exact base_mem_circle
        | 1, _ =>
          rintro _ ⟨a, -, rfl⟩
          exact wrap_mem_circle a
        | _ + 2, i => exact PEmpty.elim i
      · simp only [mem_iUnion, mem_image]
        by_cases h : p = base
        · exact ⟨0, (show circleCell 0 from ()), ![], RegularInterval.mem_zero_closedBall, h.symm⟩
        · exact ⟨1, (show circleCell 1 from ()), wrapEquiv.symm p,
            ball_subset_closedBall (wrapEquiv.map_target ⟨hp, h⟩), wrapEquiv.right_inv ⟨hp, h⟩⟩)

/-- The CW structure on the circle has finitely many cells. -/
theorem cw_finite : letI := cw; RelCWComplex.Finite circle := by
  let := cw
  have : RelCWComplex.FiniteDimensional circle := ⟨circleCell_eventually_isEmpty⟩
  have : RelCWComplex.FiniteType circle := ⟨circleCell_finite⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType _

/-- The frontier of the `1`-cell of the circle is the `0`-cell: the base point. -/
theorem cw_cellFrontier_eq (n : ℕ) (i : circleCell n) :
    letI := cw
    ∃ I : ∀ m, Set (RelCWComplex.cell circle m),
      RelCWComplex.cellFrontier (C := circle) n i =
        ⋃ (m < n) (j ∈ I m), RelCWComplex.closedCell m j := by
  let := cw
  match n, i with
  | 0, _ => exact ⟨fun _ ↦ ∅, by simp [RelCWComplex.cellFrontier_zero_eq_empty]⟩
  | 1, _ =>
    refine ⟨fun _ ↦ univ, ?_⟩
    ext p
    simp only [RelCWComplex.cellFrontier, RelCWComplex.closedCell, mem_iUnion, mem_univ,
      exists_true_left]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], RegularInterval.mem_zero_closedBall,
        (wrap_of_abs_eq_one (abs_eq_one_of_mem_sphere hx)).symm⟩
    · rintro ⟨m, hm, j, y, -, rfl⟩
      obtain rfl : m = 0 := by omega
      refine ⟨fun _ ↦ 1, ?_, wrap_of_abs_eq_one (x := fun _ ↦ 1) abs_one⟩
      rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]
  | _ + 2, i => exact PEmpty.elim i

/-- The unit circle of `ℝ²` as a finite regular cell complex with one `0`-cell and one `1`-cell,
whose two end points are glued to the `0`-cell. -/
def complex : FiniteRegularCWComplex where
  ambientDim := 2
  carrier := circle
  skeletonLT n := letI := cw
    (RelCWComplex.skeletonLT circle n : Set (Fin 2 → ℝ))
  exists_cwComplex := ⟨cw, cw_finite, cw_cellFrontier_eq, fun _ ↦ rfl⟩

/-- The skeleton of cells of dimension `< 1` of the circle is its base point. -/
theorem complex_skeletonLT_one : complex.skeletonLT 1 = {base} := by
  let := cw
  show (RelCWComplex.skeletonLT circle ((1 : ℕ) : ℕ∞) : Set (Fin 2 → ℝ)) = _
  rw [RelCWComplex.coe_skeletonLT]
  ext p
  simp only [Set.empty_union, Set.mem_iUnion]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain rfl : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hm)
    rw [RelCWComplex.closedCell_zero_eq_singleton] at hj
    exact hj
  · intro hp
    obtain rfl : p = base := hp
    refine ⟨0, by exact_mod_cast zero_lt_one, (show circleCell 0 from ()), ?_⟩
    rw [RelCWComplex.closedCell_zero_eq_singleton]
    rfl

/-- The skeleton of cells of dimension `< 2` of the circle is the whole circle. -/
theorem complex_skeletonLT_two : complex.skeletonLT 2 = circle := by
  let := cw
  exact subset_antisymm
    (RelCWComplex.skeletonLT circle ((2 : ℕ) : ℕ∞)).subset_complex fun p hp ↦ by
      by_cases h : p = base
      · exact RelCWComplex.skeletonLT_mono (C := circle) (by exact_mod_cast one_le_two)
          (complex_skeletonLT_one.symm.subset h)
      · exact RelCWComplex.closedCell_subset_skeletonLT (C := circle) 1
          (show circleCell 1 from ()) ⟨wrapEquiv.symm p,
            ball_subset_closedBall (wrapEquiv.map_target ⟨hp, h⟩), wrapEquiv.right_inv ⟨hp, h⟩⟩

/-- The circle is more than its base point: the point `(-1, 0)` lies on it. -/
theorem circle_ne_singleton_base : circle ≠ {base} := fun h ↦ by
  have h0 : wrap 0 ∈ circle := wrap_mem_circle 0
  rw [h, Set.mem_singleton_iff] at h0
  have h1 := congrArg toComplex h0
  rw [wrap, base, toComplex_ofComplex, toComplex_ofComplex] at h1
  norm_num at h1

/-- The characteristic map of the `1`-cell of the circle is not injective on the closed ball: it
sends both end points `±1` to the base point. -/
theorem not_injOn_map_one :
    letI := cw
    ¬ Set.InjOn (RelCWComplex.map (C := circle) 1 (show circleCell 1 from ()))
      (closedBall (0 : Fin 1 → ℝ) 1) := by
  let := cw
  intro h
  have ha : (fun _ ↦ 1 : Fin 1 → ℝ) ∈ closedBall (0 : Fin 1 → ℝ) 1 :=
    mem_closedBall_fin_one.2 (by simp)
  have hb : (fun _ ↦ -1 : Fin 1 → ℝ) ∈ closedBall (0 : Fin 1 → ℝ) 1 :=
    mem_closedBall_fin_one.2 (by simp)
  have hab : wrap (fun _ ↦ 1) = wrap (fun _ ↦ -1) :=
    (wrap_of_abs_eq_one (x := fun _ ↦ 1) abs_one).trans
      (wrap_of_abs_eq_one (x := fun _ ↦ -1) (by simp)).symm
  have := congrFun (h ha hb hab) 0
  norm_num at this

end RegularCircle

namespace FiniteRegularCWComplex

/-- A finite regular complex has finitely many cells in each dimension. -/
theorem finite_cell (X : FiniteRegularCWComplex) (n : ℕ) :
    Finite (RelCWComplex.cell X.carrier n) :=
  RelCWComplex.FiniteType.finite_cell n

/-- The underlying space of a finite regular cell complex is compact: it is the union of its
finitely many closed cells, each the image of a closed ball. -/
theorem isCompact_carrier (X : FiniteRegularCWComplex) : IsCompact X.carrier := by
  have := RelCWComplex.finite_cells_of_finite (C := X.carrier)
  have h : (⋃ p : Σ n, RelCWComplex.cell X.carrier n, RelCWComplex.closedCell p.1 p.2) =
      X.carrier := by
    rw [Set.iUnion_sigma]
    exact CWComplex.union
  rw [← h]
  exact isCompact_iUnion fun p ↦ RelCWComplex.isCompact_closedCell

/-- The whole of `ℝᵈ`, `d ≥ 1`, is not a finite regular cell complex: it is not compact. -/
theorem carrier_ne_univ (X : FiniteRegularCWComplex) (h : X.ambientDim ≠ 0) :
    X.carrier ≠ Set.univ := fun hX ↦ by
  have : Nonempty (Fin X.ambientDim) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero h)
  have := NormedSpace.noncompactSpace ℝ (Fin X.ambientDim → ℝ)
  exact noncompact_univ (Fin X.ambientDim → ℝ) (hX ▸ X.isCompact_carrier)

/-- No cell has dimension `< 0`: the skeleton of index `0` is empty. -/
theorem skeletonLT_zero (X : FiniteRegularCWComplex) : X.skeletonLT 0 = ∅ := by
  rw [← X.skeletonLT_eq 0]
  exact CWComplex.skeletonLT_zero_eq_empty

/-- The skeleta increase with the index. -/
theorem skeletonLT_mono (X : FiniteRegularCWComplex) {m n : ℕ} (h : m ≤ n) :
    X.skeletonLT m ⊆ X.skeletonLT n := by
  rw [← X.skeletonLT_eq m, ← X.skeletonLT_eq n]
  exact RelCWComplex.skeletonLT_mono (by exact_mod_cast h)

/-- Each skeleton lies in the underlying space. -/
theorem skeletonLT_subset_carrier (X : FiniteRegularCWComplex) (n : ℕ) :
    X.skeletonLT n ⊆ X.carrier := by
  rw [← X.skeletonLT_eq n]
  exact (RelCWComplex.skeletonLT X.carrier n).subset_complex

/-- Each skeleton is closed in `ℝᵈ`. -/
theorem isClosed_skeletonLT (X : FiniteRegularCWComplex) (n : ℕ) : IsClosed (X.skeletonLT n) := by
  rw [← X.skeletonLT_eq n]
  exact (RelCWComplex.skeletonLT X.carrier n).closed

/-- A finite complex has finite dimension: from some index on, the skeleton is the whole
underlying space. -/
theorem exists_skeletonLT_eq_carrier (X : FiniteRegularCWComplex) :
    ∃ N : ℕ, ∀ n, N ≤ n → X.skeletonLT n = X.carrier := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := X.carrier) (D := ∅))
  refine ⟨N, fun n hn ↦ subset_antisymm (X.skeletonLT_subset_carrier n) fun x hx ↦ ?_⟩
  rw [← X.skeletonLT_eq n]
  rw [← RelCWComplex.iUnion_skeletonLT_eq_complex (C := X.carrier)] at hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
  obtain ⟨m, -, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 hk
  have hm : m < N := by
    by_contra hlt
    exact (hN m (not_lt.1 hlt)).false j
  exact CWComplex.mem_skeletonLT_iff.2 ⟨m, by exact_mod_cast hm.trans_le hn, j, hj⟩

/-- A finite complex has finitely many `0`-cells: the skeleton of cells of dimension `< 1` is a
finite set of points. -/
theorem finite_skeletonLT_one (X : FiniteRegularCWComplex) : (X.skeletonLT 1).Finite := by
  have h : X.skeletonLT 1 = ⋃ j : RelCWComplex.cell X.carrier 0,
      {(RelCWComplex.map (C := X.carrier) 0 j ![] : Fin X.ambientDim → ℝ)} := by
    rw [← X.skeletonLT_eq 1, Nat.cast_one, ← zero_add (1 : ℕ∞), ← Nat.cast_zero,
      ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, Nat.cast_zero,
      CWComplex.skeletonLT_zero_eq_empty, Set.empty_union]
    exact Set.iUnion_congr fun j ↦ RelCWComplex.closedCell_zero_eq_singleton
  rw [h]
  have := X.finite_cell 0
  exact Set.finite_iUnion fun j ↦ Set.finite_singleton _

/-- The point `ℝ⁰`, with a single `0`-cell, is a finite regular cell complex, and its skeleton of
cells of dimension `< 1` is the whole point. -/
theorem pointComplex_skeletonLT_one :
    pointComplex.ambientDim = 0 ∧ pointComplex.skeletonLT 1 = Set.univ :=
  ⟨rfl, Set.eq_univ_of_forall fun x => discreteCW_mem_skeletonLT (Set.univ : Set (Fin 0 → ℝ))
    Set.subsingleton_of_subsingleton.isDiscrete isClosed_univ (Set.mem_univ x) le_rfl⟩

/-- A finite regular cell complex can have a single vertex and still be more than a point: the
circle with one `0`-cell and one `1`-cell, whose two end points are both the vertex. Were the
characteristic maps asked to be injective on closed balls, a `1`-cell would have two distinct end
points and no such complex would exist. -/
theorem exists_skeletonLT_one_eq_singleton_ne_carrier :
    ∃ X : FiniteRegularCWComplex, (∃ p, X.skeletonLT 1 = {p}) ∧ X.skeletonLT 2 = X.carrier ∧
      X.skeletonLT 1 ≠ X.carrier :=
  ⟨RegularCircle.complex, ⟨_, RegularCircle.complex_skeletonLT_one⟩,
    RegularCircle.complex_skeletonLT_two, fun h ↦
      RegularCircle.circle_ne_singleton_base (h.symm.trans RegularCircle.complex_skeletonLT_one)⟩

/-- The CW structure `cwComplex` is a bare choice whose value does not matter: any CW structure
on the carrier with the skeleta kept in the complex has the same skeleta as the chosen one. -/
theorem skeletonLT_choice_independent (X : FiniteRegularCWComplex) (h : CWComplex X.carrier)
    (hs : ∀ n : ℕ, (letI := h;
      (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ))) = X.skeletonLT n)
    (n : ℕ) :
    (letI := h; (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ))) =
      (letI := X.cwComplex;
        (RelCWComplex.skeletonLT X.carrier n : Set (Fin X.ambientDim → ℝ))) :=
  (hs n).trans (X.skeletonLT_eq n).symm

end FiniteRegularCWComplex

/-! ### A finite CW complex that is not regular

A bag is pinned by its neck to the middle of an edge. The frontier of the `2`-cell is that middle
point, which is a union of no cells: the complex is a finite CW complex and no regular one. -/

namespace PinnedBag

open Set Metric CWPinnedBag

/-- Of a point of the bag that is in the edge only the pin is left. -/
theorem eq_pin {x : Fin 2 → ℝ} (hx : x ∈ closedBall (0 : Fin 2 → ℝ) 1)
    (h : bagMap x ∈ edgeMap '' closedBall 0 1) : bagMap x = pin := by
  obtain ⟨y, -, hy⟩ := h
  refine bagMap_of_norm_eq_one (le_antisymm (mem_closedBall_zero_iff.1 hx) ?_)
  by_contra hlt
  exact bagMap_ne_edgeMap (mem_ball_zero_iff.2 (not_le.1 hlt)) y hy.symm

/-- The finite CW complex `cw` is no finite regular cell complex, whatever cells are drawn in its
skeleta: the frontier of a `2`-cell would be the pin alone, the pin is no vertex, and no closed
`1`-cell is a single point. -/
theorem not_regular :
    letI := cw
    ¬ ∃ h : CWComplex space, letI := h;
      (∀ (n : ℕ) (i : RelCWComplex.cell space n),
        ∃ I : ∀ m, Set (RelCWComplex.cell space m),
          RelCWComplex.cellFrontier n i = ⋃ (m < n) (j ∈ I m), RelCWComplex.closedCell m j) ∧
      ∀ n : ℕ, (RelCWComplex.skeletonLT space n : Set (Fin 3 → ℝ)) =
        (letI := cw; (RelCWComplex.skeletonLT space n : Set (Fin 3 → ℝ))) := by
  rintro ⟨h, hfr, hsk⟩
  let := h
  have h1 := (hsk 1).trans skeletonLT_one
  have h2 := (hsk 2).trans skeletonLT_two
  have h3 := (hsk 3).trans skeletonLT_three
  -- a cell of dimension two
  have hbag : bagMap 0 ∈ space := Or.inr ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  rw [← h3, SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at hbag
  obtain ⟨m, hm, i, hi⟩ := hbag
  obtain rfl : m = 2 := by
    have hm : m < 3 := by exact_mod_cast hm
    by_contra hne
    have hmem : bagMap 0 ∈
        (RelCWComplex.skeletonLT space ((2 : ℕ) : ℕ∞) : Set (Fin 3 → ℝ)) :=
      CWComplex.mem_skeletonLT_iff.2 ⟨m, by exact_mod_cast (by omega : m < 2), i, hi⟩
    rw [h2] at hmem
    obtain ⟨y, -, hy⟩ := hmem
    exact bagMap_ne_edgeMap (mem_ball_self zero_lt_one) y hy.symm
  -- its frontier is the pin
  have hbagclosed : IsClosed (bagMap '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image continuous_bagMap).isClosed
  have hopen : RelCWComplex.openCell 2 i ⊆ bagMap '' closedBall 0 1 := by
    intro p hp
    rcases (RelCWComplex.openCell_subset_complex 2 i hp) with he | hb
    · exact absurd (h2.symm ▸ he : p ∈
          (RelCWComplex.skeletonLT space ((2 : ℕ) : ℕ∞) : Set (Fin 3 → ℝ)))
        ((RelCWComplex.disjoint_skeletonLT_openCell (C := space)
          (n := ((2 : ℕ) : ℕ∞)) (m := 2) (j := i) le_rfl).notMem_of_mem_right hp)
    · exact hb
  have hfront : RelCWComplex.cellFrontier 2 i ⊆ {pin} := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ : p ∈ bagMap '' closedBall 0 1 := by
      refine closure_minimal hopen hbagclosed ?_
      rw [RelCWComplex.closure_openCell_eq_closedCell]
      exact RelCWComplex.cellFrontier_subset_closedCell 2 i hp
    exact eq_pin hx (h2 ▸ RelCWComplex.cellFrontier_subset_skeletonLT 2 i hp)
  have hpin : pin ∈ RelCWComplex.cellFrontier 2 i := by
    have hs : (fun _ => 1 : Fin 2 → ℝ) ∈ sphere (0 : Fin 2 → ℝ) 1 := by
      simp [pi_norm_const]
    have hp := mem_image_of_mem (RelCWComplex.map (C := space) 2 i) hs
    exact hfront hp ▸ hp
  obtain ⟨I, hI⟩ := hfr 2 i
  have hp := hI ▸ hpin
  simp only [mem_iUnion] at hp
  obtain ⟨k, hk, j, hj, hpj⟩ := hp
  have hsub : RelCWComplex.closedCell k j ⊆ ({pin} : Set (Fin 3 → ℝ)) := fun q hq =>
    hfront (hI.symm ▸ mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, hq⟩⟩⟩⟩)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · -- the pin is no vertex
    have hv : pin ∈ (RelCWComplex.skeletonLT space ((1 : ℕ) : ℕ∞) : Set (Fin 3 → ℝ)) :=
      RelCWComplex.closedCell_subset_skeletonLT (C := space) 0 j hpj
    rw [h1] at hv
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hv
    have := congrFun hb 0
    cases b <;> simp [edgeMap, pin, endpoint] at this
  · -- a closed edge has more than one point
    have hball : ∀ t : ℝ, |t| < 1 →
        (fun _ => t : Fin 1 → ℝ) ∈ (RelCWComplex.map (C := space) 1 j).source := by
      intro t ht
      rw [RelCWComplex.source_eq]
      exact RegularCircle.mem_ball_fin_one.2 ht
    have heq : ∀ t : ℝ, |t| < 1 →
        RelCWComplex.map (C := space) 1 j (fun _ => t) = pin := by
      intro t ht
      exact hsub (RelCWComplex.openCell_subset_closedCell 1 j
        ⟨_, RelCWComplex.source_eq (C := space) 1 j ▸ hball t ht, rfl⟩)
    have := congrFun ((RelCWComplex.map (C := space) 1 j).injOn (hball 0 (by norm_num))
      (hball (1 / 2) (by norm_num)) ((heq 0 (by norm_num)).trans (heq _ (by norm_num)).symm)) 0
    norm_num at this

/-- The frontier clause excludes a finite CW complex: with the skeleta of `cw` there is no
finite regular cell complex on the pinned bag. -/
theorem no_finiteRegularCWComplex :
    letI := cw
    RelCWComplex.Finite space ∧ ¬ ∃ X : FiniteRegularCWComplex, ∃ hd : X.ambientDim = 3,
      (hd ▸ X.carrier : Set (Fin 3 → ℝ)) = space ∧
      ∀ n : ℕ, (hd ▸ X.skeletonLT n : Set (Fin 3 → ℝ)) = RelCWComplex.skeletonLT space n := by
  refine ⟨cw_finite, ?_⟩
  rintro ⟨X, hd, hC, hS⟩
  obtain ⟨d, C, S, hX⟩ := X
  obtain rfl : d = 3 := hd
  obtain rfl : C = space := hC
  have hS' : ∀ n : ℕ, S n =
      (letI := cw; (RelCWComplex.skeletonLT space n : Set (Fin 3 → ℝ))) := hS
  obtain ⟨h, -, hfr, hs⟩ := hX
  exact not_regular ⟨h, hfr, fun n => (hs n).trans (hS' n)⟩

end PinnedBag

end Topology
