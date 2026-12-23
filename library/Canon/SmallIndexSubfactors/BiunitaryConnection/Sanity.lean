/-
Tests for biunitary connections and gauge equivalence.
-/
import Canon.Lemmas.Subfactor.Connection.Basic
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Cells
import Canon.SmallIndexSubfactors.BiunitaryConnection
import Mathlib.Tactic

/-!
# Tests for biunitary connections

* A value of a biunitary connection has absolute value at most one.
* Example: on the four graphs of index two with weights `1` and `√2` the connection is a
  two-by-two Hadamard matrix.
* Non-examples: all values one on the same graphs, the Hadamard matrix with all weights one, and
  both readings with more rows than columns or more columns than rows.
* Example: four graphs that are identity matchings, so that few quadruples are cells.
* Four weights that differ: the product over the middle vertices equals that over the ends.
* A connection between two string graphs, read on its square, is biunitary.
* A square has no cell where one of the four edges is absent.
* Gauge equivalence: it is an equivalence relation that preserves biunitarity; every edge gives
  gauges; absolute values are invariant, and so is the cross ratio that tells the Hadamard matrix
  from the constant one; the phases need not be signs, and a connection need not be equivalent
  to its complex conjugate.
-/

namespace SmallIndexSubfactors.BiunitaryConnectionSanity

open scoped ComplexConjugate

/-- The squared absolute values in a row of the first reading add up to one, so each is at most
one. -/
theorem normSq_le_one {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq U] {G : Square X Y Z U}
    {W : Cells X Y Z U} (h : G.IsBiunitary W) {x : X} {u : U} {z : Z} (y : Y)
    (h1 : G.left x z) (h2 : G.bottom z u) : Complex.normSq (W x u z y) ≤ 1 := by
  have hs := h.sum_Y x u z z h1 h2 h1 h2
  simp only [if_true, Complex.mul_conj] at hs
  have hs' : ∑ y, Complex.normSq (W x u z y) = 1 := by exact_mod_cast hs
  exact hs' ▸ Finset.single_le_sum (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ y)

/-- The four graphs of index two: one vertex in the middle on either side, two at the ends, and
the weight `m` in the middle. -/
def twoSquare (m : ℝ) : Square (Fin 2) (Fin 1) (Fin 1) (Fin 2) where
  top _ _ := true
  left _ _ := true
  right _ _ := true
  bottom _ _ := true
  wX _ := 1
  wY _ := m
  wZ _ := m
  wU _ := 1

/-- The Hadamard values. -/
def hadamard : Cells (Fin 2) (Fin 1) (Fin 1) (Fin 2) :=
  fun x u _ _ => if x = 1 ∧ u = 1 then -1 else 1

/-- Example. With middle weight `√2` the Hadamard values are a biunitary connection. -/
theorem isBiunitary_hadamard : (twoSquare √2).IsBiunitary hadamard := by
  refine ⟨fun x u z y h => absurd rfl h, ?_, ?_, ?_, ?_⟩ <;>
    simp [twoSquare, hadamard, Fin.sum_univ_two, Fin.forall_fin_two,
      apply_ite (starRingEnd ℂ)] <;>
    norm_num

/-- Non-example. All values one are no biunitary connection. -/
theorem not_isBiunitary_one : ¬ (twoSquare √2).IsBiunitary (fun _ _ _ _ => 1) := by
  intro h
  have := h.sum_U 0 0 0 1 rfl rfl rfl rfl
  simp [twoSquare] at this

/-- Non-example. On a square without edges a connection has to vanish. -/
theorem not_isBiunitary_no_cells :
    ¬ (⟨fun _ _ => false, fun _ _ => false, fun _ _ => false, fun _ _ => false, fun _ => 1,
      fun _ => 1, fun _ => 1, fun _ => 1⟩ : Square Unit Unit Unit Unit).IsBiunitary
        (fun _ _ _ _ => 1) := fun h => one_ne_zero (h.eq_zero () () () () (by simp [Square.IsCell]))

/-- Non-example. Without the weights the Hadamard values fail the renormalised reading. -/
theorem not_isBiunitary_hadamard_one : ¬ (twoSquare 1).IsBiunitary hadamard := by
  intro h
  have := h.sum_U 0 0 0 0 rfl rfl rfl rfl
  simp [twoSquare, hadamard] at this

/-- The gauge that puts `-1` on the bottom edge to the second end in `U`. -/
theorem gaugeEq_hadamard_flip :
    GaugeEq hadamard (fun x u _ _ => if x = 0 ∧ u = 1 then -1 else 1) := by
  refine ⟨Sum.elim (Sum.elim (fun _ => 1) (fun p => if p.2 = 1 then -1 else 1)) (fun _ => 1),
    ?_⟩
  funext x u z y
  fin_cases x <;> fin_cases u <;> simp [act, phase, hadamard]

/-- Gauge equivalent values have the same absolute values. -/
theorem norm_eq_of_gaugeEq {X Y Z U : Type} {W W' : Cells X Y Z U} (h : GaugeEq W W') (x : X)
    (u : U) (z : Z) (y : Y) : ‖W' x u z y‖ = ‖W x u z y‖ := by
  obtain ⟨g, rfl⟩ := h
  simp [act, Circle.norm_coe]

/-- Non-example. No gauge turns the Hadamard values into the constant one. -/
theorem not_gaugeEq_hadamard_one : ¬ GaugeEq hadamard (fun _ _ _ _ => 1) := by
  rintro ⟨g, hg⟩
  have h : ∀ x u, (phase g x u 0 0 : ℂ) * hadamard x u 0 0 = 1 := fun x u =>
    congrFun (congrFun (congrFun (congrFun hg x) u) 0) 0
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [phase, Circle.coe_mul, hadamard, zero_ne_one, and_false, false_and, if_false,
    and_self, if_true, mul_one, mul_neg] at h00 h01 h10 h11
  have a := congrArg₂ (· * ·) h01 h10
  have b := congrArg₂ (· * ·) h00 h11
  have : (1 : ℂ) = -1 := by linear_combination -a - b
  norm_num at this

/-- A square of four vertices with the given weights and all four edges. -/
def oneSquare (a b c d : ℝ) : Square Unit Unit Unit Unit where
  top _ _ := true
  left _ _ := true
  right _ _ := true
  bottom _ _ := true
  wX _ := a
  wY _ := b
  wZ _ := c
  wU _ := d

/-- Example. Weights `2`, `3`, `4`, `6`: the ends and the middle have the same product, so one
cell of absolute value one is a biunitary connection. -/
theorem isBiunitary_weights : (oneSquare 2 3 4 6).IsBiunitary (fun _ _ _ _ => Complex.I) := by
  refine ⟨fun x u z y h => absurd rfl h, ?_, ?_, ?_, ?_⟩ <;>
    simp [oneSquare] <;> norm_num

/-- Non-example. Weights whose two products differ admit no such connection. -/
theorem not_isBiunitary_weights : ¬ (oneSquare 1 1 1 2).IsBiunitary (fun _ _ _ _ => 1) := by
  intro h
  have := h.sum_U () () () () rfl rfl rfl rfl
  norm_num [oneSquare] at this

/-- Non-example. A first reading with orthonormal rows and two columns. -/
theorem not_isBiunitary_two_columns :
    ¬ (⟨fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ => 1,
      fun y => if y then 1 else 0, fun _ => 1, fun _ => 1⟩ :
        Square Unit Bool Unit Unit).IsBiunitary (fun _ _ _ y => if y then 1 else 0) := by
  intro h
  have := h.sum_Z () () false false rfl rfl rfl rfl
  simp at this

/-- Non-example. A renormalised reading with one orthonormal row and two columns. -/
theorem not_isBiunitary_two_ends :
    ¬ (⟨fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ => 1,
      fun _ => 2, fun _ => 1, fun _ => 1⟩ : Square Unit Unit Unit Bool).IsBiunitary
        (fun _ _ _ _ => 1) := by
  intro h
  have := h.sum_X () () false true rfl rfl rfl rfl
  simp at this

/-- Non-example. A first reading with orthonormal columns and two rows. -/
theorem not_isBiunitary_two_rows :
    ¬ (⟨fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ => 1,
      fun _ => 1, fun z => if z then 1 else 0, fun _ => 1⟩ :
        Square Unit Unit Bool Unit).IsBiunitary (fun _ _ z _ => if z then 1 else 0) := by
  intro h
  have := h.sum_Y () () false false rfl rfl rfl rfl
  simp at this

/-- Non-example. A renormalised reading with one orthonormal column and two rows. -/
theorem not_isBiunitary_two_starts :
    ¬ (⟨fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ _ => true, fun _ => 1,
      fun _ => 2, fun _ => 1, fun _ => 1⟩ : Square Bool Unit Unit Unit).IsBiunitary
        (fun _ _ _ _ => 1) := by
  intro h
  have := h.sum_U () () false true rfl rfl rfl rfl
  simp at this

/-- Four copies of the identity matching on two points, all weights one. -/
def diagSquare : Square Bool Bool Bool Bool where
  top x y := x == y
  left x z := x == z
  right y u := y == u
  bottom z u := z == u
  wX _ := 1
  wY _ := 1
  wZ _ := 1
  wU _ := 1

/-- Example. On the identity matchings the two cells have the value one, and the unitarity is
asked only between vertices joined by edges. -/
theorem isBiunitary_diag :
    diagSquare.IsBiunitary (fun x u z y => if x = u ∧ x = z ∧ x = y then 1 else 0) := by
  refine ⟨fun x u z y h => if_neg ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [Square.IsCell, diagSquare] at h
  all_goals simp [diagSquare]

/-- Non-example. A path without its top edge bounds no cell. -/
theorem not_isCell_open_top :
    ¬ ({ oneSquare 1 1 1 1 with top := fun _ _ => false }).IsCell () () () () := by
  simp [Square.IsCell, oneSquare]

/-- Non-example. A path without its left, its bottom or its right edge bounds no cell. -/
theorem not_isCell_open_side :
    ¬ ({ oneSquare 1 1 1 1 with left := fun _ _ => false }).IsCell () () () () ∧
      ¬ ({ oneSquare 1 1 1 1 with bottom := fun _ _ => false }).IsCell () () () () ∧
      ¬ ({ oneSquare 1 1 1 1 with right := fun _ _ => false }).IsCell () () () () := by
  simp [Square.IsCell, oneSquare]

/-- Example. The phase of an edge need not be a sign: one cell may be multiplied by `I`. -/
theorem gaugeEq_I :
    GaugeEq (fun _ _ _ _ => 1 : Cells Unit Unit Unit Unit) (fun _ _ _ _ => Complex.I) := by
  refine ⟨Sum.elim (Sum.elim (fun _ => Circle.exp (Real.pi / 2)) (fun _ => 1)) (fun _ => 1), ?_⟩
  funext x u z y
  simp [act, phase, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

/-- Three values one and one value `I`, on two vertices at each end. -/
noncomputable def cornerI : Cells Bool Unit Unit Bool :=
  fun x u _ _ => if x && u then Complex.I else 1

/-- Non-example. A connection need not be gauge equivalent to its complex conjugate: the cross
ratios are `I` and `-I`. -/
theorem not_gaugeEq_conj : ¬ GaugeEq cornerI (fun x u z y => conj (cornerI x u z y)) := by
  rintro ⟨g, hg⟩
  have h : ∀ x u, (phase g x u () () : ℂ) * cornerI x u () () = conj (cornerI x u () ()) :=
    fun x u => congrFun (congrFun (congrFun (congrFun hg x) u) ()) ()
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  simp [phase, cornerI] at h00 h01 h10 h11
  have a := congrArg₂ (· * ·) h01 h10
  have b := congrArg₂ (· * ·) h00 h11
  have : (1 : ℂ) = -1 := by
    linear_combination Complex.I ^ 2 * a - Complex.I * b + 2 * Complex.I_sq
  norm_num at this

/-- Being gauge equivalent is an equivalence relation. -/
theorem gaugeEq_equivalence {X Y Z U : Type} : Equivalence (GaugeEq (X := X) (Y := Y) (Z := Z)
    (U := U)) :=
  ⟨GaugeEq.refl, GaugeEq.symm, GaugeEq.trans⟩

/-- Gauge equivalence preserves biunitarity. -/
theorem isBiunitary_of_gaugeEq {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq U] {G : Square X Y Z U}
    {W W' : Cells X Y Z U} (h : GaugeEq W W') (hW : G.IsBiunitary W) : G.IsBiunitary W' := by
  obtain ⟨g, rfl⟩ := h
  exact hW.act g

/-- A sign on one edge. -/
def edgeSign (a b : Bool) : ℂ := if a && b then -1 else 1

/-- Example. A sign on one edge of each of the four graphs is a gauge; no three graphs would
do. -/
theorem gaugeEq_four_edges :
    GaugeEq (fun _ _ _ _ => 1 : Cells Bool Bool Bool Bool)
      (fun x u z y => edgeSign x y * edgeSign z u * edgeSign x z * edgeSign y u) := by
  let s : Bool × Bool → Circle := fun p => if p.1 && p.2 then -1 else 1
  refine ⟨Sum.elim (Sum.elim s s) (Sum.elim s s), ?_⟩
  funext x u z y
  cases x <;> cases u <;> cases z <;> cases y <;> simp [act, phase, edgeSign, s]

section Link

variable {K L : Subfactor.StringGraph} (γ : Subfactor.Connection K L)

/-- The square of a connection between two string graphs. -/
def squareOf : Square K.V K.V L.V L.V where
  top x y := decide (K.adj x y)
  left x z := decide (∃ e, γ.s e = x ∧ γ.t e = z)
  right y u := decide (∃ e, γ.s e = y ∧ γ.t e = u)
  bottom z u := decide (L.adj z u)
  wX := K.μ
  wY := K.μ
  wZ := L.μ
  wU := L.μ

/-- The values of a connection between two string graphs on the cells of its square. -/
def cellsOf : Cells K.V K.V L.V L.V := fun x u z y =>
  ∑ e, if γ.s e = x ∧ γ.t e = z then
    ∑ e', if γ.s e' = y ∧ γ.t e' = u then γ.W e e' else 0
  else 0

/-- Sums over at most one term multiply term by term. -/
theorem sum_ite_mul_conj_sum_ite {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i j, p i → p j → i = j) (f g : ι → ℂ) :
    (∑ i, if p i then f i else 0) * conj (∑ i, if p i then g i else 0) =
      ∑ i, if p i then f i * conj (g i) else 0 := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    have key : ∀ F : ι → ℂ, (∑ j, if p j then F j else 0) = F i := fun F => by
      rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun hj' => hj (hp j i hj' hi))
        (fun h => absurd (Finset.mem_univ i) h), if_pos hi]
    rw [key, key, key]
  · push Not at h
    simp [h]

/-- For an edge on the left a cell is summed over the edges on the right. -/
theorem cellsOf_left (hs : ∀ e e', γ.s e = γ.s e' → γ.t e = γ.t e' → e = e') (e : γ.E)
    (u : L.V) (y : K.V) : cellsOf γ (γ.s e) u (γ.t e) y =
      ∑ e', if γ.s e' = y ∧ γ.t e' = u then γ.W e e' else 0 := by
  unfold cellsOf
  rw [Finset.sum_eq_single e (fun j _ hj => if_neg fun h => hj (hs j e h.1 h.2))
    (fun h => absurd (Finset.mem_univ e) h), if_pos ⟨rfl, rfl⟩]

/-- For an edge on the right a cell is summed over the edges on the left. -/
theorem cellsOf_right (hs : ∀ e e', γ.s e = γ.s e' → γ.t e = γ.t e' → e = e') (e' : γ.E)
    (x : K.V) (z : L.V) : cellsOf γ x (γ.t e') z (γ.s e') =
      ∑ e, if γ.s e = x ∧ γ.t e = z then γ.W e e' else 0 := by
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single e' (fun j _ hj => if_neg fun h => hj (hs j e' h.1 h.2))
      (fun h => absurd (Finset.mem_univ e') h), if_pos ⟨rfl, rfl⟩]
  · rfl

/-- The two weights that reading from the other side puts on a product of two values. -/
theorem mul_sqrt_flip {a b u y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hy : 0 < y)
    (hz : 0 < z) :
    y * z / (√a * √b) * (√(a * u / (y * z)) * √(b * u / (y * z))) = u := by
  rw [Real.sqrt_div (mul_pos ha hu).le, Real.sqrt_div (mul_pos hb hu).le, Real.sqrt_mul ha.le,
    Real.sqrt_mul hb.le]
  have h1 := Real.mul_self_sqrt (mul_pos hy hz).le
  have h2 := Real.mul_self_sqrt hu.le
  have := (Real.sqrt_pos.2 ha).ne'
  have := (Real.sqrt_pos.2 hb).ne'
  have := (Real.sqrt_pos.2 (mul_pos hy hz)).ne'
  field_simp
  nlinarith [h1, h2]

/-- Link. A connection between two string graphs without double vertical edges is a biunitary
connection on its square, with the same weights. -/
theorem isBiunitary_squareOf (hs : ∀ e e', γ.s e = γ.s e' → γ.t e = γ.t e' → e = e') :
    (squareOf γ).IsBiunitary (cellsOf γ) := by
  have uniq : ∀ x z e e', γ.s e = x ∧ γ.t e = z → γ.s e' = x ∧ γ.t e' = z → e = e' :=
    fun _ _ e e' h h' => hs e e' (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)
  refine ⟨fun x u z y h => ?_, fun x u z z' h1 h2 h3 h4 => ?_, fun x u y y' h1 h2 h3 h4 => ?_,
    fun z y x x' h1 h2 h3 h4 => ?_, fun z y u u' h1 h2 h3 h4 => ?_⟩
  · refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with he
    · refine Finset.sum_eq_zero fun e' _ => ?_
      split_ifs with he'
      · refine γ.W_eq_zero e e' fun ha => h ?_
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨rfl, rfl⟩ := he'
        simp only [squareOf, Square.IsCell, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨e, rfl, rfl⟩, ha.2⟩, ha.1⟩, e', rfl, rfl⟩
      · rfl
    · rfl
  all_goals simp only [squareOf, decide_eq_true_eq] at h1 h2 h3 h4 ⊢
  · obtain ⟨e₁, rfl, rfl⟩ := h1
    obtain ⟨e₂, he, rfl⟩ := h3
    have : ∀ y, cellsOf γ (γ.s e₁) u (γ.t e₁) y * conj (cellsOf γ (γ.s e₁) u (γ.t e₂) y) =
        ∑ e', if γ.s e' = y ∧ γ.t e' = u then γ.W e₁ e' * conj (γ.W e₂ e') else 0 := fun y => by
      rw [cellsOf_left γ hs e₁, ← he, cellsOf_left γ hs e₂, sum_ite_mul_conj_sum_ite _ (uniq y u)]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [γ.unitary_left e₁ e₂ u he.symm h2 h4]
    exact if_congr ⟨fun h => by rw [h], fun h => hs _ _ he.symm h⟩ rfl rfl
  · obtain ⟨e₁, rfl, rfl⟩ := h2
    obtain ⟨e₂, rfl, he⟩ := h4
    have : ∀ z, cellsOf γ x (γ.t e₁) z (γ.s e₁) * conj (cellsOf γ x (γ.t e₁) z (γ.s e₂)) =
        ∑ e, if γ.s e = x ∧ γ.t e = z then γ.W e e₁ * conj (γ.W e e₂) else 0 := fun z => by
      rw [cellsOf_right γ hs e₁, ← he, cellsOf_right γ hs e₂,
        sum_ite_mul_conj_sum_ite _ (uniq x z)]
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ e : γ.E, (∑ z, if γ.s e = x ∧ γ.t e = z then γ.W e e₁ * conj (γ.W e e₂) else 0) =
        if γ.s e = x then conj (γ.W e e₂) * γ.W e e₁ else 0 := fun e => by
      by_cases h : γ.s e = x <;> simp [h, mul_comm]
    simp only [this]
    rw [γ.unitary_right e₂ e₁ x he h3 h1]
    exact if_congr ⟨fun h => by rw [h], fun h => (hs _ _ h he.symm).symm⟩ rfl rfl
  · obtain ⟨e₁, rfl, rfl⟩ := h1
    obtain ⟨e₂, rfl, he⟩ := h3
    set c : ℝ := K.μ y * L.μ (γ.t e₁) / (√(K.μ (γ.s e₁)) * √(K.μ (γ.s e₂))) with hc
    have key : ∀ e', γ.s e' = y → (L.μ (γ.t e') : ℂ) * (γ.W e₁ e' * conj (γ.W e₂ e')) =
        (c : ℂ) * (conj (γ.W e' e₁) * γ.W e' e₂) := fun e' h => by
      have hr : c * (√(K.μ (γ.s e₁) * L.μ (γ.t e') / (K.μ y * L.μ (γ.t e₁))) *
          √(K.μ (γ.s e₂) * L.μ (γ.t e') / (K.μ y * L.μ (γ.t e₁)))) = L.μ (γ.t e') :=
        mul_sqrt_flip (K.μ_pos _) (K.μ_pos _) (L.μ_pos _) (K.μ_pos _) (L.μ_pos _)
      rw [γ.flip e₁ e', γ.flip e₂ e', h, he, map_mul, Complex.conj_conj, Complex.conj_ofReal,
        ← congrArg (fun r : ℝ => (r : ℂ)) hr]
      push_cast
      ring
    have : ∀ u, (L.μ u : ℂ) * (cellsOf γ (γ.s e₁) u (γ.t e₁) y *
        conj (cellsOf γ (γ.s e₂) u (γ.t e₁) y)) =
        ∑ e', if γ.s e' = y ∧ γ.t e' = u then
          (c : ℂ) * (conj (γ.W e' e₁) * γ.W e' e₂) else 0 := fun u => by
      rw [cellsOf_left γ hs e₁, ← he, cellsOf_left γ hs e₂, sum_ite_mul_conj_sum_ite _ (uniq y u),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      split_ifs with h
      · rw [← h.2, key e' h.1]
      · rw [mul_zero]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [ite_and]
    have : ∀ (e' : γ.E) (F : ℂ), (∑ u, if γ.s e' = y then (if γ.t e' = u then F else 0) else 0) =
        if γ.s e' = y then F else 0 := fun e' F => by
      by_cases h : γ.s e' = y <;> simp [h]
    simp only [this]
    rw [Finset.sum_congr rfl fun e' _ => (mul_ite_zero (γ.s e' = y) (c : ℂ) _).symm,
      ← Finset.mul_sum, γ.unitary_right e₁ e₂ y he.symm (K.adj_symm h2) (K.adj_symm h4)]
    by_cases h : e₁ = e₂
    · subst h
      rw [if_pos rfl, if_pos rfl, mul_one, hc, Real.mul_self_sqrt (K.μ_pos _).le]
    · rw [if_neg h, if_neg fun h' => h (hs _ _ h' he.symm), mul_zero]
  · obtain ⟨e₁, rfl, rfl⟩ := h2
    obtain ⟨e₂, he, rfl⟩ := h4
    set c : ℝ := K.μ (γ.s e₁) * L.μ z / (√(L.μ (γ.t e₁)) * √(L.μ (γ.t e₂))) with hc
    have key : ∀ e, γ.t e = z → (K.μ (γ.s e) : ℂ) * (γ.W e e₁ * conj (γ.W e e₂)) =
        (c : ℂ) * (γ.W e₂ e * conj (γ.W e₁ e)) := fun e h => by
      have hr : c * (√(L.μ (γ.t e₂) * K.μ (γ.s e) / (K.μ (γ.s e₁) * L.μ z)) *
          √(L.μ (γ.t e₁) * K.μ (γ.s e) / (K.μ (γ.s e₁) * L.μ z))) = K.μ (γ.s e) := by
        rw [hc, mul_comm (√(L.μ (γ.t e₁)))]
        exact mul_sqrt_flip (L.μ_pos _) (L.μ_pos _) (K.μ_pos _) (K.μ_pos _) (L.μ_pos _)
      rw [γ.flip e e₂, γ.flip e e₁, h, he, map_mul, Complex.conj_conj, Complex.conj_ofReal,
        mul_comm (K.μ (γ.s e)), mul_comm (K.μ (γ.s e)), ← congrArg (fun r : ℝ => (r : ℂ)) hr]
      push_cast
      ring
    have : ∀ x, (K.μ x : ℂ) * (cellsOf γ x (γ.t e₁) z (γ.s e₁) *
        conj (cellsOf γ x (γ.t e₂) z (γ.s e₁))) =
        ∑ e, if γ.s e = x ∧ γ.t e = z then
          (c : ℂ) * (γ.W e₂ e * conj (γ.W e₁ e)) else 0 := fun x => by
      rw [cellsOf_right γ hs e₁, ← he, cellsOf_right γ hs e₂,
        sum_ite_mul_conj_sum_ite _ (uniq x z), Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · rw [← h.1, key e h.2]
      · rw [mul_zero]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun e _ => (mul_ite_zero (γ.t e = z) (c : ℂ) _).symm,
      ← Finset.mul_sum, γ.unitary_left e₂ e₁ z he (L.adj_symm h3) (L.adj_symm h1)]
    by_cases h : e₁ = e₂
    · subst h
      rw [if_pos rfl, if_pos rfl, mul_one, hc, Real.mul_self_sqrt (L.μ_pos _).le]
    · rw [if_neg (Ne.symm h), if_neg fun h' => h (hs _ _ he.symm h'), mul_zero]

end Link

end SmallIndexSubfactors.BiunitaryConnectionSanity
