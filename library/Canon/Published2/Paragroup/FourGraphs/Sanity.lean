import Canon.Published2.Paragroup.FourGraphs
import Canon.Lemmas.Links2.Paragroup.Gauge
import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.Lemmas.Links2.Paragroup.VerticalSum
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Tests of four graphs and biunitary connections

The Dynkin diagram `A₃` on all four sides of the square carries the biunitary connection of the
subfactor of index two. A biunitary connection forces equal numbers of paths around the square and
the Perron–Frobenius condition for the vertical edges, and gauges preserve biunitarity.
-/

namespace Published2.Paragroup.FourGraphs.Sanity

open scoped ComplexConjugate Matrix

/-! ### The Dynkin diagram `A₃` on all four sides -/

/-- The path with three vertices; its middle vertex lies on the given side. -/
def pathThree (s : Bool) : BipartiteMultigraph (Fin 3) where
  adj a b := if (a = 1) ≠ (b = 1) then 1 else 0
  adj_comm a b := by revert a b; decide
  side a := if a = 1 then s else !s
  side_ne a b h := by revert a b s; decide

/-- The weights `1`, `√2`, `1` of the path with three vertices. -/
noncomputable def weightThree (a : Fin 3) : ℝ := if a = 1 then √2 else 1

theorem weightThree_pos (a : Fin 3) : 0 < weightThree a := by
  unfold weightThree; split_ifs <;> positivity

/-- The Dynkin diagram `A₃` on all four sides: `V₀` and `V₃` have two vertices, `V₁` and `V₂`
one. -/
noncomputable def squareThree : FourGraphs (Fin 3) (Fin 3) where
  upper := pathThree true
  lower := pathThree false
  Edge a c := Fin (if (a = 1) ≠ (c = 1) then 1 else 0)
  side_eq a c e := by
    have h := e.pos
    revert a c; decide
  upperWeight := weightThree
  lowerWeight := weightThree
  upperWeight_pos := weightThree_pos
  lowerWeight_pos := weightThree_pos

/-- The four graphs `A₃` have no multiple edges. -/
theorem isSimple_squareThree : squareThree.IsSimple where
  upper a b := by revert a b; decide
  lower c d := by revert c d; decide
  vertical a c := (Fintype.card_fin _).trans_le (by revert a c; decide)

theorem card_edge_squareThree (a c : Fin 3) :
    Fintype.card (squareThree.Edge a c) = if (a = 1) ≠ (c = 1) then 1 else 0 :=
  Fintype.card_fin _

theorem isPerronFrobenius_pathThree (s : Bool) :
    (pathThree s).IsPerronFrobenius √2 weightThree := by
  refine ⟨by positivity, weightThree_pos, fun a => ?_⟩
  fin_cases a <;> simp [pathThree, weightThree, Fin.sum_univ_three]
  norm_num

/-- The weights of `A₃` satisfy the Perron–Frobenius condition for all four graphs. -/
theorem isPerronFrobenius_squareThree : squareThree.IsPerronFrobenius √2 √2 where
  upper := isPerronFrobenius_pathThree true
  lower := isPerronFrobenius_pathThree false
  sum_lowerWeight a := by
    simp only [card_edge_squareThree]
    fin_cases a <;> simp [squareThree, weightThree, Fin.sum_univ_three]
    norm_num
  sum_upperWeight a := by
    simp only [card_edge_squareThree]
    fin_cases a <;> simp [squareThree, weightThree, Fin.sum_univ_three]
    norm_num

/-- No other pair of factors does. -/
theorem eq_of_isPerronFrobenius_squareThree {β d : ℝ} (h : squareThree.IsPerronFrobenius β d) :
    β = √2 ∧ d = √2 := by
  have h1 := h.upper.2.2 0
  have h2 := h.sum_lowerWeight 0
  simp only [card_edge_squareThree] at h2
  simp [squareThree, pathThree, weightThree, Fin.sum_univ_three] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- The values of the connection on `A₃` as a function of the corners of a cell: a sign for the
cells with left edge from `V₀` to `V₂`, and the sign over `√2` for the mirrored ones. -/
noncomputable def cornerThree (a b c d : Fin 3) : ℂ :=
  if a = 1 then (if b = 2 ∧ c = 2 then -1 else 1) * (√2 : ℝ)⁻¹
  else if a = 2 ∧ d = 2 then -1 else 1

/-- The connection on the four graphs `A₃`. -/
noncomputable def connectionThree : squareThree.Connection :=
  fun a b c d _ _ _ _ => cornerThree a b c d

theorem sqrtTwo_sq : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num

/-- The connection on the four graphs `A₃` is biunitary. -/
theorem isBiunitary_connectionThree : connectionThree.IsBiunitary := by
  refine isBiunitary_of_corners isSimple_squareThree _ cornerThree (fun _ _ _ _ _ _ _ _ => rfl)
    ?_ ?_ ?_
  · intro a d c c' h h'
    simp only [card_edge_squareThree] at h h' ⊢
    fin_cases a <;> fin_cases d <;> fin_cases c <;> fin_cases c' <;>
      simp_all [squareThree, pathThree, cornerThree, Fin.sum_univ_three, sqrtTwo_sq] <;> norm_num
  · intro a d b b' h h'
    simp only [card_edge_squareThree] at h h' ⊢
    fin_cases a <;> fin_cases d <;> fin_cases b <;> fin_cases b' <;>
      simp_all [squareThree, pathThree, cornerThree, Fin.sum_univ_three, sqrtTwo_sq] <;> norm_num
  · intro a b c d h
    simp only [card_edge_squareThree] at h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all [squareThree, pathThree, cornerThree, weightThree]

/-- The value one on all cells with left edge from `V₀` to `V₂`, extended by renormalisation, is not
biunitary: the mirrored cells have proportional rows. -/
theorem not_isBiunitary_one : ¬ Connection.IsBiunitary (Γ := squareThree)
    fun a _ _ _ _ _ _ _ => if a = 1 then ((√2 : ℝ) : ℂ)⁻¹ else 1 := by
  intro h
  have key := congrFun₂ (h.block_mul_conjTranspose 1 1)
    ⟨0, (⟨0, by decide⟩ : Fin _), ⟨0, by decide⟩⟩ ⟨2, (⟨0, by decide⟩ : Fin _), ⟨0, by decide⟩⟩
  rw [block_mul_conjTranspose_apply _ (fun a _ _ _ => if a = 1 then ((√2 : ℝ) : ℂ)⁻¹ else 1)
    fun _ _ _ _ _ _ _ _ => rfl, Matrix.one_apply_ne (by simp)] at key
  simp only [card_edge_squareThree] at key
  simp [squareThree, pathThree, Fin.sum_univ_three, sqrtTwo_sq] at key

/-! ### The four graphs and their weights -/

/-- Any positive weights can be put on the vertices. -/
theorem exists_weight (p q : Bool → ℝ) (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) :
    ∃ Γ : FourGraphs Bool Bool, Γ.upperWeight = p ∧ Γ.lowerWeight = q :=
  ⟨{ upper := ⟨fun _ _ => 0, fun _ _ => rfl, id, fun _ _ h => absurd rfl h⟩
     lower := ⟨fun _ _ => 0, fun _ _ => rfl, id, fun _ _ h => absurd rfl h⟩
     Edge := fun _ _ => Empty
     side_eq := fun _ _ e => e.elim
     upperWeight := p, lowerWeight := q, upperWeight_pos := hp, lowerWeight_pos := hq }, rfl, rfl⟩

/-- No vertical edge joins `V₀` to `V₃` or `V₁` to `V₂`. -/
theorem isEmpty_edge (Γ : FourGraphs Bool Bool) (v w : Bool)
    (h : Γ.upper.side v ≠ Γ.lower.side w) : IsEmpty (Γ.Edge v w) :=
  ⟨fun e => h (Γ.side_eq v w e)⟩

/-- When the upper graph or the lower graph is a single vertex, no weights satisfy the
Perron–Frobenius condition. -/
theorem not_isPerronFrobenius_unit (β d : ℝ) :
    (∀ Γ : FourGraphs Unit Bool, ¬ Γ.IsPerronFrobenius β d) ∧
      ∀ Γ : FourGraphs Bool Unit, ¬ Γ.IsPerronFrobenius β d := by
  have key : ∀ (G : BipartiteMultigraph Unit) (μ : Unit → ℝ), ¬ G.IsPerronFrobenius β μ := by
    rintro G μ ⟨hβ, hμ, h⟩
    have h0 : G.adj () () = 0 := by
      by_contra hne
      exact G.side_ne () () hne rfl
    have h1 := h ()
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, h0, Nat.cast_zero,
      zero_mul] at h1
    exact (mul_pos hβ (hμ ())).ne h1
  exact ⟨fun Γ h => key _ _ h.upper, fun Γ h => key _ _ h.lower⟩

/-! ### Properties of biunitary connections -/

section General

variable {V W : Type} {Γ : FourGraphs V W}

/-- The blocks of a multiple of a connection. -/
theorem block_smul (z : ℂ) (α : Γ.Connection) (a : V) (d : W) :
    Connection.block (fun _ _ _ _ k m n l => z * α k m n l) a d = z • α.block a d :=
  rfl

open scoped Classical in
/-- The values of a connection on the cells with two given opposite corners are any complex
numbers. -/
theorem exists_block_eq (a : V) (d : W) (M : Matrix (Σ c, Γ.Edge a c × Fin (Γ.lower.adj c d))
    (Σ b, Fin (Γ.upper.adj a b) × Γ.Edge b d) ℂ) : ∃ α : Γ.Connection, α.block a d = M :=
  ⟨fun a' b c d' k m n l => if h : a' = a ∧ d' = d then
      M ⟨c, h.1 ▸ m, h.2 ▸ l⟩ ⟨b, h.1 ▸ k, h.2 ▸ n⟩ else 0,
    Matrix.ext fun _ _ => dif_pos ⟨rfl, rfl⟩⟩

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {α : Γ.Connection}

/-- Four graphs with a biunitary connection have equally many paths either way around the square,
between any two opposite corners. -/
theorem card_paths_eq (h : α.IsBiunitary) (a : V) (d : W) :
    ∑ c, Fintype.card (Γ.Edge a c) * Γ.lower.adj c d =
      ∑ b, Γ.upper.adj a b * Fintype.card (Γ.Edge b d) := by
  have key := Matrix.square_of_invertible _ _ (h.block_mul_conjTranspose a d)
    (h.conjTranspose_mul_block a d)
  simpa [Fintype.card_sigma] using key

/-- Unitarity as the source writes it: the values of the cells with upper edge `k` and right edge
`n` against those with `k'` and `n'` and the same corners `a` and `d`. -/
theorem sum_conj_mul (h : α.IsBiunitary) {a b b' : V} {d : W} (k : Fin (Γ.upper.adj a b))
    (n : Γ.Edge b d) (k' : Fin (Γ.upper.adj a b')) (n' : Γ.Edge b' d) :
    ∑ c, ∑ m : Γ.Edge a c, ∑ l, conj (α k m n l) * α k' m n' l =
      if (⟨b, k, n⟩ : Σ b, Fin (Γ.upper.adj a b) × Γ.Edge b d) = ⟨b', k', n'⟩ then 1 else 0 := by
  have key := congrFun₂ (h.conjTranspose_mul_block a d) ⟨b, k, n⟩ ⟨b', k', n'⟩
  rw [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_sigma] at key
  rw [← key]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- Mirroring a cell twice gives its value back. -/
theorem mirror_mirror (h : α.IsBiunitary) {a b : V} {c d : W} (k : Fin (Γ.upper.adj a b))
    (m : Γ.Edge a c) (n : Γ.Edge b d) (l : Fin (Γ.lower.adj c d)) :
    Complex.normSq (α (k.cast (Γ.upper.adj_comm a b)) n m (l.cast (Γ.lower.adj_comm c d))) *
      (Γ.upperWeight b * Γ.lowerWeight c) =
      Complex.normSq (α k m n l) * (Γ.upperWeight a * Γ.lowerWeight d) := by
  have ha := Γ.upperWeight_pos a
  have hb := Γ.upperWeight_pos b
  have hc := Γ.lowerWeight_pos c
  have hd := Γ.lowerWeight_pos d
  rw [h.renormalization, map_mul, Complex.normSq_conj, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity)]
  field_simp

/-- Over a connected upper graph, a biunitary connection forces the Perron–Frobenius condition for
the vertical edges. -/
theorem exists_sum_lowerWeight_eq (h : α.IsBiunitary) (hc : Γ.upper.simpleGraph.Connected) :
    ∃ d, ∀ v, ∑ w, Fintype.card (Γ.Edge v w) * Γ.lowerWeight w = d * Γ.upperWeight v := by
  obtain ⟨v₀⟩ := hc.nonempty
  refine ⟨(∑ w, Fintype.card (Γ.Edge v₀ w) * Γ.lowerWeight w) / Γ.upperWeight v₀, fun v => ?_⟩
  have h0 := (Γ.upperWeight_pos v₀).ne'
  obtain ⟨p⟩ := hc.preconnected v₀ v
  have : ∀ {v w : V}, Γ.upper.simpleGraph.Walk v w →
      Γ.upperWeight w * ∑ c, Fintype.card (Γ.Edge v c) * Γ.lowerWeight c =
        Γ.upperWeight v * ∑ c, Fintype.card (Γ.Edge w c) * Γ.lowerWeight c := by
    intro v w p
    induction p with
    | nil => rfl
    | @cons u v w hadj _ ih =>
      have hv := (Γ.upperWeight_pos v).ne'
      have hk := h.mul_sum_lowerWeight (⟨0, Nat.pos_of_ne_zero hadj⟩ : Fin (Γ.upper.adj u v))
      apply mul_left_cancel₀ hv
      calc _ = Γ.upperWeight w * (Γ.upperWeight v *
            ∑ c, Fintype.card (Γ.Edge u c) * Γ.lowerWeight c) := by ring
        _ = Γ.upperWeight u * (Γ.upperWeight w *
            ∑ c, Fintype.card (Γ.Edge v c) * Γ.lowerWeight c) := by rw [hk]; ring
        _ = _ := by rw [ih]; ring
  rw [div_mul_eq_mul_div, eq_div_iff h0, mul_comm, mul_comm _ (Γ.upperWeight v)]
  exact (this p).symm

/-! ### Gauges -/

/-- A gauge carries biunitary connections to biunitary connections. -/
theorem isBiunitary_act (u : Γ.Gauge) (h : α.IsBiunitary) : (u.act α).IsBiunitary :=
  u.isBiunitary_act h

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- A gauge that multiplies every edge by a phase multiplies a cell by the phases of its upper and
right edges and the conjugate phases of its left and lower edges. -/
theorem act_of_phases (u : Γ.Gauge) (p : V → V → ℂ) (q : W → W → ℂ) (z : V → W → ℂ)
    (hp : ∀ a b, (u.upper a b).1 = p a b • 1) (hq : ∀ c d, (u.lower c d).1 = q c d • 1)
    (hz : ∀ a c, (u.vertical a c).1 = z a c • 1) {a b : V} {c d : W} (k : Fin (Γ.upper.adj a b))
    (m : Γ.Edge a c) (n : Γ.Edge b d) (l : Fin (Γ.lower.adj c d)) :
    u.act α k m n l = conj (z a c) * conj (q c d) * p a b * z b d * α k m n l := by
  unfold Gauge.act
  rw [Finset.sum_eq_single k, Finset.sum_eq_single m, Finset.sum_eq_single n,
    Finset.sum_eq_single l]
  · simp only [hp, hq, hz, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  all_goals simp +contextual [hp, hq, hz, Matrix.smul_apply, Matrix.one_apply]

end General

end Published2.Paragroup.FourGraphs.Sanity
