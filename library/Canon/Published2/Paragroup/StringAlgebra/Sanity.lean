import Canon.Lemmas.Links2.Paragroup.StringAlgebra
import Canon.Published2.Paragroup.StringAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of string algebras

The Dynkin diagram `A₃` and the infinite diagram `A_∞` have string algebras. The strings multiply as
in the source, and the algebras of the levels lie injectively in one another.
-/

namespace Published2.Paragroup.StringGraph.Sanity

open Matrix

/-! ### Examples -/

/-- The path with three vertices, whose middle vertex is odd. -/
def pathThree : BipartiteMultigraph (Fin 3) where
  adj a b := if (a = 1) ≠ (b = 1) then 1 else 0
  adj_comm a b := by revert a b; decide
  side a := decide (a = 1)
  side_ne a b h := by revert a b; decide

theorem isPerronFrobenius_pathThree :
    pathThree.IsPerronFrobenius √2 fun a => if a = 1 then √2 else 1 := by
  refine ⟨by positivity, fun a => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs <;> positivity
  · fin_cases a <;> simp [pathThree, Fin.sum_univ_three]
    norm_num

/-- The strings on `A₃` that start at an end of the diagram. -/
noncomputable def stringThree : StringGraph (Fin 3) :=
  ofPerronFrobenius pathThree isPerronFrobenius_pathThree 0

/-- The infinite diagram `A_∞`: every number is joined to the next one. -/
def halfLine : BipartiteMultigraph ℕ where
  adj m n := if m + 1 = n ∨ n + 1 = m then 1 else 0
  adj_comm m n := by simp only [or_comm]
  side n := decide (n % 2 = 1)
  side_ne m n h := by
    have : m + 1 = n ∨ n + 1 = m := by by_contra h'; exact h (if_neg h')
    simp only [ne_eq, decide_eq_decide]
    omega

/-- The neighbours of a vertex of `A_∞`. -/
def neighbours : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => {n, n + 2}

theorem mem_neighbours (m n : ℕ) (h : halfLine.adj m n ≠ 0) : m ∈ neighbours n := by
  have : m + 1 = n ∨ n + 1 = m := by by_contra h'; exact h (if_neg h')
  cases n <;> simp [neighbours] <;> omega

/-- The strings on `A_∞` that start at its end. The weights `1, 2, 3, …` have the eigenvalue `2`. -/
noncomputable def stringLine : StringGraph ℕ where
  graph := halfLine
  Start n := PLift (n = 0)
  finite_start :=
    have : Subsingleton (Σ n : ℕ, PLift (n = 0)) := ⟨fun ⟨_, ⟨rfl⟩⟩ ⟨_, ⟨rfl⟩⟩ => rfl⟩
    inferInstance
  nonempty_start := ⟨0, ⟨rfl⟩⟩
  finite_edge n := finite_edgeTo halfLine n (neighbours n) fun m => mem_neighbours m n
  weight n := n + 1
  weight_pos n := n.cast_add_one_pos
  eigenvalue := 2
  eigenvalue_pos := two_pos
  sum_weight n := by
    rw [finsum_edgeTo halfLine (fun n => (n : ℝ) + 1) n (neighbours n) fun m => mem_neighbours m n]
    cases n with
    | zero => simp [neighbours, halfLine]; norm_num
    | succ n => simp [neighbours, halfLine]; ring

/-- There is a graph with all weights and the eigenvalue equal to one: a single edge. -/
theorem exists_weight_eq_one :
    ∃ Γ : StringGraph Bool, (∀ v, Γ.weight v = 1) ∧ Γ.eigenvalue = 1 := by
  refine ⟨ofPerronFrobenius (δ := 1) (lam := fun _ => 1)
    ⟨fun a b => if a = b then 0 else 1, by decide, id, fun a b => by revert a b; decide⟩
    ⟨one_pos, fun _ => one_pos, fun v => ?_⟩ true, fun _ => rfl, rfl⟩
  cases v <;> simp

/-! ### Edges and paths -/

/-- The edges that end at a vertex are the directed edges of the graph with this end. -/
def edgeToEquivDart {V : Type} (G : BipartiteMultigraph V) (w : V) :
    EdgeTo G w ≃ {d : G.Dart // d.dst = w} where
  toFun e := ⟨⟨e.source, w, e.index⟩, rfl⟩
  invFun | ⟨⟨v, _, i⟩, rfl⟩ => ⟨v, i⟩
  left_inv _ := rfl
  right_inv | ⟨⟨_, _, _⟩, rfl⟩ => rfl

section General

variable {V : Type} (Γ : StringGraph V)

/-- The paths of length zero are the edges from `⋆`. -/
theorem card_path_zero (v : V) : Fintype.card (Γ.Path 0 v) = Nat.card (Γ.Start v) :=
  StringGraph.card_path_zero Γ v

/-- The number of paths of length `n + 1` to a vertex of a finite graph is the sum of the numbers of
paths of length `n` to its neighbours, with multiplicity. -/
theorem card_path_succ [Fintype V] (n : ℕ) (w : V) :
    Fintype.card (Γ.Path (n + 1) w) = ∑ v, Γ.graph.adj w v * Fintype.card (Γ.Path n v) :=
  StringGraph.card_path_succ Γ n w

/-- There are `2 ^ n` paths of length `2 n + 1` that start at an end of `A₃`, so the algebra of this
level consists of the square matrices with `2 ^ n` rows. -/
theorem card_path_stringThree (n : ℕ) :
    Fintype.card (stringThree.Path (2 * n + 1) 1) = 2 ^ n := by
  have h (a b : Fin 3) : stringThree.graph.adj a b = if (a = 1) ≠ (b = 1) then 1 else 0 := rfl
  have hs (v : Fin 3) : Nat.card (stringThree.Start v) = if v = 0 then 1 else 0 := by
    change Nat.card (PLift (v = 0)) = _
    split_ifs with h
    · simp [h]
    · have : IsEmpty (PLift (v = 0)) := ⟨fun h' => h h'.down⟩
      simp
  induction n with
  | zero => simp [card_path_succ, card_path_zero, h, hs]
  | succ n ih =>
    rw [Nat.mul_succ, card_path_succ]
    simp [card_path_succ _ (2 * n + 1), ih, h, Fin.sum_univ_three, pow_succ, mul_two]

/-! ### Strings -/

/-- The product of two strings. -/
theorem string_mul {n : ℕ} {v : V} (p q p' q' : Γ.Path n v) :
    string p q * string p' q' = if q = p' then string p q' else 0 :=
  string_mul_string p q p' q'

/-- The adjoint of a string. -/
theorem star_string {n : ℕ} {v : V} (p q : Γ.Path n v) : star (string p q) = string q p :=
  StringGraph.star_string p q

/-- A string is the sum of its prolongations by one edge. -/
theorem incl_string {n : ℕ} {v : V} (p q : Γ.Path n v) :
    Γ.incl n (string p q) =
      ∑ e : EdgeTo Γ.graph v, string (.snoc e.rev p : Γ.Path (n + 1) _) (.snoc e.rev q) :=
  StringGraph.incl_string p q

/-- The strings of length `n` span their level. -/
theorem sum_smul_string [Fintype V] {n : ℕ} (x : Γ.Level n) :
    ∑ v, ∑ p : Γ.Path n v, ∑ q : Γ.Path n v, x v p q • string p q = x :=
  StringGraph.sum_smul_string x

/-- The dimension of a level is the number of pairs of paths with a common end. -/
theorem finrank_level [Fintype V] (n : ℕ) :
    Module.finrank ℂ (Γ.Level n) = ∑ v, Fintype.card (Γ.Path n v) ^ 2 := by
  simp [Module.finrank_pi_fintype, Module.finrank_matrix, pow_two]

/-- There are paths of every length, so no level is zero. -/
theorem nontrivial_level (n : ℕ) : Nontrivial (Γ.Level n) :=
  (Γ.ofLevel n).toAlgHom.toRingHom.domain_nontrivial

/-- The coefficient of a pair of paths is that of the two paths prolonged by the same edge. -/
theorem incl_apply (n : ℕ) (x : Γ.Level n) {w : V} (e : EdgeTo Γ.graph w)
    (p q : Γ.Path n e.source) : Γ.incl n x w (.snoc e p) (.snoc e q) = x e.source p q :=
  StringGraph.incl_apply Γ n x e p q

/-! ### The string algebra -/

/-- In the string algebra an element of a level is equal to its image in the next level. -/
theorem ofLevel_incl (n : ℕ) (x : Γ.Level n) : Γ.ofLevel (n + 1) (Γ.incl n x) = Γ.ofLevel n x :=
  StringGraph.ofLevel_incl Γ n x

/-- Every level is a subalgebra of the string algebra. -/
theorem injective_ofLevel (n : ℕ) : Function.Injective (Γ.ofLevel n) :=
  StringGraph.injective_ofLevel Γ n

/-- Every element of the string algebra lies in a level. -/
theorem exists_ofLevel (x : Γ.Alg) : ∃ n y, Γ.ofLevel n y = x :=
  StringGraph.exists_ofLevel Γ x

/-- The string algebra is not zero. -/
theorem nontrivial_alg : Nontrivial Γ.Alg :=
  inferInstance

/-! ### The projections onto the paths from a vertex -/

theorem star_startProj (n : ℕ) (v : V) : star (Γ.startProj n v) = Γ.startProj n v :=
  StringGraph.star_startProj Γ n v

open Classical in
theorem startProj_mul_string {n : ℕ} (u : V) {v : V} (p q : Γ.Path n v) :
    Γ.startProj n u * string p q = if p.entry = u then string p q else 0 :=
  StringGraph.startProj_mul_string u p q

theorem incl_startProj (n : ℕ) (v : V) : Γ.incl n (Γ.startProj n v) = Γ.startProj (n + 1) v :=
  StringGraph.incl_startProj Γ n v

end General

end Published2.Paragroup.StringGraph.Sanity
