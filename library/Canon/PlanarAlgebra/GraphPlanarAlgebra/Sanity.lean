/-
Tests of graph planar algebras.
-/
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Witnesses.HalfForm.Rescale
import Canon.PlanarAlgebra.Shaded.Subfactor
import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.Norm
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Pi

/-!
# Tests of graph planar algebras

Values of the state sum on small graphs: loops, arcs, the product of one-boxes, the adjoint.  The
operations are compared with those of Jones and Penneys, who draw half of the points of every disc
on its bottom edge.
-/

namespace BipartiteMultigraph.Sanity

open ShadedPlanar
open scoped ComplexConjugate

/-- Two vertices joined by `m` edges. -/
def segment (m : ℕ) : BipartiteMultigraph Bool where
  adj a b := if a = b then 0 else m
  adj_comm a b := by cases a <;> cases b <;> rfl
  side a := a
  side_ne a b h hab := h (if_pos hab)

/-- The path with three vertices, the middle one on the side `-`. -/
def path3 : BipartiteMultigraph (Fin 3) where
  adj a b := if (a = 1) ≠ (b = 1) then 1 else 0
  adj_comm a b := by revert a b; decide
  side a := a = 1
  side_ne a b h := by revert a b; decide

theorem simpleGraph_segment_adj : (segment 1).simpleGraph.Adj false true := by
  show (segment 1).adj false true ≠ 0
  decide

theorem simpleGraph_segment_not_adj : ¬ (segment 1).simpleGraph.Adj false false := fun h => h rfl

theorem simpleGraph_no_edge : ¬ (segment 0).simpleGraph.Adj false true := fun h => h rfl

theorem simpleGraph_isBipartite {V : Type} (G : BipartiteMultigraph V) :
    Nonempty (G.simpleGraph.Coloring Bool) :=
  ⟨SimpleGraph.Coloring.mk G.side fun {v w} h => G.side_ne v w h⟩

theorem segment_connected : (segment 2).simpleGraph.Connected := by
  have h : (segment 2).simpleGraph.Adj false true := by
    show (segment 2).adj false true ≠ 0
    decide
  refine ⟨fun a b => ?_⟩
  cases a <;> cases b
  · rfl
  · exact h.reachable
  · exact h.reachable.symm
  · rfl

/-- No edge joins vertices of one side. -/
theorem adj_eq_zero_of_side_eq (G : BipartiteMultigraph Bool) (v w : Bool)
    (h : G.side v = G.side w) : G.adj v w = 0 :=
  by_contra fun hne => G.side_ne v w hne h

/-- A triangle is not bipartite. -/
theorem no_triangle :
    ¬ ∃ G : BipartiteMultigraph (Fin 3), ∀ v w, v ≠ w → G.adj v w = 1 := by
  rintro ⟨G, h⟩
  have e : ∀ v w, v ≠ w → G.side v ≠ G.side w := fun v w hne =>
    G.side_ne v w (by rw [h v w hne]; exact Nat.one_ne_zero)
  have h01 := e 0 1 (by decide)
  have h02 := e 0 2 (by decide)
  have h12 := e 1 2 (by decide)
  revert h01 h02 h12
  cases G.side 0 <;> cases G.side 1 <;> cases G.side 2 <;> simp

/-! ### Perron–Frobenius pairs -/

theorem isPerronFrobenius_segment : (segment 2).IsPerronFrobenius 2 1 := by
  refine ⟨two_pos, fun _ => one_pos, fun v => ?_⟩
  cases v <;> simp [segment]

theorem exists_isPerronFrobenius :
    ∃ (G : BipartiteMultigraph Bool) (δ : ℝ) (lam : Bool → ℝ), G.IsPerronFrobenius δ lam :=
  ⟨segment 2, 2, 1, isPerronFrobenius_segment⟩

theorem not_isPerronFrobenius_segment_eigenvalue : ¬ (segment 2).IsPerronFrobenius 1 1 := by
  rintro ⟨-, -, h⟩
  have := h false
  simp [segment] at this

theorem not_isPerronFrobenius_signed :
    ¬ (segment 2).IsPerronFrobenius (-2) (fun a => if a then 1 else -1) :=
  fun h => absurd h.1 (by norm_num)

theorem not_isPerronFrobenius_zero_vector : ¬ (segment 2).IsPerronFrobenius 2 0 :=
  fun h => lt_irrefl (0 : ℝ) (h.2.1 false)

theorem isPerronFrobenius_path3 :
    path3.IsPerronFrobenius (Real.sqrt 2) ![1, Real.sqrt 2, 1] := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by positivity, fun v => ?_, fun v => ?_⟩
  · fin_cases v <;> simp
  · fin_cases v <;> simp [path3, Fin.sum_univ_three]
    linarith

/-! ### Paths and loops -/

/-- The `i`-th edge of `segment 2` from `false` to `true`. -/
def edge {m : ℕ} (i : Fin m) : (segment m).Dart :=
  ⟨false, true, i⟩

theorem rev_edge (i : Fin 2) : (edge i).rev = ⟨true, false, i⟩ := rfl

theorem edge_injective {m : ℕ} {i j : Fin m} (h : edge i = edge j) : i = j := by
  cases h
  rfl

/-- The loop out along the edge `i` and back along the edge `j`. -/
def roundTrip {m : ℕ} (i j : Fin m) : (segment m).Loop (false, 1) :=
  ⟨(false, [edge i, (edge j).rev]), rfl, rfl, rfl, rfl, rfl⟩

/-- The loop of length zero at a vertex. -/
def point (m : ℕ) (a : Bool) : (segment m).Loop (a, 0) :=
  ⟨(a, []), rfl, rfl, rfl⟩

theorem not_isLoop_other_side (i : Fin 2) :
    ¬ (segment 2).IsLoop (true, 1) (false, [edge i, (edge i).rev]) :=
  fun h => Bool.false_ne_true h.1

theorem not_isLoop_open (i : Fin 2) : ¬ (segment 2).IsLoop (false, 1) (false, [edge i, edge i]) :=
  fun h => Bool.false_ne_true h.2.2.2.1

/-- A loop never leaves twice along the same edge from its base point. -/
theorem not_isLoop_twice (G : BipartiteMultigraph Bool) (d : G.Dart) :
    ¬ G.IsLoop (G.side d.src, 1) (d.src, [d, d]) := fun h =>
  G.side_ne d.src d.dst (Nat.pos_iff_ne_zero.1 d.index.pos) (congrArg G.side h.2.2.2.1)

/-- The empty path at a vertex is a loop of the colour of this vertex only. -/
theorem not_isLoop_point_other_side (G : BipartiteMultigraph Bool) (v : Bool) :
    ¬ G.IsLoop (!G.side v, 0) (v, []) := fun h => by
  simpa using h.1

theorem not_isLoop_length (i : Fin 2) :
    ¬ (segment 2).IsLoop (false, 2) (false, [edge i, (edge i).rev]) :=
  fun h => absurd h.2.1 (by simp)

theorem roundTrip_injective {i j k l : Fin 2} (h : roundTrip i j = roundTrip k l) :
    i = k ∧ j = l := by
  have h' : [edge i, (edge j).rev] = [edge k, (edge l).rev] := congrArg (fun r => r.1.2) h
  simp only [List.cons.injEq, and_true] at h'
  exact ⟨edge_injective h'.1,
    edge_injective (by simpa [Dart.rev_rev] using congrArg Dart.rev h'.2)⟩

theorem exists_loop : ∃ G : BipartiteMultigraph Bool, Nonempty (G.Loop (false, 1)) :=
  ⟨segment 2, ⟨roundTrip 0 0⟩⟩

theorem reverse_roundTrip (i j : Fin 2) : (roundTrip i j).reverse = roundTrip j i := rfl

/-- Parallel edges are different darts. -/
theorem exists_parallel_darts :
    ∃ (G : BipartiteMultigraph Bool) (d e : G.Dart), d ≠ e ∧ d.src = e.src ∧ d.dst = e.dst :=
  ⟨segment 2, edge 0, edge 1, fun h => absurd (edge_injective h) (by decide), rfl, rfl⟩

/-- Where one edge joins two vertices there is one dart in each direction. -/
theorem dart_eq_of_adj_le_one :
    ∀ (G : BipartiteMultigraph Bool) (d e : G.Dart),
      d.src = e.src → d.dst = e.dst → G.adj d.src d.dst ≤ 1 → d = e := by
  rintro G ⟨a, b, i⟩ ⟨a', b', j⟩ hs ht hle
  dsimp only at hs ht hle
  subst hs ht
  obtain rfl : i = j := Fin.ext (by omega)
  rfl

/-! ### Values of the state sum -/

/-- Weight one at `false`, four at `true`. -/
def weight : Bool → ℝ := fun a => bif a then 4 else 1

theorem weight_pos (a : Bool) : 0 < weight a := by
  cases a <;> simp [weight]

/-- A loop in a region of shading `s`. -/
def loopPicture (s : Bool) : Picture (Empty.elim : Empty → Colour) (s, 0) :=
  ⟨[Slice.min 0, Slice.max 0], by cases s <;> decide, List.nodup_nil, nofun⟩

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]

/-- The weights one and four form a spin vector. -/
theorem isSpinVector_weight : IsSpinVector weight :=
  weight_pos

/-- A vector with a zero entry is no spin vector. -/
theorem not_isSpinVector_indicator : ¬ IsSpinVector fun a : Bool => if a then (1 : ℝ) else 0 :=
  fun h => lt_irrefl (0 : ℝ) (h false)

theorem act_empty (s : Bool) :
    ((segment 1).planarAlgebra weight weight_pos).empty s (point 1 s) = 1 := rfl

theorem sum_segment {M : Type} [AddCommMonoid M] {m : ℕ}
    (f : (Σ w : Bool, Fin ((segment m).adj false w)) → M) :
    ∑ e, f e = ∑ i : Fin m, f ⟨true, i⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  refine (congrArg (_ + ·) (Finset.sum_eq_zero fun i _ => Fin.elim0 i)).trans ?_
  exact add_zero _

theorem sum_segment_true {M : Type} [AddCommMonoid M] {m : ℕ}
    (f : (Σ w : Bool, Fin ((segment m).adj true w)) → M) :
    ∑ e, f e = ∑ i : Fin m, f ⟨false, i⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  refine (congrArg (· + _) (Finset.sum_eq_zero fun i _ => Fin.elim0 i)).trans ?_
  exact zero_add _

theorem act_loop :
    ((segment 1).planarAlgebra weight weight_pos).act (loopPicture false) nofun
      (point 1 false) = 4 := by
  show stateSum weight _ [Slice.min 0, Slice.max 0] (false, []) = 4
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  rw [show vertexAt (G := segment 1) (false, []) 0 = false from rfl, sum_segment]
  simp [weight, sqrt_four, Dart.rev]
  norm_num

/-- In the other shading the same loop is worth the inverse ratio. -/
theorem act_loop_shaded :
    ((segment 1).planarAlgebra weight weight_pos).act (loopPicture true) nofun
      (point 1 true) = 1 / 4 := by
  show stateSum weight _ [Slice.min 0, Slice.max 0] (true, []) = 1 / 4
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  rw [show vertexAt (G := segment 1) (true, []) 0 = true from rfl, sum_segment_true]
  simp [weight, sqrt_four, Dart.rev]
  norm_num

/-- The arc from the first to the second marked point: its inner region is above it. -/
theorem act_arc :
    ((segment 1).planarAlgebra weight weight_pos).act (Picture.unit false 1) nofun
      (roundTrip (0 : Fin 1) 0) = 2 := by
  show stateSum (X := (Empty.elim : Empty → Colour)) weight nofun [Slice.min 0]
    (false, [edge (0 : Fin 1), (edge (0 : Fin 1)).rev]) = 2
  simp [stateSum, sliceStep, edge, Dart.rev, weight, sqrt_four]

/-- An arc needs the same edge on its two ends. -/
theorem act_arc_two_edges :
    ((segment 2).planarAlgebra 1 fun _ => one_pos).act (Picture.unit false 1) nofun
      (roundTrip 0 1) = 0 := by
  show stateSum (X := (Empty.elim : Empty → Colour)) 1 nofun [Slice.min 0]
    (false, [edge (0 : Fin 2), (edge (1 : Fin 2)).rev]) = 0
  simp [stateSum, sliceStep]
  intro h
  exact absurd (edge_injective (by simpa [Dart.rev_rev] using congrArg Dart.rev h)) (by decide)

/-- With equal weights a loop is worth the number of edges. -/
theorem act_loop_multiplicity :
    ((segment 2).planarAlgebra 1 fun _ => one_pos).act (loopPicture false) nofun
      (point 2 false) = 2 := by
  show stateSum 1 _ [Slice.min 0, Slice.max 0] (false, []) = 2
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  rw [show vertexAt (G := segment 2) (false, []) 0 = false from rfl, sum_segment]
  simp [Dart.rev]

/-- The loop at `true` out along an edge and back. -/
def roundTripBack : (segment 1).Loop (true, 1) :=
  ⟨(true, [(edge (0 : Fin 1)).rev, edge (0 : Fin 1)]), rfl, rfl, rfl, rfl, rfl⟩

/-- One click of rotation: both new extrema enclose the region of the distinguished interval of
the disc, whose weight is four times that outside. -/
theorem act_click (x : (segment 1).Loop (true, 1) → ℂ) :
    ((segment 1).planarAlgebra weight weight_pos).act
      (⟨[Slice.min 0, Slice.disc 1 (), Slice.max 2], by decide, List.nodup_singleton _,
        fun _ => List.mem_singleton.2 rfl⟩ :
        Picture (fun _ : Unit => ((true, 1) : Colour)) (false, 1))
      (fun _ => x) (roundTrip (0 : Fin 1) 0) = 4 * x roundTripBack := by
  show stateSum (X := fun _ : Unit => ((true, 1) : Colour)) weight (fun _ => x)
    [Slice.min 0, Slice.disc 1 (), Slice.max 2]
    (false, [edge (0 : Fin 1), (edge (0 : Fin 1)).rev]) = _
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  rw [show vertexAt (G := segment 1) (false, [edge (0 : Fin 1), (edge (0 : Fin 1)).rev]) 2 = false
    from rfl, sum_segment]
  have h : extend x (true, [(edge (0 : Fin 1)).rev, edge (0 : Fin 1)]) = x roundTripBack :=
    dif_pos roundTripBack.2
  simp [vertexAt, edge, Dart.rev, weight, sqrt_four] at h ⊢
  rw [← h]
  ring

theorem extend_roundTrip (f : (segment 2).Loop (false, 1) → ℂ) (k l : Fin 2) :
    extend f (false, [edge k, (edge l).rev]) = f (roundTrip k l) :=
  dif_pos (roundTrip k l).2

/-- The product of one-boxes is the product of matrices indexed by the edges. -/
theorem mul_apply (x y : (segment 2).Loop (false, 1) → ℂ) (i j : Fin 2) :
    ((segment 2).planarAlgebra 1 fun _ => one_pos).mul x y (roundTrip i j) =
      x (roundTrip i 0) * y (roundTrip 0 j) + x (roundTrip i 1) * y (roundTrip 1 j) := by
  show stateSum (X := fun _ : Bool => ((false, 1) : Colour)) 1
    (fun b => bif b then y else x)
    [Slice.disc 0 false, Slice.disc 2 true, Slice.max 1] (false, [edge i, (edge j).rev]) = _
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  rw [show vertexAt (G := segment 2) (false, [edge i, (edge j).rev]) 1 = true from rfl,
    sum_segment_true]
  rw [← extend_roundTrip x i 0, ← extend_roundTrip x i 1, ← extend_roundTrip y 0 j,
    ← extend_roundTrip y 1 j]
  simp [vertexAt, edge, Dart.rev, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

/-- A disc only reads its own strands, whatever is on its right. -/
theorem exists_act_ne_zero :
    ∃ (G : BipartiteMultigraph Bool) (lam : Bool → ℝ) (hlam : ∀ v, 0 < lam v)
      (x : G.Loop (false, 1) → ℂ) (l : G.Loop (false, 2)),
      (G.planarAlgebra lam hlam).act
        (⟨[Slice.min 0, Slice.disc 0 ()], by decide, List.nodup_singleton _,
          fun _ => List.mem_singleton.2 rfl⟩ :
          Picture (fun _ : Unit => ((false, 1) : Colour)) (false, 2))
        (fun _ => x) l ≠ 0 := by
  refine ⟨segment 1, 1, fun _ => one_pos, fun _ => 1, ⟨(false, [edge (0 : Fin 1),
    (edge (0 : Fin 1)).rev, edge (0 : Fin 1), (edge (0 : Fin 1)).rev]),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  show stateSum (X := fun _ : Unit => ((false, 1) : Colour)) 1 (fun _ => fun _ => (1 : ℂ))
    [Slice.min 0, Slice.disc 0 ()] (false, [edge (0 : Fin 1), (edge (0 : Fin 1)).rev,
      edge (0 : Fin 1), (edge (0 : Fin 1)).rev]) ≠ 0
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  have h : extend (G := segment 1) (c := (false, 1)) (fun _ => (1 : ℂ))
      (false, [edge (0 : Fin 1), (edge (0 : Fin 1)).rev]) = 1 := dif_pos (roundTrip 0 0).2
  simp [vertexAt, edge, Dart.rev] at h ⊢
  rw [h]
  norm_num

/-- The adjoint conjugates and reverses loops: it is the adjoint of a matrix. -/
theorem star_apply (x : (segment 2).Loop (false, 1) → ℂ) (i j : Fin 2) :
    ((segment 2).planarAlgebra 1 fun _ => one_pos).star x (roundTrip i j) =
      conj (x (roundTrip j i)) := rfl

open Classical in
theorem star_roundTrip :
    ((segment 2).planarAlgebra 1 fun _ => one_pos).star
      (fun l : (segment 2).Loop (false, 1) =>
        if l.1.2.head? = some (edge (0 : Fin 2)) then Complex.I else 0)
      (roundTrip 1 0) = -Complex.I := by
  rw [star_apply]
  simp [roundTrip]

/-- With Perron–Frobenius weights loops of both shadings count the eigenvalue. -/
theorem path3_planarAlgebra :
    IsPlanarStarAlgebra (path3.planarAlgebra ![1, Real.sqrt 2, 1]
      isPerronFrobenius_path3.2.1) ∧
      HasLoopValue (path3.planarAlgebra ![1, Real.sqrt 2, 1]
      isPerronFrobenius_path3.2.1) ((Real.sqrt 2 : ℝ) : ℂ) :=
  path3.isPlanarStarAlgebra_of_eigenvector isPerronFrobenius_path3.2.1 isPerronFrobenius_path3.2.2

/-- The source's case: for every Perron–Frobenius pair of every finite graph the operations are a
planar ∗-algebra whose modulus is the eigenvalue. -/
theorem planarAlgebra_of_isPerronFrobenius {V : Type} [Fintype V] (G : BipartiteMultigraph V)
    {δ : ℝ} {lam : V → ℝ} (h : G.IsPerronFrobenius δ lam) :
    IsPlanarStarAlgebra (G.planarAlgebra lam h.2.1) ∧
      HasLoopValue (G.planarAlgebra lam h.2.1) (δ : ℂ) :=
  G.isPlanarStarAlgebra_of_eigenvector h.2.1 h.2.2

/-- A string with a zigzag above a disc. -/
def zigzagPicture (s : Bool) :
    Picture (fun _ : Unit => ((s, 1) : Colour)) (s, 1) :=
  ⟨[Slice.disc 0 (), Slice.min 0, Slice.max 1], by cases s <;> decide, List.nodup_singleton _,
    fun _ => List.mem_singleton.2 rfl⟩

/-- Isotopic standard forms act alike for every finite graph and every spin vector, eigenvector or
not: straightening a zigzag does not change the action. -/
theorem act_zigzag {V : Type} [Fintype V] (G : BipartiteMultigraph V) (lam : V → ℝ)
    (hlam : IsSpinVector lam) (s : Bool) :
    Isotopic (zigzagPicture s) (Picture.one (s, 1)) ∧
      (G.planarAlgebra lam hlam).act (zigzagPicture s) =
        (G.planarAlgebra lam hlam).act (Picture.one (s, 1)) := by
  refine ⟨Relation.EqvGen.rel _ _
    ⟨[Slice.disc 0 ()], [], [Slice.min 0, Slice.max 1], [], rfl, rfl,
      Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩, funext fun x => funext ?_⟩
  rintro ⟨⟨v, l⟩, hs, hl, hp⟩
  obtain ⟨d, e, rfl⟩ : ∃ d e, l = [d, e] := List.length_eq_two.1 hl
  have hv : d.src = v := hp.1
  subst hv
  show stateSum (X := fun _ : Unit => ((s, 1) : Colour)) lam x
      [Slice.disc 0 (), Slice.min 0, Slice.max 1] (d.src, [d, e]) =
    stateSum (X := fun _ : Unit => ((s, 1) : Colour)) lam x [Slice.disc 0 ()] (d.src, [d, e])
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  rw [show vertexAt (G := G) (d.src, [d, e]) 1 = d.dst from rfl]
  rw [Finset.sum_eq_single_of_mem (⟨d.src, d.rev.index⟩ : Σ w, Fin (G.adj d.dst w))
    (Finset.mem_univ _)]
  · simp [Dart.rev, vertexAt]
    rw [← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (div_pos (hlam d.src) (hlam d.dst)).le,
      div_mul_div_cancel₀ (hlam d.dst).ne', div_self (hlam d.src).ne', Real.sqrt_one,
      Complex.ofReal_one, one_mul]
  · rintro ⟨w, i⟩ - hne
    simp only [List.take, List.drop, List.nil_append, List.cons_append]
    rw [if_neg fun h => hne ?_, mul_zero]
    obtain rfl : w = d.src := congrArg Dart.dst h
    obtain rfl : i = d.rev.index := by simpa [Dart.rev] using h
    rfl

/-- Weights which are no eigenvector give loops of the two shadings different values. -/
theorem not_hasLoopValue_weight (c : ℂ) :
    ¬ HasLoopValue ((segment 1).planarAlgebra weight weight_pos) c := fun h => by
  have h1 := congrFun (h (ι := Empty) (X := Empty.elim) (Picture.empty false) (loopPicture false)
    [] [] 0 rfl rfl nofun) (point 1 false)
  have h2 := congrFun (h (ι := Empty) (X := Empty.elim) (Picture.empty true) (loopPicture true)
    [] [] 0 rfl rfl nofun) (point 1 true)
  rw [Pi.smul_apply, smul_eq_mul] at h1 h2
  have e1 : c * 1 = 4 := h1.symm.trans act_loop
  have e2 : c * 1 = 1 / 4 := h2.symm.trans act_loop_shaded
  rw [e1] at e2
  norm_num at e2

/-- An arc weighs the square root of the weight of the region under it over that outside. -/
theorem act_arc_weight (G : BipartiteMultigraph Bool) (lam : Bool → ℝ) (hlam : ∀ v, 0 < lam v)
    (d : G.Dart) (hs : G.side d.src = false) :
    (G.planarAlgebra lam hlam).act
      (⟨[Slice.min 0], ⟨Nat.le_refl 0, rfl⟩, List.nodup_nil, nofun⟩ :
        Picture (Empty.elim : Empty → Colour) (false, 1)) (fun i => i.elim)
      ⟨(d.src, [d, d.rev]), hs, rfl, rfl, rfl, rfl⟩ =
      (Real.sqrt (lam d.dst / lam d.src) : ℂ) := by
  show stateSum (G := G) (X := (Empty.elim : Empty → Colour)) lam (fun i => i.elim) [Slice.min 0]
    (d.src, [d, d.rev]) = _
  simp [stateSum, sliceStep]

/-- The adjoint of a constant is the conjugate constant. -/
theorem star_const (G : BipartiteMultigraph Bool) (c : Colour) (l : G.Loop c) :
    (G.planarAlgebra 1 fun _ => one_pos).star (fun _ : G.Loop c => Complex.I) l = -Complex.I :=
  Complex.conj_I

theorem not_isPerronFrobenius_zero (G : BipartiteMultigraph Bool) (δ : ℝ) :
    ¬ G.IsPerronFrobenius δ 0 :=
  fun h => lt_irrefl (0 : ℝ) (h.2.1 false)

/-! ### Comparison with pointed graphs -/

/-- With a distinguished vertex a bipartite multigraph is a pointed graph, connected in the same
sense. -/
theorem simpleGraph_connected_iff_pointedGraph {V : Type} (G : BipartiteMultigraph V) (v : V) :
    G.simpleGraph.Connected ↔ PointedGraph.IsConnected ⟨G.adj, G.adj_comm, v⟩ := by
  rw [PointedGraph.IsConnected]
  refine iff_of_eq (congrArg SimpleGraph.Connected (SimpleGraph.ext ?_))
  funext a b
  refine propext ⟨fun h => ⟨fun e => G.simpleGraph.loopless.irrefl b (e ▸ h), Or.inl h⟩, ?_⟩
  rintro ⟨-, h | h⟩
  · exact h
  · exact fun e => h ((G.adj_comm b a).trans e)

/-- The eigenvalue of a Perron–Frobenius pair is the norm of the graph, so it is the largest
eigenvalue and is the same for all pairs. -/
theorem graphNorm_eq_of_isPerronFrobenius {V : Type} [Fintype V] (G : BipartiteMultigraph V)
    (v : V) {δ : ℝ} {lam : V → ℝ} (h : G.IsPerronFrobenius δ lam) :
    (PointedGraph.mk G.adj G.adj_comm v).graphNorm = ENNReal.ofReal δ :=
  have : Nonempty V := ⟨v⟩
  FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun w u => (G.adj w u : ℝ))
    (PointedGraph.mk G.adj G.adj_comm v).graphNorm rfl (fun _ _ => Nat.cast_nonneg _)
    (fun w u => by rw [G.adj_comm]) lam h.2.1 h.2.2

/-- Two Perron–Frobenius pairs of a graph have the same eigenvalue. -/
theorem isPerronFrobenius_eigenvalue_unique {V : Type} [Fintype V] (G : BipartiteMultigraph V)
    (v : V) {δ δ' : ℝ} {lam lam' : V → ℝ} (h : G.IsPerronFrobenius δ lam)
    (h' : G.IsPerronFrobenius δ' lam') : δ = δ' :=
  (ENNReal.ofReal_eq_ofReal_iff h.1.le h'.1.le).1
    ((graphNorm_eq_of_isPerronFrobenius G v h).symm.trans
      (graphNorm_eq_of_isPerronFrobenius G v h'))

theorem graphNorm_path3 :
    (PointedGraph.mk path3.adj path3.adj_comm 0).graphNorm = ENNReal.ofReal (Real.sqrt 2) :=
  graphNorm_eq_of_isPerronFrobenius path3 0 isPerronFrobenius_path3

/-- The eigenvalue is positive: a graph without edges has no Perron–Frobenius pair. -/
theorem not_isPerronFrobenius_edgeless : ¬ (segment 0).IsPerronFrobenius 0 1 :=
  fun h => lt_irrefl (0 : ℝ) h.1

/-- A path that ends at another vertex of the starting side is not a loop. -/
theorem not_isLoop_path3_open :
    ¬ path3.IsLoop (false, 1) (0, [⟨0, 1, ⟨0, by decide⟩⟩, ⟨1, 2, ⟨0, by decide⟩⟩]) :=
  fun h => (show (2 : Fin 3) ≠ 0 by decide) h.2.2.2.2

/-- The Jones projection up to the factor of the modulus: its coefficient at a pair of
back-and-forth edges is the square root of the product of the two target weights over the source
weight. -/
theorem act_jones_projection (G : BipartiteMultigraph Bool) (lam : Bool → ℝ)
    (hlam : ∀ v, 0 < lam v) (d e : G.Dart) (hs : G.side d.src = false) (h : e.src = d.src) :
    (G.planarAlgebra lam hlam).act
      (⟨[Slice.min 0, Slice.min 2], ⟨Nat.le_refl 0, Nat.le_refl 2, rfl⟩, List.nodup_nil, nofun⟩ :
        Picture (Empty.elim : Empty → Colour) (false, 2)) (fun i => i.elim)
      ⟨(d.src, [d, d.rev, e, e.rev]), hs, rfl, rfl, rfl, h, rfl, h⟩ =
      (Real.sqrt (lam e.dst / lam d.src) : ℂ) * (Real.sqrt (lam d.dst / lam d.src) : ℂ) := by
  show stateSum (G := G) (X := (Empty.elim : Empty → Colour)) lam (fun i => i.elim)
    [Slice.min 0, Slice.min 2] (d.src, [d, d.rev, e, e.rev]) = _
  simp [stateSum, sliceStep, h]

/-! ### Half of the points below -/

section HalfForm

open HalfForm

variable {V : Type} [Fintype V] (G : BipartiteMultigraph V) (lam : V → ℝ) (hlam : ∀ v, 0 < lam v)

/-- Jones and Penneys draw half of the points of every disc on its bottom edge.  For a tangle drawn
in this way their sum over states is the operation of the same tangle with all points on top edges,
functions on loops being rescaled. -/
theorem act_turnUp {ι : Type} {X : ι → Colour} {Y : Colour} (T : HalfPicture X Y)
    (x : ∀ i, G.Loop (X i) → ℂ) :
    rescale lam ((G.planarAlgebra lam hlam).act T.turnUp x) =
      halfAct lam (fun i => rescale lam (x i)) T :=
  (halfAct_rescale hlam x T).symm

/-- The graph planar algebra is isomorphic to that of Jones and Penneys: rescaling commutes with the
operations of all tangles and with the adjoints. -/
theorem exists_equiv_halfPlanarAlgebra :
    ∃ Φ : ∀ c, (G.Loop c → ℂ) ≃ₗ[ℂ] (G.Loop c → ℂ), (∀ c f, Φ c f = rescale lam f) ∧
      IsStarHom (G.planarAlgebra lam hlam) (G.halfPlanarAlgebra lam) fun c => Φ c := by
  have h (v w : V) : (Real.sqrt (lam v / lam w) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (div_pos (hlam v) (hlam w))).ne'
  exact ⟨fun c => LinearEquiv.piCongrRight fun l => LinearEquiv.smulOfNeZero ℂ ℂ _ (h _ _),
    fun c f => rfl, fun T x => (halfAct_ofPicture hlam x T).symm,
    fun f => (star_rescale hlam f).symm⟩

open Classical in
/-- In the rescaled basis the unit is one on the loops which go along a path and back. -/
theorem rescale_unit {s : Bool} {n : ℕ} (l : G.Loop (s, n)) :
    rescale lam ((G.planarAlgebra lam hlam).unit s n) l =
      if l.1.2.drop n = (l.1.2.take n).reverse.map Dart.rev then 1 else 0 := by
  obtain ⟨t, r, u, hl, ht, hr, h₁, h₂⟩ := exists_halves l
  obtain rfl : t.length = n := ht
  have h (x) := foldl_mins (lam := lam) (X := (Empty.elim : Empty → Colour)) (x := x)
    (F := fun Ψ g => sliceStep lam x g Ψ) (fun _ _ => rfl) l.1.1 [] [] hr
    (fun r => if r.2.isEmpty then 1 else 0)
  simp only [List.nil_append, List.append_nil, List.length_nil, ← hl] at h
  rw [rescale_eq hlam hl rfl h₁ h₂, hl, List.drop_left, List.take_left]
  refine (congrArg (HMul.hMul _) (h _)).trans ?_
  show _ * (if r = back t then _ else _) = if r = back t then _ else _
  by_cases h' : r = back t
  · simp [h', mul_comm (bend lam (back t)), bend_mul_bend_back hlam h₁]
  · simp [h']

/-- In the rescaled basis the product concatenates paths through the middle, without weights. -/
theorem rescale_mul {s : Bool} {n : ℕ} (x y : G.Loop (s, n) → ℂ) (l : G.Loop (s, n)) :
    rescale lam ((G.planarAlgebra lam hlam).mul x y) l =
      G.pathSum n (vertexAt l.1 n) fun γ =>
        extend (rescale lam x) (l.1.1, l.1.2.take n ++ γ) *
          extend (rescale lam y) (l.1.1, γ.reverse.map Dart.rev ++ l.1.2.drop n) := by
  obtain ⟨t, r, u, hl, ht, hr, h₁, h₂⟩ := exists_halves l
  rw [rescale_eq hlam hl ht h₁ h₂]
  show bend lam r * (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n).foldl
    (fun Ψ g => sliceStep (X := fun _ : Bool => ((s, n) : Colour)) lam
      (fun b => bif b then y else x) g Ψ) (fun r => if r.2.isEmpty then 1 else 0)
    (l.1.1, l.1.2) = _
  obtain rfl : t.length = n := ht
  have hu : vertexAt (l.1.1, t ++ r) t.length = u := vertexAt_append h₁ r
  rw [List.foldl_cons, List.foldl_cons, hl, foldl_maxes (fun _ _ => rfl), hu, mul_pathSum,
    ← Prod.mk.eta (p := l.1), hl, hu, List.take_left, List.drop_left]
  refine pathSum_congr fun m w hm hw => ?_
  rw [extend_rescale hlam x rfl, extend_rescale hlam y (by simp [hm])]
  have h₃ : 2 * t.length = (t ++ m).length := by simp [hm]; omega
  have h₄ : (back m ++ r).length = (t ++ m).length := by simp [length_back, hm, hr]
  have h₅ : IsPath l.1.1 (t ++ m) w := isPath_append_iff.2 ⟨u, h₁, hw⟩
  simp only [sliceStep, h₃, ← List.drop_drop, List.take_left, List.drop_left, cond_true, cond_false,
    vertexAt_append h₅, List.drop_eq_nil_of_le h₄.le, List.take_of_length_le h₄.le,
    List.append_nil, List.drop_zero, List.take_length]
  by_cases hv : l.1.1 = w
  · subst hv
    simp only [vertexAt, List.take_zero]
    simp [back]
    ring
  · have h₀ : extend x (l.1.1, t ++ m) = 0 := dif_neg fun h => hv (isPath_end h.2.2 h₅)
    simp [vertexAt, h₀]

/-- A disc with one point below and one above, and a string which joins them on its right. -/
def closedStrand : HalfPicture (fun _ : Unit => ((false, 1) : Colour)) (false, 0) where
  word := [Slice.min 0, Slice.disc 0 (), Slice.max 0]
  valid := ⟨Nat.le_refl 0, ⟨Nat.le_succ 1, rfl⟩, Nat.le_refl 2, rfl⟩
  nodup := List.nodup_singleton _
  mem _ := List.mem_singleton.2 rfl

/-- Joining the two points of a disc costs the square root of the ratio of the weights when both are
on its top edge, and the ratio when one is below. -/
theorem act_closeRight (x : (segment 1).Loop (false, 1) → ℂ) :
    ((segment 1).planarAlgebra weight weight_pos).act (Picture.closeRight false 1) (fun _ => x)
        (point 1 false) = 2 * x (roundTrip 0 0) ∧
      halfAct weight (fun _ => x) closedStrand (point 1 false) = 4 * x (roundTrip 0 0) := by
  have h : extend x (false, [edge (0 : Fin 1), (edge (0 : Fin 1)).rev]) = x (roundTrip 0 0) :=
    dif_pos (roundTrip 0 0).2
  have hs (f : (Σ w : Bool, Fin ((segment 1).adj false w)) → ℂ) :
      ∑ e, f e = f ⟨true, (0 : Fin 1)⟩ := (sum_segment f).trans (Fintype.sum_unique _)
  constructor
  · show stateSum (X := fun _ : Unit => ((false, 1) : Colour)) weight (fun _ => x)
      [Slice.disc 0 (), Slice.max 0] (false, []) = _
    dsimp [stateSum, sliceStep, vertexAt]
    refine (hs _).trans ?_
    simp [weight, sqrt_four, edge, Dart.rev] at h ⊢
    rw [h]
  · dsimp [halfAct, closedStrand, halfStep, sliceStep, pathSum, point, vertexAt]
    refine (hs _).trans ((congrArg (HMul.hMul _) (hs _)).trans ?_)
    simp [weight, sqrt_four, edge, Dart.rev] at h ⊢
    rw [h]
    ring

end HalfForm

end BipartiteMultigraph.Sanity
