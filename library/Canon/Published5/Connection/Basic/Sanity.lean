import Canon.Lemmas.Links5.Connection.Automorphism
import Canon.Lemmas.Links5.Connection.Examples.Hadamard
import Canon.Lemmas.Links5.Connection.Square
import Canon.Lemmas.Published5.ConnectionStrings
import Canon.Published5.Connection.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Tests for biunitary connections

* Examples: a complex Hadamard matrix, such as that of the discrete Fourier transform, is a
  connection between two stars, and an automorphism of a graph is a connection from the graph to
  itself.
* Without multiple edges, connections are the biunitary connections of
  `SmallIndexSubfactors.Square`.
* The absolute values of the numbers are bounded by `1` and by a quotient of weights.
* If there is a vertical edge, then there is one at every vertex.
* Non-examples: graphs with different norms, and vertical edges that change the side.
-/

namespace Published5.ConnectionSanity

variable {K L : PointedGraph}

/-- Example. A complex Hadamard matrix `H` is a connection between two stars. The vertices are the
centre `none` and the leaves `some i`, and a vertical edge joins each centre with each leaf of the
other star. The cell with the upper left leaf `i` and the lower right leaf `j` has the number `H i
j`. The cell with these leaves in the other corners has the conjugate number, divided by the square
root of the number of leaves. -/
theorem exists_connection_of_hadamard {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (h1 : ∀ i j, ‖H i j‖ = 1)
    (h2 : H.conjTranspose * H = (Fintype.card ι : ℂ) • 1) :
    ∃ (K L : PointedGraph) (a : K.Vertex ≃ Option ι) (b : L.Vertex ≃ Option ι) (α : Connection K L),
      (∀ x y, Fintype.card (K.Edge x y) = if (a x).isSome = (a y).isSome then 0 else 1) ∧
      (∀ z w, Fintype.card (L.Edge z w) = if (b z).isSome = (b w).isSome then 0 else 1) ∧
      (∀ x z, Fintype.card (α.Edge x z) = if (a x).isSome = (b z).isSome then 0 else 1) ∧
      ∀ {x y z w} (k : K.Edge x y) (m : α.Edge x z) (m' : α.Edge y w) (l : L.Edge z w) i j,
        (a x = some i → b w = some j → α.val k m m' l = H i j) ∧
          (a y = some i → b z = some j → α.val k m m' l = star (H i j) / √(Fintype.card ι)) := by
  have h : ∀ (u v : Option ι) (_ : Fintype (Links5.StarEdge u v)), Fintype.card
    (Links5.StarEdge u v) =
      if u.isSome = v.isSome then 0 else 1 := fun u v _ => by
    split_ifs with h
    · exact Fintype.card_eq_zero_iff.2 ⟨fun e => Bool.not_ne_self _ (e.down.symm.trans h.symm)⟩
    · exact Fintype.card_eq_one_iff.2 ⟨⟨Bool.eq_not.2 (Ne.symm h)⟩, fun _ => rfl⟩
  refine ⟨Links5.starGraph (some (Classical.arbitrary ι)), Links5.starGraph none, .refl _, .refl _,
    Links5.hadamardConnection _ h1 h2, fun x y => h x y _, fun z w => h z w _, fun x z => h x z _,
    fun {x y z w} k m m' l i j => ⟨?_, ?_⟩⟩
  · rintro rfl rfl
    obtain rfl : y = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 k.down)
    obtain rfl : z = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 m.down)
    rfl
  · rintro rfl rfl
    obtain rfl : x = none := Option.not_isSome_iff_eq_none.1 fun hx => by simpa [hx] using k.down
    obtain rfl : w = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 l.down)
    exact (div_eq_inv_mul _ _).symm

/-- Example. For every `n` there is a connection between stars with `n` leaves, by the matrix of the
discrete Fourier transform. -/
theorem exists_connection_norm_eq (n : ℕ) [NeZero n] : ∃ (K L : PointedGraph) (α : Connection K L),
    K.norm = √n ∧ L.norm = √n ∧ ∃ x z, Nonempty (α.Edge x z) := by
  let H : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun i j => ZMod.stdAddChar (i * j)
  have h1 : ∀ i j, ‖H i j‖ = 1 := fun i j => by simp [H]
  have h2 : H.conjTranspose * H = (Fintype.card (ZMod n) : ℂ) • 1 := by
    ext i j
    have h3 : ∀ k, star (H k i) * H k j = ZMod.stdAddChar (k * (j - i)) := fun k => by
      rw [mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      rfl
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      h3, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), sub_eq_zero, eq_comm (a := i)]
    simp
  exact ⟨_, _, Links5.hadamardConnection 0 h1 h2, by simp, by simp, none, some 0, ⟨⟨rfl⟩⟩⟩

/-- Example. An automorphism `σ` of a graph without multiple edges is a connection: one vertical
edge joins every vertex `x` with `σ x`, and every cell has the number `1`. -/
theorem exists_connection_of_automorphism (hK : ∀ x y, Subsingleton (K.Edge x y))
    (σ : K.Vertex ≃ K.Vertex) (h : ∀ x y, Nonempty (K.Edge x y) ↔ Nonempty (K.Edge (σ x) (σ y)))
    (ho : ∀ x, K.odd (σ x) = K.odd x) : ∃ α : Connection K K,
      (∀ x z, Fintype.card (α.Edge x z) = if σ x = z then 1 else 0) ∧
        ∀ {x y z w} (k : K.Edge x y) (m : α.Edge x z) (m' : α.Edge y w) (l : K.Edge z w),
          α.val k m m' l = 1 :=
  Links5.exists_connection_of_automorphism hK σ h ho

/-- Relation with `SmallIndexSubfactors.Square`. For graphs without multiple edges, the biunitary
connections of squares are the numbers of the cells of connections with an even upper left
vertex. -/
theorem isBiunitary_iff {left : K.Vertex → L.Vertex → Bool} (hK : ∀ x y, Subsingleton (K.Edge x y))
    (hL : ∀ z w, Subsingleton (L.Edge z w)) (h : ∀ x z, left x z → L.odd z = K.odd x)
    (W : SmallIndexSubfactors.Cells {x // K.odd x = false} {y // K.odd y =
    true} {z // L.odd z = false}
      {u // L.odd u = true}) :
    (Links5.square K L left).IsBiunitary W ↔ ∃ α : Connection K L,
      (∀ x z, Fintype.card (α.Edge x z) = if left x z then 1 else 0) ∧ ∀ x u z y,
        W x u z y = ∑ k : K.Edge x y, ∑ m : α.Edge x z, ∑ m' : α.Edge y u, ∑ l : L.Edge z u,
          α.val k m m' l :=
  Links5.isBiunitary_iff hK hL h

/-- The numbers of a connection have at most the absolute value `1`. -/
theorem norm_val_le_one (α : Connection K L) {x y z w} (k : K.Edge x y) (m : α.Edge x z)
    (m' : α.Edge y w) (l : L.Edge z w) : ‖α.val k m m' l‖ ≤ 1 := by
  have h := congrFun (congrFun (α.conjTranspose_mul_matrix x w) ⟨z, m, l⟩) ⟨z, m, l⟩
  have h1 : ∀ p, star (α.matrix x w p ⟨z, m, l⟩) * α.matrix x w p ⟨z, m, l⟩ =
      ((‖α.matrix x w p ⟨z, m, l⟩‖ ^ 2 : ℝ) : ℂ) := fun p => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.conjTranspose_apply, h1, ← Complex.ofReal_sum, Complex.ofReal_eq_one] at h
  have h2 : ‖α.matrix x w ⟨y, k, m'⟩ ⟨z, m, l⟩‖ ^ 2 ≤ 1 := h ▸ Finset.single_le_sum
    (f := fun p => ‖α.matrix x w p ⟨z, m, l⟩‖ ^ 2) (fun p _ => sq_nonneg _) (Finset.mem_univ _)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h2

/-- The second bound comes from the renormalised numbers. -/
theorem norm_val_le (α : Connection K L) {x y z w} (k : K.Edge x y) (m : α.Edge x z)
    (m' : α.Edge y w) (l : L.Edge z w) :
    ‖α.val k m m' l‖ ≤ √(K.weight y * L.weight z / (K.weight x * L.weight w)) := by
  have h := norm_val_le_one α (K.rev k) m' m (L.rev l)
  rw [α.val_rev, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← inv_div, Real.sqrt_inv] at h
  have h1 : 0 < √(K.weight y * L.weight z / (K.weight x * L.weight w)) := Real.sqrt_pos.2 <|
    div_pos (mul_pos (K.weight_pos y) (L.weight_pos z)) (mul_pos (K.weight_pos x) (L.weight_pos w))
  exact (inv_mul_le_one₀ h1).1 h

/-- If there is a vertical edge, then there is one at every vertex of both graphs. -/
theorem exists_edge (α : Connection K L) {x : K.Vertex} {z : L.Vertex} (m : α.Edge x z) :
    (∀ y, ∃ w, Nonempty (α.Edge y w)) ∧ ∀ w, ∃ y, Nonempty (α.Edge y w) := by
  have h1 : ∀ {x y} (_ : K.Edge x y), (∃ z, Nonempty (α.Edge x z)) → ∃ w,
    Nonempty (α.Edge y w) := by
    rintro x y k ⟨z, ⟨m⟩⟩
    by_contra! h
    have h1 := congrFun (congrFun (α.matrix_mul_conjTranspose y z) ⟨x, K.rev k, m⟩) ⟨x, K.rev k, m⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    exact zero_ne_one ((Finset.sum_eq_zero fun q _ => (h q.1).elim q.2.1).symm.trans h1)
  have h2 : ∀ {z w} (_ : L.Edge z w), (∃ x, Nonempty (α.Edge x z)) → ∃ y,
    Nonempty (α.Edge y w) := by
    rintro z w l ⟨x, ⟨m⟩⟩
    by_contra! h
    have h1 := congrFun (congrFun (α.conjTranspose_mul_matrix x w) ⟨z, m, l⟩) ⟨z, m, l⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    exact zero_ne_one ((Finset.sum_eq_zero fun q _ => (h q.1).elim q.2.2).symm.trans h1)
  have h3 : ∀ y, (∃ w, Nonempty (α.Edge K.base w)) ↔ ∃ w, Nonempty (α.Edge y w) := fun y => by
    induction K.connected y with
    | refl => rfl
    | tail _ k h => exact h.trans (k.elim fun k => ⟨h1 k, h1 (K.rev k)⟩)
  have h4 : ∀ w, (∃ y, Nonempty (α.Edge y L.base)) ↔ ∃ y, Nonempty (α.Edge y w) := fun w => by
    induction L.connected w with
    | refl => rfl
    | tail _ l h => exact h.trans (l.elim fun l => ⟨h2 l, h2 (L.rev l)⟩)
  exact ⟨fun y => (h3 y).1 ((h3 x).2 ⟨z, ⟨m⟩⟩), fun w => (h4 w).1 ((h4 z).2 ⟨x, ⟨m⟩⟩)⟩

/-- Non-example. Between graphs with different norms there is no connection with a vertical edge. -/
theorem isEmpty_edge_of_norm_ne (h : K.norm ≠ L.norm) (α : Connection K L) (x : K.Vertex)
    (z : L.Vertex) : IsEmpty (α.Edge x z) :=
  ⟨fun m => h (α.norm_eq m)⟩

/-- Non-example. In a connection from a graph to itself no vertical edge joins two neighbours. -/
theorem isEmpty_edge_of_edge (α : Connection K K) {x z : K.Vertex} (k : K.Edge x z) :
    IsEmpty (α.Edge x z) :=
  ⟨fun m => Bool.not_ne_self _ ((K.odd_of_edge k).symm.trans (α.odd_of_edge m))⟩

end Published5.ConnectionSanity
