import Canon.Lemmas.Links5.Connection.Examples.Hadamard
import Canon.Lemmas.Links5.Connection.Examples.Parallel
import Canon.Lemmas.Published5.OpenVector
import Canon.Published5.OpenStrings

/-!
# Tests for the Hilbert space of open strings

* The open strings `(ρ, η)`: every pair of a path of the system and a path of the graph with the
  same length and end is one.
* Values: their inner products, and the norm of the unit.
* Prolonging: an open string is the sum of the open strings that are longer by an edge.
* Examples: the connections of unitary matrices on the graph with one edge, and the connection of a
  complex Hadamard matrix between two stars, where the weight, as we read it in the source, is not kept.
* Their combinations are dense.
-/

namespace Published5.OpenStringsSanity

open PathSystem
open scoped InnerProductSpace Matrix

variable {L : PointedGraph} {R : PathSystem L} {n : ℕ} {w : L.Vertex}

/-- `x` is the open string `(ρ, η)`: among the matrices between paths of its length it has one
entry, and for larger lengths it is prolonged by the edges of `L`. -/
def IsOpenString (x : L.paths.intertwiners R) (ρ : R.path n w) (η : L.Path n w) : Prop :=
  x.1 n = Pi.single w (Matrix.single ρ η 1) ∧
    ∀ m, n ≤ m → ∀ v, x.1 (m + 1) v = R.rewrite m v * amplify L.Edge (x.1 m) v

theorem IsOpenString.startsAt {x : L.paths.intertwiners R} {ρ : R.path n w} {η : L.Path n w}
    (h : IsOpenString x ρ η) : Links5.StartsAt n x := fun m hm v => (Matrix.mul_one _).trans
    (h.2 m hm v)

theorem IsOpenString.vector_eq {x : L.paths.intertwiners R} {ρ : R.path n w} {η : L.Path n w}
    (h : IsOpenString x ρ η) :
    vector x = Links5.ofLevel R n (Pi.single w (Matrix.single ρ η 1)) := by
  rw [← h.1]
  exact (Links5.ofLevel_eq_vector h.startsAt).symm

theorem exists_openString (ρ : R.path n w) (η : L.Path n w) :
    ∃ x : L.paths.intertwiners R, IsOpenString x ρ η := by
  obtain ⟨x, h1, h2⟩ := exists_intertwiner (R := R) n (Pi.single w (Matrix.single ρ η 1))
  exact ⟨x, h1, fun m hm v => (Matrix.mul_one _).symm.trans (h2 m hm v)⟩

/-- Value. Open strings of length `n` that end in `w` are orthogonal, and the square of their norm
is the weight of `w` divided by the `n`-th power of the norm of the graph. -/
theorem inner_openString {x y : L.paths.intertwiners R} {ρ ρ' : R.path n w} {η η' : L.Path n w}
    (hx : IsOpenString x ρ η) (hy : IsOpenString y ρ' η') :
    ⟪vector x, vector y⟫_ℂ = if ρ = ρ' ∧ η = η' then L.weight w / L.norm ^ n else 0 := by
  rw [hx.vector_eq, hy.vector_eq, Links5.inner_ofLevel, PointedGraph.stringTrace_apply,
    Finset.sum_eq_single_of_mem w (Finset.mem_univ w) fun v _ hv => by
      rw [Pi.single_eq_of_ne hv, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero,
        mul_zero], Pi.single_eq_same, Pi.single_eq_same, Matrix.conjTranspose_single, star_one]
  by_cases h1 : ρ = ρ'
  · subst h1
    by_cases h2 : η = η'
    · subst h2
      simp [div_eq_inv_mul]
    · simp [h2, Matrix.trace_single_eq_of_ne]
  · simp [h1, Matrix.single_mul_single_of_ne]

/-- Existence. Every pair of a path of the system and a path of the graph with the same length and
the same end is an open string, and it is not zero. -/
theorem exists_openString_ne_zero (ρ : R.path n w) (η : L.Path n w) :
    ∃ x : L.paths.intertwiners R, IsOpenString x ρ η ∧ vector x ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_openString ρ η
  have h := inner_openString hx hx
  rw [if_pos ⟨rfl, rfl⟩] at h
  refine ⟨x, hx, fun h1 => (div_pos (L.weight_pos w) (pow_pos L.norm_pos n)).ne ?_⟩
  rw [h1, inner_zero_left] at h
  exact_mod_cast h

/-- Open strings with different ends are orthogonal. -/
theorem inner_openString_of_ne {v : L.Vertex} (hv : v ≠ w) {x y : L.paths.intertwiners R}
    {ρ : R.path n v} {ρ' : R.path n w} {η : L.Path n v} {η' : L.Path n w} (hx : IsOpenString x ρ η)
    (hy : IsOpenString y ρ' η') : ⟪vector x, vector y⟫_ℂ = 0 := by
  rw [hx.vector_eq, hy.vector_eq, Links5.inner_ofLevel, PointedGraph.stringTrace_apply,
    Finset.sum_eq_zero fun u _ => ?_, mul_zero]
  obtain rfl | hu := eq_or_ne u w
  · rw [Pi.single_eq_of_ne hv.symm, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero,
      mul_zero]
  · rw [Pi.single_eq_of_ne hu, Matrix.mul_zero, Matrix.trace_zero, mul_zero]

/-- Value. The unit of the strings has the norm `1`. -/
theorem norm_vector_id : ‖vector (PathSystem.id L.paths)‖ = 1 := by
  obtain ⟨n, h⟩ := (norm_vector_sq (PathSystem.id L.paths)).exists
  have h1 : (fun w => ((PathSystem.id L.paths).1 n w)ᴴ * (PathSystem.id L.paths).1 n w) =
      fun w => 1 := funext fun w => (Matrix.mul_one _).trans Matrix.conjTranspose_one
  rw [h1, PointedGraph.stringTrace_one, Complex.one_re] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- Prolonging. The open string `(ρ, η)` is the sum of the open strings `(ρ σ, η σ)` over the edges
`σ`, where `ρ σ` is rewritten as a combination of paths `ρ'`. -/
theorem vector_openString {x : L.paths.intertwiners R} {ρ : R.path n w} {η : L.Path n w}
    (hx : IsOpenString x ρ η) {y : ∀ v, L.Edge w v → R.path (n + 1) v → L.paths.intertwiners R}
    (hy : ∀ v σ ρ', IsOpenString (y v σ ρ') ρ' (⟨w, η, σ⟩ : L.Path (n + 1) v)) :
    vector x = ∑ v, ∑ σ, ∑ ρ', R.rewrite n v ρ' ⟨w, ρ, σ⟩ • vector (y v σ ρ') := by
  simp only [fun v σ ρ' => (hy v σ ρ').vector_eq]
  exact hx.vector_eq.trans (openVector_eq_sum ρ η)

/-- Prolonging, for a connection. The open string `(ξ m, η)` with the vertical edge `m` is the sum
of the open strings `(ξ k m', η l)`, and their coefficients are the numbers of the cells. -/
theorem vector_openString_connection {K : PointedGraph} {α : Connection K L} {x : K.Vertex}
    {z : L.Vertex}
    {ξ : K.Path n x} {m : α.Edge x z} {η : L.Path n z} {s : L.paths.intertwiners α.paths}
    (hs : IsOpenString (R := α.paths) s ⟨x, ξ, m⟩ η)
    {t : ∀ {w y}, L.Edge z w → K.Edge x y → α.Edge y w → L.paths.intertwiners α.paths}
    (ht : ∀ {w y} (l : L.Edge z w) (k : K.Edge x y) (m' : α.Edge y w),
      IsOpenString (R := α.paths) (n := n + 1) (t l k m') ⟨y, ⟨x, ξ, k⟩, m'⟩ ⟨z, η, l⟩) :
    vector s = ∑ w, ∑ l : L.Edge z w, ∑ y, ∑ k : K.Edge x y, ∑ m' : α.Edge y w,
      α.val k m m' l • vector (t l k m') := by
  simp only [fun w y (l : L.Edge z w) (k : K.Edge x y) (m' : α.Edge y w) => (ht l k m').vector_eq]
  exact hs.vector_eq.trans (openVector_connection ξ m η)

/-- Value. The inner product of the open string `(ξ m, η)` of a connection with the longer open
string `(ξ k m', η l)` is the number of the cell, up to the norm of the longer one. -/
theorem inner_openString_succ {K : PointedGraph} {α : Connection K L} {x y : K.Vertex}
    {z w : L.Vertex}
    {ξ : K.Path n x} {η : L.Path n z} {k : K.Edge x y} {m : α.Edge x z} {m' : α.Edge y w}
    {l : L.Edge z w}
    {s t : L.paths.intertwiners α.paths} (hs : IsOpenString (R := α.paths) s ⟨x, ξ, m⟩ η)
    (ht : IsOpenString (R := α.paths) (n := n + 1) t ⟨y, ⟨x, ξ, k⟩, m'⟩ ⟨z, η, l⟩) :
    ⟪vector t, vector s⟫_ℂ = L.weight w / L.norm ^ (n + 1) * α.val k m m' l := by
  rw [ht.vector_eq, hs.vector_eq.trans (Links5.ofLevel_succ _).symm]
  refine (Links5.inner_ofLevel _ _).trans ?_
  refine (stringTrace_single_mul (n + 1) (Q := α.paths.path (n + 1)) (P := L.Path (n + 1))
    ⟨y, ⟨x, ξ, k⟩, m'⟩ ⟨z, η, l⟩ _).trans (congrArg _ ?_)
  refine (mul_amplify_single_apply (α.paths.rewrite n w) ⟨y, ⟨x, ξ, k⟩, m'⟩ _ η l).trans ?_
  exact (exchange_apply w x ξ ξ k m' m l).trans (if_pos rfl)

/-- Example. Take the graph with one edge, several vertical edges at both vertices and the numbers
of a unitary matrix `U`. The open strings of length `0` and those of length `1` are two orthonormal
families of vectors, one for each vertical edge, and `U` has their inner products as its entries. -/
theorem exists_openStrings_parallelConnection {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℂ) :
    ∃ s t : κ → Links5.edgeGraph.paths.intertwiners (Links5.parallelConnection U).paths,
      (∀ i, IsOpenString (R := (Links5.parallelConnection U).paths) (n := 0) (w := false) (s i)
        ⟨false, ⟨rfl⟩, ⟨rfl⟩, i⟩ ⟨rfl⟩) ∧
      (∀ j, IsOpenString (R := (Links5.parallelConnection U).paths) (n := 1) (w := true) (t j)
        ⟨true, ⟨false, ⟨rfl⟩, ⟨rfl⟩⟩, ⟨rfl⟩, j⟩ ⟨false, ⟨rfl⟩, ⟨rfl⟩⟩) ∧
      Orthonormal ℂ (fun i => vector (s i)) ∧ Orthonormal ℂ (fun j => vector (t j)) ∧
      ∀ i j, ⟪vector (t j), vector (s i)⟫_ℂ = U.1 j i := by
  choose s hs using fun i : κ => exists_openString
    (R := (Links5.parallelConnection U).paths) (n := 0)
    (w := false) ⟨false, ⟨rfl⟩, ⟨rfl⟩, i⟩ ⟨rfl⟩
  choose t ht using fun j : κ => exists_openString
    (R := (Links5.parallelConnection U).paths) (n := 1)
    (w := true) ⟨true, ⟨false, ⟨rfl⟩, ⟨rfl⟩⟩, ⟨rfl⟩, j⟩ ⟨false, ⟨rfl⟩, ⟨rfl⟩⟩
  have h1 : ∀ (b : Bool) (n : ℕ), Links5.edgeGraph.weight b / Links5.edgeGraph.norm ^ n = 1 :=
    fun b n => by
    change (1 : ℝ) / 1 ^ n = 1
    rw [one_pow, div_one]
  have h2 : ∀ {p : Prop} (_ : Decidable p) {i j : κ} {c : ℝ} (_ : c = 1) (_ : p ↔ i = j),
      ((if p then c else 0 : ℝ) : ℂ) = if i = j then 1 else 0 := fun _ _ _ _ hc h => by
    simp only [hc, h, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  refine ⟨s, t, hs, ht, orthonormal_iff_ite.2 fun i j => (inner_openString (hs i) (hs j)).trans
    (h2 _ (h1 false 0) ⟨fun h => congrArg (fun ρ => ρ.2.2.2) h.1, fun h => ⟨h ▸ rfl, rfl⟩⟩),
    orthonormal_iff_ite.2 fun i j => (inner_openString (ht i) (ht j)).trans
      (h2 _ (h1 true 1) ⟨fun h => congrArg (fun ρ => ρ.2.2.2) h.1, fun h => ⟨h ▸ rfl, rfl⟩⟩),
      fun i j => ?_⟩
  refine (inner_openString_succ (hs i) (ht j)).trans (Eq.trans (congrArg (· * _) ?_) (one_mul _))
  exact_mod_cast h1 true 1

/-- Example. For a complex Hadamard matrix `H` of size `n` the open string of length `0` is the sum
of `n` orthogonal open strings of length `1`, with the entries of a row of `H` as coefficients. -/
theorem exists_openStrings_hadamardConnection {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (i₀ : ι) (h1 : ∀ i j, ‖H i j‖ = 1) (h : Hᴴ * H = (Fintype.card ι : ℂ) • 1) :
    ∃ (s : (Links5.starGraph none).paths.intertwiners (Links5.hadamardConnection i₀ h1 h).paths)
      (t : ι → (Links5.starGraph none).paths.intertwiners
      (Links5.hadamardConnection i₀ h1 h).paths),
      IsOpenString (R := (Links5.hadamardConnection i₀ h1 h).paths) (n := 0) (w := none) s
        ⟨some i₀, ⟨rfl⟩, ⟨rfl⟩⟩ ⟨rfl⟩ ∧
      (∀ j, IsOpenString (R := (Links5.hadamardConnection i₀ h1 h).paths) (n := 1)
      (w := some j) (t j)
        ⟨none, ⟨some i₀, ⟨rfl⟩, ⟨rfl⟩⟩, ⟨rfl⟩⟩ ⟨none, ⟨rfl⟩, ⟨rfl⟩⟩) ∧
      (∀ i j, ⟪vector (t i), vector (t j)⟫_ℂ = if i = j then (Fintype.card ι : ℂ)⁻¹ else 0) ∧
      vector s = ∑ j, H i₀ j • vector (t j) := by
  let α := Links5.hadamardConnection i₀ h1 h
  obtain ⟨s, hs⟩ := exists_openString (R := α.paths) (n := 0) (w := none)
    ⟨some i₀, ⟨rfl⟩, ⟨rfl⟩⟩ ⟨rfl⟩
  choose t ht using fun {w y : Option ι} (l : Links5.StarEdge none w)
    (k : Links5.StarEdge (some i₀) y) (m' : Links5.StarEdge y w) =>
      exists_openString (R := α.paths) (n := 1) (w := w) ⟨y, ⟨some i₀, ⟨rfl⟩, k⟩, m'⟩
      ⟨none, ⟨rfl⟩, l⟩
  refine ⟨s, fun j => t (w := some j) (y := none) ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩, hs, fun j => ht _ _ _,
    fun i j => ?_, ?_⟩
  · obtain rfl | hij := eq_or_ne i j
    · refine (inner_openString (ht _ _ _) (ht _ _ _)).trans ?_
      rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
      have h2 : (Links5.starGraph none).weight (some i) /
        (Links5.starGraph (none : Option ι)).norm ^ 1 =
          (Fintype.card ι : ℝ)⁻¹ := by
        have h3 := Links5.weight_starGraph_none none i
        have h4 : (Links5.starGraph (none : Option ι)).weight none = 1 :=
          (Links5.starGraph none).weight_base
        rw [h4] at h3
        rw [Links5.norm_starGraph, pow_one, eq_inv_of_mul_eq_one_right h3.symm, div_eq_mul_inv,
          ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      exact congrArg Complex.ofReal h2 |>.trans (Complex.ofReal_inv _)
    · rw [if_neg hij]
      exact inner_openString_of_ne (fun e => hij (Option.some_injective _ e)) (ht _ _ _) (ht _ _ _)
  · refine (vector_openString_connection (α := α) (x := some i₀) (z := none) hs ht).trans ?_
    refine (Fintype.sum_option _).trans ((congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun l _ => absurd l.down Bool.false_ne_true)
      (Finset.sum_congr rfl fun j _ => ?_)).trans (zero_add _))
    refine (Fintype.sum_subsingleton _ (⟨rfl⟩ : Links5.StarEdge none (some j))).trans ?_
    refine (Fintype.sum_option _).trans (Eq.trans (congrArg₂ (· + ·) ?_
      (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_)) (add_zero _))
    · have : ∀ x y : Option ι, Subsingleton (Links5.StarEdge x y) := fun _ _ => inferInstance
      exact (@Fintype.sum_subsingleton _ _ _ _ (this _ _) _ ⟨rfl⟩).trans
        (@Fintype.sum_subsingleton _ _ _ _ (this _ _) _ ⟨rfl⟩)
    · exact absurd k.down Bool.false_ne_true.symm

/-- The square of the norm of an open string `(ξ m, η)` of length `n` for the weight printed on p.
16, where the vertical edge `m` goes from `x` to `w`. -/
noncomputable def printedWeight (K L : PointedGraph) (x : K.Vertex) (w : L.Vertex) (n : ℕ) : ℝ :=
  K.weight x / L.weight w * (K.weight x / K.norm ^ n) * (L.weight w / L.norm ^ n)

/-- The weight, as we read it in the source, is not kept when open strings are prolonged. In the last example it gives the
norm `1` to `s` and to each of the orthogonal vectors `t j`, whose coefficients have absolute value
`1`. -/
theorem sum_printedWeight_starGraph {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (i₀ : ι) :
    printedWeight (Links5.starGraph (some i₀)) (Links5.starGraph (none : Option ι)) (some i₀)
    none 0 = 1 ∧
      ∀ j : ι, printedWeight (Links5.starGraph (some i₀)) (Links5.starGraph none) none (some j)
      1 = 1 := by
  have h0 : √(Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  have h1 : (Links5.starGraph (some i₀)).weight (some i₀) = 1 :=
    (Links5.starGraph (some i₀)).weight_base
  have h2 : (Links5.starGraph (none : Option ι)).weight none = 1 :=
    (Links5.starGraph none).weight_base
  refine ⟨by simp [printedWeight, h1, h2], fun j => ?_⟩
  have h3 := (Links5.weight_starGraph_none none j).symm.trans h2
  have h4 := (Links5.weight_starGraph_none (some i₀) i₀).trans (congrArg _ h1)
  have h5 := right_ne_zero_of_mul_eq_one h3
  change (Links5.starGraph (some i₀)).weight none / (Links5.starGraph none).weight (some j) *
    ((Links5.starGraph (some i₀)).weight none / √(Fintype.card ι) ^ 1) *
      ((Links5.starGraph none).weight (some j) / √(Fintype.card ι) ^ 1) = 1
  rw [h4]
  field_simp

/-- The combinations of open strings are dense. -/
theorem dense_span_openString (R : PathSystem L) : Dense (Submodule.span ℂ {v : R.Space |
    ∃ n w, ∃ (ρ : R.path n w) (η : L.Path n w) (x : L.paths.intertwiners R),
      IsOpenString x ρ η ∧ vector x = v} : Set R.Space) := by
  refine (dense_range_vector R).mono (Set.range_subset_iff.2 fun x => ?_)
  obtain ⟨n, h⟩ := (Links5.eventually_startsAt x).exists
  rw [← Links5.ofLevel_eq_vector h, Links5.eq_sum_single (x.1 n)]
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun ρ _ => Submodule.sum_mem _
    fun η _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨y, hy⟩ := exists_openString ρ η
  exact ⟨n, w, ρ, η, y, hy, hy.vector_eq⟩

end Published5.OpenStringsSanity
