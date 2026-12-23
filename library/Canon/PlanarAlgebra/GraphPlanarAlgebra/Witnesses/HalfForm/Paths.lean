/-
Edge paths and nested extrema in the graph planar algebra.
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Witnesses.HalfForm

/-!
# Nested extrema in the graph planar algebra

In the state sum of a bipartite graph nested maxima sum over the edge paths on the strands which
they close, and nested minima ask for one path on their strands, traversed in both directions.  Both
are weighted by the square root of the ratio of the weights of the ends.

## Main definitions

* `BipartiteMultigraph.HalfForm.back`: a path traversed backwards.
* `BipartiteMultigraph.HalfForm.bend`: the weight of nested extrema.

## Main results

* `BipartiteMultigraph.HalfForm.foldl_maxes`, `BipartiteMultigraph.HalfForm.foldl_mins`: nested
  extrema.
* `BipartiteMultigraph.HalfForm.pathSum_back`: sums over edge paths may be taken from either end.
-/

open ShadedPlanar

noncomputable section

namespace BipartiteMultigraph.HalfForm

universe u

variable {V : Type u} {G : BipartiteMultigraph V}

/-! ### Paths -/

/-- A path of two parts. -/
theorem isPath_append_iff {v w : V} {l m : List G.Dart} :
    IsPath v (l ++ m) w ↔ ∃ u, IsPath v l u ∧ IsPath u m w := by
  induction l generalizing v with
  | nil => exact ⟨fun h => ⟨v, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩
  | cons d l ih =>
    simp only [List.cons_append, IsPath, ih]
    exact ⟨fun ⟨h, u, h', h''⟩ => ⟨u, ⟨h, h'⟩, h''⟩, fun ⟨u, ⟨h, h'⟩, h''⟩ => ⟨h, u, h', h''⟩⟩

/-- A path has one end. -/
theorem isPath_end {v w w' : V} {l : List G.Dart} (h : IsPath v l w) (h' : IsPath v l w') :
    w = w' := by
  induction l generalizing v with
  | nil => exact h.symm.trans h'
  | cons d l ih => exact ih h.2 h'.2

/-- The vertex at the end of the first part of a path. -/
theorem vertexAt_append {v w : V} {l : List G.Dart} (h : IsPath v l w) (m : List G.Dart) :
    vertexAt (v, l ++ m) l.length = w := by
  induction l generalizing v with
  | nil => exact h
  | cons d l ih =>
    rw [← ih h.2]
    rcases l with - | ⟨e, l⟩ <;> simp [vertexAt, List.getLast?_cons]

/-- Vertices are counted from the left, in two steps. -/
theorem vertexAt_add (v : V) (l : List G.Dart) (p k : ℕ) :
    vertexAt (v, l) (p + k) = vertexAt (vertexAt (v, l) p, l.drop p) k := by
  simp only [vertexAt, List.take_add, List.getLast?_append]
  cases ((l.drop p).take k).getLast? <;> rfl

/-- The vertices on the left of a row do not depend on what follows. -/
theorem vertexAt_append_of_le (v : V) {l : List G.Dart} {p : ℕ} (hp : p ≤ l.length)
    (m : List G.Dart) : vertexAt (v, l ++ m) p = vertexAt (v, l) p := by
  simp only [vertexAt, List.take_append_of_le_length hp]

/-- The path traversed backwards. -/
def back (l : List G.Dart) : List G.Dart := l.reverse.map Dart.rev

/-- A path traversed backwards twice is the path. -/
theorem back_back (l : List G.Dart) : back (back l) = l := by
  simp [back, Function.comp_def, Dart.rev_rev]

/-- The first edge becomes the last. -/
theorem back_cons (d : G.Dart) (l : List G.Dart) : back (d :: l) = back l ++ [d.rev] := by
  simp [back]

/-- A path traversed backwards has as many edges. -/
theorem length_back (l : List G.Dart) : (back l).length = l.length := by
  simp [back]

/-- Traversing backwards may be moved to the other side of an equation. -/
theorem back_eq_iff {l m : List G.Dart} : back l = m ↔ l = back m :=
  ⟨fun h => by rw [← h, back_back], fun h => by rw [h, back_back]⟩

variable (lam : V → ℝ)

/-- The product of the square roots of the ratios of the weights along a list of edges. -/
def bend (l : List G.Dart) : ℂ :=
  (l.map fun d => (Real.sqrt (lam d.dst / lam d.src) : ℂ)).prod

variable {lam}

/-- The square roots of the ratios of the weights along two edges multiply to that along both. -/
theorem sqrt_mul_sqrt (hlam : IsSpinVector lam) (a b c : V) :
    (Real.sqrt (lam b / lam a) : ℂ) * (Real.sqrt (lam c / lam b) : ℂ) =
      (Real.sqrt (lam c / lam a) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_pos (hlam b) (hlam a)).le, mul_comm,
    div_mul_div_cancel₀ (hlam b).ne']

/-- Along a path the product only depends on the ends. -/
theorem bend_of_isPath (hlam : IsSpinVector lam) {v w : V} {l : List G.Dart} (h : IsPath v l w) :
    bend lam l = (Real.sqrt (lam w / lam v) : ℂ) := by
  induction l generalizing v with
  | nil =>
    cases h
    simp [bend, div_self (hlam _).ne']
  | cons d l ih =>
    rw [bend, List.map_cons, List.prod_cons, h.1, ← sqrt_mul_sqrt hlam v d.dst w, ← ih h.2, bend]

/-! ### Sums over paths -/

section Sum

variable [Fintype V]

/-- The sum over paths only depends on the values at the paths. -/
theorem pathSum_congr {k : ℕ} {v : V} {F F' : List G.Dart → ℂ}
    (h : ∀ l w, l.length = k → IsPath v l w → F l = F' l) : G.pathSum k v F = G.pathSum k v F' := by
  induction k generalizing v F F' with
  | zero => exact h [] v rfl rfl
  | succ k ih =>
    exact Finset.sum_congr rfl fun e _ => ih fun l w hl hp =>
      h _ w (congrArg (· + 1) hl) ⟨rfl, hp⟩

/-- A factor may be taken out of the sum. -/
theorem mul_pathSum (c : ℂ) (k : ℕ) (v : V) (F : List G.Dart → ℂ) :
    c * G.pathSum k v F = G.pathSum k v fun l => c * F l := by
  induction k generalizing v F with
  | zero => rfl
  | succ k ih => simp only [pathSum, Finset.mul_sum, ih]

/-- The sum of zeros. -/
theorem pathSum_zero (k : ℕ) (v : V) : G.pathSum k v (fun _ : List G.Dart => 0) = 0 := by
  have := mul_pathSum 0 k v fun _ : List G.Dart => 0
  simpa using this.symm

/-- A sum with one term. -/
theorem pathSum_eq_single {v w : V} {m : List G.Dart} (hm : IsPath v m w) {F : List G.Dart → ℂ}
    (h : ∀ l, l ≠ m → F l = 0) : G.pathSum m.length v F = F m := by
  induction m generalizing v F with
  | nil => rfl
  | cons d m ih =>
    obtain ⟨a, b, i⟩ := d
    obtain ⟨rfl, hm⟩ := hm
    refine (Finset.sum_eq_single ⟨b, i⟩ (fun e _ he => ?_) (by simp)).trans
      (ih hm fun l hl => h _ fun e => hl (List.cons.inj e).2)
    refine (pathSum_congr fun l w _ _ => h _ fun e' => he ?_).trans (pathSum_zero _ _)
    have := (List.cons.inj e').1
    rw [Dart.mk.injEq] at this
    exact Sigma.ext this.2.1 this.2.2

open Classical in
/-- The sum over paths as a sum over a finite set. -/
theorem exists_finset_paths (k : ℕ) (v : V) : ∃ S : Finset (List G.Dart),
    (∀ l, l ∈ S ↔ l.length = k ∧ ∃ w, IsPath v l w) ∧ ∀ F, G.pathSum k v F = ∑ l ∈ S, F l := by
  induction k generalizing v with
  | zero => exact ⟨{[]}, fun l => by simp +contextual [IsPath], fun F => by simp [pathSum]⟩
  | succ k ih =>
    choose S hS hF using ih
    have hd : ∀ {e e' : Σ w : V, Fin (G.adj v w)} {l l' : List G.Dart},
        (⟨v, e.1, e.2⟩ :: l : List G.Dart) = ⟨v, e'.1, e'.2⟩ :: l' → e = e' := by
      intro e e' l l' h
      have := (List.cons.inj h).1
      rw [Dart.mk.injEq] at this
      exact Sigma.ext this.2.1 this.2.2
    refine ⟨Finset.univ.biUnion fun e : Σ w : V, Fin (G.adj v w) =>
      (S e.1).image (List.cons ⟨v, e.1, e.2⟩), fun l => ?_, fun F => ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, hS]
      constructor
      · rintro ⟨e, l, ⟨hl, w, hw⟩, rfl⟩
        exact ⟨congrArg (· + 1) hl, w, rfl, hw⟩
      · rintro ⟨hl, w, hw⟩
        obtain - | ⟨⟨a, b, i⟩, l⟩ := l
        · simp at hl
        · obtain ⟨rfl, hw⟩ := hw
          exact ⟨⟨b, i⟩, l, ⟨Nat.succ_injective hl, w, hw⟩, rfl⟩
    · rw [Finset.sum_biUnion fun e _ e' _ hne => Finset.disjoint_left.2 fun l hl hl' => ?_]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_image fun l _ l' _ h => (List.cons.inj h).2, hF]
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hl
        obtain ⟨m', -, h⟩ := Finset.mem_image.1 hl'
        exact hne (hd h).symm

/-- The sum over the paths between two vertices may be taken from either end. -/
theorem pathSum_back {k : ℕ} {v w : V} {F : List G.Dart → ℂ}
    (h : ∀ l u, IsPath v l u → F l ≠ 0 → u = w)
    (h' : ∀ l u, IsPath w l u → F (back l) ≠ 0 → u = v) :
    G.pathSum k v F = G.pathSum k w fun l => F (back l) := by
  obtain ⟨S, hS, hF⟩ := exists_finset_paths (G := G) k v
  obtain ⟨T, hT, hF'⟩ := exists_finset_paths (G := G) k w
  rw [hF, hF']
  refine Finset.sum_bij_ne_zero (fun l _ _ => back l) (fun l hl h0 => ?_)
    (fun l _ _ m _ _ e => by rw [← back_back l, e, back_back]) (fun l hl h0 => ?_)
    fun l _ _ => by rw [back_back]
  · obtain ⟨hk, u, hu⟩ := (hS l).1 hl
    obtain rfl := h l u hu h0
    exact (hT _).2 ⟨by rw [length_back, hk], v, hu.reverse⟩
  · obtain ⟨hk, u, hu⟩ := (hT l).1 hl
    obtain rfl := h' l u hu h0
    exact ⟨back l, (hS _).2 ⟨by rw [length_back, hk], w, hu.reverse⟩, h0, back_back l⟩

variable {ι : Type} {X : ι → Colour} {x : ∀ i, G.Loop (X i) → ℂ}
  {F : (G.Row → ℂ) → Slice ι → G.Row → ℂ}

/-- Nested maxima sum over the paths on the strands which they close. -/
theorem foldl_maxes (hF : ∀ Ψ p, F Ψ (Slice.max p) = sliceStep lam x (Slice.max p) Ψ) (v : V)
    (k : ℕ) (l r : List G.Dart) (Ψ : G.Row → ℂ) :
    (maxes l.length k).foldl F Ψ (v, l ++ r) = G.pathSum k (vertexAt (v, l ++ r) l.length) fun m =>
      bend lam m * Ψ (v, l ++ m ++ (back m ++ r)) := by
  induction k generalizing l r with
  | zero => simp [pathSum, maxes, bend, back]
  | succ k ih =>
    rw [maxes_succ, List.foldl_concat, hF, pathSum]
    simp only [sliceStep, List.take_left, List.drop_left]
    refine Finset.sum_congr rfl fun e _ => ?_
    set d : G.Dart := ⟨vertexAt (v, l ++ r) l.length, e.1, e.2⟩
    have h := ih (l ++ [d]) (d.rev :: r)
    have hd : vertexAt (v, l ++ [d] ++ d.rev :: r) (l ++ [d]).length = e.1 := by
      simp [vertexAt, List.take_append, d]
    rw [hd, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at h
    rw [List.append_assoc l]
    refine (congrArg _ h).trans ((mul_pathSum _ _ _ _).trans (pathSum_congr fun m w _ _ => ?_))
    rw [← mul_assoc, back_cons]
    simp [bend, d]

open Classical in
/-- Nested minima ask for one path on their strands, traversed in both directions. -/
theorem foldl_mins (hF : ∀ Ψ p, F Ψ (Slice.min p) = sliceStep lam x (Slice.min p) Ψ) (v : V)
    (l r : List G.Dart) {m m' : List G.Dart} (hm : m'.length = m.length) (Ψ : G.Row → ℂ) :
    (mins l.length m.length).foldl F Ψ (v, l ++ m ++ (m' ++ r)) =
      if m' = back m then bend lam m * Ψ (v, l ++ r) else 0 := by
  induction m generalizing l r m' Ψ with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 hm
    simp [mins, bend, back]
  | cons d m ih =>
    obtain rfl | ⟨m', e, rfl⟩ := m'.eq_nil_or_concat
    · simp at hm
    have h := ih (l ++ [d]) (e :: r) (m' := m') (by simpa using hm) (F Ψ (Slice.min l.length))
    rw [List.length_append, List.length_singleton] at h
    have h2 : F Ψ (Slice.min l.length) (v, l ++ [d] ++ e :: r) =
        if e = d.rev then (Real.sqrt (lam d.dst / lam d.src) : ℂ) * Ψ (v, l ++ r) else 0 := by
      rw [hF]
      simp [sliceStep]
    rw [h2] at h
    have h3 : m' ++ [e] = back (d :: m) ↔ m' = back m ∧ e = d.rev := by
      rw [back_cons]
      exact ⟨fun H => (List.append_inj' H rfl).imp_right List.singleton_inj.1,
        fun ⟨H, H'⟩ => by rw [H, H']⟩
    rw [List.length_cons, mins_succ, List.foldl_cons, List.concat_eq_append]
    simp only [List.append_assoc, List.nil_append, List.cons_append] at h ⊢
    rw [h]
    simp only [h3]
    split_ifs <;> simp_all [bend, mul_assoc, mul_comm]

/-- A minimum does not see the strands on the right of a row. -/
theorem sliceStep_min_append {x' : ∀ i, G.Loop (X i) → ℂ} {a : ℂ} {v : V}
    {r : List G.Dart} {c p : ℕ} {Φ Φ' : G.Row → ℂ}
    (h : ∀ l, l.length = c → Φ (v, l ++ r) = a * Φ' (v, l)) (hp : p ≤ c) {l : List G.Dart}
    (hl : l.length = c + 2) :
    sliceStep lam x (Slice.min p) Φ (v, l ++ r) = a * sliceStep lam x' (Slice.min p) Φ' (v, l) := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ : ∃ l₁ l₂, l₁ ++ l₂ = l ∧ l₁.length = p :=
    ⟨l.take p, l.drop p, List.take_append_drop p l, by simp; omega⟩
  rcases l₂ with - | ⟨d, - | ⟨e, l₂⟩⟩
  · simp at hl; omega
  · simp at hl; omega
  have h' := h (l₁ ++ l₂) (by simp at hl ⊢; omega)
  simp only [List.append_assoc, List.cons_append] at h' ⊢
  simp only [sliceStep, List.drop_left, List.take_left, h']
  split_ifs
  · ring
  · rw [mul_zero]

/-- A maximum does not see the strands on the right of a row. -/
theorem sliceStep_max_append {x' : ∀ i, G.Loop (X i) → ℂ} {a : ℂ} {v : V}
    {r : List G.Dart} {c p : ℕ} {Φ Φ' : G.Row → ℂ}
    (h : ∀ l, l.length = c → Φ (v, l ++ r) = a * Φ' (v, l)) {l : List G.Dart} (hp : p ≤ l.length)
    (hl : l.length + 2 = c) :
    sliceStep lam x (Slice.max p) Φ (v, l ++ r) = a * sliceStep lam x' (Slice.max p) Φ' (v, l) := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ : ∃ l₁ l₂, l₁ ++ l₂ = l ∧ l₁.length = p :=
    ⟨l.take p, l.drop p, List.take_append_drop p l, by simp; omega⟩
  have key : ∀ {κ : Type} {X : κ → Colour} (x : ∀ i, G.Loop (X i) → ℂ) (m : List G.Dart) Ψ,
      sliceStep lam x (Slice.max l₁.length) Ψ (v, l₁ ++ m) =
        G.pathSum 1 (vertexAt (v, l₁ ++ m) l₁.length) fun n =>
          bend lam n * Ψ (v, l₁ ++ n ++ (back n ++ m)) := fun x m Ψ => by
    rw [← foldl_maxes (x := x) (F := fun Ψ g => sliceStep lam x g Ψ) fun _ _ => rfl]
    rfl
  rw [List.append_assoc, key, key, mul_pathSum, ← List.append_assoc, vertexAt_append_of_le v hp]
  refine pathSum_congr fun n w hn _ => ?_
  have h' := h (l₁ ++ n ++ (back n ++ l₂)) (by simp [length_back, hn] at hl ⊢; omega)
  rw [← List.append_assoc (back n), ← List.append_assoc, h']
  ring

end Sum

end BipartiteMultigraph.HalfForm

end
