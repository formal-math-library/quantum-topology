import Canon.Lemmas.Links2.Paragroup.StringMatrix
import Canon.Published2.Paragroup.StringMatrix

/-!
# Tests of string algebras as matrices

There is one edge from `⋆` to each of the chosen vertices, and for one vertex `v` the paths start at
`v`.  A string goes to a matrix with one entry, and the unit goes to the diagonal matrix of the
projections onto the strings from one vertex.  The strings that start at one vertex alone make up
the corner that such a projection cuts out.
-/

namespace Published2.Paragroup.StringGraph.MatrixSanity

open Matrix

variable {V : Type}

section Matrix

variable {S : Set V} [Finite S] [Nonempty S]

open Classical in
/-- There is one edge from `⋆` to every vertex of `S`, and none to the other vertices. -/
theorem card_start (K : WeightedGraph V) (v : V) :
    Nat.card ((K.strings S).Start v) = if v ∈ S then 1 else 0 := by
  split_ifs with h
  · have : Unique (PLift (v ∈ S)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
    exact Nat.card_unique
  · have : IsEmpty (PLift (v ∈ S)) := ⟨fun e => h e.down⟩
    exact Nat.card_of_isEmpty

/-- The paths for one vertex `v` start at `v`. -/
theorem entry_eq (K : WeightedGraph V) {v : V} {n : ℕ} {w : V} (p : (K.strings {v}).Path n w) :
    p.entry = v := by
  induction p with
  | start s => exact s.down
  | snoc e p ih => exact ih

variable {Γ : StringGraph V} (hΓ : ∀ v, Γ.Start v → v ∈ S)

open Classical in
/-- A string goes to the matrix whose only entry has the place given by the first edges of its two
paths. -/
theorem toMatrix_string {n : ℕ} {v : V} (p q : Γ.Path n v) (s t : Σ v, Γ.Start v) :
    toMatrix hΓ (Γ.ofLevel n (string p q)) s t = if (p.split hΓ).1 = s ∧ (q.split hΓ).1 = t then
      (Γ.strings S).ofLevel n (string (p.split hΓ).2 (q.split hΓ).2) else 0 :=
  StringGraph.toMatrix_string hΓ p q s t

open Classical in
/-- The unit goes to the diagonal matrix of the projections onto the strings from one vertex. -/
theorem toMatrix_one (s t : Σ v, Γ.Start v) : toMatrix hΓ 1 s t =
    if s = t then (Γ.strings S).ofLevel 0 ((Γ.strings S).startProj 0 s.1) else 0 :=
  StringGraph.toMatrix_one hΓ s t

/-- The map to the matrices commutes with the star. -/
theorem star_toMatrix (x : Γ.Alg) : toMatrix hΓ (star x) = star (toMatrix hΓ x) :=
  StringGraph.star_toMatrix hΓ x

/-- The map to the matrices is injective. -/
theorem injective_toMatrix : Function.Injective (toMatrix hΓ) :=
  StringGraph.injective_toMatrix hΓ

end Matrix

/-! ### The strings from one vertex -/

/-- The graph whose strings start at the vertex `v` alone. -/
def stringsFrom (K : WeightedGraph V) (v : V) : StringGraph V :=
  K.strings {v}

open Classical in
/-- The entries of the matrix of a combination of strings. -/
theorem levelMatrix_apply {S : Set V} [Finite S] [Nonempty S] {Γ : StringGraph V}
    (hΓ : ∀ v, Γ.Start v → v ∈ S) {n : ℕ} (x : Γ.Level n) (s t : Σ v, Γ.Start v)
    (w : V) (p q : (Γ.strings S).Path n w) : levelMatrix hΓ n x s t w p q = ∑ p', ∑ q',
      if p'.split hΓ = (s, p) ∧ q'.split hΓ = (t, q) then x w p' q' else 0 := by
  change (removeStart hΓ s n w * x w * (removeStart hΓ t n w)ᴴ) p q = _
  rw [mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [conjTranspose_apply, removeStart, removeStart, of_apply, of_apply]
  by_cases hp : p'.split hΓ = (s, p) <;> by_cases hq : q'.split hΓ = (t, q) <;> simp [hp, hq]

variable (K : WeightedGraph V) {S : Set V} {v : V} (hv : v ∈ S)

/-- The one edge from `⋆`. -/
abbrev start (v : V) : Σ w, (stringsFrom K v).Start w := ⟨v, ⟨rfl⟩⟩

theorem eq_start (s : Σ w, (stringsFrom K v).Start w) : s = start K v := by
  obtain ⟨_, ⟨rfl⟩⟩ := s
  rfl

include hv in
/-- The strings from `v` start at a vertex of `S`. -/
theorem mem_of_start (w : V) (h : (stringsFrom K v).Start w) : w ∈ S := by
  obtain ⟨rfl⟩ := h
  exact hv

/-- The projection onto the strings from `v` is the same at every level. -/
theorem ofLevel_startProj (Γ : StringGraph V) (n : ℕ) (v : V) :
    Γ.ofLevel n (Γ.startProj n v) = Γ.ofLevel 0 (Γ.startProj 0 v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Γ.incl_startProj, Γ.ofLevel_incl, ih]

variable [Finite S] [Nonempty S]

/-- A combination of strings from `v`, as one of strings from all the vertices of `S`. -/
noncomputable def ofVertex (x : (stringsFrom K v).Alg) : (K.strings S).Alg :=
  toMatrix (mem_of_start K hv) x (start K v) (start K v)

/-- This map is multiplicative. -/
theorem ofVertex_mul (x y : (stringsFrom K v).Alg) :
    ofVertex K hv (x * y) = ofVertex K hv x * ofVertex K hv y := by
  rw [ofVertex, map_mul, mul_apply]
  exact Fintype.sum_eq_single (start K v) fun s h => absurd (eq_start K s) h

/-- This map is injective. -/
theorem injective_ofVertex : Function.Injective (ofVertex K hv) := fun x y h =>
  injective_toMatrix (mem_of_start K hv) <| Matrix.ext fun s t => by
    rw [eq_start K s, eq_start K t]
    exact h

/-- The unit goes to the projection onto the strings from `v`. -/
theorem ofVertex_one : ofVertex K hv 1 = (K.strings S).ofLevel 0 ((K.strings S).startProj 0 v) :=
  (toMatrix_one (mem_of_start K hv) _ _).trans (if_pos rfl)

/-- A path that enters the graph at `v` comes from a path among those from `v`. -/
theorem exists_path {n : ℕ} {w : V} (p : (K.strings S).Path n w) (hp : p.entry = v) :
    ∃ q : (stringsFrom K v).Path n w, q.split (mem_of_start K hv) = (start K v, p) := by
  induction n generalizing w with
  | zero =>
    cases p with | start s
    obtain rfl : w = v := hp
    exact ⟨.start ⟨rfl⟩, rfl⟩
  | succ n ih =>
    cases p with | snoc e p
    obtain ⟨q, hq⟩ := ih p hp
    refine ⟨.snoc e q, ?_⟩
    change ((q.split (mem_of_start K hv)).1, Path.snoc (Γ := K.strings S) e
      (q.split (mem_of_start K hv)).2) = _
    rw [hq]

/-- **The strings from one vertex.** The algebra of the strings that start at a vertex `v` of `S` is
the corner that the projection onto these strings cuts out of the algebra of all strings that start
at vertices of `S`. -/
theorem range_ofVertex : Set.range (ofVertex K hv) =
    {x | (K.strings S).ofLevel 0 ((K.strings S).startProj 0 v) * x *
      (K.strings S).ofLevel 0 ((K.strings S).startProj 0 v) = x} := by
  classical
  ext x
  constructor
  · rintro ⟨x, rfl⟩
    change _ * _ * _ = _
    rw [← ofVertex_one K hv, ← ofVertex_mul, ← ofVertex_mul, one_mul, mul_one]
  · intro hx
    obtain ⟨n, y, rfl⟩ := (K.strings S).exists_ofLevel x
    have hy : (K.strings S).startProj n v * y * (K.strings S).startProj n v = y := by
      refine (K.strings S).injective_ofLevel n ?_
      rw [map_mul, map_mul, ofLevel_startProj]
      exact hx
    have hy' (w : V) (p q : (K.strings S).Path n w) (h : y w p q ≠ 0) :
        p.entry = v ∧ q.entry = v := by
      rw [← hy, Pi.mul_apply, Pi.mul_apply, startProj, mul_diagonal, diagonal_mul] at h
      by_contra hpq
      rw [not_and_or] at hpq
      rcases hpq with hp | hq
      · rw [if_neg hp, zero_mul, zero_mul] at h
        exact h rfl
      · rw [if_neg hq, mul_zero] at h
        exact h rfl
    suffices h : ∃ z, levelMatrix (mem_of_start K hv) n z (start K v) (start K v) = y by
      obtain ⟨z, rfl⟩ := h
      exact ⟨(stringsFrom K v).ofLevel n z, toMatrix_ofLevel _ _ _ _⟩
    refine ⟨fun w => of fun p q => y w (p.split (mem_of_start K hv)).2
      (q.split (mem_of_start K hv)).2, funext fun w => Matrix.ext fun p q => ?_⟩
    rw [levelMatrix_apply]
    by_cases h0 : y w p q = 0
    · refine (Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' _ => ?_).trans h0.symm
      split_ifs with h
      · rw [of_apply, h.1, h.2, h0]
      · rfl
    · obtain ⟨p₀, hp₀⟩ := exists_path K hv p (hy' w p q h0).1
      obtain ⟨q₀, hq₀⟩ := exists_path K hv q (hy' w p q h0).2
      rw [Finset.sum_eq_single p₀, Finset.sum_eq_single q₀, if_pos ⟨hp₀, hq₀⟩, of_apply, hp₀, hq₀]
      · exact fun q' _ h => if_neg fun h' => h (Path.injective_split _ (h'.2.trans hq₀.symm))
      · exact fun h => absurd (Finset.mem_univ _) h
      · exact fun p' _ h => Finset.sum_eq_zero fun q' _ =>
          if_neg fun h' => h (Path.injective_split _ (h'.1.trans hp₀.symm))
      · exact fun h => absurd (Finset.mem_univ _) h

end Published2.Paragroup.StringGraph.MatrixSanity
