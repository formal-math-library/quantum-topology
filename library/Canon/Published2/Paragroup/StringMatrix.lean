import Canon.Lemmas.Links2.Paragroup.StringAlgebra

/-!
# String algebras as matrices over the string algebra of a graph

The strings of a weighted graph may start at one vertex, or at the vertices of a finite set.  When
`⋆` is joined to these vertices by other numbers of edges, the first edges of the two paths of a
string give it a place in a matrix, whose entries are strings of the graph.

## Main definitions

* `Published2.Paragroup.WeightedGraph.strings`: the graph whose strings start at given vertices.
* `Published2.Paragroup.StringGraph.toMatrix`: strings as matrices, indexed by their first edges.
-/

open Matrix

namespace Published2.Paragroup

/-- The graph whose strings start at the vertices of a finite set `S` that is not empty: `⋆` is
joined to each of these vertices by one edge. For `S = {v}` the strings are the pairs of paths that
start at the vertex `v`.

See more: asaeda-haagerup-exotic-subfactors p.14
Convention: the source fixes one vertex of `V₀`; here several of them are allowed, and the strings from one vertex are those between two copies of the projection `startProj` onto the paths from it. -/
abbrev WeightedGraph.strings {V : Type} (K : WeightedGraph V) (S : Set V) [Finite S] [Nonempty S] :
    StringGraph V where
  toWeightedGraph := K
  Start v := PLift (v ∈ S)
  finite_start :=
    .of_equiv S ⟨fun v => ⟨v, ⟨v.2⟩⟩, fun s => ⟨s.1, s.2.down⟩, fun _ => rfl, fun _ => rfl⟩
  nonempty_start := Nonempty.map (fun v : S => ⟨v, ⟨v.2⟩⟩) ‹_›

namespace StringGraph

variable {V : Type} {Γ : StringGraph V} {S : Set V} [Finite S] [Nonempty S]
  (hΓ : ∀ v, Γ.Start v → v ∈ S)

/-- The first edge of a path, and the path with that edge forgotten. -/
def Path.split : ∀ {n : ℕ} {v : V}, Γ.Path n v → (Σ v, Γ.Start v) × (Γ.strings S).Path n v
  | 0, v, .start s => (⟨v, s⟩, .start ⟨hΓ v s⟩)
  | _, _, .snoc e p => (p.split.1, .snoc e p.split.2)

theorem Path.injective_split {n : ℕ} {v : V} :
    Function.Injective (Path.split hΓ : Γ.Path n v → _) := by
  induction n generalizing v with
  | zero =>
    rintro ⟨s⟩ ⟨t⟩ h
    rw [sigma_mk_injective (Prod.mk.inj h).1]
  | succ n ih =>
    intro p q h
    cases p with | snoc e p
    cases q with | snoc f q
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, h2⟩ := Path.snoc.inj h2
    rw [ih (Prod.ext h1 (eq_of_heq h2))]

noncomputable instance : Fintype (Σ v, Γ.Start v) := @Fintype.ofFinite _ Γ.finite_start

open Classical in
/-- The matrix that forgets the first edge of a path if it is `s`, and sends the other paths to
zero. -/
noncomputable def removeStart (s : Σ v, Γ.Start v) (n : ℕ) (v : V) :
    Matrix ((Γ.strings S).Path n v) (Γ.Path n v) ℂ :=
  of fun p q => if q.split hΓ = (s, p) then 1 else 0

theorem sum_removeStart (n : ℕ) (v : V) :
    ∑ s, (removeStart hΓ s n v)ᴴ * removeStart hΓ s n v = 1 := by
  classical
  ext q q'
  have h (s) (p : (Γ.strings S).Path n v) :
      (removeStart hΓ s n v)ᴴ q p * removeStart hΓ s n v p q' =
        if q.split hΓ = (s, p) then (if q = q' then 1 else 0) else 0 := by
    rw [conjTranspose_apply, removeStart, of_apply, of_apply]
    split_ifs with h1 h2 h3 h4
    · simp
    · exact absurd (Path.injective_split hΓ (h1.trans h2.symm)) h3
    · exact absurd (h4 ▸ h1) h2
    · simp
    · simp
    · simp
  simp only [Matrix.sum_apply, mul_apply, h]
  rw [← Fintype.sum_prod_type', Finset.sum_ite_eq, if_pos (Finset.mem_univ _), one_apply]

theorem removeStart_succ (s : Σ v, Γ.Start v) (n : ℕ) (v : V) : removeStart hΓ s (n + 1) v =
    (blockDiagonal' fun e : EdgeTo Γ.graph v => removeStart hΓ s n e.source).submatrix
      ((Γ.strings S).pathSuccEquiv n v) (Γ.pathSuccEquiv n v) := by
  classical
  ext p q
  cases p with | snoc e p
  cases q with | snoc f q
  change (if ((q.split hΓ).1, Path.snoc (Γ := Γ.strings S) f (q.split hΓ).2) = (s, .snoc e p) then
      (1 : ℂ) else 0) =
        (blockDiagonal' fun e : EdgeTo Γ.graph v => removeStart hΓ s n e.source) ⟨e, p⟩ ⟨f, q⟩
  obtain rfl | h := eq_or_ne e f
  · rw [blockDiagonal'_apply_eq]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (eq_of_heq (Path.snoc.inj h2).2)
  · rw [blockDiagonal'_apply_ne _ _ _ h, if_neg]
    exact fun h1 => h (Path.snoc.inj (Prod.mk.inj h1).2).1.symm

/-- The strings of length `n` as matrices, indexed by their first edges. -/
noncomputable def levelMatrix (n : ℕ) :
    Γ.Level n →ₙₐ[ℂ] Matrix (Σ v, Γ.Start v) (Σ v, Γ.Start v) ((Γ.strings S).Level n) where
  toFun x := of fun s t v => removeStart hΓ s n v * x v * (removeStart hΓ t n v)ᴴ
  map_smul' c x := by
    ext s t v : 3
    simp
  map_zero' := by
    ext s t v : 3
    simp
  map_add' x y := by
    ext s t v : 3
    simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' x y := Matrix.ext fun s t => funext fun v => by
    rw [mul_apply, Finset.sum_apply, of_apply, Pi.mul_apply]
    calc _ = removeStart hΓ s n v * x v *
        (∑ r, (removeStart hΓ r n v)ᴴ * removeStart hΓ r n v) * y v * (removeStart hΓ t n v)ᴴ := by
          simp only [sum_removeStart, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, Pi.mul_apply, of_apply]

theorem levelMatrix_incl (n : ℕ) (x : Γ.Level n) (s t : Σ v, Γ.Start v) :
    levelMatrix hΓ (n + 1) (Γ.incl n x) s t = (Γ.strings S).incl n (levelMatrix hΓ n x s t) := by
  funext v
  change removeStart hΓ s (n + 1) v *
    (blockDiagonal' fun e : EdgeTo Γ.graph v => x e.source).submatrix
      (Γ.pathSuccEquiv n v) (Γ.pathSuccEquiv n v) * (removeStart hΓ t (n + 1) v)ᴴ =
      (blockDiagonal' fun e : EdgeTo Γ.graph v => removeStart hΓ s n e.source * x e.source *
        (removeStart hΓ t n e.source)ᴴ).submatrix ((Γ.strings S).pathSuccEquiv n v)
          ((Γ.strings S).pathSuccEquiv n v)
  rw [removeStart_succ, removeStart_succ, submatrix_mul_equiv, conjTranspose_submatrix,
    submatrix_mul_equiv, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]

theorem levelMatrix_inclOfLE {m n : ℕ} (h : m ≤ n) (x : Γ.Level m) (s t : Σ v, Γ.Start v) :
    levelMatrix hΓ n (Γ.inclOfLE h x) s t = (Γ.strings S).inclOfLE h (levelMatrix hΓ m x s t) := by
  induction h with
  | refl => rw [Γ.inclOfLE_self, (Γ.strings S).inclOfLE_self]; rfl
  | step h ih =>
    rw [Γ.inclOfLE_succ h, (Γ.strings S).inclOfLE_succ h, StarAlgHom.comp_apply,
      StarAlgHom.comp_apply, levelMatrix_incl, ih]

/-- The string algebra of a graph in which `⋆` is joined only to vertices of a finite set `S`, as an
algebra of matrices over the algebra of the strings that start at these vertices. The rows and
columns are indexed by the edges from `⋆`. A string with the first edges `s` and `t` goes to the
matrix that is zero outside the place `(s, t)` and has there the same string with these two edges
forgotten.

See more: standard textbooks -/
noncomputable def toMatrix :
    Γ.Alg →ₙₐ[ℂ] Matrix (Σ v, Γ.Start v) (Σ v, Γ.Start v) (Γ.strings S).Alg :=
  have := Classical.decEq (Σ v, Γ.Start v)
  DirectLimit.NonUnitalAlgebra.lift Γ.Level _ _
    (fun n =>
      ((Γ.strings S).ofLevel n).toAlgHom.mapMatrix.toNonUnitalAlgHom.comp (levelMatrix hΓ n))
    fun _ n h x => Matrix.ext fun s t =>
      (congrArg ((Γ.strings S).ofLevel n) (levelMatrix_inclOfLE hΓ h x s t)).trans
        (DirectLimit.Algebra.of_f ..)

end StringGraph

end Published2.Paragroup
