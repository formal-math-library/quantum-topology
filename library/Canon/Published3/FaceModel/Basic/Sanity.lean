import Canon.Lemmas.Links3.FaceModel.JonesModel
import Canon.Lemmas.Links3.FaceModel.PathAlgebra
import Canon.Published3.FaceModel.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Tests of face models
-/

namespace Published3.FaceModel

open JonesRep

/-- Property. For a simple graph the walks are those of Mathlib: the vertices that a walk from `a`
to `b` of length `n` visits in turn give a bijection. -/
theorem exists_walk_bijective {V : Type*} (G : SimpleGraph V) (n : ℕ) (a b : V) :
    ∃ f : {p : G.Walk a b // p.length = n} → Walk G.Adj n a b,
      Function.Bijective f ∧ ∀ p (j : Fin (n + 1)), (f p).1 j = p.1.getVert j := by
  refine ⟨fun p => ⟨fun j => p.1.getVert j, p.1.getVert_zero, ?_, fun j => ?_⟩, ⟨?_, ?_⟩,
    fun _ _ => rfl⟩
  · obtain ⟨p, rfl⟩ := p
    exact p.getVert_length
  · exact p.1.adj_getVert_succ (by rw [p.2]; exact j.2)
  · rintro ⟨p, rfl⟩ ⟨q, hq⟩ h
    refine Subtype.ext (SimpleGraph.Walk.ext_getVert_le_length hq.symm fun k hk => ?_)
    exact congrFun (congrArg Subtype.val h) ⟨k, Nat.lt_succ_of_le hk⟩
  · rintro ⟨p, ha, hb, hp⟩
    induction n generalizing a with
    | zero =>
      obtain rfl : a = b := ha.symm.trans hb
      exact ⟨⟨SimpleGraph.Walk.nil, rfl⟩, Subtype.ext (funext fun j => by
        obtain rfl : j = 0 := Fin.ext (by omega)
        exact ha.symm)⟩
    | succ n ih =>
      subst ha
      obtain ⟨q, hq⟩ := ih (p 1) (fun j => p j.succ) rfl hb fun j => hp j.succ
      refine ⟨⟨SimpleGraph.Walk.cons (hp 0) q.1, congrArg (· + 1) q.2⟩,
        Subtype.ext (funext fun j => ?_)⟩
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact congrFun (congrArg Subtype.val hq) j

/-- Value. On the walks of two steps the only generator has the Boltzmann weights as its entries. -/
theorem generator_two {V R : Type*} [DecidableEq V] [Zero R] (adj : V → V → Prop)
    (W : V → V → V → V → R) (a b : V) (p q : Walk adj 2 a b) :
    generator adj W 2 a b 0 p q = W a (q.1 1) b (p.1 1) := by
  have h : ∀ j : Fin (2 + 1), (j : ℕ) ≠ ((0 : Fin (2 - 1)) : ℕ) + 1 → p.1 j = q.1 j := by
    intro j hj
    fin_cases j
    · exact p.2.1.trans q.2.1.symm
    · exact absurd rfl hj
    · exact p.2.2.1.trans q.2.2.1.symm
  rw [generator_of_forall W 0 h]
  exact congrArg₂ (fun x y => W x (q.1 1) y (p.1 1)) q.2.1 q.2.2.1

/-- Value. When the weight of a face is `1` if it leaves the vertex of the walk as it is, and `0`
otherwise, the generators are the identity. -/
theorem generator_eq_one {V R : Type*} [DecidableEq V] [Zero R] [One R] (adj : V → V → Prop) (n : ℕ)
    (a b : V) (i : Fin (n - 1)) :
    generator adj (fun _ d _ u => if u = d then (1 : R) else 0) n a b i = 1 := by
  ext1 p q
  rw [Matrix.one_apply]
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · rw [generator_of_forall _ i h]
    refine if_congr ⟨fun h' => Subtype.ext (funext fun j => ?_), fun h' => by rw [h']⟩ rfl rfl
    by_cases hj : (j : ℕ) = i + 1
    · rwa [show j = ⟨i + 1, by omega⟩ from Fin.ext hj]
    · exact h j hj
  · rw [if_neg fun h' : p = q => h fun j _ => by rw [h']]
    exact if_neg h

/-- Property. Distant generators commute, for all weights. -/
theorem generator_comm_of_add_two_le {V R : Type*} [DecidableEq V] [Fintype V] [CommSemiring R]
    {adj : V → V → Prop} [DecidableRel adj] (W : V → V → V → V → R) (n : ℕ) (a b : V)
    (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j) :
    generator adj W n a b i * generator adj W n a b j =
      generator adj W n a b j * generator adj W n a b i :=
  generator_comm W (Or.inl h)

/-- Example. The path model of Aharonov, Jones and Landau is a braided face model: its walks are the
walks on a line graph, and its braid matrices the generators for the weights `jonesWeight r`. -/
theorem jonesWeight_isUnitaryBraided {r : ℕ} (n ℓ : ℕ) (h1 : 1 < r) (hℓ : ℓ < r) :
    IsUnitaryBraided (lineAdj r) (jonesWeight r) n ⟨1, h1⟩ ⟨ℓ, hℓ⟩ ∧
      ∀ (i : Fin (n - 1)) (p q : JonesRep.Path r n ℓ),
        generator (lineAdj r) (jonesWeight r) n ⟨1, h1⟩ ⟨ℓ, hℓ⟩ i (walkOfPath h1 hℓ p)
          (walkOfPath h1 hℓ q) = braidMatrix r n ℓ i p q :=
  ⟨isUnitaryBraided_jonesWeight h1 hℓ, fun i p q => by
    rw [generator_jonesWeight, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]⟩

/-- Example. A positive eigenvector `w` of the adjacency matrix of a finite simple graph gives the
weights `√(w u * w d) / w l` of the faces with equal corners `l` and `r`, and `0` of the others.
The generators satisfy the Temperley–Lieb relations, with the eigenvalue as the loop value. -/
theorem generator_temperleyLieb {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 < w v) {δ : ℝ}
    (he : (G.adjMatrix ℝ).mulVec w = δ • w) (n : ℕ) (a b : V) :
    ∃ E : Fin (n - 1) → Matrix (Walk G.Adj n a b) (Walk G.Adj n a b) ℝ,
      E = generator G.Adj (fun l d r u => if l = r then √(w u * w d) / w l else 0) n a b ∧
      (∀ i, E i * E i = δ • E i) ∧
      (∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → E i * E j * E i = E i) ∧
      ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j → E i * E j = E j * E i := by
  refine ⟨_, rfl, fun i => loopGenerator_sq (fun _ _ h => h.symm) (fun u _ _ => hw u) fun u => ?_,
    fun i j h => loopGenerator_triple (fun _ _ h => h.symm) (fun u _ _ => hw u) h,
    fun i j h => generator_comm _ (Or.inl h)⟩
  have h := congrFun he u
  rw [SimpleGraph.adjMatrix_mulVec_apply] at h
  rw [← smul_eq_mul, ← Pi.smul_apply, ← h]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- Comparison. In a bipartite graph without multiple edges these are the generators of Temperley
and Lieb in the path algebras, on the paths with given first edge and last vertex. -/
theorem exists_generator_eq {V : Type*} [DecidableEq V] [Fintype V]
    {D : Published.Subfactor.MarkovDiagram V} (h : ∀ v w, D.adj v w ≤ 1) (n : ℕ)
    (x : Σ v, Fin (D.dim v)) (b : V) :
    ∃ f : {p : D.LevelPath (n + 2) // p.first = x ∧ p.last = b} ≃
        Walk (fun v w => D.adj v w ≠ 0) (n + 2) x.1 b,
      ∀ i p q, (D.generator n i).1 p.1 q.1 =
        generator (fun v w => D.adj v w ≠ 0)
          (fun l d r u => if l = r then √(D.weight u * D.weight d) / D.weight l else 0) (n + 2) x.1
          b i (f p) (f q) :=
  ⟨levelPathEquiv h _ x b, fun i p q => generator_eq_loopGenerator h i x b p q⟩

/-- Non-example. With the weights zero the generators are not unitary, as soon as there is a
walk. -/
theorem not_isUnitaryBraided_zero {V : Type*} [DecidableEq V] [Fintype V] {adj : V → V → Prop}
    [DecidableRel adj] {a b : V} (p : Walk adj 2 a b) :
    ¬ IsUnitaryBraided adj (fun _ _ _ _ => 0) 2 a b := by
  intro h
  have h1 := Matrix.mem_unitaryGroup_iff.1 (h.unitary 0)
  have h0 : generator adj (fun _ _ _ _ => (0 : ℂ)) 2 a b 0 = 0 := by
    ext1 p q
    rw [generator_two, Matrix.zero_apply]
  rw [h0, zero_mul] at h1
  have h2 := congrFun (congrFun h1 p) p
  rw [Matrix.zero_apply, Matrix.one_apply_eq] at h2
  exact zero_ne_one h2

/-- For weights with integer values the generators have integer entries. -/
theorem generator_intCast {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    (W : V → V → V → V → ℤ) (n : ℕ) (a b : V) (i : Fin (n - 1)) :
    generator adj (fun l d r u => (W l d r u : ℂ)) n a b i =
      (generator adj W n a b i).map (Int.castRingHom ℂ) := by
  ext1 p q
  simp only [generator, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- Example. On the complete graph with loops on the integers modulo `2`, let a face exchange the
two steps of the walk at its vertex. The generators are permutation matrices and satisfy the braid
relation. -/
theorem isUnitaryBraided_exchange :
    IsUnitaryBraided (fun _ _ : ZMod 2 => True) (fun l d r u => if u = l + d + r then 1 else 0)
      3 0 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = generator (fun _ _ : ZMod 2 => True)
    (fun l d r u => if u = l + d + r then (1 : ℤ) else 0) 3 0 0 := ⟨_, rfl⟩
  have hW : ∀ i, generator (fun _ _ : ZMod 2 => True)
      (fun l d r u => if u = l + d + r then (1 : ℂ) else 0) 3 0 0 i =
        (g i).map (Int.castRingHom ℂ) := fun i => by
    rw [hg, ← generator_intCast]
    simp
  have h1 : ∀ i, g i * (g i).transpose = 1 := by
    rw [hg]
    decide +kernel
  have h2 : ∀ i j : Fin (3 - 1), (i : ℕ) + 1 = j → g i * g j * g i = g j * g i * g j := by
    rw [hg]
    decide +kernel
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · have h3 : star ((g i).map (Int.castRingHom ℂ)) = (g i).transpose.map (Int.castRingHom ℂ) := by
      ext1 p q
      simp
    rw [Matrix.mem_unitaryGroup_iff, hW, h3, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _)
      (map_one _)]
  · rw [hW, hW, ← Matrix.map_mul, ← Matrix.map_mul, h2 i j h, Matrix.map_mul, Matrix.map_mul]

/-- Non-example. On the complete graph with loops on two vertices `0` and `1`, let a face add its
left corner to the vertex of the walk, modulo `2`. The generators are permutation matrices, but do
not satisfy the braid relation. -/
theorem not_isUnitaryBraided_add :
    let W : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℂ := fun l d _ u => if u = d + l then 1 else 0
    (∀ i, generator (fun _ _ => True) W 3 0 0 i ∈
        Matrix.unitaryGroup (Walk (fun _ _ => True) 3 0 0) ℂ) ∧
      ¬ IsUnitaryBraided (fun _ _ => True) W 3 0 0 := by
  intro W
  let W' : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℤ := fun l d _ u => if u = d + l then 1 else 0
  have hW : ∀ i, generator (fun _ _ => True) W 3 0 0 i =
      (generator (fun _ _ => True) W' 3 0 0 i).map (Int.castRingHom ℂ) := fun i => by
    rw [← generator_intCast]
    simp [W, W']
  have h1 : ∀ (i : Fin (3 - 1)) (p q : Walk (fun _ _ : ZMod 2 => True) 3 0 0),
      (∑ r, generator (fun _ _ => True) W' 3 0 0 i p r *
        generator (fun _ _ => True) W' 3 0 0 i q r) = if p = q then 1 else 0 := by
    decide +kernel
  have h2 : ∃ p q, (generator (fun _ _ => True) W' 3 0 0 0 *
      generator (fun _ _ => True) W' 3 0 0 1 * generator (fun _ _ => True) W' 3 0 0 0) p q ≠
        (generator (fun _ _ => True) W' 3 0 0 1 * generator (fun _ _ => True) W' 3 0 0 0 *
          generator (fun _ _ => True) W' 3 0 0 1) p q := by
    decide +kernel
  refine ⟨fun i => ?_, fun h => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, hW]
    ext1 p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.map_apply, eq_intCast, star_intCast]
    exact_mod_cast h1 i p q
  · obtain ⟨p, q, hpq⟩ := h2
    have h3 := h.braid 0 1 rfl
    simp only [hW, ← Matrix.map_mul] at h3
    refine hpq (Int.cast_injective (α := ℂ) ?_)
    exact congrFun (congrFun h3 p) q

end Published3.FaceModel
