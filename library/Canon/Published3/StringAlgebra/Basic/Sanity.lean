import Canon.Lemmas.Links3.FaceModel.JonesModel
import Canon.Lemmas.Links3.StringAlgebra.Walks
import Canon.Published.PathAlgebra.StringAlgebra
import Canon.Published2.Paragroup.StringAlgebra
import Canon.Published3.StringAlgebra.Basic

/-!
# Tests of string algebras and their embeddings

* Strings multiply as matrix units, and the embedding prolongs both paths of a string by every edge.
* The embedding is injective when an edge leaves every vertex.
* For a simple graph the strings are the pairs of walks with the same ends.
* The embedding carries the generators of a face model on walks of `n` steps to those on walks of
  `n + 1` steps.
* For a graph with a base vertex the string algebras are those of `Published.PathAlgebra`, and for a
  graph with a vertex `⋆` outside it they are the levels of `Published2.Paragroup.StringGraph`, with
  the same embeddings.
-/

namespace Published3.StringAlgebraSanity

open StringAlgebra

universe u

variable {V : Type*} [Quiver V] {a : V} {n : ℕ}

open Classical in
/-- The string made of two paths with the same end. -/
noncomputable def string {b : V} (p q : StepPath a n b) : StringAlgebra a n :=
  Pi.single b (Matrix.single p q 1)

section Finite

variable [Finite V] [∀ a b : V, Finite (a ⟶ b)]

open Classical in
/-- The product of two strings is zero unless the inner paths agree; then it is the string of the
outer paths. -/
theorem string_mul_string {b : V} (p q p' q' : StepPath a n b) :
    string p q * string p' q' = if q = p' then string p q' else 0 := by
  rw [string, string, ← Pi.single_mul]
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, one_mul, string]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Pi.single_zero]

omit [Finite V] [∀ a b : V, Finite (a ⟶ b)] in
/-- The adjoint of a string exchanges its paths. -/
theorem star_string {b : V} (p q : StepPath a n b) : star (string p q) = string q p := by
  classical
  rw [string, ← Pi.single_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one,
    string]

omit [Finite V] [∀ a b : V, Finite (a ⟶ b)] in
open Classical in
/-- The entries of a string in its own block. -/
theorem string_apply {b : V} (p q p' q' : StepPath a n b) :
    string p q b p' q' = if p = p' ∧ q = q' then 1 else 0 := by
  rw [string, Pi.single_eq_same, Matrix.single_apply]

omit [Finite V] [∀ a b : V, Finite (a ⟶ b)] in
open Classical in
/-- The other blocks of a string are zero. -/
theorem string_apply_of_ne {b c : V} (h : c ≠ b) (p q : StepPath a n b) : string p q c = 0 :=
  Pi.single_eq_of_ne h _

/-- The embedding sends a string to the sum of all the strings that prolong both of its paths by the
same edge. -/
theorem embed_string [Fintype V] [∀ b c : V, Fintype (b ⟶ c)] {b : V} (p q : StepPath a n b) :
    StringAlgebra.embed a n (string p q) = ∑ c : V, ∑ e : b ⟶ c,
      string ((lastStep a n c).symm ⟨⟨b, e⟩, p⟩) ((lastStep a n c).symm ⟨⟨b, e⟩, q⟩) := by
  classical
  funext c
  ext P Q
  have hR : (∑ c : V, ∑ e : b ⟶ c, string ((lastStep a n c).symm ⟨⟨b, e⟩, p⟩)
      ((lastStep a n c).symm ⟨⟨b, e⟩, q⟩)) c P Q =
      ∑ e : b ⟶ c, if (lastStep a n c).symm ⟨⟨b, e⟩, p⟩ = P ∧
        (lastStep a n c).symm ⟨⟨b, e⟩, q⟩ = Q then 1 else 0 := by
    rw [Finset.sum_apply, Finset.sum_eq_single c, Finset.sum_apply, Matrix.sum_apply]
    · exact Finset.sum_congr rfl fun e _ => string_apply _ _ _ _
    · intro c' _ hc
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun e _ => string_apply_of_ne hc.symm _ _
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hR]
  obtain ⟨⟨⟨b', e⟩, p'⟩, rfl⟩ := (lastStep a n c).symm.surjective P
  obtain ⟨⟨⟨b'', f⟩, q'⟩, rfl⟩ := (lastStep a n c).symm.surjective Q
  simp only [EmbeddingLike.apply_eq_iff_eq]
  by_cases h : (⟨b', e⟩ : Σ b : V, b ⟶ c) = ⟨b'', f⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    rw [embed_same]
    by_cases hb : b = b'
    · subst hb
      rw [string_apply, Finset.sum_eq_single e]
      · exact if_congr (by simp) rfl rfl
      · intro e' _ he
        exact if_neg fun h => he (by simpa using (Sigma.mk.inj_iff.1 h.1).1)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [string_apply_of_ne fun h => hb h.symm]
      refine (Finset.sum_eq_zero fun e' _ => if_neg fun h => hb ?_).symm
      exact congrArg (fun x => x.1.1) h.1
  · rw [embed_of_ne _ h]
    refine (Finset.sum_eq_zero fun e' _ => if_neg fun h' => h ?_).symm
    exact (congrArg (fun x => x.1) h'.1).symm.trans (congrArg (fun x => x.1) h'.2)

/-- When an edge leaves every vertex, the embedding is injective. -/
theorem embed_injective (h : ∀ b : V, ∃ c : V, Nonempty (b ⟶ c)) :
    Function.Injective (StringAlgebra.embed a n) := by
  intro x y hxy
  funext b
  obtain ⟨c, ⟨e⟩⟩ := h b
  ext p q
  have h1 := embed_same x ⟨b, e⟩ p q
  rw [hxy, embed_same y ⟨b, e⟩ p q] at h1
  exact h1.symm

end Finite

/-- The two vertices of the graph below. -/
inductive Vertex
  | first
  | second

instance : Finite Vertex :=
  Finite.of_surjective (fun b : Bool => cond b Vertex.first Vertex.second)
    fun | .first => ⟨true, rfl⟩ | .second => ⟨false, rfl⟩

/-- Two edges from the first vertex to the second one, and a loop at the second one. -/
instance : Quiver Vertex := ⟨fun
  | .first, .second => Bool
  | .second, .second => Unit
  | _, .first => Empty⟩

instance : ∀ a b : Vertex, Finite (a ⟶ b)
  | .first, .second => inferInstanceAs (Finite Bool)
  | .second, .second => inferInstanceAs (Finite Unit)
  | .first, .first => inferInstanceAs (Finite Empty)
  | .second, .first => inferInstanceAs (Finite Empty)

/-- The path along one of the two edges. -/
def edgePath (i : Bool) : StepPath Vertex.first 1 Vertex.second :=
  ⟨Quiver.Path.cons (b := Vertex.first) .nil i, rfl⟩

/-- The path along one of the two edges and then through the loop. -/
def loopPath (i : Bool) : StepPath Vertex.first 2 Vertex.second :=
  ⟨Quiver.Path.cons (b := Vertex.second) (edgePath i).1 (), rfl⟩

open Classical in
/-- The string of the two edges `i` and `j` goes to the string of the same two edges, each followed
by the loop. -/
theorem embed_edgePath (i j k l : Bool) :
    StringAlgebra.embed Vertex.first 1
      (Pi.single Vertex.second (Matrix.single (edgePath i) (edgePath j) 1))
      Vertex.second (loopPath k) (loopPath l) = if i = k ∧ j = l then 1 else 0 := by
  refine (embed_same _ (c := Vertex.second) ⟨Vertex.second, ()⟩ (edgePath k) (edgePath l)).trans ?_
  have h : ∀ i k, edgePath i = edgePath k ↔ i = k := by
    refine fun i k => ⟨fun h => ?_, congrArg _⟩
    have := congrArg Subtype.val h
    simpa [edgePath] using this
  rw [Pi.single_eq_same, Matrix.single_apply]
  exact if_congr (and_congr (h i k) (h j l)) rfl rfl

/-- In the graph with one vertex and no edge, the constant path spans the string algebra of no
steps, and there are no strings with steps: without edges the embedding is not injective. -/
theorem nontrivial_zero :
    Nontrivial (StringAlgebra (V := Quiver.Empty Unit) () 0) ∧
      Subsingleton (StringAlgebra (V := Quiver.Empty Unit) () 1) := by
  constructor
  · refine ⟨0, fun _ _ _ => 1, fun h => ?_⟩
    exact zero_ne_one (congrFun (congrFun (congrFun h ()) ⟨.nil, rfl⟩) ⟨.nil, rfl⟩)
  · refine ⟨fun x y => funext fun b => ?_⟩
    ext ⟨p, hp⟩
    cases p with
    | nil => exact absurd hp Nat.zero_ne_one
    | cons p e => exact e.elim

section SimpleGraph

open FaceModel

variable {V R : Type*} [DecidableEq V] [Zero R] {adj : V → V → Prop} {n : ℕ}

/-- A generator of a face model does not see a further step at the end of both walks. -/
theorem generator_snocWalk (W : V → V → V → V → R) (i : Fin (n - 1)) {a b c : V} (h : adj b c)
    (p q : Walk adj n a b) :
    generator adj W (n + 1) a c ⟨i, by omega⟩ (snocWalk p h) (snocWalk q h) =
      generator adj W n a b i p q := by
  have e : ∀ (r : Walk adj n a b) (j : ℕ) (hj : j < n + 1),
      (snocWalk r h).1 ⟨j, by omega⟩ = r.1 ⟨j, hj⟩ := fun r j hj =>
    Fin.snoc_castSucc (α := fun _ => V) c r.1 ⟨j, hj⟩
  rw [generator, generator, Matrix.of_apply, Matrix.of_apply, e q i (by omega),
    e q (i + 1) (by omega), e q (i + 2) (by omega), e p (i + 1) (by omega)]
  refine if_congr ⟨fun h' j hj => ?_, fun h' j hj => ?_⟩ rfl rfl
  · have := h' j.castSucc hj
    rwa [← e p j j.2, ← e q j j.2]
  · induction j using Fin.lastCases with
    | last => exact (snocWalk p h).2.2.1.trans (snocWalk q h).2.2.1.symm
    | cast j => exact (e p j j.2).trans ((h' j hj).trans (e q j j.2).symm)

/-- The generators of a face model on a graph, as elements of the string algebra. -/
noncomputable def faceString (adj : V → V → Prop) (W : V → V → V → V → ℂ) (a : V) (n : ℕ)
    (i : Fin (n - 1)) : StringAlgebra (GraphVertex.mk a : GraphVertex adj) n := fun b =>
  (generator adj W n a b.val i).submatrix (pathWalk ⟨a⟩ n b) (pathWalk ⟨a⟩ n b)

/-- The embedding carries the generators of a face model on the walks of `n` steps to the generators
with the same numbers on the walks of `n + 1` steps. -/
theorem embed_faceString [Finite V] (W : V → V → V → V → ℂ) (a : V) (n : ℕ) (i : Fin (n - 1)) :
    StringAlgebra.embed _ n (faceString adj W a n i) =
      faceString adj W a (n + 1) ⟨i, by omega⟩ := by
  funext c
  ext P Q
  obtain ⟨P, rfl⟩ := (pathWalk ⟨a⟩ (n + 1) c).symm.surjective P
  obtain ⟨Q, rfl⟩ := (pathWalk ⟨a⟩ (n + 1) c).symm.surjective Q
  obtain ⟨⟨⟨b, h⟩, p⟩, rfl⟩ := (lastStepWalk n a c.val).symm.surjective P
  obtain ⟨⟨⟨b', h'⟩, q⟩, rfl⟩ := (lastStepWalk n a c.val).symm.surjective Q
  have hR : ∀ P Q, faceString adj W a (n + 1) ⟨i, by omega⟩ c ((pathWalk ⟨a⟩ (n + 1) c).symm P)
      ((pathWalk ⟨a⟩ (n + 1) c).symm Q) =
        generator adj W (n + 1) a c.val ⟨i, by omega⟩ P Q := fun P Q => by
    rw [faceString, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hR]
  by_cases hb : b = b'
  · subst hb
    refine (embed_walk ⟨a⟩ n (faceString adj W a n i) (b := ⟨b⟩) h p q).trans ?_
    rw [faceString, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (generator_snocWalk _ i h p q).symm
  · refine (embed_walk_of_ne ⟨a⟩ n (faceString adj W a n i) (b := ⟨b⟩) (b' := ⟨b'⟩) h h' hb p
      q).trans ?_
    have e1 : (snocWalk p h).1 (Fin.last n).castSucc = b :=
      (Fin.snoc_castSucc (α := fun _ => V) _ p.1 _).trans p.2.2.1
    have e2 : (snocWalk q h').1 (Fin.last n).castSucc = b' :=
      (Fin.snoc_castSucc (α := fun _ => V) _ q.1 _).trans q.2.2.1
    have hne : (snocWalk p h).1 (Fin.last n).castSucc ≠
        (snocWalk q h').1 (Fin.last n).castSucc := by rwa [e1, e2]
    exact (generator_of_ne W _ (by simp; omega) hne).symm

/-- On the line graph with four vertices there are two walks of four steps from an end to itself and
three to the other vertex at even distance, so that the dimension of the string algebra is
`2² + 3²`. -/
theorem finrank_line :
    Module.finrank ℂ (StringAlgebra (GraphVertex.mk 1 : GraphVertex (lineAdj 5)) 4) = 13 := by
  let e : Fin 5 ≃ GraphVertex (lineAdj 5) :=
    ⟨GraphVertex.mk, GraphVertex.val, fun _ => rfl, fun _ => rfl⟩
  have : Fintype (GraphVertex (lineAdj 5)) := Fintype.ofEquiv _ e
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one,
    Fintype.card_congr (pathWalk _ _ _)]
  rw [← e.sum_comp]
  decide +kernel

end SimpleGraph

section Pointed

open Published.PathAlgebra (EdgePath)

variable {V : Type u}

/-- The vertices of a graph with a base vertex, with its edges as arrows. -/
def Pointed (_ : PointedGraph V) : Type u :=
  V

variable (G : PointedGraph V)

instance : Quiver (Pointed G) :=
  ⟨fun v w => Fin (G.adj v w)⟩

instance [Finite V] : Finite (Pointed G) :=
  inferInstanceAs (Finite V)

instance (v w : Pointed G) : Finite (v ⟶ w) :=
  inferInstanceAs (Finite (Fin (G.adj v w)))

/-- The base vertex. -/
def Pointed.base : Pointed G :=
  G.base

/-- The edge paths from the base vertex are the paths of the quiver. -/
def pointedPath : (n : ℕ) → (v : Pointed G) → EdgePath G n v ≃ StepPath (Pointed.base G) n v
  | 0, v =>
    { toFun p := (show Pointed.base G = v from p.2.symm) ▸ ⟨.nil, rfl⟩
      invFun p := ⟨PUnit.unit, (p.1.eq_of_length_zero p.2).symm⟩
      right_inv p := by
        obtain ⟨p, hp⟩ := p
        obtain rfl := p.eq_of_length_zero hp
        exact Subtype.ext (Quiver.Path.eq_nil_of_length_zero p hp).symm }
  | n + 1, w => (Equiv.sigmaCongrRight fun e : Σ v : Pointed G, v ⟶ w => pointedPath n e.1).trans
      (lastStep (Pointed.base G) n w).symm

variable [DecidableEq V] [Fintype V]

instance (n : ℕ) (v : Pointed G) : Fintype (EdgePath (V := V) G n v) :=
  EdgePath.instFintype (V := V) G n v

/-- The string algebras of a graph with a base vertex are those of the quiver. -/
def pointedAlgebra (n : ℕ) : Published.PathAlgebra.StringAlgebra G n ≃⋆ₐ[ℂ]
    StringAlgebra (Pointed.base G) n where
  toFun x v := (x v).submatrix (pointedPath G n v).symm (pointedPath G n v).symm
  invFun y v := (y v).submatrix (pointedPath G n v) (pointedPath G n v)
  left_inv x := funext fun v => (Matrix.reindex (pointedPath G n v) _).symm_apply_apply (x v)
  right_inv y := funext fun v => (Matrix.reindex (pointedPath G n v) _).apply_symm_apply (y v)
  map_mul' x y := funext fun v => (Matrix.submatrix_mul_equiv (x v) (y v) _ _ _).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- The isomorphisms respect the embeddings in the next level. -/
theorem embed_pointedAlgebra (n : ℕ) (x : Published.PathAlgebra.StringAlgebra G n) :
    StringAlgebra.embed (Pointed.base G) n (pointedAlgebra G n x) =
      pointedAlgebra G (n + 1) (Published.PathAlgebra.StringAlgebra.incl G n x) := by
  funext w
  ext P Q
  obtain ⟨⟨e, p⟩, rfl⟩ := (pointedPath G (n + 1) w).surjective P
  obtain ⟨⟨f, q⟩, rfl⟩ := (pointedPath G (n + 1) w).surjective Q
  have h : pointedAlgebra G (n + 1) (Published.PathAlgebra.StringAlgebra.incl G n x) w
      (pointedPath G (n + 1) w ⟨e, p⟩) (pointedPath G (n + 1) w ⟨f, q⟩) =
      Published.PathAlgebra.StringAlgebra.incl G n x w ⟨e, p⟩ ⟨f, q⟩ :=
    congrArg₂ (Published.PathAlgebra.StringAlgebra.incl G n x w)
      ((pointedPath G (n + 1) w).symm_apply_apply ⟨e, p⟩)
      ((pointedPath G (n + 1) w).symm_apply_apply ⟨f, q⟩)
  rw [h]
  by_cases hef : e = f
  · subst hef
    refine (embed_same (pointedAlgebra G n x) (c := w) e (pointedPath G n e.1 p)
      (pointedPath G n e.1 q)).trans ?_
    refine (congrArg₂ (x e.1) ((pointedPath G n e.1).symm_apply_apply p)
      ((pointedPath G n e.1).symm_apply_apply q)).trans ?_
    exact (Matrix.blockDiagonal'_apply_eq (fun e : (Σ v : V, Fin (G.adj v w)) => x e.1) e p q).symm
  · refine (embed_of_ne (pointedAlgebra G n x) (c := w) hef (pointedPath G n e.1 p)
      (pointedPath G n f.1 q)).trans ?_
    exact (Matrix.blockDiagonal'_apply_ne (fun e : (Σ v : V, Fin (G.adj v w)) => x e.1) p q
      hef).symm

end Pointed

section Star

open Published2.Paragroup

variable {V : Type} (Γ : StringGraph V)

/-- The vertices of a graph with a vertex `⋆` outside it. -/
def Starred (_ : StringGraph V) : Type :=
  Option V

/-- The edges from `⋆` and the edges of the graph. -/
def Starred.Arrow : Option V → Option V → Type
  | none, some v => Γ.Start v
  | some v, some w => Fin (Γ.graph.adj v w)
  | _, none => Empty

instance : Quiver (Starred Γ) :=
  ⟨Starred.Arrow Γ⟩

instance [Finite V] : Finite (Starred Γ) :=
  inferInstanceAs (Finite (Option V))

instance : ∀ v w : Starred Γ, Finite (v ⟶ w)
  | none, some v =>
    have := Γ.finite_start
    Finite.of_injective (fun s : Γ.Start v => (⟨v, s⟩ : Σ v, Γ.Start v)) sigma_mk_injective
  | some v, some w => inferInstanceAs (Finite (Fin (Γ.graph.adj v w)))
  | none, none => inferInstanceAs (Finite Empty)
  | some _, none => inferInstanceAs (Finite Empty)

/-- The vertex `⋆`. -/
def starVertex : Starred Γ :=
  none

/-- A vertex of the graph. -/
def inGraph (v : V) : Starred Γ :=
  some v

instance isEmpty_arrow : ∀ b : Starred Γ, IsEmpty (b ⟶ starVertex Γ)
  | none => inferInstanceAs (IsEmpty Empty)
  | some _ => inferInstanceAs (IsEmpty Empty)

variable {Γ}

/-- A path from `⋆`, as a path of the quiver. -/
def starPath : ∀ {n : ℕ} {v : V}, Γ.Path n v → StepPath (starVertex Γ) (n + 1) (inGraph Γ v)
  | _, _, .start s => ⟨.cons (b := starVertex Γ) .nil s, rfl⟩
  | _, w, .snoc e p => (lastStep (starVertex Γ) _ (inGraph Γ w)).symm
      ⟨⟨inGraph Γ e.source, e.index⟩, starPath p⟩

/-- Different paths from `⋆` are different paths of the quiver. -/
theorem starPath_injective :
    ∀ {n : ℕ} {v : V}, Function.Injective (starPath (Γ := Γ) (n := n) (v := v))
  | _, _, .start s, .start t, h => by
    obtain rfl := eq_of_heq (Quiver.Path.cons.inj (congrArg Subtype.val h)).2.2
    rfl
  | _, w, .snoc ⟨v, i⟩ p, .snoc ⟨v', j⟩ q, h => by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj ((lastStep (starVertex Γ) _ (inGraph Γ w)).symm.injective h)
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h1
    obtain rfl : v = v' := Option.some.inj h3
    obtain rfl : i = j := eq_of_heq h4
    rw [starPath_injective (eq_of_heq h2)]

/-- Every path of the quiver from `⋆` to a vertex of the graph is a path from `⋆`. -/
theorem starPath_surjective :
    ∀ {n : ℕ} {v : V}, Function.Surjective (starPath (Γ := Γ) (n := n) (v := v))
  | 0, v, ⟨.cons p e, h⟩ => by
    obtain rfl := p.eq_of_length_zero (Nat.succ_injective h)
    exact ⟨.start e, Subtype.ext (congrArg (Quiver.Path.cons · e)
      (p.eq_nil_of_length_zero (Nat.succ_injective h)).symm)⟩
  | n + 1, w, ⟨.cons (b := b) p e, h⟩ => by
    obtain rfl | ⟨v, rfl⟩ : b = starVertex Γ ∨ ∃ v, b = inGraph Γ v := Option.eq_none_or_eq_some b
    · cases p with
      | nil => exact absurd h (by simp)
      | cons _ f => exact isEmptyElim f
    · obtain ⟨q, hq⟩ := starPath_surjective (v := v) ⟨p, Nat.succ_injective h⟩
      exact ⟨.snoc ⟨v, e⟩ q, congrArg (fun p => (lastStep (starVertex Γ) _ (inGraph Γ w)).symm
        ⟨⟨inGraph Γ v, e⟩, p⟩) hq⟩

/-- The paths of `n` steps in the graph after an edge from `⋆` are the paths of `n + 1` steps. -/
noncomputable def starPathEquiv (n : ℕ) (v : V) :
    Γ.Path n v ≃ StepPath (starVertex Γ) (n + 1) (inGraph Γ v) :=
  Equiv.ofBijective starPath ⟨starPath_injective, starPath_surjective⟩

/-- No path with a step ends at `⋆`. -/
instance (n : ℕ) : IsEmpty (StepPath (starVertex Γ) (n + 1) (starVertex Γ)) :=
  ⟨fun
    | ⟨.nil, h⟩ => Nat.succ_ne_zero n h.symm
    | ⟨.cons _ f, _⟩ => isEmptyElim f⟩

variable [Finite V]

variable (Γ) in
/-- The algebras of the levels of a string algebra are those of the quiver with one more step, the
one from `⋆`. -/
noncomputable def starAlgebra (n : ℕ) : StringAlgebra (starVertex Γ) (n + 1) ≃⋆ₐ[ℂ] Γ.Level n where
  toFun x v := (x (inGraph Γ v)).submatrix (starPathEquiv n v) (starPathEquiv n v)
  invFun y
    | none => 0
    | some v => (y v).submatrix (starPathEquiv n v).symm (starPathEquiv n v).symm
  left_inv x := funext fun
    | none =>
      Subsingleton.elim (α := Matrix (StepPath (starVertex Γ) (n + 1) (starVertex Γ)) _ ℂ) _ _
    | some v => (Matrix.reindex (starPathEquiv n v) _).apply_symm_apply (x (inGraph Γ v))
  right_inv y := funext fun v => (Matrix.reindex (starPathEquiv n v) _).symm_apply_apply (y v)
  map_mul' _ _ := funext fun _ => (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- The isomorphisms respect the embeddings in the next level. -/
theorem incl_starAlgebra (n : ℕ) (x : StringAlgebra (starVertex Γ) (n + 1)) :
    Γ.incl n (starAlgebra Γ n x) = starAlgebra Γ (n + 1) (StringAlgebra.embed _ _ x) := by
  funext w
  ext P Q
  obtain ⟨⟨e, p⟩, rfl⟩ := (Γ.pathSuccEquiv n w).symm.surjective P
  obtain ⟨⟨f, q⟩, rfl⟩ := (Γ.pathSuccEquiv n w).symm.surjective Q
  by_cases hef : e = f
  · subst hef
    refine (Matrix.blockDiagonal'_apply_eq
      (fun e : EdgeTo Γ.graph w => starAlgebra Γ n x e.source) e p q).trans ?_
    exact (embed_same x (c := inGraph Γ w) ⟨inGraph Γ e.source, e.index⟩ (starPath p)
      (starPath q)).symm
  · refine (Matrix.blockDiagonal'_apply_ne
      (fun e : EdgeTo Γ.graph w => starAlgebra Γ n x e.source) p q hef).trans ?_
    refine (embed_of_ne x (c := inGraph Γ w) (e := ⟨inGraph Γ e.source, e.index⟩)
      (f := ⟨inGraph Γ f.source, f.index⟩) (fun h => hef ?_) (starPath p) (starPath q)).symm
    obtain ⟨v, i⟩ := e
    obtain ⟨v', j⟩ := f
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    obtain rfl : v = v' := Option.some.inj h1
    rw [show i = j from eq_of_heq h2]

end Star

end Published3.StringAlgebraSanity
