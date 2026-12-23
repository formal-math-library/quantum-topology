/-
The modular groupoid of a surface as the groupoid of equivariant edge paths in its modular
complex (Fock and Goncharov).
-/
import Canon.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.QuantumTeichmuller.SymmetryAction
import Mathlib.CategoryTheory.InducedCategory

/-!
# The modular groupoid of the modular complex

Fock and Goncharov describe the modular groupoid of a surface `S` through its modular complex.
A vertex of the complex is an isotopy class of three-valent ribbon graphs embedded in `S` onto
which `S` retracts.  Such a graph is dual to an ideal triangulation of `S`, and its isotopy class
is recorded by the set of the lifts of the edges of the triangulation to the Farey set `C` of
`S`: the vertices are the sets `T.edgeSet`, for the ideal triangulations `T` with edges indexed
by `ι`, the indexing being forgotten.  Two vertices are joined by an edge when a diagonal
exchange carries one to the other.  The two-dimensional faces are the squares, spanned by the
diagonal exchanges in two edges that are not sides of a common face of the triangulation, and
the pentagons, spanned by the diagonal exchanges in two edges with exactly one corner of a face
between them.  The mapping classes act through their lifts, the symmetries of the Farey set.

An equivariant arrow from the vertex `v` to the vertex `w` is a pair of a mapping class `g` and
a class of edge paths from `g • v` to `w`, up to homotopy with fixed ends in the faces.  The
modular groupoid has one object for each orbit of the mapping classes on the vertices, with a
chosen vertex, and the equivariant arrows between the chosen vertices as morphisms.

## Main definitions

* `FareySet.ModularVertex G p cusp ι`: the vertices of the modular complex, with the action of
  the symmetries of the Farey set.
* `FareySet.ModularVertex.Adj`, `FareySet.ModularVertex.IsSquare`,
  `FareySet.ModularVertex.IsPentagon`: the edges and the two kinds of faces.
* `FareySet.ModularVertex.Homotopic`: homotopy of edge paths with fixed ends in the faces.
* `FareySet.ModularVertex.Arrow`: the equivariant arrows, which form a groupoid on the vertices.
* `FareySet.modularComplexGroupoid G p cusp ι`: the modular groupoid.
-/

open CategoryTheory

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The set of the lifts of the edges of an ideal triangulation: the pairs of cusps that carry
an index. -/
def IdealTriangulation.edgeSet (T : IdealTriangulation G p cusp ι) : Set (Sym2 C) :=
  {s | T.IsEdge s}

variable (G p cusp ι) in
/-- The vertices of the modular complex: the sets of pairs of cusps that are the set of the
lifts of the edges of an ideal triangulation with edges indexed by `ι`. -/
def ModularVertex : Type _ :=
  {A : Set (Sym2 C) // ∃ T : IdealTriangulation G p cusp ι, T.edgeSet = A}

/-- The vertex of the modular complex given by an ideal triangulation with indexed edges: the
indexing is forgotten. -/
def IdealTriangulation.modularVertex (T : IdealTriangulation G p cusp ι) :
    ModularVertex G p cusp ι :=
  ⟨T.edgeSet, T, rfl⟩

/-- Symmetries that differ by the action of an element of the group carry a triangulation to the
same triangulation. -/
theorem IdealTriangulation.smul_eq_smul_of_forall_apply_eq_smul {φ ψ : orderNormalizer G C} {g : G}
    (h : ∀ c : C, (ψ : Equiv.Perm C) c = g • (φ : Equiv.Perm C) c)
    (T : IdealTriangulation G p cusp ι) : ψ • T = φ • T := by
  apply IdealTriangulation.ext_label
  funext s
  rw [IdealTriangulation.smul_label, IdealTriangulation.smul_label]
  obtain ⟨g', hg'⟩ := orderNormalizer.exists_map_smul φ⁻¹ g⁻¹
  have key : ∀ a : C, ((ψ⁻¹ : orderNormalizer G C) : Equiv.Perm C) a =
      ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) (g⁻¹ • a) := by
    intro a
    apply (ψ : Equiv.Perm C).injective
    rw [h (((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) (g⁻¹ • a))]
    simp
  have h1 : Sym2.map ((ψ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s =
      Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) (Sym2.map (fun x => g⁻¹ • x) s) := by
    induction s using Sym2.ind with
    | _ a b => simp only [Sym2.map_mk, key]
  rw [h1, hg', T.label_smul]

namespace ModularVertex

theorem exists_eq (v : ModularVertex G p cusp ι) :
    ∃ T : IdealTriangulation G p cusp ι, T.modularVertex = v :=
  v.2.imp fun _ h => Subtype.ext h

/-- The symmetries of the Farey set act on the vertices of the modular complex: a pair of cusps
belongs to the image of a vertex when its preimage belongs to the vertex. -/
instance instSMul : SMul (orderNormalizer G C) (ModularVertex G p cusp ι) where
  smul φ v := ⟨Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) ⁻¹' v.1, by
    obtain ⟨T, hT⟩ := v.2
    exact ⟨φ • T, by rw [← hT]; rfl⟩⟩

theorem smul_modularVertex (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    φ • T.modularVertex = (φ • T).modularVertex :=
  rfl

instance instMulAction : MulAction (orderNormalizer G C) (ModularVertex G p cusp ι) where
  one_smul v := by
    obtain ⟨T, rfl⟩ := v.exists_eq
    rw [smul_modularVertex, one_smul]
  mul_smul φ ψ v := by
    obtain ⟨T, rfl⟩ := v.exists_eq
    rw [smul_modularVertex, smul_modularVertex, smul_modularVertex, mul_smul]

/-- Symmetries that differ by the action of an element of the group act in the same way on the
vertices of the modular complex. -/
theorem smul_eq_smul_of_forall_apply_eq_smul {φ ψ : orderNormalizer G C} {g : G}
    (h : ∀ c : C, (ψ : Equiv.Perm C) c = g • (φ : Equiv.Perm C) c)
    (v : ModularVertex G p cusp ι) : ψ • v = φ • v := by
  obtain ⟨T, rfl⟩ := v.exists_eq
  rw [smul_modularVertex, smul_modularVertex,
    IdealTriangulation.smul_eq_smul_of_forall_apply_eq_smul h]

/-- Two vertices of the modular complex are joined by an edge: a diagonal exchange carries a
triangulation with the edges of the first vertex to a triangulation with the edges of the
second. -/
def Adj (v w : ModularVertex G p cusp ι) : Prop :=
  ∃ (T T' : IdealTriangulation G p cusp ι) (i : ι),
    T.IsFlip T' i ∧ T.modularVertex = v ∧ T'.modularVertex = w

theorem Adj.symm {v w : ModularVertex G p cusp ι} (h : v.Adj w) : w.Adj v := by
  obtain ⟨T, T', i, hf, rfl, rfl⟩ := h
  exact ⟨T', T, i, hf.symm, rfl, rfl⟩

theorem Adj.smul {v w : ModularVertex G p cusp ι} (h : v.Adj w) (φ : orderNormalizer G C) :
    (φ • v).Adj (φ • w) := by
  obtain ⟨T, T', i, hf, rfl, rfl⟩ := h
  exact ⟨φ • T, φ • T', i, hf.smul φ, rfl, rfl⟩

/-- The vertices `a`, `b`, `c`, `d` are, in this order around it, the vertices of a square of the
modular complex: they are given by a triangulation `T`, its diagonal exchanges `Tα` and `Tβ` in
two distinct edges `α` and `β` with no corner of a face between them, and the triangulation
`Tαβ` obtained from `Tα` by the exchange in `β` and from `Tβ` by the exchange in `α`. -/
def IsSquare (a b c d : ModularVertex G p cusp ι) : Prop :=
  ∃ (T Tα Tβ Tαβ : IdealTriangulation G p cusp ι) (α β : ι), α ≠ β ∧
    T.cornerCount α β = 0 ∧ T.cornerCount β α = 0 ∧ T.IsFlip Tα α ∧ T.IsFlip Tβ β ∧
    Tα.IsFlip Tαβ β ∧ Tβ.IsFlip Tαβ α ∧ T.modularVertex = a ∧ Tα.modularVertex = b ∧
    Tαβ.modularVertex = c ∧ Tβ.modularVertex = d

theorem IsSquare.smul {a b c d : ModularVertex G p cusp ι} (h : IsSquare a b c d)
    (φ : orderNormalizer G C) : IsSquare (φ • a) (φ • b) (φ • c) (φ • d) := by
  obtain ⟨T, Tα, Tβ, Tαβ, α, β, hne, h0, h0', hα, hβ, hαβ, hβα, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨φ • T, φ • Tα, φ • Tβ, φ • Tαβ, α, β, hne, ?_, ?_, hα.smul φ, hβ.smul φ, hαβ.smul φ,
    hβα.smul φ, rfl, rfl, rfl, rfl⟩
  · rw [IdealTriangulation.cornerCount_smul, h0]
  · rw [IdealTriangulation.cornerCount_smul, h0']

/-- The vertices `a`, `b`, `c`, `d`, `e` are, in this order around it, the vertices of a
pentagon of the modular complex: they are given by a triangulation `T`, its diagonal exchanges
`Tα` and `Tβ` in two distinct edges `α` and `β` with exactly one corner of a face between them,
the exchange `Tβα` of `Tα` in `β`, and the exchange `Tαβ` of `Tβ` in `α`, which is also the
exchange of `Tβα` in `α` once its edges are indexed anew. -/
def IsPentagon (a b c d e : ModularVertex G p cusp ι) : Prop :=
  ∃ (T Tα Tβ Tβα Tαβ : IdealTriangulation G p cusp ι) (α β : ι) (π : Equiv.Perm ι), α ≠ β ∧
    T.cornerCount α β + T.cornerCount β α = 1 ∧ T.IsFlip Tα α ∧ T.IsFlip Tβ β ∧
    Tα.IsFlip Tβα β ∧ Tβ.IsFlip Tαβ α ∧ Tβα.IsFlip (Tαβ.reindex π) α ∧
    T.modularVertex = a ∧ Tα.modularVertex = b ∧ Tβα.modularVertex = c ∧
    Tαβ.modularVertex = d ∧ Tβ.modularVertex = e

theorem IsPentagon.smul {a b c d e : ModularVertex G p cusp ι} (h : IsPentagon a b c d e)
    (φ : orderNormalizer G C) : IsPentagon (φ • a) (φ • b) (φ • c) (φ • d) (φ • e) := by
  obtain ⟨T, Tα, Tβ, Tβα, Tαβ, α, β, π, hne, h1, hα, hβ, hβα, hαβ, h5, rfl, rfl, rfl, rfl, rfl⟩ :=
    h
  refine ⟨φ • T, φ • Tα, φ • Tβ, φ • Tβα, φ • Tαβ, α, β, π, hne, ?_, hα.smul φ, hβ.smul φ,
    hβα.smul φ, hαβ.smul φ, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · rw [IdealTriangulation.cornerCount_smul, IdealTriangulation.cornerCount_smul, h1]
  · rw [← IdealTriangulation.smul_reindex]
    exact h5.smul φ

/-- The list `ℓ` of vertices is an edge path of the modular complex from `a` to `b`: in the list
`a :: ℓ` every vertex is joined by an edge to the next one, and the last vertex is `b`.  The
empty list is the constant path, from `a` to `a`. -/
def IsWalk (a : ModularVertex G p cusp ι) (ℓ : List (ModularVertex G p cusp ι))
    (b : ModularVertex G p cusp ι) : Prop :=
  List.IsChain Adj (a :: ℓ) ∧ ℓ.getLastD a = b

theorem isWalk_nil {a b : ModularVertex G p cusp ι} : IsWalk a [] b ↔ a = b := by
  simp [IsWalk]

theorem isWalk_cons {a x b : ModularVertex G p cusp ι} {ℓ : List (ModularVertex G p cusp ι)} :
    IsWalk a (x :: ℓ) b ↔ a.Adj x ∧ IsWalk x ℓ b := by
  rw [IsWalk, IsWalk, List.isChain_cons_cons, List.getLastD_cons, and_assoc]

theorem IsWalk.append {a b c : ModularVertex G p cusp ι} {ℓ m : List (ModularVertex G p cusp ι)}
    (h : IsWalk a ℓ b) (h' : IsWalk b m c) : IsWalk a (ℓ ++ m) c := by
  induction ℓ generalizing a with
  | nil =>
    obtain rfl : a = b := isWalk_nil.1 h
    exact h'
  | cons x ℓ ih => exact isWalk_cons.2 ⟨(isWalk_cons.1 h).1, ih (isWalk_cons.1 h).2⟩

theorem IsWalk.smul {a b : ModularVertex G p cusp ι} {ℓ : List (ModularVertex G p cusp ι)}
    (h : IsWalk a ℓ b) (φ : orderNormalizer G C) :
    IsWalk (φ • a) (ℓ.map fun u => φ • u) (φ • b) := by
  induction ℓ generalizing a with
  | nil => exact isWalk_nil.2 (congrArg (fun u => φ • u) (isWalk_nil.1 h))
  | cons x ℓ ih => exact isWalk_cons.2 ⟨(isWalk_cons.1 h).1.smul φ, ih (isWalk_cons.1 h).2⟩

/-- An edge path traversed backwards is an edge path. -/
theorem IsWalk.reverse {a b : ModularVertex G p cusp ι} {ℓ : List (ModularVertex G p cusp ι)}
    (h : IsWalk a ℓ b) : IsWalk b (a :: ℓ).reverse.tail a := by
  induction ℓ generalizing a with
  | nil => exact isWalk_nil.2 (isWalk_nil.1 h).symm
  | cons x ℓ ih =>
    have h1 : (a :: x :: ℓ).reverse.tail = (x :: ℓ).reverse.tail ++ [a] := by
      rw [List.reverse_cons (a := a), List.tail_append_of_ne_nil (by simp)]
    rw [h1]
    exact (ih (isWalk_cons.1 h).2).append
      (isWalk_cons.2 ⟨(isWalk_cons.1 h).1.symm, isWalk_nil.2 rfl⟩)

/-- The vertices of an edge path, with its origin, end with its end. -/
theorem IsWalk.exists_eq_append {a b : ModularVertex G p cusp ι}
    {ℓ : List (ModularVertex G p cusp ι)} (h : IsWalk a ℓ b) :
    ∃ A : List (ModularVertex G p cusp ι), a :: ℓ = A ++ [b] := by
  induction ℓ generalizing a with
  | nil =>
    obtain rfl : a = b := isWalk_nil.1 h
    exact ⟨[], rfl⟩
  | cons x ℓ ih =>
    obtain ⟨A, hA⟩ := ih (isWalk_cons.1 h).2
    exact ⟨a :: A, by rw [hA]; rfl⟩

/-- Equivariant edge paths compose: the translate by `ψ` of an edge path from `φ • v` to `w`,
followed by an edge path from `ψ • w` to `u`, is an edge path from `(ψ * φ) • v` to `u`. -/
theorem IsWalk.smul_append {v w u : ModularVertex G p cusp ι} {φ ψ : orderNormalizer G C}
    {ℓ m : List (ModularVertex G p cusp ι)} (h : IsWalk (φ • v) ℓ w) (h' : IsWalk (ψ • w) m u) :
    IsWalk ((ψ * φ) • v) ((ℓ.map fun a => ψ • a) ++ m) u := by
  rw [mul_smul]
  exact (h.smul ψ).append h'

/-- The elementary moves on a segment of an edge path: an edge traversed forth and back is
removed, two sides of a square are replaced by the other two, and three sides of a pentagon are
replaced by the other two. -/
def IsMove (M M' : List (ModularVertex G p cusp ι)) : Prop :=
  (∃ a b, a.Adj b ∧ M = [a, b, a] ∧ M' = [a]) ∨
    (∃ a b c d, IsSquare a b c d ∧ M = [a, b, c] ∧ M' = [a, d, c]) ∨
    ∃ a b c d e, IsPentagon a b c d e ∧ M = [a, b, c, d] ∧ M' = [a, e, d]

theorem IsMove.smul {M M' : List (ModularVertex G p cusp ι)} (h : IsMove M M')
    (φ : orderNormalizer G C) : IsMove (M.map fun u => φ • u) (M'.map fun u => φ • u) := by
  rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, c, d, hs, rfl, rfl⟩ | ⟨a, b, c, d, e, hp, rfl, rfl⟩
  · exact Or.inl ⟨φ • a, φ • b, hab.smul φ, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨φ • a, φ • b, φ • c, φ • d, hs.smul φ, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨φ • a, φ • b, φ • c, φ • d, φ • e, hp.smul φ, rfl, rfl⟩)

/-- Two lists of vertices, the vertices of two edge paths with their origins, are homotopic
with fixed ends in the two-dimensional faces of the modular complex: they are related by the
equivalence relation generated by the elementary moves on the segments of a list. -/
def Homotopic : List (ModularVertex G p cusp ι) → List (ModularVertex G p cusp ι) → Prop :=
  Relation.EqvGen fun L L' => ∃ L₁ L₂ M M', IsMove M M' ∧ L = L₁ ++ M ++ L₂ ∧ L' = L₁ ++ M' ++ L₂

theorem Homotopic.refl (L : List (ModularVertex G p cusp ι)) : Homotopic L L :=
  Relation.EqvGen.refl L

theorem Homotopic.symm {L L' : List (ModularVertex G p cusp ι)} (h : Homotopic L L') :
    Homotopic L' L :=
  Relation.EqvGen.symm _ _ h

theorem Homotopic.trans {L L' L'' : List (ModularVertex G p cusp ι)} (h : Homotopic L L')
    (h' : Homotopic L' L'') : Homotopic L L'' :=
  Relation.EqvGen.trans _ _ _ h h'

theorem Homotopic.of_isMove {M M' : List (ModularVertex G p cusp ι)} (h : IsMove M M')
    (L₁ L₂ : List (ModularVertex G p cusp ι)) : Homotopic (L₁ ++ M ++ L₂) (L₁ ++ M' ++ L₂) :=
  Relation.EqvGen.rel _ _ ⟨L₁, L₂, M, M', h, rfl, rfl⟩

theorem Homotopic.append_left {L L' : List (ModularVertex G p cusp ι)} (h : Homotopic L L')
    (A : List (ModularVertex G p cusp ι)) : Homotopic (A ++ L) (A ++ L') := by
  unfold Homotopic at h ⊢
  induction h with
  | rel x y h =>
    obtain ⟨L₁, L₂, M, M', hm, rfl, rfl⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨A ++ L₁, L₂, M, M', hm, by simp, by simp⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

theorem Homotopic.append_right {L L' : List (ModularVertex G p cusp ι)} (h : Homotopic L L')
    (B : List (ModularVertex G p cusp ι)) : Homotopic (L ++ B) (L' ++ B) := by
  unfold Homotopic at h ⊢
  induction h with
  | rel x y h =>
    obtain ⟨L₁, L₂, M, M', hm, rfl, rfl⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨L₁, L₂ ++ B, M, M', hm, by simp, by simp⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

theorem Homotopic.smul {L L' : List (ModularVertex G p cusp ι)} (h : Homotopic L L')
    (φ : orderNormalizer G C) : Homotopic (L.map fun u => φ • u) (L'.map fun u => φ • u) := by
  unfold Homotopic at h ⊢
  induction h with
  | rel x y h =>
    obtain ⟨L₁, L₂, M, M', hm, rfl, rfl⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨L₁.map fun u => φ • u, L₂.map fun u => φ • u,
      M.map fun u => φ • u, M'.map fun u => φ • u, hm.smul φ, by simp, by simp⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- An edge path followed by the same path backwards is homotopic to the constant path. -/
theorem IsWalk.homotopic_append_reverse {a b : ModularVertex G p cusp ι}
    {ℓ : List (ModularVertex G p cusp ι)} (h : IsWalk a ℓ b) :
    Homotopic ((a :: ℓ) ++ (a :: ℓ).reverse.tail) [a] := by
  induction ℓ generalizing a with
  | nil => exact Homotopic.refl _
  | cons x ℓ ih =>
    have h1 : (a :: x :: ℓ) ++ (a :: x :: ℓ).reverse.tail =
        [a] ++ ((x :: ℓ) ++ (x :: ℓ).reverse.tail) ++ [a] := by
      rw [List.reverse_cons (a := a), List.tail_append_of_ne_nil (by simp)]
      simp
    rw [h1]
    exact (((ih (isWalk_cons.1 h).2).append_left [a]).append_right [a]).trans
      (Homotopic.of_isMove (Or.inl ⟨a, x, (isWalk_cons.1 h).1, rfl, rfl⟩) [] [])

/-- The equivariant edge paths from the vertex `v` to the vertex `w`: the pairs of a symmetry
`φ` of the Farey set and an edge path from `φ • v` to `w`, given by the list of its vertices
after `φ • v`. -/
abbrev ArrowData (v w : ModularVertex G p cusp ι) : Type _ :=
  {x : orderNormalizer G C × List (ModularVertex G p cusp ι) // IsWalk (x.1 • v) x.2 w}

/-- Two equivariant edge paths from `v` to `w` give the same arrow: their symmetries differ by
the action of an element of the group `G`, so that they are lifts of one mapping class, and
their edge paths are homotopic. -/
def ArrowData.Rel {v w : ModularVertex G p cusp ι} (x y : ArrowData v w) : Prop :=
  (∃ g : G, ∀ c : C, (y.1.1 : Equiv.Perm C) c = g • (x.1.1 : Equiv.Perm C) c) ∧
    Homotopic (x.1.1 • v :: x.1.2) (y.1.1 • v :: y.1.2)

/-- Equivariant edge paths compose: `(φ, ℓ)` from `v` to `w` followed by `(ψ, m)` from `w` to
`u` is the pair of `ψ * φ` and of the path that runs through the translate of `ℓ` by `ψ`, from
`(ψ * φ) • v` to `ψ • w`, and then through `m`. -/
def ArrowData.comp {v w u : ModularVertex G p cusp ι} (x : ArrowData v w) (y : ArrowData w u) :
    ArrowData v u :=
  ⟨(y.1.1 * x.1.1, (x.1.2.map fun a => y.1.1 • a) ++ y.1.2), x.2.smul_append y.2⟩

theorem ArrowData.Rel.comp {v w u : ModularVertex G p cusp ι} {x x' : ArrowData v w}
    {y y' : ArrowData w u} (hx : x.Rel x') (hy : y.Rel y') : (x.comp y).Rel (x'.comp y') := by
  obtain ⟨⟨g, hg⟩, H1⟩ := hx
  obtain ⟨⟨k, hk⟩, H2⟩ := hy
  obtain ⟨g₁, hg₁⟩ := y.1.1.2.2.1 g
  refine ⟨⟨k * g₁, fun c => ?_⟩, ?_⟩
  · change (y'.1.1 : Equiv.Perm C) ((x'.1.1 : Equiv.Perm C) c) =
      (k * g₁) • (y.1.1 : Equiv.Perm C) ((x.1.1 : Equiv.Perm C) c)
    rw [hk, hg, hg₁, mul_smul]
  · have hψ : ∀ a : ModularVertex G p cusp ι, y'.1.1 • a = y.1.1 • a :=
      smul_eq_smul_of_forall_apply_eq_smul hk
    have hfun : (fun a : ModularVertex G p cusp ι => y'.1.1 • a) = fun a => y.1.1 • a :=
      funext hψ
    obtain ⟨A, hA⟩ := x'.2.exists_eq_append
    have e1 : (y.1.1 * x.1.1) • v :: ((x.1.2.map fun a => y.1.1 • a) ++ y.1.2) =
        ((x.1.1 • v :: x.1.2).map fun a => y.1.1 • a) ++ y.1.2 := by
      rw [mul_smul]
      rfl
    have e2 : (y'.1.1 * x'.1.1) • v :: ((x'.1.2.map fun a => y'.1.1 • a) ++ y'.1.2) =
        (A.map fun a => y.1.1 • a) ++ (y.1.1 • w :: y'.1.2) := by
      rw [mul_smul, hψ, hfun, ← List.cons_append, ← List.map_cons, hA]
      simp
    have e3 : ((x'.1.1 • v :: x'.1.2).map fun a => y.1.1 • a) ++ y.1.2 =
        (A.map fun a => y.1.1 • a) ++ (y.1.1 • w :: y.1.2) := by
      rw [hA]
      simp
    rw [hψ w] at H2
    show Homotopic ((y.1.1 * x.1.1) • v :: ((x.1.2.map fun a => y.1.1 • a) ++ y.1.2))
      ((y'.1.1 * x'.1.1) • v :: ((x'.1.2.map fun a => y'.1.1 • a) ++ y'.1.2))
    rw [e1, e2]
    exact (((H1.smul y.1.1).append_right y.1.2).trans (e3 ▸ Homotopic.refl _)).trans
      (H2.append_left _)

theorem ArrowData.Rel.refl {v w : ModularVertex G p cusp ι} (x : ArrowData v w) : x.Rel x :=
  ⟨⟨1, fun _ => (one_smul G _).symm⟩, Homotopic.refl _⟩

theorem ArrowData.Rel.symm {v w : ModularVertex G p cusp ι} {x y : ArrowData v w} (h : x.Rel y) :
    y.Rel x := by
  obtain ⟨⟨g, hg⟩, hh⟩ := h
  exact ⟨⟨g⁻¹, fun c => by rw [hg c, inv_smul_smul]⟩, hh.symm⟩

theorem ArrowData.Rel.trans {v w : ModularVertex G p cusp ι} {x y z : ArrowData v w}
    (h : x.Rel y) (h' : y.Rel z) : x.Rel z := by
  obtain ⟨⟨g, hg⟩, hh⟩ := h
  obtain ⟨⟨g', hg'⟩, hh'⟩ := h'
  exact ⟨⟨g' * g, fun c => by rw [hg' c, hg c, mul_smul]⟩, hh.trans hh'⟩

/-- The relation of giving the same arrow, as an equivalence relation on the equivariant edge
paths from `v` to `w`. -/
def arrowSetoid (v w : ModularVertex G p cusp ι) : Setoid (ArrowData v w) :=
  ⟨ArrowData.Rel, ArrowData.Rel.refl, ArrowData.Rel.symm, ArrowData.Rel.trans⟩

/-- The equivariant arrows from the vertex `v` to the vertex `w` of the modular complex: the
pairs of a mapping class `g` and a class of edge paths from `g • v` to `w`. -/
def Arrow (v w : ModularVertex G p cusp ι) : Type _ :=
  Quotient (arrowSetoid v w)

/-- The equivariant arrow from `v` to `w` given by a symmetry `φ` of the Farey set and an edge
path `ℓ` from `φ • v` to `w`. -/
def Arrow.mk {v w : ModularVertex G p cusp ι} (φ : orderNormalizer G C)
    (ℓ : List (ModularVertex G p cusp ι)) (h : IsWalk (φ • v) ℓ w) : Arrow v w :=
  Quotient.mk (arrowSetoid v w) ⟨(φ, ℓ), h⟩

/-- Composition of equivariant arrows. -/
def Arrow.comp {v w u : ModularVertex G p cusp ι} : Arrow v w → Arrow w u → Arrow v u :=
  Quotient.map₂ ArrowData.comp fun _ _ hx _ _ hy => ArrowData.Rel.comp hx hy

/-- The identity arrow of a vertex: the trivial mapping class and the constant path. -/
def Arrow.id (v : ModularVertex G p cusp ι) : Arrow v v :=
  Arrow.mk 1 [] (isWalk_nil.2 (one_smul _ v))

theorem Arrow.mk_comp_mk {v w u : ModularVertex G p cusp ι} (φ ψ : orderNormalizer G C)
    (ℓ m : List (ModularVertex G p cusp ι)) (h : IsWalk (φ • v) ℓ w) (h' : IsWalk (ψ • w) m u) :
    (Arrow.mk φ ℓ h).comp (Arrow.mk ψ m h') =
      Arrow.mk (ψ * φ) ((ℓ.map fun a => ψ • a) ++ m) (h.smul_append h') :=
  rfl

theorem Arrow.id_comp {v w : ModularVertex G p cusp ι} (f : Arrow v w) :
    (Arrow.id v).comp f = f := by
  induction f using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk (arrowSetoid v w)) (Subtype.ext (Prod.ext (mul_one _) rfl))

theorem Arrow.comp_id {v w : ModularVertex G p cusp ι} (f : Arrow v w) :
    f.comp (Arrow.id w) = f := by
  induction f using Quotient.inductionOn with
  | _ x =>
    refine congrArg (Quotient.mk (arrowSetoid v w)) (Subtype.ext (Prod.ext (one_mul _) ?_))
    change (x.1.2.map fun a => (1 : orderNormalizer G C) • a) ++ [] = x.1.2
    simp

theorem Arrow.comp_assoc {v w u t : ModularVertex G p cusp ι} (f : Arrow v w) (g : Arrow w u)
    (h : Arrow u t) : (f.comp g).comp h = f.comp (g.comp h) := by
  induction f using Quotient.inductionOn with
  | _ x =>
    induction g using Quotient.inductionOn with
    | _ y =>
      induction h using Quotient.inductionOn with
      | _ z =>
        refine congrArg (Quotient.mk (arrowSetoid v t))
          (Subtype.ext (Prod.ext (mul_assoc _ _ _) ?_))
        change (((x.1.2.map fun a => y.1.1 • a) ++ y.1.2).map fun a => z.1.1 • a) ++ z.1.2 =
          (x.1.2.map fun a => (z.1.1 * y.1.1) • a) ++ ((y.1.2.map fun a => z.1.1 • a) ++ z.1.2)
        simp [mul_smul]

/-- The equivariant arrows make the vertices of the modular complex a category. -/
instance instCategory : Category (ModularVertex G p cusp ι) where
  Hom := Arrow
  id := Arrow.id
  comp := Arrow.comp
  id_comp := Arrow.id_comp
  comp_id := Arrow.comp_id
  assoc := Arrow.comp_assoc

/-- Every equivariant arrow is invertible: the inverse of the class of `(φ, ℓ)` is the class of
`φ⁻¹` and of the translate by `φ⁻¹` of the path `ℓ` traversed backwards. -/
theorem Arrow.isIso {v w : ModularVertex G p cusp ι} (f : v ⟶ w) : IsIso f := by
  induction f using Quotient.inductionOn with
  | _ x =>
    obtain ⟨⟨φ, ℓ⟩, hx⟩ := x
    have hr : IsWalk (φ⁻¹ • w) ((φ • v :: ℓ).reverse.tail.map fun a => φ⁻¹ • a) v := by
      have h := (IsWalk.reverse hx).smul φ⁻¹
      rwa [inv_smul_smul] at h
    refine ⟨⟨Arrow.mk φ⁻¹ _ hr, Quotient.sound ⟨⟨1, fun c => ?_⟩, ?_⟩,
      Quotient.sound ⟨⟨1, fun c => ?_⟩, ?_⟩⟩⟩
    · change (1 : Equiv.Perm C) c = (1 : G) • ((φ⁻¹ * φ : orderNormalizer G C) : Equiv.Perm C) c
      rw [inv_mul_cancel, one_smul]
      rfl
    · have key := (IsWalk.homotopic_append_reverse hx).smul φ⁻¹
      have e1 : (φ⁻¹ * φ) • v :: ((ℓ.map fun a => φ⁻¹ • a) ++
          ((φ • v :: ℓ).reverse.tail.map fun a => φ⁻¹ • a)) =
          ((φ • v :: ℓ) ++ (φ • v :: ℓ).reverse.tail).map fun a => φ⁻¹ • a := by
        rw [mul_smul]
        simp
      have e2 : (1 : orderNormalizer G C) • v :: [] = [φ • v].map fun a => φ⁻¹ • a := by
        simp
      change Homotopic ((φ⁻¹ * φ) • v :: ((ℓ.map fun a => φ⁻¹ • a) ++
        ((φ • v :: ℓ).reverse.tail.map fun a => φ⁻¹ • a))) ((1 : orderNormalizer G C) • v :: [])
      rw [e1, e2]
      exact key
    · change (1 : Equiv.Perm C) c = (1 : G) • ((φ * φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) c
      rw [mul_inv_cancel, one_smul]
      rfl
    · obtain ⟨A, hA⟩ := IsWalk.exists_eq_append hx
      have hA' : φ • v :: ℓ = A ++ [w] := hA
      have hrev : IsWalk w A.reverse (φ • v) := by
        have h := IsWalk.reverse hx
        rwa [hA', List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.tail_cons] at h
      have key := IsWalk.homotopic_append_reverse hrev
      have e0 : (w :: A.reverse).reverse.tail = ℓ := by
        rw [List.reverse_cons, List.reverse_reverse, ← hA', List.tail_cons]
      have e1 : (φ * φ⁻¹) • w :: ((((φ • v :: ℓ).reverse.tail.map fun a => φ⁻¹ • a).map
          fun a => φ • a) ++ ℓ) = (w :: A.reverse) ++ (w :: A.reverse).reverse.tail := by
        have hid : ((fun a : ModularVertex G p cusp ι => φ • a) ∘ fun a => φ⁻¹ • a) = _root_.id :=
          funext fun a => smul_inv_smul φ a
        rw [e0, hA', mul_inv_cancel, one_smul]
        simp [hid]
      change Homotopic ((φ * φ⁻¹) • w :: ((((φ • v :: ℓ).reverse.tail.map fun a => φ⁻¹ • a).map
        fun a => φ • a) ++ ℓ)) ((1 : orderNormalizer G C) • w :: [])
      rw [e1, one_smul]
      exact key

/-- The groupoid of the equivariant arrows between the vertices of the modular complex. -/
noncomputable instance instGroupoid : Groupoid (ModularVertex G p cusp ι) where
  inv f := haveI := Arrow.isIso f; CategoryTheory.inv f
  inv_comp f := haveI := Arrow.isIso f; IsIso.inv_hom_id f
  comp_inv f := haveI := Arrow.isIso f; IsIso.hom_inv_id f

end ModularVertex

variable (G p cusp ι) in
/-- The *modular groupoid* of the surface `S` with universal cover `p : E → S`, Farey set `C` and
fundamental group `G`, built from the modular complex of `S` by Fock and Goncharov.  The vertices
of the complex are the isotopy classes of the ideal triangulations of `S` with edges indexed by
`ι`, the indexing being forgotten, which are dual to the three-valent ribbon graphs embedded in
`S`; its edges are the diagonal exchanges, and its two-dimensional faces the squares and the
pentagons of diagonal exchanges.  An equivariant arrow from the vertex `v` to the vertex `w` is
a pair `(g, ℓ)` of a mapping class `g` and a class of edge paths `ℓ` from `g • v` to `w`, two
paths being identified when they are homotopic with fixed ends in the faces; the arrow `(g, ℓ)`
from `v` to `w` followed by `(h, m)` from `w` to `u` is the pair of `h * g` and of the path
through the translate `h • ℓ` and then through `m`, and the identity of `v` is the pair of the
trivial mapping class and the constant path.  The objects of the groupoid are the orbits of the
mapping classes on the vertices, each with a representative vertex, and the morphisms from an
orbit to another one are the equivariant arrows between their representatives.

See more: fock-goncharov-moduli-local-systems p.49
See more: fock-goncharov-moduli-local-systems p.50
See more: chekhov-fock-quantum-teichmuller p.3; fock-goncharov-moduli-local-systems p.50
Convention: ribbon graphs are the dual ideal triangulations, a vertex being the set of the lifts of the edges to the Farey set; a mapping class is a symmetry `FareySet.orderNormalizer` of the Farey set up to the action of the fundamental group; homotopy in the 2-skeleton is the relation on edge paths generated by removing a backtracking and by crossing a square or a pentagon; the representative of an orbit is `Quotient.out`, and another choice gives an equivalent groupoid; the edges are indexed by `ι` only to name them, and with `ι` not of the cardinality of the set of edges of an ideal triangulation of the surface there is no vertex and no object. -/
noncomputable def modularComplexGroupoid : Grpd :=
  Grpd.of (InducedCategory (ModularVertex G p cusp ι)
    (Quotient.out (s := MulAction.orbitRel (orderNormalizer G C) (ModularVertex G p cusp ι))))

namespace modularComplexGroupoid

/-- The object of the modular groupoid given by a vertex of the modular complex: the orbit of
the vertex under the mapping classes. -/
def objMk (v : ModularVertex G p cusp ι) : modularComplexGroupoid G p cusp ι :=
  Quotient.mk _ v

/-- The representative vertex of an object of the modular groupoid. -/
noncomputable def vertex (O : modularComplexGroupoid G p cusp ι) : ModularVertex G p cusp ι :=
  Quotient.out O

/-- The morphism of the modular groupoid from `O` to `O'` given by a symmetry `φ` of the Farey
set and an edge path `ℓ` from the image under `φ` of the representative vertex of `O` to the
representative vertex of `O'`. -/
noncomputable def homMk {O O' : modularComplexGroupoid G p cusp ι} (φ : orderNormalizer G C)
    (ℓ : List (ModularVertex G p cusp ι))
    (h : ModularVertex.IsWalk (φ • vertex O) ℓ (vertex O')) : O ⟶ O' :=
  InducedCategory.homMk (ModularVertex.Arrow.mk φ ℓ h)

end modularComplexGroupoid

end FareySet
