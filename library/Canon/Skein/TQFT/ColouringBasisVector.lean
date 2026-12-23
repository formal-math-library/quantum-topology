import Canon.Skein.Graph.Basic
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic

namespace Skein.SikoraGraph

variable (S : SikoraGraph)

/-- The 1-complex `S` has vertices at most trivalent: at each vertex at most three edge ends
meet (an edge with both ends at `v` counts twice). This is the print's hypothesis on a spine;
no declaration of this file takes it.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.

Catalogue: qt-con-colouring-basis-vector. -/
def IsAtMostTrivalent : Prop :=
  ∀ v, Set.ncard {h : S.E × Bool | S.vertexOf h = v} ≤ 3

open Classical in
/-- The label that a labelling `w` of the 1-cells puts on the edge end numbered `i` at the
vertex `v`, and `0` when no edge end at `v` bears the number `i` (a missing edge is read as
label `0`: at a vertex of valence below three the triple of Fact 2.4 is padded with zeros).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.

Catalogue: qt-con-colouring-basis-vector. -/
noncomputable def incidenceLabel (w : S.E ⊕ S.L → ℕ) (v : S.V) (i : ℕ) : ℕ :=
  if h : ∃ h : S.E × Bool, S.vertexOf h = v ∧ S.incidenceIndex h = i then
    w (.inl h.choose.1)
  else 0

/-- A labelling `w` of the 1-cells (edges and free loops) of `S` at level `r` is admissible: every
label is an integer between `0` and `r − 2`, and at each vertex the labels of the (at most
three) edge ends, padded with zeros, form an admissible triple: the three triangle
inequalities, an even sum, and a sum at most `2r − 4` (Fact 2.4 (a), (b), (c)). On a graph with
a vertex of valence above three the edge ends numbered above three are not read; such a graph
is no spine of the print, and statements add `IsAtMostTrivalent`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.

Catalogue: qt-con-colouring-basis-vector. -/
def IsAdmissibleLabelling (r : ℕ) (w : S.E ⊕ S.L → ℕ) : Prop :=
  (∀ x, w x ∈ QuantumGroup.levelColors r) ∧
    ∀ v, QuantumGroup.IsAdmissibleColorTriple r (S.incidenceLabel w v 1)
      (S.incidenceLabel w v 2) (S.incidenceLabel w v 3)

/-- The admissible labellings of the 1-cells of `S` at level `r`: the set that indexes the basis
of `V(∂H)` in Fact 2.6, as a subtype (no value is given to a labelling outside it). This is a
type for every `r`; at `r ≤ 1` it is empty unless `S` has no vertex and no 1-cell.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.

Catalogue: qt-con-colouring-basis-vector. -/
def AdmissibleLabelling (r : ℕ) : Type :=
  {w : S.E ⊕ S.L → ℕ // S.IsAdmissibleLabelling r w}

/-- There are finitely many admissible labellings: each of the finitely many 1-cells carries one
of the `r − 1` labels `0, …, r − 2`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.

Catalogue: qt-con-colouring-basis-vector. -/
instance instFiniteAdmissibleLabelling (r : ℕ) : Finite (S.AdmissibleLabelling r) := by
  refine Finite.of_injective
    (fun w : S.AdmissibleLabelling r => fun x =>
      (⟨w.1 x, Finset.mem_range.1 (w.2.1 x)⟩ : Fin (r - 1))) ?_
  intro w w' h
  apply Subtype.ext
  funext x
  have := congrFun h x
  simpa using congrArg Fin.val this

variable {S}

/-- The label at the edge end `h` of `v`, read through its number: an edge end at `v` numbered
`i` gives the label of its edge.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.

Catalogue: qt-con-colouring-basis-vector. -/
theorem incidenceLabel_eq (w : S.E ⊕ S.L → ℕ) {v : S.V} {i : ℕ} (h : S.E × Bool)
    (hv : S.vertexOf h = v) (hi : S.incidenceIndex h = i) :
    S.incidenceLabel w v i = w (.inl h.1) := by
  have hex : ∃ h : S.E × Bool, S.vertexOf h = v ∧ S.incidenceIndex h = i := ⟨h, hv, hi⟩
  rw [incidenceLabel, dif_pos hex]
  have hspec := hex.choose_spec
  have heq : hex.choose = h :=
    (S.incidenceIndex_bijOn v).injOn hspec.1 hv (hspec.2.trans hi.symm)
  rw [heq]

/-- A number above the valence of `v` is the number of no edge end at `v`: the label read there
is `0`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.

Catalogue: qt-con-colouring-basis-vector. -/
theorem incidenceLabel_eq_zero_of_lt (w : S.E ⊕ S.L → ℕ) {v : S.V} {i : ℕ}
    (hi : Set.ncard {h : S.E × Bool | S.vertexOf h = v} < i) :
    S.incidenceLabel w v i = 0 := by
  rw [incidenceLabel, dif_neg]
  rintro ⟨h, hv, rfl⟩
  have := (S.incidenceIndex_bijOn v).mapsTo hv
  exact absurd (Set.mem_Icc.1 this).2 (not_le.2 hi)

end Skein.SikoraGraph
