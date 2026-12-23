/-
Indexed ideal triangulations of a punctured surface, up to isotopy.
-/
import Canon.Surface.IdealTriangulation.Moves

/-!
# The set `Λ(S)` of indexed ideal triangulations

An ideal triangulation of a punctured surface `S` with `n` edges is *indexed* when its edges
carry the labels `1, …, n`.  Two indexed ideal triangulations are identified when an isotopy of
the surface moves each edge of the first onto the edge of the second with the same label.  The
classes form the set `Λ(S)` on which the coordinate changes of the quantum Teichmüller space
are indexed.

## Main definitions

* `IndexedIdealTriangulation S`: the ideal triangulations of `S` with edges labelled by `Fin n`,
  for some `n`.
* `IndexedIdealTriangulation.IsIsotopic`: isotopy with the labels transported.
* `IndexedIdealTriangulations S`: the set `Λ(S)` of classes.
* `IndexedIdealTriangulations.mk T`: the class of an ideal triangulation `T` with edges
  labelled by `Fin n`.
-/

open Surface

/-- The indexed ideal triangulations of a space `S`: a number `n` of edges, a number `m` of
faces, and an ideal triangulation of `S` whose edges carry the labels in `Fin n` and whose faces
are numbered by `Fin m`.  Every label is the label of exactly one edge. -/
def IndexedIdealTriangulation (S : Type*) [TopologicalSpace S] : Type _ :=
  (n : ℕ) × (m : ℕ) × IdealTriangulation S (Fin m) (Fin n)

/-- Two indexed ideal triangulations are *isotopic*: they have the same number `n` of edges and
some homeomorphism of the surface isotopic to the identity carries, for every label `i`, the
edge `i` of the first onto the edge `i` of the second.  The numbering of the faces plays no
role. -/
def IndexedIdealTriangulation.IsIsotopic {S : Type*} [TopologicalSpace S]
    (a b : IndexedIdealTriangulation S) : Prop :=
  ∃ h : a.1 = b.1, a.2.2.IsIsotopic b.2.2 (finCongr h)

/-- The set `Λ(S)` of *indexed ideal triangulations* of a punctured surface `S` up to isotopy.

An ideal triangulation of `S` (`Surface.IdealTriangulation`) is a finite family of arcs, its
edges, that cut `S` into ideal triangles; it is indexed when its `n` edges are labelled by
`1, …, n`, each label being used for exactly one edge.  An element of `Λ(S)` is a class of
indexed ideal triangulations, two of them being in the same class when they have the same
number of edges and a homeomorphism of `S` isotopic to the identity carries every edge of the
first onto the edge of the second that has the same label: the labelling is transported along
the isotopy.

See more: standard textbooks
Convention: the labels are the elements `0, …, n - 1` of `Fin n`, where the source counts from `1`; the faces are parametrised and numbered, and the class does not depend on this; as for `Surface.IdealTriangulation`, unglued sides are allowed, the source's surfaces being those without boundary edge. -/
def IndexedIdealTriangulations (S : Type*) [TopologicalSpace S] : Type _ :=
  Quot (IndexedIdealTriangulation.IsIsotopic (S := S))

/-- The element of `Λ(S)` given by an ideal triangulation of `S` whose edges are labelled by
`Fin n` and whose faces are numbered by `Fin m`: its class up to isotopy. -/
def IndexedIdealTriangulations.mk {S : Type*} [TopologicalSpace S] {n m : ℕ}
    (T : IdealTriangulation S (Fin m) (Fin n)) : IndexedIdealTriangulations S :=
  Quot.mk _ ⟨n, m, T⟩
