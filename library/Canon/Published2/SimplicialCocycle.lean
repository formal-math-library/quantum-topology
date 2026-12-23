/-
Group-valued 1-cocycles on a simplicial complex and the coverings that they determine.
-/
import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Lattice

/-!
# Coverings given by 1-cocycles

A 1-cocycle on a simplicial complex `K` with values in a group `G`, which need not be abelian,
labels the oriented edges of `K` by elements of `G`, multiplicatively around every triangle.  It
determines a covering of `K` with one sheet for each element of `G`: running along an edge changes
the sheet by the label.  For `G` of order two these are the double coverings.  The covering has a
section exactly when the cocycle is a coboundary.

## Main definitions

* `Published2.SimplicialCocycle K G`: the 1-cocycles.
* `Published2.SimplicialCocycle.IsCoboundary c`: the cocycle `c` is a coboundary.
* `Published2.SimplicialCocycle.cover c`: the covering complex of the cocycle `c`.
-/

namespace Published2

variable {ι : Type*} [DecidableEq ι]

/-- A **1-cocycle** on the simplicial complex `K` with values in a group `G`, abelian or not: an
element `c i j` of `G` for every edge `{i, j}` of `K`, run from `i` to `j`, such that
`c j i = (c i j)⁻¹`, and `c i j * c j k = c i k` for every triangle `{i, j, k}` of `K`.  In the
language of lattice gauge theory it is a flat gauge field.

Original citation: Olum, Non-abelian cohomology and van Kampen's theorem.
See more: standard notion (Dinur, Meshulam, Near coverings and cosystolic expansion, arXiv:1909.08507, Section
2.3 (after Olum, 1958))
See more: neumann-extended-bloch-group p.12
Convention: a cocycle is written as a function of two vertices, with the value 1 when they are equal or span no edge. -/
@[ext]
structure SimplicialCocycle (K : AbstractSimplicialComplex ι) (G : Type*) [Group G] extends
    K.LatticeGaugeField G where
  /-- The elements at the edges of a triangle multiply to the unit around the triangle. -/
  isFlat : toLatticeGaugeField.IsFlat

namespace SimplicialCocycle

variable {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]

/-- A cocycle is applied to the two ends of an edge. -/
instance : CoeFun (SimplicialCocycle K G) fun _ => ι → ι → G :=
  ⟨fun c => c.toFun⟩

/-- The 1-cocycle `c` is a **coboundary**: there is a function `φ` of the vertices with values in
`G` such that `c i j = (φ i)⁻¹ * φ j` on every edge.  For an abelian group, written additively, this
is the difference `φ j - φ i`.

Original citation: Olum, Non-abelian cohomology and van Kampen's theorem.
See more: standard notion (Dinur, Meshulam, Near coverings and cosystolic expansion, arXiv:1909.08507, Section
2.3 (after Olum, 1958)) -/
def IsCoboundary (c : SimplicialCocycle K G) : Prop :=
  ∃ φ : ι → G, ∀ i j, {i, j} ∈ K → c i j = (φ i)⁻¹ * φ j

/-- The **covering complex** of a 1-cocycle `c`: its vertices are the pairs `(g, i)` of a sheet `g`
in `G` and a vertex `i` of `K`, and its simplices are the sets that lie over a simplex of `K` and in
which the sheets of any two vertices `(g, i)` and `(h, j)` are related by `h = g * c i j`.  Such a
set has exactly one vertex over each vertex of the simplex below it.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Dinur, Meshulam, Near coverings and cosystolic expansion, arXiv:1909.08507, Section 2.4
Convention: the label of an edge multiplies the sheet on the right, so that `G` acts on the covering by multiplication from the left. -/
def cover (c : SimplicialCocycle K G) : AbstractSimplicialComplex (G × ι) where
  faces := {s | s.image Prod.snd ∈ K ∧ ∀ x ∈ s, ∀ y ∈ s, y.1 = x.1 * c x.2 y.2}
  isRelLowerSet_faces := fun s hs =>
    ⟨Finset.image_nonempty.1 (K.isRelLowerSet_faces hs.1).1, fun r hrs hr =>
      ⟨(K.isRelLowerSet_faces hs.1).2 (Finset.image_subset_image hrs) (hr.image _),
        fun x hx y hy => hs.2 x (hrs hx) y (hrs hy)⟩⟩
  singleton_mem x := by
    refine ⟨(Finset.image_singleton Prod.snd x).symm ▸ K.singleton_mem x.2, fun y hy z hz => ?_⟩
    rw [Finset.mem_singleton.1 hy, Finset.mem_singleton.1 hz]
    exact (mul_one x.1).symm.trans (congrArg _ (c.map_self x.2).symm)

end SimplicialCocycle

end Published2
