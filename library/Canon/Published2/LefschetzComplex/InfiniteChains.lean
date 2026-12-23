import Canon.Published2.LefschetzComplex.Basic

/-!
# Infinite chains

The boundary map of a cell complex makes sense for infinite chains also, which are arbitrary
functions on the cells, if every cell is a face of only finitely many cells of the next higher
dimension. This holds in a locally finite complex, in which every cell is a face of only finitely
many cells of all dimensions together.

## Main definitions

* `LefschetzComplex.IsStarFinite`: each cell is a face of finitely many cells.
* `LefschetzComplex.IsOfLocallyFiniteType`: each skeleton is star finite.
* `LefschetzComplex.infiniteBoundary`: the boundary map on infinite chains.
-/

universe u v

namespace Published2.LefschetzComplex

variable {R : Type u} [CommRing R] (K : LefschetzComplex.{u, v} R)

/-- The **star** of a cell `b`: the cells, of all dimensions, of which `b` is a face. They are those
that one reaches from `b` by going up, one dimension at a time, from a cell `x` to a cell `y` whose
incidence number `[y : x]` is not zero; the cell `b` itself is one of them. -/
def star (b : Σ n, K.Cell n) : Set (Σ n, K.Cell n) :=
  {a | Relation.ReflTransGen (fun c d => ∃ (n : ℕ) (x : K.Cell n) (y : K.Cell (n + 1)),
    c = ⟨n, x⟩ ∧ d = ⟨n + 1, y⟩ ∧ K.incidence n y x ≠ 0) b a}

/-- A Lefschetz complex is **star finite** when the star of every cell is finite: the cell is a face
of only finitely many cells, of all dimensions together. As the complex is also closure finite, it
is then **locally finite**.

See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5 (vertex schemes and CW
complexes) -/
def IsStarFinite : Prop :=
  ∀ b : Σ n, K.Cell n, (K.star b).Finite

/-- A Lefschetz complex is **of locally finite type** when each of its skeleta is locally finite.
This means that every cell `b` has a non-zero incidence number `[a : b]` with only finitely many
cells `a` of the next higher dimension.

See more: R. Geoghegan, Topological Methods in Group Theory, chapter 11 -/
def IsOfLocallyFiniteType : Prop :=
  ∀ (n : ℕ) (b : K.Cell n), {a : K.Cell (n + 1) | K.incidence n a b ≠ 0}.Finite

variable {K}

/-- The **boundary map on infinite chains** of a complex of locally finite type. An infinite
`n`-chain is an arbitrary function on the cells of dimension `n`, its coefficients. The coefficient
of the cell `b` in the boundary of `f` is the sum of `f a * [a : b]` over the finitely many cells
`a` that are incident with `b`.

See more: R. Geoghegan, Topological Methods in Group Theory, chapter 11 -/
noncomputable def infiniteBoundary (h : K.IsOfLocallyFiniteType) (n : ℕ) :
    (K.Cell (n + 1) → R) →ₗ[R] (K.Cell n → R) where
  toFun f b := ∑ a ∈ (h n b).toFinset, f a * K.incidence n a b
  map_add' f g := by ext b; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r f := by ext b; simp [mul_assoc, Finset.mul_sum]

end Published2.LefschetzComplex
