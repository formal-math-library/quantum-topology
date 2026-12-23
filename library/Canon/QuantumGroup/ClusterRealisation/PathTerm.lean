/-
The terms of the sums along the paths of the quiver of the punctured disc.
-/
import Canon.QuantumGroup.ClusterRealisation

/-!
# The terms of the path sums

The images of the generators `E`, `F` are sums, along the two systems of paths of the
`D_n`-quiver, of the terms that the source writes `w_i^r` and `m_i^r`.

## Main definition

* `QuantumGroup.ClusterRealisation.pathMonomial`: such a term, with the constant in front of it.
-/

namespace QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- The term with `j` vertices of the image of a generator along a path, with the constant `c` in
front: for `s = false` it is `c q^(i' + r) V_(i', -i') ⋯ V_(i', r)`, where `i' = i + 1` and
`j = r + i' + 1`, that is `c` times the Weyl ordered monomial of the first `j` vertices of the
`V`-path, and for `s = true` the same along the `Λ`-path.  The constant `c` is the `√(-1)` of the
source: where `c ^ 2 = -1` these are its terms `w_(i')^r` and `m_(i')^r`.  Rescaled generators, also
over a field without such a root, have the same terms with another constant.

See more: schrader-shapiro-cluster-realization-u p.14; schrader-shapiro-cluster-realization-u p.13
Convention: the page's terms have `c = √(-1)`; it is not required: other scalars are those of the embeddings rescaled by `E i ↦ a E i`, `F i ↦ a⁻¹ F i`, for fields without `√(-1)`; `j` outside `1, …, 2 i'` allowed (0: `c`; larger: whole path); `q = v ^ 2`, Weyl monomial: `q ^ (i' + r) V_(i', -i') ⋯ V_(i', r)`. -/
noncomputable def pathMonomial (c : k) (s : Bool) (i : Fin n) (j : ℕ) : DiscTorus k v n :=
  c • DiscTorus.monomial v
    (∑ l : Fin (2 * (i : ℕ) + 3) with l.val < j, Pi.single (pathVertex s i l) 1)

end QuantumGroup.ClusterRealisation
