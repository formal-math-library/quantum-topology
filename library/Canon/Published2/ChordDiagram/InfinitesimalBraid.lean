import Canon.ChordDiagram.Horizontal

/-!
# The infinitesimal pure braid relations

The Knizhnik–Zamolodchikov connection with coefficients `t_ij` in an algebra is flat when these
satisfy the infinitesimal pure braid relations. The relations are stated here for a family of
elements of any semiring and for the words in formal chords.

## Main definitions

* `Published2.IsInfinitesimalBraidFamily t`: the family `t` satisfies the relations.
* `Published2.infinitesimalBraidRel k n`: the relations between words in the chords on `n` strands.
-/

namespace Published2

/-- `IsInfinitesimalBraidFamily t` says that a family of elements of a semiring, with one element
`t i j` for every two strands, satisfies the **infinitesimal pure braid relations**: for distinct
strands `t i j = t j i`, `t i j` commutes with `t i k + t j k`, and `t i j` commutes with `t k l`.

See more: cdm-vassiliev-book p.279
Convention: the strands form any type; the elements `t i i` play no role. -/
structure IsInfinitesimalBraidFamily {ι A : Type*} [Semiring A] (t : ι → ι → A) : Prop where
  /-- The element of two strands does not depend on their order. -/
  symm {i j : ι} (hij : i ≠ j) : t i j = t j i
  /-- The four-term relation of three strands. -/
  commute_add {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (t i j) (t i k + t j k)
  /-- The elements of two separate pairs of strands commute. -/
  commute {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) : Commute (t i j) (t k l)

/-- The infinitesimal pure braid relations between polynomials in the chords `u_ij = u_ji` on `n`
strands, as a relation on the free algebra: `u_ij (u_ik + u_jk)` is related to `(u_ik + u_jk) u_ij`
for three distinct strands and `u_ij u_kl` to `u_kl u_ij` for four. They present the algebra of
horizontal chord diagrams.

See more: cdm-vassiliev-book p.161 -/
def infinitesimalBraidRel (k : Type*) [CommRing k] (n : ℕ) :
    FreeAlgebra k (ChordDiagram.Chord n) → FreeAlgebra k (ChordDiagram.Chord n) → Prop :=
  ChordDiagram.HorizontalAlgebra.Rel k n

end Published2
