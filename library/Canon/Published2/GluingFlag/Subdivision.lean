/-
The barycentric subdivision of a gluing of tetrahedra.
-/
import Canon.Lemmas.Links2.GluingFlag.Simplices
import Canon.Topology.Triangulation.Ideal

/-!
# Barycentric subdivision of a gluing of tetrahedra

The tetrahedra of the barycentric subdivision of a gluing of tetrahedra are the flags of the gluing,
and two of them share a triangle when an involution joins the flags.

## Main definitions

* `Published2.GluingFlag.barycentricSubdivision`: the barycentric subdivision of a gluing.
* `Published2.GluingFlag.truncatedSubdivision`: the same for a gluing with ideal vertices.
-/

namespace Published2.GluingFlag

universe u

/-- The barycentric subdivision of a gluing of tetrahedra.  Its tetrahedra are the flags, and the
vertex `j` of a flag is the barycentre of the simplex of dimension `j` of the flag.  The triangle
opposite that vertex is shared with the flag that differs in the simplex of dimension `j`.

See more: rst-traversing-three-manifold p.14 -/
def barycentricSubdivision {τ : Type u} (g : TetrahedralGluing τ) :
    TetrahedralGluing (Flag τ) where
  partner f := (adjacent g f.2 f.1, f.2)
  vertexMap _ := 1
  partner_partner f := Prod.ext ((adjacent g f.2).symm_apply_apply f.1) rfl
  partner_ne f h := adjacent_ne f.2 f.1 (congrArg Prod.fst h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

/-- The barycentric subdivision of a gluing of tetrahedra with ideal vertices, which are cut off.
The ideal vertices stay ideal, and no other vertex of the subdivision is ideal.

See more: rst-traversing-three-manifold p.14 -/
def truncatedSubdivision (G : TruncatedTetrahedralGluing) : TruncatedTetrahedralGluing where
  ι := Flag G.ι
  finite := have := G.finite; inferInstance
  toTetrahedralGluing := barycentricSubdivision G.toTetrahedralGluing
  truncated F k := k = 0 ∧ G.truncated F.1 (F.2 0)
  truncated_glue := by
    rintro ⟨F, j⟩ k hk
    refine and_congr_right fun h => ?_
    subst h
    by_cases h3 : j = 3
    · subst h3
      exact G.truncated_glue (F.1, F.2 3) (F.2 0) (F.2.injective.ne (by decide))
    · have h0 : Equiv.swap j (j + 1) 0 = 0 := by
        have : ∀ j : Fin 4, j ≠ 3 → 0 ≠ j → Equiv.swap j (j + 1) 0 = 0 := by decide
        exact this j h3 hk
      change _ ↔ G.truncated (adjacent _ j F).1 ((adjacent _ j F).2 0)
      rw [adjacent_of_ne h3, Equiv.Perm.mul_apply, h0]

end Published2.GluingFlag
