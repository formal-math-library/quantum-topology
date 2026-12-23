/-
The blocks of the long relator of the group of a closed orbifold with cone points.
-/
import Canon.Published3.Seifert.Orbifold

/-!
# The blocks of the long relator

The long relator of the orbifold fundamental group of a closed surface with cone points is a product
of blocks, one for each cone point and one for each handle or crosscap of the surface.

## Main definitions

* `Published3.Seifert.relatorBlock`: the block of a cone point, of a handle or of a crosscap.
-/

namespace Published3.Seifert

open FreeGroup (of)

variable {g r : ℕ}

/-- The **blocks of the long relator** of the orbifold fundamental group of a closed surface of
genus `g` with `r` cone points. The block of the `i`-th cone point is the generator `a_i`, that of
the `j`-th handle of an orientable surface the commutator `u_j v_j u_j⁻¹ v_j⁻¹`, and that of the
`j`-th crosscap of a surface that is not orientable the square `v_j v_j`. The long relator is the
product of all blocks, the cone points coming first.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the commutator `[u, v]` is `u v u⁻¹ v⁻¹`; the source writes the relator as one product and does not name its factors. -/
def relatorBlock : (orientable : Bool) → Fin r ⊕ Fin g → FreeGroup (Generator g r orientable)
  | _, .inl i => of (.a i)
  | true, .inr j => of (.u j) * of (.v j) * (of (.u j))⁻¹ * (of (.v j))⁻¹
  | false, .inr j => of (.v j) * of (.v j)

end Published3.Seifert
