/-
The product of amplified endomorphisms of an algebra.
-/
import Canon.Published2.Sector.Basic

/-!
# The product of amplified endomorphisms

Endomorphisms of an algebra `A` are multiplied by composition. The same holds for amplified
endomorphisms: the product of `ρ` and `σ` is `ρ` followed by `σ`, applied to each entry of the
matrix `ρ(a)`.

## Main definitions

* `Published2.AmplifiedEnd.comp ρ σ`: the product, `ρ` followed by `σ`.
* `Published2.AmplifiedEnd.id k A`: the identity.
-/

universe w u

namespace Published2.AmplifiedEnd

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The **product** of two amplified endomorphisms `ρ` and `σ` of `A`: the composite `σ ∘ ρ`, in
which `σ` is applied to each entry of the matrix `ρ(a)`. Its indices are the pairs of an index of
`ρ` and an index of `σ`, and its entry at `(i, m)` and `(j, n)` is the entry at `m` and `n` of
`σ(ρ(a)ᵢⱼ)`.

See more: standard textbooks
Convention: the first factor is applied first, so that the bimodule of the product is the tensor product of the bimodules in the same order. -/
def comp (ρ σ : AmplifiedEnd k A) : AmplifiedEnd k A where
  index := ρ.index × σ.index
  toHom :=
    { toFun := fun a => Matrix.of fun p q => σ (ρ a p.1 q.1) p.2 q.2
      map_smul' := fun c a => by
        ext p q
        simp only [map_smul, Matrix.of_apply, Matrix.smul_apply, MonoidHom.id_apply]
      map_zero' := by
        ext p q
        simp only [map_zero, Matrix.of_apply, Matrix.zero_apply]
      map_add' := fun a b => by
        ext p q
        simp only [map_add, Matrix.of_apply, Matrix.add_apply]
      map_mul' := fun a b => by
        ext p q
        simp only [map_mul, Matrix.of_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply,
          Fintype.sum_prod_type] }

variable (k A) in
/-- The **identity** of `A` as an amplified endomorphism: one index, and the matrix with the one
entry `a` for each `a` in `A`.

See more: standard textbooks -/
protected def id : AmplifiedEnd k A where
  index := Unit
  toHom :=
    { toFun := fun a => Matrix.of fun _ _ => a
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun a b => by
        ext
        simp only [Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton] }

end Published2.AmplifiedEnd
