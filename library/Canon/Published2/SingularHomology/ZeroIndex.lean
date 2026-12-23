/-
The intersection number of a singular chain with the set of zeros of a map.
-/
import Canon.Lemmas.Links2.SingularHomology.ZeroMultiplicity

/-!
# The intersection number of a chain with a set of zeros

Let `f` be a continuous map to `ℝⁿ`, defined on an open subset `U` of a space `X`, whose set `F` of
zeros is closed in `X`; for instance `F` is a closed submanifold of codimension `n` with trivial
normal bundle and `f` the normal coordinate. A singular `n`-chain of `X` whose boundary misses `F`
has an intersection number with `F`, the number of zeros of `f` on the chain, counted with signs
and multiplicities.

## Main definitions

* `Published2.SingularHomology.zeroIndex f`: the intersection number with the set of zeros of `f`.
-/

noncomputable section

namespace Published2.SingularHomology

variable {X : Type} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {n : ℕ}

/-- Let `f` be a continuous map to `ℝⁿ` on an open subset `U` of `X` whose set `F` of zeros is
closed in `X`. The **intersection number** with `F` of a singular `n`-chain `z` of `X` with integer
coefficients whose boundary misses `F`, also called the index of `f` on `z`: by excision `z` is
homologous, relative to `X ∖ F`, to a chain `w` of `U` whose boundary misses `F`, and the
intersection number is the local degree at `0` of the image of `w` under `f`. It is the same for all
such `w`, and it is additive in `z`. In other words it is the integer to which the composite
`H_n(X, X ∖ F) ≅ H_n(U, U ∖ F) → H_n(ℝⁿ, ℝⁿ ∖ 0) ≅ ℤ` sends the class of `z`.

See more: standard textbooks
Convention: the sign is that of the standard orientation of `ℝⁿ`, which orients the normal directions of `F` through `f`. -/
def zeroIndex (f : C(U, EuclideanSpace ℝ (Fin n))) (hf : IsClosed (zeros f)) :
    relativeCycles ℤ (zeros f)ᶜ n →+ ℤ :=
  AddMonoidHom.mk' (fun z => (existsUnique_localDegree_map f hf z).choose) fun z z' => by
    obtain ⟨w, hw, h⟩ := (existsUnique_localDegree_map f hf z).choose_spec.1
    obtain ⟨w', hw', h'⟩ := (existsUnique_localDegree_map f hf z').choose_spec.1
    refine (existsUnique_localDegree_map f hf (z + z')).unique
      (existsUnique_localDegree_map f hf (z + z')).choose_spec.1 ⟨w + w', ?_, ?_⟩
    · rw [map_add, Submodule.coe_add, Submodule.coe_add, add_sub_add_comm]
      exact Submodule.add_mem _ hw hw'
    · rw [map_add, map_add, h, h']

end Published2.SingularHomology

end
