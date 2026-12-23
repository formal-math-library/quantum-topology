/-
The projection of Fadell and Neuwirth, its fibres, and the permutations of a configuration.
-/
import Canon.Lemmas.Topology.UnorderedConfiguration
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Maps between ordered configuration spaces

`TopCat.configurationSpace (Fin n) M` is the space of `n`-tuples of distinct points of `M`.

## Main definitions

* `Published3.ConfigurationSpace.forgetLast M n`: the projection of Fadell and Neuwirth, which
  forgets the last of `n + 1` points.
* `Published3.ConfigurationSpace.fibreInclusion x`: the fibre over the configuration `x`, where the
  last point moves in the complement of the points of `x`.
* `Published3.ConfigurationSpace.permAction I M`: the permutations of the labels, acting on the
  configurations of points labelled by `I`.
-/

open Function

namespace Published3.ConfigurationSpace

/-- The **projection of Fadell and Neuwirth** from the ordered configurations of `n + 1` points of
`M` to those of `n` points: it forgets the last point, `(z₁, …, z_{n+1}) ↦ (z₁, …, z_n)`.

See more: paris-braid-groups-artin p.8
Convention: any topological space `M` and any `n`, the source's case being the complex plane. -/
def forgetLast (M : Type*) [TopologicalSpace M] (n : ℕ) :
    C(TopCat.configurationSpace (Fin (n + 1)) M, TopCat.configurationSpace (Fin n) M) where
  toFun w := ⟨w.1 ∘ Fin.castSucc, w.2.comp (Fin.castSucc_injective n)⟩
  continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun k =>
    UnorderedConfigurationSpace.continuous_entry (Fin.castSucc k)

/-- The **inclusion of the fibre** of the projection of Fadell and Neuwirth over a configuration
`x = (x₁, …, x_n)`: the space `M ∖ {x₁, …, x_n}` is mapped to the configurations of `n + 1` points
by `w ↦ (x₁, …, x_n, w)`. For `x = (1, …, n)` in the complex plane it is the inclusion of the plane
with `n` punctures.

See more: paris-braid-groups-artin p.8
Convention: the source takes the complex plane and `x = (1, …, n)`; here `x` is any configuration in any space. -/
def fibreInclusion {M : Type*} [TopologicalSpace M] {n : ℕ}
    (x : TopCat.configurationSpace (Fin n) M) :
    C({w : M // ∀ k, x.1 k ≠ w}, TopCat.configurationSpace (Fin (n + 1)) M) where
  toFun w := ⟨Fin.snoc x.1 w.1, Fin.snoc_injective_iff.2 ⟨x.2, fun ⟨k, hk⟩ => w.2 k hk⟩⟩
  continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun k => by
    induction k using Fin.lastCases with
    | last => simpa using continuous_subtype_val
    | cast k => simpa using continuous_const

/-- The **action of the permutations** of the labels `I` on the ordered configurations of points of
`M` labelled by `I`, by homeomorphisms: the permutation `χ` sends the configuration `z` to the one
whose point with the label `k` is the point of `z` with the label `χ⁻¹ k`, that is,
`χ (z₁, …, z_n) = (z_{χ⁻¹(1)}, …, z_{χ⁻¹(n)})`.

See more: paris-braid-groups-artin p.12; paris-braid-groups-artin p.6
Convention: the product of two permutations and of two homeomorphisms is their composite, the right factor first; any set of labels and any topological space. -/
def permAction (I M : Type*) [TopologicalSpace M] :
    Equiv.Perm I →* (TopCat.configurationSpace I M ≃ₜ TopCat.configurationSpace I M) where
  toFun χ :=
    { toFun := UnorderedConfigurationSpace.permute χ⁻¹
      invFun := UnorderedConfigurationSpace.permute χ
      left_inv := fun z => Subtype.ext (funext fun k => congrArg z.1 (χ.symm_apply_apply k))
      right_inv := fun z => Subtype.ext (funext fun k => congrArg z.1 (χ.apply_symm_apply k))
      continuous_toFun := UnorderedConfigurationSpace.continuous_permute χ⁻¹
      continuous_invFun := UnorderedConfigurationSpace.continuous_permute χ }
  map_one' := rfl
  map_mul' _ _ := rfl

end Published3.ConfigurationSpace
