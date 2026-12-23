import Canon.Lemmas.Links3.ModularData.GaloisAction
import Mathlib.Algebra.Group.End

/-!
# Galois symmetry of modular data

A field automorphism `σ` of `ℂ` sends the characters of the fusion ring of modular data to
characters, and so it permutes the labels. On the `S`-matrix it acts by this permutation, up to
signs.

## Main definitions

* `Published3.ModularData.galoisPermutation`: the permutation of the labels given by a field
  automorphism of `ℂ`, as a homomorphism of groups.
* `Published3.ModularData.galoisSign`: the signs in the action on the `S`-matrix.
* `Published3.ModularData.HasGaloisSymmetry`: the squares of the automorphisms permute the twists,
  divided by a cube root of the normalised Gauss sum, in the same way.
-/

namespace Published3.ModularData

variable {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L}

/-- The label `b` whose character `i ↦ S̃_{ib} / S̃_{0b}` of the fusion ring is the image under the
automorphism `σ` of the character of the label `a`. -/
noncomputable def galoisLabel (F : ModularFusionRule Λ) (σ : RingAut ℂ) (a : L) : L :=
  (existsUnique_map_fusionCharacter F σ a).choose

theorem map_fusionCharacter (F : ModularFusionRule Λ) (σ : RingAut ℂ) (a i : L) :
    σ (fusionCharacter F a i) = fusionCharacter F (galoisLabel F σ a) i :=
  (existsUnique_map_fusionCharacter F σ a).choose_spec.1 i

/-- The **Galois permutation** `σ̂` of the labels given by a field automorphism `σ` of `ℂ`. It is
determined by `σ (S̃_{ij} / S̃_{0j}) = S̃_{i,σ̂(j)} / S̃_{0,σ̂(j)}` for all labels `i` and `j`. The
map that sends `σ` to `σ̂` is a homomorphism of groups.

See more: nrwz-higher-central-charges p.14
See more: rowell-stong-wang-classification-mtc p.9
See more: egno-tensor-categories p.245 -/
noncomputable def galoisPermutation (F : ModularFusionRule Λ) : RingAut ℂ →* Equiv.Perm L :=
  MonoidHom.toHomPerm
    { toFun := galoisLabel F
      map_one' := funext fun a => fusionCharacter_injective F
        (funext fun i => (map_fusionCharacter F 1 a i).symm)
      map_mul' := fun σ τ => funext fun a => fusionCharacter_injective F (funext fun i => by
        rw [← map_fusionCharacter, RingAut.mul_apply, map_fusionCharacter, map_fusionCharacter]
        rfl) }

/-- The **Galois sign** `ε_σ(i)` of a label `i` and a field automorphism `σ` of `ℂ`: the sign with
`σ (S_{ij}) = ε_σ(i) S_{σ̂(i),j}` for all labels `j`, where `S` is the normalised `S`-matrix and
`σ̂` the Galois permutation.

See more: nrwz-higher-central-charges p.14
See more: egno-tensor-categories p.246 -/
noncomputable def galoisSign (M : ModularSymbol Λ) (σ : RingAut ℂ) (i : L) : ℤˣ :=
  (existsUnique_map_S M σ (map_fusionCharacter M.toModularFusionRule σ i)).choose

/-- Modular data `(N; S, T)` have **Galois symmetry**, with respect to the number `γ`, when

* the twists `θᵢ` are roots of unity;
* `γ` is a cube root of the normalised Gauss sum `s₀₀ ∑ dᵢ² θᵢ`, so that `S` and `γ⁻¹ T` give a
  representation of the modular group and not only a projective one;
* for every field automorphism `σ` of `ℂ` its square permutes the entries of `γ⁻¹ T` by the Galois
  permutation, `σ² (θᵢ / γ) = θ_{σ̂(i)} / γ`.

The data of a modular category have this symmetry for every such cube root `γ`.

Convention: the properties, a theorem for the data of a modular category, are conditions on a modular symbol here.

See more: standard notion (Dong, Lin and Ng, Congruence property in conformal field theory, Theorem II) -/
structure HasGaloisSymmetry (M : ModularSymbol Λ) (γ : ℂ) : Prop where
  isOfFinOrder_twist (i : L) : IsOfFinOrder (M.twist i)
  pow_three : γ ^ 3 = M.S Λ.unit Λ.unit * ∑ i, M.quantumDim i ^ 2 * M.twist i
  map_map_twist_div (σ : RingAut ℂ) (i : L) :
    σ (σ (M.twist i / γ)) = M.twist (galoisPermutation M.toModularFusionRule σ i) / γ

end Published3.ModularData
