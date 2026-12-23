/-
Horizontal chord diagrams evaluated on a Lie algebra with an invariant tensor.
-/
import Canon.Lemmas.DrinfeldCategory.AssociatorKZ

/-!
# Values of horizontal chord diagrams on a Lie algebra

Let `g` be a Lie algebra and `t` a symmetric invariant tensor in `g ⊗ g`.  The elements `t_ij` of
the `n`-th tensor power of `U(g)`, the tensor `t` placed in the factors `i` and `j`, satisfy the
relations of the horizontal chords on `n` strands.  So every horizontal chord diagram has a value
in `U(g)^{⊗ n}`, and a formal series of diagrams has a value in `U(g)^{⊗ n}[[ħ]]`.

## Main definitions

* `Published2.InvariantTensor.chordValue`: the value of horizontal chord diagrams.
* `Published2.InvariantTensor.chordSeriesValue`: the value of formal series of such diagrams.
-/

open scoped TensorProduct

namespace Published2.InvariantTensor

open ChordDiagram UniversalEnvelopingAlgebra LieAlgebra.KZSeries

noncomputable section

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {t : g ⊗[k] g}

/-- The value of horizontal chord diagrams on `n` strands in the `n`-th tensor power of `U(g)`,
for a Lie algebra `g` with a symmetric invariant tensor `t`: the homomorphism of algebras that
puts the tensor `t` in the place of every chord.  The chord `u_ij` has the value `t_ij`, which is
`t` placed in the factors `i` and `j`, and the value of a diagram is the product of the values of
its chords from top to bottom. Etingof and Kazhdan use the composite of this homomorphism, for three
strands, with the action of `U(g)^{⊗ 3}` on a tensor product of three modules.

See more: le-murakami-universal-vk p.21
See more: etingof-kazhdan-quantization-lie-bialgebras p.6
See more: etingof-kazhdan-quantization-lie-bialgebras p.5
Convention: only horizontal diagrams, without the power of `ħ` that counts the chords; the source takes for `t` the sum `∑ gᵢ ⊗ gᵢ` over an orthonormal basis for the Killing form, here `t` is any symmetric invariant tensor and `g` a Lie algebra over any commutative ring. -/
def chordValue (ht : LieAlgebra.IsSymmInvariantTensor k t) (n : ℕ) :
    HorizontalAlgebra k n →ₐ[k] ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  HorizontalAlgebra.liftFamily (fun i j => legPair k g n i j t)
    (fun i j => legPair_symm k g ht.1 i j)
    (fun _ _ _ hij hil hjl => (commute_legPair_add k g ht.2 hij hil hjl t).eq)
    (fun _ _ _ _ _ _ hil him hjl hjm => (commute_legPair_legPair k g hil him hjl hjm t t).eq)

/-- The value of a formal series of horizontal chord diagrams on `n` strands in the power series
`U(g)^{⊗ n}[[ħ]]`, for a Lie algebra `g` with a symmetric invariant tensor: the coefficient of
`ħ ^ d` is the value of the part of the series with `d` chords.  A diagram with `d` chords has
the value `ħ ^ d` times its value in `U(g)^{⊗ n}`.

See more: le-murakami-universal-vk p.21
See more: etingof-kazhdan-quantization-lie-bialgebras p.6
See more: etingof-kazhdan-quantization-lie-bialgebras p.5
Convention: only series of horizontal diagrams; the source takes for `t` the sum `∑ gᵢ ⊗ gᵢ` over an orthonormal basis for the Killing form, here `t` is any symmetric invariant tensor and `g` a Lie algebra over any commutative ring. -/
def chordSeriesValue (ht : LieAlgebra.IsSymmInvariantTensor k t) (n : ℕ) :
    GradedCompletion (HorizontalAlgebra.gradedPart k n) →ₐ[k]
      PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :=
  (PowerSeries.mapAlgHom (chordValue ht n)).comp
    (GradedCompletion (HorizontalAlgebra.gradedPart k n)).val

end

end Published2.InvariantTensor
