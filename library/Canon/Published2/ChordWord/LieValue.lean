/-
The values of chord diagrams on lines for a Lie algebra with a tensor.
-/
import Canon.Lie.LegPair
import Canon.Published2.ChordWord

/-!
# Values of chord diagrams on lines in a Lie algebra

Let `t` be a tensor in `g ⊗ g` for a Lie algebra `g`. A chord diagram on `n` lines has a value in
`U(g)^{⊗ n}`: every chord gets a copy of `t`, one factor at each of its two ends, and the factors
are multiplied along each line.

## Main definition

* `Published2.ChordWord.lieValue t w`: the value of the chord diagram with the words `w`.
-/

open scoped TensorProduct

noncomputable section

namespace Published2.ChordWord

open UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {n m : ℕ}

/-- The ends of the chords in the order in which they are met along the lines `0`, `1`, …, each with
its line and its chord. -/
def ends (w : ChordWord (Fin n) (Fin 0) (Fin m)) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun l => (w.word (.inl l)).map (Prod.mk l)

variable (k) in
/-- The tensor `t` at the two ends of the chord `a`, in the tensor power of `U(g)` with one factor
for every end of a chord. The sum has one term, for the two ends `p < q` of `a`. -/
def atChord (t : g ⊗[k] g) (w : ChordWord (Fin n) (Fin 0) (Fin m)) (a : Fin m) :
    ⨂[k] _ : Fin w.ends.length, UniversalEnvelopingAlgebra k g :=
  ∑ p : Fin w.ends.length, ∑ q : Fin w.ends.length,
    if p < q ∧ w.ends[p].2 = a ∧ w.ends[q].2 = a then legPair k g _ p q t else 0

variable (k g) in
/-- The multiplication of the factors of a tensor power along lines: the factor `p` lies on the line
`l p`, and the factors of a line are multiplied in their order. -/
def mulAlong {N : ℕ} (l : Fin N → Fin n) :
    (⨂[k] _ : Fin N, UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k N
    (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g)).compLinearMap fun p =>
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g)
        (l p)).toLinearMap)

/-- The **value of a chord diagram** on `n` lines in the tensor power `U(g)^{⊗ n}`, for a Lie
algebra `g` and a tensor `t` in `g ⊗ g`. Every chord gets a copy of `t`, with the first factor at
the end that is met first and the second factor at the other end; then the elements of `g` at the
ends on each line are multiplied in the order of the ends along this line.

See more: le-murakami-universal-vk p.21
See more: cdm-vassiliev-book p.170
Convention: the lines are passed one after the other; `t` is any tensor, the sum of the `gᵢ ⊗ gᵢ` for an orthonormal basis in the first source, and of the `eᵢ ⊗ eᵢ*` in the second one, which has a single line; the power of `h` that counts the chords is left out. -/
def lieValue (t : g ⊗[k] g) (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    ⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g :=
  mulAlong k g (fun p => w.ends[p].1) (List.ofFn fun a => w.atChord k t a).prod

end Published2.ChordWord

end
