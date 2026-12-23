/-
Cabled braids in the path model of the Jones representation.
-/
import Canon.KnotsQuivers.CabledWord
import Canon.Published.JonesRep.Sectors

/-!
# Cabled braids in the path model

Replacing the strands of a braid by parallel strands gives a braid that acts on the path model of
particles of spin `1/2`. The vectors on which every cable of parallel strands is in its symmetric
state form a subspace. It is the space of particles of spin `c/2`, for the cables of `c` strands.

## Main definitions

* `Published3.PathModel.cableUnitary r ℓ c w`: the unitary matrix of the cabling `c` of a braid
  word.
* `Published3.PathModel.cableSpace r ℓ c`: the vectors that are symmetric in each cable.
-/

noncomputable section

namespace Published3

namespace PathModel

variable {n : ℕ}

/-- The unitary matrix of the Jones representation at the **cabling** `(c₁, …, cₙ)` of a braid: the
matrix by which the braid acts in the path model on `c₁ + ⋯ + cₙ` strands, on the walks from `1` to
`ℓ`, after each of its strands has been replaced by parallel strands, `cᵢ` for the strand that
starts at the point `i`.

See more: freedman-walker-wang p.15
Convention: the braid is given by a word, on which the matrix does not depend. -/
def cableUnitary (r ℓ : ℕ) (c : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix.unitaryGroup (JonesRep.Path r (∑ k, c k) ℓ) ℂ :=
  Published.JonesRep.sector r (∑ k, c k) ℓ
    (Braid.BraidGroup.mk _ (FreeGroup.mk (KnotsQuivers.labelledCableWord c w)))

/-- The vectors of the path model on `c₁ + ⋯ + cₙ` strands, on the walks from `1` to `ℓ`, on which
each of the `n` cables of `cᵢ` neighbouring strands is in its symmetric state: every Temperley–Lieb
generator of two neighbouring strands of one cable kills them. This is the image of the projector
that is the Jones–Wenzl idempotent on every cable, and the state space `V_{c₁,…,cₙ,ℓ-1}` of `n`
particles of spin `cᵢ/2` with total charge of spin `(ℓ - 1)/2`.

See more: freedman-walker-wang p.15
Convention: the space `V_{c₁,…,cₙ,ℓ-1}` as a summand of the path model on the cabling; generators are counted from `0`, so that the generator `i` joins two strands of one cable if and only if the strand `i + 1` is not the first one of a cable. -/
def cableSpace (r ℓ : ℕ) (c : Fin n → ℕ) : Submodule ℂ (JonesRep.Path r (∑ k, c k) ℓ → ℂ) :=
  ⨅ i : {i : Fin ((∑ k, c k) - 1) // ∀ j, ∑ k ∈ Finset.Iio j, c k ≠ i + 1},
    LinearMap.ker (Matrix.toLin' ((JonesRep.tl r (∑ k, c k) ℓ i).map Complex.ofReal))

end PathModel

end Published3
