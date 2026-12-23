import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Homology

/-!
# Maps at one pair of rows

A Koszul factorization whose first `2 N` rows come in pairs is acted on by pairs of matrices at
one of the pairs, tensored with the identity at all other rows. This is the form of the maps
`χ₀`, `χ₁` at a crossing of a marked diagram.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.PairMap

variable {N K : ℕ}

/-- The `t`-th row of the pair `c`. -/
def row (c : Fin N) (t : Fin 2) : Fin (N * 2 + K) :=
  Fin.castAdd K (finProdFinEquiv (c, t))

/-- The rows of the pair `c` in a set of rows. -/
def localSet (c : Fin N) (S : Finset (Fin (N * 2 + K))) : Finset (Fin 2) :=
  Finset.univ.filter fun t => row c t ∈ S

/-- The set of rows `S` with its rows in the pair `c` replaced by `T`. -/
def replaceSet (c : Fin N) (S : Finset (Fin (N * 2 + K))) (T : Finset (Fin 2)) :
    Finset (Fin (N * 2 + K)) :=
  (S \ Finset.univ.image (row c)) ∪ T.image (row c)

variable {R : Type*} [CommRing R]

/-- The tensor product of the map with matrices `U` at the pair `c` and the identity at all other
rows. -/
def map (c : Fin N) (U : Fin 2 → Matrix (Fin 2) (Fin 2) R) :
    (Finset (Fin (N * 2 + K)) → R) →ₗ[R] (Finset (Fin (N * 2 + K)) → R) where
  toFun f S := ∑ T, localEntry U (localSet c S) T * f (replaceSet c S T)
  map_add' f g := by
    funext S
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by ring

end Canon.LinkHomology.KhovanovRozansky.PairMap
