import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Mutation

/-!
# The tropical exchange of a mutation

The piecewise linear map of points that a mutation at `i` induces. On either side of the wall where
the `i`-th component vanishes it is the linear map of exponents of the exchange relation of one of
the two seeds.

## Main definitions

* `Canon.QuantumSeed.tropicalExchange`;
* `Canon.QuantumSeed.IsTropicalStep`.
-/

namespace Canon.QuantumSeed

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- The point `x` of the seed `S` seen from the mutation at `i`. -/
def tropicalExchange (S : QuantumSeed v F ex) (i : ex) (x : ι → ℤ) : ι → ℤ := fun j =>
  if j = (i : ι) then -x i
  else x j + max (S.B j i) 0 * max (x i) 0 + max (-S.B j i) 0 * min (x i) 0

/-- One mutation of a seed with a point, the point moved by the tropical exchange. -/
def IsTropicalStep (p q : QuantumSeed v F ex × (ι → ℤ)) : Prop :=
  ∃ i, IsMutationAt i p.1 q.1 ∧ q.2 = p.1.tropicalExchange i p.2

variable (S : QuantumSeed v F ex) (i : ex)

lemma tropicalExchange_apply_self (x : ι → ℤ) : S.tropicalExchange i x i = -x i :=
  if_pos rfl

/-- Where the `i`-th component is not positive the tropical exchange is the exchange map. -/
lemma tropicalExchange_of_nonpos {x : ι → ℤ} (hx : x i ≤ 0) :
    S.tropicalExchange i x = S.exchangeMap i x := by
  ext j
  simp only [tropicalExchange, exchangeMap_def, exchangeNeg, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.neg_apply, smul_eq_mul, max_eq_right hx, min_eq_left hx]
  by_cases hj : j = i
  · subst hj; simp; ring
  · simp [hj]; ring

/-- Where the `i`-th component is not negative it is the exchange map of the mutated seed. -/
lemma tropicalExchange_of_nonneg {x : ι → ℤ} (hx : 0 ≤ x i) :
    S.tropicalExchange i x = (S.mutate i).exchangeMap i x := by
  ext j
  simp only [tropicalExchange, exchangeMap_def, exchangeNeg, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.neg_apply, smul_eq_mul, max_eq_left hx, min_eq_right hx, mutate,
    mutateExchangeMatrix_apply_col, neg_neg]
  by_cases hj : j = i
  · subst hj; simp; ring
  · simp [hj]; ring

end Canon.QuantumSeed
