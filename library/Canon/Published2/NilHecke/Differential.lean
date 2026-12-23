import Canon.Lemmas.Links2.NilHecke.LeibnizRelations

/-!
# The differentials of the nilHecke algebra

For every scalar `a` the nilHecke algebra on `n` strands has a derivation that squares the dots
and sends the crossing `δ_j` to `a - (a + 1) x_j δ_j + (a - 1) x_{j+1} δ_j`.

## Main definitions

* `Published2.NilHecke.differential a`: this derivation.
-/

noncomputable section

open NilHecke DualNumber

namespace Published2.NilHecke

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The values of the derivation `∂_a` on the dots and the crossings. -/
def differentialValue (a : k) : Fin n ⊕ Fin (n - 1) → StrandAlgebra k n
  | .inl i => dot k i ^ 2
  | .inr j => algebraMap k _ a - (a + 1) • (dot k (leftStrand j) * crossing k j) +
      (a - 1) • (dot k (rightStrand j) * crossing k j)

/-- The homomorphism of algebras `z ↦ z + ∂_a z ε` from the nilHecke algebra to the dual numbers
over it. -/
def differentialHom (a : k) : StrandAlgebra k n →ₐ[k] (StrandAlgebra k n)[ε] :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g =>
    .inl (Sum.elim (dot k) (crossing k) g) + .inr (differentialValue a g),
    fun _ _ => Leibniz.lift_eq_lift_of_rel a (fun _ => rfl) fun _ => rfl⟩

/-- The derivation `∂_a` of the nilHecke algebra on `n` strands: it satisfies the Leibniz rule,
squares the dots, `∂_a x_i = x_i²`, and takes the crossing `δ_j` to
`a - (a + 1) x_j δ_j + (a - 1) x_{j+1} δ_j`.  Over a ring of characteristic `p` and for a residue
`a` modulo `p` its `p`-th iterate is zero.

See more: khovanov-qi-approach-categorification-some p.4
Convention: strands are numbered from `0`; the ring of coefficients and the scalar `a` are arbitrary, the source's case being a field of characteristic `p` and `a` in its prime field. -/
def differential (a : k) : StrandAlgebra k n →ₗ[k] StrandAlgebra k n where
  toFun z := (differentialHom a z).snd
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

end Published2.NilHecke
