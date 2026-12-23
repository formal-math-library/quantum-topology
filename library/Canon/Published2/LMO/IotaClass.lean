import Canon.LMO.Invariant

/-!
# The class of a formal series of chord diagrams under `ι_n`

The map `ι_n` of Le, Murakami and Ohtsuki sends a chord diagram with `d` chords on `k` circles to
trivalent graphs of degree `d - nk`, and to zero when `d < nk`. So only finitely many terms of a
formal series `z` of chord diagrams contribute to the part of `ι_n(z)` of degree at most `n`, and
`ι_n(z)` has a class in the algebra `A(∅)/D_{>n}` of trivalent graphs modulo those of degree
greater than `n`. From these classes the invariants `Ω_n` of 3-manifolds are formed.

## Main definitions

* `Published2.LMO.iotaClass R n k`: the linear map `z ↦ [ι_n(z)]`.
-/

noncomputable section

namespace Published2.LMO

/-- The linear map `z ↦ [ι_n(z)]` of Le, Murakami and Ohtsuki, from the formal series of chord
diagrams on `k` oriented circles to the algebra `A(∅)/D_{>n}` of trivalent graphs modulo the graphs
of degree greater than `n`, that is, with more than `2n` trivalent vertices: the map `ι_n` followed
by the projection. It is computed from the terms of `z` with at most `n(k + 1)` chords, as `ι_n`
sends a diagram with `d` chords to graphs of degree `d - nk`.

See more: le-murakami-ohtsuki p.26 ; le-murakami-ohtsuki p.27
Convention: `A(∅)/D_{>n}` stands for its quotient by the relations `O_n` and `P_{n+1}`, with which the source identifies it, so a dashed circle without vertices counts `-2n`; coefficients in any commutative algebra over the rationals; `n = 0`, outside the source, is allowed. -/
def iotaClass (R : Type*) [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    ChordDiagram.Space.Completed R k →ₗ[R] Jacobi.Space.Truncated R n where
  toFun z := _root_.LMO.omega.iotaClass R n z
  map_add' z z' := by
    simp only [_root_.LMO.omega.iotaClass, ← map_add, ← Finset.sum_add_distrib]
    rfl
  map_smul' r z := by
    simp only [_root_.LMO.omega.iotaClass, RingHom.id_apply, ← map_smul, Finset.smul_sum]
    rfl

end Published2.LMO

end
