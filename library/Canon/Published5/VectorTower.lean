/-
Quantum Schur–Weyl duality for the vector comodule of quantum `SL_n`, as a Hecke tower.
-/
import Canon.Lemmas.Published5.HeckeTower
import Canon.Lemmas.Published5.VectorPowers

/-!
# Quantum Schur–Weyl duality

Let `V` be the vector comodule of the quantized coordinate ring `O_q(SL_n)` over a field, and let
`q²` be generic. The Hecke algebras `H_m(q²)` act on the tensor powers `V^{⊗m}` through Jimbo's
R-matrix. Quantum Schur–Weyl duality says that they give all maps of comodules from `V^{⊗m}` to
itself, and that the simple factors of `H_m(q²)` that act by zero are those of the Young diagrams
with more than `n` rows.

## Main definition

* `Published5.OqSL.vectorTower n hq`: the actions of the Hecke algebras on the tensor powers of `V`,
  as a Hecke tower.
-/

universe u

namespace Published5

open QuantumGroup QuantumGroup.OqSL HeckeAlgebraB.Seminormal

namespace OqSL

variable {k : Type u} [Field k] {q : kˣ}

/-- The **Hecke tower of the vector comodule** `V` of `O_q(SL_n)`, which is quantum Schur–Weyl
duality: the generator `T_i` of the Hecke algebra `H_m(q²)` acts on the tensor power `V^{⊗m}` by the
multiple `q • Ř` of Jimbo's R-matrix on two neighbouring factors, every endomorphism of the comodule
`V^{⊗m}` comes from the Hecke algebra, and an element acts by zero exactly when it acts by zero in
the seminormal representations of the Young diagrams with at most `n` rows.

See more: jordans-sl-n-type p.19
See more: crampe-d-andecy-fused-braids-centralisers p.28
See more: crampe-d-andecy-fused-braids-centralisers p.32
Convention: the example of the first cited page: comodules of `O_q(SL_n)`, over any field, meet its requirements (i)–(iii), and image and kernel of the action are fields of `HeckeTower`; no quantum integer vanishes at `q²`; the other pages have modules of `U_q(gl_n)` instead, whose restrictions to `U_q(sl_n)` have the same endomorphisms; the generators are normalised as in `Published5.OqSL.heckeAction`. -/
noncomputable def vectorTower (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) :
    KazhdanWenzl.HeckeTower hq n (vectorComodule q n) :=
  .ofHom (heckeOperator q n) (heckeAction q n) (heckeAction_T q n) (heckeAction_surjective hq)
    (heckeAction_eq_zero_iff hq)

/-- The automorphism of the square of the vector comodule in its Hecke tower. -/
theorem vectorTower_op (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) :
    (vectorTower n hq).op = heckeOperator q n :=
  KazhdanWenzl.HeckeTower.op_ofHom _ _ _

/-- The action of the Hecke algebras in the Hecke tower of the vector comodule. -/
theorem vectorTower_hom (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) :
    (vectorTower n hq).hom = heckeAction q n :=
  KazhdanWenzl.HeckeTower.hom_ofHom _ _ _

end OqSL

end Published5
