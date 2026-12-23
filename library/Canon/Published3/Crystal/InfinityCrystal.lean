/-
The crystal attached to a crystal basis of the negative part of a quantum group, and `B(∞)`.
-/
import Canon.Crystal.WeightLattice
import Canon.Lemmas.Crystal.Loop.NegativeBasis
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Links3.Crystal.NegativeBasis

/-!
# The crystal `B(∞)`

A crystal basis `(L, B)` of the negative part `f` of the quantum group of a Cartan datum makes the
set `B` a crystal: the operators `ẽ_i`, `f̃_i` are those of `L / q L`, the weight of a member is
that of the elements which represent it, and `ε_i(b)` counts how often `ẽ_i` can be applied to `b`.
For the crystal basis `(L(∞), B(∞))` this is the crystal `B(∞)`.

## Main definitions

* `Published3.BasisCrystal.epsilon`: the function `ε_i`.
* `Published3.BasisCrystal.crystal`: the crystal attached to a crystal basis.
* `Published3.BasisCrystal.infinity`: the crystal `B(∞)`.
-/

noncomputable section

namespace Published3.BasisCrystal

open QuantumGroup QuantumGroup.LusztigAlgebraB
open scoped Pointwise

variable {I P : Type*} [AddCommGroup P] {C : CartanDatum I}
  {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
  {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- The function `ε_i` of a crystal basis `(L, B)` of the negative part of the quantum group: for a
member `b` of `B`, the number `ε_i(b)` is the largest `k ≥ 0` with `ẽ_i ^ k b ≠ 0` in `L / q L`.

See more: kashiwara-saito-geometric-crystal p.7 -/
def epsilon (h : IsCrystalBasis C L B) (i : I) (b : B) : ℕ :=
  sSup {k : ℕ | (onClasses (kashiwaraE C i) (h.stable_e i) ^ k) b.1 ≠ 0}

/-- The weight of a member `b` of a crystal basis `(L, B)` of the negative part: it is
`-(ν_1 α_1 + ⋯ + ν_n α_n)` when `b` is the class of an element of `L` of degree `ν`, in which each
generator `θ_i` occurs `ν_i` times. -/
def weight (h : IsCrystalBasis C L B) (W : WeightLattice C P) (b : B) : P :=
  -(degree h b).sum fun i k => k • W.root i

/-- The crystal attached to a crystal basis `(L, B)` of the negative part of the quantum group, on
the set `B`: the weight of `b` is that of the elements of `L` which represent it, the operators
`ẽ_i` and `f̃_i` are those of `L / q L`, the number `ε_i(b)` is the largest `k ≥ 0` with
`ẽ_i ^ k b ≠ 0`, and `φ_i(b) = ε_i(b) + ⟨h_i, wt b⟩`.

See more: kashiwara-saito-geometric-crystal p.7 -/
def crystal (h : IsCrystalBasis C L B) (W : WeightLattice C P) :
    AbstractCrystal W.root W.coroot B :=
  ofOperators (fun i => (W.coroot_root i i).trans (C.cartan_diag i)) (weight h W) (epsilon h)
    (fun i b => within B (onClasses (kashiwaraE C i) (h.stable_e i) b.1))
    (fun i b => within B (onClasses (kashiwaraF C i) (h.stable_f i) b.1))
    (fun i b b' => by
      rw [within_eq_some_iff, within_eq_some_iff]
      exact onClasses_eq_iff h i b b')
    (fun i b b' hb => by
      rw [weight, weight, degree_onClasses h ((within_eq_some_iff B).mp hb),
        sum_add_single, neg_add, neg_add_cancel_right])
    (fun i b b' hb => by
      have hb' := (within_eq_some_iff B).mp hb
      have h0 : onClasses (kashiwaraE C i) (h.stable_e i) b.1 ≠ 0 :=
        fun h0 => h.zero_notMem (h0 ▸ hb' ▸ b'.2)
      rw [epsilon, sSup_pow_apply_ne_zero _ h0 (exists_pow_onClasses_eq_zero h i b), hb']
      rfl)

/-- The crystal `B(∞)` of the negative part of the quantum group: the crystal attached to the
crystal basis `(L(∞), B(∞))`.

See more: kashiwara-saito-geometric-crystal p.7 -/
def infinity (W : WeightLattice C P) :
    AbstractCrystal W.root W.coroot (LusztigAlgebraB.crystal C) :=
  crystal (IntegrableModule.RootForm.loopOutput C).lusztigIsCrystalBasis W

end Published3.BasisCrystal

end
