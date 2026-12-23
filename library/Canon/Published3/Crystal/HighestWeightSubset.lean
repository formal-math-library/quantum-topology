/-
The part of `B(∞)` that gives the crystal of an integrable highest weight module.
-/
import Canon.Lemmas.Crystal.Global.FormLattice
import Canon.Published3.Crystal.InfinityCrystal

/-!
# The crystal `B(λ)` inside `B(∞)`

The anti-involution `*` of the negative part `f` of a quantum group fixes the generators `θ_i` and
preserves the lattice `L(∞)`, so it acts on `L(∞) / q L(∞)`.  The numbers `ε*_i(b) = ε_i(b*)` cut
out of the crystal `B(∞)` the crystals `B(λ)` of the integrable modules of dominant highest weight
`λ`.

## Main definitions

* `Published3.BasisCrystal.epsilonStar`: the function `ε*_i` on `B(∞)`.
* `Published3.BasisCrystal.highestWeightSubset`: the subset of `B(∞)` that gives `B(λ)`.
-/

namespace Published3.BasisCrystal

open QuantumGroup

variable {I P : Type*} [AddCommGroup P] {C : CartanDatum I}

/-- The function `ε*_i` on the crystal `B(∞)`: for a member `b` of `B(∞)`, the number
`ε*_i(b) = ε_i(b*)` is the largest `k ≥ 0` with `ẽ_i ^ k b* ≠ 0` in `L(∞) / q L(∞)`, where `*` is
the anti-involution of the negative part that fixes the generators `θ_i`.

See more: kashiwara-saito-geometric-crystal p.7 -/
noncomputable def epsilonStar (i : I) (b : LusztigAlgebraB.crystal C) : ℕ :=
  sSup {k : ℕ | (onClasses (LusztigAlgebraB.kashiwaraE C i)
      ((IntegrableModule.RootForm.loopOutput C).lusztigIsCrystalBasis.stable_e i) ^ k)
    (onClasses (LusztigAlgebraB.star C)
      (fun _ => (IntegrableModule.RootForm.loopOutput C).star_mem_crystalLattice) b.1) ≠ 0}

/-- The subset of the crystal `B(∞)` that gives the crystal `B(λ)` of the integrable module of
dominant highest weight `λ`: the set of the `b` with `ε*_i(b) ≤ ⟨h_i, λ⟩` for all `i`.

See more: lauda-vazirani-crystals p.50
Convention: defined for every weight `λ`; the set is empty when `λ` is not dominant. -/
def highestWeightSubset (W : WeightLattice C P) (lam : P) : Set (LusztigAlgebraB.crystal C) :=
  {b | ∀ i, (epsilonStar i b : ℤ) ≤ W.coroot i lam}

end Published3.BasisCrystal
