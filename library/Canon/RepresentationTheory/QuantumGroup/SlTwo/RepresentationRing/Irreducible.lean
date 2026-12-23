import Canon.Lemmas.RepresentationRing.QuantumInteger
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation

/-!
# The irreducible representations of `U_h(sl₂)`

The representation `V_n` of `U_h(sl₂)` of rank `n + 1`, given by the action of the generators on a
basis `v_0, …, v_n` of weight vectors.

## Main definitions

* `ComparisonTheorems.RepresentationRing.ofAlgHom`: the representation given by a map of algebras.
* `ComparisonTheorems.RepresentationRing.irrep`: the representation `V_n`.
-/

noncomputable section

open PowerSeries QuantumSl2

universe u

namespace ComparisonTheorems.RepresentationRing

/-- The representation on a free `ℚ⟦h⟧`-module `M` of finite rank that is given by a map of
algebras from `U_h(sl₂)` to the endomorphisms of `M`. -/
def ofAlgHom {M : Type u} [AddCommGroup M] [Module ℚ⟦X⟧ M] [Module.Free ℚ⟦X⟧ M]
    [Module.Finite ℚ⟦X⟧ M] (ρ : Uh →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ M) : FinRep.{u} :=
  letI : Module Uh M := Module.compHom M ρ.toRingHom
  { carrier := M
    isScalarTower := ⟨fun r x y => congrArg (· y) (map_smul ρ r x)⟩ }

/-- The matrices of `H`, `E` and `F` in the basis `v_0, …, v_n` of `V_n`.  Column `j` is the image
of `v_j`: it is `(n - 2j) v_j` for `H`, `[n - j + 1] v_{j-1}` for `E` and `[j + 1] v_{j+1}` for `F`,
where `v_{-1} = v_{n+1} = 0` and `[k]` is the balanced quantum integer at `v = exp (h / 2)`. -/
def irrepMatrix (n : ℕ) : Fin 1 × Generator → Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ⟦X⟧
  | (_, .H) => .diagonal fun j => (((n : ℤ) - 2 * j : ℤ) : ℚ⟦X⟧)
  | (_, .E) => .of fun i j => if (i : ℕ) + 1 = j then balancedInt vUnit (n - j + 1) else 0
  | (_, .F) => .of fun i j => if (i : ℕ) = j + 1 then balancedInt vUnit (j + 1) else 0

/-- The matrices in terms of the values of `(K - K⁻¹) / (v - v⁻¹)` at the weights. -/
theorem irrepMatrix_eq (n : ℕ) : irrepMatrix n = UhRibbon.repGen n := by
  funext ⟨_, x⟩
  cases x
  · refine congrArg Matrix.diagonal (funext fun j => ?_)
    rw [← map_intCast (C : ℚ →+* ℚ⟦X⟧)]
    push_cast
    rfl
  · ext i j : 1
    simp only [irrepMatrix, UhRibbon.repGen, Matrix.of_apply, eq_comm]
    split_ifs with h
    · rw [← Nat.cast_sub i.is_le, quantumScalar_natCast, Nat.cast_sub i.is_le, h]
      congr 1
      push_cast
      ring
    · rfl
  · ext i j : 1
    simp only [irrepMatrix, UhRibbon.repGen, Matrix.of_apply]
    split_ifs with h
    · rw [quantumScalar_natCast, h, Nat.cast_add_one]
    · rfl

/-- The matrices satisfy the relations of `U_h(sl₂)`. -/
theorem evalSeries_irrepMatrix (n : ℕ) :
    ∀ r ∈ relations 1, TensorPower.evalSeries (irrepMatrix n) r = 0 :=
  irrepMatrix_eq n ▸ UhRibbon.evalSeries_repGen n

/-- The irreducible representation `V_n` of `U_h(sl₂)`, of rank `n + 1`.  The standard basis
`v_0, …, v_n` satisfies `H v_i = (n - 2i) v_i`, `E v_i = [n - i + 1] v_{i-1}` and
`F v_i = [i + 1] v_{i+1}`, where `v_{-1} = v_{n+1} = 0`.

See more: habiro-unified-wrt p.18
Convention: the basis is `v_i = F^i v_0 / [i]!`; the page's `v_i` differs from it by a power of `v`. -/
def irrep (n : ℕ) : FinRep.{0} :=
  ofAlgHom (Matrix.toLinAlgEquiv'.toAlgHom.comp
    (TensorPower.lift (irrepMatrix n) (evalSeries_irrepMatrix n)))

end ComparisonTheorems.RepresentationRing

end
