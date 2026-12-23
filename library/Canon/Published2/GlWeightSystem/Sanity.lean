/-
Tests for the weight system of the general linear Lie algebra on polynomials.
-/
import Canon.Lemmas.Lie.MatchingStateSum
import Canon.Published2.GlWeightSystem
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Tests for the weight system of `𝔤𝔩_N` on polynomials

* The representation: the value of a matrix unit; the identity matrix acts on a homogeneous
  polynomial by its degree; on the variables it is the defining representation.
* The trace form: its values on matrix units, and the dual basis `e_ij* = e_ji`.
* The weight system: the sum over the choices of indices; its values at the diagrams with one chord
  and with two crossed chords, where it acts on the variables by `N` and by `1`.
-/

namespace Published2.GlWeight.GlWeightSystemSanity

open MvPolynomial

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Ring

variable {K : Type*} [CommRing K] {N : ℕ}

/-- A matrix acts on the variables as on the vectors of the standard basis. -/
theorem polynomialRep_X (A : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    polynomialRep K N A (X j) = ∑ i, A i j • X i :=
  mkDerivation_X K _ j

/-- The matrix unit `e_ij` sends the variable `x_j` to `x_i` and the others to zero. -/
theorem polynomialRep_single_X (i j m : Fin N) :
    polynomialRep K N (Matrix.single i j 1) (X m) = if j = m then X i else 0 := by
  rw [polynomialRep_X, Finset.sum_eq_single i]
  all_goals simp +contextual [Matrix.single_apply, eq_comm]

/-- The matrix unit `e₁₂` sends `x₂` to `x₁`. -/
theorem polynomialRep_single_rat :
    polynomialRep ℚ 2 (Matrix.single 0 1 1) (X 1) = (X 0 : MvPolynomial (Fin 2) ℚ) := by
  rw [polynomialRep_single_X, if_pos rfl]

/-- The matrix `A` acts by `∑ A_ij x_i ∂/∂x_j`. -/
theorem polynomialRep_apply (A : Matrix (Fin N) (Fin N) K) (f : MvPolynomial (Fin N) K) :
    polynomialRep K N A f = ∑ i, ∑ j, A i j • (X i * pderiv j f) := by
  have hs : ∀ D : Fin N → Derivation K (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K),
      ∀ p, (∑ i, D i) p = ∑ i, D i p := fun D p =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom D Finset.univ) p).trans (Finset.sum_apply _ _ _)
  have h : (mkDerivation K fun j => ∑ i, A i j • X i :
      Derivation K (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K)) =
      ∑ i, ∑ j, A i j • (X i : MvPolynomial (Fin N) K) • pderiv j := by
    refine derivation_ext fun l => ?_
    simp [mkDerivation_X, hs, pderiv_X, Pi.single_apply]
  refine (DFunLike.congr_fun h f).trans ?_
  simp only [hs, Derivation.smul_apply, smul_eq_mul]

/-- The matrix unit `e_ij` acts by `x_i ∂/∂x_j`. -/
theorem polynomialRep_single (i j : Fin N) (f : MvPolynomial (Fin N) K) :
    polynomialRep K N (Matrix.single i j 1) f = X i * pderiv j f := by
  rw [polynomialRep_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  all_goals simp +contextual [Matrix.single_apply, eq_comm]

/-- The identity matrix acts on a homogeneous polynomial of degree `d` by the factor `d`. -/
theorem polynomialRep_one {f : MvPolynomial (Fin N) K} {d : ℕ} (hf : f.IsHomogeneous d) :
    polynomialRep K N 1 f = d • f := by
  rw [polynomialRep_apply, ← hf.sum_X_mul_pderiv]
  exact Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply, ite_smul]

/-- `⟨e_ij, e_kl⟩ = δ_il δ_jk`. -/
theorem traceForm_single_single (i j k l : Fin N) :
    traceForm K N (Matrix.single i j 1) (Matrix.single k l 1) = if i = l ∧ j = k then 1 else 0 := by
  change (Matrix.single i j (1 : K) * Matrix.single k l 1).trace = _
  by_cases h : j = k
  · subst h
    by_cases h' : i = l
    · subst h'
      simp
    · simp [h', Matrix.trace_single_eq_of_ne]
  · simp [h]

/-- For the identity matrix of size two `⟨1, 1⟩ = 2`. -/
theorem traceForm_one_one : traceForm ℚ 2 1 1 = 2 := by
  change (1 * 1 : Matrix (Fin 2) (Fin 2) ℚ).trace = 2
  simp

end Ring

variable {K : Type*} [Field K] {N : ℕ}

/-- The basis dual to the matrix units `e_ij` is `e_ji`. -/
theorem dualBasis_traceForm (p : Fin N × Fin N) :
    (traceForm K N).dualBasis (traceForm_nondegenerate K N) (Matrix.stdBasis K (Fin N) (Fin N)) p =
      Matrix.single p.2 p.1 1 := by
  refine ((traceForm K N).toDual (traceForm_nondegenerate K N)).injective
    ((Matrix.stdBasis K (Fin N) (Fin N)).ext fun q => ?_)
  rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def,
    LinearMap.BilinForm.apply_dualBasis_left, Matrix.stdBasis_eq_single, traceForm_single_single]
  exact if_congr ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => (Prod.ext h.2 h.1).symm⟩ rfl rfl

/-- The operator of a diagram is a sum over the choices of a pair of indices for each chord: the
composite of the `x_i ∂/∂x_j` at the first and the `x_j ∂/∂x_i` at the second end of each chord.
Here `c` names the chord of each end. -/
theorem polynomialWeight_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (D : LinearChordDiagram)
    (c : Fin (2 * D.degree) → κ) (s : κ → Fin (2 * D.degree)) (hcs : ∀ k, c (s k) = k)
    (hc : ∀ p q : Fin (2 * D.degree), c p = c q ↔ q = p ∨ (q : ℕ) = D.pair p) :
    polynomialWeight K D = ∑ g : κ → Fin N × Fin N, (List.ofFn fun p : Fin (2 * D.degree) =>
      polynomialRep K N (if (p : ℕ) < D.pair p then Matrix.single (g (c p)).1 (g (c p)).2 1
        else Matrix.single (g (c p)).2 (g (c p)).1 1)).prod := by
  rw [polynomialWeight, LinearChordDiagram.lieWeight,
    Finset.sum_filter_pair_eq_sum_comp D.pair c s hcs hc, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_list_prod, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun p => ?_)
  rw [Function.comp_apply, UniversalEnvelopingAlgebra.lift_ι_apply, dualBasis_traceForm,
    Matrix.stdBasis_eq_single]

/-- The diagram without chords acts by the identity, here on the polynomials in two variables. -/
theorem polynomialWeight_empty : polynomialWeight ℚ LinearChordDiagram.empty =
    (1 : Module.End ℚ (MvPolynomial (Fin 2) ℚ)) := by
  rw [polynomialWeight_eq_sum LinearChordDiagram.empty (κ := Empty) (fun p => (p : Fin 0).elim0)
    (fun k => k.elim) (fun k => k.elim) (fun p => (p : Fin 0).elim0), Fintype.sum_unique]
  rfl

/-- The diagram with one chord `{0, 1}`. -/
def theta : LinearChordDiagram where
  degree := 1
  pair i := if i < 2 then 1 - i else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- The diagram with the two crossed chords `{0, 2}` and `{1, 3}`. -/
def crossed : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then (i + 2) % 4 else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- The diagram with one chord acts by `∑ x_i ∂/∂x_j x_j ∂/∂x_i`. -/
theorem polynomialWeight_theta : polynomialWeight K theta = ∑ i : Fin N, ∑ j,
    polynomialRep K N (Matrix.single i j 1) * polynomialRep K N (Matrix.single j i 1) := by
  rw [polynomialWeight_eq_sum theta (fun _ => ()) (fun _ => ⟨0, by decide⟩) (fun _ => rfl)
    (by decide), ← (Equiv.funUnique Unit (Fin N × Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (List.ofFn (n := 2) _).prod = _
  simp [List.ofFn_succ, theta]

/-- The diagram with two crossed chords `a`, `b` acts by the sum of the operators
`e_a e_b e_a* e_b*` for `e_ij = x_i ∂/∂x_j` and `e_ij* = e_ji`. -/
theorem polynomialWeight_crossed : polynomialWeight K crossed =
    ∑ a : Fin N × Fin N, ∑ b : Fin N × Fin N,
      polynomialRep K N (Matrix.single a.1 a.2 1) * polynomialRep K N (Matrix.single b.1 b.2 1) *
        polynomialRep K N (Matrix.single a.2 a.1 1) *
          polynomialRep K N (Matrix.single b.2 b.1 1) := by
  rw [polynomialWeight_eq_sum crossed (κ := Fin 2) (fun p => ⟨p % 2, Nat.mod_lt _ (by decide)⟩)
    (fun k => ⟨k, by have := k.2; show (k : ℕ) < 4; omega⟩) (by decide) (by decide),
    ← (piFinTwoEquiv fun _ => Fin N × Fin N).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (List.ofFn (n := 4) _).prod = _
  simp [List.ofFn_succ, crossed, mul_assoc]

/-- The diagram with one chord acts on the variables by the factor `N`. -/
theorem polynomialWeight_theta_X (m : Fin N) :
    polynomialWeight K theta (X m : MvPolynomial (Fin N) K) = N • X m := by
  rw [polynomialWeight_theta]
  simp [polynomialRep_single_X, apply_ite]

/-- The diagram with two crossed chords acts on the variables by the factor `1`. -/
theorem polynomialWeight_crossed_X (m : Fin N) :
    polynomialWeight K crossed (X m : MvPolynomial (Fin N) K) = X m := by
  rw [polynomialWeight_crossed]
  simp only [Fintype.sum_prod_type, LinearMap.sum_apply, Module.End.mul_apply,
    polynomialRep_single_X]
  simp [polynomialRep_single_X, apply_ite]

end Published2.GlWeight.GlWeightSystemSanity
