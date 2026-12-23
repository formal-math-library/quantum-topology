import Canon.Lemmas.Links2.LieWeight.Descent
import Canon.Lemmas.Jacobi.TreeGraph
import Canon.Lemmas.LieSuper.RotationTripod
import Canon.Lemmas.LieSuper.VogelCharacter
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Published2.LieWeight.Tensor
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Tests for the tensor of a Jacobi diagram in a metrized Lie algebra
-/

noncomputable section

namespace Published2.LieWeight.TensorSanity

open Jacobi LieSuperalgebraB

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (B : LinearMap.BilinForm R g) (b : Module.Basis ι R g)

/-- In an orthonormal basis the coefficients of the tensor are sums over the colourings of the edges
by basis vectors: the product over the trivalent vertices of minus the structure constants. -/
theorem tensor_of_orthonormal (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (D : TangleDiagram Unit) :
    tensor B b D = ∑ a : Fin (D.legs ()).length → ι,
      (D.graph.map <| Equiv.sumCongr (Equiv.prodCongr (Fintype.equivFin D.V) (Equiv.refl (Fin 3)))
        D.legIndex).stateSum (fun i j k => -B ⁅b i, b j⁆ (b k)) a •
        (List.ofFn fun i => TensorAlgebra.ι R (b (a i))).prod :=
  Finset.sum_congr rfl fun a _ => congrArg (· • _) <|
    tensorCoeff_eq_stateSum (LieSuper.ofLieAlgebra R g) B _ (fun _ => rfl) hB _ a

/-- Without trivalent vertices and with two legs there is one edge, whose tensor is dual to the
form. -/
theorem sum_of_isEmpty {n m : ℕ} (hn : n = 0) (hm : m = 2) (D : Diagram (Fin n) (Fin m)) (hb) :
    ∑ a : Fin m → ι, (LieSuper.ofLieAlgebra R g).tensorCoeff B ⟨b, fun _ => 0, hb⟩ D a •
        (List.ofFn fun i => TensorAlgebra.ι R (b (a i))).prod =
      ∑ i, ∑ j, (LinearMap.BilinForm.toMatrix b B)⁻¹ i j •
        (TensorAlgebra.ι R (b i) * TensorAlgebra.ι R (b j)) := by
  subst hn hm
  have h : ∀ l : Fin 2, D.pair (Sum.inr l) = Sum.inr (Equiv.swap 0 1 l) := fun l => by
    have hne := D.pair_ne (Sum.inr l)
    rcases hx : D.pair (Sum.inr l) with ⟨v, _⟩ | l'
    · exact v.elim0
    · rw [hx] at hne
      have hl : l' ≠ l := fun e => hne (by rw [e])
      congr 1
      revert hl
      fin_cases l <;> fin_cases l' <;> simp
  rw [← Equiv.sum_comp (finTwoArrowEquiv ι).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold tensorCoeff Diagram.superStateSum
  rw [Fintype.sum_unique, Finset.prod_of_isEmpty, mul_one]
  simp [Diagram.edgeWeight, Diagram.koszul, Diagram.edgeRank, h, Diagram.rank,
    Fintype.prod_sum_type, Fin.prod_univ_two, casimirMatrix]

/-- The tensor of a chord is the tensor dual to the form. -/
theorem tensor_strut :
    tensor B b SmallDiagram.strut = ∑ i, ∑ j, (LinearMap.BilinForm.toMatrix b B)⁻¹ i j •
      (TensorAlgebra.ι R (b i) * TensorAlgebra.ι R (b j)) :=
  sum_of_isEmpty B b rfl rfl _ _

/-- The tensor of a tripod is minus the tensor of the bracket. -/
theorem tensor_tripod (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    tensor B b SmallDiagram.tripod = ∑ i, ∑ j, ∑ k, -B ⁅b i, b j⁆ (b k) •
      (TensorAlgebra.ι R (b i) * TensorAlgebra.ι R (b j) * TensorAlgebra.ι R (b k)) := by
  refine (tensor_of_orthonormal B b hB _).trans <| Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    (sum_fin_three_arrow_add fun i j k => -B ⁅b i, b j⁆ (b k) •
      (TensorAlgebra.ι R (b i) * TensorAlgebra.ι R (b j) * TensorAlgebra.ι R (b k)))
  refine congrArg₂ (· • ·) ?_ ?_
  · exact (congrArg (fun G : Diagram (Fin 1) (Fin 3) => G.stateSum _ a)
      (Witness.tripod_map_refl _)).trans (Diagram.stateSum_tripod _ a)
  · exact (congrArg List.prod (List.ofFn_succ (n := 2))).trans (by simp [List.ofFn_succ, mul_assoc])

/-- The tensor does not depend on the basis. -/
theorem tensor_eq_of_basis {κ : Type*} [Fintype κ] [DecidableEq κ] (b' : Module.Basis κ R g)
    (D : TangleDiagram Unit) : tensor B b' D = tensor B b D := by
  have h : ∀ {m : ℕ} (a' : Fin m → κ), (List.ofFn fun i => TensorAlgebra.ι R (b' (a' i))).prod =
      ∑ a : Fin m → ι, (∏ l, b.repr (b' (a' l)) (a l)) •
        (List.ofFn fun i => TensorAlgebra.ι R (b (a i))).prod := fun {m} a' => by
    have e : ∀ i, TensorAlgebra.ι R (b' (a' i)) =
        ∑ j, b.repr (b' (a' i)) j • TensorAlgebra.ι R (b j) := fun i => by
      conv_lhs => rw [← b.sum_repr (b' (a' i))]
      simp only [map_sum, map_smul]
    simp only [e, ← MultilinearMap.mkPiAlgebraFin_apply (R := R)]
    exact (MultilinearMap.map_sum _ _).trans <| Finset.sum_congr rfl fun a _ =>
      MultilinearMap.map_smul_univ _ _ _
  unfold tensor
  simp only [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • _) <| sum_tensorCoeff_mul_prod_repr
    (g := LieSuper.ofLieAlgebra R g) ⟨b, fun _ => 0, _⟩ ⟨b', fun _ => 0, _⟩ _ a

section CrossProduct

attribute [local instance] Cross.lieRing

/-- Three-space with the cross product is a Lie algebra, isomorphic to `so(3)`. -/
@[implicit_reducible]
def crossLieAlgebra : LieAlgebra ℚ (Fin 3 → ℚ) where
  lie_smul c x y := map_smul (crossProduct x) c y

attribute [local instance] crossLieAlgebra

/-- The dot product of three-space. -/
def dotForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) := dotProductBilin ℚ ℚ

/-- For `so(3)`, with `e 0 × e 1 = e 2`, the tensor of a tripod is minus the alternating tensor. -/
theorem tensor_tripod_cross :
    let e : Fin 3 → TensorAlgebra ℚ (Fin 3 → ℚ) := fun i => TensorAlgebra.ι ℚ (Pi.single i 1)
    tensor dotForm (Pi.basisFun ℚ (Fin 3)) SmallDiagram.tripod =
      -(e 0 * e 1 * e 2) - e 1 * e 2 * e 0 - e 2 * e 0 * e 1 + e 1 * e 0 * e 2 + e 2 * e 1 * e 0 +
        e 0 * e 2 * e 1 := by
  intro e
  have h : ∀ i j k : Fin 3, dotForm ⁅Pi.basisFun ℚ (Fin 3) i, Pi.basisFun ℚ (Fin 3) j⁆
      (Pi.basisFun ℚ (Fin 3) k) = (![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
        ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] :
          Fin 3 → Fin 3 → Fin 3 → ℚ) i j k := fun i j k => by
    change crossProduct _ _ ⬝ᵥ _ = _
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cross_apply, dotProduct,
      Fin.sum_univ_three]
  rw [tensor_tripod]
  · simp only [h, Fin.sum_univ_three]
    simp [e]
    abel
  · intro i j
    simp [dotForm, dotProductBilin, Pi.single_apply]

end CrossProduct

end Published2.LieWeight.TensorSanity

end
