/-
Tests for `Canon.Published2.RozanskyWitten.GraphContraction`.
-/
import Canon.Published2.RozanskyWitten.GraphContraction
import Canon.Lemmas.Links2.RozanskyWitten.Plane
import Canon.Lemmas.RozanskyWitten.Orderings

/-!
# Tests for the contraction along a trivalent graph

* The full contraction does not depend on the basis: a change of basis of the tensors at the
  vertices may be moved to the tensor on the edges.  For an antisymmetric tensor on the edges it
  changes sign when an edge is reversed.
* For the theta graph it is written out.
* The form of a diagram in the weight system of Rozansky and Witten is the contraction of the
  representative times the sign of the orders.
* The sign of the orders changes when an edge is reversed or two vertices are exchanged, and does
  not when two edges are exchanged.
-/

namespace Published2.RozanskyWitten.GraphContractionSanity

open scoped Manifold ContDiff Matrix
open Manifold
open _root_.RozanskyWitten (Coord Choices weightForm)

set_option maxSynthPendingDepth 3

noncomputable section

variable {H J V ι κ K : Type*} [Fintype H] [DecidableEq H] [Fintype J] [Fintype V] [Fintype ι]
  [Fintype κ] [CommRing K]

section Full

/-- A sum of products over labellings of a set with a map to `V` whose fibres are listed by `B`. -/
theorem sum_prod_fibres {B : Type*} [DecidableEq V] [Fintype B] [DecidableEq B] (e : V × B ≃ H)
    (F : V → (B → ι) → K) :
    ∑ l : H → ι, ∏ v, F v (fun b => l (e (v, b))) = ∏ v, ∑ f : B → ι, F v f := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl ι)).trans (Equiv.curry V B ι))
    _ _ fun l => rfl

/-- A change of basis of the tensors at the vertices may be moved to the edges. -/
theorem fullContraction_mul_transpose [DecidableEq J] [DecidableEq V] (edge : J × Fin 2 ≃ H)
    (slot : V × Fin 3 ≃ H) (A : Matrix κ ι K) (π : Matrix ι ι K) (T : V → (Fin 3 → κ) → K) :
    fullContraction edge slot (A * π * Aᵀ) T =
      fullContraction edge slot π fun v a => ∑ b : Fin 3 → κ, (∏ s, A (b s) (a s)) * T v b := by
  have h1 : ∀ x y, (A * π * Aᵀ) x y =
      ∑ f : Fin 2 → ι, (∏ i, A (![x, y] i) (f i)) * π (f 0) (f 1) := fun x y => by
    rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type_right]
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, Fin.prod_univ_two]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp [finTwoArrowEquiv]
    ring
  have h2 : ∀ l : H → κ, (∏ j, (A * π * Aᵀ) (l (edge (j, 0))) (l (edge (j, 1)))) =
      ∑ k : H → ι, (∏ h, A (l h) (k h)) * ∏ j, π (k (edge (j, 0))) (k (edge (j, 1))) := fun l => by
    have h := sum_prod_fibres edge fun j (f : Fin 2 → ι) =>
      (∏ i, A (l (edge (j, i))) (f i)) * π (f 0) (f 1)
    simp only [h1]
    refine Eq.trans (Finset.prod_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => ?_)
      (h.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    · simp [Fin.prod_univ_two]
    · rw [Finset.prod_mul_distrib, ← edge.prod_comp, Fintype.prod_prod_type]
  have h3 : ∀ k : H → ι, (∑ l : H → κ, (∏ h, A (l h) (k h)) * ∏ v, T v fun s => l (slot (v, s))) =
      ∏ v, ∑ b : Fin 3 → κ, (∏ s, A (b s) (k (slot (v, s)))) * T v b := fun k => by
    rw [← sum_prod_fibres slot fun v (b : Fin 3 → κ) => (∏ s, A (b s) (k (slot (v, s)))) * T v b]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_mul_distrib, ← slot.prod_comp, Fintype.prod_prod_type]
  simp only [fullContraction, h2, ← h3, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- For an antisymmetric tensor on the edges the contraction changes sign with the direction of an
edge. -/
theorem fullContraction_reverse [DecidableEq J] (edge : J × Fin 2 ≃ H) (slot : V × Fin 3 ≃ H)
    {π : Matrix ι ι K} (hπ : πᵀ = -π) (T : V → (Fin 3 → ι) → K) (j₀ : J) :
    fullContraction ((Equiv.prodCongrRight fun j => if j = j₀ then Equiv.swap 0 1 else 1).trans edge)
      slot π T = -fullContraction edge slot π T := by
  have h1 : ∀ a b, π b a = -π a b := fun a b => congrFun (congrFun hπ a) b
  rw [fullContraction, fullContraction, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← neg_mul]
  congr 1
  have h2 : ∀ j, π (l (((Equiv.prodCongrRight fun j => if j = j₀ then Equiv.swap 0 1 else 1).trans
      edge) (j, 0))) (l (((Equiv.prodCongrRight fun j => if j = j₀ then Equiv.swap 0 1 else
        1).trans edge) (j, 1))) =
      (if j = j₀ then -1 else 1) * π (l (edge (j, 0))) (l (edge (j, 1))) := fun j => by
    by_cases hj : j = j₀
    · simp [hj, h1 (l (edge (j₀, 0)))]
    · simp [hj]
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true, neg_one_mul]

/-- The edges of the theta graph: the edge `j` goes from the slot `j` of the first vertex to the
slot `j` of the second. -/
def thetaEdge : Fin 3 × Fin 2 ≃ Fin 2 × Fin 3 := Equiv.prodComm _ _

/-- The contraction along the theta graph. -/
theorem fullContraction_thetaEdge (π : Matrix ι ι K) (T : Fin 2 → (Fin 3 → ι) → K) :
    fullContraction thetaEdge (Equiv.refl _) π T =
      ∑ a : Fin 3 → ι, ∑ b : Fin 3 → ι, π (a 0) (b 0) * π (a 1) (b 1) * π (a 2) (b 2) *
        (T 0 a * T 1 b) := by
  rw [fullContraction, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.curry (Fin 2) (Fin 3) ι).trans (finTwoArrowEquiv _)) _ _
    fun l => ?_
  simp [thetaEdge, Fin.prod_univ_three, finTwoArrowEquiv]
  rfl

/-- The theta graph with a tensor that is `1` on equal indices `0` at the first vertex and one that
is `1` on equal indices `1` at the second. -/
theorem fullContraction_values :
    fullContraction thetaEdge (Equiv.refl _) (!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      (fun v a => if ∀ s, a s = v then 1 else 0) = 8 := by
  decide +kernel

end Full

section Forms

variable {m q : ℕ}

/-- The contracted form is the signed sum of the full contractions over the orders of the
arguments. -/
theorem contractedForm_apply (edge : J × Fin 2 ≃ H) (slot : Fin q × Fin 3 ≃ H)
    (π : Matrix (Fin m) (Fin m) ℂ)
    (φ : Fin q → Coord m [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3) (u : Fin q → Coord m) :
    contractedForm edge slot π φ u = ∑ τ : Equiv.Perm (Fin q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      fullContraction edge slot π fun i a =>
        φ i (fun _ => u (τ i)) fun s => EuclideanSpace.single (a s) (1 : ℂ) := by
  refine (ContinuousMultilinearMap.alternatization_apply_apply _ _).trans ?_
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, sum_apply]
  rfl

/-- On the plane the form `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³`, at both vertices of the theta graph, gives
`(π₁₂³ - π₂₁³) dz̄₁ ∧ dz̄₂`. -/
theorem contractedForm_cubeForm (π : Matrix (Fin 2) (Fin 2) ℂ) :
    contractedForm thetaEdge (Equiv.refl _) π (fun _ => cubeForm) frame =
      π 0 1 ^ 3 - π 1 0 ^ 3 := by
  have h : contractedForm thetaEdge (Equiv.refl _) π (fun _ => cubeForm) =
      ContinuousMultilinearMap.alternatization (thetaContraction π) := by
    unfold contractedForm thetaContraction
    exact congrArg _ (Finset.sum_congr rfl fun l _ => rfl)
  rw [h, alternatization_thetaContraction]

/-- With the form `c dz₁ ∧ dz₂` on the plane the matrix `π` has the entries `π₁₂ = - 1 / c` and
`π₂₁ = 1 / c`. -/
theorem contractedField_areaForm {c : ℂ} (hc : c ≠ 0) (z : Plane) :
    contractedField (Y := Plane) (fun _ => areaForm c) (isNondegenerateHolomorphicTwoForm_areaForm hc)
      thetaEdge (Equiv.refl _) (fun _ _ => cubeForm) z =
      contractedForm thetaEdge (Equiv.refl _) !![0, -c⁻¹; c⁻¹, 0] fun _ => cubeForm := by
  have h : inverseForm (Y := Plane) (fun _ => areaForm c)
      (isNondegenerateHolomorphicTwoForm_areaForm hc) z (extChartAt 𝓘(ℂ, Plane) z z) =
      !![0, -c⁻¹; c⁻¹, 0] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [twoFormInChart_vectorSpace]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, areaForm_apply]
    fin_cases i <;> fin_cases j <;> simp [hc]
  unfold contractedField
  rw [h]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord m) Y] [IsManifold 𝓘(ℂ, Coord m) ω Y]
  {σ : (y : Y) → TangentSpace 𝓘(ℂ, Coord m) y [⋀^Fin 2]→L[ℂ] ℂ}

/-- The form of a diagram in the weight system is the contraction of the representative times the
sign of the orders. -/
theorem weightForm_eq (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (Φ : (y : Y) → TangentSpace 𝓘(ℝ, Coord m) y [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3)
    {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) :
    weightForm σ Φ D c = ((orientationSign c.vertexSlot c.edge : ℤ) : ℂ) •
      contractedField σ hσ c.edge c.vertexSlot fun _ => Φ := by
  funext y
  have h : inverseForm σ hσ y (extChartAt 𝓘(ℂ, Coord m) y y) =
    _root_.RozanskyWitten.poissonBivector σ y := _root_.RozanskyWitten.bivectorInChart_center y
  rw [Pi.smul_apply, contractedField, h]
  rfl

end Forms

section Sign

variable {k : ℕ} (slot : Fin (2 * k) × Fin 3 ≃ H) (edge : Fin (3 * k) × Fin 2 ≃ H)

/-- A new order of the edges and of their ends changes the sign by the signs of the orders of the
ends. -/
theorem orientationSign_edge (τ : Equiv.Perm (Fin (3 * k))) (f : Fin (3 * k) → Equiv.Perm (Fin 2)) :
    orientationSign slot ((_root_.RozanskyWitten.edgeReorder τ f).trans edge) =
      (∏ j, Equiv.Perm.sign (f j)) * orientationSign slot edge := by
  rw [← _root_.RozanskyWitten.sign_edgeReorder τ f]
  exact _root_.RozanskyWitten.orderSign_edge edge slot _

/-- A new order of the vertices and of the slots at them changes the sign by the sign of the order
of the vertices and those of the slots. -/
theorem orientationSign_vertex (ρ : Equiv.Perm (Fin (2 * k)))
    (p : Fin (2 * k) → Equiv.Perm (Fin 3)) :
    orientationSign ((_root_.RozanskyWitten.vertexReorder ρ p).trans slot) edge =
      Equiv.Perm.sign ρ * (∏ i, Equiv.Perm.sign (p i)) * orientationSign slot edge := by
  rw [← _root_.RozanskyWitten.sign_vertexReorder ρ p]
  exact _root_.RozanskyWitten.orderSign_vertex edge slot _

/-- The sign of the choices that are made to write the form of a diagram. -/
theorem orientationSign_choices {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D) :
    orientationSign c.vertexSlot c.edge = Equiv.Perm.sign c.shuffle := rfl

/-- The sign of the theta graph with the edges from the slots of the first vertex to those of the
second. -/
theorem orientationSign_thetaEdge :
    orientationSign (k := 1) (Equiv.refl (Fin 2 × Fin 3)) thetaEdge = -1 := by
  decide

end Sign

end

end Published2.RozanskyWitten.GraphContractionSanity
