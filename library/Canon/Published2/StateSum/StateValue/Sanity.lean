import Canon.Lemmas.StateSum.RankOneModel
import Canon.Published2.StateSum.StateValue

/-!
# Tests of the value of a state

In bases of the state spaces the value of a tetrahedron is a matrix coefficient of its partition
function. The simplicial invariant of a labelled manifold is the sum of the total values over the
states that consist of basis vectors, with the dual basis as dual states.
-/

namespace Published2.StateSumValueTests

universe u v w

open scoped TensorProduct
open _root_.Published2.StateSum _root_.StateSum PreAbstractSimplicialComplex

variable {k : Type u} [Field k] {I : Type v} {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {M : Model.{u, v, w} k I} {P : Set (Fin 4 → V)}
  {ℓ : K.OrdEdge → I}

/-- A coordinate of a tensor is the value of the tensor product of the coordinate forms. -/
theorem dualDistrib_coord {A B ι κ : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (a : Module.Basis ι k A) (b : Module.Basis κ k B) (i : ι) (j : κ) (x : A ⊗[k] B) :
    TensorProduct.dualDistrib k A B (a.coord i ⊗ₜ[k] b.coord j) x = (a.tensorProduct b).repr x (i, j) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x y => simp [mul_comm]

/-- Link. For basis vectors and the forms of the dual bases, the value of a tetrahedron is the
matrix coefficient of its partition function. -/
theorem tetrahedronValue_basis {ι : I → I → I → Type*}
    (b : ∀ x y z : I, Module.Basis (ι x y z) k (M.H x y z))
    (s : ∀ t : K.OrdTriangle, ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) (σ : K.OrdTetrahedron) :
    tetrahedronValue M P ℓ (fun t => b _ _ _ (s t)) (fun t => (b _ _ _).coord (s t)) σ =
      M.tetrahedronWeight b P ℓ s σ := by
  classical
  unfold tetrahedronValue Model.tetrahedronWeight
  split_ifs
  · exact dualDistrib_coord _ _ _ _ _
  · exact dualDistrib_coord _ _ _ _ _

/-- Link. The simplicial invariant of a labelled manifold is the sum of the total values of the
states that consist of basis vectors. -/
theorem simplicialInvariant_eq_sum (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    simplicialInvariant M K P ℓ =
      ∑ᶠ s : ∀ t : K.OrdTriangle,
          Fin (Module.finrank k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))),
        totalValue M P ℓ (fun t => Module.finBasis k _ (s t)) fun t => (Module.finBasis k _).coord (s t) := by
  classical
  unfold simplicialInvariant
  rw [dif_pos ⟨IsOrdered.isVertexOrder, hK, hP⟩]
  unfold Model.contraction totalValue
  refine finsum_congr fun s => finprod_congr fun σ => ?_
  exact (tetrahedronValue_basis (fun x y z => Module.finBasis k (M.H x y z)) s σ).symm

/-- Value. Let all state spaces be the ground field and the partition functions multiplications by
`p` and `n`. Then a positively oriented tetrahedron has the value `p`, times the values of the dual
states of its faces `∂₀`, `∂₂` at the states of `∂₁`, `∂₃`. -/
theorem tetrahedronValue_of_mem (p n : k) (s φ : K.OrdTriangle → k) {σ : K.OrdTetrahedron}
    (hσ : σ.toFun ∈ P) :
    tetrahedronValue (rankOneModel (fun _ _ _ _ _ _ : I => p) fun _ _ _ _ _ _ => n) P ℓ s
      (fun t => LinearMap.mul k k (φ t)) σ =
        p * (φ σ.face0 * s σ.face1) * (φ σ.face2 * s σ.face3) := by
  classical
  refine (if_pos hσ).trans ?_
  show TensorProduct.dualDistrib k k k (LinearMap.mul k k (φ σ.face0) ⊗ₜ[k] LinearMap.mul k k (φ σ.face2))
    (p • (s σ.face1 ⊗ₜ[k] s σ.face3)) = _
  rw [map_smul, TensorProduct.dualDistrib_apply, smul_eq_mul, mul_assoc]
  rfl

/-- Value. In the same model a negatively oriented tetrahedron has the value `n`, times the values
of the dual states of its faces `∂₁`, `∂₃` at the states of `∂₀`, `∂₂`. -/
theorem tetrahedronValue_of_notMem (p n : k) (s φ : K.OrdTriangle → k) {σ : K.OrdTetrahedron}
    (hσ : σ.toFun ∉ P) :
    tetrahedronValue (rankOneModel (fun _ _ _ _ _ _ : I => p) fun _ _ _ _ _ _ => n) P ℓ s
      (fun t => LinearMap.mul k k (φ t)) σ =
        n * (φ σ.face1 * s σ.face0) * (φ σ.face3 * s σ.face2) := by
  classical
  refine (if_neg hσ).trans ?_
  show TensorProduct.dualDistrib k k k (LinearMap.mul k k (φ σ.face1) ⊗ₜ[k] LinearMap.mul k k (φ σ.face3))
    (n • (s σ.face0 ⊗ₜ[k] s σ.face2)) = _
  rw [map_smul, TensorProduct.dualDistrib_apply, smul_eq_mul, mul_assoc]
  rfl

/-- Value. In the same model the boundary of the 4-simplex, with three positive and two negative
tetrahedra, has the total value `p³ n²` if all states and dual states are `1`. -/
theorem totalValue_sphere (p n : k) :
    totalValue (rankOneModel (fun _ _ _ _ _ _ : Unit => p) fun _ _ _ _ _ _ => n)
      (simplexBoundaryOrientation 4) (K := skeleton (Fin 5) 3) (fun _ => ()) (fun _ => (1 : k))
        (fun _ => LinearMap.mul k k 1) = p ^ 3 * n ^ 2 := by
  have h : ∀ i, tetrahedronValue (rankOneModel (fun _ _ _ _ _ _ : Unit => p) fun _ _ _ _ _ _ => n)
      (simplexBoundaryOrientation 4) (K := skeleton (Fin 5) 3) (fun _ => ()) (fun _ => (1 : k))
        (fun _ => LinearMap.mul k k 1) (sphereTetrahedron i) = if Even (i : ℕ) then p else n := by
    intro i
    split_ifs with hi
    · refine (tetrahedronValue_of_mem p n (fun _ => 1) (fun _ => 1)
        ((toFun_sphereTetrahedron_mem_iff i).2 hi)).trans ?_
      simp
    · refine (tetrahedronValue_of_notMem p n (fun _ => 1) (fun _ => 1)
        fun h => hi ((toFun_sphereTetrahedron_mem_iff i).1 h)).trans ?_
      simp
  unfold totalValue
  rw [finprod_ordTetrahedron_sphere, h, h, h, h, h]
  have h1 : ¬ Even 1 := by decide
  have h3 : ¬ Even 3 := by decide
  simp [h1, h3, show Even 4 by decide]
  ring

end Published2.StateSumValueTests
