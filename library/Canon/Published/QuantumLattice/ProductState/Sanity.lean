import Canon.Lemmas.Links.QuantumLattice.ProductState
import Canon.Published.QuantumLattice.ProductState

/-!
# Tests of pure product states

Every family of unit vectors has exactly one product state, and it is pure. The values at operators
of one site are those of the vector states, and vectors that differ by phases give the same state. A
mixture of two product states with orthogonal vectors at one site is no pure product state.
-/

namespace Published.QuantumLattice.ProductStateSanity

open Quantum.Lattice Matrix
open scoped ComplexOrder

universe u

section Values

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {ξ : ∀ x, EuclideanSpace ℂ (Fin (d x))} {ω : A →ₗ[ℂ] ℂ}

/-- Unit vectors, one at every site, have exactly one product state. -/
theorem existsUnique_productState (hι : IsQuasiLocalAlgebra d ι) (h : ∀ x, ‖ξ x‖ = 1) :
    ∃! ω, IsPureProductState hι ξ ω :=
  existsUnique_isPureProductState hι h

/-- The vectors of a product state are unit vectors. -/
theorem norm_eq_one (h : IsPureProductState hι ξ ω) (x : V) : ‖ξ x‖ = 1 :=
  h.norm_eq_one x

/-- Product states are pure. -/
theorem isPureState (h : IsPureProductState hι ξ ω) : CStarAlgebra.IsPureState ω :=
  h.isPureState

/-- A product state has value one on the products of the projections onto its vectors. -/
theorem apply_productProj (h : IsPureProductState hι ξ ω) (X : Finset V) :
    ω (ι X (productOp fun x : X => vecMulVec (ξ x) (star (ξ x : Fin (d x) → ℂ)))) = 1 :=
  (isPureProductState_iff.1 h).2.2 X

/-- Vectors that differ by phases have the same product state. -/
theorem of_smul (h : IsPureProductState hι ξ ω) (z : V → Circle) :
    IsPureProductState hι (fun x => (z x : ℂ) • ξ x) ω := by
  refine ⟨h.isState, fun X a => (h.apply_productOp X a).trans (Finset.prod_congr rfl fun x _ => ?_)⟩
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  simp

/-- Orthogonal vectors at one site give different product states, whose mean is a state but no
pure product state of any vectors. -/
theorem mixture {ξ' : ∀ x, EuclideanSpace ℂ (Fin (d x))} {ω' : A →ₗ[ℂ] ℂ}
    (h : IsPureProductState hι ξ ω) (h' : IsPureProductState hι ξ' ω') {x : V}
    (hx : inner ℂ (ξ x) (ξ' x) = 0) :
    CStarAlgebra.IsState ((1 / 2 : ℝ) • ω + (1 / 2 : ℝ) • ω') ∧
      ∀ η, ¬ IsPureProductState hι η ((1 / 2 : ℝ) • ω + (1 / 2 : ℝ) • ω') := by
  refine ⟨⟨fun a => ?_, ?_⟩, fun η hη => ?_⟩
  · have h1 := h.isState.apply_star_mul_self_nonneg a
    have h2 := h'.isState.apply_star_mul_self_nonneg a
    have h3 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    exact add_nonneg (smul_nonneg h3 h1) (smul_nonneg h3 h2)
  · simp [h.isState.apply_one, h'.isState.apply_one, ← two_mul]
  · have h1 : ω = ω' :=
      (hη.isPureState.2 h.isState h'.isState ⟨1 / 2, 1 / 2, by simp, by simp, by norm_num, rfl⟩).trans
        (hη.isPureState.2 h'.isState h.isState
          ⟨1 / 2, 1 / 2, by simp, by simp, by norm_num, add_comm _ _⟩).symm
    have h2 := apply_productProj h {x}
    rw [h1, h'.apply_productOp] at h2
    have h3 : inner ℂ (ξ' x) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (vecMulVec (ξ x) (star (ξ x : Fin (d x) → ℂ))) (ξ' x)) = 0 := by
      rw [toEuclideanCLM_vecMulVec, hx, zero_smul, inner_zero_right]
    exact one_ne_zero (h2.symm.trans (Finset.prod_eq_zero (Finset.mem_univ ⟨x, by simp⟩) h3))

end Values

section Spins

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n + 1) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n + 1) ι} {ω : A →ₗ[ℂ] ℂ}

/-- In the product state of the first basis vector at every site, the value at the product of one
operator over a volume is a power of its first entry. -/
theorem apply_power (h : IsPureProductState hι (fun _ => EuclideanSpace.single 0 1) ω)
    (X : Finset V) (a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ω (ι X (productOp fun _ => a)) = a 0 0 ^ X.card := by
  rw [h.apply_productOp]
  simp [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM]

end Spins

end Published.QuantumLattice.ProductStateSanity
