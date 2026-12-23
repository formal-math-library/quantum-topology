import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix.Component

/-!
# The quasi-R-matrix intertwines the comultiplication with its bar conjugate

On `M ⊗ V(λ)`, for every representation on `M`, the operator `Θ` carries the action of each
generator through `E ↦ E ⊗ 1 + K ⊗ E`, `F ↦ F ⊗ K⁻¹ + 1 ⊗ F` to the action through the conjugate
of this comultiplication by the bar involution, and it fixes `M ⊗ v_λ`.
-/

noncomputable section

open TensorProduct Finsupp

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  (ρ : QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) M) (n : I → ℕ)

/-- The action of `U ⊗ U` on `M ⊗ V(λ)`. -/
def pairAction :
    QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (M ⊗[RatFunc ℚ] HighestWeightModule D n) :=
  Module.endTensorEndAlgHom.comp
    (Algebra.TensorProduct.map ρ (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (HighestWeightModule D n)))

/-- The action of a pure tensor on a pure tensor. -/
@[simp] lemma pairAction_tmul (a b : QuantumGroup D.rootLattice qVar) (x : M)
    (v : HighestWeightModule D n) : pairAction ρ n (a ⊗ₜ b) (x ⊗ₜ v) = ρ a x ⊗ₜ (b • v) := rfl

/-- A term of `Θ` is the action of its component. -/
lemma quasiRMatrixTerm_eq_pairAction (ν : I →₀ ℕ) :
    quasiRMatrixTerm ρ n ν = pairAction ρ n (quasiRMatrixComponent D ν) := rfl

/-- `Θ` as the sum of the actions of its components. -/
lemma quasiRMatrixAction_apply (z : M ⊗[RatFunc ℚ] HighestWeightModule D n) :
    quasiRMatrixAction ρ n z = ∑ᶠ ν, pairAction ρ n (quasiRMatrixComponent D ν) z := rfl

variable {ρ n}

/-- Finitely many components act, after a fixed element. -/
lemma finite_support_pairAction
    (A : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar)
    (z : M ⊗[RatFunc ℚ] HighestWeightModule D n) :
    (Function.support fun ν => pairAction ρ n (A * quasiRMatrixComponent D ν) z).Finite :=
  (finite_quasiRMatrixTerm ρ n z).subset fun ν h => fun e => h (by
    simp only [quasiRMatrixTerm_eq_pairAction] at e
    show pairAction ρ n (A * quasiRMatrixComponent D ν) z = 0
    rw [map_mul, Module.End.mul_apply, e, map_zero])

/-- Finitely many components act, before a fixed element. -/
lemma finite_support_pairAction_right
    (A : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar)
    (z : M ⊗[RatFunc ℚ] HighestWeightModule D n) :
    (Function.support fun ν => pairAction ρ n (quasiRMatrixComponent D ν * A) z).Finite :=
  (finite_quasiRMatrixTerm ρ n (pairAction ρ n A z)).subset fun ν h => fun e => h (by
    simp only [quasiRMatrixTerm_eq_pairAction] at e
    show pairAction ρ n (quasiRMatrixComponent D ν * A) z = 0
    rw [map_mul, Module.End.mul_apply, e])

/-- Finitely many components act on each vector. -/
lemma finite_support_quasiRMatrixComponent (z : M ⊗[RatFunc ℚ] HighestWeightModule D n) :
    (Function.support fun ν => pairAction ρ n (quasiRMatrixComponent D ν) z).Finite :=
  finite_quasiRMatrixTerm ρ n z

/-- A recursion of the components in one degree gives an intertwining identity for `Θ`. -/
lemma quasiRMatrixAction_intertwine (i : I)
    {a b b' : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar}
    (h₀ : ∀ ν : I →₀ ℕ, ν i = 0 → Commute a (quasiRMatrixComponent D ν))
    (h : ∀ ν, a * quasiRMatrixComponent D (single i 1 + ν) -
        quasiRMatrixComponent D (single i 1 + ν) * a =
      quasiRMatrixComponent D ν * b - b' * quasiRMatrixComponent D ν) :
    quasiRMatrixAction ρ n ∘ₗ pairAction ρ n (a + b) =
      pairAction ρ n (a + b') ∘ₗ quasiRMatrixAction ρ n := by
  refine LinearMap.ext fun z => ?_
  set C := quasiRMatrixComponent D
  set g := fun μ => pairAction ρ n (a * C μ) z - pairAction ρ n (C μ * a) z
  have hg : ∑ᶠ μ, g μ = ∑ᶠ ν, g (single i 1 + ν) := by
    have hs : Function.support g ⊆ Set.range fun ν => single i 1 + ν := fun μ hμ => by
      by_contra hr
      refine hμ ?_
      have hi : μ i = 0 := by
        by_contra hi
        exact hr ⟨μ - single i 1,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))⟩
      simp only [g, (h₀ μ hi).eq, sub_self]
    rw [← finsum_mem_range (f := g) fun _ _ => add_left_cancel, ← finsum_mem_inter_support,
      Set.inter_eq_right.2 hs, ← Set.univ_inter (Function.support g), finsum_mem_inter_support,
      finsum_mem_univ]
  have hstep : ∀ ν, g (single i 1 + ν) =
      pairAction ρ n (C ν * b) z - pairAction ρ n (b' * C ν) z := fun ν => by
    simp only [g, C, ← LinearMap.sub_apply, ← map_sub, h]
  rw [finsum_congr hstep, finsum_sub_distrib (finite_support_pairAction_right _ z)
    (finite_support_pairAction _ z), finsum_sub_distrib (finite_support_pairAction _ z)
    (finite_support_pairAction_right _ z)] at hg
  have hR : ∀ A, ∑ᶠ ν, pairAction ρ n (C ν * A) z =
      quasiRMatrixAction ρ n (pairAction ρ n A z) := fun A => by
    simp only [quasiRMatrixAction_apply, map_mul, Module.End.mul_apply, C]
  have hL : ∀ A, ∑ᶠ ν, pairAction ρ n (A * C ν) z =
      pairAction ρ n A (quasiRMatrixAction ρ n z) := fun A => by
    rw [quasiRMatrixAction_apply, map_finsum _ (finite_support_quasiRMatrixComponent z)]
    simp only [map_mul, Module.End.mul_apply, C]
  rw [hR, hR, hL, hL] at hg
  simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  linear_combination (norm := module) -hg

variable (ρ n)

/-- `Θ Δ(E_i) = Δ̄(E_i) Θ`. -/
lemma quasiRMatrixAction_comp_E (i : I) :
    quasiRMatrixAction ρ n ∘ₗ pairAction ρ n
        ((E i : QuantumGroup D.rootLattice qVar) ⊗ₜ 1 + Ki i ⊗ₜ E i) =
      pairAction ρ n ((E i : QuantumGroup D.rootLattice qVar) ⊗ₜ 1 +
          (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) ⊗ₜ E i) ∘ₗ
        quasiRMatrixAction ρ n :=
  quasiRMatrixAction_intertwine i (fun _ => commute_E_tmul_one i) (E_tmul_one_commutator i)

/-- `Θ Δ(F_i) = Δ̄(F_i) Θ`. -/
lemma quasiRMatrixAction_comp_F (i : I) :
    quasiRMatrixAction ρ n ∘ₗ pairAction ρ n
        ((F i : QuantumGroup D.rootLattice qVar) ⊗ₜ
            (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) + 1 ⊗ₜ F i) =
      pairAction ρ n ((F i : QuantumGroup D.rootLattice qVar) ⊗ₜ Ki i + 1 ⊗ₜ F i) ∘ₗ
        quasiRMatrixAction ρ n := by
  rw [add_comm, add_comm (F i ⊗ₜ[RatFunc ℚ] (Ki i : QuantumGroup D.rootLattice qVar))]
  exact quasiRMatrixAction_intertwine i (fun _ => commute_one_tmul_F i) (one_tmul_F_commutator i)

/-- `Θ` commutes with `K γ ⊗ K γ`. -/
lemma quasiRMatrixAction_comp_K (γ : I →₀ ℤ) :
    quasiRMatrixAction ρ n ∘ₗ pairAction ρ n
        ((K γ : QuantumGroup D.rootLattice qVar) ⊗ₜ (K γ : QuantumGroup D.rootLattice qVar)) =
      pairAction ρ n
        ((K γ : QuantumGroup D.rootLattice qVar) ⊗ₜ (K γ : QuantumGroup D.rootLattice qVar)) ∘ₗ
        quasiRMatrixAction ρ n := by
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, quasiRMatrixAction_apply]
  rw [map_finsum _ (finite_support_quasiRMatrixComponent z)]
  refine finsum_congr fun ν => ?_
  rw [← Module.End.mul_apply, ← map_mul, ← (commute_K_tmul_K γ ν).eq, map_mul,
    Module.End.mul_apply]

/-- `Θ` fixes `x ⊗ v_λ`. -/
@[simp] lemma quasiRMatrixAction_tmul_highestWeightVector (x : M) :
    quasiRMatrixAction ρ n (x ⊗ₜ highestWeightVector D n) = x ⊗ₜ highestWeightVector D n := by
  rw [quasiRMatrixAction_apply, finsum_eq_single _ 0 fun ν hν => ?_]
  · simp
  · exact quasiRMatrixTerm_eq_zero ρ n (fun h => hν (nonpos_iff_eq_zero.1 h)) x
      highestWeightVector_mem_degreeSpace

end Canon.QuantumGroup

end
