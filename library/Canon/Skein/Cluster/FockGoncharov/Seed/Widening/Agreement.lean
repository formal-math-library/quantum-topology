import Canon.Skein.Cluster.FockGoncharov.Seed
import Mathlib.LinearAlgebra.Contraction

noncomputable section

open Module TensorProduct

namespace ClusterEnsemble.LatticeSeed

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ]
  (s : LatticeSeed I Λ)

omit [DecidableEq I] in
/-- The printed quasidual vector `f_i = d_i⁻¹ e_i*` of `Λ* ⊗ ℚ`, written as the tensor
`e_i* ⊗ d_i⁻¹`, where `e_i*` is the dual basis of `Λ* = Hom(Λ, ℤ)` to the seed basis. This
follows the formula as printed in the source.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, unnumbered,
formula (4). -/
def printedQuasidual (i : I) : Dual ℤ Λ ⊗[ℤ] ℚ :=
  (s.basis.coord i : Dual ℤ Λ) ⊗ₜ[ℤ] (s.d i : ℚ)⁻¹

omit [DecidableEq I] in
/-- The printed lattice `Λ° ⊂ Λ* ⊗ ℚ`, the `ℤ`-span of the printed vectors `f_i`, following the
formula as printed in the source.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, unnumbered,
formula (4). -/
def printedQuasidualLattice : Submodule ℤ (Dual ℤ Λ ⊗[ℤ] ℚ) :=
  Submodule.span ℤ (Set.range s.printedQuasidual)

/-- The `e_i*` of the printed `f_i` is the dual basis of `Λ*` to the seed basis `{e_i}`. -/
theorem printedQuasidual_eq_dualBasis_tmul (i : I) :
    s.printedQuasidual i = s.basis.dualBasis i ⊗ₜ[ℤ] (s.d i : ℚ)⁻¹ := by
  rw [printedQuasidual, Basis.coe_dualBasis]

omit [DecidableEq I] in
/-- The natural map sends `φ ⊗ q` to `v ↦ q · φ(v)`. -/
theorem dualTensorHomEquiv_tmul_apply (φ : Dual ℤ Λ) (q : ℚ) (v : Λ) :
    haveI := Module.Finite.of_basis s.basis
    haveI := Module.Free.of_basis s.basis
    dualTensorHomEquiv ℤ Λ ℚ (φ ⊗ₜ[ℤ] q) v = q * φ v := by
  rw [dualTensorHomEquiv, LinearEquiv.ofBijective_apply, dualTensorHom_apply, zsmul_eq_mul,
    mul_comm]

omit [DecidableEq I] in
/-- The isomorphism `Λ* ⊗ ℚ ≃ Hom_ℤ(Λ, ℚ)` is the natural map `dualTensorHom`, which is therefore
bijective: `Λ` has the finite basis `s.basis`. -/
theorem dualTensorHomEquiv_toLinearMap :
    haveI := Module.Finite.of_basis s.basis
    haveI := Module.Free.of_basis s.basis
    (dualTensorHomEquiv ℤ Λ ℚ).toLinearMap = dualTensorHom ℤ Λ ℚ ∧
      Function.Bijective (dualTensorHom ℤ Λ ℚ) :=
  have := Module.Finite.of_basis s.basis
  have := Module.Free.of_basis s.basis
  ⟨rfl, (dualTensorHomEquiv ℤ Λ ℚ).bijective⟩

omit [DecidableEq I] in
/-- Under the natural isomorphism `Λ* ⊗ ℚ ≃ Hom_ℤ(Λ, ℚ)`, the printed `f_i = e_i* ⊗ d_i⁻¹` goes
to `quasidual i`. -/
theorem dualTensorHomEquiv_printedQuasidual (i : I) :
    haveI := Module.Finite.of_basis s.basis
    haveI := Module.Free.of_basis s.basis
    dualTensorHomEquiv ℤ Λ ℚ (s.printedQuasidual i) = s.quasidual i := by
  ext v
  rw [printedQuasidual, s.dualTensorHomEquiv_tmul_apply]
  simp only [quasidual, LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
    algebraMap_int_eq, eq_intCast, smul_eq_mul]

/-- The quasidual vector `f_i` takes the value `d_i⁻¹` on `e_i` and `0` on the other basis
vectors. -/
theorem quasidual_apply_basis (i j : I) :
    s.quasidual i (s.basis j) = if i = j then (s.d i : ℚ)⁻¹ else 0 := by
  simp only [quasidual, LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h₁ h₂ h₂
  · simp
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · simp

/-- The quasidual vector `f_i` takes the value `δ_ij / d_i` on `e_j`. -/
theorem quasidual_apply_basis_eq_div (i j : I) :
    s.quasidual i (s.basis j) = (if i = j then (1 : ℚ) else 0) / s.d i := by
  rw [quasidual_apply_basis]
  split_ifs <;> simp

/-- The basis vector `quasidualBasis i`, as an element of `Hom_ℤ(Λ, ℚ)`, is `quasidual i`. -/
theorem coe_quasidualBasis (i : I) : (s.quasidualBasis i : Λ →ₗ[ℤ] ℚ) = s.quasidual i :=
  congrArg Subtype.val (Basis.span_apply _ i)

omit [DecidableEq I] in
/-- The natural isomorphism `Λ* ⊗ ℚ ≃ Hom_ℤ(Λ, ℚ)` carries the printed `Λ°` onto
`quasidualLattice`. -/
theorem map_printedQuasidualLattice :
    haveI := Module.Finite.of_basis s.basis
    haveI := Module.Free.of_basis s.basis
    s.printedQuasidualLattice.map (dualTensorHomEquiv ℤ Λ ℚ).toLinearMap = s.quasidualLattice := by
  have := Module.Finite.of_basis s.basis
  have := Module.Free.of_basis s.basis
  have h : ⇑(dualTensorHomEquiv ℤ Λ ℚ).toLinearMap ∘ s.printedQuasidual = s.quasidual :=
    funext s.dualTensorHomEquiv_printedQuasidual
  refine (Submodule.map_span (dualTensorHomEquiv ℤ Λ ℚ).toLinearMap _).trans ?_
  rw [← Set.range_comp, h]
  rfl

omit [DecidableEq I] in
/-- An element of `Λ* ⊗ ℚ` lies in the printed `Λ°` exactly when its image in `Hom_ℤ(Λ, ℚ)` lies
in `quasidualLattice`. -/
theorem mem_printedQuasidualLattice_iff (x : Dual ℤ Λ ⊗[ℤ] ℚ) :
    haveI := Module.Finite.of_basis s.basis
    haveI := Module.Free.of_basis s.basis
    x ∈ s.printedQuasidualLattice ↔ dualTensorHomEquiv ℤ Λ ℚ x ∈ s.quasidualLattice := by
  have := Module.Finite.of_basis s.basis
  have := Module.Free.of_basis s.basis
  rw [← s.map_printedQuasidualLattice]
  constructor
  · intro hx
    exact Submodule.mem_map_of_mem hx
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = x := (dualTensorHomEquiv ℤ Λ ℚ).injective hxy
    exact hyx ▸ hy

/-- The quasidual vectors `f_i` are linearly independent over `ℤ`. -/
theorem linearIndependent_quasidual : LinearIndependent ℤ s.quasidual := by
  have h := s.quasidualBasis.linearIndependent.map' _ (Submodule.ker_subtype s.quasidualLattice)
  convert h using 1
  · funext i
    exact (s.coe_quasidualBasis i).symm
  all_goals rfl

/-- The printed `f_i` are linearly independent over `ℤ`. -/
theorem linearIndependent_printedQuasidual : LinearIndependent ℤ s.printedQuasidual := by
  have := Module.Finite.of_basis s.basis
  have := Module.Free.of_basis s.basis
  refine LinearIndependent.of_comp (dualTensorHomEquiv ℤ Λ ℚ).toLinearMap ?_
  convert s.linearIndependent_quasidual using 1
  · funext i
    exact s.dualTensorHomEquiv_printedQuasidual i
  all_goals rfl

/-- The printed basis `{f_i}` of the printed `Λ°`. -/
def printedQuasidualBasis : Basis I ℤ s.printedQuasidualLattice :=
  Basis.span s.linearIndependent_printedQuasidual

/-- The printed basis vector `f_i`, as an element of `Λ* ⊗ ℚ`, is `e_i* ⊗ d_i⁻¹`. -/
theorem coe_printedQuasidualBasis (i : I) :
    (s.printedQuasidualBasis i : Dual ℤ Λ ⊗[ℤ] ℚ) = s.printedQuasidual i :=
  congrArg Subtype.val (Basis.span_apply _ i)

/-- The printed `Λ° ⊂ Λ* ⊗ ℚ` is isomorphic to `quasidualLattice` by the restriction of the natural
isomorphism `Λ* ⊗ ℚ ≃ Hom_ℤ(Λ, ℚ)`. -/
def printedQuasidualLatticeEquiv : s.printedQuasidualLattice ≃ₗ[ℤ] s.quasidualLattice :=
  haveI := Module.Finite.of_basis s.basis
  haveI := Module.Free.of_basis s.basis
  ((dualTensorHomEquiv ℤ Λ ℚ).submoduleMap s.printedQuasidualLattice).trans
    (LinearEquiv.ofEq _ _ s.map_printedQuasidualLattice)

omit [DecidableEq I] in
/-- The isomorphism of the two lattices `Λ°` is the natural map `Λ* ⊗ ℚ → Hom_ℤ(Λ, ℚ)` on
elements. -/
theorem coe_printedQuasidualLatticeEquiv_apply (x : s.printedQuasidualLattice) :
    haveI := Module.Finite.of_basis s.basis
    haveI := Module.Free.of_basis s.basis
    (s.printedQuasidualLatticeEquiv x : Λ →ₗ[ℤ] ℚ) = dualTensorHomEquiv ℤ Λ ℚ x :=
  rfl

/-- The isomorphism of the two lattices `Λ°` sends the printed basis vector `f_i` to
`quasidualBasis i`. -/
theorem printedQuasidualLatticeEquiv_printedQuasidualBasis (i : I) :
    s.printedQuasidualLatticeEquiv (s.printedQuasidualBasis i) = s.quasidualBasis i := by
  have := Module.Finite.of_basis s.basis
  have := Module.Free.of_basis s.basis
  apply Subtype.ext
  refine (s.coe_printedQuasidualLatticeEquiv_apply _).trans ?_
  refine Eq.trans ?_ (s.coe_quasidualBasis i).symm
  refine Eq.trans ?_ (s.dualTensorHomEquiv_printedQuasidual i)
  exact congrArg (dualTensorHomEquiv ℤ Λ ℚ) (s.coe_printedQuasidualBasis i)

/-- Carried along the isomorphism of the two lattices `Λ°`, the printed basis `{f_i}` is
`quasidualBasis`. -/
theorem printedQuasidualBasis_map :
    s.printedQuasidualBasis.map s.printedQuasidualLatticeEquiv = s.quasidualBasis :=
  Basis.eq_of_apply_eq fun i =>
    (Basis.map_apply _ _ i).trans (s.printedQuasidualLatticeEquiv_printedQuasidualBasis i)

end ClusterEnsemble.LatticeSeed

end
