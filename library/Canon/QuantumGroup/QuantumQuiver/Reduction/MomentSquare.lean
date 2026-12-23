/-
Quantum Frobenius on functions and the commutative square of the two moment maps.
-/
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus
import Canon.QuantumGroup.QuantumQuiver.MomentMap

/-!
# The square of the two moment maps

Quantum Frobenius embeds the functions on `GL_N` in the reflection equation algebra `O_q(GL_N)`, as
the matrix of `ℓ`-th powers and its inverse.  At each vertex of a quiver the classical moment map is
a homomorphism out of the one algebra and the quantum moment map one out of the other.

## Main definitions

* `QuantumGroup.reflectionFrobenius hℓ hℓ1 hq N`: the embedding of `O(GL_N)` in `O_q(GL_N)`.
* `QuantumGroup.IntertwinesMomentMaps hℓ hℓ1 hq hφ hi`: the map `φ` is equivariant, and the two
  moment maps, this embedding and `φ` form a commutative square.
-/

noncomputable section

universe u v

namespace QuantumGroup

open Module.GeneralLinearBasis SourceTargetQuiver QuiverFrobenius

/-- The matrix of the coordinate functions on `GL_N`. -/
def glGen (N : ℕ) : Matrix (Fin N) (Fin N) (CoordRing ℂ N) :=
  (genericMat ℂ N false).map (Ideal.Quotient.mk _)

/-- Homomorphisms out of `O(GL_N)` that agree on the coordinate matrix are equal. -/
theorem algHom_ext_glGen {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {f g : CoordRing ℂ N →ₐ[ℂ] A}
    (h : (glGen N).map f = (glGen N).map g) : f = g := by
  let U := points ℂ N (CoordRing ℂ N) (AlgHom.id ℂ _)
  have hU : U.val.map f = U.val.map g := h
  have hinv : U.inv.map f = U.inv.map g := by
    refine left_inv_eq_right_inv (a := U.val.map f) ?_ ?_
    · rw [← Matrix.map_mul, U.inv_val]
      exact Matrix.map_one _ (map_zero f) (map_one f)
    · rw [hU, ← Matrix.map_mul, U.val_inv]
      exact Matrix.map_one _ (map_zero g) (map_one g)
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext ?_)
  rintro ⟨c, i, j⟩
  cases c
  · exact congrFun (congrFun hU i) j
  · exact congrFun (congrFun hinv i) j

section Frobenius

variable {q : ℂˣ} {ℓ : ℕ}

/-- The matrix of `ℓ`-th powers is the value at the coordinate matrix of a homomorphism from
`O(GL_N)` to the centre. -/
theorem exists_centralHom (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (N : ℕ) :
    ∃ f : CoordRing ℂ N →ₐ[ℂ] Subalgebra.center ℂ (ReflectionAlgebra q N),
      (glGen N).map ((Subalgebra.center ℂ (ReflectionAlgebra q N)).val.comp f) =
        reflectionCoeff q N ℓ := by
  let Z := Subalgebra.center ℂ (ReflectionAlgebra q N)
  have hc := fun i j => reflectionCoeff_mem_center (q := q) (N := N) hq hℓ hℓ1 i j
  have h₁ := reflectionCoeff_mul_inv (N := N) hq hℓ hℓ1
  have h₂ := reflectionCoeffInv_mul (N := N) hq hℓ hℓ1
  have hc' : ∀ i j, reflectionCoeffInv q N ℓ i j ∈ Z := fun i j =>
    Subalgebra.mem_center_iff.2 fun a =>
      (commute_inverse_entry h₁ h₂ (fun i j => Subalgebra.mem_center_iff.1 (hc i j) a) i j).eq
  let C : Matrix (Fin N) (Fin N) Z := Matrix.of fun i j => ⟨_, hc i j⟩
  let C' : Matrix (Fin N) (Fin N) Z := Matrix.of fun i j => ⟨_, hc' i j⟩
  have hC : C * C' = 1 := Matrix.ext fun i j => Subtype.ext (by
    have := congrFun (congrFun h₁ i) j
    simpa [C, C', Matrix.mul_apply, Matrix.one_apply, apply_ite] using this)
  let U : (Matrix (Fin N) (Fin N) Z)ˣ := ⟨C, C', hC, mul_eq_one_comm.1 hC⟩
  exact ⟨(points ℂ N Z).symm U, congrArg (fun V : (Matrix (Fin N) (Fin N) Z)ˣ => V.val.map Z.val)
    ((points ℂ N Z).apply_symm_apply U)⟩

/-- The homomorphism `i` out of `O(GL_N)` **gives the coaction on the `ℓ`-th powers** of a quantum
plane: if a row `z` with `z_j z_l = q z_l z_j` for `j < l` is crossed by the braiding with a copy
`A` of the generating matrix of the reflection equation algebra, then the entries of `z A` have the
`ℓ`-th powers `((z A)_j)^ℓ = Σ_k z_k^ℓ i(x_kj)`. -/
def _root_.Supplements.IsPowerCoaction (q : ℂˣ) (ℓ : ℕ) {N : ℕ}
    (i : CoordRing ℂ N →ₐ[ℂ] ReflectionAlgebra q N) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra ℂ B] (z : Matrix (Fin 1) (Fin N) B)
    (f : ReflectionAlgebra q N →ₐ[ℂ] B), IsPlane q z → IsCross q false z ((reflGen q N).map f) →
    ∀ j, (z * (reflGen q N).map f) 0 j ^ ℓ = ∑ k, z 0 k ^ ℓ * f (i (glGen N k j))

/-- Exactly one homomorphism from `O(GL_N)` to the reflection equation algebra gives the coaction on
the `ℓ`-th powers of a quantum plane. -/
theorem existsUnique_reflectionFrobenius (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (N : ℕ) :
    ∃! i : CoordRing ℂ N →ₐ[ℂ] ReflectionAlgebra q N, Supplements.IsPowerCoaction q ℓ i := by
  obtain ⟨f, hf⟩ := exists_centralHom hℓ hℓ1 hq N
  refine ⟨_, fun B _ _ z g hz hg j => (row_mul_pow hq hℓ hℓ1 hz g hg j).trans ?_, fun g hg =>
    algHom_ext_glGen ((IsPowerMatrix.eq_reflectionCoeff hℓ1 hg).trans hf.symm)⟩
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (z 0 k ^ ℓ * g ·) (congrFun (congrFun hf k) j).symm

/-- **Quantum Frobenius on functions** `i : O(GL_N) ↪ O_q(GL_N)`, at a primitive root of unity `q`
of odd order `ℓ > 1`: the map of co-end algebras that takes `φ ⊗ v` in `V* ⊗ V`, for a
representation `V` of `GL_N`, to `φ ⊗ v` in the co-end term of its pullback `Fr* V`
(`QuantumGroup.ReflectionCoend.reflectionFrobenius_coendMap`).  In matrices: the reflection
equation algebra `O_q(GL_N)` is generated by the entries of a matrix `A` and of its inverse, and
`i` takes the coordinate matrix of `GL_N` to the matrix `C` with `((z A)_j)^ℓ = Σ_i z_i^ℓ C_ij` for
every row `z` of a quantum plane that crosses `A`.

See more: ganev-jordan-safronov p.22
Convention: for `G = GL_N`, given as the only homomorphism with these values; by the theorem named above it is the source's map, which comes from the tensor structure of `Fr*` by adjunction. The co-end algebra of `Rep_q(GL_N)` is formed with the braiding whose R-matrix is that of the reflection equation. -/
def reflectionFrobenius (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (N : ℕ) :
    CoordRing ℂ N →ₐ[ℂ] ReflectionAlgebra q N :=
  (existsUnique_reflectionFrobenius hℓ hℓ1 hq N).choose

end Frobenius

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ}

/-- The square of the two moment maps commutes at the vertex `v`: on the subalgebra `O(GL_(d v))` of
`O_q(GL_(d v))` given by quantum Frobenius, `μ_q` is `μ̃^#` followed by `φ`. -/
def _root_.Supplements.IsMomentSquare {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d) (v : Q.I₀) : Prop :=
  ∃ (μ : CoordRing ℂ (d v) →ₐ[ℂ] FramedLocusRing ℂ Q d)
    (μq : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d),
    (glGen (d v)).map μ = FramedLocusRing.momentMap ℂ Q d v ∧
      (reflGen q (d v)).map μq = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v ∧
        μq.comp (reflectionFrobenius hℓ hℓ1 hq (d v)) = φ.comp μ

/-- The **Frobenius moment map structure** of a quiver, as a property of a central embedding
`φ : O(M_fr(Q, d)°) ↪ D_q(Mat(Q, d))°`: it is `U_q^L(gl_d)`-equivariant, the quantum group acting on
`O(M_fr(Q, d)°)` through quantum Frobenius, and the square of the two moment maps commutes.

See more: ganev-jordan-safronov p.58
Convention: the two properties by which Theorem 5.31 describes its central embedding, the square once for each factor `GL_(d v)`; that they make the pair a Hamiltonian Frobenius Poisson order is a consequence. `μ̃^#` and `μ_q` are the homomorphisms with the values `momentMap` on the generating matrices. -/
def IntertwinesMomentMaps {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    {φ : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    (_hφ : ∀ z a, φ z * a = a * φ z) (_hi : Function.Injective φ) : Prop :=
  IsFrobeniusEquivariant (FramedLocusRing.action Q d)
      (DetLocalizedQuantumQuiverAlgebra.action Q d q) φ ∧
    ∀ v, Supplements.IsMomentSquare hℓ hℓ1 hq φ v

end QuantumGroup

end
