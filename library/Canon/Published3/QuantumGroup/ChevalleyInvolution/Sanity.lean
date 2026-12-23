/-
Tests of the Chevalley involution of a quantum group.
-/
import Canon.Published3.QuantumGroup.ChevalleyInvolution
import Canon.Lemmas.QuantumGroup.FunctionAlgebra.SlTwo
import Canon.QuantumGroup.Triangular

/-!
# The Chevalley involution, tested

Its values on the generators determine it; it is an involution, exchanges the positive and the
negative part and reverses the coproduct; on the vector representation of quantum `𝔰𝔩₂` it is
conjugation by the exchange of the two basis vectors, so it is not the identity.
-/

namespace Published3.ChevalleyInvolutionSanity

open _root_.QuantumGroup
open scoped TensorProduct

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ}

/-- `ω` sends `E_i` to `F_i`. -/
theorem chevalleyInvolution_E (i : I) :
    chevalleyInvolution k q R (Uq.E k q R i) = Uq.F k q R i :=
  Uq.chevalleyHom_E i

/-- `ω` sends `F_i` to `E_i`. -/
theorem chevalleyInvolution_F (i : I) :
    chevalleyInvolution k q R (Uq.F k q R i) = Uq.E k q R i :=
  Uq.chevalleyHom_F i

/-- `ω` sends `K_μ` to `K_(-μ)`. -/
theorem chevalleyInvolution_K (μ : Λ) :
    chevalleyInvolution k q R (Uq.K k q R μ) = Uq.K k q R (-μ) :=
  Uq.chevalleyHom_K μ

/-- An algebra map that exchanges the `E_i` and the `F_i` and inverts the `K_μ` is `ω`. -/
theorem eq_chevalleyInvolution (f : Uq k q R →ₐ[k] Uq k q R)
    (hE : ∀ i, f (Uq.E k q R i) = Uq.F k q R i) (hF : ∀ i, f (Uq.F k q R i) = Uq.E k q R i)
    (hK : ∀ μ, f (Uq.K k q R μ) = Uq.K k q R (-μ)) : f = chevalleyInvolution k q R :=
  Uq.hom_ext (fun i => (hE i).trans (chevalleyInvolution_E i).symm)
    (fun i => (hF i).trans (chevalleyInvolution_F i).symm)
    fun μ => (hK μ).trans (chevalleyInvolution_K μ).symm

/-- `ω` is an involution. -/
theorem chevalleyInvolution_chevalleyInvolution (x : Uq k q R) :
    chevalleyInvolution k q R (chevalleyInvolution k q R x) = x :=
  DFunLike.congr_fun (Uq.chevalleyHom_comp_self (k := k) (q := q) (R := R)) x

/-- `ω` maps the positive part `U⁺` onto the negative part `U⁻`. -/
theorem map_posPart :
    (Uq.posPart k q R).map (chevalleyInvolution k q R : Uq k q R →ₐ[k] Uq k q R) =
      Uq.negPart k q R := by
  rw [Uq.posPart, Uq.negPart, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg (fun f => Algebra.adjoin k (Set.range f)) (funext fun i => chevalleyInvolution_E i)

/-- `ω` reverses the coproduct: `Δ (ω x)` is `ω ⊗ ω` of `Δ x` with its factors exchanged. -/
theorem comul_chevalleyInvolution (x : Uq k q R) :
    Uq.comul k q R (chevalleyInvolution k q R x) =
      Algebra.TensorProduct.comm k (Uq k q R) (Uq k q R)
        (Algebra.TensorProduct.map (chevalleyInvolution k q R : Uq k q R →ₐ[k] Uq k q R)
          (chevalleyInvolution k q R : Uq k q R →ₐ[k] Uq k q R) (Uq.comul k q R x)) := by
  have h : (Uq.comul k q R).comp (chevalleyInvolution k q R : Uq k q R →ₐ[k] Uq k q R) =
      ((Algebra.TensorProduct.comm k (Uq k q R) (Uq k q R) : _ →ₐ[k] _).comp
        (Algebra.TensorProduct.map (chevalleyInvolution k q R : Uq k q R →ₐ[k] Uq k q R)
          (chevalleyInvolution k q R : Uq k q R →ₐ[k] Uq k q R))).comp (Uq.comul k q R) := by
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_ <;>
      simp [chevalleyInvolution_E, chevalleyInvolution_F, chevalleyInvolution_K, add_comm]
  exact DFunLike.congr_fun h x

variable (q) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- On the vector representation of quantum `𝔰𝔩₂` by `2 × 2` matrices, `ω` exchanges the two basis
vectors. -/
theorem matrixRep_chevalleyInvolution
    (x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) :
    SlTwoVector.matrixRep q hq (chevalleyInvolution k q _ x) =
      (SlTwoVector.matrixRep q hq x).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) := by
  have h : (SlTwoVector.matrixRep q hq).comp
      (chevalleyInvolution k q (RootDatum.rootLattice (CartanDatum.typeA 1)) : _ →ₐ[k] _) =
      (Matrix.reindexAlgEquiv k k (Equiv.swap (0 : Fin 2) 1) : _ →ₐ[k] _).comp
        (SlTwoVector.matrixRep q hq) := by
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_ <;> ext a b <;>
      fin_cases a <;> fin_cases b <;>
      simp [chevalleyInvolution_E, chevalleyInvolution_F, chevalleyInvolution_K,
        SlTwoVector.matrixRep_E, SlTwoVector.matrixRep_F, SlTwoVector.matrixRep_K]
  exact DFunLike.congr_fun h x

include hq in
/-- For quantum `𝔰𝔩₂` at a parameter that is not a root of unity, `ω` moves the generator `E`. -/
theorem chevalleyInvolution_ne (i : Fin 1) :
    chevalleyInvolution k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (Uq.E k q _ i) ≠
      Uq.E k q _ i := by
  intro h
  have h1 := congrArg (SlTwoVector.matrixRep q hq) h
  rw [chevalleyInvolution_E, SlTwoVector.matrixRep_E, SlTwoVector.matrixRep_F] at h1
  exact one_ne_zero (congrFun (congrFun h1 1) 0)

end Published3.ChevalleyInvolutionSanity
