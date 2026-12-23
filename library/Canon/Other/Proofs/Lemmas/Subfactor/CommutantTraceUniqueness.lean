import Canon.Other.Proofs.Lemmas.Subfactor.CommutantTrace
import Canon.Other.Proofs.Lemmas.Subfactor.FrameIndex
import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness

/-!
# The trace of the commutant of a subfactor of finite index is unique

For finite index the commutant `N′` is anti-isomorphic, by `T ↦ J T⋆ J`, to the basic construction,
which is a II₁ factor and so has one trace only.

## Main results

* `Canon.Subfactor.eq_of_tracial_commutantL2`
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  (N : Subfactor M)

/-- `J ⟨M, e⟩ J` is contained in the commutant. -/
theorem conjOp_mem_commutantL2 {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.basicConstruction) :
    conjOp T ∈ N.commutantL2 := by
  refine N.mem_commutantL2_of_commute fun a => ?_
  have h := congrArg conjOp (N.commute_rightMul_of_mem_basicConstruction hT (star a))
  have hR : conjOp (rightMul ((star a : N) : M)) = leftMul (a : M) := by
    rw [StarMemClass.coe_star, ← conjOp_leftMul]
    exact ContinuousLinearMap.ext fun ξ => by simp
  rwa [conjOp_mul, conjOp_mul, hR] at h

/-- A normalised, positive, tracial functional on `N′` is the conjugate of the state of any right
frame, carried over by `J · J`. -/
theorem apply_eq_conj_state (F : N.RightFrame) {σ : N.commutantL2 →ₗ[ℂ] ℂ} (hs : σ 1 = 1)
    (hscomm : ∀ a b, σ (a * b) = σ (b * a)) (hspos : ∀ a, 0 ≤ σ (star a * a))
    (T : N.commutantL2) : σ T = conj (F.state (conjOp (T : L2 M →L[ℂ] L2 M))) := by
  let J : F.Carrier → N.commutantL2 := fun z =>
    ⟨conjOp (z : L2 M →L[ℂ] L2 M), N.conjOp_mem_commutantL2 z.2⟩
  let φ : F.Carrier →ₗ[ℂ] ℂ :=
    { toFun := fun z => conj (σ (J z))
      map_add' := fun y z => by
        rw [← map_add, ← map_add]
        exact congrArg (fun S => conj (σ S)) (Subtype.ext (conjOp_add _ _))
      map_smul' := fun c z => by
        rw [RingHom.id_apply, smul_eq_mul, show J (c • z) = conj c • J z from
          Subtype.ext (conjOp_smul _ _), map_smul, smul_eq_mul, map_mul, RCLike.conj_conj] }
  have hJmul : ∀ y z, J (y * z) = J y * J z := fun y z => Subtype.ext (conjOp_mul _ _)
  have hφ : φ = tr := eq_tr_of_tracial φ (fun z => by
      show 0 ≤ conj (σ (J (star z * z)))
      rw [hJmul, show J (star z) = star (J z) from Subtype.ext (conjOp_star _),
        Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 (hspos (J z))).2.symm]
      exact hspos _)
    (by
      show conj (σ (J 1)) = 1
      rw [show J 1 = 1 from Subtype.ext conjOp_one, hs, map_one])
    (fun y z => by
      show conj (σ (J (y * z))) = conj (σ (J (z * y)))
      rw [hJmul, hJmul, hscomm])
  have hT := LinearMap.congr_fun hφ ⟨conjOp (T : L2 M →L[ℂ] L2 M),
    N.conjOp_mem_basicConstruction T.2⟩
  refine Eq.trans ?_ (congrArg conj hT)
  show σ T = conj (conj (σ (J _)))
  rw [RCLike.conj_conj]
  exact congrArg σ (Subtype.ext (ContinuousLinearMap.ext fun ξ => by simp [J]))

/-- For finite index `N′` has at most one normalised, positive, tracial functional. -/
theorem eq_of_tracial_commutantL2 (hN : N.HasFiniteIndex) {τ τ' : N.commutantL2 →ₗ[ℂ] ℂ}
    (h1 : τ 1 = 1) (hcomm : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a, 0 ≤ τ (star a * a))
    (h1' : τ' 1 = 1) (hcomm' : ∀ a b, τ' (a * b) = τ' (b * a))
    (hpos' : ∀ a, 0 ≤ τ' (star a * a)) : τ = τ' := by
  obtain ⟨F, -⟩ := N.exists_rightFrame hN
  exact LinearMap.ext fun T => (N.apply_eq_conj_state F h1 hcomm hpos T).trans
    (N.apply_eq_conj_state F h1' hcomm' hpos' T).symm

end Canon.Subfactor
