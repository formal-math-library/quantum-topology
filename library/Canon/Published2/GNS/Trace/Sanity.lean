import Canon.Lemmas.VonNeumann.TypeIIOneTrace
import Canon.Published2.GNS.Sanity
import Canon.Published2.GNS.Trace
import Canon.Subfactor.Witnesses.GroupVonNeumann

/-!
# Tests for the Hilbert space of a finite von Neumann algebra
-/

namespace Published2.TraceGNSTest

open scoped InnerProductSpace
open GroupVonNeumann MulOpposite

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} (h : M.IsTrace τ)

/-- Every weakly continuous tracial state of the von Neumann algebra
(`VonNeumannAlgebra.IsTracialState`) is one of these. -/
theorem exists_ofIsTrace_eq {σ : M.toStarSubalgebra →ₗ[ℂ] ℂ} (hσ : M.IsTracialState σ) :
    ∃ (τ : (H →L[ℂ] H) → ℂ) (h : M.IsTrace τ), (TracialState.ofIsTrace h).toLinearMap = σ := by
  obtain ⟨τ, h, hτ⟩ := hσ.exists_isTrace
  exact ⟨τ, h, LinearMap.ext hτ⟩

/-- The inner products are the values of the trace. -/
theorem inner_toL2 (x y : M.toStarSubalgebra) :
    ⟪(TracialState.ofIsTrace h).toL2 x, (TracialState.ofIsTrace h).toL2 y⟫_ℂ =
      τ (star (x : H →L[ℂ] H) * y) :=
  AdmissibleFunctional.inner_toL2 _ x y

/-- The algebra embeds in its Hilbert space, and acts faithfully on it. -/
theorem injective : Function.Injective (TracialState.ofIsTrace h).toL2 ∧
    Function.Injective (TracialState.ofIsTrace h).leftMul :=
  GNSTest.injective_of_faithful _ fun x hx => Subtype.ext (h.2.2.2 x x.2 hx)

/-- When the trace is the vector functional of a cyclic vector, the algebra is in standard form. -/
theorem exists_unitary_of_cyclic (Ω : H) (hΩ : ∀ x ∈ M, τ x = ⟪Ω, x Ω⟫_ℂ)
    (hd : DenseRange fun x : M.toStarSubalgebra => x.1 Ω) :
    ∃ U : (TracialState.ofIsTrace h).L2 ≃ₗᵢ[ℂ] H,
      (∀ x, U ((TracialState.ofIsTrace h).toL2 x) = x.1 Ω) ∧
      ∀ x ξ, U ((TracialState.ofIsTrace h).leftMul x ξ) = x.1 (U ξ) :=
  GNSTest.exists_unitary (TracialState.ofIsTrace h).toAdmissibleFunctional
    M.toStarSubalgebra.subtype Ω ⟨fun x => (hΩ x x.2).symm, hd⟩

end General

/-! ### Group von Neumann algebras -/

variable (G : Type*) [Group G]

/-- The canonical trace of the group von Neumann algebra of `G`. -/
noncomputable def groupState : TracialState (groupVN (⊤ : Subgroup G)).toStarSubalgebra :=
  .ofIsTrace (isTrace_groupVN ⊤)

/-- The images of the basis vector at the identity are dense. -/
theorem denseRange_delta_one :
    DenseRange fun x : (groupVN (⊤ : Subgroup G)).toStarSubalgebra => x.1 (delta 1) := by
  let v : (groupVN (⊤ : Subgroup G)).toStarSubalgebra →ₗ[ℂ] GroupL2 G :=
    { toFun x := x.1 (delta 1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h : (LinearMap.range v)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    ext g
    have := hf _ ⟨⟨leftRegular G g, leftRegular_mem_groupVN trivial⟩, rfl⟩
    have h₁ : v ⟨leftRegular G g, leftRegular_mem_groupVN trivial⟩ = delta g :=
      (leftRegular_delta g 1).trans (by rw [mul_one])
    rwa [h₁, inner_delta_left] at this
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    ((LinearMap.range v).topologicalClosure_eq_top_iff.2 h)

variable {G}

/-- The left translation by an element of the group, in the group von Neumann algebra. -/
noncomputable def translation (g : G) : (groupVN (⊤ : Subgroup G)).toStarSubalgebra :=
  ⟨leftRegular G g, leftRegular_mem_groupVN trivial⟩

/-- The Hilbert space of the group von Neumann algebra of `G` is the space of square summable
functions on `G`.  The left action is the given one, and the elements of the group act from the
right by right translations. -/
theorem exists_unitary_group : ∃ U : (groupState G).L2 ≃ₗᵢ[ℂ] GroupL2 G,
    (∀ x ξ, U ((groupState G).leftMul x ξ) = x.1 (U ξ)) ∧
      ∀ g ξ, U (((groupState G).rightMul (translation g)).unop ξ) = rightRegular G g⁻¹ (U ξ) := by
  refine (exists_unitary_of_cyclic (isTrace_groupVN (⊤ : Subgroup G)) (delta 1)
    (fun x _ => rfl) (denseRange_delta_one G)).imp fun U hU => ⟨hU.2, fun g ξ => ?_⟩
  refine (groupState G).denseRange_toL2.induction_on ξ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  calc U (((groupState G).rightMul (translation g)).unop ((groupState G).toL2 x))
      = U ((groupState G).toL2 (x * translation g)) :=
        congrArg U ((groupState G).rightMul_toL2 (translation g) x)
    _ = x.1 (leftRegular G g (delta 1)) := hU.1 (x * translation g)
    _ = x.1 (rightRegular G g⁻¹ (delta 1)) := by
      rw [leftRegular_delta, rightRegular_delta, inv_inv, mul_one, one_mul]
    _ = rightRegular G g⁻¹ (x.1 (delta 1)) :=
      congrArg (fun T => T (delta 1)) (mul_rightRegular_of_mem_groupVN x.2 g⁻¹)
    _ = rightRegular G g⁻¹ (U ((groupState G).toL2 x)) :=
      congrArg (rightRegular G g⁻¹) (hU.1 x).symm

end Published2.TraceGNSTest
