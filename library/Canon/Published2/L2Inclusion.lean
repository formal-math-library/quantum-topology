/-
The isometry of L²-spaces induced by a trace-preserving inclusion, and the operators of its elements.
-/
import Canon.Published2.GNS

/-!
# The inclusion of the `L²`-space of a subalgebra

Let `f : N → M` be a `*`-homomorphism of `*`-algebras with tracial states, for example the inclusion of
a von Neumann subalgebra, that carries the trace of `M` to that of `N`.  It extends to an isometry of
the Hilbert space `L²(N)` into `L²(M)`.  Following it by the right multiplication by an element `x` of
`M` gives a bounded operator from `L²(N)` to `L²(M)` that commutes with the left multiplications by the
elements of `N`.

## Main definitions

* `Published2.AdmissibleFunctional.l2Map f h`: the isometry of Hilbert spaces.
* `Published2.TracialState.vectorMap f h x`: the operator of the element `x`.
-/

noncomputable section

namespace Published2

variable {N M : Type*} [Ring N] [StarRing N] [Algebra ℂ N] [StarModule ℂ N]
  [Ring M] [StarRing M] [Algebra ℂ M] [StarModule ℂ M]

namespace AdmissibleFunctional

variable {φ : AdmissibleFunctional N} {ψ : AdmissibleFunctional M} (f : N →⋆ₐ[ℂ] M)
  (h : ∀ n, ψ (f n) = φ n)

include h in
private theorem norm_toL2_apply (n : N) : ‖ψ.toL2 (f n)‖ = ‖φ.toL2 n‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, norm_toL2_sq, norm_toL2_sq,
    ← map_star, ← map_mul, h]

/-- The continuous extension of the map between the classes of the elements. -/
private def l2Extension : φ.L2 →L[ℂ] ψ.L2 :=
  (ψ.toL2 ∘ₗ f.toAlgHom.toLinearMap).extendOfNorm φ.toL2

include h in
private theorem l2Extension_toL2 (n : N) :
    l2Extension f (φ.toL2 n) = ψ.toL2 (f n) :=
  LinearMap.extendOfNorm_eq φ.denseRange_toL2
    ⟨1, fun n => by simpa using (norm_toL2_apply f h n).le⟩ n

/-- The **isometry of `L²`-spaces** of a `*`-homomorphism `f` from `N` to `M` that preserves the
functionals `φ` of `N` and `ψ` of `M`: the isometry of `L²(N, φ)` into `L²(M, ψ)` that sends the class
of `n` to the class of `f n`.  For a subalgebra `N` of `M` it is the inclusion of `L²(N)` in `L²(M)`.

See more: banica-principles-operator-algebras p.301 ; jones-penneys-embedding-theorem-finite p.3
Convention: the sources have a von Neumann subalgebra with the restricted trace and take the closed subspace of `L²(M)` for `L²(N)`; here `L²(N)` is a space of its own. -/
def l2Map : φ.L2 →ₗᵢ[ℂ] ψ.L2 where
  toLinearMap := (l2Extension f).toLinearMap
  norm_map' x := φ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun n => by
    rw [ContinuousLinearMap.coe_coe, l2Extension_toL2 f h, norm_toL2_apply f h]

@[simp]
theorem l2Map_toL2 (n : N) : l2Map f h (φ.toL2 n) = ψ.toL2 (f n) := l2Extension_toL2 f h n

end AdmissibleFunctional

/-- The **operator of an element** `x` of `M` from `L²(N)` to `L²(M)`, for a `*`-homomorphism `f` from
`N` to `M` that preserves the traces: it sends the class of `n` to the class of `f(n) x`.

See more: standard notion (M. Pimsner and S. Popa, Entropy and index for subfactors)
Convention: `x` multiplies on the right, so that the operator commutes with the left multiplications by the elements of `N`. -/
def TracialState.vectorMap {σ : TracialState N} {τ : TracialState M} (f : N →⋆ₐ[ℂ] M)
    (h : ∀ n, τ (f n) = σ n) (x : M) : σ.L2 →L[ℂ] τ.L2 :=
  (τ.rightMul x).unop ∘L (AdmissibleFunctional.l2Map f h).toContinuousLinearMap

end Published2
