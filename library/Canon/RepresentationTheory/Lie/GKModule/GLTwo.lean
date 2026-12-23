import Canon.RepresentationTheory.Lie.GKModule
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

open MvPolynomial MeasureTheory

namespace Matrix.GeneralLinearGroup

/-- The substitution `φ(x, y) ↦ φ(ax + cy, bx + dy)` of `g = [[a, b], [c, d]] ∈ GL(2, ℂ)` on
`ℂ[x, y]` (`x = X 0`, `y = X 1`).
See more: jacquet-langlands-gl2, p. 116-117, unnumbered, within the proof of Theorem 6.3.
Catalogue: nt-con-irreducible-representations-of-su-2-realized-on-binary-forms. -/
def binaryFormSubst (g : GL (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval ![C (g.1 0 0) * X 0 + C (g.1 1 0) * X 1, C (g.1 0 1) * X 0 + C (g.1 1 1) * X 1]

/-- `ρ_n`: `GL(2, ℂ)` acting on the space `V_n` of binary forms of degree `n` by linear
substitution of the variables (`binaryFormSubst g`), for `g = [[a, b], [c, d]]`.
See more: jacquet-langlands-gl2, p. 116-117, unnumbered, within the proof of Theorem 6.3.
Catalogue: nt-con-irreducible-representations-of-su-2-realized-on-binary-forms. -/
def binaryFormRep (n : ℕ) :
    Representation ℂ (GL (Fin 2) ℂ) (homogeneousSubmodule (Fin 2) ℂ n) where
  toFun g := (binaryFormSubst g).toLinearMap.restrict fun p hp => by
    show IsHomogeneous (binaryFormSubst g p) n
    rw [binaryFormSubst, ← one_mul n]
    exact ((mem_homogeneousSubmodule n p).mp hp).aeval _ fun i => by
      fin_cases i <;> exact ((isHomogeneous_X ℂ 0).C_mul _).add ((isHomogeneous_X ℂ 1).C_mul _)
  map_one' := LinearMap.ext fun p => Subtype.ext <| by
    show binaryFormSubst 1 p = p
    rw [show binaryFormSubst 1 = AlgHom.id ℂ _ from
      algHom_ext fun i => by fin_cases i <;> simp [binaryFormSubst]]
    rfl
  map_mul' g h := LinearMap.ext fun p => Subtype.ext <| by
    show binaryFormSubst (g * h) p = binaryFormSubst g (binaryFormSubst h p)
    rw [show binaryFormSubst (g * h) = (binaryFormSubst g).comp (binaryFormSubst h) from
      algHom_ext fun i => by
        fin_cases i <;> simp [binaryFormSubst, Matrix.mul_apply, Fin.sum_univ_two] <;> ring]
    rfl

/-- The `k`-th coordinate `φ_k` of `φ = Σ_k φ_k x^{n/2+k} y^{n/2−k} ∈ V_n`, indexed by
`j = n/2 + k`: the coefficient of `x^j y^{n−j}`.
See more: jacquet-langlands-gl2, p. 116-117, unnumbered, within the proof of Theorem 6.3.
Catalogue: nt-con-irreducible-representations-of-su-2-realized-on-binary-forms. -/
def binaryFormCoord (n : ℕ) (j : Fin (n + 1)) : homogeneousSubmodule (Fin 2) ℂ n →ₗ[ℂ] ℂ :=
  (lcoeff ℂ (Finsupp.single 0 (j : ℕ) + Finsupp.single 1 (n - j))).comp
    (homogeneousSubmodule (Fin 2) ℂ n).subtype

/-- The `k`-th dual coordinate `φ̃_k = φ̃(x^{n/2+k} y^{n/2−k})` of `φ̃ ∈ Ṽ_n`, indexed by
`j = n/2 + k`, so that `⟨φ, φ̃⟩ = Σ_k φ_k φ̃_k`.
See more: jacquet-langlands-gl2, p. 116-117, unnumbered, within the proof of Theorem 6.3.
Catalogue: nt-con-irreducible-representations-of-su-2-realized-on-binary-forms. -/
def binaryFormDualCoord (n : ℕ) (j : Fin (n + 1)) :
    Module.Dual ℂ (homogeneousSubmodule (Fin 2) ℂ n) →ₗ[ℂ] ℂ :=
  Module.Dual.eval ℂ _ ⟨X 0 ^ (j : ℕ) * X 1 ^ (n - j), by
    have h := (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) j).mul
      (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) (n - j))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.2)] at h⟩

end Matrix.GeneralLinearGroup

namespace AutomorphicForm

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K]

/-- The `(τ₁, τ₂)`-matrix-coefficient (`K`-type) projection of `f : G → ℂ` along `ι : K →* G`,
`f_{τ₁,τ₂}(x) = ∫_K ∫_K deg(τ₁) deg(τ₂) tr(τ₁(k₁)) f(k₁⁻¹ x k₂⁻¹) tr(τ₂(k₂)) dk₂ dk₁`
for `τ₁, τ₂ ∈ K̂` (`dk` the normalised Haar measure; `f = Σ_{τ₁,τ₂} f_{τ₁,τ₂}`).
See more: arthur-intro-trace-formula, §20, p. 117, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 117.
Catalogue: nt-con-the-1-2-matrix-coefficient-projection-f-1-2-of-f. -/
def kTypeProjection (ι : K →* G) (dk : Measure K) (τ₁ τ₂ : UnitaryDual K) (f : G → ℂ) (x : G) :
    ℂ :=
  Quotient.lift₂ (fun σ₁ σ₂ : ContinuousIrrep K => ∫ k₁, ∫ k₂, (σ₁.n : ℂ) * σ₂.n *
      LinearMap.trace ℂ _ (σ₁.rep k₁) * f (ι k₁⁻¹ * x * ι k₂⁻¹) *
        LinearMap.trace ℂ _ (σ₂.rep k₂) ∂dk ∂dk)
    (fun σ₁ σ₂ τ₁ τ₂ h₁ h₂ => by
      obtain ⟨e₁⟩ : Nonempty (σ₁.rep.Equiv τ₁.rep) := h₁
      obtain ⟨e₂⟩ : Nonempty (σ₂.rep.Equiv τ₂.rep) := h₂
      have hn : ∀ {σ τ : ContinuousIrrep K}, σ.rep.Equiv τ.rep → σ.n = τ.n := fun e => by
        simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq
      have ht : ∀ {σ τ : ContinuousIrrep K} (e : σ.rep.Equiv τ.rep) (k : K),
          LinearMap.trace ℂ _ (σ.rep k) = LinearMap.trace ℂ _ (τ.rep k) := fun {σ τ} e k => by
        rw [← LinearMap.trace_conj' (σ.rep k) e.toLinearEquiv]
        refine congrArg (LinearMap.trace ℂ _) (LinearMap.ext fun v => ?_)
        rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
        exact (LinearMap.congr_fun (e.1.2 k) (e.toLinearEquiv.symm v)).trans
          (congrArg (τ.rep k) (e.toLinearEquiv.apply_symm_apply v))
      simp only [ht e₁, ht e₂, hn e₁, hn e₂]) τ₁ τ₂

end AutomorphicForm
