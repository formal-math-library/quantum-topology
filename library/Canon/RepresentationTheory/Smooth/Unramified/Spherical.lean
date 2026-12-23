import Canon.AlgebraicGeometry.Shimura.IntegralModel
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Canon.RepresentationTheory.Smooth.SLTwo.UnramifiedPrincipalSeries
import Mathlib.LinearAlgebra.Trace

universe u v w

open Filter Topology

namespace Representation

variable {G : Type u} [Group G] [TopologicalSpace G] {Ω : Type v} [Field Ω] {V : Type w}
  [AddCommGroup V] [Module Ω V] (ρ : Representation Ω G V) (K : Subgroup G)

/-- The operator `π(f)` of `f ∈ C_c^∞(G//K)` on `V^K`: `π(f) v = ∫_G f(g) π(g) v dg`, for the Haar
measure with `vol(K) = 1`, which is the sum `Σ_{yK ∈ G/K} f(y) π(y) v`. The summand depends only on
the coset `yK`, because `f` is right `K`-invariant and `v` is `K`-fixed. The sum lies in `V^K`
because `f` is left `K`-invariant.
See more: getz-hahn, §9.1, unnumbered.
Catalogue: nt-def-hecke-character-satake-spherical-character-of-an-unramified. -/
noncomputable def sphericalHeckeOperator (f : K.sphericalHeckeAlgebra Ω) :
    Module.End Ω (Representation.invariants (ρ.comp K.subtype)) :=
  LinearMap.codRestrict _ (∑ᶠ y : G ⧸ K, Quotient.liftOn' y
      (fun g => f.1 g • (ρ g).comp (invariants (ρ.comp K.subtype)).subtype) fun a b h => by
        obtain ⟨-, -, hr⟩ := f.2
        obtain ⟨k, hk, rfl⟩ : ∃ k ∈ K, b = a * k :=
          ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp h, (mul_inv_cancel_left a b).symm⟩
        ext v
        have hv : ρ k v = v := (mem_invariants _ _).1 v.2 ⟨k, hk⟩
        simp only [LinearMap.smul_apply, LinearMap.coe_comp, Submodule.coe_subtype,
          Function.comp_apply, hr k hk, map_mul, Module.End.mul_apply, hv])
    fun v => (mem_invariants _ _).2 fun k => by
      obtain ⟨-, hl, -⟩ := f.2
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← LinearMap.comp_apply]
      refine LinearMap.congr_fun ?_ v
      let e : (invariants (ρ.comp K.subtype) →ₗ[Ω] V) →+ (invariants (ρ.comp K.subtype) →ₗ[Ω] V) :=
        { toFun := (ρ k).comp, map_zero' := LinearMap.comp_zero _
          map_add' := fun A B => LinearMap.comp_add A B (ρ k) }
      have he : Function.Injective e := fun A B h => LinearMap.ext fun x => by
          have h' : ρ (k : G) (A x) = ρ (k : G) (B x) := LinearMap.congr_fun h x
          simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Module.End.one_apply] using congrArg (ρ (k : G)⁻¹) h'
      refine (AddMonoidHom.map_finsum_of_injective _ he _).trans
        (Eq.trans ?_ (finsum_comp_equiv (MulAction.toPerm (k : G))))
      refine finsum_congr fun y => Quotient.inductionOn' y fun g => ?_
      ext w
      change ρ k (f.1 g • ρ g w) = f.1 (k * g) • ρ (k * g) w
      rw [hl k k.2, map_smul, map_mul, Module.End.mul_apply]

/-- The Hecke character of `ρ` at level `K`: `f ↦ tr π(f)` on `C_c^∞(G//K)`, the trace of `π(f)`
on `V^K`. For `π` unramified, `π(f)` acts on `V^K` by a scalar, and this trace is that scalar. On
`V`, `π(f) = π(f) e_K` maps `V` into `V^K` and is not a scalar when `V ≠ V^K`; the trace of the
finite-rank operator `π(f)` on `V` equals this trace.
See more: getz-hahn, §9.1, unnumbered.
Catalogue: nt-def-hecke-character-satake-spherical-character-of-an-unramified. -/
noncomputable def sphericalHeckeCharacter (f : K.sphericalHeckeAlgebra Ω) : Ω :=
  LinearMap.trace Ω _ (ρ.sphericalHeckeOperator K f)

end Representation

section JordanDecomposition

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- `u` is topologically unipotent (for the prime `p`): `lim_{n → ∞} u^{p^n} = 1`.
See more: clay-harmonic-analysis-trace-formula, §7.1, unnumbered.
Catalogue: nt-def-topological-jordan-decomposition. -/
def IsTopologicallyUnipotent (p : ℕ) (u : G) : Prop :=
  Tendsto (fun n : ℕ => u ^ p ^ n) atTop (𝓝 1)

/-- A topological Jordan decomposition `γ = γ_s γ_u = γ_u γ_s` of `γ`: `γ_s` of finite order prime
to `p`, and `γ_u` topologically unipotent. Such a decomposition exists, and is unique, for `γ` in a
compact subgroup (`p` the residue characteristic).
See more: clay-harmonic-analysis-trace-formula, §7.1, unnumbered.
Catalogue: nt-def-topological-jordan-decomposition. -/
structure TopologicalJordanDecomposition (p : ℕ) (γ : G) where
  /-- The semisimple part `γ_s`. -/
  semisimplePart : G
  /-- The topologically unipotent part `γ_u`. -/
  unipotentPart : G
  /-- `γ = γ_s γ_u`. -/
  mul_eq : semisimplePart * unipotentPart = γ
  /-- `γ_s γ_u = γ_u γ_s`. -/
  commute : Commute semisimplePart unipotentPart
  /-- `γ_s` has finite order. -/
  isOfFinOrder : IsOfFinOrder semisimplePart
  /-- The order of `γ_s` is prime to `p`. -/
  coprime : (orderOf semisimplePart).Coprime p
  /-- `γ_u` is topologically unipotent. -/
  isTopologicallyUnipotent : IsTopologicallyUnipotent p unipotentPart

end JordanDecomposition

namespace Matrix.SpecialLinearGroup

variable (k : Type*) [NormedField k]

/-- `(I_s)_N = I_s / I_s(N)`, the Jacquet module of `I_s` for `N`. -/
local notation "Jac[" s "]" => principalSeriesSpace k s ⧸ Representation.degenerateSubspace
  (MonoidHom.comp (principalSeries k s) (Subgroup.subtype (MonoidHom.range (upperUnipotentHom k))))

/-- `ψ_1 ∈ (I_s)_N`: the image of `φ_1 ∈ I_s^B` under the canonical projection `I_s → (I_s)_N`.
See more: casselman-admissible-representations, §9.4, unnumbered.
Catalogue: nt-not-the-images-1-w-of-1-w-in-is-n. -/
noncomputable def jacquetImageOne (s : ℂ) (h : iwahoriVectorOne k s ∈ principalSeriesSpace k s) :
    Jac[s] :=
  Submodule.Quotient.mk ⟨_, h⟩

/-- `ψ_w ∈ (I_s)_N`: the image of `φ_w ∈ I_s^B` under the canonical projection `I_s → (I_s)_N`.
See more: casselman-admissible-representations, §9.4, unnumbered.
Catalogue: nt-not-the-images-1-w-of-1-w-in-is-n. -/
noncomputable def jacquetImageW (s : ℂ) (h : iwahoriVectorW k s ∈ principalSeriesSpace k s) :
    Jac[s] :=
  Submodule.Quotient.mk ⟨_, h⟩

end Matrix.SpecialLinearGroup
