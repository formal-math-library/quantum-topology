import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Basic

namespace LieModule.Cohomology

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- The Lie algebra `q`-cochains `C^q(𝔤, A) = Hom(Λ^q 𝔤, A)`: alternating `R`-multilinear maps in
`q` arguments from `𝔤` to the `𝔤`-module `A`.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-con-chevalley-eilenberg-complex. -/
abbrev cochain (q : ℕ) : Type _ := L [⋀^Fin q]→ₗ[R] M

/-- The action summand `Σ_i (-1)^i x_i · f(x_0, …, x̂_i, …, x_q)` of the Chevalley–Eilenberg
differential.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-con-chevalley-eilenberg-complex. -/
def differentialAction (q : ℕ) :
    cochain R L M q →ₗ[R] MultilinearMap R (fun _ : Fin (q + 1) => L) M where
  toFun f := (AlternatingMap.alternatizeUncurryFin
    { toFun := fun x => (toEnd R L M x).compAlternatingMap f
      map_add' := fun x y => by
        ext
        simp only [map_add, LinearMap.add_compAlternatingMap, AlternatingMap.add_apply,
          LinearMap.compAlternatingMap_apply, toEnd_apply_apply]
      map_smul' := fun t x => by
        ext
        simp only [map_smul, LinearMap.smul_compAlternatingMap, AlternatingMap.smul_apply,
          LinearMap.compAlternatingMap_apply, toEnd_apply_apply, RingHom.id_apply] }
    ).toMultilinearMap
  map_add' f g := by
    ext
    simp only [LinearMap.compAlternatingMap_add, AlternatingMap.coe_multilinearMap,
      AlternatingMap.alternatizeUncurryFin_apply, Int.reduceNeg, LinearMap.coe_mk, AddHom.coe_mk,
      AlternatingMap.add_apply, LinearMap.compAlternatingMap_apply, toEnd_apply_apply, smul_add,
      Finset.sum_add_distrib, add_apply]
  map_smul' t f := by
    ext
    simp only [LinearMap.compAlternatingMap_smul, AlternatingMap.coe_multilinearMap,
      AlternatingMap.alternatizeUncurryFin_apply, Int.reduceNeg, LinearMap.coe_mk, AddHom.coe_mk,
      AlternatingMap.smul_apply, LinearMap.compAlternatingMap_apply, toEnd_apply_apply,
      RingHom.id_apply, smul_apply, Finset.smul_sum, smul_comm t]

/-- The bracket summand `Σ_{i<j} (-1)^{i+j} f([x_i, x_j], x_0, …, x̂_i, …, x̂_j, …, x_{n+1})` of
the Chevalley–Eilenberg differential on `C^{n+1}`; the pair `i < j` is `(a, b + 1)` with `a ≤ b`.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-con-chevalley-eilenberg-complex. -/
def differentialBracket (n : ℕ) :
    cochain R L M (n + 1) →ₗ[R] MultilinearMap R (fun _ : Fin (n + 1 + 1) => L) M :=
  ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if a ≤ b then (-1 : ℤ) ^ ((a : ℕ) + b + 1) •
    { toFun := fun f => LinearMap.uncurryMid (M := fun _ => L) a.castSucc
        ((MultilinearMap.curryMidLinearEquiv R (fun _ : Fin (n + 1) => L) M b).symm.toLinearMap ∘ₗ
          LinearMap.llcomp R L L _ (AlternatingMap.toMultilinearMapLM (S := R) ∘ₗ f.curryLeft) ∘ₗ
          (LieAlgebra.ad R L : L →ₗ[R] Module.End R L))
      map_add' := fun f g => by ext; rfl
      map_smul' := fun t f => by ext; rfl } else 0

/-- The Chevalley–Eilenberg differential `d : C^q(𝔤, A) → C^{q+1}(𝔤, A)`,
`(df)(x_0, …, x_q) = Σ_i (-1)^i x_i · f(…, x̂_i, …)`
`  + Σ_{i<j} (-1)^{i+j} f([x_i, x_j], …, x̂_i, …, x̂_j, …)`.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-con-chevalley-eilenberg-complex. -/
def differential : (q : ℕ) → cochain R L M q →ₗ[R] MultilinearMap R (fun _ : Fin (q + 1) => L) M
  | 0 => differentialAction R L M 0
  | n + 1 => differentialAction R L M (n + 1) + differentialBracket R L M n

/-- The `q`-cocycles of a family `S` of subspaces `S q ≤ C^q(𝔤, A)` (a subcomplex): `f ∈ S q` with
`d f = 0`.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-def-lie-algebra-cohomology. -/
def cocycles (S : ∀ q, Submodule R (cochain R L M q)) (q : ℕ) : Submodule R (cochain R L M q) :=
  S q ⊓ LinearMap.ker (differential R L M q)

/-- The `q`-coboundaries of a subcomplex `S`: `d g` for `g ∈ S (q - 1)`; none in degree `0`.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-def-lie-algebra-cohomology. -/
def coboundaries (S : ∀ q, Submodule R (cochain R L M q)) : ∀ q, Submodule R (cochain R L M q)
  | 0 => ⊥
  | n + 1 => S (n + 1) ⊓
      ((S n).map (differential R L M n)).comap (AlternatingMap.toMultilinearMapLM (S := R))

/-- The `q`-th cohomology of a subcomplex `S` of `C^•(𝔤, A)`: cocycles modulo coboundaries.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-def-lie-algebra-cohomology. -/
abbrev cohomologyOf (S : ∀ q, Submodule R (cochain R L M q)) (q : ℕ) : Type _ :=
  ↥(cocycles R L M S q) ⧸ (coboundaries R L M S q).comap (cocycles R L M S q).subtype

/-- The relative cochains `C^q(𝔤, 𝔨, A) = {f : ι_x f = θ_x f = 0 for x ∈ 𝔨}`: `f` vanishes when an
argument lies in `𝔨`, and `x · f(z) = Σ_i f(z_1, …, [x, z_i], …, z_q)` for `x ∈ 𝔨`.
See more: getz-hahn, §15.5, unnumbered (eq. 15.5.1, 15.5.2).
Catalogue: nt-con-relative-lie-algebra-cochain-complex. -/
def relCochain (𝔨 : LieSubalgebra R L) (q : ℕ) : Submodule R (cochain R L M q) where
  carrier := {f | (∀ (z : Fin q → L) (i : Fin q), z i ∈ 𝔨 → f z = 0) ∧
    ∀ x ∈ 𝔨, ∀ z : Fin q → L, ⁅x, f z⁆ = ∑ i, f (Function.update z i ⁅x, z i⁆)}
  add_mem' {f g} hf hg :=
    ⟨fun z i hz => by simp only [AlternatingMap.add_apply, hf.1 z i hz, hg.1 z i hz, add_zero],
      fun x hx z => by
        simp only [AlternatingMap.add_apply, lie_add, hf.2 x hx z, hg.2 x hx z,
          Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun x _ z => by
    simp only [AlternatingMap.zero_apply, lie_zero, Finset.sum_const_zero]⟩
  smul_mem' t {f} hf :=
    ⟨fun z i hz => by simp only [AlternatingMap.smul_apply, hf.1 z i hz, smul_zero],
      fun x hx z => by
        simp only [AlternatingMap.smul_apply, lie_smul, hf.2 x hx z, Finset.smul_sum]⟩

/-- The `(𝔤, K)`-cochains `C^q(𝔤, K, A) = C^q(𝔤, 𝔨, A)^K` for a group `K` acting on `𝔤` by
`Ad : K →* End(𝔤)` and on `A` by a representation `ρ`: the relative cochains invariant under
`(k · f)(z) = ρ k (f(Ad k⁻¹ z_1, …, Ad k⁻¹ z_q))`, written `f(Ad k z_1, …, Ad k z_q) = ρ k (f z)`.
See more: getz-hahn, Definition 15.13.
Catalogue: nt-def-g-k-cohomology. -/
def gKCochain (𝔨 : LieSubalgebra R L) {K : Type*} [Group K] (Ad : K →* Module.End R L)
    (ρ : Representation R K M) (q : ℕ) : Submodule R (cochain R L M q) where
  carrier := {f | f ∈ relCochain R L M 𝔨 q ∧
    ∀ (k : K) (z : Fin q → L), f (fun i => Ad k (z i)) = ρ k (f z)}
  add_mem' {f g} hf hg := ⟨add_mem hf.1 hg.1, fun k z => by
    simp only [AlternatingMap.add_apply, hf.2 k z, hg.2 k z, map_add]⟩
  zero_mem' := ⟨zero_mem _, fun k z => by simp only [AlternatingMap.zero_apply, map_zero]⟩
  smul_mem' t {f} hf := ⟨Submodule.smul_mem _ t hf.1, fun k z => by
    simp only [AlternatingMap.smul_apply, hf.2 k z, map_smul]⟩

end LieModule.Cohomology

namespace LieModule

open Cohomology

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- Lie algebra cohomology `H^q(𝔤, A) = H^q(C^•(𝔤, A), d)`.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-def-lie-algebra-cohomology. -/
abbrev cohomology (q : ℕ) : Type _ := cohomologyOf R L M (fun _ => ⊤) q

/-- Relative Lie algebra cohomology `H^q(𝔤, 𝔨; A)`, the cohomology of `C^•(𝔤, 𝔨, A)`.
See more: getz-hahn, §15.5, unnumbered.
Catalogue: nt-def-relative-lie-algebra-cohomology. -/
abbrev relativeCohomology (𝔨 : LieSubalgebra R L) (q : ℕ) : Type _ :=
  cohomologyOf R L M (relCochain R L M 𝔨) q

/-- `(𝔤, K)`-cohomology `H^q(𝔤, K; A)`, the cohomology of `C^•(𝔤, K, A) = C^•(𝔤, 𝔨, A)^K`, for a
group `K` acting on `𝔤` by `Ad` and on `A` by a representation `ρ`.
See more: getz-hahn, Definition 15.13.
Catalogue: nt-def-g-k-cohomology. -/
abbrev gKCohomology (𝔨 : LieSubalgebra R L) {K : Type*} [Group K] (Ad : K →* Module.End R L)
    (ρ : Representation R K M) (q : ℕ) : Type _ :=
  cohomologyOf R L M (gKCochain R L M 𝔨 Ad ρ) q

end LieModule

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `-1` eigenspace `P` of an involution `θ`, so that `𝔤 = 𝔨 ⊕ P` (Cartan decomposition).
See more: getz-hahn, §15.10, unnumbered.
See more: frenkel-langlands-loop-groups, §A.3, prose.
Catalogue: nt-not-cartan-decomposition. -/
def cartanComplement (θ : L ≃ₗ⁅R⁆ L) : Submodule R L :=
  Module.End.eigenspace θ.toLinearEquiv.toLinearMap (-1)

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A Cartan involution `θ` of a complex Lie algebra `𝔤` with the real form `𝔤₀`, and its fixed
points `𝔨`: an involutive automorphism of `𝔤` that preserves `𝔤₀`, for which the form
`-B(x, θ x)`, `B` the Killing form, is positive definite on `𝔤₀`. In the source `𝔤₀` is the Lie
algebra of `G(ℝ)`, `𝔤` is simple, and `𝔨` is the complexified Lie algebra of the maximal compact
subgroup `K_∞`.
See more: getz-hahn, §15.9, unnumbered.
Catalogue: nt-def-cartan-involution-2. -/
structure IsCartanInvolution (𝔤₀ : Submodule ℝ L) (𝔨 : LieSubalgebra ℂ L) (θ : L ≃ₗ⁅ℂ⁆ L) :
    Prop where
  /-- `𝔤₀` is a real Lie subalgebra. -/
  lie_mem : ∀ x ∈ 𝔤₀, ∀ y ∈ 𝔤₀, ⁅x, y⁆ ∈ 𝔤₀
  /-- `𝔤₀` spans `𝔤` over `ℂ`. By the last condition `𝔤₀` and `i𝔤₀` meet in `0`, so `𝔤` is the
  complexification of `𝔤₀`. -/
  span_eq_top : Submodule.span ℂ (𝔤₀ : Set L) = ⊤
  /-- `θ` is an involution. -/
  involutive : ∀ x, θ (θ x) = x
  /-- The fixed points of `θ` are exactly `𝔨`. -/
  mem_iff : ∀ x, x ∈ 𝔨 ↔ θ x = x
  /-- `θ` preserves the real form. -/
  map_mem : ∀ x ∈ 𝔤₀, θ x ∈ 𝔤₀
  /-- `B(x, θ x) < 0` for every `x ≠ 0` in the real form, on which `B` is real. -/
  re_killingForm_neg : ∀ x ∈ 𝔤₀, x ≠ 0 → (killingForm ℂ L x (θ x)).re < 0

/-- The sum `⨆_{μ ∈ S} E_μ` of the eigenspaces of `ad h` over a set `S` of real eigenvalues closed
under addition, as a Lie subalgebra: `ad h` is a derivation, so `[E_μ, E_ν] ⊆ E_{μ+ν}`.
See more: getz-hahn, §15.9, unnumbered.
Catalogue: nt-con-stable-parabolic-subalgebra. -/
def realEigenSubalgebra (h : L) (S : Set ℝ) (hS : ∀ μ ∈ S, ∀ ν ∈ S, μ + ν ∈ S) :
    LieSubalgebra ℂ L where
  toSubmodule := ⨆ (μ : ℝ) (_ : μ ∈ S), Module.End.eigenspace (ad ℂ L h) μ
  lie_mem' {x y} hx hy := by
    have key : ∀ μ ν : ℝ, ∀ x ∈ Module.End.eigenspace (ad ℂ L h) μ,
        ∀ y ∈ Module.End.eigenspace (ad ℂ L h) ν,
          ⁅x, y⁆ ∈ Module.End.eigenspace (ad ℂ L h) ((μ + ν : ℝ) : ℂ) := by
      intro μ ν x hx y hy
      rw [Module.End.mem_eigenspace_iff, ad_apply] at hx hy ⊢
      rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Complex.ofReal_add, add_smul]
    have step : ∀ ν ∈ S, ∀ y ∈ Module.End.eigenspace (ad ℂ L h) ν,
        ∀ x ∈ ⨆ (μ : ℝ) (_ : μ ∈ S), Module.End.eigenspace (ad ℂ L h) μ,
          ⁅x, y⁆ ∈ ⨆ (μ : ℝ) (_ : μ ∈ S), Module.End.eigenspace (ad ℂ L h) μ :=
      fun ν hν y hy x hx => (iSup₂_le fun μ hμ z hz => Submodule.mem_iSup_of_mem (μ + ν)
        (Submodule.mem_iSup_of_mem (hS μ hμ ν hν) (key μ ν z hz y hy)) :
          _ ≤ (⨆ (μ : ℝ) (_ : μ ∈ S), Module.End.eigenspace (ad ℂ L h) μ).comap
            ((ad ℂ L : L →ₗ[ℂ] Module.End ℂ L).flip y)) hx
    exact (iSup₂_le fun ν hν z hz => step ν hν z hz x hx :
      _ ≤ (⨆ (μ : ℝ) (_ : μ ∈ S), Module.End.eigenspace (ad ℂ L h) μ).comap (ad ℂ L x)) hy

/-- The θ-stable parabolic `q(h)`: the sum of the eigenspaces of `ad h` with real eigenvalue
`≥ 0`, a Lie subalgebra (in the source `h ∈ 𝔨₀` with `ad h` diagonalisable with real eigenvalues;
`q(h)` is θ-stable for a Cartan involution relative to `𝔨` when `h ∈ 𝔨`).
See more: getz-hahn, §15.9, unnumbered.
Catalogue: nt-con-stable-parabolic-subalgebra. -/
def thetaStableParabolic (h : L) : LieSubalgebra ℂ L :=
  realEigenSubalgebra h {μ | 0 ≤ μ} fun μ hμ ν hν => show 0 ≤ μ + ν from add_nonneg hμ hν

/-- The nilradical `u(h)` of `q(h)`: the sum of the eigenspaces of `ad h` with real eigenvalue
`> 0`, a Lie subalgebra.
See more: getz-hahn, §15.9, unnumbered.
Catalogue: nt-con-stable-parabolic-subalgebra. -/
def thetaStableNilradical (h : L) : LieSubalgebra ℂ L :=
  realEigenSubalgebra h {μ | 0 < μ} fun μ hμ ν hν => show 0 < μ + ν from add_pos hμ hν

/-- The Levi factor `l(h)` of `q(h)`: the zero eigenspace of `ad h` (the centraliser of `h`), a Lie
subalgebra.
See more: getz-hahn, §15.9, unnumbered.
Catalogue: nt-con-stable-parabolic-subalgebra. -/
def thetaStableLevi (h : L) : LieSubalgebra ℂ L where
  toSubmodule := Module.End.eigenspace (ad ℂ L h) 0
  lie_mem' {x y} hx hy := by
    rw [Submodule.mem_carrier, SetLike.mem_coe, Module.End.mem_eigenspace_iff, ad_apply,
      zero_smul] at hx hy ⊢
    rw [leibniz_lie, hx, hy, zero_lie, lie_zero, add_zero]

end LieAlgebra
