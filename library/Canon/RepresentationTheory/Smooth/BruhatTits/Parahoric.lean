import Canon.NumberTheory.LocalField.Ramification
import Canon.NumberTheory.LocalField.UnitFiltration
import Canon.RepresentationTheory.Smooth.Parahoric
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open Pointwise HopfAlgebra WithConv ValuativeRel

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A root homomorphism `x_γ : k → Γ` for the root `γ : T → kˣ` of a torus `T` acting on `Γ`:
injective (`U_γ ≅ k`), normalised by `x_γ⁻¹(Γ₀) = 𝒪`, with `t • x_γ(a) = x_γ(γ(t) a)`, and `γ(T)`
generating `k` as a ring (so `x_γ` is unique up to `𝒪ˣ`-scaling given its range). `Γ = G(k)`,
`Γ₀ = G(R)`, `T = A(k)` acting by conjugation and `x_γ(𝒪) = G(R) ∩ U_γ`; or `Γ = g`, `Γ₀ = g(R)`,
`T` acting by `Ad` and a root line of `g_γ`.
See more: clay-harmonic-analysis-trace-formula, §3.2, prose.
Catalogue: nt-def-moy-prasad-filtration. -/
structure RootParametrisation {Γ : Type*} [Group Γ] (Γ₀ : Subgroup Γ) {T : Type*} [Group T]
    [MulDistribMulAction T Γ] (γ : T →* Kˣ) where
  /-- The parametrisation `x_γ : k → Γ`. -/
  toHom : Multiplicative K →* Γ
  injective : Function.Injective toHom
  comap_eq : Γ₀.comap toHom = AddSubgroup.toSubgroup (valuationFiltration K 0).toAddSubgroup
  smul_apply : ∀ (t : T) (a : K),
    t • toHom (Multiplicative.ofAdd a) = toHom (Multiplicative.ofAdd ((γ t : K) * a))
  closure_range : Subring.closure (Set.range fun t => (γ t : K)) = ⊤

variable {K} in
/-- The Moy–Prasad filtration `U_{γ+n} = x_γ(𝔭^n)`, `n ∈ ℤ`, of `U_γ` (resp. `g_{γ+n}` of `g_γ`):
`⋯ ⊋ U_{γ+0} = G(R) ∩ U_γ ⊋ U_{γ+1} ⊋ ⋯`, independent of the normalised `x_γ` with given range.
See more: clay-harmonic-analysis-trace-formula, §3.2, prose.
Catalogue: nt-def-moy-prasad-filtration. -/
def RootParametrisation.filtration {Γ : Type*} [Group Γ] {Γ₀ : Subgroup Γ} {T : Type*} [Group T]
    [MulDistribMulAction T Γ] {γ : T →* Kˣ} (u : RootParametrisation K Γ₀ γ) (n : ℤ) :
    Subgroup Γ :=
  (AddSubgroup.toSubgroup (valuationFiltration K n).toAddSubgroup).map u.toHom

/-- The stabiliser `Stab_{GL_n(F)}(Λ_i)` of the lattice `Λ_i = ⊕_j 𝔭^{-[j < i]} e_j ⊆ F^n`
(basis `π⁻¹e_1, …, π⁻¹e_i, e_{i+1}, …, e_n`) of the periodic lattice chain, `0 ≤ i < n`.
See more: clay-harmonic-analysis-trace-formula, §3.1.1, unnumbered.
Catalogue: nt-def-parahoric-subgroup-2, nt-def-iwahori-subgroup-2. -/
def latticeStabilizer (n : ℕ) (i : Fin n) : Subgroup (GL (Fin n) K) :=
  (MulAction.stabilizer (LinearMap.GeneralLinearGroup K (Fin n → K))
    ((Submodule.pi Set.univ fun j : Fin n => valuationFiltration K (if j < i then -1 else 0) :
      Submodule 𝒪[K] (Fin n → K)) : Set (Fin n → K))).comap
    Matrix.GeneralLinearGroup.toLin.toMonoidHom

/-- The parahoric subgroup `P_J = ⋂_{i ∈ J} Stab(Λ_i)` of `GL_n(F)`, `J ⊆ {0, …, n-1}` (the
source's `J ≠ ∅`; `P_∅ = GL_n(F)` is junk).
See more: clay-harmonic-analysis-trace-formula, §3.1.1, unnumbered.
Catalogue: nt-def-parahoric-subgroup-2. -/
def latticeChainParahoric (n : ℕ) (J : Finset (Fin n)) : Subgroup (GL (Fin n) K) :=
  ⨅ i ∈ J, latticeStabilizer K n i

/-- The standard Iwahori subgroup `I = ⋂_i Stab(Λ_i)` of `GL_n(F)`: the matrices in `GL_n(𝒪)`
that are upper triangular mod `𝔭`.
See more: clay-harmonic-analysis-trace-formula, §3.1.1, unnumbered.
Catalogue: nt-def-iwahori-subgroup-2. -/
def iwahoriSubgroup (n : ℕ) : Subgroup (GL (Fin n) K) :=
  ⨅ i, latticeStabilizer K n i

end IsNonarchimedeanLocalField

namespace Matrix

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The antidiagonal alternating form on `R^{2n}`: `J_{i,2n-1-i} = 1` for `i < n`, `-1` for `i ≥ n`.
See more: clay-harmonic-analysis-trace-formula, §3.1.2, unnumbered.
Catalogue: nt-def-iwahori-subgroup-3. -/
def antidiagonalSymplecticForm : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  of fun i j => if (i : ℕ) + j + 1 = 2 * n then (if (i : ℕ) < n then 1 else -1) else 0

/-- The group `GSp_{2n}(R)` of symplectic similitudes of `antidiagonalSymplecticForm`:
`gᵀ J g = c(g) J` for a unit `c(g)`.
See more: clay-harmonic-analysis-trace-formula, §3.1.2, unnumbered.
Catalogue: nt-def-iwahori-subgroup-3. -/
def antidiagonalSymplecticSimilitudeGroup : Subgroup (GL (Fin (2 * n)) R) where
  carrier := {g | ∃ c : Rˣ, g.valᵀ * antidiagonalSymplecticForm n R * g.val =
    (c : R) • antidiagonalSymplecticForm n R}
  one_mem' := ⟨1, by simp only [Units.val_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
    one_smul]⟩
  mul_mem' {x y} := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    calc (x * y).valᵀ * antidiagonalSymplecticForm n R * (x * y).val
        = y.valᵀ * (x.valᵀ * antidiagonalSymplecticForm n R * x.val) * y.val := by
          simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [ha, Matrix.mul_smul, Matrix.smul_mul, hb, smul_smul, Units.val_mul]
  inv_mem' {x} := by
    rintro ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    have h1 : (x⁻¹).valᵀ * x.valᵀ = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]
    calc (x⁻¹).valᵀ * antidiagonalSymplecticForm n R * (x⁻¹).val
        = (x⁻¹).valᵀ * (((a⁻¹ : Rˣ) : R) • (x.valᵀ * antidiagonalSymplecticForm n R * x.val)) *
            (x⁻¹).val := by
          rw [ha, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = ((a⁻¹ : Rˣ) : R) • ((x⁻¹).valᵀ * x.valᵀ * antidiagonalSymplecticForm n R *
            (x.val * (x⁻¹).val)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

end Matrix

/-- The standard Iwahori subgroup `I = ⋂_i Stab_{GSp_{2n}(F)}(Λ_i)` of `GSp_{2n}(F)`, `Λ_•` the
periodic lattice chain, self-dual for `antidiagonalSymplecticForm`: `GSp_{2n}(F) ∩ I_{GL_{2n}}`.
See more: clay-harmonic-analysis-trace-formula, §3.1.2, unnumbered.
Catalogue: nt-def-iwahori-subgroup-3. -/
def IsNonarchimedeanLocalField.iwahoriSubgroupGSp (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) : Subgroup (GL (Fin (2 * n)) K) :=
  Matrix.antidiagonalSymplecticSimilitudeGroup n K ⊓ iwahoriSubgroup K (2 * n)

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The parahoric subgroup `G_x = ⟨A(R), U_ψ | ψ ∈ Ψ, ψ(x) ≥ 0⟩` of a point `x` of the apartment,
`T = A(R)`; it depends only on the facet of `x` (`G_F`), and `G_o = G(R)` at the origin.
See more: clay-harmonic-analysis-trace-formula, §3.2, prose.
Catalogue: nt-def-parahoric-subgroup. -/
def AffineRootGroups.parahoric {Γ : Type*} [Group Γ] (D : AffineRootGroups (ι := ι) Γ)
    (T : Subgroup Γ) (x : N) : Subgroup Γ :=
  T ⊔ ⨆ (i : ι) (m : ℤ) (_ : 0 ≤ P.root' i x + m), D.rootGroup i m

end RootPairing

namespace HopfAlgebra

open IsLocalRing

variable (O F Fs HF HΔ : Type*) [CommRing O] [Field F] [Algebra O F] [Field Fs] [Algebra F Fs]
  [Algebra O Fs] [IsScalarTower O F Fs] [CommRing HF] [HopfAlgebra F HF] [Algebra O HF]
  [IsScalarTower O F HF] [CommRing HΔ] [HopfAlgebra O HΔ]

/-- `G_Δ = Spec H_Δ` is the Bruhat–Tits group scheme of a facet `Δ` of the building of
`G = Spec H_F` over the discrete valuation ring `𝒪` with fraction field `F`. The facet is given by
its fixer `P` in `G(F^un)`, where `F^un` is the maximal unramified extension of `F` in a separable
closure `Fs`; an unramified `F'/F` in `Fs` has the fixer `P ∩ G(F')`. The group scheme is smooth
over `𝒪`, its generic fibre is `G` (`φ : H_Δ → H_F`, `F ⊗ H_Δ ≅ H_F` as Hopf algebras: `φ`
intertwines `Δ_Δ` with `Δ_F` in `H_F ⊗_F H_F` and `ε_Δ` with `ε_F`), and
`G_Δ(𝒪_{F'}) = P ∩ G(F')` for every such `F'`: a `g ∈ G(F^un)` lies in `P` if and only if `g ∘ φ`
has integral values.
The building is not formed here, so `P` may be any subgroup; the Bruhat–Tits group schemes are those
for which `P` is the fixer of a facet.
See more: clay-harmonic-analysis-trace-formula, §3.2, unnumbered.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
structure BruhatTitsGroupScheme [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [IsSepClosure F Fs] (P : Subgroup (Points F HF (IntermediateField.maxUnramified O F Fs))) where
  /-- The generic fibre `φ : H_Δ → H_F`. -/
  toAlgHom : HΔ →ₐ[O] HF
  smooth : Algebra.Smooth O HΔ
  bijective : Function.Bijective
    (Algebra.TensorProduct.lift (Algebra.ofId F HF) toAlgHom fun _ _ => .all _ _)
  map_comul : ∀ x, Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (S := F) (A := HF) (B := HF)).restrictScalars O)
    ((Algebra.TensorProduct.includeRight (R := F) (A := HF)).restrictScalars O)
    (fun _ _ => .all _ _) (Algebra.TensorProduct.map toAlgHom toAlgHom (Coalgebra.comul x)) =
      Coalgebra.comul (R := F) (toAlgHom x)
  counit_apply : ∀ x, Coalgebra.counit (R := F) (toAlgHom x) =
    algebraMap O F (Coalgebra.counit (R := O) x)
  mem_iff : ∀ g : Points F HF (IntermediateField.maxUnramified O F Fs),
    g ∈ P ↔ ∀ x, IsIntegral O (g.val.ofConv (toAlgHom x))

variable {O F Fs HF HΔ} in
/-- The parahoric subgroup `G^0_Δ(𝒪) ⊆ G(F)`: the `g ∈ G_Δ(𝒪) = P ∩ G(F)` whose reduction mod the
maximal ideal `𝔭` of `𝒪` lies in the identity component of the special fibre, i.e. `g(e) ≡ 1` for
every `e ∈ H_Δ` idempotent mod `𝔭H_Δ` with `ε(e) ≡ 1` (a subgroup; written as a closure).
See more: clay-harmonic-analysis-trace-formula, §3.2, unnumbered.
Catalogue: nt-con-bruhat-tits-group-scheme. -/
def BruhatTitsGroupScheme.parahoric [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [IsSepClosure F Fs] {P : Subgroup (Points F HF (IntermediateField.maxUnramified O F Fs))}
    (B : BruhatTitsGroupScheme O F Fs HF HΔ P) : Subgroup (Points F HF F) :=
  Subgroup.closure {g | pointsMap F HF (Algebra.ofId F _) g ∈ P ∧
    ∀ e : HΔ, IsIdempotentElem (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O HΔ)) e) →
      Coalgebra.counit e - 1 ∈ maximalIdeal O →
        g.val.ofConv (B.toAlgHom e) - 1 ∈ algebraMap O F '' maximalIdeal O}

end HopfAlgebra

namespace BruhatTits

/-- The retraction `r_𝔞 : G/K → X_*(A)` based at an alcove `𝔞` with Iwahori `I = I_𝔞`:
`r_𝔞(gK) = μ` when `g ∈ I π^μ K`, `π^μ = t(μ)` (unique by the affine Bruhat decomposition).
See more: clay-harmonic-analysis-trace-formula, §21.1.
Catalogue: nt-con-retraction-of-the-bruhat-tits-building-onto-an-apartment. -/
def apartmentRetraction {Γ Λ : Type*} [Group Γ] [AddCommGroup Λ] (K I : Subgroup Γ)
    (t : Multiplicative Λ →* Γ) (x : Γ ⧸ K) : Λ :=
  Classical.epsilon fun μ : Λ => ∃ i ∈ I, x = ((i * t (Multiplicative.ofAdd μ) : Γ) : Γ ⧸ K)

/-- The integer `r(w)` of `w ∈ W̃(GSp_{2n})`: `w̄ = p(w) ∈ W(GSp_{2n}) ⊆ S_{2n}` commutes with
`i ↦ 2n+1-i`, so its fixed-point set has even cardinality `2r(w)`.
See more: clay-harmonic-analysis-trace-formula, §8.3, unnumbered (p. 612).
Catalogue: nt-def-the-integer-r-w-for-w-in-the-extended-affine-weyl-group-of-g. -/
def fixedPointRank {W : Type*} [Group W] {n : ℕ} (p : W →* Equiv.Perm (Fin (2 * n))) (w : W) : ℕ :=
  (Finset.univ.filter fun i => p w i = i).card / 2

end BruhatTits
