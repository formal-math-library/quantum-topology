import Canon.RingTheory.HopfAlgebra.Quantized.Basic
import Canon.RingTheory.HopfAlgebra.Pairing

open TensorProduct

namespace Algebra

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]

/-- The restricted (finite, Sweedler) dual `A° = A*_fin` of a `k`-algebra `A`: the functionals
`f ∈ A*` that vanish on some two-sided ideal `I` of `A` of finite codimension
(`A ⧸ I` finite-dimensional over `k`). For a bialgebra it is a subalgebra of the convolution
algebra `A*` and a sub-bimodule of `A*` for the regular bimodule action.
See more: berenstein-zelevinsky-quantum-cluster, p. 32.
See more: egno-tensor-categories, Definition 1.12.1 (p. 16).
Catalogue: qt-def-hopf-dual-restricted-dual-of-a-hopf-algebra. -/
def restrictedDual : Submodule k (Module.Dual k A) where
  carrier := {f | ∃ I : Ideal A, I.IsTwoSided ∧ FiniteDimensional k (A ⧸ I.restrictScalars k) ∧
    ∀ a ∈ I, f a = 0}
  zero_mem' := ⟨⊤, ⟨fun _ _ => Submodule.mem_top⟩,
    Module.Finite.of_surjective (0 : k →ₗ[k] A ⧸ (⊤ : Ideal A).restrictScalars k) (fun x => by
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      exact ⟨0, (LinearMap.zero_apply _).trans
        ((Submodule.Quotient.mk_eq_zero _).2
          (by simp only [Submodule.restrictScalars_top, Submodule.mem_top])).symm⟩),
    fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨I, hI, hIf, hf⟩ ⟨J, hJ, hJf, hg⟩
    have := hI
    have := hJ
    refine ⟨I ⊓ J, ⟨fun b h => ⟨I.mul_mem_right b h.1, J.mul_mem_right b h.2⟩⟩, ?_,
      fun a ha => by simp only [LinearMap.add_apply, hf a ha.1, hg a ha.2, add_zero]⟩
    let φ := (I.restrictScalars k).mkQ.prod (J.restrictScalars k).mkQ
    have hker : LinearMap.ker φ = (I ⊓ J).restrictScalars k := by
      rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
      ext a
      simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.restrictScalars_inf]
    exact LinearEquiv.finiteDimensional
      ((Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ φ.quotKerEquivRange).symm
  smul_mem' := by
    rintro c f ⟨I, hI, hIf, hf⟩
    exact ⟨I, hI, hIf, fun a ha => by
      simp only [LinearMap.smul_apply, hf a ha, smul_eq_mul, mul_zero]⟩

variable {A}

/-- The regular `A`-`A`-bimodule action on `A*`: `(Y · f · X)(u) = f(X u Y)` for `f ∈ A*` and
`X, Y, u ∈ A`, so `Y · (Y' · f) = (Y Y') · f` and `(f · X) · X' = f · (X X')`. With respect to the
convolution product it satisfies `Y · (fg) · X = Σ (Y₍₁₎ · f · X₍₁₎)(Y₍₂₎ · g · X₍₂₎)` (B–Z (9.6)).
See more: berenstein-zelevinsky-quantum-cluster, p. 32, prose, and equation (9.6).
Catalogue: qt-def-regular-bimodule-action-on-the-dual-of-a-hopf-algebra. -/
def regularBimoduleAction (Y X : A) : Module.Dual k A →ₗ[k] Module.Dual k A :=
  (LinearMap.mulLeft k X ∘ₗ LinearMap.mulRight k Y).dualMap

/-- `(Y · f · X)(u) = f(X (u Y))`.
See more: berenstein-zelevinsky-quantum-cluster, p. 32, prose, and equation (9.6).
Catalogue: qt-def-regular-bimodule-action-on-the-dual-of-a-hopf-algebra. -/
@[simp] theorem regularBimoduleAction_apply (Y X : A) (f : Module.Dual k A) (u : A) :
    regularBimoduleAction k Y X f u = f (X * (u * Y)) := rfl

/-- The triangular multiplication map `U⁻ ⊗ k[P] ⊗ U⁺ → U`, `F ⊗ e_μ ⊗ E ↦ F K_μ E`, for
subalgebras `Um = U⁻`, `Up = U⁺` and elements `K : P → A`, with `k[P] = P →₀ k`. The triangular
decomposition `U = U⁻ U⁰ U⁺` of `U_q(g)` says that it is bijective.
See more: berenstein-zelevinsky-quantum-cluster, equation (9.8), §9.2.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
noncomputable def triangularMul {P : Type*} (Um Up : Subalgebra k A) (K : P → A) :
    Um ⊗[k] ((P →₀ k) ⊗[k] Up) →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ _root_.TensorProduct.map Um.val.toLinearMap
    (LinearMap.mul' k A ∘ₗ
      _root_.TensorProduct.map (Finsupp.linearCombination k K) Up.val.toLinearMap)

end Algebra

namespace Bialgebra

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Bialgebra k A] {P : Type*}

/-- Auxiliary: the functional `F K_μ E ↦ ε(F) qPair ν μ ε(E)` through a bijective triangular map
`h : U⁻ ⊗ k[P] ⊗ U⁺ ≅ U`, for free inputs `Um`, `Up`, `K` and `qPair`, tied to nothing.
See more: berenstein-zelevinsky-quantum-cluster, equation (9.8), §9.2 (auxiliary; the printed
notion is `highestWeightFunctionalOfDatum`).
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
noncomputable def highestWeightFunctional (Um Up : Subalgebra k A) (K : P → A)
    (qPair : P → P → k) (h : Function.Bijective (Algebra.triangularMul k Um Up K)) (ν : P) :
    Module.Dual k A :=
  (LinearMap.mul' k k ∘ₗ _root_.TensorProduct.map (Coalgebra.counit ∘ₗ Um.val.toLinearMap)
      (LinearMap.mul' k k ∘ₗ _root_.TensorProduct.map (Finsupp.linearCombination k (qPair ν))
        (Coalgebra.counit ∘ₗ Up.val.toLinearMap))) ∘ₗ
    (LinearEquiv.ofBijective _ h).symm.toLinearMap

/-- Auxiliary: the span of the `Y · f · X` for `f = highestWeightFunctional Um Up K qPair h ν`,
for free inputs.
See more: berenstein-zelevinsky-quantum-cluster, p. 32, prose (auxiliary; the printed notion is
`highestWeightBimoduleOfDatum`).
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
noncomputable def highestWeightBimodule (Um Up : Subalgebra k A) (K : P → A)
    (qPair : P → P → k) (h : Function.Bijective (Algebra.triangularMul k Um Up K)) (ν : P) :
    Submodule k (Module.Dual k A) :=
  Submodule.span k (Set.range fun p : A × A =>
    Algebra.regularBimoduleAction k p.1 p.2 (highestWeightFunctional Um Up K qPair h ν))

/-- A triangular datum on a `k`-bialgebra `U`: the data of `U_q(g)` that (9.8) reads. Elements
`K_λ` (`λ ∈ P`) with `K_0 = 1`, `K_λ K_μ = K_{λ+μ}` and `Δ(K_λ) = K_λ ⊗ K_λ`; elements `E_i`,
`F_i` and roots `α_i ∈ P` (`i ∈ ι`) with `K_λ E_i = q^{(α_i|λ)} E_i K_λ`,
`K_λ F_i = q^{-(α_i|λ)} F_i K_λ`, `Δ(E_i) = E_i ⊗ 1 + K_{α_i} ⊗ E_i` and
`Δ(F_i) = F_i ⊗ K_{-α_i} + 1 ⊗ F_i`; the power `q^{(λ|μ)}` is `s^{B(λ,μ)}` for a unit `s` and a
symmetric biadditive `B : P → P → ℤ` (ours: for `g = sl₂`, `(ω|ω) = 1/2`, so one takes
`s = q^{1/2}` and `B = 2 (·|·)`); and, with `U⁻`, `U⁺` the subalgebras generated by the `F_i`,
resp. the `E_i`, the map `U⁻ ⊗ k[P] ⊗ U⁺ → U`, `F ⊗ e_μ ⊗ E ↦ F K_μ E`, is bijective.
Not claimed: the relation of `E_i F_j - F_j E_i` to the `K_λ`, the quantum Serre relations,
nondegeneracy of `B`, or that `U = U_q(g)` (generation by the `E_i`, `F_i`, `K_λ` follows from
`bijective`).
See more: berenstein-zelevinsky-quantum-cluster, p. 30, relations, and p. 31, equation (9.2).
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
structure TriangularDatum (k : Type*) [Field k] (A : Type*) [Ring A] [Bialgebra k A]
    (ι : Type*) (P : Type*) [AddCommGroup P] where
  /-- The elements `K_λ`. -/
  K : P → A
  /-- The elements `E_i`. -/
  E : ι → A
  /-- The elements `F_i`. -/
  F : ι → A
  /-- The roots `α_i`. -/
  α : ι → P
  /-- The base `s` of the powers `q^{(λ|μ)} = s^{B(λ,μ)}`. -/
  s : kˣ
  /-- The integral form `B`, with `q^{(λ|μ)} = s^{B(λ,μ)}`. -/
  B : P → P → ℤ
  B_symm : ∀ ν μ, B ν μ = B μ ν
  B_add_right : ∀ ν μ μ', B ν (μ + μ') = B ν μ + B ν μ'
  K_zero : K 0 = 1
  K_add : ∀ ν μ, K (ν + μ) = K ν * K μ
  comul_K : ∀ ν, Coalgebra.comul (R := k) (K ν) = K ν ⊗ₜ[k] K ν
  K_mul_E : ∀ ν i, K ν * E i = ((s ^ B (α i) ν : kˣ) : k) • (E i * K ν)
  K_mul_F : ∀ ν i, K ν * F i = ((s ^ (-B (α i) ν) : kˣ) : k) • (F i * K ν)
  comul_E : ∀ i, Coalgebra.comul (R := k) (E i) = E i ⊗ₜ[k] 1 + K (α i) ⊗ₜ[k] E i
  comul_F : ∀ i, Coalgebra.comul (R := k) (F i) = F i ⊗ₜ[k] K (-α i) + 1 ⊗ₜ[k] F i
  bijective : Function.Bijective
    (Algebra.triangularMul k (Algebra.adjoin k (Set.range F)) (Algebra.adjoin k (Set.range E)) K)

variable {ι : Type*} [AddCommGroup P]

/-- The pairing `q^{(ν|μ)} = s^{B(ν,μ)}` of a triangular datum.
See more: berenstein-zelevinsky-quantum-cluster, equation (9.8), §9.2.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
def TriangularDatum.qPair (D : TriangularDatum k A ι P) (ν μ : P) : k :=
  ((D.s ^ D.B ν μ : kˣ) : k)

/-- The highest-weight functional `Δ_ν ∈ U*` of a weight `ν` for a triangular datum: through the
triangular decomposition `U⁻ ⊗ k[P] ⊗ U⁺ ≅ U` it is `Δ_ν(F K_μ E) = ε(F) q^{(ν|μ)} ε(E)` for
`F ∈ U⁻`, `μ ∈ P`, `E ∈ U⁺`, with `q^{(ν|μ)} = s^{B(ν,μ)}`. The source takes `ν ∈ P⁺` dominant;
the formula is the same for every `ν`, and it is for dominant `ν` that `Δ_ν` lies in `U°`
(not claimed here).
See more: berenstein-zelevinsky-quantum-cluster, equation (9.8), §9.2.
Catalogue: qt-def-highest-weight-vector-of-the-quantized-coordinate-ring. -/
noncomputable def highestWeightFunctionalOfDatum (D : TriangularDatum k A ι P) (ν : P) :
    Module.Dual k A :=
  highestWeightFunctional (Algebra.adjoin k (Set.range D.F)) (Algebra.adjoin k (Set.range D.E))
    D.K D.qPair D.bijective ν

/-- The bimodule `E_ν = U · Δ_ν · U` of a triangular datum: the sub-`U`-`U`-bimodule of `U*`
generated by `Δ_ν` for the regular bimodule action, the span of the `Y · Δ_ν · X`.
See more: berenstein-zelevinsky-quantum-cluster, p. 32, prose.
Catalogue: qt-def-bimodule-e-lambda-generated-by-delta-lambda. -/
noncomputable def highestWeightBimoduleOfDatum (D : TriangularDatum k A ι P) (ν : P) :
    Submodule k (Module.Dual k A) :=
  highestWeightBimodule (Algebra.adjoin k (Set.range D.F)) (Algebra.adjoin k (Set.range D.E))
    D.K D.qPair D.bijective ν

end Bialgebra
