import Canon.NumberTheory.Automorphic.JacquetLanglands.LocalZeta

noncomputable section

open MeasureTheory Filter Topology ValuativeRel Matrix

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G]
  [AddCommGroup V] [Module ℂ V] (μ : Measure (G ⧸ Subgroup.center G)) (ρ : Representation ℂ G V)

/-- The Schur integrand `⟨ρ(g)u₁, ũ₁⟩⟨u₂, ρ̃(g)ũ₂⟩` on `Z\G`, read at `g = Quotient.out q`.
See more: jacquet-langlands-gl2, §15, unnumbered (p. 248).
Catalogue: nt-def-square-integrable-representation-discrete-series. -/
def schurIntegrand (u₁ u₂ : V) (ũ₁ ũ₂ : ρ.dual.smoothVectors) (q : G ⧸ Subgroup.center G) : ℂ :=
  (ũ₁ : Module.Dual ℂ V) (ρ (Quotient.out q) u₁) *
    (ρ.contragredient (Quotient.out q) ũ₂ : Module.Dual ℂ V) u₂

/-- `ρ` is square-integrable (modulo the centre): irreducible admissible, and
`∫_{Z\G} ⟨ρ(g)u₁, ũ₁⟩⟨u₂, ρ̃(g)ũ₂⟩ dg` converges absolutely for all `u₁, u₂, ũ₁, ũ₂`.
See more: jacquet-langlands-gl2, §15, unnumbered (p. 248).
Catalogue: nt-def-square-integrable-representation-discrete-series. -/
def IsSquareIntegrable : Prop :=
  ρ.IsAdmissible ∧ ρ.IsIrreducible ∧
    ∀ (u₁ u₂ : V) (ũ₁ ũ₂ : ρ.dual.smoothVectors), Integrable (ρ.schurIntegrand u₁ u₂ ũ₁ ũ₂) μ

/-- `d > 0` is a formal degree of `ρ` for `μ`: `ρ` is square-integrable and the Schur relations
`∫_{Z\G} ⟨ρ(g)u₁, ũ₁⟩⟨u₂, ρ̃(g)ũ₂⟩ dg = d⁻¹ ⟨u₂, ũ₁⟩⟨u₁, ũ₂⟩` hold.
See more: jacquet-langlands-gl2, §15, unnumbered (p. 248).
Catalogue: nt-def-formal-degree-2. -/
def HasFormalDegree (d : ℝ) : Prop :=
  ρ.IsSquareIntegrable μ ∧ 0 < d ∧ ∀ (u₁ u₂ : V) (ũ₁ ũ₂ : ρ.dual.smoothVectors),
    ∫ q, ρ.schurIntegrand u₁ u₂ ũ₁ ũ₂ q ∂μ =
      (d : ℂ)⁻¹ * ((ũ₁ : Module.Dual ℂ V) u₂ * (ũ₂ : Module.Dual ℂ V) u₁)

open Classical in
/-- The formal degree `d(ρ)` for `μ` (the one of `HasFormalDegree`; `0` if there is none).
See more: jacquet-langlands-gl2, §15, unnumbered (p. 248).
Catalogue: nt-def-formal-degree-2. -/
def formalDegree : ℝ :=
  if h : ∃ d, ρ.HasFormalDegree μ d then h.choose else 0

/-- `φ_T(h) = ∫_T ⟨ρ(g⁻¹hg)u, u⟩ dg` for `T ⊆ Z\G` and a form `B` that is conjugate-linear in its
first variable: `⟨v, u⟩` is `B u v`.
See more: jacquet-langlands-gl2, p. 131, prose.
Catalogue: nt-con-the-character-h-as-a-pointwise-limit-of-truncated-matrix-coe. -/
def truncatedCoefficientIntegral (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u : V)
    (T : Set (G ⧸ Subgroup.center G)) (h : G) : ℂ :=
  ∫ q in T, B u (ρ ((Quotient.out q)⁻¹ * h * Quotient.out q) u) ∂μ

/-- `B` is an inner product on `V` invariant under `ρ`: hermitian, positive definite, and
`B(ρ(g)v, ρ(g)w) = B(v, w)`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 15). -/
def _root_.ComplementaryLemmas.IsInvariantInnerProduct (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < (B v v).re) ∧ ∀ g v w, B (ρ g v) (ρ g w) = B v w

/-- `c = d(ρ) lim_{r→∞} φ_{T r}(h)`, whatever the invariant inner product on `V` and the vector `u`
of length one from which `φ_{T r}` is formed; there has to be such a pair.
See more: jacquet-langlands-gl2, p. 131, prose. -/
def _root_.ComplementaryLemmas.IsCharacterLimit (T : ℕ → Set (G ⧸ Subgroup.center G)) (h : G) (c : ℂ) :
    Prop :=
  (∃ B u, ComplementaryLemmas.IsInvariantInnerProduct ρ B ∧ B u u = 1) ∧
    ∀ B u, ComplementaryLemmas.IsInvariantInnerProduct ρ B → B u u = 1 →
      Tendsto (fun r => (ρ.formalDegree μ : ℂ) * ρ.truncatedCoefficientIntegral μ B u (T r) h)
        atTop (𝓝 c)

open Classical in
/-- The character `χ(h) = d(ρ) lim_{r→∞} ∫_{T r} ⟨ρ(g⁻¹hg)u, u⟩ dg` of a square-integrable `ρ`, for
an invariant inner product and `u` of length one; it does not depend on these. The value is `0`
where there is no such number, and also where `ρ` is not square-integrable or not unitary.
See more: jacquet-langlands-gl2, p. 131, prose.
Catalogue: nt-con-the-character-h-as-a-pointwise-limit-of-truncated-matrix-coe. -/
def characterLimit (T : ℕ → Set (G ⧸ Subgroup.center G)) (h : G) : ℂ :=
  if hc : ∃ c, ComplementaryLemmas.IsCharacterLimit μ ρ T h c then hc.choose else 0

/-- `A = ρ(φ) = ∫_{Z\G} φ(g) ρ(g) dg`, weakly: `⟨A v, w⟩ = ∫_{Z\G} φ(g) ⟨ρ(g)v, w⟩ dg`.
See more: jacquet-langlands-gl2, §15, unnumbered (p. 254).
Catalogue: nt-con-the-operator-attached-to-a-zf-equivariant-function-compactly. -/
def IsCentralConvolutionOperator (φ : G → ℂ) (A : V →ₗ[ℂ] V) : Prop :=
  ∀ (v : V) (w : ρ.dual.smoothVectors), (w : Module.Dual ℂ V) (A v) =
    ∫ q, φ (Quotient.out q) * (w : Module.Dual ℂ V) (ρ (Quotient.out q) v) ∂μ

open Classical in
/-- `ρ(φ)`: an operator as in `IsCentralConvolutionOperator` (`0` if there is none).
See more: jacquet-langlands-gl2, §15, unnumbered (p. 254).
Catalogue: nt-con-the-operator-attached-to-a-zf-equivariant-function-compactly. -/
def centralConvolutionOperator (φ : G → ℂ) : V →ₗ[ℂ] V :=
  if h : ∃ A, ρ.IsCentralConvolutionOperator μ φ A then h.choose else 0

end Representation

namespace IsNonarchimedeanLocalField.GLTwo

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `T_r`: the `h = k₁ diag(ϖ^p, ϖ^q) k₂` (`k_i ∈ GL(2, 𝒪_F)`, `p ≤ q`) with `q - p ≤ r`, read as
`h = a · k₁ diag(1, t) k₂`, `a ∈ F^×`, `t ∈ 𝒪_F` with `𝔪^r ≤ (t)`.
See more: jacquet-langlands-gl2, p. 126, prose.
Catalogue: nt-def-the-sets-tr-and-tr-of-elements-of-bounded-elementary-divisor. -/
def boundedElementaryDivisorSet (r : ℕ) : Set (GL (Fin 2) F) :=
  {h | ∃ (a : Fˣ) (k₁ k₂ : GL (Fin 2) 𝒪[F]) (t : 𝒪[F]), 𝓂[F] ^ r ≤ Ideal.span {t} ∧
    (h : Matrix (Fin 2) (Fin 2) F) = (a : F) •
      ((k₁ : Matrix (Fin 2) (Fin 2) 𝒪[F]) * diagonal ![1, t] * k₂).map (fun x => (x : F))}

/-- `T_r'`: the image of `T_r` in `Z_F\G_F`.
See more: jacquet-langlands-gl2, p. 126, prose.
Catalogue: nt-def-the-sets-tr-and-tr-of-elements-of-bounded-elementary-divisor. -/
def boundedElementaryDivisorSetMod (r : ℕ) :
    Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) :=
  QuotientGroup.mk '' boundedElementaryDivisorSet F r

/-- `φ` is admissible for `η`: locally constant, `φ(ag) = η(a)⁻¹φ(g)` for `a ∈ Z_F`, and the
support has compact image in `Z_F\G_F`.
See more: jacquet-langlands-gl2, §15, unnumbered (p. 254).
Catalogue: nt-con-the-operator-attached-to-a-zf-equivariant-function-compactly. -/
def IsAdmissibleFor (η : Fˣ →* ℂˣ) (φ : GL (Fin 2) F → ℂ) : Prop :=
  IsLocallyConstant φ ∧
    (∀ (a : Fˣ) (g : GL (Fin 2) F),
      φ (GeneralLinearGroup.scalar (Fin 2) a * g) = ((η a)⁻¹ : ℂˣ) * φ g) ∧
    IsCompact ((QuotientGroup.mk : GL (Fin 2) F → GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) ''
      Function.support φ)

/-- `K₀` inside `GL(2, 𝒪_F)`: the `(a b; c d)` with `c ∈ 𝔪_F`.
See more: jacquet-langlands-gl2, p. 258, prose.
Catalogue: nt-def-iwahori-subgroup-6. -/
def iwahoriIntegral : Subgroup (GL (Fin 2) 𝒪[F]) where
  carrier := {k | (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F]}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Fin.isValue, Units.val_one, ne_eq, one_ne_zero, not_false_eq_true,
      one_apply_ne, zero_mem]
  mul_mem' {k l} hk hl := by
    have hk' : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F] := hk
    have hl' : (l : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F] := hl
    show ((k * l : GL (Fin 2) 𝒪[F]) : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F]
    rw [Units.val_mul, mul_apply, Fin.sum_univ_two]
    exact add_mem (Ideal.mul_mem_right _ _ hk') (Ideal.mul_mem_left _ _ hl')
  inv_mem' {k} hk := by
    have hk' : (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F] := hk
    show ((k⁻¹ : GL (Fin 2) 𝒪[F]) : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 0 ∈ 𝓂[F]
    rw [coe_units_inv, inv_def, Matrix.smul_apply, adjugate_fin_two]
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      smul_eq_mul]
    exact Ideal.mul_mem_left 𝓂[F] _ (neg_mem hk')

/-- The Iwahori subgroup `K₀ ⊆ K = GL(2, 𝒪_F) ⊆ GL(2, F)`: lower-left entry in `𝔪_F`.
See more: jacquet-langlands-gl2, p. 258, prose.
Catalogue: nt-def-iwahori-subgroup-6. -/
def iwahori : Subgroup (GL (Fin 2) F) :=
  (iwahoriIntegral F).map (GeneralLinearGroup.map (𝒪[F]).subtype)

variable {F}

/-- `v ≠ 0` with `π(a b; c d)v = ω₁(a)ω₂(d)v` on `K₀` and `π(0 1; ϖ 0)v = ω₀v`, `ϖ` a uniformiser.
See more: jacquet-langlands-gl2, p. 258, prose.
Catalogue: nt-def-k0-eigenvector-of-an-irreducible-admissible-representation-w. -/
def IsIwahoriEigenvector (ϖ : 𝒪[F]) (ω₁ ω₂ : 𝒪[F]ˣ →* ℂˣ) (ω₀ : ℂ)
    (π : Representation ℂ (GL (Fin 2) F) V) (v : V) : Prop :=
  Irreducible ϖ ∧ v ≠ 0 ∧
    (∀ k ∈ iwahoriIntegral F, ∀ a d : 𝒪[F]ˣ, (a : 𝒪[F]) = (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 0 0 →
      (d : 𝒪[F]) = (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) 1 1 →
        π (GeneralLinearGroup.map (𝒪[F]).subtype k) v = ((ω₁ a * ω₂ d : ℂˣ) : ℂ) • v) ∧
    ∀ g : GL (Fin 2) F, (g : Matrix (Fin 2) (Fin 2) F) = !![0, 1; (ϖ : F), 0] → π g v = ω₀ • v

variable [MeasurableSpace (GL (Fin 2) F)]

/-- The character `χ_π(h) = d(π) lim_{r→∞} ∫_{T_r'} ⟨π(g⁻¹hg)u, u⟩ dg` of a square-integrable
representation of `GL(2, F)`, for an invariant inner product and any `u` of length one; `μ` is the
Haar measure `dg` on `Z_F\G_F`. The value is `0` where the limit does not exist, and also where `π`
is not square-integrable or not unitary.
See more: jacquet-langlands-gl2, p. 131, prose.
Catalogue: nt-con-the-character-h-as-a-pointwise-limit-of-truncated-matrix-coe. -/
def character (μ : Measure (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)))
    (π : Representation ℂ (GL (Fin 2) F) V) (h : GL (Fin 2) F) : ℂ :=
  π.characterLimit μ (boundedElementaryDivisorSetMod F) h

end IsNonarchimedeanLocalField.GLTwo
