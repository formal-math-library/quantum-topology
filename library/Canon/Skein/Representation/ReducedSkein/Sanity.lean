import Canon.SL2Character.Central
import Canon.Skein.CharacterVariety.Scheme.Sanity
import Canon.Skein.Representation.ReducedSkein

noncomputable section

open Set LaurentPolynomial QuadraticMap
open scoped Manifold ContDiff
open scoped MatrixGroups Classical

namespace Kauffman.ReducedSkeinSanity

open Skein

section Eval

variable {π : Type*} [Group π] (χ : characterRing ℂ 2 π →ₐ[ℂ] ℂ)

/-- The action is `ℂ`-linear: a scalar `c ∈ ℂ ⊆ ℂ[X(π)]` acts on `ℂ_χ` by multiplication by `c`. -/
theorem characterEval_algebraMap_smul (c z : ℂ) :
    (algebraMap ℂ (characterRing ℂ 2 π) c • (show CharacterEval χ from z) : CharacterEval χ) =
      show CharacterEval χ from (c * z : ℂ) := by
  change χ (algebraMap ℂ _ c) * z = c * z
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- `f` annihilates `ℂ_χ` iff `f` vanishes at the point `χ` of `X(π)`, i.e. lies in its maximal
ideal. -/
theorem mem_toMaximalSpectrum_iff (f : characterRing ℂ 2 π) :
    f ∈ (AlgHom.toMaximalSpectrum ℂ χ).asIdeal ↔ ∀ z : CharacterEval χ, f • z = 0 := by
  change f ∈ RingHom.ker χ ↔ _
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    change χ f * (show ℂ from z) = 0
    rw [h, zero_mul]
  · intro h
    have h1 := h (show CharacterEval χ from (1 : ℂ))
    change χ f * 1 = 0 at h1
    rwa [mul_one] at h1

end Eval

section Central

variable {π : Type*} [Group π]

/-- The trace function of `ρ_c` is a central character. -/
theorem centralRepOfClass_isCentral (c : Additive π →+ ZMod 2) :
    SL2Character.IsCentral fun γ => (centralRepOfClass c γ : Matrix (Fin 2) (Fin 2) ℂ).trace :=
  ⟨centralRepOfClass c, fun γ => show (-1 : SL(2, ℂ)) ^ (c (.ofMul γ)).val = 1 ∨
      (-1 : SL(2, ℂ)) ^ (c (.ofMul γ)).val = -1 from
    (Nat.even_or_odd (c (.ofMul γ)).val).imp (fun h => h.neg_one_pow) fun h => h.neg_one_pow,
    fun _ => rfl⟩

/-- `tr ρ_c(γ) = 2 (-1)^{c(γ)}`: `ρ_c(γ) = -I` exactly when `c(γ) ≠ 0`. -/
theorem trace_centralRepOfClass (c : Additive π →+ ZMod 2) (γ : π) :
    (centralRepOfClass c γ : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * (-1) ^ (c (.ofMul γ)).val := by
  change Matrix.trace ((((-1 : SL(2, ℂ)) ^ (c (.ofMul γ)).val : SL(2, ℂ)) :
    Matrix (Fin 2) (Fin 2) ℂ)) = _
  rcases Nat.even_or_odd (c (.ofMul γ)).val with h | h
  · rw [h.neg_one_pow, h.neg_one_pow]
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, mul_one]
  · rw [h.neg_one_pow, h.neg_one_pow]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, mul_neg, mul_one]

/-- The zero class gives the trivial representation. -/
theorem centralRepOfClass_zero : centralRepOfClass (0 : Additive π →+ ZMod 2) = 1 :=
  MonoidHom.ext fun γ => show (-1 : SL(2, ℂ)) ^ ((0 : Additive π →+ ZMod 2) (.ofMul γ)).val = 1 by
    rw [AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero]

end Central

section Reduced

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] [ChartedSpace HM M]
  [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ EM = 3)] (o : ManifoldOrientation IM M)
  (ζ : ℂˣ)

/-- The class in `π₁(M)` of the core of the component `k` of `L`. -/
def coreClass (L : FramedLink M) (k : L.ι) : PathConnectedSpace.FundamentalGroup M :=
  FundamentalGroup.Concat.mk (((PathConnectedSpace.somePath _ _).trans
      ((L.toFun k).comp ⟨fun θ => (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩).circleLoop).trans
      (PathConnectedSpace.somePath _ _).symm)

/-- In `S_{ζ,ρ}(M)`, `[L ∪ T_N(K)] = -tr ρ(K) [L]` (the classical shadow relation, sign `-`). -/
theorem reduced_thread_eq (ρ : PathConnectedSpace.FundamentalGroup M →* SL(2, ℂ))
    (L : FramedLink M) (k : L.ι) :
    (Submodule.Quotient.mk (threadComponents M o ℂ ζ L fun j =>
        if j = k then Polynomial.Chebyshev.C ℂ (orderOf ((ζ : ℂ) ^ 2)) else Polynomial.X) :
        reducedSkeinModule o ζ ρ) =
      -(ρ (coreClass L k) : Matrix (Fin 2) (Fin 2) ℂ).trace •
        (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (L.sublink {k}ᶜ))
          1)) : reducedSkeinModule o ζ ρ) := by
  rw [neg_smul, eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨L, k, rfl⟩

/-- At `ζ = -1` (`N = 1`, `T_1 = z`) and `ρ` trivial: `[L ∪ K] = -2 [L]` in `S_{-1,1}(M)`, the
Bullock–Przytycki–Sikora sign `K ↦ -t_K` with `t_K(1) = 2`. -/
theorem reduced_negOne_trivial (L : FramedLink M) (k : L.ι) :
    (Submodule.Quotient.mk (threadComponents M o ℂ (-1) L fun _ => Polynomial.X) :
        reducedSkeinModule o (-1) 1) =
      (-2 : ℂ) • (Submodule.Quotient.mk (Submodule.Quotient.mk
        (Finsupp.single (Quot.mk _ (L.sublink {k}ᶜ)) 1)) : reducedSkeinModule o (-1) 1) := by
  have hN : orderOf (((-1 : ℂˣ) : ℂ) ^ 2) = 1 := by
    simp only [Units.val_neg, Units.val_one, even_two, Even.neg_pow, one_pow, orderOf_one]
  have h := reduced_thread_eq o (-1) 1 L k
  simp only [hN, Nat.cast_one, Polynomial.Chebyshev.C_one, ite_self, MonoidHom.one_apply,
    Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

/-- `m_ρ S_ζ(M)` depends only on the conjugacy class of `ρ` (through its character). -/
theorem reducedSkeinSubmodule_conj (ρ ρ' : PathConnectedSpace.FundamentalGroup M →* SL(2, ℂ))
    (g : SL(2, ℂ)) (h : ∀ γ, ρ' γ = g * ρ γ * g⁻¹) :
    reducedSkeinSubmodule o ζ ρ' = reducedSkeinSubmodule o ζ ρ := by
  have ht : ∀ γ, (ρ' γ : Matrix (Fin 2) (Fin 2) ℂ).trace = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).trace :=
    fun γ => by
      rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  simp only [reducedSkeinSubmodule, ht]

/-- Characterisation: `f` has classical shadow `[ρ]` iff it kills `m_ρ S_ζ(M)`, i.e. factors
through `S_{ζ,ρ}(M)`. -/
theorem hasClassicalShadow_mk_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : PathConnectedSpace.FundamentalGroup M →* SL(2, ℂ)) (f : skeinModule M o ℂ ζ →ₗ[ℂ] W) :
    HasClassicalShadow o ζ f (sl2CharacterVariety.mk ρ) ↔
      reducedSkeinSubmodule o ζ ρ ≤ LinearMap.ker f := by
  have ht : ∀ (L : FramedLink M) (k : L.ι), sl2CharacterVariety.loopTrace
      ((L.toFun k).comp ⟨fun θ => (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩).circleLoop (sl2CharacterVariety.mk ρ) =
      (ρ (coreClass L k) : Matrix (Fin 2) (Fin 2) ℂ).trace := fun L k =>
    sl2CharacterVariety.trace_mk ρ (coreClass L k)
  simp only [HasClassicalShadow, ht]
  rw [reducedSkeinSubmodule, Submodule.span_le]
  constructor
  · rintro h _ ⟨L, k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, h L k, neg_smul]
    exact neg_add_cancel _
  · intro h L k
    have hx := h ⟨L, k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul] at hx
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact hx

/-- The quotient map `S_ζ(M) → S_{ζ,ρ}(M)` has classical shadow `[ρ]`. -/
theorem mkQ_hasClassicalShadow (ρ : PathConnectedSpace.FundamentalGroup M →* SL(2, ℂ)) :
    HasClassicalShadow o ζ
      ((reducedSkeinSubmodule o ζ ρ).mkQ : skeinModule M o ℂ ζ →ₗ[ℂ] reducedSkeinModule o ζ ρ)
      (sl2CharacterVariety.mk ρ) :=
  (hasClassicalShadow_mk_iff o ζ ρ _).2 (Submodule.ker_mkQ _).ge

end Reduced

section RT

variable (o₃ : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

/-- `ω_1 = 0`: the sum `∑_{i=0}^{-1}` is empty. -/
theorem halfKirbyColor_one : halfKirbyColor o₃ 1 = 0 := by
  simp only [halfKirbyColor, Nat.sub_self, Nat.zero_div, Finset.range_zero, Finset.sum_empty]

/-- `ω_N` is `kirbyColor` at `r = (N + 1)/2`: `(N - 3)/2 + 1 = (N - 1)/2` terms for odd `N ≥ 3`. -/
theorem halfKirbyColor_eq_kirbyColor (N : ℕ) :
    halfKirbyColor o₃ N = kirbyColor o₃ ((N + 1) / 2) := by
  rw [halfKirbyColor, kirbyColor, show (N + 1) / 2 - 1 = (N - 1) / 2 by omega]

/-- `U_-` is the mirror of `U_+`: its push-off at `θ = 1` has height `-1/8` (`+1/8` for `U_+`). -/
theorem negativeUnknot_height :
    (FramedLink.negativeUnknot.toFun () (1, ⟨1 / 2, by norm_num, by norm_num⟩, 1)).2.2 =
      -1 / 8 := by
  simp only [FramedLink.negativeUnknot, FramedLink.positiveUnknot, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, Circle.coe_one, Complex.one_re, Complex.one_im, one_mul, zero_mul,
    sub_zero]
  norm_num

/-- `U_-` and `U_+` have the same core `θ ↦ (θ, ½, ½)`: the mirror fixes the plane `z = 0`. -/
theorem negativeUnknot_core (θ : Circle) :
    FramedLink.negativeUnknot.toFun () (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩) =
    FramedLink.positiveUnknot.toFun () (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩) := by
  simp only [FramedLink.negativeUnknot, FramedLink.positiveUnknot, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, sub_self, mul_zero, zero_div, neg_zero]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
variable (P : FramedLink (ℝ × ℝ × ℝ)) {M : Type*} [TopologicalSpace M] (e : M ≃ₜ P.surgery)
  [ChartedSpace HM M] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ EM = 3)] (o : ManifoldOrientation IM M) (ζ : ℂˣ)

omit [ChartedSpace HM M] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ EM = 3)] in
/-- `IsSurgeryImage` is not vacuous: `(L, S)` presents no link of `M ≅ S³_P` when the number of
surgery components `S` differs from that of `P`. -/
theorem not_isSurgeryImage_of_card_ne (L : FramedLink (ℝ × ℝ × ℝ)) (S : Set L.ι)
    (L₀ : FramedLink M) (h : Nat.card S ≠ Nat.card P.ι) : ¬ P.IsSurgeryImage e L S L₀ :=
  fun ⟨eS, _, _⟩ => h (Nat.card_congr eS)

end RT

end Kauffman.ReducedSkeinSanity
