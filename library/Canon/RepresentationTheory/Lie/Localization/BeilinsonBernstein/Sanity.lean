import Canon.RepresentationTheory.Lie.Localization.BeilinsonBernstein
import Canon.AlgebraicGeometry.DModule.TwistedFlag.Sanity

noncomputable section

universe u

open CategoryTheory Limits ZeroObject
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section TensorSelf

variable {U D : Type u} [Ring U] [Ring D] (φ : U →+* D)

/-- The relations `φ(u) ⊗ v - 1 ⊗ uv` of `D ⊗_U U`. -/
def tensorRel : Submodule D (D ⊗[ℤ] U) :=
  Submodule.span D (Set.range fun p : U × U => φ p.1 ⊗ₜ[ℤ] p.2 - (1 : D) ⊗ₜ[ℤ] (p.1 • p.2))

/-- The multiplication map `D ⊗_ℤ U → D`, `d ⊗ u ↦ dφ(u)`. -/
def tensorInductionMul : D ⊗[ℤ] U →ₗ[D] D :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun d => (LinearMap.mulLeft ℤ d).comp φ.toAddMonoidHom.toIntLinearMap
      map_add' := fun d d' => LinearMap.ext fun u => add_mul d d' (φ u)
      map_smul' := fun c d => LinearMap.ext fun u => mul_assoc c d (φ u) }

/-- `D ⊗_U U ≅ D`, `d ⊗ u ↦ dφ(u)`, inverse `d ↦ d ⊗ 1`. -/
def tensorSelfEquiv : (D ⊗[ℤ] U ⧸ tensorRel φ) ≃ₗ[D] D :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (tensorRel φ) (tensorInductionMul φ) (Submodule.span_le.2 (by
      rintro _ ⟨⟨u, v⟩, rfl⟩
      change tensorInductionMul φ (φ u ⊗ₜ[ℤ] v - (1 : D) ⊗ₜ[ℤ] (u • v)) = 0
      rw [map_sub]
      change φ u * φ v - 1 * φ (u • v) = 0
      rw [smul_eq_mul, map_mul, one_mul, sub_self])))
    { toFun := fun d => Submodule.Quotient.mk (d ⊗ₜ[ℤ] (1 : U))
      map_add' := fun d d' => by rw [TensorProduct.add_tmul, Submodule.Quotient.mk_add]
      map_smul' := fun c d => rfl }
    (LinearMap.ext fun d => by
      change d * φ 1 = d
      rw [map_one, mul_one])
    (Submodule.linearMap_qext _ (TensorProduct.AlgebraTensorModule.ext fun d u => by
      change (Submodule.Quotient.mk ((d * φ u) ⊗ₜ[ℤ] (1 : U)) : D ⊗[ℤ] U ⧸ tensorRel φ) =
        Submodule.Quotient.mk (d ⊗ₜ[ℤ] u)
      rw [Submodule.Quotient.eq]
      have h1 : φ u ⊗ₜ[ℤ] (1 : U) - (1 : D) ⊗ₜ[ℤ] (u • (1 : U)) ∈ tensorRel φ :=
        Submodule.subset_span ⟨(u, 1), rfl⟩
      have h2 := (tensorRel φ).smul_mem d h1
      simp only [smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h2
      exact h2))

end TensorSelf

namespace LieAlgebra

open ActionEnveloping

variable {k A L : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra k A]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] (α : L →ₗ⁅k⁆ Derivation k A A)
  (η : abstractCartan k L →ₗ[k] A ⊗[k] L) (l' : Module.Dual k (abstractCartan k L))
  [IsKilling k L] (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable k H L] (b : (IsKilling.rootSystem H).Base) (l : Module.Dual k H)

/-- In `Γ(Y, D_λ)`, `[ξ, f] = τ(ξ)f` for the image of `ξ ∈ 𝔤` under `U_θ → Γ(Y, D_λ)` and a
function `f` on `Y`: `U_θ` acts through the vector fields of `𝔤` (for every `λ`).
Catalogue: rt-def-algebra-u-u-j-u-canonical-morphism-u. -/
theorem centralQuotientToTwistedDiffOpAt_commutator
    (h : ∀ z ∈ IsKilling.infinitesimalCharacterKernel H b l,
      envelopingToTwistedDiffOpAt α η l' (z : UniversalEnvelopingAlgebra k L) = 0)
    (ξ : L) (a : A) :
    IsKilling.centralQuotientToTwistedDiffOpAt α η l' H b l h
        (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ)) *
        (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofFun α a)) : TwistedDiffOpAt α η l') -
      (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofFun α a)) : TwistedDiffOpAt α η l') *
        IsKilling.centralQuotientToTwistedDiffOpAt α η l' H b l h
          (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ)) =
      RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofFun α (α ξ a))) := by
  have hι : IsKilling.centralQuotientToTwistedDiffOpAt α η l' H b l h
      (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ)) =
      (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofLie α ξ)) : TwistedDiffOpAt α η l') := by
    rw [IsKilling.centralQuotientToTwistedDiffOpAt, RingQuot.liftAlgHom_mkAlgHom_apply,
      envelopingToTwistedDiffOpAt, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hr := RingQuot.mkAlgHom_rel k (Rel.anchor (α := α) ξ a)
  simp only [map_mul, map_add] at hr
  change ofLie α ξ * ofFun α a = ofFun α a * ofLie α ξ + ofFun α (α ξ a) at hr
  have hr' := congrArg
    (fun z => (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ z) : TwistedDiffOpAt α η l')) hr
  simp only [map_mul, map_add] at hr'
  rw [hι, hr']
  abel

/-- Agreement with `D_X`: for `λ = -ρ` (and `η` with values in `b°`) the composite of
`U_θ → Γ(Y, D_{-ρ})` with the action of `D_{-ρ}` on `O_Y` (functions by multiplication) sends `ξ`
to the vector field `τ(ξ)`.
Catalogue: rt-def-algebra-u-u-j-u-canonical-morphism-u. -/
theorem exists_toEnd_centralQuotientToTwistedDiffOpAt (hη : ∀ s, η s ∈ actionIsotropy α)
    (h : ∀ z ∈ IsKilling.infinitesimalCharacterKernel H b l,
      envelopingToTwistedDiffOpAt α η (-abstractRho k L) (z : UniversalEnvelopingAlgebra k L) = 0) :
    ∃ ψ : TwistedDiffOpAt α η (-abstractRho k L) →ₐ[k] Module.End k A,
      (∀ a, ψ (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofFun α a))) =
        LinearMap.mul k A a) ∧
      ∀ ξ, ψ (IsKilling.centralQuotientToTwistedDiffOpAt α η (-abstractRho k L) H b l h
        (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ))) = (α ξ : A →ₗ[k] A) := by
  obtain ⟨ψ, h1, h2⟩ := exists_twistedDiffOpAt_neg_rho_toEnd α η hη
  refine ⟨ψ, h1, fun ξ => ?_⟩
  have hι : IsKilling.centralQuotientToTwistedDiffOpAt α η (-abstractRho k L) H b l h
      (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ)) =
      (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofLie α ξ)) :
        TwistedDiffOpAt α η (-abstractRho k L)) := by
    rw [IsKilling.centralQuotientToTwistedDiffOpAt, RingQuot.liftAlgHom_mkAlgHom_apply,
      envelopingToTwistedDiffOpAt, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [hι, h2]

variable (h : ∀ z ∈ IsKilling.infinitesimalCharacterKernel H b l,
  envelopingToTwistedDiffOpAt α η l' (z : UniversalEnvelopingAlgebra k L) = 0)

/-- `Δ_λ(U_θ) = D_λ ⊗_{U_θ} U_θ ≅ D_λ`.
Catalogue: rt-con-beilinson-bernstein-localization-functor. -/
theorem nonempty_beilinsonBernsteinLocalization_obj_self_iso :
    Nonempty ((IsKilling.beilinsonBernsteinLocalization α η l' H b l h).obj
      (ModuleCat.of _ (IsKilling.CentralQuotient H b l)) ≅
        ModuleCat.of _ (TwistedDiffOpAt α η l')) :=
  ⟨LinearEquiv.toModuleIso
    (tensorSelfEquiv (IsKilling.centralQuotientToTwistedDiffOpAt α η l' H b l h).toRingHom)⟩

/-- `Δ_λ(V)` is balanced over `U_θ`: `φ(u) ⊗ v = 1 ⊗ uv`, `φ : U_θ → Γ(Y, D_λ)` the canonical
morphism.
Catalogue: rt-con-beilinson-bernstein-localization-functor. -/
theorem beilinsonBernsteinLocalization_balanced
    (V : ModuleCat.{u} (IsKilling.CentralQuotient H b l)) (c : IsKilling.CentralQuotient H b l)
    (v : V) :
    (Submodule.Quotient.mk (IsKilling.centralQuotientToTwistedDiffOpAt α η l' H b l h c ⊗ₜ[ℤ] v) :
      (IsKilling.beilinsonBernsteinLocalization α η l' H b l h).obj V) =
      Submodule.Quotient.mk ((1 : TwistedDiffOpAt α η l') ⊗ₜ[ℤ] (c • v)) :=
  (Submodule.Quotient.eq ..).2 (Submodule.subset_span ⟨(c, v), rfl⟩)

/-- Degenerate case: `L^jΔ_λ = 0` for `j > 0`.
Catalogue: rt-con-left-derived-functors-l-j-localization-functor. -/
theorem isZero_beilinsonBernsteinLocalizationLeftDerived_of_pos {j : ℤ} (hj : 0 < j)
    (V : ModuleCat.{u} (IsKilling.CentralQuotient H b l)) :
    IsZero ((IsKilling.beilinsonBernsteinLocalizationLeftDerived α η l' H b l h j).obj V) := by
  rw [IsKilling.beilinsonBernsteinLocalizationLeftDerived, if_pos hj]
  exact (isZero_zero _).obj V

/-- `L^{-n}Δ_λ(P) = 0` for `n ≥ 1` and `P` a projective `U_θ`-module.
Catalogue: rt-con-left-derived-functors-l-j-localization-functor. -/
theorem isZero_beilinsonBernsteinLocalizationLeftDerived_projective (n : ℕ)
    (P : ModuleCat.{u} (IsKilling.CentralQuotient H b l)) [Projective P] :
    IsZero ((IsKilling.beilinsonBernsteinLocalizationLeftDerived α η l' H b l h
      (-((n + 1 : ℕ) : ℤ))).obj P) := by
  rw [IsKilling.beilinsonBernsteinLocalizationLeftDerived, if_neg (by omega)]
  exact Functor.isZero_leftDerived_obj_projective_succ _ n P

/-- `L^0Δ_λ(U_θ) ≅ D_λ` (`L^0Δ_λ = Δ_λ` on projectives).
Catalogue: rt-con-left-derived-functors-l-j-localization-functor. -/
theorem nonempty_beilinsonBernsteinLocalizationLeftDerived_zero_obj_self_iso :
    Nonempty ((IsKilling.beilinsonBernsteinLocalizationLeftDerived α η l' H b l h 0).obj
      (ModuleCat.of _ (IsKilling.CentralQuotient H b l)) ≅
        ModuleCat.of _ (TwistedDiffOpAt α η l')) := by
  have : Projective (ModuleCat.of (IsKilling.CentralQuotient H b l)
      (IsKilling.CentralQuotient H b l)) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit _)
  rw [IsKilling.beilinsonBernsteinLocalizationLeftDerived, if_neg (lt_irrefl (0 : ℤ))]
  exact ⟨asIso ((IsKilling.beilinsonBernsteinLocalization α η l' H b l h).fromLeftDerivedZero.app
      (ModuleCat.of _ (IsKilling.CentralQuotient H b l))) ≪≫ LinearEquiv.toModuleIso
    (tensorSelfEquiv (IsKilling.centralQuotientToTwistedDiffOpAt α η l' H b l h).toRingHom)⟩

/-- If `𝔤` acts by zero on `V`, so does `b_x` on its restriction. -/
theorem restrict_ι_smul_eq_zero (V : ModuleCat.{u} (IsKilling.CentralQuotient H b l))
    (hV : ∀ (ξ : L) (v : V),
      (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ) :
        IsKilling.CentralQuotient H b l) • v = 0)
    (x : borelSubalgebras k L) (y : x.1)
    (w : (ModuleCat.restrictScalars ((RingQuot.mkRingHom _ : UniversalEnvelopingAlgebra k L →+*
      IsKilling.CentralQuotient H b l).comp x.1.envelopingIncl)).obj V) :
    UniversalEnvelopingAlgebra.ι k y • w = 0 := by
  have h1 : x.1.envelopingIncl (UniversalEnvelopingAlgebra.ι k y) =
      UniversalEnvelopingAlgebra.ι k (y : L) := UniversalEnvelopingAlgebra.lift_ι_apply ..
  rw [ModuleCat.restrictScalars.smul_def, RingHom.comp_apply, h1, ← RingQuot.mkAlgHom_coe k]
  exact hV y w

/-- If `𝔤` acts by zero on `V`, `b_x` acts by zero on `H_0(n_x, V)`. -/
theorem borelCoinvariants_ι_smul_eq_zero (V : ModuleCat.{u} (IsKilling.CentralQuotient H b l))
    (hV : ∀ (ξ : L) (v : V),
      (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ) :
        IsKilling.CentralQuotient H b l) • v = 0)
    (x : borelSubalgebras k L) (y : x.1) (m : IsKilling.borelCoinvariants H b l V x) :
    UniversalEnvelopingAlgebra.ι k y • m = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (p := _) m
  have h0 := restrict_ι_smul_eq_zero H b l V hV x y w
  have h1 : (Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι k y • w) :
      IsKilling.borelCoinvariants H b l V x) = 0 := by
    rw [h0]
    rfl
  exact h1

/-- Degenerate case: the zero module has no exponent (unless `X = ∅`): `H_0(n_x, 0) = 0`.
Catalogue: rt-def-exponent-finitely-generated-u-module. -/
theorem isEmpty_of_isExponent_of_subsingleton
    (V : ModuleCat.{u} (IsKilling.CentralQuotient H b l)) [Subsingleton V]
    (μ : Module.Dual k (abstractCartan k L)) (hμ : IsKilling.IsExponent H b l V μ) :
    IsEmpty (borelSubalgebras k L) := by
  obtain ⟨U, -, hU, hS⟩ := hμ
  rw [← not_nonempty_iff]
  intro hX
  obtain ⟨x, hx⟩ := hU.nonempty_iff.2 hX
  obtain ⟨m, hm, -⟩ := hS x hx
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (p := _) m
  apply hm
  have hw : w = 0 := Subsingleton.elim (α := (V : Type u)) w 0
  subst hw
  rfl

/-- A nonzero `U_θ`-module on which `𝔤` acts by zero has the exponent `-ρ` (`H_0(n_x, V) = V`
with `h` acting by `0 = (-ρ + ρ)`).
Catalogue: rt-def-exponent-finitely-generated-u-module. -/
theorem isExponent_neg_rho_of_trivial (V : ModuleCat.{u} (IsKilling.CentralQuotient H b l))
    [Nontrivial V]
    (hV : ∀ (ξ : L) (v : V),
      (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ) :
        IsKilling.CentralQuotient H b l) • v = 0) :
    IsKilling.IsExponent H b l V (-abstractRho k L) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨Set.univ, isOpen_univ, dense_univ, fun x _ =>
    ⟨Submodule.Quotient.mk v, ?_, fun s y _ => ⟨1, ?_⟩⟩⟩
  · intro h0
    apply hv
    have hmem := (Submodule.Quotient.mk_eq_zero ..).1 h0
    clear h0 hv
    change (v : (ModuleCat.restrictScalars ((RingQuot.mkRingHom _ :
      UniversalEnvelopingAlgebra k L →+* IsKilling.CentralQuotient H b l).comp
        x.1.envelopingIncl)).obj V) = 0
    induction hmem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨n, w⟩, rfl⟩ := hz
      exact restrict_ι_smul_eq_zero H b l V hV x n w
    | zero => rfl
    | add _ _ _ _ h1 h2 =>
      rw [h1, h2]
      exact add_zero _
    | smul r _ _ h1 =>
      rw [h1]
      exact (smul_zero r : r • (0 : (ModuleCat.restrictScalars ((RingQuot.mkRingHom _ :
        UniversalEnvelopingAlgebra k L →+* IsKilling.CentralQuotient H b l).comp
          x.1.envelopingIncl)).obj V) = 0)
  · simp only [neg_add_cancel, LinearMap.zero_apply, map_zero, sub_zero, pow_one]
    exact borelCoinvariants_ι_smul_eq_zero H b l V hV x y _

/-- Non-instance: on a `U_θ`-module on which `𝔤` acts by zero, no `μ ≠ -ρ` is an exponent
(`X ≠ ∅`): the weight is shifted by `ρ`.
Catalogue: rt-def-exponent-finitely-generated-u-module. -/
theorem not_isExponent_of_trivial (V : ModuleCat.{u} (IsKilling.CentralQuotient H b l))
    (hV : ∀ (ξ : L) (v : V),
      (RingQuot.mkAlgHom k _ (UniversalEnvelopingAlgebra.ι k ξ) :
        IsKilling.CentralQuotient H b l) • v = 0)
    [Nonempty (borelSubalgebras k L)] (μ : Module.Dual k (abstractCartan k L))
    (hμ : μ ≠ -abstractRho k L) : ¬ IsKilling.IsExponent H b l V μ := by
  rintro ⟨U, -, hU, hS⟩
  obtain ⟨s, hs⟩ : ∃ s, (μ + abstractRho k L) s ≠ 0 := by
    by_contra! H'
    exact hμ (eq_neg_of_add_eq_zero_left (LinearMap.ext H'))
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨m, hm, hw⟩ := hS x hx
  obtain ⟨y, hy⟩ := LieSubmodule.Quotient.surjective_mk' _ (abstractCartanToFibre k L x s)
  obtain ⟨n, hn⟩ := hw s y hy.symm
  generalize (μ + abstractRho k L) s = c at hs hn
  have hstep : ∀ m' : IsKilling.borelCoinvariants H b l V x,
      (UniversalEnvelopingAlgebra.ι k y - algebraMap k _ c) • m' =
        (-algebraMap k (UniversalEnvelopingAlgebra k x.1) c) • m' :=
    fun m' => by
      rw [sub_smul, borelCoinvariants_ι_smul_eq_zero H b l V hV x y m', neg_smul]
      exact zero_sub _
  have key : ∀ j : ℕ, (UniversalEnvelopingAlgebra.ι k y - algebraMap k _ c) ^ j • m =
      (-algebraMap k (UniversalEnvelopingAlgebra k x.1) c) ^ j • m := by
    intro j
    induction j with
    | zero => simp only [pow_zero]
    | succ j ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, ih, hstep]
  rw [key, ← map_neg, ← map_pow] at hn
  have hd : (-c) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hs)
  apply hm
  calc m = algebraMap k (UniversalEnvelopingAlgebra k x.1) (((-c) ^ n)⁻¹ * (-c) ^ n) • m := by
        rw [inv_mul_cancel₀ hd, map_one, one_smul]
    _ = 0 := by rw [map_mul, mul_smul, hn, smul_zero]

omit [CharZero k] [FiniteDimensional k L] [IsKilling k L] in
/-- The Plücker basic sets `{x | p(φ(⋀ⁿ b_x)) ≢ 0}` are open in the flag variety.
Catalogue: rt-def-exponent-finitely-generated-u-module. -/
theorem isOpen_pluckerBasic (n m : ℕ) (φ : Fin m → Module.Dual k (⋀[k]^n L))
    (p : MvPolynomial (Fin m) k) :
    IsOpen {x : borelSubalgebras k L | Module.finrank k x.1 = n ∧ ∃ v : Fin n → L,
      (∀ i, v i ∈ x.1) ∧ MvPolynomial.eval (fun i => φ i (exteriorPower.ιMulti k n v)) p ≠ 0} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨n, m, φ, p, rfl⟩

end LieAlgebra
