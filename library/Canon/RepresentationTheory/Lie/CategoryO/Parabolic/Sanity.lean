import Canon.RepresentationTheory.Lie.CategoryO.Parabolic
import Canon.AlgebraicGeometry.DModule.DirectImage
import Mathlib.Algebra.Polynomial.Basis

universe u w

open CategoryTheory LieAlgebra Module TensorProduct MulOpposite
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

open Classical in
/-- The rational weight `-ρ`, `n ↦ -½ Σ_{β > 0} ⟨β, n⟩`. -/
noncomputable def negRho (b : P.Base) : N →+ ℚ where
  toFun n := -(∑ i ∈ Finset.univ.filter b.IsPos, ((P.root' i n : ℤ) : ℚ)) / 2
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Int.cast_add, Finset.sum_add_distrib]; ring

/-- `-ρ` lies on every `-ρ`-shifted coroot hyperplane, so it is not dominant regular (if there is a
root).
Catalogue: rt-def-dominant-regular-rational-weight. -/
theorem not_isDominantRegularRational_negRho [Nonempty ι] (b : P.Base) :
    ¬ b.IsDominantRegularRational (negRho b) := by
  rintro ⟨h, -⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact h j (by simp only [negRho, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RootPairing.pairing]; ring)

/-- A weight with `⟨λ, α̌⟩ = -1` on a positive coroot is not dominant.
Catalogue: rt-def-dominant-regular-rational-weight. -/
theorem not_isDominantRegularRational_of_eq_neg_one (b : P.Base) (l : N →+ ℚ) {j : ι}
    (hj : b.IsPos j) (hl : l (P.coroot j) = -1) : ¬ b.IsDominantRegularRational l :=
  fun h => h.2 j hj 0 (by rw [hl]; norm_num)

/-- With no roots (a torus) every rational weight is dominant regular.
Catalogue: rt-def-dominant-regular-rational-weight. -/
theorem isDominantRegularRational_of_isEmpty [IsEmpty ι] (b : P.Base) (l : N →+ ℚ) :
    b.IsDominantRegularRational l :=
  ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩

end RootPairing.Base

section Zeta

variable {N : Type*} [AddCommGroup N]

/-- `ζ = exp(2πiλ) = 1` for an integral weight `λ`.
Catalogue: rt-def-dominant-regular-rational-weight. -/
theorem expTwoPiI_intCast (f : N →+ ℤ) : ((Int.castAddHom ℚ).comp f).expTwoPiI = 1 := by
  ext n
  show Complex.exp (2 * Real.pi * Complex.I * (((f n : ℤ) : ℚ) : ℂ)) = 1
  rw [Rat.cast_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I (f n)

/-- `ζ(n) = exp(2πi/4) = i` when `λ(n) = 1/4` (the sign of the exponent is `+`).
Catalogue: rt-def-dominant-regular-rational-weight. -/
theorem expTwoPiI_quarter (l : N →+ ℚ) (n : N) (hl : l n = 1 / 4) :
    l.expTwoPiI n = Complex.I := by
  show Complex.exp (2 * Real.pi * Complex.I * (l n : ℂ)) = Complex.I
  rw [hl, show 2 * (Real.pi : ℂ) * Complex.I * (((1 / 4 : ℚ)) : ℂ) = Real.pi / 2 * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

end Zeta

section Exp

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- `exp(0) = id`.
Catalogue: rt-con-identification-highest-weight-modules-subcategory-mfg. -/
theorem locallyNilpotentExp_zero (v : V) : (0 : Module.End K V).locallyNilpotentExp v = v := by
  unfold Module.End.locallyNilpotentExp
  by_cases hv : v = 0
  · subst hv; simp
  · have h1 : sInf {n | ((0 : Module.End K V) ^ n) v = 0} = 1 := by
      apply le_antisymm (Nat.sInf_le (by simp))
      refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
      rcases Nat.sInf_eq_zero.1 h0 with h | h
      · exact hv (by simpa using h)
      · have h1m : (1 : ℕ) ∈ {n | ((0 : Module.End K V) ^ n) v = 0} := by simp
        rw [h] at h1m
        simp at h1m
    rw [h1]; simp

/-- If `f³v = 0 ≠ f²v` then `exp(f)v = v + fv + f²v/2`.
Catalogue: rt-con-identification-highest-weight-modules-subcategory-mfg. -/
theorem locallyNilpotentExp_of_pow_three (f : Module.End K V) (v : V) (h2 : (f ^ 2) v ≠ 0)
    (h3 : (f ^ 3) v = 0) : f.locallyNilpotentExp v = v + f v + (2 : K)⁻¹ • (f ^ 2) v := by
  have hs : sInf {n | (f ^ n) v = 0} = 3 := by
    apply le_antisymm (Nat.sInf_le h3)
    refine le_csInf ⟨3, h3⟩ fun n hn => ?_
    by_contra hlt
    have hn' : (f ^ n) v = 0 := hn
    apply h2
    have : f ^ 2 = f ^ (2 - n) * f ^ n := by rw [← pow_add]; congr 1; omega
    rw [this, Module.End.mul_apply, hn', map_zero]
  rw [Module.End.locallyNilpotentExp, hs]
  simp [Finset.sum_range_succ, Nat.factorial_two]

end Exp

namespace UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L]

/-- Every finite-dimensional `𝔤`-module is a highest weight module (a finite-dimensional
irreducible module with a `𝔟₀`-highest weight vector is one).
Catalogue: rt-def-highest-weight-module. -/
theorem highestWeightModule_of_finiteDimensional (𝔟 : LieSubalgebra K L)
    (M : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) [FiniteDimensional K M] :
    highestWeightModule 𝔟 M :=
  ⟨Module.Finite.of_restrictScalars_finite K _ M,
    fun _ => ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ _ => Submodule.mem_top⟩⟩

/-- `ℕ →₀ K` as a type for the trivial `𝔤`-module of countable dimension. -/
def TrivialRep (K : Type u) [Field K] : Type u := ℕ →₀ K

noncomputable instance : AddCommGroup (TrivialRep K) := inferInstanceAs (AddCommGroup (ℕ →₀ K))
noncomputable instance : Module K (TrivialRep K) := inferInstanceAs (Module K (ℕ →₀ K))
noncomputable instance : Module (UniversalEnvelopingAlgebra K L) (TrivialRep K) :=
  Module.compHom _ (counitAlgHom K L).toRingHom

/-- The trivial module of countable dimension is `U(𝔟₀)`-finite but not finitely generated, so not
a highest weight module.
Catalogue: rt-def-highest-weight-module. -/
theorem not_highestWeightModule_trivialRep (𝔟 : LieSubalgebra K L) :
    ¬ highestWeightModule 𝔟 (ModuleCat.of (UniversalEnvelopingAlgebra K L) (TrivialRep K)) := by
  rintro ⟨⟨⟨s, hs⟩⟩, -⟩
  have key : ∀ v : TrivialRep K, v ∈ Submodule.span K (s : Set (TrivialRep K)) := by
    intro v
    have hv := hs.ge (Submodule.mem_top (x := v))
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ (counitAlgHom K L c) hx
  have : Module.Finite K (ℕ →₀ K) := ⟨⟨s, eq_top_iff.2 fun v _ => key v⟩⟩
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Basis ℕ K (ℕ →₀ K))
  exact not_finite ℕ

/-- A module with a central character `χ` (e.g. `C_0`, `χ = ε`) is `Z(𝔤)`-finite.
Catalogue: rt-con-identification-highest-weight-modules-subcategory-mfg. -/
theorem centrallyFinite_of_centralCharacter (M : ModuleCat.{w} (UniversalEnvelopingAlgebra K L))
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (h : ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L), ∀ m : M,
      (z : UniversalEnvelopingAlgebra K L) • m =
        algebraMap K (UniversalEnvelopingAlgebra K L) (χ z) • m) :
    centrallyFinite K L M := by
  refine ⟨RingHom.ker χ, ?_, fun z hz m => by rw [h, RingHom.mem_ker.1 hz, map_zero, zero_smul]⟩
  have hsurj : Function.Surjective χ := fun c => ⟨algebraMap K _ c, χ.commutes c⟩
  exact LinearEquiv.finiteDimensional
    (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toLinearEquiv

end UniversalEnvelopingAlgebra

namespace UniversalEnvelopingAlgebra

section Abelian

open Polynomial

variable (K : Type u) [Field K]

/-- `a ↦ a • X`, a Lie map from the abelian Lie algebra `K` to `K[X]`. -/
noncomputable def abelianToPolynomialLie : K →ₗ⁅K⁆ K[X] where
  toFun a := a • X
  map_add' a b := add_smul a b X
  map_smul' a b := by simp only [smul_eq_mul, mul_smul, RingHom.id_apply]
  map_lie' := by
    intro a b
    simp only [Ring.lie_def, Algebra.smul_def, map_sub, map_mul]
    ring

/-- `U(K) → K[X]`, `ι 1 ↦ X`. -/
noncomputable def abelianToPolynomial : UniversalEnvelopingAlgebra K K →ₐ[K] K[X] :=
  lift K (abelianToPolynomialLie K)

theorem abelianToPolynomial_ι (x : K) : abelianToPolynomial K (ι K x) = x • X := by
  simp only [abelianToPolynomial, lift_ι_apply, abelianToPolynomialLie, LieHom.coe_mk]

theorem abelianToPolynomial_injective_comp :
    (Polynomial.aeval (ι K (1 : K))).comp (abelianToPolynomial K) = AlgHom.id K _ := by
  apply hom_ext
  ext x
  have hx : ι K x = x • ι K (1 : K) := by
    simpa using map_smul (ι K) x (1 : K)
  show Polynomial.aeval (ι K (1 : K)) (abelianToPolynomial K (ι K x)) = ι K x
  rw [abelianToPolynomial_ι, map_smul, Polynomial.aeval_X, ← hx]

theorem ι_one_pow_mem_center_abelian (n : ℕ) :
    ι K (1 : K) ^ n ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K K) := by
  refine Subalgebra.pow_mem _ (Subalgebra.mem_center_iff.2 fun u => ?_) n
  have hu : Polynomial.aeval (ι K (1 : K)) (abelianToPolynomial K u) = u := by
    rw [← AlgHom.comp_apply, abelianToPolynomial_injective_comp, AlgHom.id_apply]
  have h1 : Polynomial.aeval (ι K (1 : K)) (X : K[X]) = ι K (1 : K) := Polynomial.aeval_X _
  calc u * ι K (1 : K)
      = Polynomial.aeval (ι K (1 : K)) (abelianToPolynomial K u * X) := by rw [map_mul, hu, h1]
    _ = Polynomial.aeval (ι K (1 : K)) (X * abelianToPolynomial K u) := by rw [mul_comm]
    _ = ι K (1 : K) * u := by rw [map_mul, hu, h1]

variable {K} in
/-- A finite-dimensional space has no `K`-linear map to `K[X]` hitting every `X^n`. -/
theorem not_finiteDimensional_of_pow {W : Type*} [AddCommGroup W] [Module K W]
    (g : W →ₗ[K] K[X]) (w : ℕ → W) (hw : ∀ n, g (w n) = X ^ n) [FiniteDimensional K W] :
    False := by
  have hli : LinearIndependent K w := by
    apply LinearIndependent.of_comp g
    have : (g ∘ w) = fun n => X ^ n := funext hw
    rw [this]
    simpa [Polynomial.X_pow_eq_monomial, Polynomial.coe_basisMonomials] using
      (Polynomial.basisMonomials K).linearIndependent
  have := hli.finite
  exact not_finite ℕ

/-- `U(K)` (the abelian Lie algebra `K`) is not `Z(𝔤)`-finite over itself: `Z(U(K)) = U(K) ≅ K[X]`
acts faithfully.
Catalogue: rt-con-identification-highest-weight-modules-subcategory-mfg. -/
theorem not_centrallyFinite_self :
    ¬ centrallyFinite K K
      (ModuleCat.of (UniversalEnvelopingAlgebra K K) (UniversalEnvelopingAlgebra K K)) := by
  rintro ⟨I, hfd, hI⟩
  have hbot : ∀ z ∈ I, z = 0 := fun z hz => Subtype.ext (by simpa using hI z hz 1)
  let F := Ideal.Quotient.liftₐ I ((abelianToPolynomial K).comp (Subalgebra.center K _).val)
    (fun a ha => by rw [hbot a ha, map_zero])
  let g : (Subalgebra.center K (UniversalEnvelopingAlgebra K K) ⧸ I) →ₗ[K] K[X] :=
    { toFun := F
      map_add' := map_add F
      map_smul' := fun c v => F.toLinearMap.map_smul c v }
  exact not_finiteDimensional_of_pow g
    (fun n => Ideal.Quotient.mk I ⟨_, ι_one_pow_mem_center_abelian K n⟩)
    (fun n => by
      show abelianToPolynomial K (ι K (1 : K) ^ n) = X ^ n
      rw [map_pow, abelianToPolynomial_ι, one_smul])

end Abelian

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L]

variable (𝔭 : LieSubalgebra K L) {S : Type u} [LieRing S] [LieAlgebra K S]

/-- An `𝔰`-module restricted to `𝔭` through `twistedEnvelopingHom`. -/
noncomputable abbrev restrictedRep (π : 𝔭 →ₗ⁅K⁆ S) (χ : LieCharacter K 𝔭)
    (V : ModuleCat.{u} (UniversalEnvelopingAlgebra K S)) :=
  (ModuleCat.restrictScalars (lift K (twistedEnvelopingHom 𝔭 π χ)).toRingHom).obj V

/-- In the parabolically induced module, `x ∈ 𝔭` acts on `1 ⊗ v` as `1 ⊗ (π(x) + χ(x)) v`.
Catalogue: rt-con-exact-induction-functor-highest-weight-s-modules-highest-wei. -/
theorem parabolicInductionFunctor_smul (π : 𝔭 →ₗ⁅K⁆ S) (χ : LieCharacter K 𝔭)
    (V : ModuleCat.{u} (UniversalEnvelopingAlgebra K S)) (x : 𝔭) (v : restrictedRep 𝔭 π χ V) :
    (ι K (x : L) • Submodule.Quotient.mk (p := inductionRel 𝔭 (restrictedRep 𝔭 π χ V))
      ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] v) : (parabolicInductionFunctor 𝔭 π χ).obj V) =
      Submodule.Quotient.mk (p := inductionRel 𝔭 (restrictedRep 𝔭 π χ V))
        ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] @id (restrictedRep 𝔭 π χ V : Type u)
          ((ι K (π x) + algebraMap K _ (χ x)) • @id (V : Type u) v)) := by
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    (Submodule.Quotient.eq (inductionRel 𝔭 (restrictedRep 𝔭 π χ V))).2
      (Submodule.subset_span ⟨(x, v), rfl⟩)]
  exact congrArg (fun w => Submodule.Quotient.mk (p := inductionRel 𝔭 (restrictedRep 𝔭 π χ V))
    ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] @id (restrictedRep 𝔭 π χ V : Type u) w))
    (congrArg (· • @id (V : Type u) v)
      (lift_ι_apply (R := K) (f := twistedEnvelopingHom 𝔭 π χ) (x := x)))

/-- The induced module `U(𝔤) ⊗_{U(𝔭)} M` is generated by `1 ⊗ M`.
Catalogue: rt-con-exact-induction-functor-highest-weight-s-modules-highest-wei. -/
theorem inductionFunctor_span_generators (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭)) :
    Submodule.span (UniversalEnvelopingAlgebra K L) (Set.range fun m : M =>
      Submodule.Quotient.mk (p := inductionRel 𝔭 M)
        ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] m)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  induction y using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.induction_on with
    | zero => rw [Submodule.Quotient.mk_zero]; exact zero_mem _
    | tmul c m =>
      have : (c ⊗ₜ[K] m : UniversalEnvelopingAlgebra K L ⊗[K] M) =
          c • ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add a c ha hc => rw [Submodule.Quotient.mk_add]; exact add_mem ha hc

/-- `inductionRel 𝔭 M` is the relation submodule of `inducedModule 𝔭 ρ` for the action
`ρ x m = x • m` of `𝔭` on `M`: the two presentations of `U(𝔤) ⊗_{U(𝔭)} M` agree.
Catalogue: rt-con-exact-induction-functor-highest-weight-s-modules-highest-wei. -/
theorem inductionRel_eq_span (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭))
    (ρ : 𝔭 →ₗ⁅K⁆ Module.End K M) (hρ : ∀ x m, ρ x m = ι K x • m) :
    inductionRel 𝔭 M = Submodule.span (UniversalEnvelopingAlgebra K L) (Set.range
      fun p : 𝔭 × M ↦ ι K (p.1 : L) ⊗ₜ[K] p.2 -
        (1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] ρ p.1 p.2) := by
  simp only [inductionRel, hρ]

/-- `K` as a type for the one-dimensional trivial `𝔭`-module. -/
def TrivialLine (K : Type u) [Field K] : Type u := K

noncomputable instance : AddCommGroup (TrivialLine K) := inferInstanceAs (AddCommGroup K)
noncomputable instance : Module (UniversalEnvelopingAlgebra K 𝔭) (TrivialLine K) :=
  Module.compHom K (counitAlgHom K 𝔭).toRingHom

/-- `a ⊗ m ↦ ε(a) e(m)`, `U(𝔤) ⊗_K M → K` for a `K`-linear `e : M → K`. -/
noncomputable def inductionAug (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭))
    (e : M →ₗ[K] K) : UniversalEnvelopingAlgebra K L ⊗[K] M →ₗ[K] K :=
  LinearMap.mul' K K ∘ₗ TensorProduct.map (counitAlgHom K L).toLinearMap e

theorem inductionAug_tmul (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭)) (e : M →ₗ[K] K)
    (a : UniversalEnvelopingAlgebra K L) (m : M) :
    inductionAug 𝔭 M e (a ⊗ₜ[K] m) = counitAlgHom K L a * e m := by
  simp only [inductionAug, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply, LinearMap.mul'_apply]

theorem inductionAug_smul (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭)) (e : M →ₗ[K] K)
    (u : UniversalEnvelopingAlgebra K L) (t : UniversalEnvelopingAlgebra K L ⊗[K] M) :
    inductionAug 𝔭 M e (u • t) = counitAlgHom K L u * inductionAug 𝔭 M e t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | tmul a m =>
    rw [TensorProduct.smul_tmul', inductionAug_tmul, inductionAug_tmul, smul_eq_mul, map_mul,
      mul_assoc]
  | add t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', mul_add]

/-- The induced module is nonzero when some `K`-linear `e : M → K` kills the `𝔭`-action and does
not vanish (`a ⊗ m ↦ ε(a) e(m)` kills the relations). -/
theorem inductionFunctor_nontrivial_of_aug (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭))
    (e : M →ₗ[K] K) (he : ∀ (x : 𝔭) (m : M), e (ι K x • m) = 0) (m₀ : M) (hm₀ : e m₀ ≠ 0) :
    Nontrivial ((inductionFunctor 𝔭).obj M) := by
  have hι (x : L) : counitAlgHom K L (ι K x) = 0 := by
    simp only [counitAlgHom, lift_ι_apply, LieHom.zero_apply]
  have hrel : ∀ t ∈ inductionRel 𝔭 M, inductionAug 𝔭 M e t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨⟨x, m⟩, rfl⟩ := ht
      rw [map_sub, inductionAug_tmul, inductionAug_tmul, hι, he, zero_mul, mul_zero, sub_zero]
    | zero => exact map_zero _
    | add t t' _ _ ht ht' => rw [map_add, ht, ht', add_zero]
    | smul u t _ ht => rw [inductionAug_smul, ht, mul_zero]
  refine ⟨⟨Submodule.Quotient.mk (p := inductionRel 𝔭 M)
    ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] m₀), 0, fun h => hm₀ ?_⟩⟩
  have := hrel _ ((Submodule.Quotient.mk_eq_zero _).1 h)
  rwa [inductionAug_tmul, map_one, one_mul] at this

/-- The induction of the one-dimensional trivial `𝔭`-module is nonzero (`a ⊗ m ↦ ε(a) m` kills
the relations and sends `1 ⊗ 1` to `1`), so `inductionFunctor` is not the zero functor.
Catalogue: rt-con-exact-induction-functor-highest-weight-s-modules-highest-wei. -/
theorem inductionFunctor_trivialLine_nontrivial :
    Nontrivial ((inductionFunctor 𝔭).obj
      (ModuleCat.of (UniversalEnvelopingAlgebra K 𝔭) (TrivialLine K))) := by
  let _ := ModuleCat.moduleOfAlgebraModule (k := K)
    (ModuleCat.of (UniversalEnvelopingAlgebra K 𝔭) (TrivialLine K))
  let e : ModuleCat.of (UniversalEnvelopingAlgebra K 𝔭) (TrivialLine K) →ₗ[K] K :=
    { toFun := fun m => (show K from m)
      map_add' := fun _ _ => rfl
      map_smul' := fun c m => by
        show counitAlgHom K 𝔭 (algebraMap K _ c) * (show K from m) = c * (show K from m)
        rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
  refine inductionFunctor_nontrivial_of_aug 𝔭 _ e (fun x m => ?_) (1 : K) one_ne_zero
  show counitAlgHom K 𝔭 (ι K x) * (show K from m) = 0
  simp only [counitAlgHom, lift_ι_apply, LieHom.zero_apply]
  exact zero_mul (show K from m)

end UniversalEnvelopingAlgebra

namespace ModuleCat

variable {A A' : Type u} [Ring A] [Ring A'] (τ : Aᵐᵒᵖ ≃+* A')

/-- `𝔻(A)` is concentrated in degree `-dim X`: `Ext^{n+1}_A(A, A) = 0`.
Catalogue: rt-con-verdier-type-duality-d-modules. -/
theorem twistedDualityCohomology_regular_succ (n : ℕ) :
    Limits.IsZero ((twistedDualityCohomology τ (n + 1)).obj (Opposite.op (ModuleCat.of A A))) := by
  show Limits.IsZero ((ModuleCat.restrictScalars _).obj ((Functor.rightDerived
    (preadditiveYonedaObj (ModuleCat.of A A)) (n + 1)).obj _))
  exact Functor.map_isZero _ (Functor.isZero_rightDerived_obj_injective_succ _ n _)

/-- The ring map through which `A'` acts on `Hom_A(-, A)`. -/
abbrev dualityScalars : @RingHom A' (End (ModuleCat.of A A))
    (@Semiring.toNonAssocSemiring _ Ring.toSemiring)
    (@Semiring.toNonAssocSemiring _ Ring.toSemiring) :=
  (ModuleCat.endRingEquiv _).symm.toRingHom.comp
    ((RingEquiv.moduleEndSelf A).toRingHom.comp τ.symm.toRingHom)

/-- `Hom_A(A, A) ≅ A'`, `ψ ↦ τ(ψ(1))`. -/
def dualityRegularEquiv :
    (ModuleCat.restrictScalars (dualityScalars τ)).obj
      ((preadditiveYonedaObj (ModuleCat.of A A)).obj (Opposite.op (ModuleCat.of A A))) ≃ₗ[A']
        A' where
  toFun ψ := τ (op ((show ModuleCat.of A A ⟶ _ from ψ).hom 1))
  map_add' ψ ψ' := by
    change τ (op (ψ.hom 1 + ψ'.hom 1)) = _
    rw [MulOpposite.op_add, map_add]
  map_smul' Q ψ := by
    change τ (op (ψ.hom 1 * (τ.symm Q).unop)) = Q * τ (op (ψ.hom 1))
    rw [op_mul, op_unop, map_mul, RingEquiv.apply_symm_apply]
  invFun a := show ModuleCat.of A A ⟶ _ from dualityScalars τ a
  left_inv ψ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change x * (τ.symm (τ (op (ψ.hom 1)))).unop = ψ.hom x
    rw [RingEquiv.symm_apply_apply, unop_op, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  right_inv a := by
    change τ (op (1 * (τ.symm a).unop)) = a
    rw [one_mul, op_unop, RingEquiv.apply_symm_apply]

/-- `H^{-dim X}(𝔻 A) = Hom_A(A, A) ≅ A'` as left `A'`-modules (through `τ`).
Catalogue: rt-con-verdier-type-duality-d-modules. -/
theorem twistedDualityCohomology_zero_regular :
    Nonempty ((twistedDualityCohomology τ 0).obj (Opposite.op (ModuleCat.of A A)) ≅
      ModuleCat.of A' A') :=
  ⟨(ModuleCat.restrictScalars (dualityScalars τ)).mapIso (asIso
    ((preadditiveYonedaObj (ModuleCat.of A A)).toRightDerivedZero.app
      (Opposite.op (ModuleCat.of A A)))).symm ≪≫ (dualityRegularEquiv τ).toModuleIso⟩

/-- `H^{-dim X}(𝔻 A) ≠ 0` when `A'` is nonzero.
Catalogue: rt-con-verdier-type-duality-d-modules. -/
theorem twistedDualityCohomology_zero_regular_ne_zero [Nontrivial A'] :
    ¬ Limits.IsZero ((twistedDualityCohomology τ 0).obj (Opposite.op (ModuleCat.of A A))) := by
  obtain ⟨e⟩ := twistedDualityCohomology_zero_regular τ
  intro h
  have : Subsingleton A' := ModuleCat.isZero_iff_subsingleton.1 (h.of_iso e.symm)
  exact false_of_nontrivial_of_subsingleton A'

end ModuleCat

/-- `Algebra.dualityCohomology` of `DModule.DirectImage` is the case `τ = s.adjoint`.
Catalogue: rt-con-verdier-type-duality-d-modules. -/
theorem Algebra.dualityCohomology_eq_twistedDualityCohomology {k A : Type u} [CommRing k]
    [CommRing A] [Algebra k A] (s : Algebra.SideChange k A) (j : ℕ) :
    Algebra.dualityCohomology s j = ModuleCat.twistedDualityCohomology s.adjoint.toRingEquiv j :=
  rfl

namespace LieAlgebra.IsKilling

open LieModule UniversalEnvelopingAlgebra

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

variable {Θ : Set H.root} {μ : Dual K H}

/-- The generator `1 ⊗ v` of `M_Θ(μ)` has `𝔥`-weight `μ - ρ`.
Catalogue: rt-def-generalized-verma-module. -/
theorem generalizedVerma_weight (E : ParabolicHighestWeightRep H b Θ (μ - b.rho)) (h : H) :
    (ι K (h : L) • Submodule.Quotient.mk
      ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] E.v) : generalizedVerma (μ := μ) H b E) =
      (μ - b.rho) h • Submodule.Quotient.mk ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] E.v) := by
  have hx : (h : L) ∈ standardParabolic H b Θ :=
    LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))
  have hrel : ι K (h : L) ⊗ₜ[K] E.v - (1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] E.ρ ⟨h, hx⟩ E.v ∈
      Submodule.span (UniversalEnvelopingAlgebra K L) (Set.range fun p : standardParabolic H b Θ ×
        (Fin E.n → K) ↦ ι K (p.1 : L) ⊗ₜ[K] p.2 - (1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K]
          E.ρ p.1 p.2) := Submodule.subset_span ⟨(⟨h, hx⟩, E.v), rfl⟩
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    (Submodule.Quotient.eq _).2 hrel, E.weight ⟨h, hx⟩ h rfl, TensorProduct.tmul_smul,
    Submodule.Quotient.mk_smul]

/-- The generator of `M_Θ(μ)` is killed by the positive root vectors.
Catalogue: rt-def-generalized-verma-module. -/
theorem generalizedVerma_highest (E : ParabolicHighestWeightRep H b Θ (μ - b.rho))
    (x : standardParabolic H b Θ) (i : H.root) (hi : b.IsPos i)
    (hx : (x : L) ∈ rootSpace H (i.1 : H → K)) :
    (ι K (x : L) • Submodule.Quotient.mk
      ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] E.v) : generalizedVerma H b E) = 0 := by
  have hrel : ι K (x : L) ⊗ₜ[K] E.v - (1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] E.ρ x E.v ∈
      Submodule.span (UniversalEnvelopingAlgebra K L) (Set.range fun p : standardParabolic H b Θ ×
        (Fin E.n → K) ↦ ι K (p.1 : L) ⊗ₜ[K] p.2 - (1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K]
          E.ρ p.1 p.2) := Submodule.subset_span ⟨(x, E.v), rfl⟩
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    (Submodule.Quotient.eq _).2 hrel, E.highest x i hi hx, TensorProduct.tmul_zero,
    Submodule.Quotient.mk_zero]

/-- `M_Θ(μ)` is finitely generated (it lies in `Mfg(U(𝔤), Q_Θ)`).
Catalogue: rt-def-generalized-verma-module. -/
theorem generalizedVerma_finite (E : ParabolicHighestWeightRep H b Θ (μ - b.rho)) :
    Module.Finite (UniversalEnvelopingAlgebra K L) (generalizedVerma H b E) :=
  inferInstance

variable (Θ) in
/-- The trivial one-dimensional `𝔭_Θ`-module (`n = 1`, `ρ = 0`, `v = 1`) is a
`ParabolicHighestWeightRep` of weight `ρ - ρ = 0`, for every `Θ`. -/
def trivialRep : ParabolicHighestWeightRep H b Θ (b.rho - b.rho) where
  n := 1
  ρ := 0
  isIrreducible W _ := by
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
      have h0 : w 0 ≠ 0 := fun h => hw0 (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
      refine eq_top_iff.2 fun u _ => ?_
      have : u = (u 0 / w 0) • w := funext fun i => by
        rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
      rw [this]
      exact W.smul_mem _ hw
  nilradical_trivial _ _ _ _ _ := rfl
  v := fun _ => 1
  v_ne_zero h := one_ne_zero (congrFun h 0)
  weight x h _ := by simp only [LieHom.zero_apply, LinearMap.zero_apply, sub_self,
    LinearMap.zero_apply, zero_smul]
  highest _ _ _ _ := by simp only [LieHom.zero_apply, LinearMap.zero_apply]

/-- `a ⊗ e ↦ ε(a) e_i`, `U(𝔤) ⊗_K Kⁿ → K`. -/
noncomputable def generalizedVermaAug {n : ℕ} (i : Fin n) :
    UniversalEnvelopingAlgebra K L ⊗[K] (Fin n → K) →ₗ[K] K :=
  LinearMap.mul' K K ∘ₗ TensorProduct.map (counitAlgHom K L).toLinearMap (LinearMap.proj i)

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
theorem generalizedVermaAug_tmul {n : ℕ} (i : Fin n) (a : UniversalEnvelopingAlgebra K L)
    (e : Fin n → K) : generalizedVermaAug i (a ⊗ₜ[K] e) = counitAlgHom K L a * e i := by
  simp only [generalizedVermaAug, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.proj_apply, LinearMap.mul'_apply]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
theorem generalizedVermaAug_smul {n : ℕ} (i : Fin n) (u : UniversalEnvelopingAlgebra K L)
    (t : UniversalEnvelopingAlgebra K L ⊗[K] (Fin n → K)) :
    generalizedVermaAug i (u • t) = counitAlgHom K L u * generalizedVermaAug i t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | tmul a m =>
    rw [TensorProduct.smul_tmul', generalizedVermaAug_tmul, generalizedVermaAug_tmul, smul_eq_mul,
      map_mul, mul_assoc]
  | add t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', mul_add]

variable (Θ) in
/-- `M_Θ(ρ)` with the trivial `E` is not the zero module: its generator `1 ⊗ v` is nonzero (the
augmentation `a ⊗ e ↦ ε(a) e₀` kills the relations and sends `1 ⊗ v` to `1`; no PBW).
Catalogue: rt-def-generalized-verma-module. -/
theorem generalizedVerma_trivialRep_generator_ne_zero :
    (Submodule.Quotient.mk ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] (trivialRep H b Θ).v) :
      generalizedVerma (μ := b.rho) H b (trivialRep H b Θ)) ≠ 0 := by
  intro h
  have hι (x : L) : counitAlgHom K L (ι K x) = 0 := by
    simp only [counitAlgHom, lift_ι_apply, LieHom.zero_apply]
  have hrel : ∀ t ∈ Submodule.span (UniversalEnvelopingAlgebra K L) (Set.range
      fun p : standardParabolic H b Θ × (Fin (trivialRep H b Θ).n → K) ↦ ι K (p.1 : L) ⊗ₜ[K] p.2 -
        (1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] (trivialRep H b Θ).ρ p.1 p.2),
      generalizedVermaAug (n := (trivialRep H b Θ).n)
        (⟨0, Nat.one_pos⟩ : Fin (trivialRep H b Θ).n) t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨⟨x, m⟩, rfl⟩ := ht
      rw [map_sub, generalizedVermaAug_tmul, generalizedVermaAug_tmul, hι, zero_mul]
      show (0 : K) - _ * (0 : K) = 0
      rw [mul_zero, sub_zero]
    | zero => exact map_zero _
    | add t t' _ _ ht ht' => rw [map_add, ht, ht', add_zero]
    | smul u t _ ht => rw [generalizedVermaAug_smul, ht, mul_zero]
  have := hrel _ ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [generalizedVermaAug_tmul, map_one, one_mul] at this
  exact one_ne_zero this

/-- Every nonzero root has an `sl(2)`-reduction datum.
Catalogue: rt-con-reduction-simple-reflection-intertwining-geometry-sl. -/
theorem nonempty_slTwoReduction {α : Weight K H L} (hα : α.IsNonZero) :
    Nonempty (SlTwoReduction H α) := by
  obtain ⟨h, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  obtain rfl := ht.h_eq_coroot hα he hf
  exact ⟨⟨e, f, he, hf, ht⟩⟩

/-- The zero weight has no `sl(2)`-reduction datum (`0̌ = 0`).
Catalogue: rt-con-reduction-simple-reflection-intertwining-geometry-sl. -/
theorem isEmpty_slTwoReduction_zero [Nontrivial L] :
    IsEmpty (SlTwoReduction H (0 : Weight K H L)) :=
  ⟨fun R => R.isSl2Triple.h_ne_zero (by simp [coroot_zero])⟩

/-- `β̌(α) = 2`: the root `α` corresponds to `2 ∈ K ≅ 𝔥_𝔪*`.
Catalogue: rt-con-reduction-simple-reflection-intertwining-geometry-sl. -/
theorem slTwoParameter_root {α : Weight K H L} (hα : α.IsNonZero) :
    slTwoParameter H α α.toLinear = 2 := by
  simp only [slTwoParameter, Dual.eval_apply, Weight.toLinear_apply, root_apply_coroot hα]

end LieAlgebra.IsKilling
