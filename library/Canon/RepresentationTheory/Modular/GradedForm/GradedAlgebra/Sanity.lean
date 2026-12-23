import Canon.RepresentationTheory.Modular.GradedForm.GradedAlgebra
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial GradedModule

section Polynomial

/-- `S = ℚ[h]` in one variable `h`.
Catalogue: rt-def-grading-conventions-graded-combinatorial-categories. -/
abbrev S1 : Type := MvPolynomial Unit ℚ

/-- The AJS grading of `S1` (`deg h = 2`).
Catalogue: rt-def-grading-conventions-graded-combinatorial-categories. -/
abbrev 𝒟 : ℤ → Submodule ℚ S1 := MvPolynomial.doubledGrading Unit ℚ

/-- The standard grading of `S1` (`deg h = 1`).
Catalogue: rt-con-graded-dual-module. -/
abbrev 𝒮 : ℤ → Submodule ℚ S1 := weightedHomogeneousSubmodule ℚ (fun _ : Unit => (1 : ℤ))

/-- The doubled grading is multiplicative.
Catalogue: rt-def-grading-conventions-graded-combinatorial-categories. -/
instance doubledGrading.gradedMonoid (σ R : Type*) [CommSemiring R] :
    SetLike.GradedMonoid (MvPolynomial.doubledGrading σ R) :=
  WeightedHomogeneousSubmodule.gradedMonoid

/-- The standard grading is multiplicative.
Catalogue: rt-con-graded-dual-module. -/
instance standardGrading.gradedMonoid : SetLike.GradedMonoid 𝒮 :=
  WeightedHomogeneousSubmodule.gradedMonoid

/-- The variable has degree `d` for its weight `d` and no other degree. -/
theorem X_mem_weighted_iff (d n : ℤ) :
    X () ∈ weightedHomogeneousSubmodule ℚ (fun _ : Unit => d) n ↔ n = d := by
  rw [mem_weightedHomogeneousSubmodule]
  refine ⟨fun h => ?_, fun h => h ▸ isWeightedHomogeneous_X ℚ _ ()⟩
  exact IsWeightedHomogeneous.inj_right (X_ne_zero ()) h (isWeightedHomogeneous_X ℚ _ ())

/-- Test (AJS §15.1): each `h_α` has degree `2` (and not the standard degree `1`).
Catalogue: rt-def-grading-conventions-graded-combinatorial-categories-sanity-1. -/
theorem X_mem_doubledGrading : X () ∈ 𝒟 2 ∧ X () ∉ 𝒟 1 := by
  refine ⟨(X_mem_weighted_iff 2 2).2 rfl, fun h => ?_⟩
  have := (X_mem_weighted_iff 2 1).1 h
  omega

/-- Characterisation (graded localization is a graded algebra): multiplying by a fraction
`a / t` with `a ∈ A_d`, `t ∈ T ∩ A_e` raises degree by `d - e`.
Catalogue: rt-def-grading-conventions-graded-combinatorial-categories-sanity-2. -/
theorem Localization.mk_mul_mem_grading {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [SetLike.GradedMonoid 𝒜] (T : Submonoid A) {d e n : ℤ} {a : A}
    (ha : a ∈ 𝒜 d) (t : T) (ht : (t : A) ∈ 𝒜 e) {x : Localization T}
    (hx : x ∈ Localization.grading 𝒜 T n) :
    Localization.mk a t * x ∈ Localization.grading 𝒜 T (n + (d - e)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, b, hb, s, hs, rfl, rfl⟩ := hy
    refine Submodule.subset_span ⟨d + i, e + j, a * b, SetLike.mul_mem_graded ha hb, t * s,
      SetLike.mul_mem_graded ht hs, by ring, ?_⟩
    rw [Localization.mk_mul]
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy

/-- Test (grading shift, Soergel 1.2): `(R[n])_{-n} = R_0` for any grading.
Catalogue: rt-not-grading-shift-functor-sanity-1. -/
theorem shift_neg {M σ : Type*} [SetLike σ M] (ℳ : ℤ → σ) (n : ℤ) : shift ℳ n (-n) = ℳ 0 := by
  simp

/-- Concrete shift: `h ∈ S_2` lies in `(S[2])_0` and not in `(S[-2])_0 = S_{-2}`.
Catalogue: rt-not-grading-shift-functor-sanity-2. -/
theorem X_mem_shift : X () ∈ shift 𝒟 2 0 ∧ X () ∉ shift 𝒟 (-2) 0 := by
  refine ⟨(X_mem_weighted_iff 2 _).2 (by norm_num), fun h => ?_⟩
  have := (X_mem_weighted_iff 2 _).1 h
  omega

/-- Test (`(M[n])_{-n} = M_0`) on `A-modfZ`: the shift functor shifts the grading and is the
identity on underlying maps.
Catalogue: rt-not-grading-shift-functor-sanity-3. -/
theorem gradedModuleCat_shift_grading {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M : GradedModuleCat 𝒜) (n : ℤ) :
    ((GradedModuleCat.shift n).obj M).grading (-n) = M.grading 0 ∧
      ∀ {N : GradedModuleCat 𝒜} (f : M ⟶ N), ((GradedModuleCat.shift n).map f).hom = f.hom :=
  ⟨congrArg M.grading (neg_add_cancel n), fun _ => rfl⟩

/-- Characterisation (`M ↦ M[n]` is an automorphism of `A-modfZ` with inverse `M ↦ M[-n]`): the
functor of `shiftEquiv n` moves `M_0` to degree `-n`, its inverse moves it to degree `n`.
Catalogue: rt-not-grading-shift-functor-sanity-4. -/
theorem gradedModuleCat_shiftEquiv_grading {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M : GradedModuleCat 𝒜) (n : ℤ) :
    ((GradedModuleCat.shiftEquiv n).functor.obj M).grading (-n) = M.grading 0 ∧
      ((GradedModuleCat.shiftEquiv n).inverse.obj M).grading n = M.grading 0 :=
  ⟨congrArg M.grading (neg_add_cancel n), congrArg M.grading (add_neg_cancel n)⟩

/-- Computation: multiplication by `h` is in `Hom^2_S(S, S)` and not in
`Hom^0_S(S, S)`.
Catalogue: rt-not-degree-n-homomorphisms-hom-n-s-sanity-1. -/
theorem mulX_mem_homOfDegree :
    LinearMap.mulLeft S1 (X ()) ∈ homOfDegree 𝒟 𝒟 2 ∧
      LinearMap.mulLeft S1 (X ()) ∉ homOfDegree 𝒟 𝒟 0 := by
  refine ⟨fun i m hm => ?_, fun h => ?_⟩
  · rw [shift_apply, LinearMap.mulLeft_apply, add_comm]
    exact SetLike.mul_mem_graded ((X_mem_weighted_iff 2 2).2 rfl) hm
  · have := h 0 1 (SetLike.one_mem_graded 𝒟)
    rw [shift_apply, LinearMap.mulLeft_apply, mul_one] at this
    have := (X_mem_weighted_iff 2 _).1 this
    omega

/-- Characterisation (`D(M{l}) ≅ (DM){-l}` on generators): the identity `S{l} → S` has degree
`l`, so it lies in `D(S{l})`.
Catalogue: rt-not-degree-n-homomorphisms-hom-n-s-sanity-2. -/
theorem id_mem_homOfDegree_shift {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) (l : ℤ) :
    (LinearMap.id : A →ₗ[A] A) ∈ homOfDegree (shift 𝒜 l) 𝒜 l ∧
      (LinearMap.id : A →ₗ[A] A) ∈ dual 𝒜 (shift 𝒜 l) :=
  ⟨fun _ _ hm => hm, Submodule.subset_span (Set.mem_iUnion.2 ⟨l, fun _ _ hm => hm⟩)⟩

/-- `DS ≅ S` in its easiest instance: the generator `id` (degree `0`) and multiplication by a
degree-`1` variable both lie in the graded dual of `S = ℚ[h]`, `deg h = 1`.
Catalogue: rt-con-graded-dual-module-sanity-1. -/
theorem mem_dual_standard :
    (LinearMap.id : S1 →ₗ[S1] S1) ∈ dual 𝒮 𝒮 ∧ LinearMap.mulLeft S1 (X ()) ∈ dual 𝒮 𝒮 := by
  refine ⟨Submodule.subset_span (Set.mem_iUnion.2 ⟨0, fun i m hm => ?_⟩),
    Submodule.subset_span (Set.mem_iUnion.2 ⟨1, fun i m hm => ?_⟩)⟩
  · rwa [shift_apply, add_zero]
  · rw [shift_apply, LinearMap.mulLeft_apply, add_comm]
    exact SetLike.mul_mem_graded ((X_mem_weighted_iff 1 1).2 rfl) hm

section DualAction

attribute [local instance] MvPolynomial.weightedDecomposition

/-- The `Z`-module structure `(z·f)(m) = f(z·m)` of `DS`, for `Z = S = ℚ[h]` (`deg h = 1`):
`h · id` is multiplication by `h`, of degree `1`.
Catalogue: rt-con-graded-dual-module-sanity-3. -/
theorem dualAction_X_id :
    ((dualAction 𝒮 𝒮 S1 𝒮 (X ()) ⟨LinearMap.id, mem_dual_standard.1⟩ : dual 𝒮 𝒮) :
      S1 →ₗ[S1] S1) = LinearMap.mulLeft S1 (X ()) :=
  LinearMap.ext fun _ => rfl

end DualAction

/-- `D` on degree-`0` maps: `D(id_S) = id_{DS}` (precomposition with the identity).
Catalogue: rt-con-graded-dual-module-sanity-4. -/
theorem dualMap_id (h : (LinearMap.id : S1 →ₗ[S1] S1) ∈ homOfDegree 𝒮 𝒮 0) (f : dual 𝒮 𝒮) :
    dualMap 𝒮 𝒮 𝒮 LinearMap.id h f = f :=
  rfl

/-- `ℚ` graded in degree `0`.
Catalogue: rt-con-graded-dual-module. -/
abbrev gradingZero : ℤ → Submodule ℚ ℚ := fun n => if n = 0 then ⊤ else ⊥

/-- `ℚ^(ℤ)` with its `n`-th basis vector in degree `n`; not finitely generated.
Catalogue: rt-con-graded-dual-module. -/
noncomputable abbrev basisGrading : ℤ → Submodule ℚ (ℤ →₀ ℚ) := fun n => ℚ ∙ Finsupp.single n 1

/-- Exclusion: `DM` is not all of `Hom_S(M, S)` for the non-finitely-generated `M = ℚ^(ℤ)` over
`S = ℚ` (one basis vector in each degree): the sum of coordinates is not a finite sum of
homogeneous maps.
Catalogue: rt-con-graded-dual-module-sanity-5. -/
theorem dual_ne_top_of_infinite : dual gradingZero basisGrading ≠ ⊤ := by
  intro htop
  have key : ∀ g ∈ dual gradingZero basisGrading,
      ∃ N : Finset ℤ, ∀ i ∉ N, g (Finsupp.single i 1) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, hg⟩ := Set.mem_iUnion.1 hg
      refine ⟨{-n}, fun i hi => ?_⟩
      have hin : i + n ≠ 0 := fun h => hi (Finset.mem_singleton.2 (by omega))
      have h := hg i _ (Submodule.mem_span_singleton_self _)
      rw [shift_apply] at h
      exact (Submodule.mem_bot ℚ).1 (by simpa only [gradingZero, hin, ↓reduceIte] using h)
    | zero => exact ⟨∅, fun _ _ => rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨N₁, h₁⟩ := hf
      obtain ⟨N₂, h₂⟩ := hg
      refine ⟨N₁ ∪ N₂, fun i hi => ?_⟩
      rw [Finset.mem_union, not_or] at hi
      rw [LinearMap.add_apply, h₁ i hi.1, h₂ i hi.2, add_zero]
    | smul c f _ hf =>
      obtain ⟨N, hN⟩ := hf
      exact ⟨N, fun i hi => by rw [LinearMap.smul_apply, hN i hi, smul_zero]⟩
  obtain ⟨N, hN⟩ := key (Finsupp.linearCombination ℚ fun _ => (1 : ℚ)) (htop ▸ Submodule.mem_top)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset N
  have h := hN i hi
  rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one] at h
  exact one_ne_zero h

/-- The homogeneous non-zero-divisors of `S1`.
Catalogue: rt-def-homogeneous-fraction-field. -/
noncomputable abbrev T1 : Submonoid S1 := SetLike.homogeneousSubmonoid 𝒟 ⊓ nonZeroDivisors S1

/-- `h ∈ T1`. -/
theorem X_mem_T1 : X () ∈ T1 :=
  Submonoid.mem_inf.2 ⟨⟨2, (X_mem_weighted_iff 2 2).2 rfl⟩, mem_nonZeroDivisors_of_ne_zero
    (X_ne_zero ())⟩

/-- Test (Elias–Williamson 3.21): `Q' ≅ Q'(2)`; multiplication by the unit `h` of `Q'` maps
`Q'_n` onto `Q'_{n+2}`.
Catalogue: rt-def-homogeneous-fraction-field-sanity-1. -/
theorem homogeneousFractionField_shift_two : ∃ u : (HomogeneousFractionField 𝒟)ˣ, ∀ n x,
    x ∈ Localization.grading 𝒟 T1 n ↔ (u : HomogeneousFractionField 𝒟) * x ∈
      Localization.grading 𝒟 T1 (n + 2) := by
  have h1 : (Localization.mk (X ()) 1 : Localization T1) *
      (Localization.mk 1 ⟨X (), X_mem_T1⟩ : Localization T1) = 1 := by
    rw [Localization.mk_mul, mul_one, one_mul]; exact Localization.mk_self (⟨X (), X_mem_T1⟩ : T1)
  have h2 : (Localization.mk 1 ⟨X (), X_mem_T1⟩ : Localization T1) *
      (Localization.mk (X ()) 1 : Localization T1) = 1 := by rw [mul_comm]; exact h1
  refine ⟨⟨_, _, h1, h2⟩, fun n x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := Localization.mk_mul_mem_grading 𝒟 T1 ((X_mem_weighted_iff 2 2).2 rfl) 1
      (SetLike.one_mem_graded 𝒟) hx
    rwa [sub_zero] at this
  · have hx' : (Localization.mk (X ()) 1 : Localization T1) * x ∈
        Localization.grading 𝒟 T1 (n + 2) := hx
    have := Localization.mk_mul_mem_grading 𝒟 T1 (SetLike.one_mem_graded 𝒟) ⟨X (), X_mem_T1⟩
      ((X_mem_weighted_iff 2 2).2 rfl) hx'
    rwa [← mul_assoc, h2, one_mul, show n + 2 + (0 - 2) = n by ring] at this

/-- `Q'` contains `A`: the localization map of a graded ring to its homogeneous fraction field is
injective.
Catalogue: rt-def-homogeneous-fraction-field-sanity-2. -/
theorem homogeneousFractionField_injective {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] (𝒜 : ℤ → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    Function.Injective (algebraMap A (HomogeneousFractionField 𝒜)) :=
  IsLocalization.injective (M := SetLike.homogeneousSubmonoid 𝒜 ⊓ nonZeroDivisors A)
    (HomogeneousFractionField 𝒜) inf_le_right

/-- A nonzero homogeneous element of `S1` does not vanish at `h = -1`. -/
theorem eval_neg_one_ne_zero {s : S1} (hs : s ≠ 0) {n : ℤ} (h : s ∈ 𝒟 n) :
    eval (fun _ => (-1 : ℚ)) s ≠ 0 := by
  have h' : IsWeightedHomogeneous (fun _ : Unit => (2 : ℤ)) s n :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).1 h
  have hw : ∀ e : Unit →₀ ℕ, Finsupp.weight (fun _ : Unit => (2 : ℤ)) e = 2 * (e () : ℤ) := by
    intro e
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_comm]
  obtain ⟨d, hd⟩ := ne_zero_iff.1 hs
  have key : ∀ e, coeff e s ≠ 0 → e = d := fun e he => by
    have h1 := h' he
    have h2 := h' hd
    rw [hw] at h1 h2
    have : (e () : ℤ) = d () := by omega
    exact Finsupp.ext fun u => by cases u; exact_mod_cast this
  have hs' : s = monomial d (coeff d s) := by
    ext e
    rw [coeff_monomial]
    split_ifs with he
    · rw [he]
    · by_contra hne
      exact he (key e hne).symm
  rw [hs', eval_monomial]
  refine mul_ne_zero hd (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (by norm_num))

/-- Non-instance: `1 + h` is not a unit in `Q'` (it is in the full fraction field `Q`).
Catalogue: rt-def-homogeneous-fraction-field-sanity-3. -/
theorem one_add_X_not_isUnit :
    ¬ IsUnit (algebraMap S1 (HomogeneousFractionField 𝒟) (1 + X ())) := by
  intro h
  have hg : ∀ y : T1, IsUnit (eval (fun _ => (-1 : ℚ)) (y : S1)) := fun y => by
    obtain ⟨⟨n, hn⟩, hy⟩ := Submonoid.mem_inf.1 y.2
    exact isUnit_iff_ne_zero.2 (eval_neg_one_ne_zero (nonZeroDivisors.ne_zero hy) hn)
  have := h.map (IsLocalization.lift (S := HomogeneousFractionField 𝒟) hg)
  rw [IsLocalization.lift_eq] at this
  simp at this

end Polynomial

section ContravariantDual

open Module

/-- `τ` = the swap of `ℚ × ℚ` (an antiautomorphism, the ring being commutative).
Catalogue: rt-con-contravariant-dual. -/
abbrev τswap : ℚ × ℚ →+* (ℚ × ℚ)ᵐᵒᵖ :=
  (RingEquiv.prodComm.trans (RingEquiv.toOpposite (ℚ × ℚ))).toRingHom

/-- The first coordinate as an element of `(ℚ × ℚ)^τ`.
Catalogue: rt-con-contravariant-dual. -/
def fstDual : ContravariantDual τswap ℚ (ℚ × ℚ) := LinearMap.fst ℚ ℚ ℚ

/-- Weight spaces of `M = ℚ × ℚ`, everything of weight `true`.
Catalogue: rt-con-contravariant-dual. -/
def ℳB : Bool → Submodule ℚ (ℚ × ℚ) := fun b => if b then ⊤ else ⊥

/-- The weight-`μ` part of `M^τ` is the dual of `M_μ`: for `M = ℚ × ℚ` all of weight `true`, the
first coordinate functional has weight `true` and not weight `false`.
Catalogue: rt-con-contravariant-dual-sanity-1. -/
theorem fstDual_mem_weightSpace :
    fstDual ∈ ContravariantDual.weightSpace τswap ℳB true ∧
      fstDual ∉ ContravariantDual.weightSpace τswap ℳB false := by
  have key : ∀ μ, fstDual ∈ ContravariantDual.weightSpace τswap ℳB μ ↔
      ∀ ν, ν ≠ μ → ∀ w ∈ ℳB ν, (LinearMap.fst ℚ ℚ ℚ) w = 0 := fun μ => by
    show LinearMap.fst ℚ ℚ ℚ ∈ (⨅ (ν) (_ : ν ≠ μ), (ℳB ν).dualAnnihilator :
      Submodule ℚ (Module.Dual ℚ (ℚ × ℚ))) ↔ _
    simp only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
  rw [key, key]
  refine ⟨fun ν hν w hw => ?_, fun h => ?_⟩
  · cases ν
    · simp only [ℳB, Bool.false_eq_true, if_false, Submodule.mem_bot] at hw
      simp [hw]
    · exact absurd rfl hν
  · simpa using h true (by decide) (1, 0) (by simp [ℳB])

/-- The action is twisted by `τ`: `((1,0) f)(m) = f(τ(1,0) m) = f((0,1) m)`, so `(1,0)` kills the
first coordinate functional and `(0,1)` fixes it (the untwisted action does the opposite).
Catalogue: rt-con-contravariant-dual-sanity-2. -/
theorem smul_fstDual : ((1, 0) : ℚ × ℚ) • fstDual = 0 ∧ ((0, 1) : ℚ × ℚ) • fstDual = fstDual := by
  constructor
  · show ContravariantDual.action τswap (1, 0) (LinearMap.fst ℚ ℚ ℚ) = (0 : Dual ℚ (ℚ × ℚ))
    exact LinearMap.ext fun m => by simp [ContravariantDual.action]
  · show ContravariantDual.action τswap (0, 1) (LinearMap.fst ℚ ℚ ℚ) = LinearMap.fst ℚ ℚ ℚ
    exact LinearMap.ext fun m => by simp [ContravariantDual.action]

end ContravariantDual

section Omega

variable {U ι : Type*} [Ring U] {v : Uˣ} {E F : ι → U} {K : ι → Uˣ}

/-- Characterisation: `Ω(F_β) = E_β` (from `Ω² = id` and `Ω(E_β) = F_β`).
Catalogue: rt-def-involutory-antiautomorphism-sanity-1. -/
theorem LusztigOmega.map_F (Ω : LusztigOmega U v E F K) (β : ι) :
    Ω.toRingEquiv (F β) = MulOpposite.op (E β) := by
  have h : (Ω.toRingEquiv (F β)).unop = E β := by
    have := Ω.involutive (E β)
    rwa [Ω.map_E β, MulOpposite.unop_op] at this
  rw [← h, MulOpposite.op_unop]

/-- Characterisation: `Ω(K_β⁻¹) = K_β`.
Catalogue: rt-def-involutory-antiautomorphism-sanity-2. -/
theorem LusztigOmega.map_K_inv (Ω : LusztigOmega U v E F K) (β : ι) :
    Ω.toRingEquiv ((K β)⁻¹ : Uˣ) = MulOpposite.op (K β : U) := by
  have h1 : Ω.toRingEquiv ((K β)⁻¹ : Uˣ) * Ω.toRingEquiv (K β : U) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hK : Ω.toRingEquiv (K β : U) = MulOpposite.op ((K β)⁻¹ : Uˣ).1 := Ω.map_K β
  rw [hK] at h1
  refine left_inv_eq_right_inv h1 ?_
  rw [← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one]

/-- `v = T` as a unit of `ℤ[T, T⁻¹]`. -/
noncomputable def vT : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

/-- Test (no generators): the bar involution `v ↦ v⁻¹` of `ℤ[v, v⁻¹]` is an `Ω`.
Catalogue: rt-def-involutory-antiautomorphism-sanity-3. -/
theorem lusztigOmega_laurent :
    Nonempty (LusztigOmega (LaurentPolynomial ℤ) vT (Empty.elim : Empty → _) Empty.elim
      Empty.elim) :=
  ⟨{ toRingEquiv := LaurentPolynomial.invert.toRingEquiv.trans
        (RingEquiv.toOpposite (LaurentPolynomial ℤ))
     involutive := fun u => LaurentPolynomial.involutive_invert u
     map_E := fun β => β.elim
     map_K := fun β => β.elim
     map_v := by
       show MulOpposite.op (LaurentPolynomial.invert (LaurentPolynomial.T 1 : LaurentPolynomial ℤ))
         = MulOpposite.op (LaurentPolynomial.T (-1))
       rw [LaurentPolynomial.invert_T] }⟩

namespace GradedAlgebraSanity.UqSl2

/-- The generators `v, v⁻¹, E, F, K, K⁻¹` of `U_v(sl₂)` over `ℤ`. -/
inductive Gen
  | v | vi | E | F | K | Ki
  deriving DecidableEq

/-- `Ω` on generators: `v ↔ v⁻¹`, `E ↔ F`, `K ↔ K⁻¹`. -/
def Gen.swap : Gen → Gen
  | .v => .vi | .vi => .v | .E => .F | .F => .E | .K => .Ki | .Ki => .K

/-- The free `ℤ`-algebra on the generators. -/
abbrev Fr : Type := FreeAlgebra ℤ Gen

/-- A generator in the free algebra. -/
abbrev g (x : Gen) : Fr := FreeAlgebra.ι ℤ x

/-- The antiautomorphism `Ω` of the free algebra. -/
noncomputable def ωF : Fr →ₐ[ℤ] Frᵐᵒᵖ := FreeAlgebra.lift ℤ fun x => MulOpposite.op (g x.swap)

/-- `Ω` on a generator. -/
theorem ωF_g (x : Gen) : ωF (g x) = MulOpposite.op (g x.swap) := FreeAlgebra.lift_ι_apply _ _

/-- `Ω² = id` on the free algebra. -/
theorem ωF_invol (c : Fr) : (ωF (ωF c).unop).unop = c := by
  have h : (AlgEquiv.opOp ℤ Fr).symm.toAlgHom.comp ((AlgHom.op ωF).comp ωF) = AlgHom.id ℤ Fr :=
    FreeAlgebra.hom_ext (funext fun x => by cases x <;> simp [ωF_g, Gen.swap])
  simpa using DFunLike.congr_fun h c

/-- The defining relations of `U_v(sl₂)` (`v` central, `v`, `K` invertible). -/
inductive R0 : Fr → Fr → Prop
  | v_vi : R0 (g .v * g .vi) 1
  | vi_v : R0 (g .vi * g .v) 1
  | K_Ki : R0 (g .K * g .Ki) 1
  | Ki_K : R0 (g .Ki * g .K) 1
  | v_comm (x : Gen) : R0 (g .v * g x) (g x * g .v)
  | KE : R0 (g .K * g .E) (g .v * g .v * g .E * g .K)
  | KF : R0 (g .K * g .F) (g .vi * g .vi * g .F * g .K)
  | EF : R0 ((g .v - g .vi) * (g .E * g .F - g .F * g .E)) (g .K - g .Ki)

/-- The relations together with their `Ω`-images (consequences of them in `U_v(sl₂)`),
so that `Ω` visibly descends. -/
def Rel (a b : Fr) : Prop := R0 a b ∨ ∃ c d, R0 c d ∧ a = (ωF c).unop ∧ b = (ωF d).unop

/-- The quantized enveloping algebra `U_v(sl₂)` over `ℤ` (with `v` a central unit). -/
abbrev Uq : Type := RingQuot Rel

/-- The quotient map. -/
noncomputable abbrev πq : Fr →ₐ[ℤ] Uq := RingQuot.mkAlgHom ℤ Rel

/-- `Ω` on `U_v(sl₂)` as an algebra map to the opposite. -/
noncomputable def ΩA : Uq →ₐ[ℤ] Uqᵐᵒᵖ :=
  RingQuot.liftAlgHom ℤ ⟨(AlgHom.op πq).comp ωF, fun a b h => by
    show MulOpposite.op (πq (ωF a).unop) = MulOpposite.op (πq (ωF b).unop)
    congr 1
    apply RingQuot.mkAlgHom_rel
    rcases h with r | ⟨c, d, r, rfl, rfl⟩
    · exact Or.inr ⟨a, b, r, rfl, rfl⟩
    · rw [ωF_invol, ωF_invol]; exact Or.inl r⟩

/-- `Ω` on the image of the free algebra. -/
theorem ΩA_π (a : Fr) : ΩA (πq a) = MulOpposite.op (πq (ωF a).unop) := by
  rw [ΩA, RingQuot.liftAlgHom_mkAlgHom_apply]; rfl

/-- `Ω² = id` on `U_v(sl₂)`. -/
theorem ΩA_invol (u : Uq) : (ΩA (ΩA u).unop).unop = u := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ Rel u
  rw [ΩA_π, MulOpposite.unop_op, ΩA_π, MulOpposite.unop_op, ωF_invol]

/-- A relation of `R0` holds in `U_v(sl₂)`. -/
theorem π_rel {a b : Fr} (r : R0 a b) : πq a = πq b := RingQuot.mkAlgHom_rel ℤ (Or.inl r)

/-- The unit `v` of `U_v(sl₂)`. -/
noncomputable def vU : Uqˣ :=
  ⟨πq (g .v), πq (g .vi), by rw [← map_mul, π_rel .v_vi, map_one],
    by rw [← map_mul, π_rel .vi_v, map_one]⟩

/-- The unit `K` of `U_v(sl₂)`. -/
noncomputable def KU : Uqˣ :=
  ⟨πq (g .K), πq (g .Ki), by rw [← map_mul, π_rel .K_Ki, map_one],
    by rw [← map_mul, π_rel .Ki_K, map_one]⟩

/-- Lusztig's involutory antiautomorphism `Ω` of `U_v(sl₂)` (one simple root): `Ω(E) = F`,
`Ω(K) = K⁻¹`, `Ω(v) = v⁻¹`, `Ω² = id`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §C.3 (citing Lusztig [Lu7], 1.1).
Catalogue: rt-def-involutory-antiautomorphism. -/
noncomputable def lusztigOmega_sl2 :
    LusztigOmega Uq vU (fun _ : Unit => πq (g .E)) (fun _ => πq (g .F)) (fun _ => KU) where
  toFun := ΩA
  invFun y := (ΩA y.unop).unop
  left_inv := ΩA_invol
  right_inv y := by
    rw [← MulOpposite.op_unop (ΩA _), ΩA_invol, MulOpposite.op_unop]
  map_mul' := map_mul ΩA
  map_add' := map_add ΩA
  involutive := ΩA_invol
  map_E _ := by rw [ΩA_π, ωF_g]; rfl
  map_K _ := by
    show ΩA (πq (g .K)) = MulOpposite.op (πq (g .Ki))
    rw [ΩA_π, ωF_g]; rfl
  map_v := by
    show ΩA (πq (g .v)) = MulOpposite.op (πq (g .vi))
    rw [ΩA_π, ωF_g]; rfl

open LaurentPolynomial in
/-- The natural representation on generators: `E ↦ e₁₂`, `F ↦ e₂₁`,
`K ↦ diag(v, v⁻¹)`, `v ↦ v`. -/
noncomputable def ρimg : Gen → Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)
  | .v => !![T 1, 0; 0, T 1]
  | .vi => !![T (-1), 0; 0, T (-1)]
  | .E => !![0, 1; 0, 0]
  | .F => !![0, 0; 1, 0]
  | .K => !![T 1, 0; 0, T (-1)]
  | .Ki => !![T (-1), 0; 0, T 1]

/-- The natural representation of the free algebra. -/
noncomputable def ρF : Fr →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  FreeAlgebra.lift ℤ ρimg

/-- The representation on a generator. -/
theorem ρF_g (x : Gen) : ρF (g x) = ρimg x := FreeAlgebra.lift_ι_apply _ _

/-- Transpose composed with `v ↦ v⁻¹`, an antiautomorphism of `2 × 2` matrices. -/
noncomputable def θ :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) →ₐ[ℤ]
      (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ᵐᵒᵖ :=
  (Matrix.transposeAlgEquiv (Fin 2) ℤ (LaurentPolynomial ℤ)).toAlgHom.comp
    (LaurentPolynomial.invert.mapMatrix).toAlgHom

/-- `θ` realises `Ω` on generators. -/
theorem θ_ρimg (x : Gen) : θ (ρimg x) = MulOpposite.op (ρimg x.swap) := by
  apply MulOpposite.unop_injective
  cases x <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [θ, Gen.swap, AlgEquiv.mapMatrix_apply, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6])

/-- The representation intertwines `Ω` and `θ`. -/
theorem ρF_ωF (c : Fr) : ρF (ωF c).unop = (θ (ρF c)).unop := by
  have h : (AlgHom.op ρF).comp ωF = θ.comp ρF :=
    FreeAlgebra.hom_ext (funext fun x => by simp [ωF_g, ρF_g, θ_ρimg])
  simpa using congrArg MulOpposite.unop (DFunLike.congr_fun h c)

/-- The representation respects the defining relations. -/
theorem ρF_R0 {a b : Fr} (r : R0 a b) : ρF a = ρF b := by
  cases r
  case v_comm x =>
    cases x <;> simp only [map_mul, ρF_g, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6, Matrix.mul_fin_two, mul_zero,
      add_zero, zero_add, mul_one, mul_comm]
  all_goals
    simp only [map_mul, map_sub, map_one, ρF_g, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6, Matrix.mul_fin_two, Matrix.one_fin_two,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
    first
      | (simp only [← LaurentPolynomial.T_add]; norm_num)
      | simp

/-- The natural representation of `U_v(sl₂)`. -/
noncomputable def ρ : Uq →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  RingQuot.liftAlgHom ℤ ⟨ρF, fun a b h => by
    rcases h with r | ⟨c, d, r, rfl, rfl⟩
    · exact ρF_R0 r
    · rw [ρF_ωF, ρF_ωF, ρF_R0 r]⟩

/-- `ρ` on generators. -/
theorem ρ_π (x : Gen) : ρ (πq (g x)) = ρimg x := by
  rw [ρ, RingQuot.liftAlgHom_mkAlgHom_apply, ρF_g]

/-- Non-degeneracy of the model: in `U_v(sl₂)`, `E ≠ 0`, `E ≠ F` and `v ≠ 1`. -/
theorem Uq_nondegenerate : πq (g .E) ≠ 0 ∧ πq (g .E) ≠ πq (g .F) ∧ (vU : Uq) ≠ 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun u => ρ u 0 1) h
    simp [ρ_π, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6] at this
  · have := congrArg (fun u => ρ u 0 1) h
    simp [ρ_π, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6] at this
  · have := congrArg (fun u => ρ u 0 0) h
    have hv : (vU : Uq) = πq (g .v) := rfl
    simp only [hv, ρ_π, map_one] at this
    have := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 1) this
    simp [← LaurentPolynomial.T_zero, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6] at this

end GradedAlgebraSanity.UqSl2

end Omega

section Koszul

/-- The grading of `M` concentrated in degree `n`. -/
def singleGrading (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (n : ℤ) :
    ℤ → Submodule R M :=
  fun i => if i = n then ⊤ else ⊥

/-- The grading concentrated in one degree is a direct sum decomposition. -/
theorem singleGrading_isInternal (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (n : ℤ) :
    DirectSum.IsInternal (singleGrading R M n) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    by_cases hi : i = n
    · subst hi
      have : (⨆ (j) (_ : j ≠ i), singleGrading R M i j) = ⊥ := by
        rw [iSup₂_eq_bot]; intro j hj; simp [singleGrading, hj]
      rw [this]; exact disjoint_bot_right
    · simp [singleGrading, hi]
  · exact eq_top_iff.2 (le_iSup_of_le n (by simp [singleGrading]))

/-- A ring graded trivially (everything in degree `0`). -/
abbrev trivialGrading (A : Type*) [Ring A] : ℤ → Submodule ℤ A := singleGrading ℤ A 0

/-- The trivial grading is multiplicative. -/
instance trivialGrading.gradedMonoid (A : Type*) [Ring A] :
    SetLike.GradedMonoid (trivialGrading A) where
  one_mem := by simp [singleGrading]
  mul_mem := fun i j a b ha hb => by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [singleGrading]

/-- The trivially graded ring. -/
noncomputable instance trivialGrading.gradedRing (A : Type*) [Ring A] :
    GradedRing (trivialGrading A) :=
  { trivialGrading.gradedMonoid A, (singleGrading_isInternal ℤ A 0).chooseDecomposition with }

/-- For the trivial grading `A_{>0} = 0`. -/
theorem positivePart_trivialGrading (A : Type*) [Ring A] :
    GradedRing.positivePart (trivialGrading A) = ⊥ := by
  rw [GradedRing.positivePart, Ideal.span_eq_bot]
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, hi, hx⟩ := hx
  simpa [singleGrading, hi.ne'] using hx

/-- Ranks of the resolution `0 → A → A_0 → 0`. -/
def rk : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

/-- Test (AJS F.1): a semisimple ring concentrated in degree `0` is Koszul, with resolution
`P_0 = A`, `P_n = 0` for `n > 0`.
Catalogue: rt-def-koszul-ring-sanity-1. -/
theorem isKoszul_trivialGrading (A : Type) [Ring A] [IsSemisimpleRing A] :
    GradedRing.IsKoszul (trivialGrading A) := by
  have hP : GradedRing.positivePart (trivialGrading A) = ⊥ := positivePart_trivialGrading A
  have hsub : ∀ n, Subsingleton (Fin (rk (n + 1)) → A) := fun n => by
    show Subsingleton (Fin 0 → A); infer_instance
  let i0 : Fin (rk 0) := ⟨0, Nat.one_pos⟩
  refine ⟨fun i hi a ha => by simpa [singleGrading, hi.ne] using ha, inferInstance, ⟨{
    P := fun n => Fin (rk n) → A
    grading := fun n i => (singleGrading ℤ (Fin (rk n) → A) n i).toAddSubgroup
    isInternal := fun n => singleGrading_isInternal ℤ (Fin (rk n) → A) n
    gradedSMul := fun n => ⟨fun i j a p ha hp => by
      by_cases hi : i = 0
      · subst hi
        simp only [vadd_eq_add, zero_add]
        by_cases hj : j = n <;> simp_all [singleGrading]
      · simp_all [singleGrading]⟩
    projective := fun n => inferInstance
    d := fun n => 0
    ε := (GradedRing.positivePart (trivialGrading A)).mkQ ∘ₗ LinearMap.proj i0
    d_degree := fun n i p _ => zero_mem _
    ε_degree := fun i hi p hp => by
      have : p = 0 := by simpa [singleGrading, hi] using hp
      simp [this]
    ε_surjective := fun q => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨fun _ => a, rfl⟩
    exact_zero := by
      rw [LinearMap.range_zero, eq_comm, LinearMap.ker_eq_bot']
      intro p hp
      have : p i0 = 0 := by
        simpa [Submodule.Quotient.mk_eq_zero, hP] using hp
      funext j
      rw [show j = i0 from Fin.ext (Nat.lt_one_iff.1 j.2), this]; rfl
    exact_succ := fun n => by
      have := hsub n
      ext x; simp [Subsingleton.elim x 0]
    linear := fun n => by simp [singleGrading] }⟩⟩

/-- Non-instance: `ℤ` concentrated in degree `0` is not Koszul (`A_0 = ℤ` is not semisimple).
Catalogue: rt-def-koszul-ring-sanity-2. -/
theorem not_isKoszul_int : ¬ GradedRing.IsKoszul (trivialGrading ℤ) := by
  rintro ⟨-, h, -⟩
  have e := Submodule.quotEquivOfEqBot _ (positivePart_trivialGrading ℤ)
  have : IsSemisimpleModule ℤ ℤ := IsSemisimpleModule.congr e.symm
  have : IsSemisimpleRing ℤ := this
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

namespace KoszulPoly

/-- A homogeneous element of negative degree of `ℚ[x]` (`deg x = 1`) vanishes. -/
theorem eq_zero_of_mem_neg {i : ℤ} (hi : i < 0) {p : S1} (hp : p ∈ 𝒮 i) : p = 0 := by
  rw [mem_weightedHomogeneousSubmodule] at hp
  ext e
  by_contra he
  have h := hp he
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, nsmul_eq_mul, mul_one] at h
  have : (0 : ℤ) ≤ (e default : ℤ) := Nat.cast_nonneg _
  simp only [coeff_zero] at *
  omega

/-- A homogeneous element of positive degree of `ℚ[x]` is divisible by `x`. -/
theorem X_dvd_of_mem_pos {i : ℤ} (hi : 0 < i) {p : S1} (hp : p ∈ 𝒮 i) : X () ∣ p := by
  rw [mem_weightedHomogeneousSubmodule] at hp
  rw [X_dvd_iff_modMonomial_eq_zero]
  ext s
  by_cases hs : Finsupp.single () 1 ≤ s
  · rw [coeff_modMonomial_of_le _ hs, coeff_zero]
  · rw [coeff_modMonomial_of_not_le _ hs, coeff_zero]
    have hs0 : s = 0 := by
      ext
      show s () = 0
      by_contra h0
      exact hs (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))
    subst hs0
    by_contra h
    have := hp h
    simp only [map_zero] at this
    omega

/-- `S_{>0} = (x)` for `S = ℚ[x]`. -/
theorem positivePart_eq : GradedRing.positivePart 𝒮 = Ideal.span {X ()} := by
  refine le_antisymm (Ideal.span_le.2 fun p hp => ?_) (Ideal.span_le.2 ?_)
  · simp only [Set.mem_iUnion] at hp
    obtain ⟨i, hi, hp⟩ := hp
    exact Ideal.mem_span_singleton.2 (X_dvd_of_mem_pos hi hp)
  · rw [Set.singleton_subset_iff]
    exact Ideal.subset_span (Set.mem_iUnion₂.2 ⟨1, one_pos, (X_mem_weighted_iff 1 1).2 rfl⟩)

/-- Reindexing an internal grading by a bijection of `ℤ` keeps it internal. -/
theorem isInternal_comp {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A : ℤ → Submodule R M) (e : ℤ ≃ ℤ) (h : DirectSum.IsInternal A) :
    DirectSum.IsInternal (A ∘ e) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  exact ⟨h.1.comp e.injective, by rw [← h.2]; exact e.iSup_comp⟩

/-- The standard grading of `ℚ[x]` is internal. -/
theorem isInternal_𝒮 : DirectSum.IsInternal 𝒮 := by
  have := weightedDecomposition ℚ (fun _ : Unit => (1 : ℤ))
  exact DirectSum.Decomposition.isInternal 𝒮

/-- The differential `d_0 = x · -` on `S`. -/
noncomputable def d0 : S1 →ₗ[S1] S1 := LinearMap.mulLeft S1 (X ())

/-- `d_0` raises degree by one. -/
theorem d0_degree (i : ℤ) (p : S1) (hp : p ∈ 𝒮 (i - 1)) : d0 p ∈ 𝒮 i := by
  have := SetLike.mul_mem_graded ((X_mem_weighted_iff 1 1).2 rfl) hp
  rwa [add_sub_cancel] at this

/-- `d_0` is injective. -/
theorem ker_d0 : LinearMap.ker d0 = ⊥ :=
  LinearMap.ker_eq_bot'.2 fun _ hp => (mul_eq_zero.1 hp).resolve_left (X_ne_zero ())

/-- Exactness at `P_0`. -/
theorem range_d0 : LinearMap.range d0 = LinearMap.ker (GradedRing.positivePart 𝒮).mkQ := by
  rw [Submodule.ker_mkQ, positivePart_eq]
  ext p
  rw [LinearMap.mem_range, Ideal.mem_span_singleton']
  exact ⟨fun ⟨q, hq⟩ => ⟨q, by rw [mul_comm]; exact hq⟩,
    fun ⟨q, hq⟩ => ⟨q, by rw [← hq, mul_comm]; rfl⟩⟩

/-- The augmentation kills the nonzero degrees. -/
theorem mkQ_degree (i : ℤ) (hi : i ≠ 0) (p : S1) (hp : p ∈ 𝒮 i) :
    (GradedRing.positivePart 𝒮).mkQ p = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rcases lt_or_gt_of_ne hi with h | h
  · rw [eq_zero_of_mem_neg h hp]; exact zero_mem _
  · exact Ideal.subset_span (Set.mem_iUnion₂.2 ⟨i, h, hp⟩)

/-- The shifted grading `i ↦ S_{i-1}` is an `S`-graded module. -/
theorem smul_mem_shift {i j : ℤ} {a b : S1} (ha : a ∈ 𝒮 i) (hb : b ∈ 𝒮 (j - 1)) :
    a * b ∈ 𝒮 (i + j - 1) := by
  rw [add_sub_assoc]
  exact SetLike.mul_mem_graded ha hb

/-- `1 ∈ S_{1-1}`. -/
theorem one_mem_shift : (1 : S1) ∈ 𝒮 (1 - 1) := by
  rw [sub_self]; exact SetLike.one_mem_graded 𝒮

/-- The modules `P_0 = S`, `P_1 = S⟨-1⟩`, `P_n = 0` (`n ≥ 2`). -/
abbrev KP : ℕ → Type
  | 0 => S1
  | 1 => S1
  | _ + 2 => PUnit

/-- The additive groups of `KP`. -/
noncomputable instance KP.addCommGroup : ∀ n, AddCommGroup (KP n)
  | 0 => inferInstanceAs (AddCommGroup S1)
  | 1 => inferInstanceAs (AddCommGroup S1)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

/-- The `S`-modules `KP`. -/
noncomputable instance KP.module : ∀ n, Module S1 (KP n)
  | 0 => inferInstanceAs (Module S1 S1)
  | 1 => inferInstanceAs (Module S1 S1)
  | _ + 2 => inferInstanceAs (Module S1 PUnit)

/-- `P_n = 0` for `n ≥ 2`. -/
instance KP.subsingleton (n : ℕ) : Subsingleton (KP (n + 2)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The gradings: `(P_0)_i = S_i`, `(P_1)_i = S_{i-1}`. -/
noncomputable def KG : ∀ n, ℤ → AddSubgroup (KP n)
  | 0 => fun i => (𝒮 i).toAddSubgroup
  | 1 => fun i => (𝒮 (i - 1)).toAddSubgroup
  | _ + 2 => fun i => (singleGrading ℤ PUnit 0 i).toAddSubgroup

/-- The differentials; `d_0` is multiplication by `x`. -/
noncomputable def Kd : ∀ n, KP (n + 1) →ₗ[S1] KP n
  | 0 => d0
  | _ + 1 => 0

/-- The Koszul resolution `0 → S⟨-1⟩ --x--> S → ℚ → 0` of `ℚ = S/S_{>0}` over `S = ℚ[x]`
(`deg x = 1`): a linear graded projective resolution, so `ℚ[x]` is Koszul.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §F.1, Definition 1 (polynomial rings are the
basic Koszul rings).
Catalogue: rt-def-koszul-ring. -/
noncomputable def koszulResolution : GradedRing.LinearResolution 𝒮 where
  P := KP
  addCommGroup := KP.addCommGroup
  module := KP.module
  grading := KG
  isInternal
    | 0 => isInternal_𝒮
    | 1 => isInternal_comp 𝒮 (Equiv.subRight 1) isInternal_𝒮
    | _ + 2 => singleGrading_isInternal ℤ PUnit 0
  gradedSMul
    | 0 => ⟨fun {_ _ _ _} ha hb => SetLike.mul_mem_graded (A := 𝒮) ha hb⟩
    | 1 => ⟨fun {_ _ _ _} ha hb => smul_mem_shift ha hb⟩
    | _ + 2 => ⟨fun {_ _ _ b} _ _ => by
        rw [Subsingleton.elim b 0, smul_zero]; exact zero_mem _⟩
  projective
    | 0 => inferInstanceAs (Module.Projective S1 S1)
    | 1 => inferInstanceAs (Module.Projective S1 S1)
    | _ + 2 => inferInstanceAs (Module.Projective S1 PUnit)
  d := Kd
  ε := (GradedRing.positivePart 𝒮).mkQ
  d_degree
    | 0, i, p, hp => d0_degree i p hp
    | _ + 1, _, _, _ => zero_mem _
  ε_degree := mkQ_degree
  ε_surjective := Submodule.mkQ_surjective _
  exact_zero := range_d0
  exact_succ
    | 0 => by
        show LinearMap.range (0 : KP 2 →ₗ[S1] S1) = LinearMap.ker d0
        rw [ker_d0, LinearMap.range_zero]
    | n + 1 => by
        ext x
        simp [Kd, Subsingleton.elim x 0]
  linear
    | 0 => (Ideal.eq_top_iff_one _).2 (Submodule.subset_span (SetLike.one_mem_graded 𝒮))
    | 1 => (Ideal.eq_top_iff_one _).2 (Submodule.subset_span one_mem_shift)
    | _ + 2 => Subsingleton.elim _ _

end KoszulPoly

end Koszul
