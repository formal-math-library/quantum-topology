import Canon.Other.Proofs.Lemmas.Algebra.AdjoinEquation
import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoGenerator
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Assembly
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.CrossingRelation
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.Skein.LocalizedRelations
import Canon.Other.Proofs.Lemmas.Skein.Localized.TraceForm
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Nakayama

/-!
# The localised skein module of a knot exterior at `t = -1`

At `t = -1` a class depends only on the homotopy classes of the components and the skein module
is the character ring of the knot group, a meridian multiplying by `-x`, `x` the trace of a
meridian. So when two elements with the trace of a meridian generate the group and the trace `y`
of their product satisfies an equation of degree `n` over `ℂ[x]` with a leading coefficient that
is not zero, the localised skein module is spanned modulo `1 + t` by `n` classes, and is spanned
by them if it is finitely generated.

## Main results

* `Canon.Knot.span_localizedClass_sup_maximalIdeal`
* `Canon.Knot.span_localizedClass_eq_top`
-/

noncomputable section

open Set IsLocalRing
open scoped Manifold ContDiff Polynomial
open LaurentPolynomial Canon.Skein Canon.CharacterVariety

set_option maxSynthPendingDepth 3

namespace Canon

/-- The image of `1 + t` lies in the maximal ideal of `D̄`. -/
theorem algebraMap_onePlusT_mem_maximalIdeal :
    algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing (1 + T 1) ∈ maximalIdeal LocalizedMeridianRing := by
  rw [IsScalarTower.algebraMap_apply ℂ[T;T⁻¹] (ℂ[T;T⁻¹])[T;T⁻¹] LocalizedMeridianRing,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal onePlusTIdeal LocalizedMeridianRing]
  refine Ideal.mem_map_of_mem _ ?_
  rw [onePlusTIdeal, RingHom.mem_ker, ← LaurentPolynomial.C_eq_algebraMap,
    show specializeAtNegOne (LaurentPolynomial.C (1 + T 1)) = LaurentPolynomial.C (0 : ℂ) from
      (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by simp), map_zero]

/-- The traces at two generators of equal trace and at their product generate the character
ring. -/
theorem adjoin_traceElement_pair {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure {a, b} = ⊤) (hb : traceElement G b = traceElement G a) :
    Algebra.adjoin ℂ {traceElement G a, traceElement G (a * b)} = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_traceElement, Algebra.adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  set A := Algebra.adjoin ℂ {traceElement G a, traceElement G (a * b)}
  have hx : traceElement G a ∈ A := Algebra.subset_adjoin (.inl rfl)
  have hy : traceElement G (a * b) ∈ A := Algebra.subset_adjoin (.inr rfl)
  obtain ⟨w, hw, hwe⟩ := trace_mem_of_two_generators hgen (universalRepresentation G)
    (T := (A.map (characterRing G).val).toSubring) ⟨_, hx, rfl⟩
    ⟨_, hx, (congrArg Subtype.val hb).symm⟩ ⟨_, hy, rfl⟩ g
  exact (Subtype.ext hwe : w = traceElement G g) ▸ hw

/-- The value of one component is minus its trace. -/
theorem neg_one_pow_mul_prod_const {A : Type*} [CommRing A] {n : ℕ} (h : n = 1) (c : A) :
    (-1) ^ n * ∏ _i : Fin n, c = -c := by
  subst h
  simp

/-- A polynomial other than zero is a unit of `D̄` at `M + M⁻¹`, the trace of a meridian. -/
theorem isUnit_eval₂_neg_meridianValue {c : ℂ[X]} (hc : c ≠ 0) :
    IsUnit (Polynomial.eval₂ (algebraMap ℂ LocalizedMeridianRing) (-meridianValue) c) := by
  have hres : LocalizedMeridianRing.residue
      (Polynomial.eval₂ (algebraMap ℂ LocalizedMeridianRing) (-meridianValue) c) ≠ 0 := by
    rw [Polynomial.hom_eval₂, map_neg, LocalizedMeridianRing.residue_meridianValue, neg_neg,
      show LocalizedMeridianRing.residue.comp (algebraMap ℂ LocalizedMeridianRing) =
        algebraMap ℂ (RatFunc ℂ) from RingHom.ext fun r => by
          rw [RingHom.comp_apply,
            IsScalarTower.algebraMap_apply ℂ (ℂ[T;T⁻¹])[T;T⁻¹] LocalizedMeridianRing,
            LocalizedMeridianRing.residue_algebraMap,
            show algebraMap ℂ (ℂ[T;T⁻¹])[T;T⁻¹] r = LaurentPolynomial.C (LaurentPolynomial.C r)
              from rfl,
            show specializeAtNegOne (LaurentPolynomial.C (LaurentPolynomial.C r)) =
              LaurentPolynomial.C r from (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by simp)]
          simp [laurentToRatFuncComplex]]
    refine fun h => RatFunc.transcendental_of_ne_C _ (fun ⟨z, hz⟩ => ?_) ⟨c, hc, h⟩
    have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    have h0 : algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.X ^ 2 + 1 - Polynomial.C z * Polynomial.X) = 0 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C]
      rw [← hz]
      field_simp
      ring
    have h2 := congrArg (Polynomial.coeff · 0) ((map_eq_zero_iff _
      (RatFunc.algebraMap_injective ℂ)).1 h0)
    simp at h2
  obtain ⟨d, s, hds⟩ := IsLocalization.exists_mk'_eq onePlusTIdeal.primeCompl
    (Polynomial.eval₂ (algebraMap ℂ LocalizedMeridianRing) (-meridianValue) c)
  rw [← hds] at hres ⊢
  refine (IsLocalization.AtPrime.isUnit_mk'_iff LocalizedMeridianRing onePlusTIdeal d s).2
    fun hd => hres ?_
  rw [LocalizedMeridianRing.residue, IsLocalization.lift_mk', RingHom.comp_apply]
  simp [RingHom.mem_ker.1 hd]

/-- A semilinear map on an algebra with elements `x` and `y` has its values at all powers of `y` in
a submodule that contains those at the powers below the degree of an equation of `y` over `ℂ[x]`
whose leading coefficient acts as a unit. -/
theorem forall_pow_mem_of_isUnit_coeff {A D Q : Type*} [CommRing A] [Algebra ℂ A] [CommRing D]
    [AddCommGroup Q] [Module D Q] {x y : A} (θ : A →+ Q) (φ : ℂ →+* D) (v : D)
    (hsmul : ∀ (r : ℂ) f, θ (r • f) = φ r • θ f) (hx : ∀ f, θ (x * f) = v • θ f)
    {n : ℕ} {P : ℂ[X][X]} (hn : P.natDegree ≤ n)
    (hu : IsUnit (Polynomial.eval₂ φ v (P.coeff n)))
    (hPy : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = 0)
    {N : Submodule D Q} (hlow : ∀ k < n, θ (y ^ k) ∈ N) (k : ℕ) : θ (y ^ k) ∈ N := by
  have hc : ∀ (c : ℂ[X]) f, θ (Polynomial.aeval x c * f) = Polynomial.eval₂ φ v c • θ f := by
    intro c
    induction c using Polynomial.induction_on' with
    | add p p' hp hp' => intro f; simp [map_add, add_mul, hp, hp', add_smul]
    | monomial k r =>
      intro f
      rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, ← Algebra.smul_def,
        smul_mul_assoc, hsmul, mul_smul]
      congr 1
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', pow_succ', mul_assoc, hx, ih, mul_smul]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases lt_or_ge k n with hk | hk
    · exact hlow k hk
    have h0 : ∑ i ∈ Finset.range n, Polynomial.aeval x (P.coeff i) * y ^ i +
        Polynomial.aeval x (P.coeff n) * y ^ n = 0 := by
      rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.sum_range_succ] at hPy
      exact hPy
    have e : Polynomial.aeval x (P.coeff n) * y ^ k = -∑ i ∈ Finset.range n,
        Polynomial.aeval x (P.coeff i) * y ^ (i + (k - n)) := by
      rw [eq_neg_iff_add_eq_zero]
      calc Polynomial.aeval x (P.coeff n) * y ^ k +
            ∑ i ∈ Finset.range n, Polynomial.aeval x (P.coeff i) * y ^ (i + (k - n)) =
          (∑ i ∈ Finset.range n, Polynomial.aeval x (P.coeff i) * y ^ i +
            Polynomial.aeval x (P.coeff n) * y ^ n) * y ^ (k - n) := by
            rw [add_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk, Finset.sum_mul, add_comm]
            simp only [mul_assoc, ← pow_add]
        _ = 0 := by rw [h0, zero_mul]
    rw [← Submodule.smul_mem_iff_of_isUnit N hu, ← hc, e, map_neg, map_sum]
    refine neg_mem (sum_mem fun i hi => ?_)
    rw [hc]
    exact N.smul_mem _ (ih _ (by have := Finset.mem_range.1 hi; omega))

/-- A semilinear map on an algebra generated by `x` and `y` has its values in a submodule that
contains those at the powers of `y` below the degree of an equation of `y` over `ℂ[x]` whose
leading coefficient acts as a unit. -/
theorem forall_mem_of_isUnit_coeff {A D Q : Type*} [CommRing A] [Algebra ℂ A] [CommRing D]
    [AddCommGroup Q] [Module D Q] {x y : A} (θ : A →+ Q) (φ : ℂ →+* D) (v : D)
    (hsmul : ∀ (r : ℂ) f, θ (r • f) = φ r • θ f) (hx : ∀ f, θ (x * f) = v • θ f)
    (hgen : Algebra.adjoin ℂ {x, y} = ⊤) {n : ℕ} {P : ℂ[X][X]}
    (hn : P.natDegree ≤ n) (hu : IsUnit (Polynomial.eval₂ φ v (P.coeff n)))
    (hPy : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = 0)
    {N : Submodule D Q} (hlow : ∀ k < n, θ (y ^ k) ∈ N) (f : A) : θ f ∈ N := by
  have hpow : ∀ k, θ (y ^ k) ∈ N :=
    forall_pow_mem_of_isUnit_coeff θ φ v hsmul hx hn hu hPy hlow
  suffices h : ∀ f ∈ Algebra.adjoin ℂ {x, y}, ∀ g : A, (∀ k, θ (g * y ^ k) ∈ N) →
      ∀ k, θ (f * g * y ^ k) ∈ N by
    simpa using h f (hgen ▸ Algebra.mem_top) 1 (fun k => by simpa using hpow k) 0
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    intro g hg k
    rcases hz with rfl | rfl
    · rw [mul_assoc, hx]
      exact N.smul_mem _ (hg k)
    · rw [mul_comm z, mul_assoc, ← pow_succ']
      exact hg (k + 1)
  | algebraMap r =>
    intro g hg k
    rw [← Algebra.smul_def, smul_mul_assoc, hsmul]
    exact N.smul_mem _ (hg k)
  | add f f' _ _ hf hf' =>
    intro g hg k
    rw [add_mul, add_mul, map_add]
    exact N.add_mem (hf g hg k) (hf' g hg k)
  | mul f f' _ _ hf hf' =>
    intro g hg k
    rw [mul_assoc f]
    exact hf _ (hf' g hg) k

/-- In an algebra generated by `x` and a root `y` of an equation of degree `n` over `ℂ[x]` with
leading coefficient other than zero every element is a root of such an equation. -/
theorem exists_equation_of_adjoin_pair {A : Type*} [CommRing A] [Algebra ℂ A] {x y : A}
    (hgen : Algebra.adjoin ℂ {x, y} = ⊤) {n : ℕ} {P : ℂ[X][X]} (hn : P.natDegree ≤ n)
    (hlead : P.coeff n ≠ 0)
    (hPy : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = 0) (c : A) :
    ∃ Q : ℂ[X][X], Q.natDegree ≤ n ∧ Q.coeff n ≠ 0 ∧
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom c Q = 0 := by
  algebraize [(Polynomial.aeval (R := ℂ) x).toRingHom]
  refine exists_equation_of_mem_adjoin hn hlead hPy ?_
  have h : c ∈ Algebra.adjoin ℂ {x, y} := hgen ▸ Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · rw [← Polynomial.aeval_X (R := ℂ) z]
      exact Subalgebra.algebraMap_mem _ Polynomial.X
    · exact Algebra.subset_adjoin rfl
  | algebraMap r =>
    rw [← Polynomial.aeval_C (R := ℂ) x r]
    exact Subalgebra.algebraMap_mem _ (Polynomial.C r)
  | add u v _ _ hu hv => exact add_mem hu hv
  | mul u v _ _ hu hv => exact mul_mem hu hv

namespace Knot

variable (K : Knot)

/-- The skein relation in the localised skein module. -/
theorem localizedClass_kauffmanTriple {L LA LB : FramedLink (𝓡 3) K.sphereComplement}
    (h : Skein.IsKauffmanTriple K.complementOrientation L LA LB) :
    K.localizedClass L = algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing (T 1) • K.localizedClass LA +
      algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing (T (-1)) • K.localizedClass LB := by
  have hinv : (↑(isUnit_T (R := ℂ) 1).unit⁻¹ : ℂ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp)
  simp only [Knot.localizedClass]
  rw [SkeinModule.mk_kauffmanTriple h, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, IsUnit.unit_spec, hinv, ← algebraMap_smul LocalizedMeridianRing,
    ← algebraMap_smul LocalizedMeridianRing (T (-1) : ℂ[T;T⁻¹]), Submodule.Quotient.mk_add]
  rfl

/-- A trivial circle in the localised skein module. -/
theorem localizedClass_trivialCircleExtension {L L' : FramedLink (𝓡 3) K.sphereComplement}
    (h : Skein.IsTrivialCircleExtension K.complementOrientation L L') :
    K.localizedClass L' =
      algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing (-(T 2 + T (-2))) • K.localizedClass L := by
  have hinv : (↑(isUnit_T (R := ℂ) 1).unit⁻¹ : ℂ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp)
  simp only [Knot.localizedClass]
  rw [SkeinModule.mk_trivialCircleExtension h, TensorProduct.tmul_smul, IsUnit.unit_spec, hinv,
    T_pow, T_pow, ← algebraMap_smul LocalizedMeridianRing]
  norm_num
  rfl

/-- A loop represented by the meridian of a tube has its trace. -/
theorem traceElement_eq_of_loopRepresents [PathConnectedSpace K.sphereComplement]
    {x₀ : K.sphereComplement} {g a : FundamentalGroup K.sphereComplement x₀}
    {f : Circle × ℂ → SphereThree} (hf : K.IsSmoothTube f)
    (ha : loopTrace (universalRepresentation (FundamentalGroup K.sphereComplement x₀))
        hf.meridianCurve = (traceElement (FundamentalGroup K.sphereComplement x₀) a).1)
    (hg : LoopRepresents hf.meridianCurve g) : traceElement _ g = traceElement _ a :=
  Subtype.ext ((trace_eq_loopTrace (ρ := universalRepresentation _) hg).trans ha)

/-- The skein module over `ℂ` at `A = -1` maps onto the classes modulo `1 + t`, semilinearly. -/
theorem exists_classMap :
    ∃ θ₀ : SkeinModule K.complementOrientation ℂ (-1) →+
        K.LocalizedSkeinModule ⧸
          (maximalIdeal LocalizedMeridianRing • (⊤ : Submodule LocalizedMeridianRing
            K.LocalizedSkeinModule)),
      (∀ (r : ℂ) u, θ₀ (r • u) = algebraMap ℂ LocalizedMeridianRing r • θ₀ u) ∧
      ∀ L, θ₀ (SkeinModule.mk K.complementOrientation ℂ (-1) L) =
        Submodule.Quotient.mk (K.localizedClass L) := by
  set S := maximalIdeal LocalizedMeridianRing •
    (⊤ : Submodule LocalizedMeridianRing K.LocalizedSkeinModule)
  let _ : Module ℂ (K.LocalizedSkeinModule ⧸ S) :=
    Module.compHom _ (algebraMap ℂ LocalizedMeridianRing)
  let q : FramedLink (𝓡 3) K.sphereComplement → K.LocalizedSkeinModule ⧸ S :=
    fun L => Submodule.Quotient.mk (K.localizedClass L)
  -- scalars congruent modulo `1 + t` act alike
  have hcongr : ∀ (p : ℂ[T;T⁻¹]) (c : ℂ),
      (∃ r, p - LaurentPolynomial.C c = (1 + T 1) * r) → ∀ x : K.LocalizedSkeinModule ⧸ S,
        algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing p • x = c • x := by
    rintro p c ⟨r, hr⟩ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S x
    show algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing p • (Submodule.Quotient.mk y : _ ⧸ S) =
      algebraMap ℂ LocalizedMeridianRing c • (Submodule.Quotient.mk y : _ ⧸ S)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← sub_smul, IsScalarTower.algebraMap_apply ℂ ℂ[T;T⁻¹] LocalizedMeridianRing, ← map_sub,
      ← LaurentPolynomial.C_eq_algebraMap, hr, map_mul]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ algebraMap_onePlusT_mem_maximalIdeal)
      trivial
  have hunit : ((-1 : ℂˣ) : ℂ) = -1 ∧ ((-1 : ℂˣ)⁻¹ : ℂˣ).1 = -1 := ⟨rfl, by simp⟩
  have hT₁ : (T 1 : ℂ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
  have hT₂ : (T 1 : ℂ[T;T⁻¹]) * T 1 = T 2 := by rw [← T_add]; norm_num
  have hT₃ : (T 2 : ℂ[T;T⁻¹]) * T (-2) = 1 := by rw [← T_add]; norm_num
  have h₁ : ∀ L LA LB, Skein.IsKauffmanTriple K.complementOrientation L LA LB →
      q L = ((-1 : ℂˣ) : ℂ) • q LA + ((-1 : ℂˣ)⁻¹ : ℂˣ).1 • q LB := fun L LA LB h => by
    simp only [q]
    rw [K.localizedClass_kauffmanTriple h, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hunit.1, hunit.2,
      hcongr (T 1) (-1) ⟨1, by simp; ring⟩, hcongr (T (-1)) (-1) ⟨T (-1), by
        rw [map_neg, map_one]; linear_combination -hT₁⟩]
  have h₂ : ∀ L L', Skein.IsTrivialCircleExtension K.complementOrientation L L' →
      q L' = -(((-1 : ℂˣ) : ℂ) ^ 2 + ((-1 : ℂˣ)⁻¹ : ℂˣ).1 ^ 2) • q L := fun L L' h => by
    simp only [q]
    rw [K.localizedClass_trivialCircleExtension h, Submodule.Quotient.mk_smul, hunit.1,
      hunit.2, hcongr _ (-2) ⟨(1 - T 1) * (1 - T (-2)), by
        rw [map_neg, map_ofNat]
        linear_combination (1 - T (-2)) * hT₂ - hT₃⟩]
    norm_num
  have h₀ : ∀ L L', FramedLink.IsotopyStep L L' → q L = q L' := fun L L' h => by
    refine congrArg Submodule.Quotient.mk ?_
    simp only [Knot.localizedClass]
    rw [SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ h)]
  let θ₀ : SkeinModule K.complementOrientation ℂ (-1) →ₗ[ℂ] K.LocalizedSkeinModule ⧸ S :=
    SkeinModule.lift q h₀ h₁ h₂
  exact ⟨θ₀.toAddMonoidHom, fun r u => θ₀.map_smul r u,
    fun L => SkeinModule.lift_mk q h₀ h₁ h₂ L⟩

/-- Under an isomorphism with the character ring that sends links to products of minus traces a
meridian extension multiplies by minus the trace of a meridian. -/
theorem map_meridianExtension [PathConnectedSpace K.sphereComplement]
    {x₀ : K.sphereComplement} {a : FundamentalGroup K.sphereComplement x₀}
    (ha : ∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
      loopTrace (universalRepresentation (FundamentalGroup K.sphereComplement x₀))
        hf.meridianCurve = (traceElement (FundamentalGroup K.sphereComplement x₀) a).1)
    {μ : SkeinModule K.complementOrientation ℂ (-1) →ₗ[ℂ]
      SkeinModule K.complementOrientation ℂ (-1) →ₗ[ℂ] SkeinModule K.complementOrientation ℂ (-1)}
    (hμ : IsUnionProduct (SkeinModule.mk K.complementOrientation ℂ (-1)) μ)
    {ψ : SkeinModule K.complementOrientation ℂ (-1) →
      characterRing (FundamentalGroup K.sphereComplement x₀)}
    (hψmul : ∀ u v, ψ (μ u v) = ψ u * ψ v)
    (hψ : ∀ (L : FramedLink (𝓡 3) K.sphereComplement)
      (g : Fin L.numComponents → FundamentalGroup K.sphereComplement x₀),
      (∀ i, LoopRepresents (L.curve i) (g i)) → ψ (SkeinModule.mk _ ℂ (-1) L) =
        (-1) ^ L.numComponents * ∏ i, traceElement _ (g i))
    {L U : FramedLink (𝓡 3) K.sphereComplement} (hU : K.IsMeridianExtension L U) :
    ψ (SkeinModule.mk _ ℂ (-1) U) = -(traceElement _ a * ψ (SkeinModule.mk _ ℂ (-1) L)) := by
  obtain ⟨f, hf, -, μ₁, hμU, hμ₁⟩ := hU
  obtain ⟨g, hg⟩ := exists_loopRepresents hf.meridianCurve hf.periodic_meridianCurve x₀
  have hg' : ∀ i, LoopRepresents (hf.meridianLink.curve i) g := fun i => by
    rwa [show hf.meridianLink.curve i = hf.meridianCurve from
      funext fun t => hf.curve_meridianLink i t]
  rw [← hμ L μ₁ U hμU, hψmul,
    SkeinModule.mk_eq_mk_of_isIsotopic (hf.isIsotopic_meridianLink hμ₁),
    hψ hf.meridianLink (fun _ => g) hg',
    K.traceElement_eq_of_loopRepresents hf (ha f hf) hg,
    neg_one_pow_mul_prod_const (show hf.meridianLink.numComponents = 1 from rfl),
    mul_neg, mul_comm]

-- The quotient of the tensor product makes instance unification slow.
set_option maxHeartbeats 800000 in
/-- The classes at `t = -1` are a semilinear image of the character ring: a link goes to the class
of the product of minus the traces of its components, and the trace of a meridian acts as
`M + M⁻¹`. -/
theorem exists_fibreMap [PathConnectedSpace K.sphereComplement]
    {x₀ : K.sphereComplement} {a : FundamentalGroup K.sphereComplement x₀}
    (ha : ∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
      loopTrace (universalRepresentation (FundamentalGroup K.sphereComplement x₀))
        hf.meridianCurve = (traceElement (FundamentalGroup K.sphereComplement x₀) a).1) :
    ∃ θ : characterRing (FundamentalGroup K.sphereComplement x₀) →+
        K.LocalizedSkeinModule ⧸
          (maximalIdeal LocalizedMeridianRing • (⊤ : Submodule LocalizedMeridianRing
            K.LocalizedSkeinModule)),
      (∀ (r : ℂ) f, θ (r • f) = algebraMap ℂ LocalizedMeridianRing r • θ f) ∧
      (∀ f, θ (traceElement _ a * f) = (-meridianValue) • θ f) ∧
      (∀ (L : FramedLink (𝓡 3) K.sphereComplement)
        (g : Fin L.numComponents → FundamentalGroup K.sphereComplement x₀),
        (∀ i, LoopRepresents (L.curve i) (g i)) →
          θ ((-1) ^ L.numComponents * ∏ i, traceElement _ (g i)) =
            Submodule.Quotient.mk (K.localizedClass L)) ∧
      ∀ L, ∃ f, θ f = Submodule.Quotient.mk (K.localizedClass L) := by
  obtain ⟨θ₀, hsmul, hθ₀⟩ := K.exists_classMap
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨μ, hμ, -, -, -, ψ, hψmul, -, hψ⟩ :=
    exists_characterRingEquiv hE K.complementOrientation x₀
      (mk_eq_of_loopRepresents_of_free (mk_eq_of_curve_eq _ ℂ hE) (by simp) hE)
      (exists_crossing_relation hE K.complementOrientation ℂ)
  refine ⟨θ₀.comp ψ.symm.toLinearMap.toAddMonoidHom, fun r f => ?_, fun f => ?_,
    fun L g hg => ?_, fun L => ⟨ψ (SkeinModule.mk _ ℂ (-1) L), ?_⟩⟩
  · show θ₀ (ψ.symm (r • f)) = _
    rw [map_smul, hsmul]
    rfl
  · obtain ⟨s, rfl⟩ := ψ.surjective f
    show θ₀ (ψ.symm _) = (-meridianValue) • θ₀ (ψ.symm (ψ s))
    rw [ψ.symm_apply_apply]
    induction s using SkeinModule.induction_on with
    | h0 => simp
    | hadd u v hu hv =>
      rw [map_add ψ, mul_add, map_add ψ.symm, map_add, map_add, hu, hv, smul_add]
    | hmk r L =>
      obtain ⟨U, hU⟩ := K.exists_meridianExtension L
      rw [map_smul, mul_smul_comm, ← neg_neg (_ * ψ _), ← K.map_meridianExtension ha hμ hψmul hψ hU,
        map_smul, map_neg, ψ.symm_apply_apply, hsmul, hsmul, map_neg, hθ₀, hθ₀,
        K.localizedClass_meridianExtension hU, Submodule.Quotient.mk_smul, ← neg_smul, smul_comm]
  · show θ₀ (ψ.symm _) = _
    rw [← hψ L g hg, ψ.symm_apply_apply, hθ₀]
  · show θ₀ (ψ.symm _) = _
    rw [ψ.symm_apply_apply, hθ₀]

/-- A submodule whose image modulo `1 + t` holds the values of a fibre map is everything modulo
`1 + t`. -/
theorem sup_maximalIdeal_eq_top_of_forall_mem {A : Type*} [AddCommGroup A]
    (θ : A →+ K.LocalizedSkeinModule ⧸
      (maximalIdeal LocalizedMeridianRing • (⊤ : Submodule LocalizedMeridianRing
        K.LocalizedSkeinModule)))
    (hsurj : ∀ L, ∃ f, θ f = Submodule.Quotient.mk (K.localizedClass L))
    {N : Submodule LocalizedMeridianRing K.LocalizedSkeinModule}
    (hall : ∀ f, θ f ∈ N.map (maximalIdeal LocalizedMeridianRing •
      (⊤ : Submodule LocalizedMeridianRing K.LocalizedSkeinModule)).mkQ) :
    N ⊔ maximalIdeal LocalizedMeridianRing • ⊤ = ⊤ := by
  set S := maximalIdeal LocalizedMeridianRing •
    (⊤ : Submodule LocalizedMeridianRing K.LocalizedSkeinModule)
  refine eq_top_iff.2 fun m _ => ?_
  suffices h : S.mkQ m ∈ N.map S.mkQ by
    obtain ⟨m', hm', he⟩ := h
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at he
    simpa using Submodule.sub_mem _ (Submodule.mem_sup_left (T := S) hm')
      (Submodule.mem_sup_right (S := N) he)
  have hm : m ∈ Submodule.span LocalizedMeridianRing (range K.localizedClass) :=
    (K.span_range_localizedClass).symm ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨L, rfl⟩ := hv
    obtain ⟨f, hf⟩ := hsurj L
    rw [Submodule.mkQ_apply, ← hf]
    exact hall f
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ (hu trivial) (hv trivial)
  | smul r v _ hv => rw [map_smul]; exact Submodule.smul_mem _ r (hv trivial)

-- The quotient of the tensor product makes instance unification slow.
set_option maxHeartbeats 800000 in
/-- If `a` and `b` generate the knot group, have the trace of a meridian, and the trace of `a * b`
satisfies an equation of degree `n` over `ℂ[tr a]` with a leading coefficient other than zero, then
modulo `1 + t` the localised skein module is spanned by links with `k < n` components in the class
of `a * b`. -/
theorem span_localizedClass_sup_maximalIdeal [PathConnectedSpace K.sphereComplement]
    {x₀ : K.sphereComplement} {a b : FundamentalGroup K.sphereComplement x₀}
    (hgen : Subgroup.closure {a, b} = ⊤)
    (ha : ∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
      loopTrace (universalRepresentation (FundamentalGroup K.sphereComplement x₀))
        hf.meridianCurve = (traceElement (FundamentalGroup K.sphereComplement x₀) a).1)
    (hb : traceElement _ b = traceElement _ a) {n : ℕ} {P : ℂ[X][X]} (hn : P.natDegree ≤ n)
    (hlead : P.coeff n ≠ 0)
    (hPab : Polynomial.eval₂ (Polynomial.aeval (traceElement _ a)).toRingHom
      (traceElement _ (a * b)) P = 0)
    (Y : Fin n → FramedLink (𝓡 3) K.sphereComplement)
    (hY : ∀ k, (Y k).numComponents = k ∧ ∀ i, LoopRepresents ((Y k).curve i) (a * b)) :
    Submodule.span LocalizedMeridianRing (range fun k => K.localizedClass (Y k)) ⊔
      maximalIdeal LocalizedMeridianRing • ⊤ = ⊤ := by
  set S := maximalIdeal LocalizedMeridianRing •
    (⊤ : Submodule LocalizedMeridianRing K.LocalizedSkeinModule)
  obtain ⟨θ, hsmul, hx, hlink, hsurj⟩ := K.exists_fibreMap ha
  set N := Submodule.span LocalizedMeridianRing (range fun k => K.localizedClass (Y k))
  have hall : ∀ f, θ f ∈ N.map S.mkQ := by
    refine forall_mem_of_isUnit_coeff θ (algebraMap ℂ LocalizedMeridianRing) (-meridianValue) hsmul
      hx (adjoin_traceElement_pair hgen hb) hn (isUnit_eval₂_neg_meridianValue hlead) hPab
      fun k hk => ?_
    obtain ⟨hc, hg⟩ := hY ⟨k, hk⟩
    have h := hlink (Y ⟨k, hk⟩) (fun _ => a * b) hg
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc, ← mul_pow, neg_one_mul,
      neg_pow, show ((-1 : characterRing (FundamentalGroup K.sphereComplement x₀)) ^ k *
        traceElement _ (a * b) ^ k) = (-1 : ℂ) ^ k • traceElement _ (a * b) ^ k by
          rw [Algebra.smul_def, map_pow, map_neg, map_one], hsmul] at h
    have hu : IsUnit (algebraMap ℂ LocalizedMeridianRing ((-1) ^ k)) :=
      (isUnit_neg_one.pow k).map _
    rw [← Submodule.smul_mem_iff_of_isUnit _ hu, h]
    exact ⟨_, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩, rfl⟩
  exact K.sup_maximalIdeal_eq_top_of_forall_mem θ hsurj hall

/-- If the localised skein module is finitely generated, the same links generate it. -/
theorem span_localizedClass_eq_top [PathConnectedSpace K.sphereComplement]
    [Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule]
    {x₀ : K.sphereComplement} {a b : FundamentalGroup K.sphereComplement x₀}
    (hgen : Subgroup.closure {a, b} = ⊤)
    (ha : ∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
      loopTrace (universalRepresentation (FundamentalGroup K.sphereComplement x₀))
        hf.meridianCurve = (traceElement (FundamentalGroup K.sphereComplement x₀) a).1)
    (hb : traceElement _ b = traceElement _ a) {n : ℕ} {P : ℂ[X][X]} (hn : P.natDegree ≤ n)
    (hlead : P.coeff n ≠ 0)
    (hPab : Polynomial.eval₂ (Polynomial.aeval (traceElement _ a)).toRingHom
      (traceElement _ (a * b)) P = 0)
    (Y : Fin n → FramedLink (𝓡 3) K.sphereComplement)
    (hY : ∀ k, (Y k).numComponents = k ∧ ∀ i, LoopRepresents ((Y k).curve i) (a * b)) :
    Submodule.span LocalizedMeridianRing (range fun k => K.localizedClass (Y k)) = ⊤ :=
  top_le_iff.1 <| Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _)
    (K.span_localizedClass_sup_maximalIdeal hgen ha hb hn hlead hPab Y hY).ge

-- The quotient of the tensor product makes instance unification slow.
set_option maxHeartbeats 800000 in
/-- Under the same hypotheses `n` elements span the localised skein module modulo `1 + t`, and
span it if it is finitely generated. -/
theorem exists_span_eq_top [PathConnectedSpace K.sphereComplement]
    {x₀ : K.sphereComplement} {a b : FundamentalGroup K.sphereComplement x₀}
    (hgen : Subgroup.closure {a, b} = ⊤)
    (ha : ∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
      loopTrace (universalRepresentation (FundamentalGroup K.sphereComplement x₀))
        hf.meridianCurve = (traceElement (FundamentalGroup K.sphereComplement x₀) a).1)
    (hb : traceElement _ b = traceElement _ a) {n : ℕ} {P : ℂ[X][X]} (hn : P.natDegree ≤ n)
    (hlead : P.coeff n ≠ 0)
    (hPab : Polynomial.eval₂ (Polynomial.aeval (traceElement _ a)).toRingHom
      (traceElement _ (a * b)) P = 0) :
    ∃ u : Fin n → K.LocalizedSkeinModule,
      Submodule.span LocalizedMeridianRing (range u) ⊔ maximalIdeal LocalizedMeridianRing • ⊤ = ⊤ ∧
      (Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule →
        Submodule.span LocalizedMeridianRing (range u) = ⊤) := by
  obtain ⟨θ, hsmul, hx, -, hsurj⟩ := K.exists_fibreMap ha
  choose u hu using fun k : Fin n =>
    Submodule.mkQ_surjective (maximalIdeal LocalizedMeridianRing •
      (⊤ : Submodule LocalizedMeridianRing K.LocalizedSkeinModule))
      (θ (traceElement _ (a * b) ^ (k : ℕ)))
  have h : Submodule.span LocalizedMeridianRing (range u) ⊔
      maximalIdeal LocalizedMeridianRing • ⊤ = ⊤ :=
    K.sup_maximalIdeal_eq_top_of_forall_mem θ hsurj <|
      forall_mem_of_isUnit_coeff θ (algebraMap ℂ LocalizedMeridianRing) (-meridianValue) hsmul hx
        (adjoin_traceElement_pair hgen hb) hn (isUnit_eval₂_neg_meridianValue hlead) hPab
        fun k hk => ⟨u ⟨k, hk⟩, Submodule.subset_span (mem_range_self _), hu ⟨k, hk⟩⟩
  exact ⟨u, h, fun hfin => top_le_iff.1 <| Submodule.le_of_le_smul_of_le_jacobson_bot hfin.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _) h.ge⟩

-- The quotient of the tensor product makes instance unification slow.
set_option maxHeartbeats 800000 in
/-- If the classes of links of `k` components in the free class of one element span a finitely
generated localised skein module, those with `k < n` span it. -/
theorem span_copies_eq_top [PathConnectedSpace K.sphereComplement]
    [Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule]
    {x₀ : K.sphereComplement} {a b : FundamentalGroup K.sphereComplement x₀}
    (hgen : Subgroup.closure {a, b} = ⊤)
    (ha : ∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
      loopTrace (universalRepresentation (FundamentalGroup K.sphereComplement x₀))
        hf.meridianCurve = (traceElement (FundamentalGroup K.sphereComplement x₀) a).1)
    (hb : traceElement _ b = traceElement _ a) {n : ℕ} {P : ℂ[X][X]} (hn : P.natDegree ≤ n)
    (hlead : P.coeff n ≠ 0)
    (hPab : Polynomial.eval₂ (Polynomial.aeval (traceElement _ a)).toRingHom
      (traceElement _ (a * b)) P = 0)
    {g : FundamentalGroup K.sphereComplement x₀} (Y : ℕ → FramedLink (𝓡 3) K.sphereComplement)
    (hY : ∀ k, (Y k).numComponents = k ∧ ∀ i, LoopRepresents ((Y k).curve i) g)
    (hspan : Submodule.span LocalizedMeridianRing (range fun k => K.localizedClass (Y k)) = ⊤) :
    Submodule.span LocalizedMeridianRing (range fun k : Fin n => K.localizedClass (Y k)) = ⊤ := by
  set S := maximalIdeal LocalizedMeridianRing •
    (⊤ : Submodule LocalizedMeridianRing K.LocalizedSkeinModule)
  obtain ⟨θ, hsmul, hx, hlink, -⟩ := K.exists_fibreMap ha
  obtain ⟨Q, hQn, hQlead, hQc⟩ :=
    exists_equation_of_adjoin_pair (adjoin_traceElement_pair hgen hb) hn hlead hPab
      (traceElement _ g)
  set N := Submodule.span LocalizedMeridianRing (range fun k : Fin n => K.localizedClass (Y k))
  -- a link of `k` copies is the value at the power of the trace, up to sign
  have hval : ∀ k, algebraMap ℂ LocalizedMeridianRing ((-1) ^ k) • θ (traceElement _ g ^ k) =
      Submodule.Quotient.mk (K.localizedClass (Y k)) := fun k => by
    have h := hlink (Y k) (fun _ => g) (hY k).2
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, (hY k).1,
      show ((-1 : characterRing (FundamentalGroup K.sphereComplement x₀)) ^ k *
        traceElement _ g ^ k) = (-1 : ℂ) ^ k • traceElement _ g ^ k by
          rw [Algebra.smul_def, map_pow, map_neg, map_one], hsmul] at h
  have hu : ∀ k : ℕ, IsUnit (algebraMap ℂ LocalizedMeridianRing ((-1) ^ k)) := fun k =>
    (isUnit_neg_one.pow k).map _
  have hall : ∀ k, θ (traceElement _ g ^ k) ∈ N.map S.mkQ :=
    forall_pow_mem_of_isUnit_coeff θ (algebraMap ℂ LocalizedMeridianRing) (-meridianValue) hsmul hx
      hQn (isUnit_eval₂_neg_meridianValue hQlead) hQc fun k hk => by
        rw [← Submodule.smul_mem_iff_of_isUnit _ (hu k), hval]
        exact ⟨_, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩, rfl⟩
  refine top_le_iff.1 <| Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _) (hspan.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨k, rfl⟩
  obtain ⟨m, hm, he⟩ := (hval k) ▸ Submodule.smul_mem _ _ (hall k)
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at he
  simpa using Submodule.sub_mem _ (Submodule.mem_sup_left (T := S) hm)
    (Submodule.mem_sup_right (S := N) he)

end Knot

end Canon

end
