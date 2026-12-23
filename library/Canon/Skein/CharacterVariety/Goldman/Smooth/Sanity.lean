import Canon.Skein.CharacterVariety.Goldman.Smooth
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.KrullDimension.Field

open scoped MatrixGroups DualNumber
open Matrix

noncomputable section

namespace GoldmanSmoothSanity

/-- `I(A) = 0` for `A ∈ SL(n, ℝ) ⊂ SL(n, ℂ)`, since `tr A` is real. Catches `I` taken
as `2 Re tr` or any non-imaginary part of the trace.
Catalogue: qt-def-imaginary-part-trace-invariant-function-i. -/
theorem imTraceFunction_real {n : Type*} [Fintype n] [DecidableEq n] (A : SpecialLinearGroup n ℝ) :
    GeneralLinearGroup.imTraceFunction
      (SpecialLinearGroup.toGL (SpecialLinearGroup.map Complex.ofRealHom A)) = 0 := by
  simp [GeneralLinearGroup.imTraceFunction, Matrix.trace, Complex.im_sum]

section Killing

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The source's formula: the trace form of the standard representation of `sl(n, R)` is
`(X, Y) = Tr(XY)`, for every finite `n` and commutative ring `R`.
Catalogue: qt-def-normalized-killing-form-long-root-of-squared-length-2. -/
theorem normalizedKillingForm_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (X Y : LieAlgebra.SpecialLinear.sl n R) :
    LieAlgebra.SpecialLinear.normalizedKillingForm n R X Y =
      trace ((X : Matrix n n R) * (Y : Matrix n n R)) := by
  rw [LieAlgebra.SpecialLinear.normalizedKillingForm, LieModule.traceForm_apply_apply]
  have h : LieModule.toEnd R (LieAlgebra.SpecialLinear.sl n R) (n → R) X ∘ₗ
      LieModule.toEnd R (LieAlgebra.SpecialLinear.sl n R) (n → R) Y =
        Matrix.toLin' ((X : Matrix n n R) * (Y : Matrix n n R)) := by
    refine LinearMap.ext fun v => ?_
    change (X : Matrix n n R) *ᵥ ((Y : Matrix n n R) *ᵥ v) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  rw [h, LinearMap.trace_eq_matrix_trace R (Pi.basisFun R n), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

/-- On `sl(2, ℂ)` the coroot `H_θ = diag(1, -1)` of the longest root has `(H, H) = 2`.
Catches a wrong normalisation: `2 Tr XY`, or the Killing form `2N Tr XY` itself.
Catalogue: qt-def-normalized-killing-form-long-root-of-squared-length-2. -/
theorem normalizedKillingForm_coroot :
    LieAlgebra.SpecialLinear.normalizedKillingForm (Fin 2) ℂ
      ⟨(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ), LinearMap.mem_ker.2 (by simp [trace_fin_two])⟩
      ⟨(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ),
        LinearMap.mem_ker.2 (by simp [trace_fin_two])⟩ = 2 := by
  rw [normalizedKillingForm_apply]
  simp [Matrix.trace_fin_two]
  norm_num

/-- On `sl(3, ℂ)` adjacent simple coroots `H₁ = E₁₁ - E₂₂`, `H₂ = E₂₂ - E₃₃` pair to
`-1`. Catches a wrong normalisation or a sign flip of the form.
Catalogue: qt-def-normalized-killing-form-long-root-of-squared-length-2. -/
theorem normalizedKillingForm_adjacent :
    LieAlgebra.SpecialLinear.normalizedKillingForm (Fin 3) ℂ
      ⟨(!![1, 0, 0; 0, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ),
        LinearMap.mem_ker.2 (by simp [trace_fin_three])⟩
      ⟨(!![0, 0, 0; 0, 1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ),
        LinearMap.mem_ker.2 (by simp [trace_fin_three])⟩ =
      -1 := by
  rw [normalizedKillingForm_apply]
  simp [Matrix.trace_fin_three]

end Killing

section DoubleCentralizer

variable {π G : Type*} [Group π] [Group G]

/-- `φ(π) ≤ G_φ`: the image commutes with everything commuting with it. Catches `G_φ` taken to be
the single centralizer `C(φ)` (which contains `φ(π)` only for abelian image).
Catalogue: qt-def-g-the-centralizer-of-the-centralizer. -/
theorem range_le_doubleCentralizer (φ : π →* G) :
    φ.range ≤ CharacterVariety.doubleCentralizer φ :=
  Subgroup.le_centralizer_iff.2 le_rfl

/-- Degenerate case: for the trivial representation `C(φ) = G`, so `G_φ` is the centre. Catches
the single centralizer (all of `G` here). Catalogue: qt-def-g-the-centralizer-of-the-centralizer. -/
theorem doubleCentralizer_one :
    CharacterVariety.doubleCentralizer (1 : π →* G) = Subgroup.center G := by
  have h : Subgroup.centralizer ((1 : π →* G).range : Set G) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.2 (by
      rintro _ ⟨x, rfl⟩
      simp)
  rw [CharacterVariety.doubleCentralizer, h, Subgroup.coe_top, Subgroup.centralizer_univ]

end DoubleCentralizer

section MinimalCentralizer

/-- Degenerate case: for a trivial adjoint action (abelian `G`) every representation satisfies
(1.4), however large the centre. Catches (1.4) with the centre forgotten (`dim z(φ) = 0`).
Catalogue: qt-def-smooth-locus-of-the-representation-variety. -/
theorem minimalCentralizerLocus_trivial {k V π G : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Group π] [Group G] :
    CharacterVariety.minimalCentralizerLocus (Representation.trivial k G V) =
      (Set.univ : Set (π →* G)) := by
  refine Set.eq_univ_of_forall fun φ => ?_
  have h1 : Representation.invariants ((Representation.trivial k G V).comp φ) = ⊤ :=
    eq_top_iff.2 fun v _ g => by simp
  have h2 : (Representation.trivial k G V).invariants = ⊤ := eq_top_iff.2 fun v _ g => by simp
  show Module.finrank k _ = Module.finrank k _
  rw [h1, h2]

/-- The unipotent `u = [[1, 1], [0, 1]] ∈ SL(2, ℂ)`. -/
def sl2U : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The unipotent `l = [[1, 0], [1, 1]] ∈ SL(2, ℂ)`. -/
def sl2L : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The trace-free `2 × 2` complex matrices, `sl(2, ℂ)`. -/
abbrev Sl2 : Type := LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)

/-- The adjoint representation `Ad(g) X = g X g⁻¹` of `SL(2, ℂ)` on `sl(2, ℂ)`. -/
def sl2Ad : Representation ℂ SL(2, ℂ) Sl2 where
  toFun g := ((LinearMap.mulLeft ℂ (g : Matrix (Fin 2) (Fin 2) ℂ)).comp
      (LinearMap.mulRight ℂ ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ))).restrict fun X hX => by
    have hX' : Matrix.trace X = 0 := hX
    show Matrix.trace ((g : Matrix (Fin 2) (Fin 2) ℂ) * (X * ((g⁻¹ : SL(2, ℂ)) : Matrix _ _ ℂ))) = 0
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.mul_one, hX']
  map_one' := by
    ext X : 2
    simp
  map_mul' g h := by
    ext X : 2
    simp [Matrix.mul_assoc]

/-- `Ad(g) X = g X g⁻¹` as matrices. -/
lemma sl2Ad_apply (g : SL(2, ℂ)) (X : Sl2) :
    ((sl2Ad g X : Sl2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * ((X : Matrix (Fin 2) (Fin 2) ℂ) *
        ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) := rfl

/-- A trace-free matrix fixed by `Ad u` and `Ad l` is zero. -/
lemma eq_zero_of_fixed (X : Sl2) (hu : sl2Ad sl2U X = X) (hl : sl2Ad sl2L X = X) : X = 0 := by
  obtain ⟨M, hM⟩ := X
  have hM' : M 0 0 + M 1 1 = 0 := by
    have : Matrix.trace M = 0 := hM
    rwa [Matrix.trace_fin_two] at this
  have hu' := congrArg Subtype.val hu
  have hl' := congrArg Subtype.val hl
  rw [sl2Ad_apply, SpecialLinearGroup.coe_inv] at hu' hl'
  change !![(1 : ℂ), 1; 0, 1] * (M * adjugate !![(1 : ℂ), 1; 0, 1]) = M at hu'
  change !![(1 : ℂ), 0; 1, 1] * (M * adjugate !![(1 : ℂ), 0; 1, 1]) = M at hl'
  rw [adjugate_fin_two_of] at hu' hl'
  have e00 := congrFun (congrFun hu' 0) 0
  have e01 := congrFun (congrFun hu' 0) 1
  have f00 := congrFun (congrFun hl' 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 f00
  have h10 : M 1 0 = 0 := by linear_combination e00
  have h01 : M 0 1 = 0 := by linear_combination f00
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j
  · show M 0 0 = 0
    linear_combination (1 / 2 : ℂ) * hM' - (1 / 2 : ℂ) * e01 - (1 / 2 : ℂ) * h10
  · exact h01
  · exact h10
  · show M 1 1 = 0
    linear_combination (1 / 2 : ℂ) * hM' + (1 / 2 : ℂ) * e01 + (1 / 2 : ℂ) * h10

lemma sl2Ad_invariants : sl2Ad.invariants = ⊥ :=
  eq_bot_iff.2 fun X hX => (Submodule.mem_bot ℂ).2
    (eq_zero_of_fixed X ((Representation.mem_invariants _ X).1 hX sl2U)
      ((Representation.mem_invariants _ X).1 hX sl2L))

/-- Test (`G = SL(2, ℂ)`): the trivial representation, with abelian image, is not in
`Hom(π, G)⁻`. Catches (1.4) inverted to a maximal centralizer (`dim z(φ) = dim 𝔤`).
Catalogue: qt-def-smooth-locus-of-the-representation-variety. -/
theorem one_not_mem_minimalCentralizerLocus_sl2 :
    (1 : FreeGroup (Fin 2) →* SL(2, ℂ)) ∉ CharacterVariety.minimalCentralizerLocus sl2Ad := by
  intro h
  have htop : Representation.invariants (sl2Ad.comp (1 : FreeGroup (Fin 2) →* SL(2, ℂ))) = ⊤ :=
    eq_top_iff.2 fun X _ γ => by simp
  have hne : Module.finrank ℂ Sl2 ≠ 0 := fun h0 => by
    have hb := Submodule.finrank_eq_zero.1 h0
    have hm : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ) :=
      LinearMap.mem_ker.2 (by simp [trace_fin_two])
    rw [hb, Submodule.mem_bot] at hm
    have := congrFun (congrFun hm 0) 0
    simp at this
  have h' : Module.finrank ℂ (Representation.invariants
      (sl2Ad.comp (1 : FreeGroup (Fin 2) →* SL(2, ℂ)))) = Module.finrank ℂ sl2Ad.invariants := h
  rw [htop, sl2Ad_invariants, finrank_top, finrank_bot] at h'
  exact hne h'

/-- Test (`G = SL(2, ℂ)`): the free group on `a, b` sent to `u, l` (nonabelian image) lies in
`Hom(π, G)⁻`. Catches (1.4) inverted to a maximal centralizer (`dim z(φ) = dim 𝔤`).
Catalogue: qt-def-smooth-locus-of-the-representation-variety. -/
theorem lift_mem_minimalCentralizerLocus_sl2 :
    FreeGroup.lift ![sl2U, sl2L] ∈ CharacterVariety.minimalCentralizerLocus sl2Ad := by
  have h1 : Representation.invariants (sl2Ad.comp (FreeGroup.lift ![sl2U, sl2L])) = ⊥ :=
    eq_bot_iff.2 fun X hX => (Submodule.mem_bot ℂ).2
      (eq_zero_of_fixed X (by simpa using (Representation.mem_invariants _ X).1 hX (.of 0))
        (by simpa using (Representation.mem_invariants _ X).1 hX (.of 1)))
  show Module.finrank ℂ _ = Module.finrank ℂ _
  rw [h1, sl2Ad_invariants]

end MinimalCentralizer

section Simple

/-- Degenerate case (dimension zero): the point of a field is simple. Catches a strict inequality
or an off-by-one between `dim R/q` and the tangent dimension. Catalogue: qt-def-simple-point. -/
theorem isSimple_of_isField {R : Type*} [CommRing R] (hR : IsField R) (x : MaximalSpectrum R) :
    x.IsSimple := by
  have : IsDomain R := hR.isDomain
  have hx : x.asIdeal = ⊥ :=
    ((Ring.isField_iff_maximal_bot.1 hR).eq_of_le x.isMaximal.ne_top bot_le).symm
  refine ⟨⊥, by rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl, bot_le,
    fun q hq _ => by rwa [IsDomain.minimalPrimes_eq_singleton_bot] at hq, ?_⟩
  have : Subsingleton x.asIdeal.Cotangent :=
    (Ideal.cotangent_subsingleton_iff _).2 (by rw [IsIdempotentElem, hx, Ideal.mul_bot])
  rw [Module.finrank_zero_of_subsingleton, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R),
    ringKrullDim_eq_zero_of_isField hR, Nat.cast_zero]

/-- Non-instance: the closed point of the fat point `Spec k[ε]` is not simple (one component, of
dimension `0`, but a one-dimensional tangent space). Catches the dimension condition dropped
(unique component only). Catalogue: qt-def-simple-point. -/
theorem not_isSimple_dualNumber (k : Type) [Field k] :
    ¬ (⟨IsLocalRing.maximalIdeal k[ε], IsLocalRing.maximalIdeal.isMaximal _⟩ :
      MaximalSpectrum k[ε]).IsSimple := by
  rintro ⟨q, -, -, -, hdim⟩
  have hsq : ∀ x ∈ IsLocalRing.maximalIdeal k[ε], x * x = 0 := fun x hx => by
    have h0 : x.fst = 0 := by
      by_contra h
      exact hx ((TrivSqZeroExt.isUnit_iff_isUnit_fst).2 (isUnit_iff_ne_zero.2 h))
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [h0]
  have : Ring.KrullDimLE 0 k[ε] := Ring.KrullDimLE.mk₀ fun I hI => by
    have hle : IsLocalRing.maximalIdeal k[ε] ≤ I := fun x hx =>
      hI.mem_of_pow_mem 2 (by rw [pow_two, hsq x hx]; exact I.zero_mem)
    rw [le_antisymm (IsLocalRing.le_maximalIdeal hI.ne_top) hle]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have hle : ringKrullDim (k[ε] ⧸ q) ≤ 0 :=
    (ringKrullDim_quotient_le q).trans (Ring.krullDimLE_iff.1 inferInstance)
  have : Module.Finite k k[ε] := inferInstanceAs (Module.Finite k (k × k))
  have : IsNoetherianRing k[ε] := isNoetherian_of_tower k inferInstance
  have hnf : ¬ IsField k[ε] := fun h => by
    obtain ⟨y, hy⟩ := h.mul_inv_cancel (a := DualNumber.eps) fun h0 => by
      simpa using congrArg TrivSqZeroExt.snd h0
    simpa using congrArg TrivSqZeroExt.fst hy
  have hne : Module.finrank (IsLocalRing.ResidueField k[ε]) (IsLocalRing.CotangentSpace k[ε]) ≠ 0 :=
    fun h => hnf (IsLocalRing.finrank_cotangentSpace_eq_zero_iff.1 h)
  rw [hdim] at hle
  have h0 : Module.finrank (k[ε] ⧸ IsLocalRing.maximalIdeal k[ε])
      (IsLocalRing.maximalIdeal k[ε]).Cotangent = 0 := Nat.le_zero.1 (by exact_mod_cast hle)
  exact hne h0

end Simple

section SmoothRep

open GeneralLinearGroup

variable {n k : Type} [Fintype n] [DecidableEq n] [Field k]

/-- The regular functions on a one-point `Hom(Γ, G)` form a field. -/
lemma isField_repCoordinateRing {Γ : Type} [Group Γ] {G : Subgroup (GL n k)}
    (h : ∀ (ρ : Γ →* G) γ, ρ γ = 1) : IsField (repCoordinateRing Γ G) := by
  have hle : repCoordinateRing Γ G ≤ ⊥ := Algebra.adjoin_le (by
    rintro _ ⟨x, rfl⟩
    exact Algebra.mem_bot.2 ⟨(1 : Matrix n n k) x.2.1 x.2.2, funext fun ρ => by
      simp [repCoord, h ρ x.1]⟩)
  refine ⟨⟨0, 1, fun h0 => ?_⟩, mul_comm, fun {a} ha => ?_⟩
  · have := congrFun (congrArg Subtype.val h0) 1
    simp at this
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hle a.2)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact ha (Subtype.ext (by simpa using hc.symm))
    refine ⟨algebraMap k _ c⁻¹, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, ← hc, Subalgebra.coe_algebraMap, ← map_mul, mul_inv_cancel₀ hc0,
      map_one, Subalgebra.coe_one]

/-- Degenerate case: every representation of the trivial group is smooth (`Hom = pt`). Catches
the condition inverted, or a maximal ideal that is not that of `ρ`'s point.
Catalogue: qt-def-smooth-representation. -/
theorem isSmoothRep_punit {G : Subgroup (GL n k)} (ρ : Unit →* G) : IsSmoothRep ρ :=
  isSimple_of_isField (isField_repCoordinateRing fun ρ γ => by
    rw [Subsingleton.elim γ 1, map_one]) _

/-- Degenerate case: every representation into the trivial group is smooth. Catches the condition
inverted. Catalogue: qt-def-smooth-representation. -/
theorem isSmoothRep_bot {Γ : Type} [Group Γ] (ρ : Γ →* (⊥ : Subgroup (GL n k))) : IsSmoothRep ρ :=
  isSimple_of_isField (isField_repCoordinateRing fun ρ γ =>
    Subtype.ext (Subgroup.mem_bot.1 (ρ γ).2)) _

end SmoothRep

section SmoothRepCharTwo

open GeneralLinearGroup MvPolynomial

/-- `ℤ/2`, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- Every element of `ℤ/2` squares to `1`. -/
lemma c2_mul_self (γ : C2) : γ * γ = 1 := by
  revert γ
  decide

/-- The homomorphism `ℤ/2 → M` sending the generator to an involution `u`. -/
def c2Hom {M : Type*} [Monoid M] (u : M) (hu : u * u = 1) : C2 →* M where
  toFun γ := if Multiplicative.toAdd γ = 0 then 1 else u
  map_one' := by simp
  map_mul' a b := by
    have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h (Multiplicative.toAdd a) with ha | ha <;>
      rcases h (Multiplicative.toAdd b) with hb | hb <;>
      simp [ha, hb, hu, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- In characteristic `2`, `Hom(ℤ/2, GL₁(k))` is a point: `x² = 1` gives `(x - 1)² = 0`. -/
lemma c2_rep_trivial {k : Type} [Field k] [CharP k 2]
    (ρ : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) (γ : C2) : ρ γ = 1 := by
  have h : ρ γ * ρ γ = 1 := by rw [← map_mul, c2_mul_self, map_one]
  have hx := congrFun (congrFun (congrArg (fun g : (⊤ : Subgroup (GL (Fin 1) k)) =>
    ((g : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k)) h) 0) 0
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one,
    OneMemClass.coe_one, Units.val_one, Matrix.one_apply_eq] at hx
  have h1 : ((ρ γ : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0 = 1 := by
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    have : (((ρ γ : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0 - 1) ^ 2 = 0 := by
      linear_combination hx - (((ρ γ : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0 - 1) * h2
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  fin_cases i; fin_cases j
  simpa using h1

/-- `1 + ε ∈ GL₁(k[ε])`; it squares to `1 + 2ε = 1` in characteristic `2`. -/
def onePlusEps (k : Type) [Field k] [CharP k 2] : GL (Fin 1) k[ε] :=
  have h : (Matrix.of fun _ _ => 1 + DualNumber.eps : Matrix (Fin 1) (Fin 1) k[ε]) *
      Matrix.of (fun _ _ => 1 + DualNumber.eps) = 1 := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, CharTwo.add_self_eq_zero]
  ⟨_, _, h, h⟩

/-- The polynomials vanishing on `GL₁(k)`, `k` infinite, are zero. -/
lemma eq_zero_of_mem_vanishingIdeal_gl1 {k : Type} [Field k] [Infinite k]
    {q : MvPolynomial (Fin 1 × Fin 1) k}
    (hq : q ∈ vanishingIdeal k {x : Fin 1 × Fin 1 → k | ∃ g ∈ (⊤ : Subgroup (GL (Fin 1) k)),
      x = fun ij => (g : Matrix (Fin 1) (Fin 1) k) ij.1 ij.2}) :
    q = 0 := by
  have hX : q * X (0, 0) = 0 := MvPolynomial.funext fun x => by
    rw [map_mul, eval_X, map_zero]
    by_cases hx : x (0, 0) = 0
    · rw [hx, mul_zero]
    · have hmem : x ∈ {x : Fin 1 × Fin 1 → k | ∃ g ∈ (⊤ : Subgroup (GL (Fin 1) k)),
          x = fun ij => (g : Matrix (Fin 1) (Fin 1) k) ij.1 ij.2} :=
        ⟨Units.map (scalar (Fin 1) : k →+* Matrix (Fin 1) (Fin 1) k).toMonoidHom (Units.mk0 _ hx),
          Subgroup.mem_top _, funext fun ij => by
            obtain ⟨i, j⟩ := ij
            fin_cases i; fin_cases j
            simp⟩
      have h0 := mem_vanishingIdeal_iff.1 hq x hmem
      rw [show eval x q = 0 from h0, zero_mul]
  exact (mul_eq_zero.1 hX).resolve_right (X_ne_zero _)

/-- The `k[ε]`-point `ℤ/2 → GL₁(k[ε])`, generator `↦ 1 + ε`, of `Spec R(ℤ/2, GL₁)`. -/
def c2EpsRep (k : Type) [Field k] [CharP k 2] [Infinite k] :
    C2 →* points (⊤ : Subgroup (GL (Fin 1) k)) k[ε] :=
  c2Hom ⟨onePlusEps k, fun q hq => by rw [eq_zero_of_mem_vanishingIdeal_gl1 hq, map_zero]⟩
    (Subtype.ext (Units.ext (Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [onePlusEps, Matrix.mul_apply]
      · simp [onePlusEps, Matrix.mul_apply, CharTwo.add_self_eq_zero])))

/-- `R(Γ, G) → A` on a generator: `x^γ_ij ↦ ρ(γ)ᵢⱼ`. -/
lemma lift_mk_X_c2 {k : Type} [Field k] [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A]
    (ρ : C2 →* points (⊤ : Subgroup (GL (Fin 1) k)) A) (x : C2 × Fin 1 × Fin 1) :
    RepresentationAlgebra.lift ρ (Ideal.Quotient.mk _ (X x)) =
      ((ρ x.1 : GL (Fin 1) A) : Matrix (Fin 1) (Fin 1) A) x.2.1 x.2.2 :=
  aeval_X _ _

/-- The `k[ε]`-point `c2EpsRep` lies over the `k`-point of the trivial representation. -/
lemma fst_lift_c2EpsRep {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] :
    (TrivSqZeroExt.fstHom k k k).comp (RepresentationAlgebra.lift (c2EpsRep k)) =
      repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_)
  fin_cases i; fin_cases j
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, lift_mk_X_c2, repPoint]
  simp only [c2EpsRep, c2Hom, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> simp [onePlusEps, toPoints]

/-- Test (`k` algebraically closed of characteristic `2`, `Γ = ℤ/2`, `G = GL₁(k)`): the unique
representation is smooth but not scheme smooth. `Hom(Γ, G)` is the single point `x = 1`, so
`k[Hom(Γ, G)] = k` and the point is simple; but `R(Γ, G) = k[x]/(x² - 1) = k[x]/(x - 1)²` is
non-reduced there (`x - 1 ≠ 0` in the local ring, detected by the `k[ε]`-point `x ↦ 1 + ε`), so
its local ring is not regular. Catches `IsSmoothRep` conflated with `IsSchemeSmoothRep` (a simple
point of `Spec R(Γ, G)` instead of the reduced variety). Catalogue: qt-def-smooth-representation. -/
theorem isSmoothRep_and_not_isSchemeSmoothRep_c2 (k : Type) [Field k] [IsAlgClosed k]
    [CharP k 2] :
    IsSmoothRep (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) ∧
      ¬ IsSchemeSmoothRep (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) := by
  refine ⟨isSimple_of_isField (isField_repCoordinateRing fun ρ γ => c2_rep_trivial ρ γ) _, ?_⟩
  let U := RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 1) k))) (Γ := C2)
  have h2R : (2 : RepresentationAlgebra C2 (⊤ : Subgroup (GL (Fin 1) k))) = 0 := by
    have h := congrArg (algebraMap k (RepresentationAlgebra C2 (⊤ : Subgroup (GL (Fin 1) k))))
      (CharTwo.two_eq_zero (R := k))
    rwa [map_ofNat, map_zero] at h
  have hgen : ∀ γ : C2, (U γ 0 0 - 1) ^ 2 = 0 := fun γ => by
    have hsq := congrFun (congrFun (RepresentationAlgebra.universalMatrix_mul
      (G := (⊤ : Subgroup (GL (Fin 1) k))) γ γ) 0) 0
    rw [c2_mul_self, RepresentationAlgebra.universalMatrix_one, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.one_apply_eq] at hsq
    linear_combination -hsq - (U γ 0 0 - 1) * h2R
  have hpt : ∀ γ : C2, repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) (U γ 0 0) = 1 :=
    fun γ => by
      simp [U, repPoint, RepresentationAlgebra.lift, RepresentationAlgebra.universalMatrix,
        toPoints]
  have hnil : ∀ r, r - algebraMap k _ (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) r) ∈
      nilradical (RepresentationAlgebra C2 (⊤ : Subgroup (GL (Fin 1) k))) := fun r => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk (repRelations C2 (⊤ : Subgroup (GL (Fin 1) k))) (C c) =
          algebraMap k _ c := rfl
      rw [this, AlgHom.commutes]
      simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add]
      convert add_mem hp hq using 1
      ring
    | mul_X p i hp =>
      obtain ⟨γ, a, b⟩ := i
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      have hx : Ideal.Quotient.mk (repRelations C2 (⊤ : Subgroup (GL (Fin 1) k))) (X (γ, 0, 0)) =
          U γ 0 0 := rfl
      rw [map_mul, hx, map_mul, hpt, mul_one]
      have : Ideal.Quotient.mk _ p * U γ 0 0 - algebraMap k _
          (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) (Ideal.Quotient.mk _ p)) =
        (Ideal.Quotient.mk _ p - algebraMap k _
          (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) (Ideal.Quotient.mk _ p))) *
            U γ 0 0 + algebraMap k _
          (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))) (Ideal.Quotient.mk _ p)) *
            (U γ 0 0 - 1) := by ring
      rw [this]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ⟨2, hgen γ⟩)
  have hm : RingHom.ker (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k)))) ≤
      nilradical _ := fun r hr => by
    simpa [RingHom.mem_ker.1 hr] using hnil r
  intro h
  unfold IsSchemeSmoothRep at h
  have := RingHom.ker_isPrime (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))))
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime
      (RingHom.ker (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k)))))) ≤ nilradical _ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_le_iff_le_comap.2 fun r hr => Ideal.mem_comap.2
      (mem_nilradical.2 ((mem_nilradical.1 (hm hr)).map (algebraMap _ _)))
  have : Ring.KrullDimLE 0 (Localization.AtPrime
      (RingHom.ker (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k)))))) :=
    Ring.KrullDimLE.mk₀ fun I hI => by
      rw [le_antisymm (IsLocalRing.le_maximalIdeal hI.ne_top) (hmax.trans (nilradical_le_prime I))]
      exact IsLocalRing.maximalIdeal.isMaximal _
  have hle := Ring.krullDimLE_iff.1 this
  rw [← h.spanFinrank_maximalIdeal] at hle
  have hbot := (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).1
    (Nat.le_zero.1 (by exact_mod_cast hle))
  have hy : algebraMap _ (Localization.AtPrime
      (RingHom.ker (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))))))
      (U (Multiplicative.ofAdd 1) 0 0 - 1) = 0 := by
    have : algebraMap _ (Localization.AtPrime
        (RingHom.ker (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))))))
        (U (Multiplicative.ofAdd 1) 0 0 - 1) ∈ IsLocalRing.maximalIdeal _ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 (by rw [map_sub, hpt, map_one, sub_self]))
    rwa [hbot, Ideal.mem_bot] at this
  obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff
    (RingHom.ker (repPoint (1 : C2 →* (⊤ : Subgroup (GL (Fin 1) k))))).primeCompl _ _).1 hy
  have hfs : IsUnit (RepresentationAlgebra.lift (c2EpsRep k) s) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    have := congrArg (fun f => f s) fst_lift_c2EpsRep
    simp only [AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply] at this
    rw [this]
    exact fun h0 => Ideal.mem_primeCompl_iff.1 hs (RingHom.mem_ker.2 h0)
  have hfy : RepresentationAlgebra.lift (c2EpsRep k) (U (Multiplicative.ofAdd 1) 0 0 - 1) =
      DualNumber.eps := by
    simp only [map_sub, map_one, U, RepresentationAlgebra.universalMatrix, Matrix.of_apply,
      lift_mk_X_c2, c2EpsRep, c2Hom, MonoidHom.coe_mk, OneHom.coe_mk]
    simp [onePlusEps, show (1 : ZMod 2) ≠ 0 by decide]
  have := congrArg (RepresentationAlgebra.lift (c2EpsRep k)) hsy
  rw [map_mul, map_zero, hfy] at this
  simpa using congrArg TrivSqZeroExt.snd (hfs.mul_right_eq_zero.1 this)

end SmoothRepCharTwo

section NonParabolic

open GeneralLinearGroup

variable {n k Γ : Type} [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Group Γ]

/-- `Hom(Γ, G)⁻⁻ ⊆ Hom(Γ, G)⁻`. Catches the `Hom(Γ, G)⁻` clause dropped.
Catalogue: qt-def-hom-g-excluding-parabolic-valued-representations. -/
theorem nonParabolicLocus_subset (G : Subgroup (GL n k)) :
    nonParabolicLocus Γ G ⊆ CharacterVariety.minimalCentralizerLocus (adRepresentation G) :=
  fun _ h => h.1

/-- Degenerate case: for commutative `G`, `[G, G] = 1` has no proper parabolic, so
`Hom(Γ, G)⁻⁻ = Hom(Γ, G)⁻`. Catches ⸢parabolic⸣ not required proper (then `P = [G, G]` excludes
every representation). Catalogue: qt-def-hom-g-excluding-parabolic-valued-representations. -/
theorem nonParabolicLocus_of_comm (G : Subgroup (GL n k)) (hG : ∀ a b : G, a * b = b * a) :
    nonParabolicLocus Γ G = CharacterVariety.minimalCentralizerLocus (adRepresentation G) := by
  have hbot : ⁅G, G⁆ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.2 fun x hx y hy =>
    congrArg Subtype.val (hG ⟨y, hy⟩ ⟨x, hx⟩)
  have htop : ∀ c : Cocharacter ⁅G, G⁆, c.parabolic = ⊤ := fun c => eq_top_iff.2 fun p _ => by
    have : p = 1 := Subtype.ext (Subgroup.mem_bot.1 (hbot ▸ p.2))
    rw [this]
    exact one_mem _
  ext φ
  exact ⟨fun h => h.1, fun h => ⟨h, fun c _ => htop c⟩⟩

end NonParabolic

section Borel

open GeneralLinearGroup
open scoped commutatorElement

local notation "G₂" => (⊤ : Subgroup (GL (Fin 2) ℂ))

/-- `diag(2, 1/2) ∈ GL(2, ℂ)`. -/
def glA : GL (Fin 2) ℂ :=
  ⟨!![2, 0; 0, 1 / 2], !![1 / 2, 0; 0, 2], by rw [Matrix.one_fin_two]; norm_num,
    by rw [Matrix.one_fin_two]; norm_num⟩

/-- `[[1, 1], [0, 1]] ∈ GL(2, ℂ)`. -/
def glB : GL (Fin 2) ℂ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.one_fin_two]; norm_num,
    by rw [Matrix.one_fin_two]; norm_num⟩

/-- `diag(2, 1) ∈ GL(2, ℂ)`. -/
def glD : GL (Fin 2) ℂ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1], by rw [Matrix.one_fin_two]; norm_num,
    by rw [Matrix.one_fin_two]; norm_num⟩

/-- `[[0, 1], [1, 0]] ∈ GL(2, ℂ)`. -/
def glW : GL (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by rw [Matrix.one_fin_two]; norm_num,
    by rw [Matrix.one_fin_two]; norm_num⟩

/-- `[[1, 0], [1, 1]] ∈ GL(2, ℂ)`. -/
def glL : GL (Fin 2) ℂ :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by rw [Matrix.one_fin_two]; norm_num,
    by rw [Matrix.one_fin_two]; norm_num⟩

/-- `diag(t, 1) ∈ GL(2, ℂ)`. -/
def glT (t : ℂˣ) : GL (Fin 2) ℂ :=
  ⟨!![(t : ℂ), 0; 0, 1], !![((t⁻¹ : ℂˣ) : ℂ), 0; 0, 1], by rw [Matrix.one_fin_two]; norm_num,
    by rw [Matrix.one_fin_two]; norm_num⟩

lemma glA_eq : glA = ⁅glD, glW⁆ := by
  refine Units.ext ?_
  simp [commutatorElement_def, glA, glD, glW]

lemma glB_eq : glB = ⁅glD, glB⁆ := by
  refine Units.ext ?_
  simp [commutatorElement_def, glB, glD]
  norm_num

lemma diagonalPow_eq (t : ℂˣ) : diagonalPow ![1, -1] t = ⁅glT t, glW⁆ := by
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commutatorElement_def, glT, glW, diagonal]

/-- The cocharacter `t ↦ diag(t, t⁻¹)` of `[GL₂, GL₂]`; `P_λ` is the upper triangular
subgroup of `SL(2, ℂ)`. -/
def borelCochar : Cocharacter ⁅G₂, G₂⁆ where
  conj := 1
  weight := ![1, -1]
  mem t := by
    rw [one_mul, inv_one, mul_one, diagonalPow_eq]
    exact Subgroup.commutator_mem_commutator trivial trivial

lemma mem_borelCochar_parabolic {x : (⁅G₂, G₂⁆ : Subgroup (GL (Fin 2) ℂ))} :
    x ∈ borelCochar.parabolic ↔ ((x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  rw [Cocharacter.mem_parabolic]
  simp only [borelCochar, inv_one, one_mul, mul_one]
  refine ⟨fun h => h (by simp), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact h

/-- `F₂ → GL(2, ℂ)`, `a ↦ diag(2, 1/2)`, `b ↦ [[1, 1], [0, 1]]`, a representation with
upper triangular image. -/
def borelRep : FreeGroup (Fin 2) →* (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
  FreeGroup.lift ![⟨glA, trivial⟩, ⟨glB, trivial⟩]

/-- `Ad(g) X = g X g⁻¹` as matrices. -/
lemma adRepresentation_apply {G : Subgroup (GL (Fin 2) ℂ)} (g : G) (X : lieAlgebra G) :
    ((adRepresentation G g X : lieAlgebra G) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * ((X : Matrix (Fin 2) (Fin 2) ℂ) *
        (((g : GL (Fin 2) ℂ)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := rfl

/-- A matrix fixed by `Ad(diag(2, 1/2))` and `Ad([[1, 1], [0, 1]])` is scalar. -/
lemma eq_smul_one_of_fixed (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : (glA : Matrix (Fin 2) (Fin 2) ℂ) * (M * ((glA⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ)) = M)
    (hB : (glB : Matrix (Fin 2) (Fin 2) ℂ) * (M * ((glB⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ)) = M) :
    M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have a01 := congrFun (congrFun hA 0) 1
  have a10 := congrFun (congrFun hA 1) 0
  have b01 := congrFun (congrFun hB 0) 1
  simp [glA, glB, Matrix.mul_apply, Fin.sum_univ_two] at a01 a10 b01
  have h01 : M 0 1 = 0 := by linear_combination (1 / 3 : ℂ) * a01
  have h10 : M 1 0 = 0 := by linear_combination (-4 / 3 : ℂ) * a10
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10]
  linear_combination b01 + h10

/-- Test (`G = GL(2, ℂ)`, `[G, G] = SL(2, ℂ)`): the free group on `a, b` sent to `diag(2, 1/2)`
and `[[1, 1], [0, 1]]` lies in `Hom(π, G)⁻` (its centralizer in `gl(2)` is the scalars, the Lie
algebra of the centre) but not in `Hom(π, G)⁻⁻`: its image lies in the proper parabolic `P_λ` of
upper triangular matrices of `SL(2, ℂ)`, `λ(t) = diag(t, t⁻¹)`. Catches the parabolic clause
dropped (`Hom⁻⁻ = Hom⁻`).
Catalogue: qt-def-hom-g-excluding-parabolic-valued-representations. -/
theorem borelRep_mem_minimalCentralizerLocus_not_mem_nonParabolicLocus :
    borelRep ∈ CharacterVariety.minimalCentralizerLocus
        (adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))) ∧
      borelRep ∉ nonParabolicLocus (FreeGroup (Fin 2)) (⊤ : Subgroup (GL (Fin 2) ℂ)) := by
  refine ⟨?_, fun h => ?_⟩
  · have hinv : Representation.invariants
        ((adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))).comp borelRep) =
          (adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))).invariants := by
      refine le_antisymm (fun X hX g => ?_) fun X hX γ => hX (borelRep γ)
      have hA := congrArg Subtype.val ((Representation.mem_invariants _ X).1 hX (.of 0))
      have hB := congrArg Subtype.val ((Representation.mem_invariants _ X).1 hX (.of 1))
      simp only [MonoidHom.coe_comp, Function.comp_apply, borelRep, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val_one, adRepresentation_apply] at hA hB
      have hX' := eq_smul_one_of_fixed _ hA hB
      refine Subtype.ext ?_
      rw [adRepresentation_apply, hX', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    show Module.finrank ℂ _ = Module.finrank ℂ _
    rw [hinv]
  · let ψ : FreeGroup (Fin 2) →* borelCochar.parabolic :=
      FreeGroup.lift ![⟨⟨glA, glA_eq ▸ Subgroup.commutator_mem_commutator trivial trivial⟩,
          mem_borelCochar_parabolic.2 (by simp [glA])⟩,
        ⟨⟨glB, glB_eq ▸ Subgroup.commutator_mem_commutator trivial trivial⟩,
          mem_borelCochar_parabolic.2 (by simp [glB])⟩]
    have hψ : (⊤ : Subgroup (GL (Fin 2) ℂ)).subtype.comp borelRep =
        (⁅G₂, G₂⁆.subtype.comp borelCochar.parabolic.subtype).comp ψ :=
      FreeGroup.ext_hom _ _ fun a => by
        fin_cases a <;> rfl
    have htop := h.2 borelCochar fun γ => ⟨ψ γ, (ψ γ).2, 1, one_mem _, by
      rw [OneMemClass.coe_one, mul_one]
      exact DFunLike.congr_fun hψ γ⟩
    have hC : ⁅glL, glD⁆ ∈ ⁅G₂, G₂⁆ :=
      Subgroup.commutator_mem_commutator trivial trivial
    have hmem : (⟨_, hC⟩ : (⁅G₂, G₂⁆ : Subgroup (GL (Fin 2) ℂ))) ∈ borelCochar.parabolic :=
      htop ▸ Subgroup.mem_top _
    have := mem_borelCochar_parabolic.1 hmem
    norm_num [commutatorElement_def, glL, glD] at this

end Borel

section AdLocus

open GeneralLinearGroup

/-- `𝔤𝔩₂ ⊆ Lie(GL₂(ℂ))`: a polynomial vanishing on `GL₂(ℂ)` is zero. -/
lemma mem_lieAlgebra_gl2 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) := by
  rw [mem_lieAlgebra]
  intro p hp
  have : p = 0 := MvPolynomial.eq_of_eval_eq_on_gl fun g => by
    rw [hp g (Subgroup.mem_top g), map_zero]
  simp only [this, map_zero, zero_mul, Finset.sum_const_zero]

/-- Test (`G = GL(2, ℂ)`): the trivial representation, with abelian image, is not in
`Hom(Γ, G)⁻`: its `Ad`-invariants are all of `𝔤𝔩₂`, while `Ad(diag(2, 1))` moves
`E₁₀ = [[0, 0], [1, 0]]`, so `dim z(φ) = 4 > dim z(G)`. Catches `Ad` not tied to `G` (the trivial
action on `𝔤`, under which every representation satisfies (1.4)).
Catalogue: qt-def-smooth-locus-of-the-representation-variety. -/
theorem one_not_mem_adMinimalCentralizerLocus_gl2 :
    (1 : FreeGroup (Fin 2) →* (⊤ : Subgroup (GL (Fin 2) ℂ))) ∉
      adMinimalCentralizerLocus (FreeGroup (Fin 2)) (⊤ : Subgroup (GL (Fin 2) ℂ)) := by
  intro h
  have htop : Representation.invariants ((adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))).comp
      (1 : FreeGroup (Fin 2) →* (⊤ : Subgroup (GL (Fin 2) ℂ)))) = ⊤ :=
    eq_top_iff.2 fun X _ γ => by
      simp only [MonoidHom.comp_one, MonoidHom.one_apply, Module.End.one_apply]
  have hne : (adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))).invariants ≠ ⊤ := fun h' => by
    have hX := congrArg Subtype.val ((Representation.mem_invariants _
      ⟨!![0, 0; 1, 0], GoldmanSmoothSanity.mem_lieAlgebra_gl2 _⟩).1 (h' ▸ Submodule.mem_top)
        ⟨glD, trivial⟩)
    rw [GoldmanSmoothSanity.adRepresentation_apply] at hX
    have h10 := congrFun (congrFun hX 1) 0
    simp only [glD, one_div, Units.inv_mk, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      vecMul_cons, head_cons, zero_smul, tail_cons, empty_vecMul, add_zero, one_smul, empty_mul,
      Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one,
      cons_val_one, Pi.zero_apply, cons_val_zero, Fin.sum_univ_two, mul_zero, one_mul, zero_add,
      inv_eq_one, OfNat.ofNat_ne_one] at h10
  have h' : Module.finrank ℂ (Representation.invariants
      ((adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))).comp
        (1 : FreeGroup (Fin 2) →* (⊤ : Subgroup (GL (Fin 2) ℂ))))) =
      Module.finrank ℂ (adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))).invariants := h
  rw [htop, finrank_top] at h'
  exact hne (Submodule.eq_top_of_finrank_eq h'.symm)

/-- Test (`G = GL(2, ℂ)`): the free group on `a, b` sent to `diag(2, 1/2)` and
`[[1, 1], [0, 1]]` (nonabelian image) lies in `Hom(Γ, G)⁻`: a matrix fixed by both is scalar.
Catches (1.4) inverted to a maximal centralizer (`dim z(φ) = dim 𝔤`) or the centre forgotten.
Catalogue: qt-def-smooth-locus-of-the-representation-variety. -/
theorem borelRep_mem_adMinimalCentralizerLocus :
    FreeGroup.lift ![(⟨glA, trivial⟩ : (⊤ : Subgroup (GL (Fin 2) ℂ))), ⟨glB, trivial⟩] ∈
      adMinimalCentralizerLocus (FreeGroup (Fin 2)) (⊤ : Subgroup (GL (Fin 2) ℂ)) := by
  have hinv : Representation.invariants
      ((adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))).comp
        (FreeGroup.lift ![(⟨glA, trivial⟩ : (⊤ : Subgroup (GL (Fin 2) ℂ))), ⟨glB, trivial⟩])) =
        (adRepresentation (⊤ : Subgroup (GL (Fin 2) ℂ))).invariants := by
    refine le_antisymm (fun X hX g => ?_) fun X hX γ => hX _
    have hA := congrArg Subtype.val ((Representation.mem_invariants _ X).1 hX (.of 0))
    have hB := congrArg Subtype.val ((Representation.mem_invariants _ X).1 hX (.of 1))
    simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of,
      Matrix.cons_val_zero, Matrix.cons_val_one, GoldmanSmoothSanity.adRepresentation_apply]
      at hA hB
    have hX' := GoldmanSmoothSanity.eq_smul_one_of_fixed _ hA hB
    refine Subtype.ext ?_
    rw [GoldmanSmoothSanity.adRepresentation_apply, hX', Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  show Module.finrank ℂ _ = Module.finrank ℂ _
  rw [hinv]

end AdLocus

section BasedLoop

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- With the constant path at `x = b`, `γ_x` is the class of `α` run once around from `x`, in
`α`'s direction. Catches the loop run backwards (`γ_x⁻¹`).
Catalogue: qt-con-based-representative-x-of-a-loop-at-an-intersection-point. -/
theorem basedLoopAt_refl (α : ClosedCurve S) {s : Circle} {x : S} (hs : α s = x) :
    α.basedLoopAt hs (Path.refl x) = FundamentalGroup.Concat.mk (α.loopAt hs) := by
  simp only [ClosedCurve.basedLoopAt, FundamentalGroup.Concat.mk, Path.refl_symm]
  congr 2
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- Changing `c_x` by a loop `δ` at the basepoint conjugates `γ_x` by `[δ]`. Catches `c_x⁻¹`
traversed first (conjugation the other way), or `c_x` not cancelled at the end.
Catalogue: qt-con-based-representative-x-of-a-loop-at-an-intersection-point. -/
theorem basedLoopAt_trans (α : ClosedCurve S) {s : Circle} {x b : S} (hs : α s = x)
    (δ : Path b b) (c : Path b x) :
    α.basedLoopAt hs (δ.trans c) =
      FundamentalGroup.Concat.mk δ * α.basedLoopAt hs c * (FundamentalGroup.Concat.mk δ)⁻¹ := by
  simp only [ClosedCurve.basedLoopAt, FundamentalGroup.Concat.inv_mk,
    FundamentalGroup.Concat.mk_mul_mk]
  simp only [FundamentalGroup.Concat.mk, Path.trans_symm]
  congr 2
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

end BasedLoop

section Aliases

open scoped Manifold ContDiff

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Agreement with Goldman, *Invariant functions*, §3.12: for `G ⊆ GL(n, ℂ)` the invariant
function and invariant form described there are `f(A) = 2 Re tr A` and
`κ(X, Y) = 2 Re tr XY` (`Matrix.trace` of the complex matrices), realised by `realTraceFunction`
and `realTraceForm`; on a real matrix `B ∈ GL(n, ℝ) ⊂ GL(n, ℂ)` this is `2 tr B`, the trace of
`B ⊕ B` on `ℝ²ⁿ = ℂⁿ`.
Catalogue: qt-con-trace-invariant-function-and-trace-form-for-classical-linear. -/
theorem realTrace_agreement (A : GL n ℂ) (X Y : Matrix n n ℂ) :
    GeneralLinearGroup.realTraceFunction A = 2 * (Matrix.trace (A : Matrix n n ℂ)).re ∧
      Matrix.realTraceForm X Y = 2 * (Matrix.trace (X * Y)).re ∧
      ∀ B : GL n ℝ, GeneralLinearGroup.realTraceFunction
        (GeneralLinearGroup.map Complex.ofRealHom B) = 2 * Matrix.trace (B : Matrix n n ℝ) := by
  refine ⟨rfl, by simp [Matrix.realTraceForm], fun B => ?_⟩
  simp [GeneralLinearGroup.realTraceFunction, Matrix.trace, Complex.re_sum]

/-- Agreement with Goldman, *Invariant functions*, §3.16: on `SL(n, ℂ) ⊆ GL(n, ℂ)` the auxiliary
invariant function is `I(A) = 2 Im tr A`.
Catalogue: qt-def-imaginary-part-trace-invariant-function-i. -/
theorem imTraceFunction_agreement (A : SpecialLinearGroup n ℂ) :
    GeneralLinearGroup.imTraceFunction (SpecialLinearGroup.toGL A) =
      2 * (Matrix.trace (A : Matrix n n ℂ)).im := by
  unfold GeneralLinearGroup.imTraceFunction
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Agreement with Bullock–Frohman–Kania-Bartoszyńska, §3 (Fig. 2), and Goldman's `ε(p; α, β)`:
at a transverse crossing `x = α(s) = β(t)` (independent velocities), `sgn(x) = +1` iff the frame
`(α'(s), β'(t))` is positive for the orientation `o` of the surface (the sign of the chart at `x`
times `det(α'(s), β'(t))` is positive), and `sgn(x) = -1` iff it is negative.
Catalogue: qt-not-intersection-sign-convention. -/
theorem intersectionSign_agreement (o : HQFT.ManifoldOrientation (𝓡 2) S) (α β : ClosedCurve S)
    {s t : Circle} (h : α.velocityDet β s t ≠ 0) :
    (ClosedCurve.intersectionSign o α β s t = 1 ↔
        0 < ((o.sign (α s) : ℤ) : ℝ) * α.velocityDet β s t) ∧
      (ClosedCurve.intersectionSign o α β s t = -1 ↔
        ((o.sign (α s) : ℤ) : ℝ) * α.velocityDet β s t < 0) := by
  unfold ClosedCurve.intersectionSign
  rcases Int.units_eq_one_or (o.sign (α s)) with ho | ho <;>
    rcases h.lt_or_gt with hd | hd <;>
    simp [ho, hd, hd.le, not_lt.2 hd.le, sign_neg, sign_pos]

end Aliases

end GoldmanSmoothSanity
