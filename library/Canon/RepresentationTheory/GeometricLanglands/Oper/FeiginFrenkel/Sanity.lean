import Canon.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel
import Mathlib.LinearAlgebra.RootSystem.OfBilinear

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Polynomial
open scoped MonObj

namespace RootPairing

/-- The form `(x, y) ↦ x y` on `ℤ`. -/
abbrev mulFormZ : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ := LinearMap.mul ℤ ℤ

/-- The root system `A₁` on `M = ℤ`, roots `±1`, whose Weyl group is `{±1}`. -/
abbrev rootPairingA1 :
    RootPairing {x : ℤ | LinearMap.IsReflective mulFormZ x} ℤ ℤ (Module.Dual ℤ ℤ) :=
  ofBilinear mulFormZ
    ⟨fun x hx => by simpa only [LinearMap.mul_apply_apply, mul_one] using hx 1,
      fun y hy => by simpa only [LinearMap.mul_apply_apply, one_mul] using hy 1⟩
    ⟨fun x y => mul_comm x y⟩ (IsRegular.of_ne_zero two_ne_zero)

/-- The root `1` of `A₁`. -/
def rootOneA1 : {x : ℤ | LinearMap.IsReflective mulFormZ x} :=
  ⟨1, LinearMap.IsReflective.of_dvd_two mulFormZ
    (by simp only [LinearMap.mul_apply_apply, mul_one, isUnit_one, IsUnit.dvd])⟩

/-- The coordinate `x = id ∈ ℤ^*`, as a linear polynomial on `𝔥* = ℤ`. -/
abbrev coordA1 : SymmetricAlgebra ℤ (Module.Dual ℤ ℤ) := SymmetricAlgebra.ι ℤ _ LinearMap.id

/-- The simple reflection of `A₁` acts on `𝔥* = ℤ` as `-1`. -/
theorem weylGroupRootRep_rootOneA1 :
    rootPairingA1.weylGroupRootRep (weylGroup.ofIdx rootPairingA1 rootOneA1) 1 = -1 := by
  rw [weylGroupRootRep, Representation.ofDistribMulAction_apply_apply, weylGroup.ofIdx_smul,
    Equiv.reflection_smul, reflection_apply]
  change (1 : ℤ) - LinearMap.IsReflective.coroot mulFormZ rootOneA1.2 (rootOneA1 : ℤ) • (1 : ℤ) = -1
  rw [LinearMap.IsReflective.coroot_apply_self]
  norm_num

/-- Test (`A₁`): the linear coordinate `x` on `𝔥*` is not `W`-invariant (`s x = -x`).
Catalogue: rt-def-inv-algebra-w-invariant-polynomials-h-inv-inv. -/
theorem coordA1_notMem_invariantPolynomials :
    coordA1 ∉ rootPairingA1.invariantPolynomials := by
  rw [invariantPolynomials, Algebra.mem_iInf]
  intro h
  have h1 := h (weylGroup.ofIdx rootPairingA1 rootOneA1)
  rw [AlgHom.mem_equalizer, SymmetricAlgebra.lift_ι_apply, AlgHom.id_apply] at h1
  have h2 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℤ ℤ 1)) h1
  simp only [LinearMap.comp_apply, SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply,
    LinearMap.dualMap_apply', LinearMap.id_comp, LinearMap.id_apply,
    weylGroupRootRep_rootOneA1] at h2
  norm_num at h2

/-- Test (`A₁`): the quadratic polynomial `x²` on `𝔥*` is `W`-invariant.
Catalogue: rt-def-inv-algebra-w-invariant-polynomials-h-inv-inv. -/
theorem coordA1_sq_mem_invariantPolynomials :
    coordA1 ^ 2 ∈ rootPairingA1.invariantPolynomials := by
  rw [invariantPolynomials, Algebra.mem_iInf]
  intro w
  set f := rootPairingA1.weylGroupRootRep w
  set g := rootPairingA1.weylGroupRootRep w⁻¹
  have hf : f = f 1 • LinearMap.id := LinearMap.ext_ring (by
    simp only [zsmul_eq_mul, Module.End.mul_apply, LinearMap.id_coe, id_eq,
      Module.End.intCast_apply, mul_one, Int.cast_id])
  have hgf : g (f 1) = 1 := by
    change (rootPairingA1.weylGroupRootRep w⁻¹ * rootPairingA1.weylGroupRootRep w) 1 = 1
    rw [← map_mul, inv_mul_cancel, rootPairingA1.weylGroupRootRep.map_one, Module.End.one_apply]
  have hg : g (f 1) = f 1 * g 1 := by
    simpa only [Dual.apply_one_mul_eq, Int.zsmul_eq_mul, mul_one] using g.map_smul (f 1) 1
  have hsq : f 1 ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (hg ▸ hgf) with h | h <;> rw [h] <;> norm_num
  rw [AlgHom.mem_equalizer, map_pow, SymmetricAlgebra.lift_ι_apply, AlgHom.id_apply,
    LinearMap.comp_apply, LinearMap.dualMap_apply', LinearMap.id_comp, hf, map_smul,
    _root_.smul_pow, hsq, one_smul]

/-- Degenerate case: for the empty root pairing the Weyl group is trivial, and every polynomial on
`𝔥*` is invariant: `Inv(𝔥*) = Sym(M^*)`.
Catalogue: rt-def-inv-algebra-w-invariant-polynomials-h-inv-inv. -/
theorem invariantPolynomials_eq_top_of_isEmpty {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing Empty R M N) :
    P.invariantPolynomials = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [invariantPolynomials, Algebra.mem_iInf]
  rintro ⟨w, hw⟩
  rw [weylGroup, Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hw
  subst hw
  rw [AlgHom.mem_equalizer, show (⟨1, hw⟩ : P.weylGroup) = 1 from rfl, map_one,
    Module.End.one_eq_id, LinearMap.dualMap_id, LinearMap.comp_id, SymmetricAlgebra.lift_ι]

end RootPairing

namespace MulAction

/-- Characterisation: in `P ×^G Y`, `[p g, y] = [p, g y]` (and not `[p, g⁻¹ y]`).
Catalogue: rt-con-op-g-twist-op-g-aut-x-torsor. -/
theorem twist_mk_op_smul {G P Y : Type*} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G Y] (p : P)
    (g : G) (y : Y) :
    (Quotient.mk (twistSetoid G P Y) (MulOpposite.op g • p, y) : Twist G P Y) =
      Quotient.mk (twistSetoid G P Y) (p, g • y) :=
  Quotient.sound ⟨g, rfl, rfl⟩

/-- Degenerate case: twisting by the trivial torsor `P = G` returns `Y`, `y ↦ [1, y]` being a
bijection `Y ≃ G ×^G Y`.
Catalogue: rt-con-op-g-twist-op-g-aut-x-torsor. -/
theorem twist_self_bijective (G Y : Type*) [Group G] [MulAction G Y] :
    Function.Bijective
      (fun y : Y => (Quotient.mk (twistSetoid G G Y) ((1 : G), y) : Twist G G Y)) := by
  refine ⟨fun y y' h => ?_, fun q => ?_⟩
  · obtain ⟨g, h₁, h₂⟩ := Quotient.exact h
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] at h₁ h₂
    subst h₁
    rw [h₂, one_smul]
  · obtain ⟨⟨g, y⟩, rfl⟩ := Quotient.exists_rep (s := twistSetoid G G Y) q
    refine ⟨g • y, Quotient.sound ⟨g⁻¹, ?_, (inv_smul_smul g y).symm⟩⟩
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_inv_cancel]

/-- Non-instance: the twist is not the product `P × Y`: for `G = P = Y = ℤ/2` acting by
translation, `[1, 0] = [0, 1]` although `(1, 0) ≠ (0, 1)`.
Catalogue: rt-con-op-g-twist-op-g-aut-x-torsor. -/
theorem twist_mk_zmod_two :
    (Quotient.mk (twistSetoid (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) :
        Twist (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) =
      Quotient.mk _ (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) :=
  Quotient.sound ⟨Multiplicative.ofAdd 1, by decide, by decide⟩

end MulAction

namespace AlgebraicGeometry.Scheme

variable {S : Scheme} {Λ₁ Λ₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂] (j : Λ₁ ⟶ Λ₂) [IsMonHom j]

/-- The right regular action `x g = x * g` of a group object on itself. -/
abbrev rightRegularAct (M : Over S) [MonObj M] : RightActObj M M where
  act := μ
  act_one x := mul_one x
  act_mul x g h := (mul_assoc x g h).symm

attribute [local instance] rightRegularAct

omit [IsMonHom j] in
/-- Characterisation: for the trivial `PGL₂`-torsor, the map `incl : PGL₂ → F_G` of an oper bundle
is `x ↦ incl(1) · ι(x)`: it is determined by one point and the principal embedding `ι`.
Catalogue: rt-con-oper-g-bundle-general-adjoint-group. -/
theorem operBundle_incl_eq [IsTorsor Λ₁ Λ₁] (Q : OperBundle j Λ₁) {T : Over S} (x : T ⟶ Λ₁) :
    x ≫ Q.incl = lift ((1 : T ⟶ Λ₁) ≫ Q.incl) (x ≫ j) ≫ RightActObj.act := by
  rw [← Q.act_comp]
  congr 1
  exact (one_mul x).symm

/-- Degenerate case: the oper bundle of the trivial `PGL₂`-torsor is `G` itself, with `ι` as the
map from `PGL₂` (when `G` is a `G`-torsor).
Catalogue: rt-con-oper-g-bundle-general-adjoint-group. -/
theorem exists_operBundle_self [IsTorsor Λ₁ Λ₁] (h : IsTorsor Λ₂ Λ₂) :
    ∃ Q : OperBundle j Λ₁, Q.obj = Λ₂ ∧ HEq Q.incl j :=
  ⟨{ obj := Λ₂
     isTorsor := h
     incl := j
     act_comp := fun x b => by
       change (x * b) ≫ j = (x ≫ j) * (b ≫ j)
       rw [MonObj.mul_comp] }, rfl, HEq.rfl⟩

end AlgebraicGeometry.Scheme

namespace Submodule

/-- A filtration of `ℚ[X]` with `M_{<0} = ℚ·1` and `M_{≤0} = ℚ[X]`. -/
def shiftFil : ℤ → Submodule ℚ ℚ[X] := fun n => if n < 0 then span ℚ {(1 : ℚ[X])} else ⊤

/-- A filtration of `ℚ[X]` with `M_{<0} = 0` and `M_{≤0} = ℚ[X]`. -/
def posFil : ℤ → Submodule ℚ ℚ[X] := fun n => if n < 0 then (⊥ : Submodule ℚ ℚ[X]) else ⊤

/-- The filtration `M_{<0} = 0`, `M_{0} = ℚ`, `M_{≤n} = ℚ[X]` for `n > 0`. -/
def constFil : ℤ → Submodule ℚ ℚ[X] :=
  fun n => if n < 0 then (⊥ : Submodule ℚ ℚ[X]) else if n = 0 then span ℚ {(1 : ℚ[X])} else ⊤

/-- Characterisation: `A·M_{<0}` is an `A`-span, not a `k`-span: with `1 ∈ M_{<0}`, the class of
`X = X · 1` is zero in `(M/A·M_{<0})^0`.
Catalogue: rt-con-induced-morphism-inv-c-via-feigin-frenkel-isomorphism. -/
theorem truncation_shiftFil_X :
    (Submodule.Quotient.mk ⟨X, by simp only [shiftFil, lt_self_iff_false, ↓reduceIte, mem_top]⟩ :
      DegreeZeroTruncation ℚ[X] shiftFil) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  change (X : ℚ[X]) ∈ span ℚ[X] ((⨆ n < 0, shiftFil n : Submodule ℚ ℚ[X]) : Set ℚ[X])
  have h1 : (1 : ℚ[X]) ∈ ⨆ n < 0, shiftFil n :=
    le_iSup₂ (f := fun n _ => shiftFil n) (-1) (by norm_num)
      (by simp only [shiftFil, Int.reduceNeg, Int.neg_neg_iff_pos, zero_lt_one, ↓reduceIte,
        mem_span_singleton_self])
  simpa only [smul_eq_mul, mul_one] using (span ℚ[X] _).smul_mem X (subset_span h1)

/-- For `posFil`, `M_{<0} = ⨆_{n<0} M_{≤n} = 0`. -/
theorem iSup_posFil_neg : (⨆ n < 0, posFil n : Submodule ℚ ℚ[X]) = ⊥ :=
  iSup₂_eq_bot.2 fun n hn => by simp only [posFil, hn, ↓reduceIte]

/-- Degenerate case: when `M_{<0} = 0` nothing is killed; `[1] ≠ 0` in `(M/A·M_{<0})^0`.
Catalogue: rt-con-induced-morphism-inv-c-via-feigin-frenkel-isomorphism. -/
theorem truncation_posFil_one_ne_zero :
    (Submodule.Quotient.mk ⟨1, by simp only [posFil, lt_self_iff_false, ↓reduceIte, mem_top]⟩ :
      DegreeZeroTruncation ℚ[X] posFil) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  change (1 : ℚ[X]) ∉ span ℚ[X] ((⨆ n < 0, posFil n : Submodule ℚ ℚ[X]) : Set ℚ[X])
  simp only [iSup_posFil_neg, bot_coe, span_zero_singleton, mem_bot, one_ne_zero,
    not_false_eq_true]

/-- The filtered algebra map `X ↦ X + 1` of `ℚ[X]`. -/
abbrev shiftHom : ℚ[X] →ₐ[ℚ] ℚ[X] := aeval (X + 1)

theorem shiftHom_filtered (n : ℤ) : posFil n ≤ (posFil n).comap shiftHom.toLinearMap := by
  by_cases hn : n < 0 <;> simp only [posFil, hn, ↓reduceIte, comap_bot, bot_le, comap_top,
    le_refl]

/-- `[f] ↦ f(0)` on `(M/A·M_{<0})^0` for `posFil`, the stand-in for `π̄` of (134). -/
def evalZeroTrunc : DegreeZeroTruncation ℚ[X] posFil →ₗ[ℚ] ℚ :=
  (truncationKernel ℚ[X] posFil).liftQ ((leval (0 : ℚ)).restrictScalars ℚ ∘ₗ (posFil 0).subtype)
    fun x hx => by
      change (x : ℚ[X]) ∈ span ℚ[X] ((⨆ n < 0, posFil n : Submodule ℚ ℚ[X]) : Set ℚ[X]) at hx
      simp only [iSup_posFil_neg, bot_coe, span_zero_singleton, mem_bot] at hx
      simp only [LinearMap.restrictScalars_self, LinearMap.mem_ker, LinearMap.coe_comp,
        coe_subtype, Function.comp_apply, hx, leval_apply, eval_zero]

/-- Characterisation: `T(φ)[a] = [φ a]` is nonzero on `[1]` for the filtered map `X ↦ X + 1`.
Catalogue: rt-con-induced-morphism-inv-c-via-feigin-frenkel-isomorphism. -/
theorem truncationMap_one_ne_zero :
    DegreeZeroTruncation.map shiftHom posFil posFil shiftHom_filtered
      (Submodule.Quotient.mk
        ⟨1, by simp only [posFil, lt_self_iff_false, ↓reduceIte, mem_top]⟩) ≠ 0 := by
  rw [DegreeZeroTruncation.map, mapQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  change shiftHom 1 ∉ span ℚ[X] ((⨆ n < 0, posFil n : Submodule ℚ ℚ[X]) : Set ℚ[X])
  simp only [iSup_posFil_neg, bot_coe, span_zero_singleton, map_one, mem_bot, one_ne_zero,
    not_false_eq_true]

/-- Computation: (136) `π̄ ∘ T(φ)` sends `[X]` to `(X + 1)(0) = 1` for `φ : X ↦ X + 1`
and `π̄` evaluation at `0`.
Catalogue: rt-con-induced-morphism-inv-c-via-feigin-frenkel-isomorphism. -/
theorem feiginFrenkelMap_X :
    DegreeZeroTruncation.feiginFrenkelMap shiftHom posFil posFil shiftHom_filtered evalZeroTrunc
      (Submodule.Quotient.mk
        ⟨X, by simp only [posFil, lt_self_iff_false, ↓reduceIte, mem_top]⟩) = 1 := by
  simp only [DegreeZeroTruncation.feiginFrenkelMap, evalZeroTrunc, LinearMap.restrictScalars_self,
    DegreeZeroTruncation.map, LinearMap.coe_comp, Function.comp_apply, mapQ_apply, liftQ_apply,
    coe_subtype, LinearMap.coe_restrict_apply, AlgHom.toLinearMap_apply, aeval_X, leval_apply,
    eval_add, eval_X, eval_one, zero_add]

end Submodule

namespace Ideal

open Submodule

/-- The ideal `(X) ⊂ ℚ[X]`. -/
abbrev feiginFrenkelIdealX : Ideal ℚ[X] := Ideal.span {X}

theorem X_mem_idealX : (X : ℚ[X]) ∈ feiginFrenkelIdealX := Ideal.subset_span rfl

/-- Characterisation: `(I/I²)_{≤1}` contains the class of `X` when `X ∈ R_{≤1}`.
Catalogue: rt-con-isomorphism-0-0-cap-0-h. -/
theorem toCotangent_X_mem_cotangentFiltration_one :
    feiginFrenkelIdealX.toCotangent ⟨X, X_mem_idealX⟩ ∈
      feiginFrenkelIdealX.cotangentFiltration constFil 1 :=
  ⟨⟨X, X_mem_idealX⟩, by
    simp only [constFil, Int.reduceLT, ↓reduceIte, one_ne_zero, Submodule.comap_top, top_coe,
      Set.mem_univ], rfl⟩

/-- Non-instance: `(I/I²)_{≤0}` is the image of `I ∩ R_{≤0} = (X) ∩ ℚ = 0`, so it does not contain
the (nonzero) class of `X`: the filtration is induced level by level, with no shift.
Catalogue: rt-con-isomorphism-0-0-cap-0-h. -/
theorem toCotangent_X_notMem_cotangentFiltration_zero :
    feiginFrenkelIdealX.toCotangent ⟨X, X_mem_idealX⟩ ∉
      feiginFrenkelIdealX.cotangentFiltration constFil 0 := by
  rintro ⟨⟨y, hyI⟩, hy, hxy⟩
  have h0 : constFil 0 = Submodule.span ℚ {(1 : ℚ[X])} := by
    simp only [constFil, lt_self_iff_false, ↓reduceIte]
  have hy' : y ∈ Submodule.span ℚ {(1 : ℚ[X])} := by rw [← h0]; exact hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy'
  have hc : c = 0 := by
    have : (X : ℚ[X]) ∣ c • 1 := Ideal.mem_span_singleton.mp hyI
    rw [Polynomial.X_dvd_iff] at this
    simpa only [coeff_smul, coeff_one_zero, smul_eq_mul, mul_one] using this
  subst hc
  have h0 : feiginFrenkelIdealX.toCotangent ⟨X, X_mem_idealX⟩ = 0 := by
    rw [← hxy]
    change feiginFrenkelIdealX.toCotangent ⟨(0 : ℚ) • 1, hyI⟩ = 0
    rw [Ideal.toCotangent_eq_zero]
    simp only [zero_smul, zero_mem]
  rw [Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h0
  have := Polynomial.natDegree_le_of_dvd h0 X_ne_zero
  simp only [natDegree_pow, natDegree_X, mul_one, Nat.not_ofNat_le_one] at this

/-- Degenerate case: the zero ideal has `I/I² = 0`, so its filtration is `0` at every level.
Catalogue: rt-con-isomorphism-0-0-cap-0-h. -/
theorem cotangentFiltration_bot {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (F : ℤ → Submodule k R) (n : ℤ) : (⊥ : Ideal R).cotangentFiltration F n = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨x, hx⟩, -, rfl⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  exact (Submodule.mem_bot k).2 ((Ideal.toCotangent_eq_zero _ _).2 (zero_mem _))

end Ideal

namespace AlgebraicGeometry

open TensorProduct
open scoped PowerSeries

variable {k A P A' P' H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing P]
  [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing A'] [Algebra k A'] [CommRing P']
  [Algebra k P'] [Algebra A' P'] [IsScalarTower k A' P'] [CommRing H] [HopfAlgebra k H]
  {F : DerOTorsor k A P H} {F' : DerOTorsor k A' P' H} (e : F.Equiv F')
  {V : Type*} [AddCommGroup V] [Module k V]

/-- Characterisation: an identification of torsors carries `V^χ_{LA} = F_A`-twist of `V` into
the `F'`-twist of `V` (for `F' = F_z`: `V^χ_{Lz}`), by `total ⊗ 1`.
Catalogue: rt-con-torsor-f-z-spec-z-identification-f. -/
theorem DerOTorsor.Equiv.rTensor_mem_twist (δ : V →ₗ[k] H ⊗[k] V) {x : P ⊗[k] V}
    (hx : x ∈ F.twist δ) : e.total.toLinearMap.rTensor V x ∈ F'.twist δ := by
  let E := (e.total.toLinearMap.rTensor H).rTensor V
  have h₁ (y : P ⊗[k] V) : AlgebraTensorModule.rTensor k V F'.coaction.toLinearMap
      (e.total.toLinearMap.rTensor V y) =
        E (AlgebraTensorModule.rTensor k V F.coaction.toLinearMap y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p v =>
      simp only [E, LinearMap.rTensor_tmul, AlgebraTensorModule.rTensor_tmul,
        AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply]
      exact congrArg (· ⊗ₜ[k] v) (e.coaction_total p)
    | add y z hy hz => simp only [map_add, hy, hz]
  have h₂ (y : P ⊗[k] V) : (AlgebraTensorModule.assoc k k A' P' H V).symm
      (AlgebraTensorModule.lTensor A' P' δ (e.total.toLinearMap.rTensor V y)) =
        E ((AlgebraTensorModule.assoc k k A P H V).symm (AlgebraTensorModule.lTensor A P δ y)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p v =>
      simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.lTensor_tmul]
      induction δ v using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | tmul h v' => simp only [E, AlgebraTensorModule.assoc_symm_tmul, LinearMap.rTensor_tmul]
      | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | add y z hy hz => simp only [map_add, hy, hz]
  simp only [DerOTorsor.twist, LinearMap.mem_eqLocus, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe] at hx ⊢
  rw [h₁, hx, ← h₂]

/-- Characterisation: an identification of torsors intertwines the `Der O`-actions on `P ⊗ V`
and `P' ⊗ V` (hence on the twists).
Catalogue: rt-con-torsor-f-z-spec-z-identification-f. -/
theorem DerOTorsor.Equiv.rTensor_derP (ξ : Derivation k k⟦X⟧ k⟦X⟧) :
    e.total.toLinearMap.rTensor V ∘ₗ (F.derP ξ : P →ₗ[k] P).rTensor V =
      (F'.derP ξ : P' →ₗ[k] P').rTensor V ∘ₗ e.total.toLinearMap.rTensor V :=
  TensorProduct.ext' fun p v => by
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply]
    exact congrArg (· ⊗ₜ[k] v) (e.total_derP ξ p)

/-- Degenerate case: the identity identification of a `Der O`-torsor with itself.
Catalogue: rt-con-torsor-f-z-spec-z-identification-f. -/
theorem DerOTorsor.Equiv.nonempty_refl (F : DerOTorsor k A P H) : Nonempty (F.Equiv F) :=
  ⟨{ base := AlgEquiv.refl
     total := AlgEquiv.refl
     total_algebraMap := fun _ => rfl
     coaction_total := fun p => by
       rw [show (AlgEquiv.refl : P ≃ₐ[k] P).toLinearMap = LinearMap.id from
         LinearMap.ext fun _ => rfl, LinearMap.rTensor_id, LinearMap.id_apply]
       rfl
     base_derA := fun _ _ => rfl
     total_derP := fun _ _ => rfl }⟩

include e in
/-- Characterisation: the inverse of an identification is an identification.
Catalogue: rt-con-torsor-f-z-spec-z-identification-f. -/
theorem DerOTorsor.Equiv.nonempty_symm : Nonempty (F'.Equiv F) :=
  ⟨{ base := e.base.symm
     total := e.total.symm
     total_algebraMap := fun a' => by
       rw [e.total.symm_apply_eq, e.total_algebraMap, e.base.apply_symm_apply]
     coaction_total := fun p' => by
       have h := e.coaction_total (e.total.symm p')
       rw [e.total.apply_symm_apply] at h
       have hc : e.total.symm.toLinearMap ∘ₗ e.total.toLinearMap = LinearMap.id :=
         LinearMap.ext fun x => e.total.symm_apply_apply x
       rw [h, ← LinearMap.rTensor_comp_apply, hc, LinearMap.rTensor_id, LinearMap.id_apply]
     base_derA := fun ξ a' => by
       rw [e.base.symm_apply_eq, e.base_derA, e.base.apply_symm_apply]
     total_derP := fun ξ p' => by
       rw [e.total.symm_apply_eq, e.total_derP, e.total.apply_symm_apply] }⟩

end AlgebraicGeometry
