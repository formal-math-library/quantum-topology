import Canon.RepresentationTheory.GeometricLanglands.Conventions.Actions
import Canon.AlgebraicGeometry.IndCoh.Convolution.Sanity
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct LieAlgebra

namespace ActionsSanity

/-- Points of `ℤ × ℤ` (written multiplicatively) with the right translation action. -/
structure RightPt where
  /-- The coordinates. -/
  pt : Multiplicative ℤ × Multiplicative ℤ

instance : MulAction (Multiplicative ℤ × Multiplicative ℤ)ᵐᵒᵖ RightPt where
  smul a x := ⟨x.pt * MulOpposite.unop a⟩
  one_smul x := congrArg RightPt.mk (mul_one x.pt)
  mul_smul _ _ _ := congrArg RightPt.mk (mul_assoc _ _ _).symm

/-- `(g, z) ↦ (g⁻¹, z)` inverts the `G`-coordinate only (`(2, 3) ↦ (-2, 3)`). -/
theorem gradedOpEquiv_apply_int :
    MulAction.gradedOpEquiv (Multiplicative ℤ) (Multiplicative ℤ)
        (MulOpposite.op (Multiplicative.ofAdd 2, Multiplicative.ofAdd 3)) =
      (Multiplicative.ofAdd (-2), Multiplicative.ofAdd 3) := rfl

/-- Characterisation: the equivalence sends a left action `ρ` to the right action
`m · (g, z) = ρ(g⁻¹, z) m`. -/
theorem leftRightGradedEquiv_rho (V : Type*) [Category V] (G Z : Type*) [Group G] [CommGroup Z]
    (X : Action V (G × Z)) (g : G) (z : Z) :
    ((Action.leftRightGradedEquiv V G Z).functor.obj X).ρ (MulOpposite.op (g, z)) = X.ρ (g⁻¹, z) :=
  rfl

/-- Degenerate: for trivial `G_gr` the equivalence is the usual `g ↦ g⁻¹`. -/
theorem leftRightGradedEquiv_unit (V : Type*) [Category V] (G : Type*) [Group G]
    (X : Action V (G × Unit)) (g : G) :
    ((Action.leftRightGradedEquiv V G Unit).functor.obj X).ρ (MulOpposite.op (g, ())) =
      X.ρ (g⁻¹, ()) :=
  rfl

/-- Characterisation: the inverse sends a right action `ρ'` to the left action
`(g, z) ↦ ρ'(op (g⁻¹, z))`. -/
theorem leftRightGradedEquiv_inverse_rho (V : Type*) [Category V] (G Z : Type*) [Group G]
    [CommGroup Z] (Y : Action V (G × Z)ᵐᵒᵖ) (g : G) (z : Z) :
    ((Action.leftRightGradedEquiv V G Z).inverse.obj Y).ρ (g, z) =
      Y.ρ (MulOpposite.op (g⁻¹, z)) :=
  rfl

/-- The left action of `(2, 3)` on the right translation space sends `0` to `(-2, 3)`. -/
theorem gradedLeftOfRight_int :
    letI := MulAction.gradedLeftOfRight (Multiplicative ℤ) (Multiplicative ℤ) RightPt
    ((Multiplicative.ofAdd 2, Multiplicative.ofAdd 3) : Multiplicative ℤ × Multiplicative ℤ) •
        RightPt.mk 1 = RightPt.mk (Multiplicative.ofAdd (-2), Multiplicative.ofAdd 3) := rfl

/-- Degenerate: for trivial `G` the `G_gr`-action is not inverted: `(1, z) • m = m · (1, z)`. -/
theorem gradedLeftOfRight_unit (Z M : Type*) [CommGroup Z] [MulAction (Unit × Z)ᵐᵒᵖ M] (z : Z)
    (m : M) :
    (letI := MulAction.gradedLeftOfRight Unit Z M; ((), z) • m) = MulOpposite.op ((), z) • m := by
  rfl

/-- The coordinate function on `RightPt`. -/
def coord (m : RightPt) : ℤ × ℤ := (Multiplicative.toAdd m.pt.1, Multiplicative.toAdd m.pt.2)

/-- On functions, `((2, 3) f)(m) = f(m · (2, -3))`: the `G`-part is `f(m · g)`, the
`G_gr`-part is `f(z⁻¹ m)`. -/
theorem gradedFunctionAction_int :
    (letI := MulAction.gradedFunctionAction (Multiplicative ℤ) (Multiplicative ℤ) RightPt (ℤ × ℤ);
      (((Multiplicative.ofAdd 2, Multiplicative.ofAdd 3) : Multiplicative ℤ × Multiplicative ℤ) •
        coord)) (RightPt.mk 1) = (2, -3) := rfl

/-- Degenerate: for trivial `G_gr` the automorphic action on functions is `(g f)(m) = f(m · g)`. -/
theorem gradedFunctionAction_unit (G M R : Type*) [Group G] [MulAction (G × Unit)ᵐᵒᵖ M]
    (g : G) (f : M → R) (m : M) :
    (letI := MulAction.gradedFunctionAction G Unit M R; (g, ()) • f) m =
      f (MulOpposite.op (g, ()) • m) := by
  show f (MulOpposite.op (g⁻¹⁻¹, ()) • m) = _
  rw [inv_inv]

/-- Characterisation: conjugating a whole family by one element does not change its class. -/
theorem simultaneousOrbits_conj {G ι : Type*} [Group G] (f : ι → G) (g : G) :
    (Quotient.mk _ (fun i => g * f i * g⁻¹) :
      MulAction.SimultaneousOrbits (ConjAct G) G ι) = Quotient.mk _ f :=
  Quotient.sound ⟨ConjAct.toConjAct g, funext fun i => ConjAct.toConjAct_smul g (f i)⟩

/-- Non-instance: `((12), (12))` and `((12), (13))` do not correspond in `S₃`, although the two
families are conjugate entry by entry. -/
theorem simultaneousOrbits_ne :
    (Quotient.mk _ ![Equiv.swap 0 1, Equiv.swap 0 1] :
      MulAction.SimultaneousOrbits (ConjAct (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3)) (Fin 2)) ≠
      Quotient.mk _ ![Equiv.swap 0 1, Equiv.swap 0 2] := by
  intro h
  obtain ⟨γ, hγ⟩ := Quotient.exact h
  revert hγ
  revert γ
  decide

/-- Degenerate: families indexed by the empty type form a single class. -/
theorem simultaneousOrbits_empty_subsingleton (Γ X : Type*) [Group Γ] [MulAction Γ X] :
    Subsingleton (MulAction.SimultaneousOrbits Γ X Empty) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | h f => ?_
  induction b using Quotient.inductionOn with | h f' => ?_
  exact Quotient.sound ⟨1, funext fun i => i.elim⟩

section Averaging

open AlgebraicGeometry IndCohPullPush

/-- `ℕ` acting on `ℤ` on the left by translation. -/
def natAddLeft : (ℕ ⊗ ℤ : Type) ⟶ ℤ := TypeCat.ofHom fun p : ℕ × ℤ => (p.1 : ℤ) + p.2

/-- `ℕ` acting on `ℤ` on the right by negative translation. -/
def natSubRight : (ℤ ⊗ ℕ : Type) ⟶ ℤ := TypeCat.ofHom fun p : ℤ × ℕ => p.1 - p.2

/-- Test (subset model): `Av^{left}_ℕ {0} = ℕ + 0 = {x ≥ 0}`. -/
theorem averageLeft_setModel :
    @Eq (Set ℤ) (setModel.{0}.averageLeft natAddLeft trivial ({0} : Set ℤ)) {x | 0 ≤ x} := by
  ext x
  constructor
  · rintro ⟨⟨k, y⟩, hy, hx⟩
    change y = 0 at hy
    change (k : ℤ) + y = x at hx
    rw [hy, add_zero] at hx
    rw [← hx]
    exact (Nat.cast_nonneg k : (0 : ℤ) ≤ k)
  · intro hx
    refine ⟨(x.toNat, 0), rfl, ?_⟩
    change ((x.toNat : ℕ) : ℤ) + 0 = x
    rw [add_zero]
    exact Int.toNat_of_nonneg hx

/-- Test (subset model): `Av^{right}_ℕ {0} = 0 - ℕ = {x ≤ 0}`. -/
theorem averageRight_setModel :
    @Eq (Set ℤ) (setModel.{0}.averageRight natSubRight trivial ({0} : Set ℤ)) {x | x ≤ 0} := by
  ext x
  constructor
  · rintro ⟨⟨y, k⟩, hy, hx⟩
    change y = 0 at hy
    change y - (k : ℤ) = x at hx
    rw [hy, zero_sub] at hx
    rw [← hx]
    exact (neg_nonpos.2 (Nat.cast_nonneg k) : -(k : ℤ) ≤ 0)
  · intro hx
    refine ⟨(0, (-x).toNat), rfl, ?_⟩
    change (0 : ℤ) - (((-x).toNat : ℕ) : ℤ) = x
    rw [zero_sub, Int.toNat_of_nonneg (neg_nonneg.2 hx), neg_neg]

/-- Degenerate (subset model): averaging over the point along the projection is the identity. -/
theorem averageLeft_punit (X : Type) :
    setModel.{0}.averageLeft (CartesianMonoidalCategory.snd (PUnit.{1} : Type) X) trivial =
      𝟙 _ := by
  ext S
  refine Set.ext fun x => ?_
  change x ∈ Prod.snd '' (Prod.snd ⁻¹' (S : Set X) : Set (PUnit × X)) ↔ x ∈ (id S : Set X)
  exact ⟨fun ⟨p, hp, hx⟩ => hx ▸ hp, fun hx => ⟨(PUnit.unit, x), hx, rfl⟩⟩

/-- Degenerate (subset model): averaging over the point along the projection is the identity. -/
theorem averageRight_punit (X : Type) :
    setModel.{0}.averageRight (CartesianMonoidalCategory.fst X (PUnit.{1} : Type)) trivial =
      𝟙 _ := by
  ext S
  refine Set.ext fun x => ?_
  change x ∈ Prod.fst '' (Prod.fst ⁻¹' (S : Set X) : Set (X × PUnit)) ↔ x ∈ (id S : Set X)
  exact ⟨fun ⟨p, hp, hx⟩ => hx ▸ hp, fun hx => ⟨(x, PUnit.unit), hx, rfl⟩⟩

/-- Characterisation (subset model): a left action turned into a right one by the swap has the
same average, `Av^{left}(act) = Av^{right}(act ∘ swap)`. -/
theorem averageLeft_eq_averageRight_braiding (K X : Type) (act : K ⊗ X ⟶ X) :
    setModel.{0}.averageLeft act trivial =
      setModel.{0}.averageRight ((β_ X K).hom ≫ act) trivial := by
  ext S
  refine Set.ext fun x => ?_
  change x ∈ act '' (Prod.snd ⁻¹' (S : Set X) : Set (K × X)) ↔
    x ∈ (fun p : X × K => act (p.2, p.1)) '' (Prod.fst ⁻¹' (S : Set X) : Set (X × K))
  exact ⟨fun ⟨p, hp, hx⟩ => ⟨(p.2, p.1), hp, hx⟩, fun ⟨p, hp, hx⟩ => ⟨(p.2, p.1), hp, hx⟩⟩

end Averaging

/-- `L₀ t = -t`, i.e. `L₀ = -t ∂_t` (the `L₀`-eigenvalue of `t^n` is `-n`). -/
theorem lZero_X : PowerSeries.lZero ℚ PowerSeries.X = -PowerSeries.X := by
  simp [PowerSeries.lZero]

/-- Characterisation: `L₀` itself lies in `(Der O)⁰` for the adjoint action. -/
theorem lZero_mem_lZeroInvariants :
    PowerSeries.lZero ℚ ∈
      LieModule.lZeroInvariants ℚ (Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)) := by
  simp [LieModule.lZeroInvariants]

/-- Non-instance: `∂_t = L₋₁` is not `L₀`-invariant (`[L₀, ∂_t] = ∂_t`). -/
theorem derivative_not_mem_lZeroInvariants :
    PowerSeries.derivative ℚ ∉
      LieModule.lZeroInvariants ℚ (Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)) := by
  intro h
  have := congrArg (fun D : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) => D PowerSeries.X)
    (LinearMap.mem_ker.1 h)
  simp [PowerSeries.lZero, Derivation.commutator_apply] at this

/-- Degenerate: for the trivial `Der O`-module, `V⁰ = V`. -/
theorem lZeroInvariants_trivial (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [LieRingModule (Derivation k (PowerSeries k) (PowerSeries k)) V]
    [LieModule k (Derivation k (PowerSeries k) (PowerSeries k)) V]
    [LieModule.IsTrivial (Derivation k (PowerSeries k) (PowerSeries k)) V] :
    LieModule.lZeroInvariants k V = ⊤ := by
  ext v
  simp only [Submodule.mem_top, iff_true]
  exact trivial_lie_zero _ _ _ _

/-- Characterisation: `O⁰ = k`, the `L₀`-invariant power series are the constants. -/
theorem lZeroInvariants_powerSeries :
    (LieModule.lZeroInvariants ℚ (PowerSeries ℚ) : Set (PowerSeries ℚ)) =
      Set.range (algebraMap ℚ (PowerSeries ℚ)) := by
  ext f
  change ⁅PowerSeries.lZero ℚ, f⁆ = 0 ↔ _
  rw [Derivation.bracket_eq_fun]
  simp only [PowerSeries.lZero, Derivation.neg_apply, Derivation.smul_apply, smul_eq_mul,
    neg_eq_zero, mul_eq_zero, PowerSeries.X_ne_zero, false_or, Set.mem_range]
  constructor
  · intro h
    refine ⟨PowerSeries.constantCoeff f, PowerSeries.derivative.ext ?_ ?_⟩
    · rw [h, Derivation.map_algebraMap]
    · simp
  · rintro ⟨c, rfl⟩
    exact Derivation.map_algebraMap _ c

section Distributions

variable {IG : Type*} [Category IG] {IZ : Type*} [Category IZ] [MonoidalCategory IZ]

/-- Agreement: if `ω_G` is already supported at the unit (`G = G^∧`), the algebra is `p_* ω_G`.
It holds for every term of `DistributionsAtUnit` and does not mention `mon`, so it tests the
coreflection only, not `ofHopfAlgebra`'s product. -/
theorem DistributionsAtUnit.algebra_iso_of_supported
    (D : AlgebraicGeometry.DistributionsAtUnit IG IZ) (h : D.supported D.omega) :
    Nonempty (D.algebra.X ≅ D.push.obj D.omega) :=
  haveI := D.adj.isIso_counit_app_of_iso (X := D.omega) (Y := ⟨D.omega, h⟩) (Iso.refl _)
  ⟨D.push.mapIso (asIso (D.adj.counit.app D.omega))⟩

/-- Characterisation: completing twice changes nothing, `p_*((ω^∧)^∧) ≅ p_*(ω^∧)`.
It holds for every term of `DistributionsAtUnit` and does not mention `mon`, so it tests the
coreflection only, not `ofHopfAlgebra`'s product. -/
theorem DistributionsAtUnit.completion_idem (D : AlgebraicGeometry.DistributionsAtUnit IG IZ) :
    Nonempty (D.push.obj (D.completion.obj (D.completion.obj D.omega).obj).obj ≅ D.algebra.X) :=
  haveI := D.adj.isIso_counit_app_of_iso (X := (D.completion.obj D.omega).obj)
    (Y := D.completion.obj D.omega) (Iso.refl _)
  ⟨D.push.mapIso (asIso (D.adj.counit.app (D.completion.obj D.omega).obj))⟩

end Distributions

/-- The adjunction `ι ⊣ F ↦ F` for the property satisfied by every object. -/
def topAdjunction (C : Type*) [Category C] :
    (⊤ : ObjectProperty C).ι ⊣ (⊤ : ObjectProperty C).lift (𝟭 C) (fun _ => trivial) :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun S => ObjectProperty.homMk (𝟙 S.obj) }
      counit := { app := fun F => 𝟙 F } }

/-- The distributions at the unit of the formal additive group `Ĝ_a` over `Spec ℚ`: every object of
`IndCoh(Ĝ_a)` is supported at the unit, so `F^∧ = F`; `p_*` is the underlying vector space, and
`p_*(ω) = Dist(Ĝ_a) = ℚ[∂]` is the polynomial algebra on `∂ = d/dt|_0` (in characteristic `0` the
divided powers `∂^{(m)} ∂^{(n)} = (m+n choose n) ∂^{(m+n)}` give `ℚ[∂]`). Its formal neighbourhood
of the unit is not a point, unlike a finite étale group.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered. -/
def distAtUnitFormalGa :
    AlgebraicGeometry.DistributionsAtUnit (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) where
  supported := ⊤
  completion := (⊤ : ObjectProperty (ModuleCat.{0} ℚ)).lift (𝟭 _) (fun _ => trivial)
  adj := topAdjunction _
  push := 𝟭 _
  omega := ModuleCat.of ℚ (Polynomial ℚ)
  mon := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (Polynomial ℚ))

section DistributionsHopf

universe u

open AlgebraicGeometry DistributionsAtUnit

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

/-- The functional on `A` underlying an element of `p_*(ω_G^∧) = Γ_I(A*)`. -/
def distVal {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (t : (ofHopfAlgebra k A).algebra.X) : A →ₗ[k] k :=
  show A →ₗ[k] k from (show idealTorsion (augmentationIdeal k A) (DualModule k A) from t).1

/-- The product of `p_*(ω_G^∧)` is that of `Dist(G)` under `distEquiv`. -/
lemma ofHopfAlgebra_mul_distEquiv (φ ψ : distSubalgebra k A) :
    ((ofHopfAlgebra k A).mon.mul).hom (distEquiv k A φ ⊗ₜ[k] distEquiv k A ψ) =
      distEquiv k A (φ * ψ) := by
  change distEquiv k A ((distEquiv k A).symm (distEquiv k A φ) *
    (distEquiv k A).symm (distEquiv k A ψ)) = _
  simp

/-- Characterisation (kills any other `mon`): the product of `p_*(ω_G^∧)` is the convolution
dual to the group law, `(μ ν)(a) = (μ ⊗ ν)(Δ a)`. -/
theorem ofHopfAlgebra_mul_apply (μ ν : (ofHopfAlgebra k A).algebra.X) (a : A) :
    distVal (((ofHopfAlgebra k A).mon.mul).hom (μ ⊗ₜ[k] ν)) a =
      LinearMap.mul' k k (TensorProduct.map (distVal μ) (distVal ν) (Coalgebra.comul a)) := by
  obtain ⟨φ, rfl⟩ := (distEquiv k A).surjective μ
  obtain ⟨ψ, rfl⟩ := (distEquiv k A).surjective ν
  rw [ofHopfAlgebra_mul_distEquiv]
  rfl

/-- Characterisation: the unit of `p_*(ω_G^∧)` is the counit `ε`, the delta distribution at the
unit of `G`. -/
theorem ofHopfAlgebra_one_apply (a : A) :
    distVal (((ofHopfAlgebra k A).mon.one).hom (1 : k)) a = Coalgebra.counit a := by
  change (algebraMap k (WithConv (A →ₗ[k] k)) 1) a = _
  rw [LinearMap.convAlgebraMap_apply, one_smul]
  rfl

/-- Degenerate (trivial group `G = Spec k`, `A = k`): `I = ker ε = 0`, so every module is
`I`-power torsion and `ω_G = k*` is already supported at the unit. -/
theorem ofHopfAlgebra_trivial_supported :
    (ofHopfAlgebra k k).supported (ofHopfAlgebra k k).omega := by
  intro f
  refine ⟨1, fun a ha => ?_⟩
  rw [pow_one, augmentationIdeal, RingHom.mem_ker, Bialgebra.counitAlgHom_apply] at ha
  change a = 0 at ha
  rw [ha, zero_smul]

/-- Degenerate (trivial group `G = Spec k`, `A = k`): `Dist(Spec k) = k`, the algebra
`p_*(ω_G^∧)` is one-dimensional. -/
theorem ofHopfAlgebra_trivial_finrank :
    Module.finrank k (ofHopfAlgebra k k).algebra.X = 1 := by
  refine (distEquiv k k).finrank_eq.symm.trans ?_
  refine (finrank_eq_one_iff_of_nonzero' (1 : distSubalgebra k k) fun h => ?_).2 fun w => ?_
  · have h1 := congrArg (fun φ : distSubalgebra k k => φ.1 (1 : k)) h
    change (1 : k) = 0 at h1
    exact one_ne_zero h1
  · refine ⟨w.1 (1 : k), Subtype.ext (WithConv.ext (LinearMap.ext fun x => ?_))⟩
    change w.1 1 * x = w.1 x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- `A = 𝔽₂[ℤ/6] = O(μ₆)`, with `Δ s = s ⊗ s`. -/
abbrev Mu6Alg : Type := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 6))

/-- The distributions at the unit of `G = μ₆ = Spec 𝔽₂[ℤ/6]` over `Z = Spec 𝔽₂`, with `mon` derived
from the group law by `ofHopfAlgebra`: `F^∧ = Γ_I(F)`, `p_*` restriction of scalars, `ω_G = A*`
(not supported at the unit, `distAtUnitHopfMu6_omega_not_supported`), and the convolution
product. The unit component `μ₂` is non-reduced and `μ₆` has a second point.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered (`G` finite over `Z = pt`). -/
def distAtUnitHopfMu6 :
    AlgebraicGeometry.DistributionsAtUnit (ModuleCat.{0} Mu6Alg) (ModuleCat.{0} (ZMod 2)) :=
  ofHopfAlgebra (ZMod 2) Mu6Alg

/-- The basis element `s^j` of `𝔽₂[ℤ/6]`. -/
abbrev mu6S (j : ZMod 6) : Mu6Alg := MonoidAlgebra.single (Multiplicative.ofAdd j) 1

lemma mu6S_mul (i j : ZMod 6) : mu6S i * mu6S j = mu6S (i + j) := by
  simp [mu6S, MonoidAlgebra.single_mul_single, ← ofAdd_add]

/-- `e = 1 + s² + s⁴`, the idempotent of the unit component `μ₂`. -/
def mu6E : Mu6Alg := mu6S 0 + mu6S 2 + mu6S 4

lemma mu6Two_eq_zero : (2 : Mu6Alg) = 0 := by
  rw [← Nat.cast_ofNat (R := Mu6Alg) (n := 2), ← map_natCast (algebraMap (ZMod 2) Mu6Alg),
    show ((2 : ℕ) : ZMod 2) = 0 from rfl, map_zero]

lemma mu6E_mul_S2 : mu6E * mu6S 2 = mu6E := by
  simp only [mu6E, add_mul, mu6S_mul, zero_add]
  rw [show (2 + 2 : ZMod 6) = 4 from rfl, show (4 + 2 : ZMod 6) = 0 from rfl]
  abel

lemma mu6E_mul_S4 : mu6E * mu6S 4 = mu6E := by
  rw [show (4 : ZMod 6) = 2 + 2 from rfl, ← mu6S_mul, ← mul_assoc, mu6E_mul_S2, mu6E_mul_S2]

lemma mu6E_idem : mu6E * mu6E = mu6E := by
  calc mu6E * mu6E = mu6E * mu6S 0 + mu6E * mu6S 2 + mu6E * mu6S 4 := by
        rw [← mul_add, ← mul_add]; rfl
    _ = mu6E := by
        rw [show mu6S 0 = 1 from rfl, mul_one, mu6E_mul_S2, mu6E_mul_S4, add_assoc,
          show mu6E + mu6E = 0 by rw [← two_mul, mu6Two_eq_zero, zero_mul], add_zero]

lemma counit_mu6E : Bialgebra.counitAlgHom (ZMod 2) Mu6Alg mu6E = 1 := by
  simp only [mu6E, map_add]
  simp [mu6S]
  rfl

/-- `1 - e ∈ I^n` for every `n` (`1 - e` is an idempotent of `I`). -/
lemma one_sub_mu6E_mem_pow (n : ℕ) : 1 - mu6E ∈ augmentationIdeal (ZMod 2) Mu6Alg ^ n := by
  rcases n with _ | n
  · simp
  · have h1 : 1 - mu6E ∈ augmentationIdeal (ZMod 2) Mu6Alg := by
      rw [augmentationIdeal, RingHom.mem_ker, map_sub, map_one, counit_mu6E, sub_self]
    have hid : (1 - mu6E) ^ (n + 1) = 1 - mu6E := by
      induction n with
      | zero => rw [pow_one]
      | succ n ih => rw [pow_succ, ih, mul_sub, mul_one, sub_mul, one_mul, mu6E_idem]; abel
    rw [← hid]; exact Ideal.pow_mem_pow h1 _

/-- Non-instance (non-degeneracy of `distAtUnitHopfMu6`): `ω_G` is not supported at the unit, so
the completion is not the identity on it (`μ₆` has a second point). -/
theorem distAtUnitHopfMu6_omega_not_supported :
    ¬ distAtUnitHopfMu6.supported distAtUnitHopfMu6.omega := by
  intro h
  let f : DualModule (ZMod 2) Mu6Alg := Finsupp.lapply (Multiplicative.ofAdd (2 : ZMod 6)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap
  obtain ⟨n, hn⟩ := h f
  have h1 := congrArg
    (fun g : DualModule (ZMod 2) Mu6Alg => (show Mu6Alg →ₗ[ZMod 2] ZMod 2 from g) 1)
    (hn _ (one_sub_mu6E_mem_pow n))
  change ((1 - mu6E) * 1).coeff (Multiplicative.ofAdd (2 : ZMod 6)) = 0 at h1
  simp [mu6E, mu6S, MonoidAlgebra.one_def, Finsupp.single_apply] at h1
  revert h1
  decide

end DistributionsHopf

section IdealTorsionMathlib

universe u

open Limits AlgebraicGeometry DistributionsAtUnit

/-- Row 3 (reuse): `Γ_I` is Mathlib's `I`-power torsion, `⨆ n, torsionBySet R M (Iⁿ)`. -/
theorem idealTorsion_eq_iSup_torsionBySet {R : Type*} [CommRing R] (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    idealTorsion I M = ⨆ n : ℕ, Submodule.torsionBySet R M ((I ^ n : Ideal R) : Set R) := by
  ext m
  rw [Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun i j h => Submodule.torsionBySet_le_torsionBySet_pow i j h I)]
  simp only [Submodule.mem_torsionBySet_iff, Subtype.forall, SetLike.mem_coe]
  rfl

variable {R : Type u} [CommRing R]

/-- `Hom(-, M)` preserves limits. -/
lemma preservesLimits_linearYonedaObj (M : ModuleCat.{u} R) :
    PreservesLimits ((linearYoneda R (ModuleCat.{u} R)).obj M) := by
  have : PreservesLimits ((linearYoneda R (ModuleCat.{u} R)).obj M ⋙ forget _) :=
    (inferInstance : PreservesLimits (yoneda.obj M))
  exact preservesLimits_of_reflects_of_preserves _ (forget _)

/-- `Ext⁰(-, M) ≅ Hom(-, M)`, by `leftDerivedZeroIsoSelf` (`Hom(-, M)` is left exact). -/
def extZeroIso (M : ModuleCat.{u} R) :
    (Ext R (ModuleCat.{u} R) 0).flip.obj M ≅ (linearYoneda R (ModuleCat.{u} R)).obj M :=
  haveI := preservesLimits_linearYonedaObj M
  haveI := preservesFiniteColimits_rightOp ((linearYoneda R (ModuleCat.{u} R)).obj M)
  NatIso.ofComponents
    (fun X => ((((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp.leftDerivedZeroIsoSelf).app
      X.unop).unop.symm)
    (fun f => Quiver.Hom.op_inj
      ((((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp.leftDerivedZeroIsoSelf).inv.naturality
        f.unop).symm)

variable (I : Ideal R) (M : ModuleCat.{u} R)

/-- The diagram `n ↦ Hom(R/Iⁿ, M)`. -/
abbrev idealHomDiagram : ℕᵒᵖᵒᵖ ⥤ ModuleCat.{u} R :=
  (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram I)).op ⋙
    (linearYoneda R (ModuleCat.{u} R)).obj M

/-- `f(1)` is killed by `Iᵏ` for `f : R/Iᵏ → M`. -/
lemma idealHomDiagram_eval {k : ℕ} (f : ModuleCat.of R (R ⧸ I ^ k) ⟶ M) (a : R)
    (ha : a ∈ I ^ k) : a • f.hom (Submodule.Quotient.mk 1) = 0 := by
  rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    (Submodule.Quotient.mk_eq_zero _).2 ha, map_zero]

/-- The cocone `f ↦ f(1)` from `n ↦ Hom(R/Iⁿ, M)` to `Γ_I(M)`. -/
def idealHomCocone : Cocone (idealHomDiagram I M) where
  pt := (idealGammaObj I).obj M
  ι :=
    { app := fun n => ModuleCat.ofHom
        { toFun := fun f =>
            ⟨f.hom (Submodule.Quotient.mk 1), n.unop.unop, idealHomDiagram_eval I M f⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }

/-- `Γ_I(M) = colim_n Hom(R/Iⁿ, M)`, a filtered colimit computed on elements. -/
def idealHomCoconeIsColimit : IsColimit (idealHomCocone I M) :=
  haveI := reflectsSmallestFilteredColimits_of_reflectsFilteredColimits (forget (ModuleCat.{u} R))
  isColimitOfReflects (forget (ModuleCat.{u} R))
    (Types.FilteredColimit.isColimitOf _ _
      (fun x => by
        obtain ⟨m, n, hn⟩ := x
        refine ⟨Opposite.op (Opposite.op n), ModuleCat.ofHom (Submodule.liftQ _
          (LinearMap.toSpanSingleton R M m) fun a ha => LinearMap.mem_ker.2 (hn a ha)), ?_⟩
        exact Subtype.ext (one_smul R m).symm)
      (fun i j f g h => by
        refine ⟨Opposite.op (Opposite.op (max i.unop.unop j.unop.unop)),
          (homOfLE (le_max_left _ _)).op.op, (homOfLE (le_max_right _ _)).op.op, ?_⟩
        exact ModuleCat.hom_ext (Submodule.linearMap_qext _
          (LinearMap.ext_ring (congrArg Subtype.val h)))))

/-- Row 3 (reuse): `Γ_I` agrees with Mathlib's `H⁰_I = localCohomology I 0`. -/
theorem localCohomology_zero_iso_idealGammaObj :
    Nonempty ((localCohomology I 0).obj M ≅ (idealGammaObj I).obj M) :=
  ⟨colimitObjIsoColimitCompEvaluation (localCohomology.diagram
      (localCohomology.idealPowersDiagram I) 0) M ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerLeft
      (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram I)).op
      (extZeroIso M)) ≪≫
    colimit.isoColimitCocone ⟨_, idealHomCoconeIsColimit I M⟩⟩

end IdealTorsionMathlib

section BRST

variable (k n R : Type*) [CommRing k] [LieRing n] [LieAlgebra k n]

/-- Degenerate: for abelian `n`, `a^c = 0` and `Lie_x = 1 ⊗ l^c(x)`. -/
theorem classicalBRSTLie_of_isLieAbelian [IsLieAbelian n] [Module.Finite k n]
    [Module.Projective k n] [CommRing R] [Algebra k R] (lc : n →ₗ[k] R) (x : n) :
    classicalBRSTLie k n R lc x = 1 ⊗ₜ lc x := by
  have h : ad k n x = 0 := by ext y; simp; exact LieModule.IsTrivial.trivial x y
  simp [classicalBRSTLie, classicalCliffordAd, h]

/-- A linear map out of `n* ⊗ n` that factors through `n* ⊗ n ≅ End n` is evaluated at
the image of `f` by evaluating the factor at `f`. -/
theorem lift_dualTensorHomEquiv_symm [Module.Finite k n] [Module.Projective k n] {M : Type*}
    [AddCommGroup M] [Module k M] (T : Module.Dual k n →ₗ[k] n →ₗ[k] M)
    (G : (n →ₗ[k] n) →ₗ[k] M) (h : ∀ φ y, T φ y = G (φ.smulRight y)) (f : n →ₗ[k] n) :
    TensorProduct.lift T ((dualTensorHomEquiv k n n).symm f) = G f := by
  have hT : TensorProduct.lift T = G ∘ₗ dualTensorHom k n n :=
    TensorProduct.ext' fun φ y => by rw [TensorProduct.lift.tmul, h]; rfl
  rw [hT]
  exact congrArg G ((dualTensorHomEquiv k n n).apply_symm_apply f)

/-- Characterisation (kills the opposite order `Σ e^i [x, e_i]`): contracting `a^c(x)` on the left
with `y ∈ n` gives `-[x, y]`, the left contraction form of `{a^c(x), y} = [x, y]`. -/
theorem classicalCliffordAd_contractLeft [Module.Finite k n] [Module.Projective k n] (x y : n) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k (Module.Dual k n × n)))
      (Module.Dual.eval k n y ∘ₗ LinearMap.fst k (Module.Dual k n) n)
      (classicalCliffordAd k n x) =
      -ExteriorAlgebra.ι k ((0 : Module.Dual k n), ⁅x, y⁆) := by
  rw [classicalCliffordAd, ← LinearMap.comp_apply, ← TensorProduct.lift_compr₂]
  refine (lift_dualTensorHomEquiv_symm k n _ (-(ExteriorAlgebra.ι k ∘ₗ LinearMap.inr k _ n ∘ₗ
    LinearMap.applyₗ y)) (fun φ z => ?_) _).trans (by simp)
  simp [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι]
  rw [← Algebra.commutes, ← Algebra.smul_def, ← map_smul, Prod.smul_mk, smul_zero]

/-- Contracting `a^c(x)` on the right with `y ∈ n` gives `[x, y]`. -/
theorem classicalCliffordAd_contractRight [Module.Finite k n] [Module.Projective k n] (x y : n) :
    CliffordAlgebra.contractRight (Q := 0) (classicalCliffordAd k n x) (brstPairingFst k n y) =
      ExteriorAlgebra.ι k ((0 : Module.Dual k n), ⁅x, y⁆) := by
  rw [classicalCliffordAd, ← LinearMap.flip_apply (f := CliffordAlgebra.contractRight),
    ← LinearMap.comp_apply, ← TensorProduct.lift_compr₂]
  refine (lift_dualTensorHomEquiv_symm k n _ (ExteriorAlgebra.ι k ∘ₗ LinearMap.inr k _ n ∘ₗ
    LinearMap.applyₗ y) (fun φ z => ?_) _).trans (by simp)
  simp [brstPairingFst, CliffordAlgebra.contractRight_mul_ι, CliffordAlgebra.contractRight_ι]
  rw [← map_smul, Prod.smul_mk, smul_zero]

/-- `{a, b}` summed over the canonical tensor, evaluated at `a` and `b`. -/
theorem classicalCliffordBracket_eq [Module.Finite k n] [Module.Projective k n]
    (a b : ExteriorAlgebra k (Module.Dual k n × n)) :
    classicalCliffordBracket k n a b = TensorProduct.lift ((classicalCliffordBracketTerm k n).compr₂
      (LinearMap.applyₗ (R := k) b ∘ₗ LinearMap.applyₗ (R := k) a))
      ((dualTensorHomEquiv k n n).symm LinearMap.id) := by
  rw [TensorProduct.lift_compr₂]; rfl

/-- The normalisation `{y, φ} = φ(y)` of the classical Clifford Poisson bracket. -/
theorem classicalCliffordBracket_ι_ι [Module.Finite k n] [Module.Projective k n] (y : n)
    (φ : Module.Dual k n) :
    classicalCliffordBracket k n (ExteriorAlgebra.ι k (0, y)) (ExteriorAlgebra.ι k (φ, 0)) =
      algebraMap k _ (φ y) := by
  rw [classicalCliffordBracket_eq]
  refine (lift_dualTensorHomEquiv_symm k n _ (Algebra.linearMap k _ ∘ₗ φ ∘ₗ LinearMap.applyₗ y)
    (fun ψ z => ?_) _).trans rfl
  simp [classicalCliffordBracketTerm, brstPairingFst, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractRight_ι]

/-- `{a, y} = a ⌊ y` for `y ∈ n`. -/
theorem classicalCliffordBracket_ι_snd [Module.Finite k n] [Module.Projective k n]
    (a : ExteriorAlgebra k (Module.Dual k n × n)) (y : n) :
    classicalCliffordBracket k n a (ExteriorAlgebra.ι k (0, y)) =
      CliffordAlgebra.contractRight (Q := 0) a (brstPairingFst k n y) := by
  rw [classicalCliffordBracket_eq]
  refine (lift_dualTensorHomEquiv_symm k n _ (CliffordAlgebra.contractRight (Q := 0) a ∘ₗ
    brstPairingFst k n ∘ₗ LinearMap.applyₗ y) (fun φ z => ?_) _).trans rfl
  simp [classicalCliffordBracketTerm, brstPairingFst, CliffordAlgebra.contractLeft_ι]
  rw [← Algebra.commutes, ← Algebra.smul_def]

/-- Characterisation: `{Lie_x, ic_y} = ic_{[x, y]}` in `A = Cl^c_n ⊗ R` (BD §7.13.2). -/
theorem ClassicalBRSTData.poisson_lie_contraction [Module.Finite k n] [Module.Projective k n]
    [CommRing R] [Algebra k R] (D : ClassicalBRSTData k n R) (x y : n) :
    D.poisson (D.lie x) (classicalBRSTContraction k n R y) =
      classicalBRSTContraction k n R ⁅x, y⁆ := by
  have h1 : ∀ r : R, D.bracket r 1 = 0 := fun r => by
    have := D.leibniz r 1 1
    simp only [mul_one, one_mul] at this
    linear_combination -this
  simp [ClassicalBRSTData.poisson, ClassicalBRSTData.lie, classicalBRSTLie,
    classicalBRSTContraction, classicalCliffordBracket_ι_snd, classicalCliffordAd_contractRight,
    h1, CliffordAlgebra.contractRight_one]

/-- Contracting `Lie_x` with `y ∈ n` in the `Cl^c`-factor gives `-[x, y] ⊗ 1`. -/
theorem classicalBRSTLie_contractLeft [Module.Finite k n] [Module.Projective k n] [CommRing R]
    [Algebra k R] (lc : n →ₗ[k] R) (x y : n) :
    LinearMap.rTensor R (CliffordAlgebra.contractLeft (Q := 0)
        (Module.Dual.eval k n y ∘ₗ LinearMap.fst k (Module.Dual k n) n))
      (classicalBRSTLie k n R lc x) =
      -(ExteriorAlgebra.ι k ((0 : Module.Dual k n), ⁅x, y⁆) ⊗ₜ 1) := by
  rw [classicalBRSTLie, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    classicalCliffordAd_contractLeft, CliffordAlgebra.contractLeft_one, TensorProduct.zero_tmul,
    add_zero, TensorProduct.neg_tmul]

/-- Characterisation: `ic_x ic_y = -ic_y ic_x`. -/
theorem classicalBRSTContraction_mul_comm [CommRing R] [Algebra k R] (x y : n) :
    classicalBRSTContraction k n R x * classicalBRSTContraction k n R y =
      -(classicalBRSTContraction k n R y * classicalBRSTContraction k n R x) := by
  simp only [classicalBRSTContraction, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    ← TensorProduct.neg_tmul]
  rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)]

/-- Characterisation: the classical Clifford algebra is graded-commutative,
`ic_x φ + φ ic_x = 0`. -/
theorem classicalBRSTContraction_anticomm [CommRing R] [Algebra k R] (φ : Module.Dual k n)
    (x : n) :
    classicalBRSTContraction k n R x * (ExteriorAlgebra.ι k (φ, (0 : n)) ⊗ₜ 1) +
      (ExteriorAlgebra.ι k (φ, (0 : n)) ⊗ₜ 1) * classicalBRSTContraction k n R x = 0 := by
  simp only [classicalBRSTContraction, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    ← TensorProduct.add_tmul, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.zero_tmul]

/-- Characterisation: the quantum Clifford relation `i_x φ + φ i_x = φ(x)`. -/
theorem quantumBRSTContraction_anticomm [Ring R] [Algebra k R] (φ : Module.Dual k n) (x : n) :
    quantumBRSTContraction k n R x *
        (CliffordAlgebra.ι (QuadraticForm.dualProd k n) (φ, (0 : n)) ⊗ₜ 1) +
      (CliffordAlgebra.ι (QuadraticForm.dualProd k n) (φ, (0 : n)) ⊗ₜ 1) *
        quantumBRSTContraction k n R x = algebraMap k (QuantumBRST k n R) (φ x) := by
  simp only [quantumBRSTContraction, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    ← TensorProduct.add_tmul, CliffordAlgebra.ι_mul_ι_add_swap,
    Algebra.TensorProduct.algebraMap_apply]
  simp [QuadraticMap.polar]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Characterisation: the centre `1 = (0, 1)` lies in `n^♭` (so `l(1) = -1` is not vacuous). -/
theorem one_mem_brstFlat :
    ((0 : n), (1 : CliffordAlgebra (QuadraticForm.dualProd k n))) ∈ brstFlat k n := by
  intro v
  rw [Ring.lie_def, one_mul, mul_one, sub_self, brstCoadAd_apply]
  simp only [map_zero, LinearMap.comp_zero, neg_zero, zero_lie, Prod.mk_zero_zero]

/-- Characterisation: `Lie` vanishes on the centre `1 ∈ n^♭` (as `a(1) = 1`, `l(1) = -1`). -/
theorem QuantumBRSTData.lie_one [Ring R] [Algebra k R] (D : QuantumBRSTData k n R) :
    D.lie ⟨(0, 1), one_mem_brstFlat k n⟩ = 0 := by
  rw [QuantumBRSTData.lie, D.l_one, TensorProduct.tmul_neg]
  exact add_neg_cancel _

/-- Degenerate: for abelian `n`, `n^♭ ⊇ n × k` (every `(x, λ)` lies in `n^♭`). -/
theorem algebraMap_mem_brstFlat_of_isLieAbelian [IsLieAbelian n] (x : n) (c : k) :
    (x, algebraMap k (CliffordAlgebra (QuadraticForm.dualProd k n)) c) ∈ brstFlat k n := by
  intro v
  have h : ad k n x = 0 := LinearMap.ext fun y => trivial_lie_zero _ _ x y
  rw [Ring.lie_def, Algebra.commutes, sub_self, brstCoadAd_apply, h, trivial_lie_zero n n x v.2]
  simp only [LinearMap.comp_zero, neg_zero, Prod.mk_zero_zero, map_zero]

/-- Characterisation (non-abelian `n`; pins the order and sign of `a`): `(x, a(x)) ∈ n^♭` gives
`[a(x), y] = [x, y]` for `y ∈ n`. -/
theorem cliffordAd_lie_ι [Module.Finite k n] [Module.Projective k n] (x y : n) :
    ⁅cliffordAd k n x, CliffordAlgebra.ι (QuadraticForm.dualProd k n) ((0 : Module.Dual k n), y)⁆ =
      CliffordAlgebra.ι (QuadraticForm.dualProd k n) ((0 : Module.Dual k n), ⁅x, y⁆) := by
  refine ((brstFlatLift k n x).2 (0, y)).trans ?_
  simp only [brstFlatLift, brstCoadAd_apply, LinearMap.zero_comp, neg_zero]

/-- Characterisation: `i_x i_y + i_y i_x = 0` (`n` is isotropic). -/
theorem quantumBRSTContraction_mul_add [Ring R] [Algebra k R] (x y : n) :
    quantumBRSTContraction k n R x * quantumBRSTContraction k n R y +
      quantumBRSTContraction k n R y * quantumBRSTContraction k n R x = 0 := by
  simp only [quantumBRSTContraction, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    ← TensorProduct.add_tmul, CliffordAlgebra.ι_mul_ι_add_swap]
  simp [QuadraticMap.polar]

/-- Characterisation: `[Lie_x, i_y] = i_{[x, y]}` for `Lie` on `n` (BD §7.13.6). -/
theorem QuantumBRSTData.descendedLie_lie_contraction [Module.Finite k n] [Module.Projective k n]
    [Ring R] [Algebra k R] (D : QuantumBRSTData k n R) (x y : n) :
    D.descendedLie x * quantumBRSTContraction k n R y -
      quantumBRSTContraction k n R y * D.descendedLie x =
      quantumBRSTContraction k n R ⁅x, y⁆ := by
  have key := cliffordAd_lie_ι k n x y
  rw [Ring.lie_def] at key
  simp only [QuantumBRSTData.descendedLie, QuantumBRSTData.lie, brstFlatLift,
    quantumBRSTContraction, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]
  rw [add_sub_add_right_eq_sub, ← TensorProduct.sub_tmul, key]

/-- Characterisation: `(x, c) ∈ n^♭` acts on `n*` by the coadjoint action, `[c, φ] = -φ ∘ ad x`. -/
theorem brstFlat_coadjoint (p : n × CliffordAlgebra (QuadraticForm.dualProd k n))
    (hp : p ∈ brstFlat k n) (φ : Module.Dual k n) :
    ⁅p.2, CliffordAlgebra.ι (QuadraticForm.dualProd k n) (φ, (0 : n))⁆ =
      CliffordAlgebra.ι (QuadraticForm.dualProd k n) (-(φ ∘ₗ ad k n p.1), 0) := by
  rw [hp (φ, 0)]
  simp

section Grading

variable {Q : QuadraticForm k (Module.Dual k n × n)} {h₁ : ∀ φ, Q (φ, 0) = 0}
  {h₂ : ∀ y, Q (0, y) = 0}

/-- `a ∈ Cl^i` iff the coaction sends `a` to `a ⊗ Tⁱ`. -/
theorem mem_ghostGrading_iff (i : ℤ) (a : CliffordAlgebra Q) :
    a ∈ ghostGrading k n Q h₁ h₂ i ↔ ghostCoaction k n Q h₁ h₂ a = a ⊗ₜ LaurentPolynomial.T i := by
  simp [ghostGrading, sub_eq_zero]

/-- `Cl^i Cl^j ⊆ Cl^{i+j}`. -/
theorem ghostGrading_mul_mem {i j : ℤ} {a b : CliffordAlgebra Q}
    (ha : a ∈ ghostGrading k n Q h₁ h₂ i) (hb : b ∈ ghostGrading k n Q h₁ h₂ j) :
    a * b ∈ ghostGrading k n Q h₁ h₂ (i + j) := by
  rw [mem_ghostGrading_iff] at *
  rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, LaurentPolynomial.T_add]

/-- `1 ∈ Cl^0`. -/
theorem one_mem_ghostGrading : (1 : CliffordAlgebra Q) ∈ ghostGrading k n Q h₁ h₂ 0 := by
  rw [mem_ghostGrading_iff, map_one, LaurentPolynomial.T_zero]; rfl

/-- `φ ∈ n*` has ghost degree `1`. -/
theorem ι_dual_mem_ghostGrading (φ : Module.Dual k n) :
    CliffordAlgebra.ι Q (φ, 0) ∈ ghostGrading k n Q h₁ h₂ 1 := by
  rw [mem_ghostGrading_iff, ghostCoaction, CliffordAlgebra.lift_ι_apply]
  simp [← Prod.zero_eq_mk]

/-- `y ∈ n` has ghost degree `-1`. -/
theorem ι_mem_ghostGrading (y : n) :
    CliffordAlgebra.ι Q (0, y) ∈ ghostGrading k n Q h₁ h₂ (-1) := by
  rw [mem_ghostGrading_iff, ghostCoaction, CliffordAlgebra.lift_ι_apply]
  simp [← Prod.zero_eq_mk]

/-- The image `Σ y_i φ_i` of a tensor of `n* ⊗ n` has ghost degree `0`. -/
theorem lift_mem_ghostGrading (t : Module.Dual k n ⊗[k] n) :
    TensorProduct.lift ((LinearMap.mul k _).compl₁₂ (CliffordAlgebra.ι Q ∘ₗ LinearMap.inr k _ n)
      (CliffordAlgebra.ι Q ∘ₗ LinearMap.inl k _ n)).flip t ∈ ghostGrading k n Q h₁ h₂ 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ y =>
    simpa using ghostGrading_mul_mem k n (ι_mem_ghostGrading k n y) (ι_dual_mem_ghostGrading k n φ)
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- Characterisation: `ic_x ∈ A^{-1}` (BD §7.13.2). -/
theorem classicalBRSTContraction_mem_grading [CommRing R] [Algebra k R] (x : n) :
    classicalBRSTContraction k n R x ∈ classicalBRSTGrading k n R (-1) :=
  ⟨⟨_, ι_mem_ghostGrading k n x⟩ ⊗ₜ 1, rfl⟩

/-- Characterisation: `Lie_x ∈ A^0` (BD §7.13.2). -/
theorem ClassicalBRSTData.lie_mem_grading [Module.Finite k n] [Module.Projective k n]
    [CommRing R] [Algebra k R] (D : ClassicalBRSTData k n R) (x : n) :
    D.lie x ∈ classicalBRSTGrading k n R 0 :=
  add_mem ⟨⟨_, lift_mem_ghostGrading k n _⟩ ⊗ₜ 1, rfl⟩
    ⟨⟨_, one_mem_ghostGrading k n⟩ ⊗ₜ D.lc x, rfl⟩

/-- Characterisation: `i_x ∈ A^{-1}` (BD §7.13.6). -/
theorem quantumBRSTContraction_mem_grading [Ring R] [Algebra k R] (x : n) :
    quantumBRSTContraction k n R x ∈ quantumBRSTGrading k n R (-1) :=
  ⟨⟨_, ι_mem_ghostGrading k n x⟩ ⊗ₜ 1, rfl⟩

/-- Characterisation: `Lie_x ∈ A^0` for `Lie` on `n` (BD §7.13.6). -/
theorem QuantumBRSTData.descendedLie_mem_grading [Module.Finite k n] [Module.Projective k n]
    [Ring R] [Algebra k R] (D : QuantumBRSTData k n R) (x : n) :
    D.descendedLie x ∈ quantumBRSTGrading k n R 0 :=
  add_mem ⟨⟨_, lift_mem_ghostGrading k n _⟩ ⊗ₜ 1, rfl⟩
    ⟨⟨_, one_mem_ghostGrading k n⟩ ⊗ₜ _, rfl⟩

section NDegree

/-- `a ∈ Cl_i` iff the `n`-degree coaction sends `a` to `a ⊗ Tⁱ`. -/
theorem mem_nDegreeGrading_iff (i : ℤ) (a : ExteriorAlgebra k (Module.Dual k n × n)) :
    a ∈ nDegreeGrading k n i ↔ nDegreeCoaction k n a = a ⊗ₜ LaurentPolynomial.T i := by
  simp [nDegreeGrading, sub_eq_zero]

/-- `Cl_i Cl_j ⊆ Cl_{i+j}`. -/
theorem nDegreeGrading_mul_mem {i j : ℤ} {a b : ExteriorAlgebra k (Module.Dual k n × n)}
    (ha : a ∈ nDegreeGrading k n i) (hb : b ∈ nDegreeGrading k n j) :
    a * b ∈ nDegreeGrading k n (i + j) := by
  rw [mem_nDegreeGrading_iff] at *
  rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, LaurentPolynomial.T_add]

/-- Test (fails under a wrong index): `φ ∈ n*` has `n`-degree `0`. -/
theorem ι_dual_mem_nDegreeGrading (φ : Module.Dual k n) :
    ExteriorAlgebra.ι k (φ, (0 : n)) ∈ nDegreeGrading k n 0 := by
  rw [mem_nDegreeGrading_iff, nDegreeCoaction, ExteriorAlgebra.lift_ι_apply]
  simp [← Prod.zero_eq_mk]

/-- `y ∈ n` has `n`-degree `1`. -/
theorem ι_mem_nDegreeGrading (y : n) :
    ExteriorAlgebra.ι k ((0 : Module.Dual k n), y) ∈ nDegreeGrading k n 1 := by
  rw [mem_nDegreeGrading_iff, nDegreeCoaction, ExteriorAlgebra.lift_ι_apply]
  simp [← Prod.zero_eq_mk]

/-- Characterisation: `ic_x ∈ A_(1)` (BD §7.13.2, `ic_n ⊂ A^{-1}_(1)`). -/
theorem classicalBRSTContraction_mem_nDegreeGrading [CommRing R] [Algebra k R] (x : n) :
    classicalBRSTContraction k n R x ∈ classicalBRSTNDegreeGrading k n R 1 :=
  ⟨⟨_, ι_mem_nDegreeGrading k n x⟩ ⊗ₜ 1, rfl⟩

/-- Characterisation: `a^c(x) = Σ [x, e_i] e^i ∈ Cl_1` (BD §7.13.2, `a^c : n → Cl^0_1`). -/
theorem classicalCliffordAd_mem_nDegreeGrading [Module.Finite k n] [Module.Projective k n]
    (x : n) : classicalCliffordAd k n x ∈ nDegreeGrading k n 1 := by
  rw [classicalCliffordAd]
  induction (dualTensorHomEquiv k n n).symm (ad k n x) using TensorProduct.induction_on with
  | zero => simp
  | tmul φ y =>
    simpa using nDegreeGrading_mul_mem k n (ι_mem_nDegreeGrading k n y)
      (ι_dual_mem_nDegreeGrading k n φ)
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- Test (fails under a wrong index): `1 ⊗ r ∈ A_(0)`, `R` has `n`-degree `0`. -/
theorem one_tmul_mem_classicalBRSTNDegreeGrading [CommRing R] [Algebra k R] (r : R) :
    (1 : ExteriorAlgebra k (Module.Dual k n × n)) ⊗ₜ r ∈ classicalBRSTNDegreeGrading k n R 0 :=
  ⟨⟨1, by rw [mem_nDegreeGrading_iff, map_one, LaurentPolynomial.T_zero]; rfl⟩ ⊗ₜ r, rfl⟩

end NDegree

end Grading

end BRST

section Heisenberg

/-- The Heisenberg Lie algebra `ℚ³`, `[(a, b, c), (a', b', c')] = (0, 0, ab' - a'b)`. -/
def Heis : Type := Fin 3 → ℚ

instance : AddCommGroup Heis := inferInstanceAs (AddCommGroup (Fin 3 → ℚ))

instance : Module ℚ Heis := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

/-- The Heisenberg bracket on `ℚ³`. -/
def heisBracket (u v : Fin 3 → ℚ) : Fin 3 → ℚ := ![0, 0, u 0 * v 1 - u 1 * v 0]

lemma heisBracket_add_left (u v w : Fin 3 → ℚ) :
    heisBracket (u + v) w = heisBracket u w + heisBracket v w := by
  funext i; fin_cases i <;> simp [heisBracket]; ring

lemma heisBracket_add_right (u v w : Fin 3 → ℚ) :
    heisBracket u (v + w) = heisBracket u v + heisBracket u w := by
  funext i; fin_cases i <;> simp [heisBracket]; ring

lemma heisBracket_self (u : Fin 3 → ℚ) : heisBracket u u = 0 := by
  funext i; fin_cases i <;> simp [heisBracket, mul_comm]

lemma heisBracket_leibniz (u v w : Fin 3 → ℚ) :
    heisBracket u (heisBracket v w) =
      heisBracket (heisBracket u v) w + heisBracket v (heisBracket u w) := by
  funext i; fin_cases i <;> simp [heisBracket]

lemma heisBracket_smul (c : ℚ) (u v : Fin 3 → ℚ) :
    heisBracket u (c • v) = c • heisBracket u v := by
  funext i; fin_cases i <;> simp [heisBracket]; ring

instance : Bracket Heis Heis := ⟨heisBracket⟩

instance : LieRing Heis where
  add_lie := heisBracket_add_left
  lie_add := heisBracket_add_right
  lie_self := heisBracket_self
  leibniz_lie := heisBracket_leibniz

instance : LieAlgebra ℚ Heis where
  lie_smul := heisBracket_smul

/-- Non-instance: the Heisenberg algebra is not abelian, `[e₁, e₂] = e₃ ≠ 0`. -/
theorem heis_not_isLieAbelian : ¬ IsLieAbelian Heis := by
  intro h
  have := congrFun (h.trivial (show Heis from Pi.single 0 1) (show Heis from Pi.single 1 1)) 2
  change heisBracket (Pi.single 0 1) (Pi.single 1 1) 2 = (0 : Fin 3 → ℚ) 2 at this
  simp [heisBracket] at this

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Quantum BRST data for the Heisenberg algebra `n` (non-abelian, nilpotent), with
`R = Cl_nᵐᵒᵖ` and `l(x, c) = -cᵒᵖ`: `l` is a Lie map because `c ↦ cᵒᵖ` reverses commutators, and
`l(1) = -1`. Then `Lie_ñ = c ⊗ 1 - 1 ⊗ cᵒᵖ` acts on `Cl_n` by the inner action `m ↦ [c, m]`
(`n^♭` is the non-split central extension, with `a(x) = Σ [x, e_i] e^i ≠ 0`).
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340. -/
def brstDataHeisenberg :
    QuantumBRSTData ℚ Heis (CliffordAlgebra (QuadraticForm.dualProd ℚ Heis))ᵐᵒᵖ where
  l :=
    { toLinearMap := -((MulOpposite.opLinearEquiv ℚ).toLinearMap ∘ₗ
        LinearMap.snd ℚ Heis _ ∘ₗ (brstFlat ℚ Heis).incl.toLinearMap)
      map_lie' := by
        intro a b
        change -MulOpposite.op (a.1.2 * b.1.2 - b.1.2 * a.1.2) =
          -MulOpposite.op a.1.2 * -MulOpposite.op b.1.2 -
            -MulOpposite.op b.1.2 * -MulOpposite.op a.1.2
        rw [neg_mul_neg, neg_mul_neg, MulOpposite.op_sub, MulOpposite.op_mul,
          MulOpposite.op_mul, neg_sub] }
  l_one _ := rfl

end Heisenberg

end ActionsSanity
