import Canon.Algebra.Vertex.FieldTheory.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Regular.SMul
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.Ideal.Quotient.Operations

open Function VertexOperator

noncomputable section

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (ℏ : R)

/-- The `a ∈ M` with `μ(a, b) ∈ ℏM` for all `b` (for the commutator: the lifts of `Z(A ⧸ ℏA)`).
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §8.4, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.1, p. 246, prose.
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
def centralModSMul (μ : M →ₗ[R] M →ₗ[R] M) : Submodule R M where
  carrier := {a | ∀ b, μ a b ∈ range (lsmul R M ℏ)}
  add_mem' {a a'} ha ha' b := by rw [map_add, add_apply]; exact add_mem (ha b) (ha' b)
  zero_mem' b := by rw [map_zero, zero_apply]; exact zero_mem _
  smul_mem' c a ha b := by rw [map_smul, smul_apply]; exact Submodule.smul_mem _ c (ha b)

variable {ℏ} (hℏ : IsSMulRegular M ℏ)

/-- The `ℏ`-divided operation `b ↦ μ(a, b)/ℏ` of `a ∈ centralModSMul ℏ μ` (inverting `ℏ • ·`).
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §8.4, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.1, p. 246, prose.
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
def dividedLeft {μ : M →ₗ[R] M →ₗ[R] M} (a : centralModSMul ℏ μ) : M →ₗ[R] M :=
  (LinearEquiv.ofInjective (lsmul R M ℏ) hℏ).symm.toLinearMap ∘ₗ codRestrict _ (μ a) a.2

/-- `ℏ · (μ(a, b)/ℏ) = μ(a, b)`.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §8.4, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.1, p. 246, prose.
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
@[simp] theorem smul_dividedLeft {μ : M →ₗ[R] M →ₗ[R] M} (a : centralModSMul ℏ μ) (b : M) :
    ℏ • dividedLeft hℏ a b = μ a b :=
  LinearEquiv.ofInjective_symm_apply (f := lsmul R M ℏ) (h := hℏ) (codRestrict _ (μ a) a.2 b)

end LinearMap

namespace VertexAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (𝒱 : VertexAlgebra R V)

/-- The `n`-product `(a, b) ↦ a_(n) b = (Y a)[[n]] b` of a vertex algebra, as a bilinear map.
See more: Frenkel, Langlands correspondence for loop groups, p. 229, prose.
Catalogue: rt-con-vertex-poisson-structure-z-beta-0-center. -/
def nProduct (n : ℤ) : V →ₗ[R] V →ₗ[R] V :=
  LinearMap.proj n ∘ₗ ncoeff ∘ₗ 𝒱.Y

variable (ℏ : R)

/-- The centre `z ⊆ V/ℏV` of the fibre at `ℏ = 0`: the classes of the `b ∈ V` with `a_(n) b ∈ ℏV`
for all `a ∈ V` and `n ≥ 0` (`Z(V/ℏV)` in the convention of `VertexAlgebra.center`).
See more: Frenkel, Langlands correspondence for loop groups, p. 229, prose.
Catalogue: rt-con-vertex-poisson-structure-z-beta-0-center. -/
def fiberCenter : Submodule R (V ⧸ LinearMap.range (LinearMap.lsmul R V ℏ)) :=
  (⨅ n : ℕ, LinearMap.centralModSMul ℏ (𝒱.nProduct n).flip).map (Submodule.mkQ _)

/-- A chosen lift `b̃ ∈ V` of an element `B` of the centre `z ⊆ V/ℏV`.
See more: Frenkel, Langlands correspondence for loop groups, p. 229, prose.
Catalogue: rt-con-vertex-poisson-structure-z-beta-0-center. -/
def fiberCenterLift (B : 𝒱.fiberCenter ℏ) :
    ↥(⨅ n : ℕ, LinearMap.centralModSMul ℏ (𝒱.nProduct n).flip) :=
  ⟨(Submodule.mem_map.1 B.2).choose, (Submodule.mem_map.1 B.2).choose_spec.1⟩

variable {ℏ} (hℏ : IsSMulRegular V ℏ)

/-- The vertex Poisson brackets `{A_(n) B} = (a_(n) b̃)/ℏ mod ℏ`, `n ≥ 0`, on the centre `z ⊆ V/ℏV`
of the fibre of a family of vertex algebras (`z(ĝ)_{β₀}` for `V_{κ_c+ℏβ₀}(𝔤)`): `a` is any lift of
`A` (the map descends to `V/ℏV`), `b̃` the chosen lift of `B`.
See more: Frenkel, Langlands correspondence for loop groups, p. 229, prose.
Catalogue: rt-con-vertex-poisson-structure-z-beta-0-center. -/
def vertexPoissonNProduct (n : ℕ) (A B : 𝒱.fiberCenter ℏ) :
    V ⧸ LinearMap.range (LinearMap.lsmul R V ℏ) :=
  Submodule.mapQ _ _ (LinearMap.dividedLeft hℏ (μ := (𝒱.nProduct n).flip)
      ⟨𝒱.fiberCenterLift ℏ B, (Submodule.mem_iInf _).1 (𝒱.fiberCenterLift ℏ B).2 n⟩)
    (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
      rw [Submodule.mem_comap, LinearMap.lsmul_apply, map_smul]
      exact LinearMap.mem_range.2 ⟨_, LinearMap.lsmul_apply _ _⟩)
    (A : V ⧸ LinearMap.range (LinearMap.lsmul R V ℏ))

end VertexAlgebra

namespace Algebra

variable {R : Type*} [CommRing R] (ℏ : R) (A : Type*) [Ring A] [Algebra R A]

/-- The two-sided ideal `ℏA` of an `R`-algebra `A`; `A ⧸ ℏA` is the fibre at `ℏ = 0`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
def deformationIdeal : Ideal A where
  carrier := {x | ∃ y, ℏ • y = x}
  add_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩; exact ⟨y + y', smul_add ℏ y y'⟩
  zero_mem' := ⟨0, smul_zero ℏ⟩
  smul_mem' c := by rintro _ ⟨y, rfl⟩; exact ⟨c * y, (mul_smul_comm ℏ c y).symm⟩

/-- Membership in `ℏA` is membership in the range of `ℏ • ·`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
theorem mem_deformationIdeal {x : A} :
    x ∈ deformationIdeal ℏ A ↔ x ∈ LinearMap.range (LinearMap.lsmul R A ℏ) :=
  (LinearMap.mem_range (f := LinearMap.lsmul R A ℏ)).symm

/-- `ℏA` is a two-sided ideal, so the fibre `A ⧸ ℏA` is a ring.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
instance : (deformationIdeal ℏ A).IsTwoSided where
  mul_mem_of_left b := by rintro ⟨y, rfl⟩; exact ⟨y * b, (smul_mul_assoc ℏ y b).symm⟩

variable (R) in
/-- The `R`-derivations `D(xy) = D(x) y + x D(y)` of a possibly noncommutative `R`-algebra `B`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
def derivationSubmodule (B : Type*) [Ring B] [Algebra R B] : Submodule R (Module.End R B) where
  carrier := {D | ∀ x y, D (x * y) = D x * y + x * D y}
  add_mem' {D D'} hD hD' x y := by
    simp only [LinearMap.add_apply, hD x y, hD' x y, add_mul, mul_add]; abel
  zero_mem' x y := by simp only [LinearMap.zero_apply, zero_mul, mul_zero, add_zero]
  smul_mem' c D hD x y := by
    simp only [LinearMap.smul_apply, hD x y, smul_add, smul_mul_assoc, mul_smul_comm]

variable (R) in
/-- The derivations `Der(B)` as a type, the `R`-module `derivationSubmodule R B`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
abbrev Derivations (B : Type*) [Ring B] [Algebra R B] : Type _ := derivationSubmodule R B

/-- The additive group of `Der(B)`, given explicitly as `Submodule.addCommGroup`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
instance (B : Type*) [Ring B] [Algebra R B] : AddCommGroup (Derivations R B) :=
  Submodule.addCommGroup _

/-- The `R`-module `Der(B)`, given explicitly as `Submodule.module`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
instance (B : Type*) [Ring B] [Algebra R B] : Module R (Derivations R B) :=
  Submodule.module _

variable (R) in
/-- The inner derivations `[y, -]`, `y ∈ B`: an `R`-submodule of `Der(B)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
def innerDerivations (B : Type*) [Ring B] [Algebra R B] : Submodule R (Derivations R B) where
  carrier := {D | ∃ y, (D : Module.End R B) = (LinearMap.mul R B - (LinearMap.mul R B).flip) y}
  add_mem' := by
    rintro _ _ ⟨y, hy⟩ ⟨y', hy'⟩
    exact ⟨y + y', by simp only [Submodule.coe_add, hy, hy', map_add]⟩
  zero_mem' := ⟨0, by simp only [ZeroMemClass.coe_zero, map_zero]⟩
  smul_mem' c := by
    rintro _ ⟨y, hy⟩
    exact ⟨c • y, by simp only [Submodule.coe_smul, hy, map_smul]⟩

variable (R) in
/-- The outer derivations `Der^out(B) = Der(B) ⧸ Inn(B)`, the quotient `R`-module.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
abbrev OuterDerivation (B : Type*) [Ring B] [Algebra R B] : Type _ :=
  Derivations R B ⧸ innerDerivations R B

variable {ℏ A} (hℏ : IsSMulRegular A ℏ)

/-- For `a ∈ A` central modulo `ℏ`, the derivation `b ↦ [a, b]/ℏ mod ℏ` of `A ⧸ ℏA`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
def fiberDerivation
    (a : LinearMap.centralModSMul ℏ (LinearMap.mul R A - (LinearMap.mul R A).flip)) :
    Derivations R (A ⧸ deformationIdeal ℏ A) :=
  ⟨((deformationIdeal ℏ A).restrictScalars R).liftQ
      ((Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ LinearMap.dividedLeft hℏ a) (fun x hx ↦ by
        obtain ⟨y, rfl⟩ := (Submodule.restrictScalars_mem _ _ _).1 hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact ⟨_, rfl⟩) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (deformationIdeal ℏ A)).symm.toLinearMap,
  fun x y ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul (Ideal.Quotient.mk _) x y]
    change Ideal.Quotient.mk _ (LinearMap.dividedLeft hℏ a (x * y)) =
      Ideal.Quotient.mk _ (LinearMap.dividedLeft hℏ a x) * Ideal.Quotient.mk _ y +
        Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ (LinearMap.dividedLeft hℏ a y)
    rw [← map_mul, ← map_mul, ← map_add]
    refine congrArg _ (hℏ ?_)
    dsimp only
    rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, LinearMap.smul_dividedLeft,
      LinearMap.smul_dividedLeft, LinearMap.smul_dividedLeft]
    simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply, mul_sub, sub_mul,
      mul_assoc]
    abel⟩

/-- A lift to `A` of a central element of `A ⧸ ℏA`; it is central modulo `ℏ`.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §8.4, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.1, p. 246, prose.
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
def centralLift (z : Subalgebra.center R (A ⧸ deformationIdeal ℏ A)) :
    LinearMap.centralModSMul ℏ (LinearMap.mul R A - (LinearMap.mul R A).flip) :=
  ⟨surjInv Ideal.Quotient.mk_surjective (z : A ⧸ deformationIdeal ℏ A), fun b ↦ by
    rw [← mem_deformationIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
    simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply, map_sub, map_mul,
      surjInv_eq Ideal.Quotient.mk_surjective, Subalgebra.mem_center_iff.1 z.2, sub_self]⟩

/-- The Poisson bracket on `Z(A ⧸ ℏA)`: `{z, w} = [z̃, w̃]/ℏ mod ℏ` for lifts `z̃, w̃`;
it is central.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §8.4, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.1, p. 246, prose.
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
def deformationPoissonBracket (z w : Subalgebra.center R (A ⧸ deformationIdeal ℏ A)) :
    Subalgebra.center R (A ⧸ deformationIdeal ℏ A) :=
  ⟨(fiberDerivation hℏ (centralLift z) : Module.End R _) w, Subalgebra.mem_center_iff.2 fun b ↦ by
    generalize fiberDerivation hℏ (centralLift z) = D
    obtain ⟨D, hD⟩ := D
    have hD' : ∀ x y, D (x * y) = D x * y + x * D y := hD
    have hw := Subalgebra.mem_center_iff.1 w.2
    have h := (hD' w b).symm.trans ((congrArg D (hw b)).symm.trans (hD' b w))
    rw [hw (D b), add_comm ((w : A ⧸ deformationIdeal ℏ A) * D b)] at h
    exact (add_right_cancel h).symm⟩

/-- The map `Z(A ⧸ ℏA) → Der^out(A ⧸ ℏA)`, `z ↦ [b ↦ [z̃, b̃]/ℏ mod ℏ]`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §7.4, prose.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
def outerDerivationOfCenter (z : Subalgebra.center R (A ⧸ deformationIdeal ℏ A)) :
    OuterDerivation R (A ⧸ deformationIdeal ℏ A) :=
  Submodule.Quotient.mk (fiberDerivation hℏ (centralLift z))

end Algebra
