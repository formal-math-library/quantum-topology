import Canon.AlgebraicGeometry.IndCoh.Convolution
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

universe u v w v₁ u₁ v₂ u₂

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite TensorProduct

namespace MulAction

variable (G Z : Type*) [Group G] [CommGroup Z]

/-- Inverting the `G`-factor only, `(g, z) ↦ (g⁻¹, z)`, is an isomorphism `(G × Z)ᵐᵒᵖ ≃* G × Z`.
This is how right `G × G_gr`-actions become left ones.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, eq. (2.12).
Catalogue: rt-not-equivalence-between-left-right-g-x-g-gr-spaces. -/
def gradedOpEquiv : (G × Z)ᵐᵒᵖ ≃* G × Z where
  toFun x := ((MulOpposite.unop x).1⁻¹, (MulOpposite.unop x).2)
  invFun y := MulOpposite.op (y.1⁻¹, y.2)
  left_inv x := by simp only [inv_inv, Prod.mk.eta, MulOpposite.op_unop]
  right_inv y := by simp only [MulOpposite.unop_op, inv_inv, Prod.mk.eta]
  map_mul' x y := by
    ext
    · simp only [MulOpposite.unop_mul, Prod.fst_mul, mul_inv_rev, Prod.mk_mul_mk]
    · simp only [MulOpposite.unop_mul, Prod.snd_mul, mul_comm, Prod.mk_mul_mk]

/-- The left `G × G_gr`-action `(g, z) • m = m · (g⁻¹, z)` obtained from a right action (§11 writes
`Ǧ × G_gr` acting on `M̌` on the left this way).
See more: ben-zvi-sakellaridis-venkatesh-relative, §11, unnumbered (opening remark).
Catalogue: rt-not-left-action-convention-ggr-action-m-11. -/
@[instance_reducible]
def gradedLeftOfRight (M : Type*) [MulAction (G × Z)ᵐᵒᵖ M] : MulAction (G × Z) M :=
  compHom M (gradedOpEquiv G Z).symm.toMonoidHom

/-- The left action on functions on `M` induced by a right `G × G_gr`-action on `M` (automorphic
side): `((g, z) f)(m) = f(m · (g, z⁻¹))`, the standard `f ↦ f ∘ γ⁻¹` for the left action of (2.12).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, eq. (2.13).
Catalogue: rt-not-convention-automorphic-actions-right-spectral-actions-left. -/
@[instance_reducible]
def gradedFunctionAction (M R : Type*) [MulAction (G × Z)ᵐᵒᵖ M] : MulAction (G × Z) (M → R) :=
  letI := gradedLeftOfRight G Z M
  arrowAction

/-- Families `ι → X` up to simultaneous action of `Γ` (conjugation, or automorphisms of `G^∨`).
Two families ⸢correspond⸣ when they are equal here.
See more: ginzburg-perverse-loop-group, Remark 1.6.4.
Catalogue: rt-not-convention-correspond-up-simultaneous-conjugation. -/
abbrev SimultaneousOrbits (Γ X ι : Type*) [Group Γ] [MulAction Γ X] : Type _ :=
  Quotient (orbitRel Γ (ι → X))

end MulAction

/-- Left and right `G × G_gr`-objects of `V` are equivalent: the `G`-action is inverted and the
`G_gr`-action is kept.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, eq. (2.12).
Catalogue: rt-not-equivalence-between-left-right-g-x-g-gr-spaces. -/
def Action.leftRightGradedEquiv (V : Type*) [Category V] (G Z : Type*) [Group G] [CommGroup Z] :
    Action V (G × Z) ≌ Action V (G × Z)ᵐᵒᵖ :=
  Action.resEquiv V (MulAction.gradedOpEquiv G Z)

namespace AlgebraicGeometry.IndCohPullPush

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {𝒟 : Type u₂}
  [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] {W : MorphismProperty C} (P : IndCohPullPush C 𝒟 W)

/-- `Av^{left}_K = act_* pr₂^!` for a left action `act : K × X → X`, which averages the left action.
See more: bezrukavnikov-two-realizations-affine-hecke, §2.1, unnumbered.
Catalogue: rt-not-left-right-averaging-notation-av-left-i0-av-right-i0. -/
def averageLeft {K X : C} (act : K ⊗ X ⟶ X) (h : W act) :
    P.shriek.obj (op X) ⟶ P.shriek.obj (op X) :=
  P.shriek.map (snd K X).op ≫ P.push act h

/-- `Av^{right}_K = act_* pr₁^!` for a right action `act : X × K → X`, which averages the right
action.
See more: bezrukavnikov-two-realizations-affine-hecke, §2.1, unnumbered.
Catalogue: rt-not-left-right-averaging-notation-av-left-i0-av-right-i0. -/
def averageRight {K X : C} (act : X ⊗ K ⟶ X) (h : W act) :
    P.shriek.obj (op X) ⟶ P.shriek.obj (op X) :=
  P.shriek.map (fst X K).op ≫ P.push act h

end AlgebraicGeometry.IndCohPullPush

/-- `L₀ = -t ∂_t ∈ Der O`, `O = k⟦t⟧`.
See more: beilinson-drinfeld-hitchin, §3.8.16, unnumbered.
Catalogue: rt-not-v-0-l0-invariants-der-o-module. -/
def PowerSeries.lZero (k : Type*) [CommRing k] : Derivation k (PowerSeries k) (PowerSeries k) :=
  -((PowerSeries.X : PowerSeries k) • PowerSeries.derivative k)

/-- `V⁰ = {v ∈ V | L₀ v = 0}` for a `Der O`-module `V`.
See more: beilinson-drinfeld-hitchin, §3.8.16, unnumbered.
Catalogue: rt-not-v-0-l0-invariants-der-o-module. -/
def LieModule.lZeroInvariants (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [LieRingModule (Derivation k (PowerSeries k) (PowerSeries k)) V]
    [LieModule k (Derivation k (PowerSeries k) (PowerSeries k)) V] : Submodule k V :=
  LinearMap.ker (LieModule.toEnd k _ V (PowerSeries.lZero k))

/-- The shape of the algebra `p_*^{IndCoh}(ω_G^∧)` of distributions at the unit of a group DG
scheme `G → Z`. Its data are a coreflective property `supported` of a category `IG` with
coreflection `F ↦ F^∧`, a functor `push : IG ⥤ IZ`, an object `omega` and an arbitrary monoid
structure `mon` on `push (omega^∧)`. The structure has no group `G`, no base `Z` and no group law,
so here `mon` is unconstrained. The source's object, with `mon` derived from the group law, is
`DistributionsAtUnit.ofHopfAlgebra` (affine `G` over a field).
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
structure AlgebraicGeometry.DistributionsAtUnit (IG : Type u₁) [Category.{v₁} IG] (IZ : Type u₂)
    [Category.{v₂} IZ] [MonoidalCategory IZ] where
  /-- `IndCoh(G)_Z`: the objects of `IndCoh(G)` supported on `Z`, as an `ObjectProperty`. -/
  supported : ObjectProperty IG
  /-- `F ↦ F^∧`. -/
  completion : IG ⥤ supported.FullSubcategory
  /-- The embedding `IndCoh(G)_Z ↪ IndCoh(G)` is left adjoint to `F ↦ F^∧`. -/
  adj : supported.ι ⊣ completion
  /-- `p_*^{IndCoh}`. -/
  push : IG ⥤ IZ
  /-- `ω_G`. -/
  omega : IG
  /-- An associative algebra structure on `p_*(ω_G^∧)`, unconstrained here (`ofHopfAlgebra`
  derives it from the group law). -/
  mon : MonObj (push.obj (completion.obj omega).obj)

/-- The object `push (omega^∧)` with its monoid structure `mon`, as an algebra object of `IZ`.
For `ofHopfAlgebra k A` it is `Dist(G)` with the convolution product.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def AlgebraicGeometry.DistributionsAtUnit.algebra {IG : Type u₁} [Category.{v₁} IG] {IZ : Type u₂}
    [Category.{v₂} IZ] [MonoidalCategory IZ] (D : DistributionsAtUnit IG IZ) : Mon IZ :=
  { X := D.push.obj (D.completion.obj D.omega).obj, mon := D.mon }

namespace AlgebraicGeometry.DistributionsAtUnit

section Torsion

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- `Γ_I(M)`, the `I`-power torsion of an `R`-module `M`: the sections set-theoretically supported
on `V(I)`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def idealTorsion (M : Type*) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {m | ∃ n : ℕ, ∀ a ∈ I ^ n, a • m = 0}
  zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, fun c hc => ?_⟩
    rw [smul_add, hm c (Ideal.pow_le_pow_right (Nat.le_add_right m n) hc),
      hn c (Ideal.pow_le_pow_right (Nat.le_add_left n m) hc), add_zero]
  smul_mem' := by
    rintro c m ⟨n, hn⟩
    exact ⟨n, fun a ha => by rw [smul_comm, hn a ha, smul_zero]⟩

/-- The `I`-power torsion modules, the modules set-theoretically supported on `V(I)`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def idealSupported : ObjectProperty (ModuleCat.{v} R) :=
  fun M => ∀ m : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • m = 0

/-- `F ↦ Γ_I(F)` as an endofunctor of `R`-modules.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def idealGammaObj : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (idealTorsion I M)
  map f := ModuleCat.ofHom
    (f.hom.restrict fun _ ⟨n, hn⟩ => ⟨n, fun a ha => by rw [← map_smul, hn a ha, map_zero]⟩)

/-- `F ↦ F^∧ = Γ_I(F)`, valued in the `I`-power torsion modules.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def idealGamma : ModuleCat.{v} R ⥤ (idealSupported.{u, v} I).FullSubcategory :=
  (idealSupported I).lift (idealGammaObj I) fun _ m => by
    obtain ⟨n, hn⟩ := m.2
    exact ⟨n, fun a ha => Subtype.ext (hn a ha)⟩

/-- The embedding of the `I`-power torsion modules is left adjoint to `Γ_I`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def idealGammaAdj : (idealSupported.{u, v} I).ι ⊣ idealGamma I :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun S => ObjectProperty.homMk (ModuleCat.ofHom
            (LinearMap.codRestrict (idealTorsion I S.obj) LinearMap.id fun m => S.property m)) }
      counit :=
        { app := fun M => ModuleCat.ofHom (idealTorsion I M).subtype } }

end Torsion

section Hopf

open Algebra.TensorProduct

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

/-- The augmentation ideal `I = ker ε` of a Hopf algebra `A = O(G)`, the ideal of the unit section.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def augmentationIdeal : Ideal A := RingHom.ker (Bialgebra.counitAlgHom k A)

/-- `Dist(G)`: the functionals on `A = O(G)` vanishing on a power of `I` (supported at the unit),
a subalgebra of the convolution algebra `A* = Hom_k(A, k)` with product dual to `Δ` and unit `ε`
(closed under the product since `Δ(I^N) ⊆ Σ_{i+j=N} I^i ⊗ I^j`).
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def distSubalgebra : Subalgebra k (WithConv (A →ₗ[k] k)) where
  carrier := {φ | ∃ n : ℕ, ∀ a ∈ augmentationIdeal k A ^ n, φ a = 0}
  mul_mem' := by
    rintro φ ψ ⟨m, hφ⟩ ⟨n, hψ⟩
    refine ⟨m + n, fun a ha => ?_⟩
    have hclosure : ∀ N : ℕ,
        Ideal.map (Bialgebra.comulAlgHom k A) (augmentationIdeal k A ^ N) ≤
          (Finset.range (N + 1)).sup fun i =>
            Ideal.map (includeLeft : A →ₐ[k] A ⊗[k] A) (augmentationIdeal k A ^ i) *
              Ideal.map (includeRight : A →ₐ[k] A ⊗[k] A) (augmentationIdeal k A ^ (N - i)) := by
      intro N
      have hsub : ∀ x : A, x - algebraMap k A (Coalgebra.counit x) ∈ augmentationIdeal k A :=
        fun x => by
        rw [augmentationIdeal, RingHom.mem_ker, map_sub, Bialgebra.counitAlgHom_apply,
          AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      set I := augmentationIdeal k A
      set J₁ : Ideal (A ⊗[k] A) := Ideal.map (includeLeft : A →ₐ[k] A ⊗[k] A) I
      set J₂ : Ideal (A ⊗[k] A) := Ideal.map (includeRight : A →ₐ[k] A ⊗[k] A) I
      have hL : ∀ z : A ⊗[k] A, z - 1 ⊗ₜ[k] (TensorProduct.lid k A
          (Coalgebra.counit.rTensor A z)) ∈ J₁ := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero, sub_zero, zero_mem]
        | tmul x y =>
          rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one, ← TensorProduct.sub_tmul]
          have : (x - algebraMap k A (Coalgebra.counit x)) ⊗ₜ[k] y =
              (includeLeft : A →ₐ[k] A ⊗[k] A)
                (x - algebraMap k A (Coalgebra.counit x)) *
                (1 ⊗ₜ[k] y) := by
            rw [includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul]
          rw [this]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hsub x))
        | add z w hz hw =>
          rw [map_add, map_add, TensorProduct.tmul_add, add_sub_add_comm]
          exact add_mem hz hw
      have h1 : Ideal.map (Bialgebra.comulAlgHom k A) I ≤ J₁ ⊔ J₂ := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        have h := hL (Coalgebra.comul a)
        rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at h
        rw [Ideal.mem_comap, Bialgebra.comulAlgHom_apply, ← sub_add_cancel (Coalgebra.comul a)
          (1 ⊗ₜ[k] a)]
        exact add_mem (Ideal.mem_sup_left h) (Ideal.mem_sup_right (Ideal.mem_map_of_mem
          Algebra.TensorProduct.includeRight ha))
      rw [Ideal.map_pow]
      refine (Ideal.pow_right_mono h1 N).trans ?_
      rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
      refine Finset.sup_mono_fun fun i _ => ?_
      rw [Ideal.map_pow, Ideal.map_pow]
      exact Ideal.mul_le_left
    let K : Ideal (A ⊗[k] A) :=
      { carrier := {z | ∀ w, LinearMap.mul' k k (TensorProduct.map φ.ofConv ψ.ofConv (z * w)) = 0}
        add_mem' := fun hz hz' w => by rw [add_mul, map_add, map_add, hz, hz', add_zero]
        zero_mem' := fun w => by rw [zero_mul, map_zero, map_zero]
        smul_mem' := fun c z hz w => by rw [smul_eq_mul, mul_comm c z, mul_assoc]; exact hz _ }
    have hK₁ : ∀ i, m ≤ i →
        Ideal.map (includeLeft : A →ₐ[k] A ⊗[k] A) (augmentationIdeal k A ^ i) ≤ K := by
      intro i hi
      rw [Ideal.map_le_iff_le_comap]
      intro x hx w
      induction w using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, map_zero]
      | tmul b c =>
        rw [includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, TensorProduct.map_tmul, LinearMap.mul'_apply,
          hφ _ (Ideal.pow_le_pow_right hi (Ideal.mul_mem_right _ _ hx)), zero_mul]
      | add w w' hw hw' => rw [mul_add, map_add, map_add, hw, hw', add_zero]
    have hK₂ : ∀ j, n ≤ j →
        Ideal.map (includeRight : A →ₐ[k] A ⊗[k] A) (augmentationIdeal k A ^ j) ≤ K := by
      intro j hj
      rw [Ideal.map_le_iff_le_comap]
      intro x hx w
      induction w using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, map_zero]
      | tmul b c =>
        rw [includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, TensorProduct.map_tmul, LinearMap.mul'_apply,
          hψ _ (Ideal.pow_le_pow_right hj (Ideal.mul_mem_right _ _ hx)), mul_zero]
      | add w w' hw hw' => rw [mul_add, map_add, map_add, hw, hw', add_zero]
    have hle : Ideal.map (Bialgebra.comulAlgHom k A) (augmentationIdeal k A ^ (m + n)) ≤ K := by
      refine (hclosure (m + n)).trans (Finset.sup_le fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rcases le_or_gt m i with h | h
      · exact Ideal.mul_le_left.trans (hK₁ i h)
      · exact Ideal.mul_le_right.trans (hK₂ _ (by omega))
    have := hle (Ideal.mem_map_of_mem _ ha) 1
    rwa [mul_one, Bialgebra.comulAlgHom_apply] at this
  add_mem' := by
    rintro φ ψ ⟨m, hφ⟩ ⟨n, hψ⟩
    refine ⟨m + n, fun a ha => ?_⟩
    change φ.ofConv a + ψ.ofConv a = 0
    rw [show φ.ofConv a = 0 from hφ a (Ideal.pow_le_pow_right (Nat.le_add_right m n) ha),
      show ψ.ofConv a = 0 from hψ a (Ideal.pow_le_pow_right (Nat.le_add_left n m) ha), add_zero]
  algebraMap_mem' c := ⟨1, fun a ha => by
    rw [pow_one, augmentationIdeal, RingHom.mem_ker, Bialgebra.counitAlgHom_apply] at ha
    rw [LinearMap.convAlgebraMap_apply, ha, map_zero, smul_zero]⟩

/-- The linear dual `A* = Hom_k(A, k)`, an `A`-module by `(a f)(x) = f(a x)`: the heart-model
stand-in for `ω_G`. It equals `ω_G = p^! k` when `G` is finite (`A` finite-dimensional). In general
it is not `ω_G` (for `𝔾_a`, `ω_G ≅ k[t] dt` while `A* ≅ k⟦s⟧`), but `Γ_I(A*) = Dist(G) ≅ p_*(ω_G^∧)`
by local duality, whereas the honest `ω_G` would complete to `0` under the underived `Γ_I`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def DualModule : Type u := A →ₗ[k] k

/-- The additive group of `A*`, that of `Hom_k(A, k)`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
instance : AddCommGroup (DualModule k A) := inferInstanceAs (AddCommGroup (A →ₗ[k] k))

/-- The `A`-module structure `(a f)(x) = f(a x)` of `A*`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
instance : Module A (DualModule k A) where
  smul a f := (show A →ₗ[k] k from f) ∘ₗ LinearMap.mulLeft k a
  one_smul f := LinearMap.ext fun x => by
    change (show A →ₗ[k] k from f) (1 * x) = _; rw [one_mul]
  mul_smul a b f := LinearMap.ext fun x => by
    change (show A →ₗ[k] k from f) (a * b * x) = (show A →ₗ[k] k from f) (b * (a * x))
    rw [mul_comm a b, mul_assoc]
  smul_zero a := rfl
  smul_add a f g := rfl
  add_smul a b f := LinearMap.ext fun x => by
    change (show A →ₗ[k] k from f) ((a + b) * x) =
      (show A →ₗ[k] k from f) (a * x) + (show A →ₗ[k] k from f) (b * x)
    rw [add_mul, map_add]
  zero_smul f := LinearMap.ext fun x => by
    change (show A →ₗ[k] k from f) (0 * x) = 0; rw [zero_mul, map_zero]

/-- `Dist(G) ≃ p_*(ω_G^∧) = Γ_I(A*)` as `k`-vector spaces, `φ ↦ φ`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def distEquiv : distSubalgebra k A ≃ₗ[k] (ModuleCat.restrictScalars (algebraMap k A)).obj
    ((idealGamma (augmentationIdeal k A)).obj (ModuleCat.of A (DualModule k A))).obj where
  toFun φ := (⟨(φ.1.ofConv : DualModule k A), by
      obtain ⟨n, hn⟩ := φ.2
      exact ⟨n, fun a ha => LinearMap.ext fun x => hn _ (Ideal.mul_mem_right x _ ha)⟩⟩ :
    idealTorsion (augmentationIdeal k A) (DualModule k A))
  invFun t := ⟨WithConv.toConv (show A →ₗ[k] k from
      (show idealTorsion (augmentationIdeal k A) (DualModule k A) from t).1), by
    obtain ⟨n, hn⟩ := (show idealTorsion (augmentationIdeal k A) (DualModule k A) from t).2
    refine ⟨n, fun a ha => ?_⟩
    have h := LinearMap.congr_fun (hn a ha) 1
    rw [← mul_one a]
    exact h⟩
  map_add' _ _ := rfl
  map_smul' c φ := Subtype.ext (LinearMap.ext fun x => by
    change (c • φ.1).ofConv x = φ.1.ofConv (algebraMap k A c * x)
    rw [← Algebra.smul_def, map_smul]; rfl)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Dist(G) ≅ p_*(ω_G^∧)` in `Vect_k`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def distIso : ModuleCat.of k (distSubalgebra k A) ≅ (ModuleCat.restrictScalars (algebraMap k A)).obj
    ((idealGamma (augmentationIdeal k A)).obj (ModuleCat.of A (DualModule k A))).obj :=
  (distEquiv k A).toModuleIso

/-- The algebra `p_*^{IndCoh}(ω_G^∧)` of distributions at the unit of an affine group scheme
`G = Spec A` over a field `k` (`A` a commutative Hopf `k`-algebra), in the heart model of
`IndCoh`: `IndCoh(G)` is `A`-modules, `IndCoh(G)_Z` the `I`-power torsion modules for the
augmentation ideal `I = ker ε`, `F^∧ = Γ_I(F)` (right adjoint to the embedding), `p_*` restriction
of scalars to `k`, and `omega` the linear dual `A* = Hom_k(A, k)`, the heart-model stand-in for
`ω_G`: `A* = ω_G = p^! k` when `G` is finite (`A` finite-dimensional), and in general
`Γ_I(A*) = Dist(G) ≅ p_*(ω_G^∧)` by local duality, while the honest `ω_G` would complete to `0`
under the underived `Γ_I`. The algebra structure `mon` is derived from the group law: it is the
convolution `(μ ν)(a) = (μ ⊗ ν)(Δ a)` on `Γ_I(A*)` with unit `ε`, transported along `distEquiv`.
See more: arinkin-gaitsgory-singular-support, §G.1.4, unnumbered.
Catalogue: rt-con-associative-algebra-p-indcoh-distributions-identity. -/
def ofHopfAlgebra : DistributionsAtUnit (ModuleCat.{u} A) (ModuleCat.{u} k) where
  supported := idealSupported (augmentationIdeal k A)
  completion := idealGamma (augmentationIdeal k A)
  adj := idealGammaAdj (augmentationIdeal k A)
  push := ModuleCat.restrictScalars (algebraMap k A)
  omega := ModuleCat.of A (DualModule k A)
  mon :=
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k (distSubalgebra k A))
    MonObj.ofIso (distIso k A)

end Hopf

end AlgebraicGeometry.DistributionsAtUnit

namespace LieAlgebra

variable (k n R : Type*) [CommRing k] [LieRing n] [LieAlgebra k n]

/-- The ghost `ℤ`-grading of a Clifford algebra on `n* ⊕ n` in which `n*` and `n` are isotropic,
as a coaction of `k[T, T⁻¹]`: `ι(φ, y) ↦ ι(φ, 0) ⊗ T + ι(0, y) ⊗ T⁻¹`, so `n*` has degree `1` and
`n` degree `-1`. It is an algebra map because the relations `v² = Q(v)` are homogeneous.
See more: beilinson-drinfeld-hitchin, §7.13.1, p. 336.
Catalogue: rt-con-brst-construction, rt-con-brst-construction-2. -/
def ghostCoaction (Q : QuadraticForm k (Module.Dual k n × n)) (h₁ : ∀ φ, Q (φ, 0) = 0)
    (h₂ : ∀ y, Q (0, y) = 0) :
    CliffordAlgebra Q →ₐ[k] CliffordAlgebra Q ⊗[k] LaurentPolynomial k :=
  CliffordAlgebra.lift Q ⟨(TensorProduct.mk k _ _).flip (LaurentPolynomial.T 1) ∘ₗ
      CliffordAlgebra.ι Q ∘ₗ LinearMap.inl k _ n ∘ₗ LinearMap.fst k _ n +
    (TensorProduct.mk k _ _).flip (LaurentPolynomial.T (-1)) ∘ₗ
      CliffordAlgebra.ι Q ∘ₗ LinearMap.inr k _ n ∘ₗ LinearMap.snd k _ n, fun v => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, CliffordAlgebra.ι_sq_scalar, h₁, h₂,
      map_zero, TensorProduct.zero_tmul, zero_add, add_zero, ← LaurentPolynomial.T_add,
      add_neg_cancel, neg_add_cancel, LaurentPolynomial.T_zero, ← TensorProduct.add_tmul,
      CliffordAlgebra.ι_mul_ι_add_swap, QuadraticMap.polar, Prod.mk_add_mk, sub_zero, Prod.mk.eta]
    rfl⟩

/-- `Cl^i`, the ghost degree `i` part: the `a` with coaction `a ⊗ Tⁱ`.
See more: beilinson-drinfeld-hitchin, §7.13.1, p. 336.
Catalogue: rt-con-brst-construction, rt-con-brst-construction-2. -/
def ghostGrading (Q : QuadraticForm k (Module.Dual k n × n)) (h₁ : ∀ φ, Q (φ, 0) = 0)
    (h₂ : ∀ y, Q (0, y) = 0) (i : ℤ) : Submodule k (CliffordAlgebra Q) :=
  LinearMap.ker ((ghostCoaction k n Q h₁ h₂).toLinearMap -
    (TensorProduct.mk k _ _).flip (LaurentPolynomial.T i))

section Classical

variable [CommRing R] [Algebra k R]

/-- The classical BRST algebra `A = Cl^c_n ⊗ R`, with `Cl^c_n = Λ(n* ⊕ n)` graded-commutative.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
abbrev ClassicalBRST : Type _ := ExteriorAlgebra k (Module.Dual k n × n) ⊗[k] R

/-- `A^i = Cl^{c,i} ⊗ R`, the ghost degree `i` part of the classical BRST algebra.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def classicalBRSTGrading (i : ℤ) : Submodule k (ClassicalBRST k n R) :=
  LinearMap.range ((ghostGrading k n 0 (fun _ => rfl) (fun _ => rfl) i).subtype.rTensor R)

/-- The `n`-degree grading of `Cl^c_n = Λ(n* ⊕ n)` (the lower index of `Cl^i_j`), as a coaction of
`k[T, T⁻¹]`: `ι(φ, y) ↦ ι(φ, 0) ⊗ 1 + ι(0, y) ⊗ T`, so `n*` has `n`-degree `0` and `n` degree `1`.
It is an algebra map because `Λ` is graded-commutative. On `Cl_n` it is only a filtration.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def nDegreeCoaction :
    ExteriorAlgebra k (Module.Dual k n × n) →ₐ[k]
      ExteriorAlgebra k (Module.Dual k n × n) ⊗[k] LaurentPolynomial k :=
  ExteriorAlgebra.lift k ⟨(TensorProduct.mk k _ _).flip 1 ∘ₗ
      ExteriorAlgebra.ι k ∘ₗ LinearMap.inl k _ n ∘ₗ LinearMap.fst k _ n +
    (TensorProduct.mk k _ _).flip (LaurentPolynomial.T 1) ∘ₗ
      ExteriorAlgebra.ι k ∘ₗ LinearMap.inr k _ n ∘ₗ LinearMap.snd k _ n, fun v => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero,
      TensorProduct.zero_tmul, zero_add, add_zero, mul_one, one_mul]
    rw [← TensorProduct.add_tmul, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.zero_tmul]⟩

/-- `Cl_i`, the `n`-degree `i` part of `Cl^c_n`: the `a` with coaction `a ⊗ Tⁱ`.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def nDegreeGrading (i : ℤ) : Submodule k (ExteriorAlgebra k (Module.Dual k n × n)) :=
  LinearMap.ker ((nDegreeCoaction k n).toLinearMap -
    (TensorProduct.mk k _ _).flip (LaurentPolynomial.T i))

/-- `A_(i) = Cl_i ⊗ R`, the additional grading of the classical BRST algebra by the degree in `n`,
given as the image of `(nDegreeGrading k n i) ⊗ R` in the classical BRST algebra.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def classicalBRSTNDegreeGrading (i : ℤ) : Submodule k (ClassicalBRST k n R) :=
  LinearMap.range ((nDegreeGrading k n i).subtype.rTensor R)

/-- `ic_x = x ⊗ 1 ∈ Cl^{-1}_1 ⊗ R`.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def classicalBRSTContraction (x : n) : ClassicalBRST k n R :=
  ExteriorAlgebra.ι k ((0 : Module.Dual k n), x) ⊗ₜ 1

/-- `a^c(x) = Σ_i [x, e_i] e^i ∈ Cl^0` (the image of `ad x ∈ n* ⊗ n`). It is normalised by
`{a^c(x), y} = [x, y]` for `{y, φ} = φ(y)`.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def classicalCliffordAd [Module.Finite k n] [Module.Projective k n] (x : n) :
    ExteriorAlgebra k (Module.Dual k n × n) :=
  TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      (ExteriorAlgebra.ι k ∘ₗ LinearMap.inr k _ n)
      (ExteriorAlgebra.ι k ∘ₗ LinearMap.inl k _ n)).flip
    ((dualTensorHomEquiv k n n).symm (ad k n x))

/-- `Lie_x = a^c(x) ⊗ 1 + 1 ⊗ l^c(x)` for a linear `l^c : n → R`. With `l^c` a Lie map for the
Poisson bracket of `R` this is `ClassicalBRSTData.lie`.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def classicalBRSTLie [Module.Finite k n] [Module.Projective k n] (lc : n →ₗ[k] R) (x : n) :
    ClassicalBRST k n R :=
  classicalCliffordAd k n x ⊗ₜ 1 + 1 ⊗ₜ lc x

section Poisson

variable [Module.Finite k n] [Module.Projective k n]

/-- The pairing `y ↦ ⟨(0, y), -⟩ = ((φ, z) ↦ φ(y))` of `n` with `n* ⊕ n`.
See more: beilinson-drinfeld-hitchin, §7.13.1, p. 336.
Catalogue: rt-con-brst-construction. -/
def brstPairingFst : n →ₗ[k] Module.Dual k (Module.Dual k n × n) :=
  (LinearMap.fst k (Module.Dual k n) n).dualMap ∘ₗ Module.Dual.eval k n

/-- The summand `(a ⌊ y)(φ ⌋ b) + (a ⌊ φ)(y ⌋ b)` of `{a, b}` at `φ ⊗ y ∈ n* ⊗ n`, with `⌊`, `⌋`
the right and left contractions by the pairing of `n* ⊕ n`.
See more: beilinson-drinfeld-hitchin, §7.13.1, p. 336.
Catalogue: rt-con-brst-construction. -/
def classicalCliffordBracketTerm : Module.Dual k n →ₗ[k] n →ₗ[k]
    (ExteriorAlgebra k (Module.Dual k n × n) →ₗ[k] ExteriorAlgebra k (Module.Dual k n × n) →ₗ[k]
      ExteriorAlgebra k (Module.Dual k n × n)) :=
  LinearMap.mk₂ k (fun φ y =>
    (LinearMap.mul k _).compl₁₂
        ((CliffordAlgebra.contractRight (Q := 0)).flip (brstPairingFst k n y))
        (CliffordAlgebra.contractLeft (Q := 0) ((LinearMap.snd k _ n).dualMap φ)) +
      (LinearMap.mul k _).compl₁₂
        ((CliffordAlgebra.contractRight (Q := 0)).flip ((LinearMap.snd k _ n).dualMap φ))
        (CliffordAlgebra.contractLeft (Q := 0) (brstPairingFst k n y)))
    (fun _ _ _ => by
      ext a b
      simp only [map_add, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.mul_apply_apply]
      abel)
    (fun _ _ _ => by
      ext a b
      simp only [map_smul, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.smul_apply, LinearMap.mul_apply_apply, smul_add])
    (fun _ _ _ => by
      ext a b
      simp only [map_add, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.mul_apply_apply]
      abel)
    (fun _ _ _ => by
      ext a b
      simp only [map_smul, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
        LinearMap.smul_apply, LinearMap.mul_apply_apply, smul_add])

/-- The Poisson superbracket of the classical Clifford algebra `Cl^c_n = Λ(n* ⊕ n)`,
`{a, b} = Σ_i (a ⌊ e_i)(e^i ⌋ b) + (a ⌊ e^i)(e_i ⌋ b)`, normalised by `{y, φ} = φ(y)` for `y ∈ n`,
`φ ∈ n*` (and `{y, z} = 0 = {φ, ψ}`), and extended by the super-Leibniz rule.
See more: beilinson-drinfeld-hitchin, §7.13.1, p. 336.
Catalogue: rt-con-brst-construction. -/
def classicalCliffordBracket : ExteriorAlgebra k (Module.Dual k n × n) →ₗ[k]
    ExteriorAlgebra k (Module.Dual k n × n) →ₗ[k] ExteriorAlgebra k (Module.Dual k n × n) :=
  TensorProduct.lift (classicalCliffordBracketTerm k n)
    ((dualTensorHomEquiv k n n).symm LinearMap.id)

end Poisson

/-- Classical BRST data: a Poisson bracket on the commutative algebra `R` (antisymmetric, a
derivation in the second variable, Jacobi) and a morphism of Lie algebras `l^c : n → R` for it.
Antisymmetry is not required to be alternation (`{r, r} = 0`), which differs when 2 is a zero
divisor in `k`.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
structure ClassicalBRSTData where
  /-- The Poisson bracket `{r, s}` of `R`. -/
  bracket : R →ₗ[k] R →ₗ[k] R
  /-- `{r, s} = -{s, r}`. -/
  bracket_swap : ∀ r s, bracket r s = -bracket s r
  /-- `{r, st} = {r, s} t + s {r, t}`. -/
  leibniz : ∀ r s t, bracket r (s * t) = bracket r s * t + s * bracket r t
  /-- `{r, {s, t}} = {{r, s}, t} + {s, {r, t}}`. -/
  jacobi : ∀ r s t,
    bracket r (bracket s t) = bracket (bracket r s) t + bracket s (bracket r t)
  /-- `l^c : n → R`. -/
  lc : n →ₗ[k] R
  /-- `l^c` is a morphism of Lie algebras, `l^c [x, y] = {l^c x, l^c y}`. -/
  lc_lie : ∀ x y, lc ⁅x, y⁆ = bracket (lc x) (lc y)

variable {k n R}

/-- The Poisson bracket of `A = Cl^c_n ⊗ R`, `{a ⊗ r, b ⊗ s} = {a, b} ⊗ rs + ab ⊗ {r, s}` (no sign,
as `R` is even).
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def ClassicalBRSTData.poisson [Module.Finite k n] [Module.Projective k n]
    (D : ClassicalBRSTData k n R) :
    ClassicalBRST k n R →ₗ[k] ClassicalBRST k n R →ₗ[k] ClassicalBRST k n R :=
  TensorProduct.map₂ (classicalCliffordBracket k n) (LinearMap.mul k R) +
    TensorProduct.map₂ (LinearMap.mul k _) D.bracket

/-- `Lie_x = a^c(x) ⊗ 1 + 1 ⊗ l^c(x)` for classical BRST data.
See more: beilinson-drinfeld-hitchin, §7.13.2, p. 337.
Catalogue: rt-con-brst-construction. -/
def ClassicalBRSTData.lie [Module.Finite k n] [Module.Projective k n]
    (D : ClassicalBRSTData k n R) (x : n) : ClassicalBRST k n R :=
  classicalBRSTLie k n R D.lc x

end Classical

section Quantum

attribute [local instance 100] LieRing.ofAssociativeRing

variable [Ring R] [Algebra k R]

/-- The coadjoint ⊕ adjoint action of `x ∈ n` on `n* ⊕ n`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
def brstCoadAd (x : n) : Module.End k (Module.Dual k n × n) :=
  LinearMap.prodMap (-(ad k n x).dualMap) (ad k n x)

/-- `brstCoadAd x (φ, y) = (-(φ ∘ ad x), [x, y])`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
@[simp] lemma brstCoadAd_apply (x : n) (v : Module.Dual k n × n) :
    brstCoadAd k n x v = (-(v.1 ∘ₗ ad k n x), ⁅x, v.2⁆) := rfl

/-- `n^♭ = {(x, c) ∈ n × Cl_n | [c, v] = x·v for v ∈ n* ⊕ n}`, a central extension of `n` by `k`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
def brstFlat : LieSubalgebra k (n × CliffordAlgebra (QuadraticForm.dualProd k n)) where
  carrier := {p | ∀ v, ⁅p.2, CliffordAlgebra.ι (QuadraticForm.dualProd k n) v⁆ =
    CliffordAlgebra.ι (QuadraticForm.dualProd k n) (brstCoadAd k n p.1 v)}
  zero_mem' v := by
    simp only [Prod.snd_zero, zero_lie, Prod.fst_zero, brstCoadAd_apply, map_zero,
      LinearMap.comp_zero, neg_zero]
    exact (map_zero _).symm
  add_mem' {p q} hp hq v := by
    rw [Prod.snd_add, add_lie, hp, hq, ← map_add]; congr 1
    refine Prod.ext (LinearMap.ext fun y => ?_) ?_ <;>
      simp only [brstCoadAd_apply, Prod.mk_add_mk, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.coe_comp, Function.comp_apply, ad_apply, Prod.fst_add, map_add, add_lie,
        neg_add_rev]
    abel
  smul_mem' t p hp v := by
    rw [Prod.smul_snd, smul_lie, hp, ← map_smul]; congr 1
    refine Prod.ext (LinearMap.ext fun y => ?_) ?_ <;>
      simp only [brstCoadAd_apply, Prod.smul_mk, smul_neg, LinearMap.neg_apply,
        LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, ad_apply, smul_eq_mul,
        Prod.smul_fst, map_smul, smul_lie, LinearMap.coe_smul, Pi.smul_apply]
  lie_mem' {p q} hp hq v := by
    simp only [LieAlgebra.Prod.bracket_apply]
    rw [lie_lie, hq, hp, hp, hq, ← map_sub]; congr 1
    refine Prod.ext (LinearMap.ext fun y => ?_) ?_ <;>
      simp only [brstCoadAd_apply, LinearMap.neg_comp, neg_neg, Prod.mk_sub_mk,
        LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, ad_apply, LieHom.map_lie,
        lie_lie, LinearMap.neg_apply, LieHom.lie_apply, Module.End.lie_apply, map_sub, neg_sub]

/-- The quantum BRST algebra `A = Cl_n ⊗ R`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
abbrev QuantumBRST : Type _ := CliffordAlgebra (QuadraticForm.dualProd k n) ⊗[k] R

/-- `A^i = Cl^i ⊗ R`, the ghost degree `i` part of the quantum BRST algebra.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
def quantumBRSTGrading (i : ℤ) : Submodule k (QuantumBRST k n R) :=
  LinearMap.range ((ghostGrading k n (QuadraticForm.dualProd k n) (fun φ => map_zero φ)
    (fun _ => rfl) i).subtype.rTensor R)

/-- `i_x = x ⊗ 1 ∈ Cl^{-1}_1 ⊗ R`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
def quantumBRSTContraction (x : n) : QuantumBRST k n R :=
  CliffordAlgebra.ι (QuadraticForm.dualProd k n) ((0 : Module.Dual k n), x) ⊗ₜ 1

/-- Quantum BRST data: a Lie map `l : n^♭ → R` with `l(1_{n^♭}) = -1`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
structure QuantumBRSTData where
  /-- `l : n^♭ → R`. -/
  l : brstFlat k n →ₗ⁅k⁆ R
  /-- `l(1) = -1`, with `1 = (0, 1) ∈ n^♭`. -/
  l_one : ∀ h, l ⟨(0, 1), h⟩ = -1

/-- `Lie_ñ = a(ñ) ⊗ 1 + 1 ⊗ l(ñ)` for `ñ ∈ n^♭`, where `a(x, c) = c`. In the code, `Lie_ñ` is the
second component of `ñ` tensored with `1`, plus `1` tensored with `D.l ñ`. The map on `n`
itself is `QuantumBRSTData.descendedLie`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
def QuantumBRSTData.lie {k n R} [CommRing k] [LieRing n] [LieAlgebra k n] [Ring R] [Algebra k R]
    (D : QuantumBRSTData k n R) (y : brstFlat k n) : QuantumBRST k n R :=
  (y : n × _).2 ⊗ₜ 1 + 1 ⊗ₜ D.l y

section Lift

variable [Module.Finite k n] [Module.Projective k n]

/-- `a(x) = Σ_i [x, e_i] e^i ∈ Cl_n` (the image of `ad x ∈ n* ⊗ n`), the `Cl_n`-part of the lift
of `x ∈ n` to `n^♭`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
def cliffordAd (x : n) : CliffordAlgebra (QuadraticForm.dualProd k n) :=
  TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      (CliffordAlgebra.ι _ ∘ₗ LinearMap.inr k _ n)
      (CliffordAlgebra.ι _ ∘ₗ LinearMap.inl k _ n)).flip
    ((dualTensorHomEquiv k n n).symm (ad k n x))

/-- The lift `x ↦ ñ = (x, a(x))` of `n` to `n^♭`; the membership is `[a(x), v] = x·v` on `n* ⊕ n`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
def brstFlatLift (x : n) : brstFlat k n :=
  ⟨(x, cliffordAd k n x), by
    intro v
    have hT : TensorProduct.lift (((LinearMap.mul k _).compl₁₂
        (CliffordAlgebra.ι _ ∘ₗ LinearMap.inr k _ n)
          (CliffordAlgebra.ι _ ∘ₗ LinearMap.inl k _ n)).flip.compr₂
            ((LinearMap.mul k _).flip (CliffordAlgebra.ι (QuadraticForm.dualProd k n) v) -
              LinearMap.mul k _ (CliffordAlgebra.ι (QuadraticForm.dualProd k n) v))) =
        (CliffordAlgebra.ι (QuadraticForm.dualProd k n) ∘ₗ
          (-(LinearMap.llcomp k n n k v.1)).prod (LinearMap.applyₗ v.2)) ∘ₗ
            dualTensorHom k n n := by
      refine TensorProduct.ext' fun φ y => ?_
      have hp : ∀ a b : Module.Dual k n × n,
          QuadraticMap.polar (QuadraticForm.dualProd k n) a b = a.1 b.2 + b.1 a.2 := fun a b => by
        simp only [QuadraticMap.polar, QuadraticForm.dualProd_apply, Prod.fst_add, Prod.snd_add,
          map_add, LinearMap.add_apply]
        ring
      have hr : ((-(LinearMap.llcomp k n n k v.1)).prod (LinearMap.applyₗ v.2))
          (dualTensorHom k n n (φ ⊗ₜ[k] y)) =
          φ v.2 • ((0 : Module.Dual k n), y) - v.1 y • (φ, (0 : n)) := by
        ext z <;>
          simp only [LinearMap.prod_apply, LinearMap.coe_neg, Function.prod_apply, Pi.neg_apply,
            LinearMap.applyₗ_apply_apply, dualTensorHom_apply, LinearMap.neg_apply,
            LinearMap.llcomp_apply, map_smul, smul_eq_mul, Prod.smul_mk, smul_zero, Prod.mk_sub_mk,
            zero_sub, sub_zero, LinearMap.smul_apply, mul_comm]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hr, map_sub, map_smul, map_smul]
      change CliffordAlgebra.ι _ (0, y) * CliffordAlgebra.ι _ (φ, 0) * CliffordAlgebra.ι _ v -
        CliffordAlgebra.ι _ v * (CliffordAlgebra.ι _ (0, y) * CliffordAlgebra.ι _ (φ, 0)) = _
      rw [mul_assoc, CliffordAlgebra.ι_mul_ι_comm (φ, 0) v, mul_sub,
        ← mul_assoc _ (CliffordAlgebra.ι _ v), CliffordAlgebra.ι_mul_ι_comm (0, y) v, hp, hp]
      simp only [Algebra.smul_def, Algebra.commutes, sub_mul, mul_assoc]
      simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add]
      abel
    have h := congrArg (· ((dualTensorHomEquiv k n n).symm (ad k n x))) hT
    simp only [TensorProduct.lift_compr₂, LinearMap.comp_apply] at h
    rw [Ring.lie_def]
    refine h.trans (congrArg _ ?_)
    change ((-(LinearMap.llcomp k n n k v.1)).prod (LinearMap.applyₗ v.2))
      (dualTensorHomEquiv k n n ((dualTensorHomEquiv k n n).symm (ad k n x))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl⟩

/-- `Lie : n → A^0`, `Lie_x = a(x̃) ⊗ 1 + 1 ⊗ l(x̃)` through the lift `x̃ = (x, a(x))`.
See more: beilinson-drinfeld-hitchin, §7.13.6, p. 340.
Catalogue: rt-con-brst-construction-2. -/
def QuantumBRSTData.descendedLie {k n R} [CommRing k] [LieRing n] [LieAlgebra k n] [Ring R]
    [Algebra k R] [Module.Finite k n] [Module.Projective k n] (D : QuantumBRSTData k n R)
    (x : n) : QuantumBRST k n R :=
  D.lie (brstFlatLift k n x)

end Lift

end Quantum

end LieAlgebra
