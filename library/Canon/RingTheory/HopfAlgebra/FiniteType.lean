import Canon.RingTheory.Bialgebra.FilteredGraded
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Lie.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.GroupLike


open TensorProduct WithConv

universe u v w

section Graded

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Bialgebra R A]

abbrev NatGradedBialgebra (𝒜 : ℕ → Submodule R A) := GradedBialgebra 𝒜

end Graded

namespace NatGradedBialgebra

variable {K : Type u} {A : Type v} [Field K] [Ring A] [Bialgebra K A]

class IsFiniteType (𝒜 : ℕ → Submodule K A) [NatGradedBialgebra 𝒜] : Prop where
  finite : ∀ n, Module.Finite K (𝒜 n)

end NatGradedBialgebra

namespace DirectSum

section Module

variable {K : Type u} {A : Type v} [Field K] [AddCommMonoid A] [Module K A]
variable (𝒜 : ℕ → Submodule K A)

def dualComponent (k : ℕ) : Submodule K (Module.Dual K A) :=
  ⨅ (j : ℕ) (_ : j ≠ k), (𝒜 j).dualAnnihilator

def gradedDual : Submodule K (Module.Dual K A) :=
  ⨆ k, dualComponent 𝒜 k

def gradedDualGrading (k : ℕ) : Submodule K (gradedDual 𝒜) :=
  (dualComponent 𝒜 k).comap (gradedDual 𝒜).subtype

variable [Decomposition 𝒜]


private lemma eq_zero_of_mem_dualComponent {k : ℕ} {φ : Module.Dual K A}
    (hφ : φ ∈ dualComponent 𝒜 k) (h : ∀ a ∈ 𝒜 k, φ a = 0) : φ = 0 := by
  simp only [dualComponent, Submodule.mem_iInf, Submodule.mem_dualAnnihilator] at hφ
  ext a
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | homogeneous m =>
    rename_i i
    rw [LinearMap.zero_apply]
    by_cases hi : i = k
    · subst hi; exact h _ m.2
    · exact hφ _ hi _ m.2
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.zero_apply, add_zero]

private lemma isInternal_gradedDualGrading : IsInternal (gradedDualGrading 𝒜) := by
  have hind : iSupIndep (gradedDualGrading 𝒜) := by
    refine iSupIndep_def.mpr fun k ↦ Submodule.disjoint_def.mpr fun φ hφ hφ' ↦ ?_
    have hle : ⨆ (j : ℕ) (_ : j ≠ k), gradedDualGrading 𝒜 j ≤
        ((𝒜 k).dualAnnihilator).comap (gradedDual 𝒜).subtype := by
      refine iSup₂_le fun j hj ψ hψ ↦ ?_
      simp only [gradedDualGrading, dualComponent, Submodule.mem_comap, Submodule.mem_iInf]
        at hψ ⊢
      exact hψ k (Ne.symm hj)
    have h := hle hφ'
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at h
    exact Subtype.ext (eq_zero_of_mem_dualComponent 𝒜 hφ h)
  have htop : iSup (gradedDualGrading 𝒜) = ⊤ := by
    refine eq_top_iff.mpr fun φ _ ↦ ?_
    obtain ⟨φ, hφ⟩ := φ
    suffices ∃ h : φ ∈ gradedDual 𝒜, (⟨φ, h⟩ : gradedDual 𝒜) ∈ ⨆ k, gradedDualGrading 𝒜 k by
      obtain ⟨_, h⟩ := this; exact h
    refine Submodule.iSup_induction (dualComponent 𝒜)
      (motive := fun φ ↦ ∃ h : φ ∈ gradedDual 𝒜,
        (⟨φ, h⟩ : gradedDual 𝒜) ∈ ⨆ k, gradedDualGrading 𝒜 k) hφ ?_ ?_ ?_
    · exact fun k ψ hψ ↦ ⟨Submodule.mem_iSup_of_mem k hψ, Submodule.mem_iSup_of_mem k hψ⟩
    · exact ⟨zero_mem _, zero_mem _⟩
    · rintro ψ₁ ψ₂ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
      exact ⟨add_mem h₁ h₂, add_mem h₁' h₂'⟩
  have h := @isInternal_submodule_of_iSupIndep_of_iSup_eq_top K _ ℕ _ (gradedDual 𝒜) _ _
    (gradedDualGrading 𝒜) hind htop
  exact h


noncomputable instance : Decomposition (gradedDualGrading 𝒜) :=
  (isInternal_gradedDualGrading 𝒜).chooseDecomposition

end Module

section Bialgebra

variable {K : Type u} {A : Type v} [Field K] [Ring A] [Bialgebra K A]
variable (𝒜 : ℕ → Submodule K A) [NatGradedBialgebra 𝒜]


private lemma convMul_mem_dualComponent {k l : ℕ} {x y : WithConv (A →ₗ[K] K)}
    (hx : x.ofConv ∈ dualComponent 𝒜 k) (hy : y.ofConv ∈ dualComponent 𝒜 l) :
    (x * y).ofConv ∈ dualComponent 𝒜 (k + l) := by
  simp only [dualComponent, Submodule.mem_iInf, Submodule.mem_dualAnnihilator] at hx hy ⊢
  intro j hj a ha
  have hle : Submodule.tensorAntidiagonal 𝒜 j ≤
      LinearMap.ker (LinearMap.mul' K K ∘ₗ TensorProduct.map x.ofConv y.ofConv) := by
    refine iSup₂_le fun pq hpq ↦ Submodule.map₂_le.mpr fun b hb c hc ↦ ?_
    rw [LinearMap.mem_ker, TensorProduct.mk_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    by_cases hp : pq.1 = k
    · rw [hy _ (by omega) c hc, mul_zero]
    · rw [hx _ hp b hb, zero_mul]
  exact hle (GradedCoalgebra.comul_mem j a ha)

private lemma counit_mem_dualComponent :
    (Coalgebra.counit : Module.Dual K A) ∈ dualComponent 𝒜 0 := by
  simp only [dualComponent, Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
  exact fun j hj a ha ↦ GradedCoalgebra.counit_eq_zero j hj a ha


def gradedDualSubalgebra : Subalgebra K (WithConv (A →ₗ[K] K)) where
  carrier := {x | x.ofConv ∈ gradedDual 𝒜}
  mul_mem' {x y} hx hy := by
    obtain ⟨φ⟩ := x
    obtain ⟨ψ⟩ := y
    change φ ∈ gradedDual 𝒜 at hx
    change ψ ∈ gradedDual 𝒜 at hy
    change (toConv φ * toConv ψ).ofConv ∈ gradedDual 𝒜
    refine Submodule.iSup_induction (dualComponent 𝒜)
      (motive := fun φ ↦ (toConv φ * toConv ψ).ofConv ∈ gradedDual 𝒜) hx ?_ ?_ ?_
    · intro k φ hφ
      refine Submodule.iSup_induction (dualComponent 𝒜)
        (motive := fun ψ ↦ (toConv φ * toConv ψ).ofConv ∈ gradedDual 𝒜) hy ?_ ?_ ?_
      · exact fun l ψ hψ ↦ Submodule.mem_iSup_of_mem (k + l)
          (convMul_mem_dualComponent 𝒜 (x := toConv φ) (y := toConv ψ) hφ hψ)
      · rw [WithConv.toConv_zero, mul_zero, WithConv.ofConv_zero]; exact zero_mem _
      · intro ψ₁ ψ₂ h₁ h₂
        rw [WithConv.toConv_add, mul_add, WithConv.ofConv_add]; exact add_mem h₁ h₂
    · rw [WithConv.toConv_zero, zero_mul, WithConv.ofConv_zero]; exact zero_mem _
    · intro φ₁ φ₂ h₁ h₂
      rw [WithConv.toConv_add, add_mul, WithConv.ofConv_add]; exact add_mem h₁ h₂
  add_mem' {x y} hx hy := show (x + y).ofConv ∈ gradedDual 𝒜 from add_mem hx hy
  algebraMap_mem' r := by
    change (algebraMap K (WithConv (A →ₗ[K] K)) r).ofConv ∈ gradedDual 𝒜
    have h1 : (1 : WithConv (A →ₗ[K] K)).ofConv = Coalgebra.counit := LinearMap.ext fun _ ↦ rfl
    rw [Algebra.algebraMap_eq_smul_one, WithConv.ofConv_smul, h1]
    exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 (counit_mem_dualComponent 𝒜))


omit [NatGradedBialgebra 𝒜] in
private lemma toConv_injective_gradedDual :
    Function.Injective (fun φ : gradedDual 𝒜 ↦ toConv (φ : Module.Dual K A)) :=
  fun _ _ h ↦ Subtype.ext (WithConv.toConv_injective h)


noncomputable instance : One (gradedDual 𝒜) :=
  ⟨⟨(1 : WithConv (A →ₗ[K] K)).ofConv, (gradedDualSubalgebra 𝒜).one_mem⟩⟩

noncomputable instance : Mul (gradedDual 𝒜) :=
  ⟨fun φ ψ ↦ ⟨(toConv φ.1 * toConv ψ.1).ofConv, (gradedDualSubalgebra 𝒜).mul_mem φ.2 ψ.2⟩⟩

noncomputable instance : Pow (gradedDual 𝒜) ℕ :=
  ⟨fun φ n ↦ ⟨(toConv φ.1 ^ n).ofConv, (gradedDualSubalgebra 𝒜).pow_mem φ.2 n⟩⟩

noncomputable instance : NatCast (gradedDual 𝒜) :=
  ⟨fun n ↦ ⟨(n : WithConv (A →ₗ[K] K)).ofConv, (gradedDualSubalgebra 𝒜).natCast_mem n⟩⟩

noncomputable instance : Semiring (gradedDual 𝒜) :=
  Function.Injective.semiring _ (toConv_injective_gradedDual 𝒜) rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance : Algebra K (gradedDual 𝒜) :=
  .ofModule
    (fun r x y ↦ toConv_injective_gradedDual 𝒜
      (smul_mul_assoc r (toConv (x : Module.Dual K A)) (toConv (y : Module.Dual K A))))
    (fun r x y ↦ toConv_injective_gradedDual 𝒜
      (mul_smul_comm r (toConv (x : Module.Dual K A)) (toConv (y : Module.Dual K A))))

variable [NatGradedBialgebra.IsFiniteType 𝒜]

private noncomputable def dualBasisVector (k : ℕ) (i : Module.Free.ChooseBasisIndex K (𝒜 k)) :
    gradedDual 𝒜 :=
  ⟨(Module.Free.chooseBasis K (𝒜 k)).coord i ∘ₗ component K ℕ (fun n ↦ 𝒜 n) k ∘ₗ
      (decomposeLinearEquiv 𝒜).toLinearMap,
    Submodule.mem_iSup_of_mem k (by
      simp only [dualComponent, Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
      intro j hj a ha
      have h : decompose 𝒜 a k = 0 := Subtype.ext (decompose_of_mem_ne 𝒜 ha hj)
      change (Module.Free.chooseBasis K (𝒜 k)).coord i (decompose 𝒜 a k) = 0
      rw [h, map_zero])⟩

noncomputable def gradedDualComul : gradedDual 𝒜 →ₗ[K] gradedDual 𝒜 ⊗[K] gradedDual 𝒜 :=
  toModule K ℕ _ (fun n ↦ (∑ pq ∈ Finset.antidiagonal n,
      letI := NatGradedBialgebra.IsFiniteType.finite (𝒜 := 𝒜) pq.1
      letI := NatGradedBialgebra.IsFiniteType.finite (𝒜 := 𝒜) pq.2
      ∑ i, ∑ j, (Module.Dual.eval K A ((Module.Free.chooseBasis K (𝒜 pq.1) i : A) *
          (Module.Free.chooseBasis K (𝒜 pq.2) j : A)) ∘ₗ (gradedDual 𝒜).subtype).smulRight
        (dualBasisVector 𝒜 pq.1 i ⊗ₜ[K] dualBasisVector 𝒜 pq.2 j)) ∘ₗ
      (gradedDualGrading 𝒜 n).subtype) ∘ₗ
    (decomposeLinearEquiv (gradedDualGrading 𝒜)).toLinearMap

noncomputable instance : CoalgebraStruct K (gradedDual 𝒜) where
  comul := gradedDualComul 𝒜
  counit := Module.Dual.eval K A 1 ∘ₗ (gradedDual 𝒜).subtype

end Bialgebra

end DirectSum

def IsSemigroupLikeElem (R : Type u) {A : Type v} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [Coalgebra R A] (a : A) : Prop :=
  Coalgebra.comul (R := R) a = a ⊗ₜ[R] a

namespace FreeAlgebra

variable (R : Type u) (X : Type v) [CommSemiring R]

noncomputable instance instBialgebra : Bialgebra R (FreeAlgebra R X) :=
  .ofAlgHom (lift R fun x ↦ ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x) algebraMapInv
    (by
      ext x
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, lift_ι_apply,
        map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, add_tmul, map_one,
        Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul, tmul_add]
      abel)
    (by
      ext x
      simp only [algebraMapInv, AlgHom.coe_comp, Function.comp_apply, lift_ι_apply, map_add,
        Algebra.TensorProduct.map_tmul, Pi.zero_apply, AlgHom.coe_id, id_eq, zero_tmul, map_one,
        zero_add, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_symm_apply])
    (by
      ext x
      simp only [algebraMapInv, AlgHom.coe_comp, Function.comp_apply, lift_ι_apply, map_add,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one, Pi.zero_apply, tmul_zero,
        add_zero, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_symm_apply])

end FreeAlgebra

namespace FreeLieAlgebra

variable (R : Type u) {X : Type v} [CommRing R]

noncomputable def lieMonomial : FreeMagma X → FreeLieAlgebra R X
  | .of x => of R x
  | .mul a b => ⁅lieMonomial a, lieMonomial b⁆

end FreeLieAlgebra
