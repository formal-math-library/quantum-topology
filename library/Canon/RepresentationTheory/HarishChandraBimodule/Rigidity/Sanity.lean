import Canon.RepresentationTheory.HarishChandraBimodule.Rigidity
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

universe u v w w' w'' u₁ v₁

open CategoryTheory TensorProduct Opposite

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra.Sanity

section FiniteDimensional

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]

/-- A finite-dimensional bimodule has finitely many finite-dimensional isotypic components, so its
weak dual is its whole dual. -/
theorem adFiniteDual_eq_top (M : Type w) [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M] [Module (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M] [FiniteDimensional K M] :
    adFiniteDual K L M = ⊤ :=
  eq_top_iff.2 fun _ _ => show ∃ _V : Submodule K (Module.Dual K M), _ from
    ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩

end FiniteDimensional

section Structure

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
  {M : Type w} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [Module (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]

/-- The left `𝔘(𝔤)`-action on the weak dual is the swapped right action: `(u·φ)(m) = φ(m·u)`. -/
theorem adFiniteDual_smul_apply [FiniteDimensional K L]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
    (u : UniversalEnvelopingAlgebra K L) (φ : adFiniteDual K L M) (m : M) :
    ((u • φ : adFiniteDual K L M) : Module.Dual K M) m =
      (φ : Module.Dual K M) (MulOpposite.op u • m) :=
  rfl

/-- The right `𝔘(𝔤)`-action on the weak dual is the swapped left action: `(φ·u)(m) = φ(u·m)`. -/
theorem adFiniteDual_op_smul_apply [FiniteDimensional K L]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
    (u : UniversalEnvelopingAlgebra K L) (φ : adFiniteDual K L M) (m : M) :
    ((MulOpposite.op u • φ : adFiniteDual K L M) : Module.Dual K M) m =
      (φ : Module.Dual K M) (u • m) :=
  rfl

/-- The two actions on the weak dual commute: `M^∨` is a bimodule. -/
theorem adFiniteDual_smul_op_smul_comm [FiniteDimensional K L]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
    (u v : UniversalEnvelopingAlgebra K L) (φ : adFiniteDual K L M) :
    u • (MulOpposite.op v • φ) = MulOpposite.op v • (u • φ) :=
  smul_comm u (MulOpposite.op v) φ

/-- The transpose of a bimodule map `f : M → N` is precomposition: `(f^∨ φ)(m) = φ(f m)`. -/
theorem adFiniteDual_transpose_apply {N : Type w'} [AddCommGroup N] [Module K N]
    [Module (UniversalEnvelopingAlgebra K L) N] [Module (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ N]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ N] (f : M →ₗ[K] N)
    (hl : ∀ (u : UniversalEnvelopingAlgebra K L) (m : M), f (u • m) = u • f m)
    (hr : ∀ (u : (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ) (m : M), f (u • m) = u • f m)
    (φ : adFiniteDual K L N) (m : M) :
    (adFiniteDual.transpose f hl hr φ : Module.Dual K M) m = (φ : Module.Dual K N) (f m) :=
  rfl

/-- The transpose of the identity is the identity (the weak dual is functorial). -/
theorem adFiniteDual_transpose_id :
    adFiniteDual.transpose (L := L) (LinearMap.id : M →ₗ[K] M) (fun _ _ => rfl)
      (fun _ _ => rfl) = LinearMap.id :=
  rfl

/-- The swapped actions differ by the coadjoint action: `x·φ - φ·x = -(φ ∘ ad x)` on `M^∨` for
`x ∈ 𝔤`, `ad x = x·(-) - (-)·x`. -/
theorem adFiniteDual_smul_sub_op_smul [FiniteDimensional K L]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
    (x : L) (φ : adFiniteDual K L M) :
    ((ι K x • φ - MulOpposite.op (ι K x) • φ : adFiniteDual K L M) : Module.Dual K M) =
      -((φ : Module.Dual K M) ∘ₗ (DistribSMul.toLinearMap K M (ι K x) -
        DistribSMul.toLinearMap K M (MulOpposite.op (ι K x)))) :=
  LinearMap.ext fun m => by
    change (φ : Module.Dual K M) (MulOpposite.op (ι K x) • m) -
      (φ : Module.Dual K M) (ι K x • m) =
        -(φ : Module.Dual K M) (ι K x • m - MulOpposite.op (ι K x) • m)
    rw [map_sub, neg_sub]

section DoubleDual

variable [FiniteDimensional K L]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
  [FiniteDimensional K M]

/-- The canonical map `M → M^∨∨`, `m ↦ (φ ↦ φ m)`, into the weak dual of the weak dual
(for finite-dimensional `M`, where every functional is weakly dual). -/
noncomputable def toDoubleDual (m : M) : adFiniteDual K L (adFiniteDual K L M) :=
  ⟨Module.Dual.eval K M m ∘ₗ (adFiniteDual K L M).subtype, by
    rw [adFiniteDual_eq_top K L (adFiniteDual K L M)]
    exact Submodule.mem_top⟩

/-- The double weak dual: for finite-dimensional `M`, the canonical map `M → M^∨∨`,
`m ↦ (φ ↦ φ m)`, is injective. -/
theorem toDoubleDual_injective :
    Function.Injective (toDoubleDual (K := K) (L := L) (M := M)) := by
  intro m n h
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have hφ : φ ∈ adFiniteDual K L M := by
    rw [adFiniteDual_eq_top K L M]
    exact Submodule.mem_top
  have := LinearMap.congr_fun (congrArg Subtype.val h) ⟨φ, hφ⟩
  change φ m = φ n at this
  rw [map_sub, this, sub_self]

end DoubleDual

section Transpose

variable {N : Type w'} [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [Module (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ N] (f : M →ₗ[K] N)
  (hl : ∀ (u : UniversalEnvelopingAlgebra K L) (m : M), f (u • m) = u • f m)
  (hr : ∀ (u : (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ) (m : M), f (u • m) = u • f m)

/-- The transpose of a bimodule map is left `𝔘(𝔤)`-equivariant: `f^∨(u·φ) = u·f^∨(φ)`. -/
theorem adFiniteDual_transpose_smul [FiniteDimensional K L]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ N]
    (u : UniversalEnvelopingAlgebra K L) (φ : adFiniteDual K L N) :
    adFiniteDual.transpose f hl hr (u • φ) = u • adFiniteDual.transpose f hl hr φ :=
  Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K N) (MulOpposite.op u • f m) =
      (φ : Module.Dual K N) (f (MulOpposite.op u • m))
    rw [hr]

/-- The transpose of a bimodule map is right `𝔘(𝔤)`-equivariant: `f^∨(φ·u) = f^∨(φ)·u`. -/
theorem adFiniteDual_transpose_op_smul [FiniteDimensional K L]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ N]
    (u : UniversalEnvelopingAlgebra K L) (φ : adFiniteDual K L N) :
    adFiniteDual.transpose f hl hr (MulOpposite.op u • φ) =
      MulOpposite.op u • adFiniteDual.transpose f hl hr φ :=
  Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K N) (u • f m) = (φ : Module.Dual K N) (f (u • m))
    rw [hl]

/-- The transpose reverses composition: `(g ∘ f)^∨ = f^∨ ∘ g^∨` (`M ↦ M^∨` is contravariant). -/
theorem adFiniteDual_transpose_comp {P : Type w''} [AddCommGroup P] [Module K P]
    [Module (UniversalEnvelopingAlgebra K L) P] [Module (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ P]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) P]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ P] (g : N →ₗ[K] P)
    (gl : ∀ (u : UniversalEnvelopingAlgebra K L) (n : N), g (u • n) = u • g n)
    (gr : ∀ (u : (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ) (n : N), g (u • n) = u • g n) :
    adFiniteDual.transpose (L := L) (g ∘ₗ f)
        (fun u m => by rw [LinearMap.comp_apply, hl, gl, LinearMap.comp_apply])
        (fun u m => by rw [LinearMap.comp_apply, hr, gr, LinearMap.comp_apply]) =
      adFiniteDual.transpose f hl hr ∘ₗ adFiniteDual.transpose g gl gr :=
  LinearMap.ext fun φ => Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K P) (g (f m)) = (φ : Module.Dual K P) (g (f m))
    rfl

/-- Non-degeneracy: the transpose of a surjective bimodule map is injective (`f^∨ φ = f^∨ ψ`
forces `φ = ψ`); the zero map `N^∨ → M^∨` is not. -/
theorem adFiniteDual_transpose_injective (hf : Function.Surjective f) :
    Function.Injective (adFiniteDual.transpose (L := L) f hl hr) := by
  intro φ ψ h
  refine Subtype.ext <| LinearMap.ext fun n => ?_
  obtain ⟨m, rfl⟩ := hf n
  exact LinearMap.congr_fun (congrArg Subtype.val h) m

end Transpose

end Structure

section Diagonal

/-- The diagonal operator `eₙ ↦ n eₙ` on `ℚ^(ℕ)`. -/
noncomputable def diag : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lsum ℚ fun n : ℕ => (n : ℚ) • Finsupp.lsingle n

/-- The abelian Lie algebra `ℚ` acting on `ℚ^(ℕ)` by `c ↦ c • diag`. -/
noncomputable def diagLie : ℚ →ₗ⁅ℚ⁆ Module.End ℚ (ℕ →₀ ℚ) :=
  { LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ) diag with
    map_lie' := fun {x y} => by
      change (x * y - y * x) • diag = (x • diag) * (y • diag) - (y • diag) * (x • diag)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm x y, sub_self, zero_smul, sub_self] }

/-- The counit `U(ℚ) → ℚ`, `ι x ↦ 0`, on `U(ℚ)ᵐᵒᵖ`. -/
noncomputable def counitOp : (UniversalEnvelopingAlgebra ℚ ℚ)ᵐᵒᵖ →+* ℚ :=
  RingHom.fromOpposite (lift ℚ (0 : ℚ →ₗ⁅ℚ⁆ ℚ)).toRingHom fun _ _ => Commute.all _ _

/-- `U(ℚ)` acting on the left of `ℚ^(ℕ)` through `diagLie`. -/
@[instance_reducible]
noncomputable def diagLeft : Module (UniversalEnvelopingAlgebra ℚ ℚ) (ℕ →₀ ℚ) :=
  Module.compHom _ (lift ℚ diagLie).toRingHom

/-- `U(ℚ)` acting on the right of `ℚ^(ℕ)` through the counit. -/
@[instance_reducible]
noncomputable def diagRight : Module (UniversalEnvelopingAlgebra ℚ ℚ)ᵐᵒᵖ (ℕ →₀ ℚ) :=
  Module.compHom _ counitOp

attribute [local instance] diagLeft diagRight

/-- The left action of `U(ℚ)` on `ℚ^(ℕ)` is `ℚ`-linear. -/
instance : IsScalarTower ℚ (UniversalEnvelopingAlgebra ℚ ℚ) (ℕ →₀ ℚ) :=
  ⟨fun c r m => by
    change (lift ℚ diagLie (c • r)) m = c • (lift ℚ diagLie r) m
    rw [map_smul]
    rfl⟩

/-- The right action of `U(ℚ)` on `ℚ^(ℕ)` is `ℚ`-linear. -/
instance : IsScalarTower ℚ (UniversalEnvelopingAlgebra ℚ ℚ)ᵐᵒᵖ (ℕ →₀ ℚ) :=
  ⟨fun c r m => by
    change (lift ℚ (0 : ℚ →ₗ⁅ℚ⁆ ℚ) (c • r).unop) • m = c • ((lift ℚ (0 : ℚ →ₗ⁅ℚ⁆ ℚ) r.unop) • m)
    rw [MulOpposite.unop_smul, map_smul, smul_eq_mul, mul_smul]⟩

/-- The functionals `eₙ ↦ nᵏ`. -/
noncomputable def powSum (k : ℕ) : Module.Dual ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun n : ℕ => (n : ℚ) ^ k

/-- `ad 1` is the diagonal operator. -/
theorem ad_one_apply (m : ℕ →₀ ℚ) :
    (DistribSMul.toLinearMap ℚ (ℕ →₀ ℚ) (ι ℚ (1 : ℚ)) -
      DistribSMul.toLinearMap ℚ (ℕ →₀ ℚ) (MulOpposite.op (ι ℚ (1 : ℚ)))) m = diag m := by
  change (lift ℚ diagLie (ι ℚ (1 : ℚ))) m - (lift ℚ (0 : ℚ →ₗ⁅ℚ⁆ ℚ) (ι ℚ (1 : ℚ))) • m = diag m
  rw [lift_ι_apply, lift_ι_apply, LieHom.zero_apply, zero_smul, sub_zero]
  exact one_smul ℚ (diag m)

/-- `(eₙ ↦ nᵏ⁺¹) = (eₙ ↦ nᵏ) ∘ ad 1`. -/
theorem powSum_succ (k : ℕ) : powSum (k + 1) = powSum k ∘ₗ
    (DistribSMul.toLinearMap ℚ (ℕ →₀ ℚ) (ι ℚ (1 : ℚ)) -
      DistribSMul.toLinearMap ℚ (ℕ →₀ ℚ) (MulOpposite.op (ι ℚ (1 : ℚ)))) := by
  refine Finsupp.lhom_ext fun n c => ?_
  rw [LinearMap.comp_apply, ad_one_apply]
  simp only [powSum, diag, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
    map_smul, Finsupp.linearCombination_single, smul_eq_mul, pow_succ]
  ring

/-- The functionals `eₙ ↦ nᵏ` are linearly independent (a polynomial vanishing on `ℕ` is
zero). -/
theorem linearIndependent_powSum : LinearIndependent ℚ powSum := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let p : Polynomial ℚ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ j
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective ?_
    intro n
    have h1 := LinearMap.congr_fun hg (Finsupp.single n 1)
    simpa [p, Polynomial.eval_finsetSum, powSum, Finsupp.linearCombination_single] using h1
  have hc := congrArg (fun q : Polynomial ℚ => q.coeff i) hp
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hi] using hc

/-- Non-instance: for `ℚ` acting semisimply on `ℚ^(ℕ)` with eigenvalue `n` on `eₙ` (infinitely many
one-dimensional isotypic components), the sum of coordinates `eₙ ↦ 1` is not in the weak dual:
the weak dual is not the full dual. -/
theorem powSum_zero_not_mem_adFiniteDual : powSum 0 ∉ adFiniteDual ℚ ℚ (ℕ →₀ ℚ) := by
  intro h
  obtain ⟨V, hφ, hV, hstab⟩ := (show ∃ V : Submodule ℚ (Module.Dual ℚ (ℕ →₀ ℚ)), _ from h)
  have hmem : ∀ k, powSum k ∈ V := by
    intro k
    induction k with
    | zero => exact hφ
    | succ k ih => rw [powSum_succ]; exact hstab 1 _ ih
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℚ) (M := V)
    (fun k => ⟨powSum k, hmem k⟩) (LinearIndependent.of_comp V.subtype linearIndependent_powSum)

end Diagonal

section Matched

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] {G : Type w}
  {Ad : G → L →ₗ⁅K⁆ L}

/-- `K ⊗ U(𝔤) → K`, `a ⊗ u ↦ a χ(u)`, for a character `χ` of `U(𝔤)`. -/
noncomputable def charHom (χ : UniversalEnvelopingAlgebra K L →ₐ[K] K) :
    K ⊗[K] UniversalEnvelopingAlgebra K L →ₐ[K] K :=
  Algebra.TensorProduct.lift (Algebra.ofId K K) χ fun _ _ => Commute.all _ _

/-- The line `K` with `A = K` acting by multiplication and `U(𝔤)` by a character `χ` lies in
`M^e` exactly when `e` agrees with `χ` on `Z`. -/
theorem matchedCenterActions_char_iff (χ : UniversalEnvelopingAlgebra K L →ₐ[K] K)
    (e : adInvariants K L Ad →ₐ[K] K) :
    matchedCenterActions e
      ((ModuleCat.restrictScalars (charHom χ).toRingHom).obj (ModuleCat.of K K)) ↔
      ∀ z, e z = χ z := by
  constructor
  · intro h z
    have h1 : charHom χ (e z ⊗ₜ[K] 1) * 1 =
        charHom χ (1 ⊗ₜ[K] (z : UniversalEnvelopingAlgebra K L)) * 1 := h z (1 : K)
    simpa [charHom, Algebra.ofId_apply] using h1
  · intro h z m
    change charHom χ (e z ⊗ₜ[K] 1) * (show K from m) =
      charHom χ (1 ⊗ₜ[K] (z : UniversalEnvelopingAlgebra K L)) * (show K from m)
    simp [charHom, h z]

variable {A : Type w'} [CommRing A] [Algebra K A]

/-- `M^e` is closed under isomorphism (it is a replete full subcategory). -/
theorem matchedCenterActions_of_iso (e : adInvariants K L Ad →ₐ[K] A)
    {M N : ModuleCat.{w''} (A ⊗[K] UniversalEnvelopingAlgebra K L)} (i : M ≅ N)
    (h : matchedCenterActions e M) : matchedCenterActions e N := by
  intro z m
  obtain ⟨m, rfl⟩ := i.toLinearEquiv.surjective m
  rw [← i.toLinearEquiv.map_smul, ← i.toLinearEquiv.map_smul, h z m]

/-- A complex concentrated in one degree `n` lies in `C^e` exactly when its term lies in `M^e`. -/
theorem matchedCenterActionsComplex_single_iff (e : adInvariants K L Ad →ₐ[K] A)
    (M : ModuleCat.{w''} (A ⊗[K] UniversalEnvelopingAlgebra K L)) (n : ℤ) :
    matchedCenterActionsComplex e
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M) ↔ matchedCenterActions e M := by
  constructor
  · intro h
    exact matchedCenterActions_of_iso e
      (HomologicalComplex.singleObjXSelf (c := ComplexShape.up ℤ) (j := n) (A := M)) (h n)
  · intro h k
    by_cases hk : k = n
    · subst hk
      exact matchedCenterActions_of_iso e
        (HomologicalComplex.singleObjXSelf (c := ComplexShape.up ℤ) (j := _) (A := M)).symm h
    · intro z m
      have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (c := ComplexShape.up ℤ) (j := n) (A := M)
          (i := k) hk)
      exact Subsingleton.elim _ _

section ZActions

variable (M : Type w'') [AddCommGroup M] [Module K M]
  [Module (A ⊗[K] UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (A ⊗[K] UniversalEnvelopingAlgebra K L) M]

/-- `A` acting on an `A ⊗ U(𝔤)`-module through `a ↦ a ⊗ 1`. -/
@[instance_reducible]
noncomputable def restrictLeft : Module A M :=
  Module.compHom M (Algebra.TensorProduct.includeLeftRingHom :
    A →+* A ⊗[K] UniversalEnvelopingAlgebra K L)

/-- `U(𝔤)` acting on an `A ⊗ U(𝔤)`-module through `u ↦ 1 ⊗ u`. -/
@[instance_reducible]
noncomputable def restrictRight : Module (UniversalEnvelopingAlgebra K L) M :=
  Module.compHom M (Algebra.TensorProduct.includeRight :
    UniversalEnvelopingAlgebra K L →ₐ[K] A ⊗[K] UniversalEnvelopingAlgebra K L).toRingHom

/-- The restricted `A`-action is `K`-linear. -/
theorem isScalarTower_restrictLeft :
    letI := restrictLeft (K := K) (L := L) (A := A) M
    IsScalarTower K A M :=
  letI := restrictLeft (K := K) (L := L) (A := A) M
  ⟨fun c a m => by
    change ((c • a) ⊗ₜ[K] (1 : UniversalEnvelopingAlgebra K L)) • m =
      c • ((a ⊗ₜ[K] (1 : UniversalEnvelopingAlgebra K L)) • m)
    rw [← TensorProduct.smul_tmul', smul_assoc]⟩

/-- The restricted `U(𝔤)`-action is `K`-linear. -/
theorem isScalarTower_restrictRight :
    letI := restrictRight (K := K) (L := L) (A := A) M
    IsScalarTower K (UniversalEnvelopingAlgebra K L) M :=
  letI := restrictRight (K := K) (L := L) (A := A) M
  ⟨fun c u m => by
    change ((1 : A) ⊗ₜ[K] (c • u)) • m = c • (((1 : A) ⊗ₜ[K] u) • m)
    rw [TensorProduct.tmul_smul, smul_assoc]⟩

/-- `M^e` is the locus where the two actions `zActionViaAlgebra e` and `zActionIntrinsic` of
`Lie.HarishChandraModule.Basic` (catalogue rt-def-two-actions-z-u-ad-g-harish-chandra-modules)
agree, for the `A`- and `U(𝔤)`-actions restricted along `a ↦ a ⊗ 1` and `u ↦ 1 ⊗ u`. -/
theorem matchedCenterActions_iff_zActionViaAlgebra_eq (e : adInvariants K L Ad →ₐ[K] A) :
    letI := restrictLeft (K := K) (L := L) (A := A) M
    letI := restrictRight (K := K) (L := L) (A := A) M
    letI := isScalarTower_restrictLeft (K := K) (L := L) (A := A) M
    letI := isScalarTower_restrictRight (K := K) (L := L) (A := A) M
    matchedCenterActions e (ModuleCat.of (A ⊗[K] UniversalEnvelopingAlgebra K L) M) ↔
      zActionViaAlgebra M e = zActionIntrinsic M := by
  constructor
  · intro h
    refine AlgHom.ext fun z => LinearMap.ext fun m => ?_
    exact h z m
  · intro h z m
    exact LinearMap.congr_fun (AlgHom.congr_fun h z) m

end ZActions

section Derived

/-- The localisation functor `C^e → D^e` inverts every morphism of `C^e` that `F` sends to a
quasi-isomorphism. -/
theorem matchedCenterDerived_isIso_map (e : adInvariants K L Ad →ₐ[K] A) {C : Type u₁}
    [Category.{v₁} C]
    (F : C ⥤ CochainComplex (ModuleCat.{w''} (A ⊗[K] UniversalEnvelopingAlgebra K L)) ℤ)
    {X Y : ((matchedCenterActionsComplex e).inverseImage F).FullSubcategory} (f : X ⟶ Y)
    (hf : QuasiIso (F.map (((matchedCenterActionsComplex e).inverseImage F).ι.map f))) :
    IsIso ((((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).inverseImage F).inverseImage
      ((matchedCenterActionsComplex e).inverseImage F).ι).Q.map f :
        (_ : MatchedCenterDerived e F) ⟶ _) :=
  MorphismProperty.Q_inverts _ f ((HomologicalComplex.mem_quasiIso_iff _).2 hf)

/-- Degree-`n` cohomology `H^n ∘ F : C^e → (A ⊗ U(𝔤))-mod` factors through `D^e`. -/
theorem matchedCenterDerived_homology (e : adInvariants K L Ad →ₐ[K] A) {C : Type u₁}
    [Category.{v₁} C]
    (F : C ⥤ CochainComplex (ModuleCat.{w''} (A ⊗[K] UniversalEnvelopingAlgebra K L)) ℤ)
    (n : ℤ) :
    ∃ G : MatchedCenterDerived e F ⥤ ModuleCat.{w''} (A ⊗[K] UniversalEnvelopingAlgebra K L),
      (((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).inverseImage F).inverseImage
        ((matchedCenterActionsComplex e).inverseImage F).ι).Q ⋙ G =
        ((matchedCenterActionsComplex e).inverseImage F).ι ⋙ F ⋙
          HomologicalComplex.homologyFunctor _ _ n := by
  have h : (((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).inverseImage F).inverseImage
      ((matchedCenterActionsComplex e).inverseImage F).ι).IsInvertedBy
        (((matchedCenterActionsComplex e).inverseImage F).ι ⋙ F ⋙
          HomologicalComplex.homologyFunctor _ _ n) := by
    intro X Y f hf
    have : QuasiIso (F.map (((matchedCenterActionsComplex e).inverseImage F).ι.map f)) :=
      (HomologicalComplex.mem_quasiIso_iff _).1 hf
    exact (inferInstance : IsIso (HomologicalComplex.homologyMap
      (F.map (((matchedCenterActionsComplex e).inverseImage F).ι.map f)) n))
  exact ⟨Localization.Construction.lift _ h, Localization.Construction.fac _ h⟩

end Derived

end Matched

end UniversalEnvelopingAlgebra.Sanity

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction.Sanity

/-- Restricting along the identity recovers the given action: `a ⊙ d = a ⊙ d`. -/
theorem restrict_id_actionObj {ℬ : Type u} [Category.{v} ℬ] [MonoidalCategory ℬ] (D : Type w)
    [Category.{w'} D] [MonoidalLeftAction ℬ D] (b : ℬ) (d : D) :
    (restrictAlong (D := D) (𝟭 ℬ)).actionObj b d = b ⊙ₗ d :=
  rfl

/-- `Type` acting on itself by `×`, restricted along the identity: `Bool ⊙ PUnit ≅ Bool` has two
distinct points (the action is not the trivial one). -/
theorem restrict_id_bool_punit :
    ∃ x y : (restrictAlong (D := Type) (𝟭 (Type))).actionObj Bool PUnit, x ≠ y :=
  show ∃ x y : Bool × PUnit, x ≠ y from ⟨(true, PUnit.unit), (false, PUnit.unit), by simp⟩

end CategoryTheory.MonoidalCategory.MonoidalLeftAction.Sanity

namespace TopologicalSpace.Opens.Sanity

/-- When `Δ` is surjective (e.g. the diagonal of a point) every object is supported on its image. -/
theorem supportedOnRange_of_surjective {Y : Type u} {W : Type v} [TopologicalSpace W] (Δ : Y → W)
    (hΔ : Function.Surjective Δ) (R : (Opens W)ᵒᵖ ⥤ Cat.{w, w'}) (F : R.obj (op ⊤)) :
    supportedOnRange Δ R F := by
  rintro U ⟨x, hx⟩ hd
  exact (Set.disjoint_left.1 hd hx (Set.mem_range.2 (hΔ x))).elim

/-- Non-instance: on a point, with empty `Y` and the constant presheaf at `Discrete Bool`, the
nonzero object `true` is not supported on the (empty) image. -/
theorem not_supportedOnRange_empty :
    ¬ supportedOnRange (PEmpty.elim : PEmpty.{1} → PUnit.{1})
      ((Functor.const _).obj (Cat.of (Discrete Bool))) (Discrete.mk true) := by
  intro h
  have h0 := h ⊤ ⟨PUnit.unit, trivial⟩ (by rw [Set.range_eq_empty]; exact disjoint_bot_right)
  have h1 : Limits.IsZero (Discrete.mk true : Discrete Bool) := h0
  exact absurd (Discrete.eq_of_hom (h1.to_ (Discrete.mk false))) (by decide)

/-- The presheaf of categories on the opens of discrete `Bool` sending `U` to the
`U`-indexed families of `ℚ`-modules, restricting by precomposition along the inclusion. -/
def boolFamilies : (Opens Bool)ᵒᵖ ⥤ Cat.{0, 1} where
  obj U := Cat.of (↥(unop U) → ModuleCat.{0} ℚ)
  map i := (Pi.comap (fun _ => ModuleCat.{0} ℚ) (Set.inclusion (leOfHom i.unop))).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A family of `ℚ`-modules is a zero object exactly when each member is. -/
theorem isZero_family_iff {I : Type} (F : I → ModuleCat.{0} ℚ) :
    Limits.IsZero F ↔ ∀ i, Limits.IsZero (F i) :=
  ⟨fun h i => (Limits.IsZero.iff_id_eq_zero _).2
      (congrFun (h.eq_of_src (𝟙 F) fun _ => 0) i),
    fun h =>
      { unique_to := fun G =>
          ⟨⟨⟨fun i => (h i).to_ (G i)⟩, fun _ => funext fun i => (h i).eq_of_src _ _⟩⟩
        unique_from := fun G =>
          ⟨⟨⟨fun i => (h i).from_ (G i)⟩, fun _ => funext fun i => (h i).eq_of_tgt _ _⟩⟩ }⟩

/-- The family `true ↦ ℚ`, `false ↦ 0` on `Bool`. -/
def familyTrue : ↥(⊤ : Opens Bool) → ModuleCat.{0} ℚ :=
  fun x => cond x.1 (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ PUnit.{1})

/-- The family `false ↦ ℚ`, `true ↦ 0` on `Bool`. -/
def familyFalse : ↥(⊤ : Opens Bool) → ModuleCat.{0} ℚ :=
  fun x => cond x.1 (ModuleCat.of ℚ PUnit.{1}) (ModuleCat.of ℚ ℚ)

/-- Mixed case: on discrete `Bool` with `Δ = const true` (image `{true}`: nonempty, not all of
`Bool`) and families of `ℚ`-modules, `true ↦ ℚ, false ↦ 0` is supported on the image and
`false ↦ ℚ, true ↦ 0` is not. -/
theorem supportedOnRange_bool_mixed :
    supportedOnRange (fun _ : Unit => true) boolFamilies familyTrue ∧
      ¬ supportedOnRange (fun _ : Unit => true) boolFamilies familyFalse := by
  constructor
  · intro U _ hU
    refine (isZero_family_iff (I := U) fun j => familyTrue ⟨j.1, Opens.mem_top _⟩).2
      fun ⟨b, hb⟩ => ?_
    cases b
    · exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit.{1})
    · exact (Set.disjoint_left.1 hU hb ⟨(), rfl⟩).elim
  · intro h
    let U : Opens Bool := ⟨{false}, isOpen_discrete _⟩
    have h0 := h U ⟨false, rfl⟩
      (Set.disjoint_singleton_left.2 fun ⟨_, h⟩ => Bool.noConfusion h)
    have h1 : Limits.IsZero (ModuleCat.of ℚ ℚ) :=
      (isZero_family_iff (I := U) fun j => familyFalse ⟨j.1, Opens.mem_top _⟩).1 h0 ⟨false, rfl⟩
    exact zero_ne_one ((ModuleCat.isZero_iff_subsingleton.1 h1).elim (0 : ℚ) 1)

end TopologicalSpace.Opens.Sanity

namespace CategoryTheory.Monad.Sanity

variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type w} [Category.{w'} C₂] {T₁ : Monad C₁}
  {T₂ : Monad C₂} {Ψ : C₁ ⥤ C₂}

/-- The forgetful square commutes: the lift of `Ψ` followed by `forget` is `forget` followed by
`Ψ`. -/
theorem liftAlgebra_forget (I : Intertwining T₁ T₂ Ψ) :
    I.liftAlgebra ⋙ T₂.forget = T₁.forget ⋙ Ψ :=
  rfl

/-- The induction square commutes: the lift of a free `T₁`-algebra is the free `T₂`-algebra on
`Ψ X`, through the comparison isomorphism. -/
theorem liftAlgebra_free (I : Intertwining T₁ T₂ Ψ) :
    Nonempty (Ψ ⋙ T₂.free ≅ T₁.free ⋙ I.liftAlgebra) := by
  refine ⟨NatIso.ofComponents
    (fun X => Algebra.isoMk ((@asIso _ _ _ _ I.hom I.isIso_hom).app X) (I.mul X).symm) ?_⟩
  intro X Y f
  exact Algebra.Hom.ext (I.hom.naturality f)

section Averaging

variable {U Y : Type} (f : U → Y)

/-- `(Av F)(u) = Σ_{u' : f u' = f u} F u'`, the sum of `F` over the fibre through `u`. -/
abbrev avObj (F : U → Type) (u : U) : Type := Σ u' : {u' // f u' = f u}, F u'

/-- The averaging monad `f^* f_!` on families over `U`. -/
def av : Monad (U → Type) where
  obj F := avObj f F
  map φ u := ↾fun p => ⟨p.1, φ p.1.1 p.2⟩
  η := { app F u := ↾fun x => ⟨⟨u, rfl⟩, x⟩ }
  μ := { app F u := ↾fun p => ⟨⟨p.2.1.1, p.2.1.2.trans p.1.2⟩, p.2.2⟩ }

/-- Change of coefficients `F ↦ S × F` on families over `U`. -/
def coeff (S : Type) : (U → Type) ⥤ (U → Type) where
  obj F u := S × F u
  map φ u := ↾fun p => (p.1, φ u p.2)

/-- `Σ_{u'} S × F u' ≅ S × Σ_{u'} F u'`. -/
def avCoeffIso (S : Type) : coeff S ⋙ (av f : (U → Type) ⥤ (U → Type)) ≅
    (av f : (U → Type) ⥤ (U → Type)) ⋙ coeff S :=
  NatIso.ofComponents (fun F =>
    { hom := fun u => ↾fun p => (p.2.1, ⟨p.1, p.2.2⟩)
      inv := fun u => ↾fun p => ⟨p.2.1, (p.1, p.2.2)⟩ })

/-- `S × -` intertwines the averaging monad of `f` with itself. -/
def avIntertwining (S : Type) : Intertwining (av f) (av f) (coeff S) where
  hom := (avCoeffIso f S).hom
  isIso_hom := inferInstance
  unit _ := rfl
  mul _ := rfl

end Averaging

/-- The averaging monad of `Bool → Unit` on `Bool`-indexed families, `(Av F)(u) = F false ⊕ F true`
up to relabelling, intertwined with itself by tensoring the coefficients with `Bool`.
Catalogue: rt-con-indcoh-averaging-monad-av-indcoh-u-y-comparison-av-u-y. -/
def boolAvIntertwining :
    Intertwining (av fun _ : Bool => ()) (av fun _ : Bool => ()) (coeff Bool) :=
  avIntertwining _ Bool

/-- Non-degeneracy: averaging the one-point family over `Bool → Unit` has two distinct points
(`Av ≠ 𝟭`), and the comparison `Σ_{u'} Bool × F u' → Bool × Σ_{u'} F u'` keeps them apart. -/
theorem boolAvIntertwining_nontrivial (s : Bool) :
    ∃ x y : avObj (fun _ : Bool => ()) (fun _ => Bool × Unit) false, x ≠ y ∧
      boolAvIntertwining.hom.app (fun _ => Unit) false x ≠
        boolAvIntertwining.hom.app (fun _ => Unit) false y :=
  ⟨⟨⟨false, rfl⟩, (s, ())⟩, ⟨⟨true, rfl⟩, (s, ())⟩, by simp, fun h => by
    have h2 := congrArg (fun q : Bool × avObj (fun _ : Bool => ()) (fun _ => Unit) false =>
      q.2.1.1) h
    simp [boolAvIntertwining, avIntertwining, avCoeffIso] at h2⟩

/-- Non-instance: the identity functor of `Type` does not intertwine the identity monad with
`Option` (no map `Option X → X` at `X = Empty`, let alone a natural isomorphism). -/
theorem not_nonempty_intertwining_id_option :
    ¬ Nonempty (Intertwining (Monad.id (Type)) (ofTypeMonad Option) (𝟭 (Type))) :=
  fun ⟨I⟩ => (I.hom.app Empty none).elim

/-- Degenerate case: every monad is intertwined with itself along the identity functor by the
identity comparison, and the lift to algebras keeps every structure map. -/
theorem exists_intertwining_id (T : Monad C₁) :
    ∃ I : Intertwining T T (𝟭 C₁), (∀ X, I.hom.app X = 𝟙 (T.obj X)) ∧
      ∀ X : T.Algebra, (I.liftAlgebra.obj X).a = X.a :=
  ⟨{ hom := 𝟙 _
     isIso_hom := inferInstance
     unit X := by simp
     mul X := by simp }, fun _ => rfl, fun X => Category.id_comp X.a⟩

end CategoryTheory.Monad.Sanity
