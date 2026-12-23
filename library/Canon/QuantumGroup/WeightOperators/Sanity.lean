import Canon.QuantumGroup.WeightOperators
import Canon.QuantumGroup.QuantumDeformation.Sanity
import Canon.Lemmas.QuantumGroup.WeylDeformation

/-!
# Tests for the weight operators of a quantum deformation

The weight operators `h.weightOperators hV` of a quantum deformation are a quadruple of families
of operators on `K ⊗ V`. Its components are written `.1` (the projections onto the weight
spaces), `.2.1` (the operators of the `K_i`), `.2.2.1` (the operators of the `E_i`) and `.2.2.2`
(the operators of the `F_i`).

* The projections of a weight module `V`: the projection onto `V_μ` fixes `V_μ`, kills the other
  weight spaces and is the only linear map that does; its image is `V_μ` and its kernel the sum
  of the other weight spaces; the projections are idempotent, annihilate each other and add up
  to the identity.
* The first component: the same properties on `K ⊗ V`, for the weight spaces extended to `K`.
* The second component: `K_i` is multiplication by `q_i ^ μ(h i)` on the weight space of an
  integral weight `μ`; all weights of `V` are integral, and `K_i` is the sum of these scalars
  times the projections; it is invertible.
* The third and fourth components: `E_i` maps `V_μ` into `V_(μ + α_i)` and `F_i` maps it into
  `V_(μ - α_i)`; with the `K_i` they satisfy the relations of the quantum group.
* The Weyl modules of quantum `sl₂`, for every symmetrizer `d`: they are quantum deformations of
  the modules `V(n)` of `sl₂`, and on the basis `e_0, …, e_n` the weight operators are
  `K e_j = (q ^ d) ^ (n - 2 j) e_j`, `E e_(j + 1) = [n - j] e_j`, `E e_0 = 0`,
  `F e_j = [j + 1] e_(j + 1)`, `F e_n = 0`, and the projection of `μ` fixes `e_j` when
  `μ(h) = n - 2 j` and kills it otherwise. For `n ≠ 0` the operators `E` and `F` are different
  and not zero, `K` is neither the identity nor its own inverse, no projection is the identity,
  and the quadruple with `E` and `F` exchanged is not the weight operators.
* The trivial deformation of a trivial module: `E_i = F_i = 0`, `K_i = 1` and the projection of
  the weight zero is the identity.
-/

namespace QuantumGroup

namespace WeightOperatorsSanity

open TensorProduct LieAlgebra

/-! ### The projections onto the weight spaces -/

section Projection

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H) (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
  [LieModule ℂ L V]
  (hV : ⨆ μ : Module.Dual ℂ H, (LieModule.weightSpace V μ).toSubmodule = ⊤)

/-- The projection onto the weight space `V_μ` fixes the vectors of weight `μ`. -/
theorem weightProjection_apply_of_mem {μ : Module.Dual ℂ H} {v : V}
    (hv : v ∈ LieModule.weightSpace V μ) : weightProjection b V hV μ v = v :=
  Submodule.projection_apply_of_mem_left _ hv

/-- The projection onto the weight space `V_μ` kills the vectors of every other weight. -/
theorem weightProjection_apply_of_mem_of_ne {μ ν : Module.Dual ℂ H} (hne : ν ≠ μ) {v : V}
    (hv : v ∈ LieModule.weightSpace V ν) : weightProjection b V hV μ v = 0 := by
  rw [weightProjection, Submodule.projection_apply_eq_zero_iff]
  exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hne hv)

/-- The image of the projection onto `V_μ` is the weight space `V_μ`. -/
theorem range_weightProjection (μ : Module.Dual ℂ H) :
    LinearMap.range (weightProjection b V hV μ) = (LieModule.weightSpace V μ).toSubmodule :=
  Submodule.range_projection _

/-- The kernel of the projection onto `V_μ` is the sum of the weight spaces of the other
weights. -/
theorem ker_weightProjection (μ : Module.Dual ℂ H) :
    LinearMap.ker (weightProjection b V hV μ) =
      ⨆ ν : Module.Dual ℂ H, ⨆ _ : ν ≠ μ, (LieModule.weightSpace V ν).toSubmodule :=
  Submodule.ker_projection _

include hV in
/-- Two linear maps on a module that is the sum of its weight spaces are equal as soon as they
agree on every weight space. -/
theorem ext_of_forall_weightSpace {W : Type*} [AddCommGroup W] [Module ℂ W] {f g : V →ₗ[ℂ] W}
    (hfg : ∀ μ : Module.Dual ℂ H, ∀ v ∈ LieModule.weightSpace V μ, f v = g v) : f = g := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ μ : Module.Dual ℂ H, (LieModule.weightSpace V μ).toSubmodule := by
    rw [hV]
    trivial
  refine Submodule.iSup_induction _ (motive := fun v => f v = g v) hv (fun μ v hv => hfg μ v hv)
    (by rw [map_zero, map_zero]) fun v w hv hw => by rw [map_add, map_add, hv, hw]

/-- The projection onto `V_μ` is the only linear map that fixes the vectors of weight `μ` and
kills the vectors of every other weight. -/
theorem eq_weightProjection (μ : Module.Dual ℂ H) (P : Module.End ℂ V)
    (h1 : ∀ v ∈ LieModule.weightSpace V μ, P v = v)
    (h2 : ∀ ν : Module.Dual ℂ H, ν ≠ μ → ∀ v ∈ LieModule.weightSpace V ν, P v = 0) :
    P = weightProjection b V hV μ := by
  refine ext_of_forall_weightSpace V hV fun ν v hv => ?_
  by_cases hne : ν = μ
  · subst hne
    rw [h1 v hv, weightProjection_apply_of_mem b V hV hv]
  · rw [h2 ν hne v hv, weightProjection_apply_of_mem_of_ne b V hV hne hv]

/-- The projection onto a weight space is idempotent. -/
theorem weightProjection_mul_self (μ : Module.Dual ℂ H) :
    weightProjection b V hV μ * weightProjection b V hV μ = weightProjection b V hV μ :=
  (Submodule.isIdempotentElem_projection _).eq

/-- The projections onto the weight spaces of two different weights annihilate each other. -/
theorem weightProjection_mul_of_ne {μ ν : Module.Dual ℂ H} (hne : μ ≠ ν) :
    weightProjection b V hV μ * weightProjection b V hV ν = 0 := by
  refine LinearMap.ext fun v => ?_
  have hv : weightProjection b V hV ν v ∈ LieModule.weightSpace V ν := by
    rw [← LieSubmodule.mem_toSubmodule, ← range_weightProjection b V hV ν]
    exact LinearMap.mem_range_self _ v
  exact weightProjection_apply_of_mem_of_ne b V hV hne.symm hv

/-- The projections onto the weight spaces add up to the identity: the sum over any finite set
of linear forms that contains all the weights of `V` is the identity. -/
theorem sum_weightProjection (S : Finset (Module.Dual ℂ H))
    (hS : ∀ μ : Module.Dual ℂ H, LieModule.weightSpace V μ ≠ ⊥ → μ ∈ S) :
    ∑ μ ∈ S, weightProjection b V hV μ = 1 := by
  classical
  refine ext_of_forall_weightSpace V hV fun ν v hv => ?_
  rw [LinearMap.sum_apply, Module.End.one_apply]
  by_cases hν : LieModule.weightSpace V ν = ⊥
  · rw [hν] at hv
    rw [(LieSubmodule.mem_bot v).1 hv]
    simp
  · rw [Finset.sum_eq_single ν]
    · exact weightProjection_apply_of_mem b V hV hv
    · intro μ _ hμ
      exact weightProjection_apply_of_mem_of_ne b V hV hμ.symm hv
    · intro hνS
      exact absurd (hS ν hν) hνS

end Projection

/-! ### The operators of a quantum deformation -/

section Operators

open QuantumDeformationSanity

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V] {K : Type*} [Field K] [Algebra ℂ K] {C : CartanDatum ι}
  {hC : ∀ i j, C.cartan i j = b.A j i} {q : Kˣ} {hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1}
  {ρ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Module.End K (K ⊗[ℂ] V)}
  (h : IsQuantumDeformation b V C hC q hq ρ)
  (hV : ⨆ μ : Module.Dual ℂ H, (LieModule.weightSpace V μ).toSubmodule = ⊤)

/-- The projection of `μ` sends `c ⊗ v` to `c ⊗ v'`, where `v'` is the component of `v` of
weight `μ`. -/
theorem proj_tmul (μ : Module.Dual ℂ H) (c : K) (v : V) :
    (h.weightOperators hV).1 μ (c ⊗ₜ[ℂ] v) = c ⊗ₜ[ℂ] weightProjection b V hV μ v :=
  LinearMap.baseChange_tmul _ c v

/-- The projection of `μ` fixes the weight space `V_μ`, extended to `K`. -/
theorem proj_apply_of_mem {μ : Module.Dual ℂ H} {w : K ⊗[ℂ] V}
    (hw : w ∈ (LieModule.weightSpace V μ).toSubmodule.baseChange K) :
    (h.weightOperators hV).1 μ w = w := by
  have h1 := (forall_mem_baseChange_iff (LieModule.weightSpace V μ).toSubmodule
    ((h.weightOperators hV).1 μ) (1 : K)).2 (fun v hv => by
      rw [proj_tmul, weightProjection_apply_of_mem b V hV hv, one_smul]) w hw
  rw [h1, one_smul]

/-- The projection of `μ` kills the weight space `V_ν` of every other weight `ν`, extended to
`K`. -/
theorem proj_apply_of_mem_of_ne {μ ν : Module.Dual ℂ H} (hne : ν ≠ μ) {w : K ⊗[ℂ] V}
    (hw : w ∈ (LieModule.weightSpace V ν).toSubmodule.baseChange K) :
    (h.weightOperators hV).1 μ w = 0 := by
  have h1 := (forall_mem_baseChange_iff (LieModule.weightSpace V ν).toSubmodule
    ((h.weightOperators hV).1 μ) (0 : K)).2 (fun v hv => by
      rw [proj_tmul, weightProjection_apply_of_mem_of_ne b V hV hne hv, tmul_zero,
        zero_smul]) w hw
  rw [h1, zero_smul]

/-- The projection of `μ` takes its values in the weight space `V_μ`, extended to `K`. -/
theorem proj_apply_mem (μ : Module.Dual ℂ H) (w : K ⊗[ℂ] V) :
    (h.weightOperators hV).1 μ w ∈ (LieModule.weightSpace V μ).toSubmodule.baseChange K := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul c v =>
    rw [proj_tmul]
    refine Submodule.tmul_mem_baseChange_of_mem c ?_
    rw [← range_weightProjection b V hV μ]
    exact LinearMap.mem_range_self _ v
  | add w₁ w₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

/-- The image of the projection of `μ` is the weight space `V_μ`, extended to `K`. -/
theorem range_proj (μ : Module.Dual ℂ H) :
    LinearMap.range ((h.weightOperators hV).1 μ) =
      (LieModule.weightSpace V μ).toSubmodule.baseChange K := by
  refine le_antisymm ?_ fun w hw => ⟨w, proj_apply_of_mem h hV hw⟩
  rintro _ ⟨w, rfl⟩
  exact proj_apply_mem h hV μ w

/-- The projections are idempotent. -/
theorem proj_mul_self (μ : Module.Dual ℂ H) :
    (h.weightOperators hV).1 μ * (h.weightOperators hV).1 μ =
      (h.weightOperators hV).1 μ :=
  LinearMap.ext fun w => proj_apply_of_mem h hV (proj_apply_mem h hV μ w)

/-- The projections of two different weights annihilate each other. -/
theorem proj_mul_of_ne {μ ν : Module.Dual ℂ H} (hne : μ ≠ ν) :
    (h.weightOperators hV).1 μ * (h.weightOperators hV).1 ν = 0 :=
  LinearMap.ext fun w => proj_apply_of_mem_of_ne h hV hne.symm (proj_apply_mem h hV ν w)

/-- The projections split the space `K ⊗ V` into the weight spaces of `V`: their sum over any
finite set of linear forms that contains all the weights of `V` is the identity. -/
theorem sum_proj (S : Finset (Module.Dual ℂ H))
    (hS : ∀ μ : Module.Dual ℂ H, LieModule.weightSpace V μ ≠ ⊥ → μ ∈ S) :
    ∑ μ ∈ S, (h.weightOperators hV).1 μ = 1 := by
  have h1 := congrArg (LinearMap.baseChangeHom ℂ K V V) (sum_weightProjection b V hV S hS)
  rw [map_sum] at h1
  exact h1.trans (LinearMap.baseChange_one ℂ V)

/-- The projection of a linear form `μ` that is not a weight of `V` is zero. -/
theorem proj_eq_zero {μ : Module.Dual ℂ H} (hμ : LieModule.weightSpace V μ = ⊥) :
    (h.weightOperators hV).1 μ = 0 := by
  refine LinearMap.ext fun w => ?_
  have h1 := proj_apply_mem h hV μ w
  rw [hμ, LieSubmodule.bot_toSubmodule, Submodule.baseChange_bot, Submodule.mem_bot] at h1
  exact h1

/-- The first component is determined by the weight spaces: an operator on `K ⊗ V` that fixes
the weight space `V_μ` and kills the weight space of every other weight, all extended to `K`,
is the projection of `μ`. -/
theorem eq_proj (μ : Module.Dual ℂ H) (P : Module.End K (K ⊗[ℂ] V))
    (h1 : ∀ w ∈ (LieModule.weightSpace V μ).toSubmodule.baseChange K, P w = w)
    (h2 : ∀ ν : Module.Dual ℂ H, ν ≠ μ →
      ∀ w ∈ (LieModule.weightSpace V ν).toSubmodule.baseChange K, P w = 0) :
    P = (h.weightOperators hV).1 μ := by
  have hsum := sum_proj h hV (b.finite_lieWeightSpace_ne_bot V).toFinset
    fun ν hν => (Set.Finite.mem_toFinset _).2 hν
  refine LinearMap.ext fun w => ?_
  have hw : w =
      ∑ ν ∈ (b.finite_lieWeightSpace_ne_bot V).toFinset, (h.weightOperators hV).1 ν w := by
    rw [← LinearMap.sum_apply, hsum, Module.End.one_apply]
  rw [hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hν : ν = μ
  · subst hν
    rw [h1 _ (proj_apply_mem h hV ν w), proj_apply_of_mem h hV (proj_apply_mem h hV ν w)]
  · rw [h2 ν hν _ (proj_apply_mem h hV ν w),
      proj_apply_of_mem_of_ne h hV hν (proj_apply_mem h hV ν w)]

/-- The operator of `K_i` acts on the weight space `V_μ` of an integral weight `μ` as
multiplication by `q_i ^ μ(h i)`, where `q_i = q ^ (d i)`. -/
theorem K_apply_of_mem {μ : Module.Dual ℂ H} {x : ι → ℤ} (hx : ∀ i, μ (b.h' i) = x i)
    {w : K ⊗[ℂ] V} (hw : w ∈ (LieModule.weightSpace V μ).toSubmodule.baseChange K) (i : ι) :
    (h.weightOperators hV).2.1 i w = (((q ^ C.d i) ^ x i : Kˣ) : K) • w :=
  h μ x hx w hw i

/-- On the image of the projection of an integral weight `μ` the operator of `K_i` is the
scalar `q_i ^ μ(h i)`. -/
theorem K_mul_proj {μ : Module.Dual ℂ H} {x : ι → ℤ} (hx : ∀ i, μ (b.h' i) = x i) (i : ι) :
    (h.weightOperators hV).2.1 i * (h.weightOperators hV).1 μ =
      (((q ^ C.d i) ^ x i : Kˣ) : K) • (h.weightOperators hV).1 μ :=
  LinearMap.ext fun w => K_apply_of_mem h hV hx (proj_apply_mem h hV μ w) i

/-- The operators of the `K_i` are determined by the weights: for a finite set `S` of linear
forms that contains all the weights of `V`, and integers `x μ i` equal to `μ (h i)` for every
weight `μ`, the operator of `K_i` is the sum over `S` of the projections of the `μ`, each
multiplied by `q_i ^ (x μ i)`. -/
theorem K_eq_sum_proj (S : Finset (Module.Dual ℂ H))
    (hS : ∀ μ : Module.Dual ℂ H, LieModule.weightSpace V μ ≠ ⊥ → μ ∈ S)
    (x : Module.Dual ℂ H → ι → ℤ)
    (hx : ∀ μ : Module.Dual ℂ H, LieModule.weightSpace V μ ≠ ⊥ → ∀ i, μ (b.h' i) = x μ i)
    (i : ι) :
    (h.weightOperators hV).2.1 i =
      ∑ μ ∈ S, (((q ^ C.d i) ^ x μ i : Kˣ) : K) • (h.weightOperators hV).1 μ := by
  conv_lhs => rw [← mul_one ((h.weightOperators hV).2.1 i), ← sum_proj h hV S hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : LieModule.weightSpace V μ = ⊥
  · rw [proj_eq_zero h hV hμ, mul_zero, smul_zero]
  · exact K_mul_proj h hV (hx μ hμ) i

/-- The weights of `V` are integral, so the last two tests apply to all of them: a linear form
with a nonzero weight space takes integer values on the simple coroots. -/
theorem exists_int_of_proj_ne_zero {μ : Module.Dual ℂ H}
    (hμ : (h.weightOperators hV).1 μ ≠ 0) : ∃ x : ι → ℤ, ∀ i, μ (b.h' i) = x i :=
  b.exists_int_of_lieWeightSpace_ne_bot fun h0 => hμ (proj_eq_zero h hV h0)

/-- The operators of the `K_i` are invertible. -/
theorem isUnit_K (i : ι) : IsUnit ((h.weightOperators hV).2.1 i) :=
  (Uq.isUnit_K _).map ρ

/-- The operator of `E_i` maps the weight space `V_μ` into `V_(μ + α_i)`, where `α_i` is the
`i`-th simple root, the linear form `LieAlgebra.Basis.baseSupp` of Mathlib. -/
theorem E_apply_mem [Fintype ι] {μ : Module.Dual ℂ H} {w : K ⊗[ℂ] V}
    (hw : w ∈ (LieModule.weightSpace V μ).toSubmodule.baseChange K) (i : ι) :
    (h.weightOperators hV).2.2.1 i w ∈
      (LieModule.weightSpace V (μ + b.baseSupp i)).toSubmodule.baseChange K := by
  by_cases hμ : LieModule.weightSpace V μ = ⊥
  · rw [hμ, LieSubmodule.bot_toSubmodule, Submodule.baseChange_bot, Submodule.mem_bot] at hw
    rw [hw, map_zero]
    exact zero_mem _
  obtain ⟨x, hx⟩ := b.exists_int_of_lieWeightSpace_ne_bot hμ
  have hspan := b.span_integral_weightVectors V hV
  have hw' : RepModule.of ρ w ∈
      weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) := by
    rw [weightSpace_eq_of_isQuantumDeformation b V C hC q hq ρ hspan h hx]
    exact Submodule.mem_map_of_mem hw
  have h2 := E_smul_mem_weightSpace hw' i
  have hx' : ∀ j, (μ + b.baseSupp i) (b.h' j) = ((x + C.simpleRoot i) j : ℤ) := by
    intro j
    rw [LinearMap.add_apply, hx, LieAlgebra.Basis.baseSupp_apply_h', Pi.add_apply,
      CartanDatum.simpleRoot, hC j i]
    push_cast
    rfl
  rw [LatticeDatum.rootLattice_pairing, ← C.weight_add,
    weightSpace_eq_of_isQuantumDeformation b V C hC q hq ρ hspan h hx'] at h2
  obtain ⟨w', hw', e⟩ := h2
  rw [RepModule.smul_of] at e
  have e' : w' = ρ (Uq.E K q (RootDatum.rootLattice C) i) w := (RepModule.of ρ).injective e
  rw [e'] at hw'
  exact hw'

/-- The operator of `F_i` maps the weight space `V_μ` into `V_(μ - α_i)`, where `α_i` is the
`i`-th simple root. -/
theorem F_apply_mem [Fintype ι] {μ : Module.Dual ℂ H} {w : K ⊗[ℂ] V}
    (hw : w ∈ (LieModule.weightSpace V μ).toSubmodule.baseChange K) (i : ι) :
    (h.weightOperators hV).2.2.2 i w ∈
      (LieModule.weightSpace V (μ - b.baseSupp i)).toSubmodule.baseChange K := by
  by_cases hμ : LieModule.weightSpace V μ = ⊥
  · rw [hμ, LieSubmodule.bot_toSubmodule, Submodule.baseChange_bot, Submodule.mem_bot] at hw
    rw [hw, map_zero]
    exact zero_mem _
  obtain ⟨x, hx⟩ := b.exists_int_of_lieWeightSpace_ne_bot hμ
  have hspan := b.span_integral_weightVectors V hV
  have hw' : RepModule.of ρ w ∈
      weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) := by
    rw [weightSpace_eq_of_isQuantumDeformation b V C hC q hq ρ hspan h hx]
    exact Submodule.mem_map_of_mem hw
  have h2 := F_smul_mem_weightSpace hw' i
  have hx' : ∀ j, (μ - b.baseSupp i) (b.h' j) = ((x - C.simpleRoot i) j : ℤ) := by
    intro j
    rw [LinearMap.sub_apply, hx, LieAlgebra.Basis.baseSupp_apply_h', Pi.sub_apply,
      CartanDatum.simpleRoot, hC j i]
    push_cast
    rfl
  rw [LatticeDatum.rootLattice_pairing, ← C.weight_sub,
    weightSpace_eq_of_isQuantumDeformation b V C hC q hq ρ hspan h hx'] at h2
  obtain ⟨w', hw', e⟩ := h2
  rw [RepModule.smul_of] at e
  have e' : w' = ρ (Uq.F K q (RootDatum.rootLattice C) i) w := (RepModule.of ρ).injective e
  rw [e'] at hw'
  exact hw'

/-- In terms of the projections: the operator of `E_i` carries the image of the projection of
`μ` into the image of the projection of `μ + α_i`, and the operator of `F_i` carries it into the
image of the projection of `μ - α_i`. -/
theorem proj_mul_E_mul_proj [Fintype ι] (μ : Module.Dual ℂ H) (i : ι) :
    (h.weightOperators hV).1 (μ + b.baseSupp i) * (h.weightOperators hV).2.2.1 i *
        (h.weightOperators hV).1 μ =
      (h.weightOperators hV).2.2.1 i * (h.weightOperators hV).1 μ ∧
    (h.weightOperators hV).1 (μ - b.baseSupp i) * (h.weightOperators hV).2.2.2 i *
        (h.weightOperators hV).1 μ =
      (h.weightOperators hV).2.2.2 i * (h.weightOperators hV).1 μ :=
  ⟨LinearMap.ext fun w => proj_apply_of_mem h hV (E_apply_mem h hV (proj_apply_mem h hV μ w) i),
    LinearMap.ext fun w => proj_apply_of_mem h hV (F_apply_mem h hV (proj_apply_mem h hV μ w) i)⟩

/-- The operators of `K_i` and `E_j` satisfy the relation `K_i E_j = q_i ^ (a i j) E_j K_i` of
the quantum group, and the operators of `K_i` and `F_j` the relation
`K_i F_j = q_i ^ (-a i j) F_j K_i`. -/
theorem K_mul_E_and_K_mul_F (i j : ι) :
    (h.weightOperators hV).2.1 i * (h.weightOperators hV).2.2.1 j =
        (((q ^ C.d i) ^ C.cartan i j : Kˣ) : K) •
          ((h.weightOperators hV).2.2.1 j * (h.weightOperators hV).2.1 i) ∧
      (h.weightOperators hV).2.1 i * (h.weightOperators hV).2.2.2 j =
        (((q ^ C.d i) ^ (-C.cartan i j) : Kˣ) : K) •
          ((h.weightOperators hV).2.2.2 j * (h.weightOperators hV).2.1 i) := by
  constructor
  · have h1 := congrArg ρ (Uq.K_mul_E (k := K) (q := q) (R := RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i) j)
    rw [map_mul, map_smul, map_mul, LatticeDatum.pairing_root, zpow_mul, zpow_natCast] at h1
    exact h1
  · have h1 := congrArg ρ (Uq.K_mul_F (k := K) (q := q) (R := RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i) j)
    rw [map_mul, map_smul, map_mul, LatticeDatum.pairing_root, ← mul_neg, zpow_mul,
      zpow_natCast] at h1
    exact h1

/-- The operators of `E_i` and `F_i` satisfy the relation
`E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` of the quantum group, here multiplied by
`(q_i - q_i⁻¹) K_i`; the operators of `E_i` and `F_j` commute for `i ≠ j`. -/
theorem E_mul_F_sub_mul_K (i : ι) :
    ((((q ^ C.d i : Kˣ) : K) - (((q ^ C.d i)⁻¹ : Kˣ) : K)) •
        ((h.weightOperators hV).2.2.1 i * (h.weightOperators hV).2.2.2 i -
          (h.weightOperators hV).2.2.2 i * (h.weightOperators hV).2.2.1 i)) *
        (h.weightOperators hV).2.1 i =
      (h.weightOperators hV).2.1 i * (h.weightOperators hV).2.1 i - 1 ∧
    ∀ j, i ≠ j → (h.weightOperators hV).2.2.1 i * (h.weightOperators hV).2.2.2 j =
      (h.weightOperators hV).2.2.2 j * (h.weightOperators hV).2.2.1 i := by
  constructor
  · have hc := val_pow_sub_inv_ne_zero hq (C.d_pos i)
    have h1 : ((((q ^ C.d i : Kˣ) : K) - (((q ^ C.d i)⁻¹ : Kˣ) : K)) •
        (Uq.E K q (RootDatum.rootLattice C) i * Uq.F K q (RootDatum.rootLattice C) i -
          Uq.F K q (RootDatum.rootLattice C) i * Uq.E K q (RootDatum.rootLattice C) i)) *
        Uq.K K q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) =
      Uq.K K q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) *
        Uq.K K q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) - 1 := by
      rw [Uq.E_mul_F_sub, smul_smul, mul_inv_cancel₀ hc, one_smul, sub_mul, Uq.K_neg_mul_K]
    have h2 := congrArg ρ h1
    rw [map_sub, map_mul, map_mul, map_smul, map_sub, map_mul, map_mul, map_one] at h2
    exact h2
  · intro j hij
    have h1 := congrArg ρ (Uq.E_mul_F_comm (k := K) (q := q) (R := RootDatum.rootLattice C) hij)
    rw [map_mul, map_mul] at h1
    exact h1

end Operators

/-! ### The Weyl modules of quantum `sl₂` -/

section Weyl

open Sl2Chevalley

variable {K : Type*} [Field K] [Algebra ℂ K] (d : ℕ) (hd : 0 < d) (n : ℕ) (q : Kˣ)
  (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)

/-- An example: the Weyl module of dimension `n + 1` of quantum `sl₂`, on the space
`K ⊗ V(n)`, is a quantum deformation of the module `V(n)` of `sl₂`, and `V(n)` is a weight
module. So this deformation has weight operators. -/
theorem weyl_isQuantumDeformation :
    IsQuantumDeformation (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd) (fun _ _ => rfl) q hq
        (irrepWeylRep d hd n q hq) ∧
      ⨆ μ : Module.Dual ℂ (cartan ℂ), (LieModule.weightSpace (Irrep ℂ n) μ).toSubmodule = ⊤ :=
  ⟨isQuantumDeformation_irrepWeylRep d hd n q hq, iSup_weightSpace_irrep n⟩

/-- The example without hypotheses: the Weyl module has weight operators, and in them the
operator `K` multiplies the basis vector `e_j` by `(q ^ d) ^ (n - 2 j)`, the operator `E` kills
`e_0` and the operator `F` kills `e_n`. -/
theorem weyl_exists_weightOperators :
    ∃ (h : IsQuantumDeformation (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd)
        (fun _ _ => rfl) q hq (irrepWeylRep d hd n q hq))
      (hV : ⨆ μ : Module.Dual ℂ (cartan ℂ),
        (LieModule.weightSpace (Irrep ℂ n) μ).toSubmodule = ⊤),
      (∀ j : Fin (n + 1),
        (h.weightOperators hV).2.1 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) =
          (((q ^ d) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Kˣ) : K) •
            ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j)) ∧
        (h.weightOperators hV).2.2.1 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n 0) = 0 ∧
        (h.weightOperators hV).2.2.2 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n (Fin.last n)) = 0 :=
  ⟨isQuantumDeformation_irrepWeylRep d hd n q hq, iSup_weightSpace_irrep n,
    fun j => irrepWeylRep_K_root_tmul d hd n q hq j, irrepWeylRep_E_tmul_zero d hd n q hq,
    irrepWeylRep_F_tmul_last d hd n q hq⟩

variable
  (h : IsQuantumDeformation (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd) (fun _ _ => rfl) q
    hq (irrepWeylRep d hd n q hq))
  (hV : ⨆ μ : Module.Dual ℂ (cartan ℂ), (LieModule.weightSpace (Irrep ℂ n) μ).toSubmodule = ⊤)

/-- In the Weyl module the operator `K` multiplies the basis vector `e_j` by
`(q ^ d) ^ (n - 2 j)`: the vector `e_j` of `V(n)` has the weight `n - 2 j`. -/
theorem weyl_K_tmul (j : Fin (n + 1)) :
    (h.weightOperators hV).2.1 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) =
      (((q ^ d) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Kˣ) : K) •
        ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) :=
  irrepWeylRep_K_root_tmul d hd n q hq j

/-- In the Weyl module the operator `E` kills the basis vector `e_0`, of the highest weight. -/
theorem weyl_E_tmul_zero :
    (h.weightOperators hV).2.2.1 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n 0) = 0 :=
  irrepWeylRep_E_tmul_zero d hd n q hq

/-- In the Weyl module the operator `E` sends `e_(j + 1)` to `[n - j] e_j`, a quantum integer at
`q ^ d`: it raises the weight `n - 2 (j + 1)` by the simple root `2`. -/
theorem weyl_E_tmul_succ (j : ℕ) (hj : j + 1 < n + 1) :
    (h.weightOperators hV).2.2.1 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n ⟨j + 1, hj⟩) =
      qInt (q ^ d) ((n - j : ℕ) : ℤ) •
        ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n ⟨j, Nat.lt_of_succ_lt hj⟩) :=
  irrepWeylRep_E_tmul_succ d hd n q hq j hj

/-- In the Weyl module the operator `F` sends `e_j` to `[j + 1] e_(j + 1)`, a quantum integer at
`q ^ d`: it lowers the weight `n - 2 j` by the simple root `2`. -/
theorem weyl_F_tmul (j : ℕ) (hj : j + 1 < n + 1) :
    (h.weightOperators hV).2.2.2 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n ⟨j, Nat.lt_of_succ_lt hj⟩) =
      qInt (q ^ d) ((j + 1 : ℕ) : ℤ) • ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n ⟨j + 1, hj⟩) :=
  irrepWeylRep_F_tmul d hd n q hq j hj

/-- In the Weyl module the operator `F` kills the basis vector `e_n`, of the lowest weight. -/
theorem weyl_F_tmul_last :
    (h.weightOperators hV).2.2.2 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n (Fin.last n)) = 0 :=
  irrepWeylRep_F_tmul_last d hd n q hq

/-- In the Weyl module the projection of `μ` fixes the basis vector `e_j` when `μ` is its
weight, the linear form with the value `n - 2 j` on `h`. -/
theorem weyl_proj_tmul_of_eq {μ : Module.Dual ℂ (cartan ℂ)} (j : Fin (n + 1))
    (hμ : μ ((basis ℂ).h' ()) = (((n : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : ℂ)) :
    (h.weightOperators hV).1 μ ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) =
      (1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j := by
  refine proj_apply_of_mem h hV (Submodule.tmul_mem_baseChange_of_mem 1 ?_)
  rw [LieSubmodule.mem_toSubmodule, (basis ℂ).mem_lieWeightSpace_iff]
  intro _
  rw [hμ]
  exact h_lie_irrepBasisVector ℂ n j

/-- In the Weyl module the projection of `μ` kills the basis vector `e_j` when `μ` is not its
weight. -/
theorem weyl_proj_tmul_of_ne {μ : Module.Dual ℂ (cartan ℂ)} (j : Fin (n + 1))
    (hμ : μ ((basis ℂ).h' ()) ≠ (((n : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : ℂ)) :
    (h.weightOperators hV).1 μ ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) = 0 := by
  obtain ⟨ν, hν⟩ := (basis ℂ).exists_dual fun _ => (((n : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : ℂ)
  have hne : ν ≠ μ := fun e => hμ (by rw [← e, hν])
  refine proj_apply_of_mem_of_ne h hV hne (Submodule.tmul_mem_baseChange_of_mem 1 ?_)
  rw [LieSubmodule.mem_toSubmodule, (basis ℂ).mem_lieWeightSpace_iff]
  intro _
  rw [hν]
  exact h_lie_irrepBasisVector ℂ n j

/-- The operators `E` and `F` of the Weyl module of dimension at least two are different, and
neither is zero: `E` kills `e_0` and `F` does not, `F` kills `e_n` and `E` does not. -/
theorem weyl_E_ne_F (hn : n ≠ 0) :
    (h.weightOperators hV).2.2.1 () ≠ (h.weightOperators hV).2.2.2 () ∧
      (h.weightOperators hV).2.2.1 () ≠ 0 ∧ (h.weightOperators hV).2.2.2 () ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hF : (h.weightOperators hV).2.2.2 () ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ (m + 1) 0) ≠ 0 := by
    have h1 := weyl_F_tmul d hd (m + 1) q hq h hV 0 (by omega)
    have h2 : (⟨0, Nat.lt_of_succ_lt (by omega : 0 + 1 < m + 1 + 1)⟩ : Fin (m + 1 + 1)) = 0 := rfl
    rw [h2] at h1
    rw [h1]
    exact smul_ne_zero (qInt_pow_ne_zero hq hd (by norm_num))
      (one_tmul_irrepBasisVector_ne_zero (m + 1) _)
  have hE : (h.weightOperators hV).2.2.1 ()
      ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ (m + 1) ⟨0 + 1, by omega⟩) ≠ 0 := by
    rw [weyl_E_tmul_succ d hd (m + 1) q hq h hV 0 (by omega)]
    exact smul_ne_zero (qInt_pow_ne_zero hq hd (Int.natCast_ne_zero.2 (by omega)))
      (one_tmul_irrepBasisVector_ne_zero (m + 1) _)
  refine ⟨fun e => hF ?_, fun e => hE ?_, fun e => hF ?_⟩
  · rw [← e]
    exact weyl_E_tmul_zero d hd (m + 1) q hq h hV
  · rw [e, LinearMap.zero_apply]
  · rw [e, LinearMap.zero_apply]

/-- Something that is not the weight operators: for the Weyl module of dimension at least two,
the quadruple with the operators of `E` and `F` exchanged is not the quadruple of weight
operators. -/
theorem weyl_weightOperators_ne_swap (hn : n ≠ 0) :
    h.weightOperators hV ≠
      ((h.weightOperators hV).1, (h.weightOperators hV).2.1, (h.weightOperators hV).2.2.2,
        (h.weightOperators hV).2.2.1) :=
  fun e => (weyl_E_ne_F d hd n q hq h hV hn).1 (congrFun (congrArg (fun t => t.2.2.1) e) ())

/-- The operator `K` of the Weyl module of dimension at least two is not the identity, and it is
not its own inverse: on `e_0` it is multiplication by `q ^ (d n)`, and `q` is not a root of
unity. -/
theorem weyl_K_ne_one (hn : n ≠ 0) :
    (h.weightOperators hV).2.1 () ≠ 1 ∧
      (h.weightOperators hV).2.1 () * (h.weightOperators hV).2.1 () ≠ 1 := by
  have h1 := weyl_K_tmul d hd n q hq h hV 0
  have hne := one_tmul_irrepBasisVector_ne_zero (K := K) n 0
  have h0 : (n : ℤ) - 2 * (((0 : Fin (n + 1)) : ℕ) : ℤ) = n := by simp
  rw [h0, zpow_natCast, ← pow_mul] at h1
  constructor
  · intro e
    rw [e, Module.End.one_apply] at h1
    have h2 : ((1 : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n 0) =
        ((q ^ (d * n) : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n 0) := by
      rw [Units.val_one, one_smul]
      exact h1
    exact hq (d * n) (Nat.mul_ne_zero hd.ne' hn) (Units.ext (smul_left_injective K hne h2)).symm
  · intro e
    have h3 := LinearMap.congr_fun e ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n 0)
    rw [Module.End.mul_apply, h1, map_smul, h1, smul_smul, Module.End.one_apply,
      ← Units.val_mul, ← pow_add] at h3
    have h2 : ((q ^ (d * n + d * n) : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n 0) =
        ((1 : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n 0) := by
      rw [Units.val_one, one_smul]
      exact h3
    exact hq (d * n + d * n) (by have := Nat.mul_ne_zero hd.ne' hn; omega)
      (Units.ext (smul_left_injective K hne h2))

/-- No projection of the Weyl module of dimension at least two is the identity: the vectors
`e_0` and `e_n` have different weights, and the projection of `μ` kills one of them. -/
theorem weyl_proj_ne_one (hn : n ≠ 0) (μ : Module.Dual ℂ (cartan ℂ)) :
    (h.weightOperators hV).1 μ ≠ 1 := by
  intro e
  have key : ∀ j : Fin (n + 1),
      μ ((basis ℂ).h' ()) = (((n : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : ℂ) := by
    intro j
    by_contra hj
    have h1 := weyl_proj_tmul_of_ne d hd n q hq h hV j hj
    rw [e, Module.End.one_apply] at h1
    exact one_tmul_irrepBasisVector_ne_zero n j h1
  have h1 := (key 0).symm.trans (key (Fin.last n))
  have h2 : (n : ℤ) - 2 * (((0 : Fin (n + 1)) : ℕ) : ℤ) =
      (n : ℤ) - 2 * (((Fin.last n : Fin (n + 1)) : ℕ) : ℤ) := by exact_mod_cast h1
  simp only [Fin.val_zero, Fin.val_last] at h2
  exact hn (by omega)

end Weyl

/-! ### The trivial deformation -/

section Trivial

open QuantumDeformationSanity

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V] {K : Type*} [Field K] [Algebra ℂ K] {C : CartanDatum ι}
  {hC : ∀ i j, C.cartan i j = b.A j i} {q : Kˣ} {hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1}
  [LieModule.IsTrivial L V]

/-- A trivial module `V` is a weight module, of the single weight zero, and the trivial action
of the quantum group on `K ⊗ V` is a quantum deformation of it. -/
theorem trivial_isQuantumDeformation :
    IsQuantumDeformation b V C hC q hq (trivialRep V C q) ∧
      ⨆ μ : Module.Dual ℂ H, (LieModule.weightSpace V μ).toSubmodule = ⊤ := by
  refine ⟨isQuantumDeformation_trivial b V C hC q hq, eq_top_iff.2 fun v _ => ?_⟩
  refine Submodule.mem_iSup_of_mem 0 ?_
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
  intro x
  rw [LieSubalgebra.coe_bracket_of_module, trivial_lie_zero, LinearMap.zero_apply, zero_smul]

/-- The weight operators of the trivial deformation of a trivial module: the operators of `E_i`
and `F_i` are zero, the operator of `K_i` is the identity and so is the projection of the
weight zero, the only weight. -/
theorem trivial_weightOperators (h : IsQuantumDeformation b V C hC q hq (trivialRep V C q))
    (hV : ⨆ μ : Module.Dual ℂ H, (LieModule.weightSpace V μ).toSubmodule = ⊤) (i : ι) :
    (h.weightOperators hV).2.2.1 i = 0 ∧ (h.weightOperators hV).2.2.2 i = 0 ∧
      (h.weightOperators hV).2.1 i = 1 ∧ (h.weightOperators hV).1 0 = 1 := by
  refine ⟨LinearMap.ext fun w => ?_, LinearMap.ext fun w => ?_, LinearMap.ext fun w => ?_,
    LinearMap.ext fun w => ?_⟩
  · show trivialRep V C q _ w = _
    rw [trivialRep, Uq.scalarRep_apply, Uq.trivialHom_E, zero_smul, LinearMap.zero_apply]
  · show trivialRep V C q _ w = _
    rw [trivialRep, Uq.scalarRep_apply, Uq.trivialHom_F, zero_smul, LinearMap.zero_apply]
  · show trivialRep V C q _ w = _
    rw [trivialRep, Uq.scalarRep_apply, Uq.trivialHom_K, one_smul, Module.End.one_apply]
  · rw [Module.End.one_apply]
    refine proj_apply_of_mem h hV ?_
    have h0 : (LieModule.weightSpace V (0 : Module.Dual ℂ H)).toSubmodule = ⊤ := by
      refine eq_top_iff.2 fun v _ => ?_
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
      intro x
      rw [LieSubalgebra.coe_bracket_of_module, trivial_lie_zero, LinearMap.zero_apply,
        zero_smul]
    rw [h0, Submodule.baseChange_top]
    trivial

/-- The example without hypotheses: the trivial deformation of a trivial module has weight
operators, and they are the ones just described. -/
theorem trivial_exists_weightOperators (i : ι) :
    ∃ (h : IsQuantumDeformation b V C hC q hq (trivialRep V C q))
      (hV : ⨆ μ : Module.Dual ℂ H, (LieModule.weightSpace V μ).toSubmodule = ⊤),
      (h.weightOperators hV).2.2.1 i = 0 ∧ (h.weightOperators hV).2.2.2 i = 0 ∧
        (h.weightOperators hV).2.1 i = 1 ∧ (h.weightOperators hV).1 0 = 1 :=
  have h := trivial_isQuantumDeformation (b := b) (V := V) (K := K) (C := C) (hC := hC) (q := q)
    (hq := hq)
  ⟨h.1, h.2, trivial_weightOperators h.1 h.2 i⟩

end Trivial

end WeightOperatorsSanity

end QuantumGroup
