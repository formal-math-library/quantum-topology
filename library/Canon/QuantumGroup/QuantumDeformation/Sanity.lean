import Canon.QuantumGroup.QuantumDeformation
import Canon.QuantumGroup.Deformation.Sanity
import Canon.Lemmas.QuantumGroup.BaseChangeRep
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Lemmas.QuantumGroup.TypeOne
import Canon.Lemmas.QuantumGroup.WeightModule

/-!
# Tests for quantum deformations of a module of a semisimple Lie algebra

Throughout, `q` is not a root of unity, as the definition requires.

* The condition on generators: an action is a quantum deformation exactly when `K_i` multiplies
  `1 ⊗ v` by `q ^ (d i * x i)` for every vector `v` of `V` on which each simple coroot `h i` acts
  by an integer `x i`; the weights can be read off a linear form on the Cartan subalgebra or off
  the Chevalley generators.
* A quantum deformation has the weights of `V`: the vectors `1 ⊗ v`, for `v` of weight `μ`, are
  weight vectors of the module of the quantum group; when `V` is spanned by its vectors of
  integral weight the module is of type 1, its weight spaces are the weight spaces of `V`
  extended to `K`, and they have the dimensions of the weight spaces of `V`.
* Trivial modules: the trivial action on `K ⊗ V` is a quantum deformation of a trivial module
  `V`; an action through signs is one only when all signs are `1`.
* The modules `V(n)` of `sl₂`, for every symmetrizer `d`: the Weyl module of dimension `n + 1`
  of quantum `sl₂` is a quantum deformation of `V(n)`, of type 1; in every quantum deformation
  of `V(n)` the generator `K` multiplies `1 ⊗ e_0` by `(q ^ d) ^ n`; the trivial action on
  `K ⊗ V(n)` is not a quantum deformation for `n ≠ 0`; the Weyl module carried to `K ⊗ V(1)`
  along a skew identification is isomorphic to a quantum deformation and is not one.
* The module `QuantumGroup.deformation` of `V(n)` is the module of a quantum deformation of
  `V(n)`.
* For a complex number `q` a quantum deformation is an action on `V` itself.
-/

namespace QuantumGroup

namespace QuantumDeformationSanity

open TensorProduct LieAlgebra

/-! ### The condition on generators -/

section Criterion

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V] {K : Type*} [Field K] [Algebra ℂ K] (C : CartanDatum ι)
  (hC : ∀ i j, C.cartan i j = b.A j i) (q : Kˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (ρ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Module.End K (K ⊗[ℂ] V))

/-- An action is a quantum deformation exactly when, for every weight `μ` of `V` with integer
values `x i` on the simple coroots and every vector `v` of weight `μ`, the generator `K_i`, the
one of the `i`-th basis vector of the root lattice, multiplies `1 ⊗ v` by `q ^ (d i * x i)`. -/
theorem isQuantumDeformation_iff_tmul :
    IsQuantumDeformation b V C hC q hq ρ ↔
      ∀ (μ : Module.Dual ℂ H) (x : ι → ℤ), (∀ i, μ (b.h' i) = x i) →
        ∀ v ∈ LieModule.weightSpace V μ, ∀ i,
          ρ (Uq.K K q _ (Finsupp.single i 1)) ((1 : K) ⊗ₜ[ℂ] v) =
            ((q ^ ((C.d i : ℤ) * x i) : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] v) := by
  unfold IsQuantumDeformation
  refine forall_congr' fun μ => forall_congr' fun x => forall_congr' fun hx => ?_
  have key : ∀ i, (((q ^ C.d i) ^ x i : Kˣ) : K) = ((q ^ ((C.d i : ℤ) * x i) : Kˣ) : K) :=
    fun i => by rw [zpow_mul, zpow_natCast]
  constructor
  · intro h v hv i
    rw [← key]
    exact (forall_mem_baseChange_iff (LieModule.weightSpace V μ).toSubmodule
      (ρ (Uq.K K q _ ((RootDatum.rootLattice C).root i))) _).1 (fun w hw => h w hw i) v hv
  · intro h w hw i
    exact (forall_mem_baseChange_iff (LieModule.weightSpace V μ).toSubmodule
      (ρ (Uq.K K q _ ((RootDatum.rootLattice C).root i))) _).2
      (fun v hv => by rw [key]; exact h v hv i) w hw

/-- An action is a quantum deformation exactly when, for every vector `v` of `V` on which each
simple coroot `h i` acts by an integer `x i`, the generator `K_i` multiplies `1 ⊗ v` by
`q ^ (d i * x i)`: the weights are read off the Chevalley generators. -/
theorem isQuantumDeformation_iff_lie :
    IsQuantumDeformation b V C hC q hq ρ ↔
      ∀ (x : ι → ℤ) (v : V), (∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v) → ∀ i,
        ρ (Uq.K K q _ (Finsupp.single i 1)) ((1 : K) ⊗ₜ[ℂ] v) =
          ((q ^ ((C.d i : ℤ) * x i) : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] v) := by
  rw [isQuantumDeformation_iff_tmul]
  constructor
  · intro h x v hv i
    obtain ⟨μ, hμ⟩ := b.exists_dual fun i => (x i : ℂ)
    refine h μ x hμ v ?_ i
    rw [b.mem_lieWeightSpace_iff]
    intro j
    rw [hμ j]
    exact hv j
  · intro h μ x hx v hv i
    refine h x v (fun j => ?_) i
    rw [← hx j]
    exact (b.mem_lieWeightSpace_iff μ v).1 hv j

/-- In a quantum deformation of `V` a vector `1 ⊗ v`, for `v` of weight `μ` in `V`, is a weight
vector of the module of the quantum group, of the weight with the coordinates `x i = μ (h i)`
in the fundamental weights. -/
theorem tmul_mem_weightSpace_of_isQuantumDeformation (h : IsQuantumDeformation b V C hC q hq ρ)
    {μ : Module.Dual ℂ H} {x : ι → ℤ} (hx : ∀ i, μ (b.h' i) = x i) {v : V}
    (hv : v ∈ LieModule.weightSpace V μ) :
    RepModule.of ρ ((1 : K) ⊗ₜ[ℂ] v) ∈
      weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) := by
  rw [mem_weightSpace_rootLattice_iff]
  intro i
  rw [RepModule.smul_of, CartanDatum.weight_single, one_mul, ← map_smul]
  congr 1
  exact (isQuantumDeformation_iff_tmul b V C hC q hq ρ).1 h μ x hx v hv i

/-- A quantum deformation of a module `V` that is spanned by its vectors of integral weight is a
module of type 1 of the quantum group. -/
theorem isTypeOne_of_isQuantumDeformation
    (hspan : Submodule.span ℂ {v : V | ∃ x : ι → ℤ, ∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v} = ⊤)
    (h : IsQuantumDeformation b V C hC q hq ρ) :
    IsTypeOne q (RootDatum.rootLattice C) (RepModule ρ) := by
  rw [isTypeOne_rootLattice_iff, eq_top_iff]
  have h1 : (⊤ : Submodule K (K ⊗[ℂ] V)) = Submodule.span K (TensorProduct.mk ℂ K V 1 ''
      {v : V | ∃ x : ι → ℤ, ∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v}) := by
    rw [← Submodule.baseChange_span, hspan, Submodule.baseChange_top]
  have h2 : ∀ w : K ⊗[ℂ] V, RepModule.of ρ w ∈ Submodule.span K {w : RepModule ρ |
      ∃ m : ι → ℤ, ∀ i, Uq.K K q (RootDatum.rootLattice C) (Finsupp.single i 1) • w =
        ((q ^ ((C.d i : ℤ) * m i) : Kˣ) : K) • w} := by
    intro w
    have hw : w ∈ (⊤ : Submodule K (K ⊗[ℂ] V)) := trivial
    rw [h1] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, ⟨x, hv⟩, rfl⟩ := hw
      refine Submodule.subset_span ⟨x, fun i => ?_⟩
      rw [RepModule.smul_of, ← map_smul]
      congr 1
      exact (isQuantumDeformation_iff_lie b V C hC q hq ρ).1 h x v hv i
    | zero => rw [map_zero]; exact zero_mem _
    | add w₁ w₂ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul a w _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ a h₁
  intro w _
  exact h2 ((RepModule.of ρ).symm w)

/-- A quantum deformation has the weights of `V`, with their multiplicities: for `q` not a root
of unity and `V` spanned by its vectors of integral weight, the weight space of the module of
the quantum group at the weight with coordinates `x i = μ (h i)` is the weight space `V_μ` of
`V`, extended to `K`. -/
theorem weightSpace_eq_of_isQuantumDeformation
    (hspan : Submodule.span ℂ {v : V | ∃ x : ι → ℤ, ∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v} = ⊤)
    (h : IsQuantumDeformation b V C hC q hq ρ) {μ : Module.Dual ℂ H} {x : ι → ℤ}
    (hx : ∀ i, μ (b.h' i) = x i) :
    weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) =
      ((LieModule.weightSpace V μ).toSubmodule.baseChange K).map
        (RepModule.of ρ).toLinearMap := by
  let A : (ι → ℤ) → Submodule K (RepModule ρ) := fun y =>
    Submodule.span K ((fun v => RepModule.of ρ ((1 : K) ⊗ₜ[ℂ] v)) ''
      {v : V | ∀ i, ⁅b.h i, v⁆ = (y i : ℂ) • v})
  have hle : ∀ y, A y ≤
      weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight y) := by
    intro y
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_weightSpace_rootLattice_iff]
    intro i
    rw [RepModule.smul_of, CartanDatum.weight_single, one_mul, ← map_smul]
    congr 1
    exact (isQuantumDeformation_iff_lie b V C hC q hq ρ).1 h y v hv i
  have hind : iSupIndep fun y : ι → ℤ =>
      weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight y) :=
    (iSupIndep_weightSpace hq).comp C.weight_injective
  have htop : ⨆ y, A y = ⊤ := by
    have h1 : (⊤ : Submodule K (K ⊗[ℂ] V)) = Submodule.span K (TensorProduct.mk ℂ K V 1 ''
        {v : V | ∃ x : ι → ℤ, ∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v}) := by
      rw [← Submodule.baseChange_span, hspan, Submodule.baseChange_top]
    have h2 : ∀ w : K ⊗[ℂ] V, RepModule.of ρ w ∈ ⨆ y, A y := by
      intro w
      have hw : w ∈ (⊤ : Submodule K (K ⊗[ℂ] V)) := trivial
      rw [h1] at hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v, ⟨y, hv⟩, rfl⟩ := hw
        exact Submodule.mem_iSup_of_mem y (Submodule.subset_span ⟨v, hv, rfl⟩)
      | zero => rw [map_zero]; exact zero_mem _
      | add w₁ w₂ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | smul a w _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ a h₁
    rw [eq_top_iff]
    intro w _
    exact h2 ((RepModule.of ρ).symm w)
  rw [← eq_of_le_of_iSupIndep_of_iSup_eq_top hle hind htop x, Submodule.baseChange_eq_span,
    Submodule.map_span]
  refine congrArg (Submodule.span K) (Set.ext fun w => ?_)
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(1 : K) ⊗ₜ[ℂ] v, ⟨v, ?_, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LieSubmodule.mem_toSubmodule, b.mem_lieWeightSpace_iff]
    intro i
    rw [hx i]
    exact hv i
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, fun i => ?_, rfl⟩
    rw [← hx i]
    exact (b.mem_lieWeightSpace_iff μ v).1 hv i

/-- The multiplicities of the weights do not change: under the same hypotheses the weight space
of a quantum deformation of `V` at the weight with coordinates `x i = μ (h i)` has the dimension
of the weight space `V_μ`. -/
theorem finrank_weightSpace_of_isQuantumDeformation
    (hspan : Submodule.span ℂ {v : V | ∃ x : ι → ℤ, ∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v} = ⊤)
    (h : IsQuantumDeformation b V C hC q hq ρ) {μ : Module.Dual ℂ H} {x : ι → ℤ}
    (hx : ∀ i, μ (b.h' i) = x i) :
    Module.finrank K (weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x)) =
      Module.finrank ℂ (LieModule.weightSpace V μ) := by
  rw [weightSpace_eq_of_isQuantumDeformation b V C hC q hq ρ hspan h hx,
    LinearEquiv.finrank_map_eq, Submodule.baseChange]
  have hinj : Function.Injective
      ((LieModule.weightSpace V μ).toSubmodule.subtype.baseChange K) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange]
  rfl

end Criterion

/-! ### Trivial modules -/

section Trivial

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V] {K : Type*} [Field K] [Algebra ℂ K] (C : CartanDatum ι)
  (hC : ∀ i j, C.cartan i j = b.A j i) (q : Kˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The trivial action of the quantum group on `K ⊗ V`: every `E_i` and `F_i` acts as zero and
every `K_μ` as the identity. -/
noncomputable def trivialRep :
    Uq K q (RootDatum.rootLattice C) →ₐ[K] Module.End K (K ⊗[ℂ] V) :=
  Uq.scalarRep (K ⊗[ℂ] V) (Uq.trivialHom q (RootDatum.rootLattice C))

/-- The sign action of the quantum group on `K ⊗ V` attached to an additive map `s` on the root
lattice: every `E_i` and `F_i` acts as zero and `K_μ` as the sign `(-1) ^ s μ`. -/
noncomputable def signRep (s : (ι →₀ ℤ) →+ ℤ) :
    Uq K q (RootDatum.rootLattice C) →ₐ[K] Module.End K (K ⊗[ℂ] V) :=
  Uq.scalarRep (K ⊗[ℂ] V) (Uq.signHom q (RootDatum.rootLattice C) s)

variable [LieModule.IsTrivial L V]

/-- The trivial action of the quantum group on `K ⊗ V` is a quantum deformation of a trivial
module `V`: the only weight of `V` is zero. -/
theorem isQuantumDeformation_trivial :
    IsQuantumDeformation b V C hC q hq (trivialRep V C q) := by
  rw [isQuantumDeformation_iff_lie]
  intro x v hv i
  rw [trivialRep, Uq.scalarRep_apply, Uq.trivialHom_K, one_smul]
  by_cases hv0 : v = 0
  · rw [hv0, tmul_zero, smul_zero]
  · have h1 : (x i : ℂ) • v = 0 := by rw [← hv i, trivial_lie_zero]
    have h2 : x i = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact_mod_cast h
      · exact absurd h hv0
    rw [h2, mul_zero, zpow_zero, Units.val_one, one_smul]

/-- A sign action on `K ⊗ V`, for a nonzero trivial module `V`, is a quantum deformation of `V`
only when all its signs are `1`: a module on which some `K_i` acts as `-1` is not of type 1 and
is not a quantum deformation. -/
theorem isQuantumDeformation_sign_iff [Nontrivial V] (s : (ι →₀ ℤ) →+ ℤ) :
    IsQuantumDeformation b V C hC q hq (signRep V C q s) ↔
      ∀ i, Even (s (Finsupp.single i 1)) := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hneg : ((-1 : Kˣ) : K) ≠ 1 := by
    rw [Units.val_neg, Units.val_one]
    intro h
    have h2 : (2 : K) = 0 := by linear_combination -h
    exact two_ne_zero h2
  rw [isQuantumDeformation_iff_lie]
  constructor
  · intro h i
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := h 0 v (fun j => by rw [trivial_lie_zero, Pi.zero_apply, Int.cast_zero, zero_smul]) i
    rw [signRep, Uq.scalarRep_apply, Uq.signHom_K, Pi.zero_apply, mul_zero, zpow_zero,
      Units.val_one] at h1
    rcases Int.even_or_odd (s (Finsupp.single i 1)) with he | ho
    · exact he
    · exfalso
      rw [ho.neg_one_zpow] at h1
      exact hneg (smul_left_injective K (one_tmul_ne_zero hv) h1)
  · intro h x v hv i
    rw [signRep, Uq.scalarRep_apply, Uq.signHom_K, (h i).neg_one_zpow, Units.val_one, one_smul]
    by_cases hv0 : v = 0
    · rw [hv0, tmul_zero, smul_zero]
    · have h1 : (x i : ℂ) • v = 0 := by rw [← hv i, trivial_lie_zero]
      have h2 : x i = 0 := by
        rcases smul_eq_zero.1 h1 with h | h
        · exact_mod_cast h
        · exact absurd h hv0
      rw [h2, mul_zero, zpow_zero, Units.val_one, one_smul]

end Trivial

/-! ### The modules of `sl₂` -/

section Sl2

open Sl2Chevalley Sl2Braiding DeformationSanity

variable {K : Type*} [Field K] [Algebra ℂ K] (d : ℕ) (hd : 0 < d) (n : ℕ) (q : Kˣ)
  (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)

/-- The Cartan datum with one index, Cartan matrix `(2)` and symmetrizer `d` has the Cartan
matrix of the Chevalley generators of `sl₂`. -/
theorem cartan_rankOne (i j : Unit) :
    (CartanDatum.rankOne d hd).cartan i j = (basis ℂ).A j i :=
  rfl

/-- The Weyl module of dimension `n + 1` of quantum `sl₂` with the symmetrizer `d`, as an action
on `K ⊗ V(n)`, where `V(n)` is the module of dimension `n + 1` of `sl₂`, with basis
`e_0, …, e_n` and `h e_j = (n - 2 j) e_j`. The Weyl module has the basis `e_0, …, e_n` with
`K e_j = (q ^ d) ^ (n - 2 j) e_j`, `E e_j = [n - j + 1] e_(j - 1)` and `F e_j = [j + 1] e_(j + 1)`,
quantum integers at `q ^ d`; it is carried over along the identification of `K ⊗ V(n)` with
`K ^ (n + 1)` that sends `1 ⊗ e_j` to `e_j`. -/
noncomputable def weylRep :
    Uq K q (RootDatum.rootLattice (CartanDatum.rankOne d hd)) →ₐ[K]
      Module.End K (K ⊗[ℂ] Irrep ℂ n) :=
  transportRep (irrepBaseChange n)
    (columnRep (Sl2Weyl.rep q (RootDatum.rootLattice (CartanDatum.rankOne d hd))
      ((CartanDatum.rankOne d hd).weight fun _ => (n : ℤ)) n (val_pow_sub_inv_ne_zero hq hd)
      (LatticeDatum.weight_rootLattice_root _ _ _)))

/-- The Weyl module of dimension `n + 1` of quantum `sl₂` is a quantum deformation of the module
`V(n)` of `sl₂`, for every symmetrizer `d`. -/
theorem isQuantumDeformation_weyl :
    IsQuantumDeformation (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd) (cartan_rankOne d hd) q
      hq (weylRep d hd n q hq) := by
  rw [isQuantumDeformation_iff_tmul]
  intro μ x hx v hv i
  rw [zpow_mul, zpow_natCast]
  exact irrepWeylRep_K_root_tmul_of_mem_weightSpace d hd n q hq (hx ()) hv

/-- The first basis vector of `V(n)` has the weight `n`. -/
theorem h_lie_top : ∀ i : Unit, ⁅(basis ℂ).h i, (Irrep.top : Irrep ℂ n)⁆ =
    (((fun _ => (n : ℤ)) : Unit → ℤ) i : ℂ) • (Irrep.top : Irrep ℂ n) := by
  intro _
  funext j
  show (⁅h ℂ, (Irrep.top : Irrep ℂ n)⁆ : Irrep ℂ n) j = _
  rw [Irrep.h_lie_apply, Irrep.smul_apply, Irrep.top_apply]
  by_cases hj : j = 0
  · rw [hj]
    simp
  · rw [if_neg hj, mul_zero, mul_zero]

/-- In a quantum deformation of `V(n)` the generator `K` multiplies the vector `1 ⊗ e_0` by
`q ^ (d n)`, the power `(q ^ d) ^ n` of `q_i = q ^ d`. -/
theorem K_tmul_top_of_isQuantumDeformation
    (ρ : Uq K q (RootDatum.rootLattice (CartanDatum.rankOne d hd)) →ₐ[K]
      Module.End K (K ⊗[ℂ] Irrep ℂ n))
    (h : IsQuantumDeformation (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd)
      (cartan_rankOne d hd) q hq ρ) :
    ρ (Uq.K K q _ (Finsupp.single () 1)) ((1 : K) ⊗ₜ[ℂ] (Irrep.top : Irrep ℂ n)) =
      ((q ^ ((d : ℤ) * n) : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] (Irrep.top : Irrep ℂ n)) :=
  (isQuantumDeformation_iff_lie (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd)
    (cartan_rankOne d hd) q hq ρ).1 h (fun _ => (n : ℤ)) Irrep.top (h_lie_top n) ()

/-- The trivial action of quantum `sl₂` on `K ⊗ V(n)` is not a quantum deformation of `V(n)` for
`n ≠ 0`: the vector `e_0` has the weight `n`, and `K` does not multiply `1 ⊗ e_0` by
`q ^ (d n)`. -/
theorem not_isQuantumDeformation_trivial_irrep (hn : n ≠ 0) :
    ¬ IsQuantumDeformation (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd) (cartan_rankOne d hd)
      q hq (trivialRep (Irrep ℂ n) (CartanDatum.rankOne d hd) q) := by
  intro h
  have h1 := K_tmul_top_of_isQuantumDeformation d hd n q hq _ h
  rw [trivialRep, Uq.scalarRep_apply, Uq.trivialHom_K, one_smul] at h1
  have htop : (Irrep.top : Irrep ℂ n) ≠ 0 := by
    intro h0
    have h2 := congrFun h0 0
    rw [Irrep.top_apply, if_pos rfl] at h2
    exact one_ne_zero h2
  have h2 : ((1 : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] (Irrep.top : Irrep ℂ n)) =
      ((q ^ ((d : ℤ) * n) : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] (Irrep.top : Irrep ℂ n)) := by
    rw [Units.val_one, one_smul]
    exact h1
  have hne : (1 : K) ⊗ₜ[ℂ] (Irrep.top : Irrep ℂ n) ≠ 0 := one_tmul_ne_zero htop
  have h3 : q ^ ((d : ℤ) * n) = 1 := (Units.ext (smul_left_injective K hne h2)).symm
  rw [← Nat.cast_mul, zpow_natCast] at h3
  exact hq (d * n) (Nat.mul_ne_zero hd.ne' hn) h3

/-- The Weyl module on `K ⊗ V(n)` is a module of type 1 of quantum `sl₂`. -/
theorem isTypeOne_weyl :
    IsTypeOne q (RootDatum.rootLattice (CartanDatum.rankOne d hd))
      (RepModule (weylRep d hd n q hq)) :=
  isTypeOne_of_isQuantumDeformation (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd)
    (cartan_rankOne d hd) q hq _ (span_weightVectors_irrep ℂ n)
    (isQuantumDeformation_weyl d hd n q hq)

/-- The Weyl module of dimension two of quantum `sl₂`, carried to `K ⊗ V(1)` along the skew
identification that sends `1 ⊗ e_0` to `e_0` and `1 ⊗ e_1` to `e_0 + e_1`. As a module of the
quantum group it is isomorphic to the Weyl module `weylRep d hd 1 q hq`, but the vector
`1 ⊗ e_1` is not a weight vector in it. -/
noncomputable def shearedWeylRep :
    Uq K q (RootDatum.rootLattice (CartanDatum.rankOne d hd)) →ₐ[K]
      Module.End K (K ⊗[ℂ] Irrep ℂ 1) :=
  transportRep ((irrepBaseChange 1).trans shear)
    (columnRep (Sl2Weyl.rep q (RootDatum.rootLattice (CartanDatum.rankOne d hd))
      ((CartanDatum.rankOne d hd).weight fun _ => ((1 : ℕ) : ℤ)) 1 (val_pow_sub_inv_ne_zero hq hd)
      (LatticeDatum.weight_rootLattice_root _ _ _)))

/-- A quantum deformation is an action on the space `K ⊗ V` itself, in which the weight spaces
of `V` are weight spaces: the Weyl module carried to `K ⊗ V(1)` along the skew identification is
isomorphic to a quantum deformation of `V(1)`, but it is not a quantum deformation of `V(1)`. -/
theorem not_isQuantumDeformation_shearedWeylRep :
    Nonempty (RepModule (shearedWeylRep d hd q hq)
      ≃ₗ[Uq K q (RootDatum.rootLattice (CartanDatum.rankOne d hd))]
        RepModule (weylRep d hd 1 q hq)) ∧
      ¬ IsQuantumDeformation (basis ℂ) (Irrep ℂ 1) (CartanDatum.rankOne d hd)
        (cartan_rankOne d hd) q hq (shearedWeylRep d hd q hq) := by
  refine ⟨⟨(transportRepEquiv _ _).trans (transportRepEquiv _ _).symm⟩, fun h => ?_⟩
  have h1 := (isQuantumDeformation_iff_lie (basis ℂ) (Irrep ℂ 1) (CartanDatum.rankOne d hd)
    (cartan_rankOne d hd) q hq _).1 h (fun _ => (1 : ℤ) - 2 * (((1 : Fin 2) : ℕ) : ℤ))
    (irrepBasisVector ℂ 1 1) (fun _ => h_lie_irrepBasisVector ℂ 1 1) ()
  have h2 := congrFun (congrArg ((irrepBaseChange (K := K) 1).trans shear) h1) 0
  have h3 : ((irrepBaseChange (K := K) 1).trans shear)
      ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ 1 1) 0 = 1 := by
    rw [LinearEquiv.trans_apply, shear_apply_zero, irrepBaseChange_tmul, irrepBaseChange_tmul,
      irrepBasisVector_apply, irrepBasisVector_apply]
    simp
  rw [shearedWeylRep, transportRep_columnRep_K_apply, map_smul, Pi.smul_apply, h3, smul_eq_mul,
    mul_one, mul_one] at h2
  have h4 := val_zpow_injective hq h2
  rw [CartanDatum.weight_single] at h4
  have h5 : (CartanDatum.rankOne d hd).d () = d := rfl
  rw [h5] at h4
  have h6 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  simp at h4
  omega

/-- The two notions of deformation agree on the modules `V(n)` of `sl₂`: the quantum group of
`sl₂` has an action on `K ⊗ V(n)` that is a quantum deformation of `V(n)` and whose module is
isomorphic to the module `QuantumGroup.deformation` of `V(n)`, the simple module `L_q(nϖ)`. -/
theorem exists_isQuantumDeformation_equiv_deformation :
    ∃ ρ : Uq K q (RootDatum.rootLattice datum) →ₐ[K] Module.End K (K ⊗[ℂ] Irrep ℂ n),
      IsQuantumDeformation (basis ℂ) (Irrep ℂ n) datum cartan_datum q hq ρ ∧
        Nonempty (RepModule ρ ≃ₗ[Uq K q (RootDatum.rootLattice datum)]
          deformation (basis ℂ) (Irrep ℂ n) datum cartan_datum datum_d q hq) := by
  refine ⟨weylRep 1 Nat.one_pos n q hq, isQuantumDeformation_weyl 1 Nat.one_pos n q hq, ?_⟩
  obtain ⟨e1⟩ := nonempty_deformation_equiv_irrep n q hq
  exact ⟨(transportRepEquiv _ _).trans
    ((SimpleModule.rankOneEquiv q _ _ n hq _ _).symm.trans e1.symm)⟩

end Sl2

/-! ### Complex parameters -/

section Complex

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i) (q : ℂˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- For a complex number `q` the space `ℂ ⊗ V` is `V`, and a quantum deformation of `V` is an
action `σ` of the quantum group on `V` itself in which `K_i` multiplies every vector of `V` on
which each `h i` acts by an integer `x i` by `q ^ (d i * x i)`. -/
theorem isQuantumDeformation_complex_iff
    (σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] Module.End ℂ V) :
    IsQuantumDeformation b V C hC q hq (transportRep (TensorProduct.lid ℂ V) σ) ↔
      ∀ (x : ι → ℤ) (v : V), (∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v) → ∀ i,
        σ (Uq.K ℂ q _ (Finsupp.single i 1)) v = ((q ^ ((C.d i : ℤ) * x i) : ℂˣ) : ℂ) • v := by
  rw [isQuantumDeformation_iff_lie]
  refine forall_congr' fun x => forall_congr' fun v => forall_congr' fun _ =>
    forall_congr' fun i => ?_
  rw [transportRep_apply, TensorProduct.lid_tmul, one_smul,
    ← (TensorProduct.lid ℂ V).injective.eq_iff, LinearEquiv.apply_symm_apply, map_smul,
    TensorProduct.lid_tmul, one_smul]

end Complex

end QuantumDeformationSanity

end QuantumGroup
