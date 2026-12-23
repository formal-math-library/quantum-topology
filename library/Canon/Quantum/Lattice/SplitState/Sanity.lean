import Canon.Quantum.Lattice.SplitState
import Canon.Lemmas.Quantum.Lattice.BellChain
import Canon.Lemmas.Quantum.Lattice.RegionSymmetry
import Canon.Lemmas.Quantum.Lattice.SplitEquivalence
import Canon.Lemmas.Quantum.Lattice.SplitTypeI

/-!
# Tests for the split property

* The restriction keeps values, is the functional itself on all sites and a state on every region;
  restricting in steps is restricting at once; a symmetry of a state and of a region extends to
  the algebra that the restriction generates.
* For a pure state the split property is that the GNS representation of the restriction to the
  set generates a factor of type I; it then holds for the complement too, and both restrictions
  have irreducible representations quasi-equivalent to their GNS representations.
* The product of one basis vector at every site splits along every set; every state splits along
  the empty set and along all sites.
* The pure state of Bell pairs across the cut and the even mixture of the all-zero and the
  all-one product state of the qubit chain do not split between the two half chains.
-/

namespace Quantum.Lattice.SplitStateSanity

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

section general

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)

/-- The restriction keeps values. -/
theorem restrict_apply (Γ : Set V) (ω : A →ₗ[ℂ] ℂ) (a : hι.regionAlgebra Γ) :
    hι.restrictRegion Γ ω a = ω a :=
  rfl

/-- Two functionals with the same restriction to all sites are equal. -/
theorem restrict_univ_injective {ω φ : A →ₗ[ℂ] ℂ}
    (h : hι.restrictRegion Set.univ ω = hι.restrictRegion Set.univ φ) : ω = φ := by
  refine LinearMap.ext fun a => LinearMap.congr_fun h ⟨a, ?_⟩
  refine (hι.isClosed_regionAlgebra _).closure_subset_iff.2 ?_ (hι.dense a)
  exact Set.iUnion_subset fun X => Set.range_subset_iff.2
    fun x => hι.apply_mem_regionAlgebra (Set.subset_univ _) x

/-- A state restricts to a positive unital functional. -/
theorem restrict_state (Γ : Set V) {ω : A →ₗ[ℂ] ℂ} (h : CStarAlgebra.IsState ω) :
    (∀ a, 0 ≤ hι.restrictRegion Γ ω (star a * a)) ∧ hι.restrictRegion Γ ω 1 = 1 :=
  ⟨fun a => h.apply_star_mul_self_nonneg (a : A), h.apply_one⟩

/-- Restricting to a larger set and then to a smaller one is restricting to the smaller. -/
theorem restrict_mono {Γ Γ' : Set V} (h : Γ ⊆ Γ') (ω : A →ₗ[ℂ] ℂ) (a : hι.regionAlgebra Γ) :
    hι.restrictRegion Γ' ω ⟨a, hι.regionAlgebra_mono h a.2⟩ = hι.restrictRegion Γ ω a :=
  rfl

/-- An element of the algebra of no sites is a scalar. -/
theorem empty_scalar {x : A} (hx : x ∈ hι.regionAlgebra ∅) : ∃ z : ℂ, x = algebraMap ℂ A z := by
  have h : hι.regionAlgebra ∅ ≤ ⊥ := by
    refine hι.regionAlgebra_le ?_ fun X hX a => ?_
    · have := Submodule.closed_of_finiteDimensional (LinearMap.range (Algebra.linearMap ℂ A))
      rw [LinearMap.coe_range, Algebra.coe_linearMap] at this
      rwa [StarSubalgebra.coe_bot]
    · obtain rfl : X = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hX)
      refine StarSubalgebra.mem_bot.2 ⟨opMatrix a default default, ?_⟩
      rw [← AlgHomClass.commutes (ι ∅)]
      congr 1
      refine opMatrix_injective ?_
      ext u v
      rw [Subsingleton.elim u v, Subsingleton.elim v default]
      simp [opMatrix, Algebra.algebraMap_eq_smul_one]
  obtain ⟨z, hz⟩ := StarSubalgebra.mem_bot.1 (h hx)
  exact ⟨z, hz.symm⟩

/-- Every state splits along no sites and along all sites. -/
theorem isSplit_empty_univ {ω : A →ₗ[ℂ] ℂ} (h : CStarAlgebra.IsState ω) :
    hι.IsSplit ∅ ω ∧ hι.IsSplit Set.univ ω := by
  have hq : LinearMap.AreQuasiEquivalent ω ω := by
    obtain ⟨H, _, _, _, π, Ω, -, hΩ⟩ := h.exists_gns
    obtain ⟨L, i₁, i₂, i₃, σ, Θ, hσ⟩ :=
      StarAlgHom.exists_isGNSTriple_of_vector π Ω ω fun a => (hΩ a).symm
    exact ⟨L, i₁, i₂, i₃, σ, Θ, L, i₁, i₂, i₃, σ, Θ, hσ, hσ, StarAlgEquiv.refl _ _,
      fun _ _ h => h⟩
  refine ⟨⟨ω, h, fun a ha b _ => ?_, hq⟩, ⟨ω, h, fun a _ b hb => ?_, hq⟩⟩
  · obtain ⟨z, rfl⟩ := empty_scalar hι ha
    simp [Algebra.algebraMap_eq_smul_one, h.apply_one]
  · rw [Set.compl_univ] at hb
    obtain ⟨z, rfl⟩ := empty_scalar hι hb
    simp [Algebra.algebraMap_eq_smul_one, h.apply_one, mul_comm]

end general

section pure

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V}
  {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsPureState ω) {K : Type u} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K]

include hω

/-- The source's notion: a pure state splits exactly when the GNS representation of its
restriction generates a factor of type I. -/
theorem isSplit_iff_typeI_factor {σ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hσ : σ.IsGNSTriple (hι.restrictRegion Γ ω) Θ) :
    hι.IsSplit Γ ω ↔ σ.generatedVonNeumannAlgebra.IsTypeI :=
  IsQuasiLocalAlgebra.isSplit_iff_isTypeI hω hσ

/-- The restriction to the other sites then generates a factor of type I as well. -/
theorem typeI_factor_compl (hs : hι.IsSplit Γ ω)
    {σ : hι.regionAlgebra Γᶜ →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hσ : σ.IsGNSTriple (hι.restrictRegion Γᶜ ω) Θ) :
    σ.generatedVonNeumannAlgebra.IsTypeI :=
  IsQuasiLocalAlgebra.IsSplit.isTypeI_generatedVonNeumannAlgebra hs.compl hω hσ

/-- The restriction has an irreducible representation quasi-equivalent to its GNS one. -/
theorem exists_irreducible_half (hs : hι.IsSplit Γ ω)
    {σ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hσ : σ.IsGNSTriple (hι.restrictRegion Γ ω) Θ) :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (L →L[ℂ] L)), ρ.IsIrreducibleRep ∧ ρ.IsQuasiEquivalent σ :=
  IsQuasiLocalAlgebra.IsSplit.exists_isIrreducibleRep hs hω hσ

end pure

/-- A group of symmetries of the state and of the region extends to the algebra generated by the
restriction, by unitaries fixing the cyclic vector. -/
theorem restrict_invariant_extends {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u}
    [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V} {ω : A →ₗ[ℂ] ℂ} {G : Type*} [Group G]
    {β : G → A ≃⋆ₐ[ℂ] A} (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra Γ, β g (β h a) = β (g * h) a)
    (hinv : ∀ g a, ω (β g a) = ω a) {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {π : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hπ : π.IsGNSTriple (hι.restrictRegion Γ ω) Θ) :
    ∃ U : G →* unitary (K →L[ℂ] K), (∀ g, (U g : K →L[ℂ] K) Θ = Θ) ∧
      (∀ g (a b : hι.regionAlgebra Γ), (b : A) = β g a →
        (U g : K →L[ℂ] K) * π a * star (U g : K →L[ℂ] K) = π b) ∧
      ∀ g, (fun x => (U g : K →L[ℂ] K) * x * star (U g : K →L[ℂ] K)) ''
        (π.generatedVonNeumannAlgebra : Set (K →L[ℂ] K)) = π.generatedVonNeumannAlgebra :=
  IsQuasiLocalAlgebra.exists_extension_restrictRegion hβ hgrp hinv hπ

/-- A pure state need not split between the half chains. -/
theorem exists_pure_not_isSplit {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω, CStarAlgebra.IsPureState ω ∧ ¬ hι.IsSplit (Set.Ici 0) ω :=
  BellChain.exists_isPureState_not_isSplit hι

/-- Every state of a qubit chain splits along no sites. -/
theorem isSplit_no_sites : ∀ (A : Type) [CStarAlgebra A]
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (ω : A →ₗ[ℂ] ℂ),
    CStarAlgebra.IsState ω → hι.IsSplit ∅ ω :=
  fun _ _ _ hι _ h => (isSplit_empty_univ hι h).1

section chain

variable {A : Type} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- The product state splits between the half chains. -/
theorem isSplit_vacuum (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω, CStarAlgebra.IsPureState ω ∧ hι.IsSplit (Set.Ici 0) ω := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  exact ⟨ω, hω.isPureState hι, hω.isSplit hι _⟩

/-- The projection onto `|k⟩` at the site `x`. -/
noncomputable def site (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (k : Fin 2) (x : ℤ) :
    A :=
  ι {x} (productOp fun _ => Matrix.single k k 1)

/-- The probe: `|0⟩` at site `-n-1` and `|1⟩` at site `n`. -/
noncomputable def probe (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (m : ℕ) : A :=
  site ι 1 m * site ι 0 (-(m : ℤ) - 1)

/-- A one-site projection is a star projection. -/
theorem isStarProjection_site (k : Fin 2) (x : ℤ) : IsStarProjection (site ι k x) := by
  refine IsStarProjection.map ?_ _
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, productOp_mul]; simp
  · rw [IsSelfAdjoint, star_productOp]; simp [Matrix.star_eq_conjTranspose]

/-- The flip of every site exchanges the two product states' projections. -/
theorem exists_flipped (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω₀ ω₁ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω₀ ∧ CStarAlgebra.IsState ω₁ ∧
      (∀ (x : ℤ) a, ω₀ (a * site ι 0 x) = ω₀ a) ∧ (∀ (x : ℤ) a, ω₁ (a * site ι 1 x) = ω₁ a) := by
  classical
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  have hflip : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  obtain ⟨β, hβ⟩ := hι.exists_siteAut (fun _ => ⟨_, hflip⟩)
  have h0 : ∀ (x : ℤ) a, ω (a * site ι 0 x) = ω a := fun x a =>
    (hω.isState.apply_compress (isStarProjection_site 0 x) (by
      rw [site]; exact hω.apply_proj {x}) a).2
  refine ⟨ω, ω.comp β.toAlgEquiv.toLinearMap, hω.isState, ⟨fun a => ?_, ?_⟩, h0, fun x a => ?_⟩
  · change 0 ≤ ω (β (star a * a))
    rw [map_mul, map_star]
    exact hω.isState.apply_star_mul_self_nonneg _
  · change ω (β 1) = 1
    rw [map_one, hω.isState.apply_one]
  · change ω (β (a * site ι 1 x)) = ω (β a)
    rw [map_mul, site, hβ, star_productOp, productOp_mul, productOp_mul]
    refine Eq.trans ?_ (h0 x (β a))
    refine congrArg (fun u => ω (β a * ι {x} (productOp u))) (funext fun y => ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.single, Matrix.vecHead, Matrix.vecTail]

/-- Different states at one site have product zero. -/
theorem site_mul_site (x : ℤ) : site ι 0 x * site ι 1 x = 0 ∧ site ι 1 x * site ι 0 x = 0 := by
  constructor <;>
  · rw [site, site, ← map_mul, productOp_mul, ← map_zero (ι {x})]
    congr 1
    refine opMatrix_injective (Matrix.ext fun a b => ?_)
    rw [opMatrix_productOp]
    simp [opMatrix]

/-- The even mixture of two states with all sites in the first and in the second basis vector does
not split. -/
theorem not_isSplit_mixture (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {ω₀ ω₁ : A →ₗ[ℂ] ℂ}
    (h₀ : CStarAlgebra.IsState ω₀) (h₁ : CStarAlgebra.IsState ω₁)
    (k₀ : ∀ (x : ℤ) a, ω₀ (a * site ι 0 x) = ω₀ a)
    (k₁ : ∀ (x : ℤ) a, ω₁ (a * site ι 1 x) = ω₁ a) :
    ¬ hι.IsSplit (Set.Ici 0) ((1 / 2 : ℂ) • (ω₀ + ω₁)) := by
  set ω : A →ₗ[ℂ] ℂ := (1 / 2 : ℂ) • (ω₀ + ω₁) with hωdef
  have happ : ∀ a, ω a = (1 / 2 : ℂ) * (ω₀ a + ω₁ a) := fun a => rfl
  intro ⟨φ, hφ, hprod, H, _, _, _, π, Ω, K, _, _, _, ρ, Θ, hπ, hρ, hqe⟩
  have z₀ : ∀ x y, ω₀ (y * site ι 1 x) = 0 := fun x y => by
    rw [← k₀ x (y * _), mul_assoc, (site_mul_site x).2, mul_zero, map_zero]
  have z₁ : ∀ x y, ω₁ (y * site ι 0 x) = 0 := fun x y => by
    rw [← k₁ x (y * _), mul_assoc, (site_mul_site x).1, mul_zero, map_zero]
  have v₀ : ∀ x, ω₀ (site ι 0 x) = 1 ∧ ω₀ (site ι 1 x) = 0 := fun x =>
    ⟨by simpa [h₀.apply_one] using k₀ x 1, by simpa using z₀ x 1⟩
  have v₁ : ∀ x, ω₁ (site ι 1 x) = 1 ∧ ω₁ (site ι 0 x) = 0 := fun x =>
    ⟨by simpa [h₁.apply_one] using k₁ x 1, by simpa using z₁ x 1⟩
  have hR : ∀ m : ℕ, site ι 1 m ∈ hι.regionAlgebra (Set.Ici 0) := fun m =>
    hι.apply_mem_regionAlgebra (by simp) _
  have hL : ∀ m : ℕ, site ι 0 (-(m : ℤ) - 1) ∈ hι.regionAlgebra (Set.Ici 0)ᶜ := fun m =>
    hι.apply_mem_regionAlgebra (by simp; omega) _
  have hcomm : ∀ m k : ℕ, Commute (site ι 1 m) (site ι 0 (-(k : ℤ) - 1)) := fun m k =>
    hι.commute_of_mem_regionAlgebra disjoint_compl_right (hR m) (hL k)
  have hproj : ∀ m, IsStarProjection (probe ι m) := fun m =>
    (isStarProjection_site 1 _).mul (isStarProjection_site 0 _) (hcomm m m)
  have hφa : ∀ m, φ (probe ι m) = 1 / 4 := fun m => by
    rw [probe, hprod _ (hR m) _ (hL m), happ, happ, (v₀ _).2, (v₁ _).1, (v₀ _).1, (v₁ _).2]
    norm_num
  have hφ0 : ∀ m, φ (probe ι 0 * probe ι m) = 1 / 4 := fun m => by
    have : probe ι 0 * probe ι m =
        (site ι 1 0 * site ι 1 m) * (site ι 0 (-1) * site ι 0 (-(m : ℤ) - 1)) := by
      simp only [probe, Nat.cast_zero, neg_zero, zero_sub]
      have := (hcomm m 0).eq
      simp only [Nat.cast_zero, neg_zero, zero_sub] at this
      rw [mul_assoc, ← mul_assoc (site ι 0 (-1)), ← this, mul_assoc, mul_assoc]
    rw [this, hprod _ (mul_mem (by simpa using hR 0) (hR m)) _
      (mul_mem (by simpa using hL 0) (hL m)), happ, happ, z₀, z₁, k₀, k₁, (v₀ _).1, (v₁ _).1]
    norm_num
  have hmix : ∀ m (y : A), ω (y * probe ι m) = 0 := fun m y => by
    have e₁ : ω₁ (y * probe ι m) = 0 := by rw [probe, ← mul_assoc, z₁]
    have e₀ : ω₀ (y * probe ι m) = 0 := by rw [probe, (hcomm m m).eq, ← mul_assoc, z₀]
    simp [happ, e₀, e₁]
  obtain ⟨e, he⟩ := hqe
  let v := ρ (probe ι 0) Θ
  have hv : ∀ m, ρ (probe ι m) v = v := fun m => by
    have hc : ∀ a b, ⟪ρ a Θ, ρ b Θ⟫_ℂ = φ (star a * b) := hρ.inner_apply_apply
    have h0m : Commute (probe ι 0) (probe ι m) := by
      rcases eq_or_ne m 0 with rfl | hm
      · exact Commute.refl _
      · refine Commute.mul_left ?_ ?_ <;> refine Commute.mul_right ?_ ?_ <;>
          exact hι.commute_apply (Finset.disjoint_singleton.2 (by omega)) _ _
    have hsq : star (probe ι m * probe ι 0) * (probe ι m * probe ι 0) = probe ι 0 * probe ι m := by
      rw [← h0m.eq, star_mul, (hproj m).isSelfAdjoint.star_eq, (hproj 0).isSelfAdjoint.star_eq,
        ← h0m.eq, mul_assoc, ← mul_assoc (probe ι m), ← h0m.eq, mul_assoc (probe ι 0),
        (hproj m).isIdempotentElem.eq, ← mul_assoc, (hproj 0).isIdempotentElem.eq]
    show ρ (probe ι m) (ρ (probe ι 0) Θ) = ρ (probe ι 0) Θ
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← sub_eq_zero,
      ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right, hc, hc, hc,
      hc, hsq, (hproj 0).isSelfAdjoint.star_eq, star_mul, (hproj m).isSelfAdjoint.star_eq,
      (hproj 0).isSelfAdjoint.star_eq, ← h0m.eq, ← mul_assoc, (hproj 0).isIdempotentElem.eq,
      mul_assoc, ← h0m.eq, ← mul_assoc, (hproj 0).isIdempotentElem.eq, hφ0, hφa]
    ring
  let S : Submodule ℂ K := ⨅ m, LinearMap.ker ((ρ (probe ι m) - 1 : K →L[ℂ] K) : K →ₗ[ℂ] K)
  have hS : IsClosed (S : Set K) := by
    simp only [S, Submodule.coe_iInf]
    exact isClosed_iInter fun m => (ρ (probe ι m) - 1).isClosed_ker
  have : CompleteSpace S := hS.completeSpace_coe
  have hmemS : ∀ x, x ∈ S ↔ ∀ m, ρ (probe ι m) x = x := fun x => by
    simp [S, sub_eq_zero]
  set p := S.starProjection with hp
  have hpmem : p ∈ ρ.generatedVonNeumannAlgebra := by
    refine (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection _).2
      fun y hy => ?_
    rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule]
    intro x hx
    refine (hmemS _).2 fun m => ?_
    have hc := (VonNeumannAlgebra.mem_commutant_iff.1 hy) _
      (ρ.apply_mem_generatedVonNeumannAlgebra (probe ι m))
    have := congrArg (fun T => T x) hc
    simpa [(hmemS x).1 hx m] using this
  have hpp : ∀ m, ρ (probe ι m) * p = p := fun m => ContinuousLinearMap.ext fun x =>
    (hmemS _).1 (Submodule.starProjection_apply_mem S x) m
  let q := e.symm ⟨p, hpmem⟩
  have hq0 : (q : H →L[ℂ] H) = 0 := by
    have hqq : ∀ m, π (probe ι m) * (q : H →L[ℂ] H) = q := fun m => by
      have : (⟨ρ (probe ι m), ρ.apply_mem_generatedVonNeumannAlgebra _⟩ :
          ρ.generatedVonNeumannAlgebra.toStarSubalgebra) =
            e ⟨π (probe ι m), π.apply_mem_generatedVonNeumannAlgebra _⟩ :=
        Subtype.ext (he _ _ rfl).symm
      have h2 : e.symm (⟨ρ (probe ι m), ρ.apply_mem_generatedVonNeumannAlgebra _⟩ * ⟨p, hpmem⟩) =
          q := congrArg e.symm (Subtype.ext (hpp m))
      rw [map_mul, this, StarAlgEquiv.symm_apply_apply] at h2
      exact congrArg Subtype.val h2
    refine ContinuousLinearMap.ext fun y => hπ.denseRange.eq_zero_of_inner_right (𝕜 := ℂ) ?_
    have hc : Continuous fun a : A => ⟪π a Ω, (q : H →L[ℂ] H) y⟫_ℂ :=
      ((ContinuousLinearMap.apply ℂ H Ω).continuous.comp
        (AddMonoidHomClass.continuous_of_bound π 1 fun x => by
          simpa using NonUnitalStarAlgHom.norm_apply_le π x)).inner continuous_const
    refine fun a => congrFun (Continuous.ext_on hι.dense hc continuous_const ?_) a
    rintro _ hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨X, x, rfl⟩ := hx
    let m := X.sup Int.natAbs + 1
    have hout : Disjoint X {(m : ℤ)} ∧ Disjoint X {-(m : ℤ) - 1} := by
      constructor <;> rw [Finset.disjoint_singleton_right] <;> intro hm <;>
        have := Finset.le_sup (f := Int.natAbs) hm <;> omega
    have hxm : Commute (ι X x) (probe ι m) :=
      (hι.commute_apply hout.1 x _).mul_right (hι.commute_apply hout.2 x _)
    have hz : π (probe ι m) (π (ι X x) Ω) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← map_mul, hπ.inner_apply_apply, ← hxm.eq, ← mul_assoc,
        hmix]
    show ⟪π (ι X x) Ω, (q : H →L[ℂ] H) y⟫_ℂ = 0
    rw [← hqq m, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      (hproj m).isSelfAdjoint.star_eq, hz, inner_zero_left]
  have hp0 : p = 0 := by
    have : q = 0 := Subtype.ext hq0
    simpa [q] using congrArg Subtype.val ((map_eq_zero_iff e.symm e.symm.injective).1 this)
  have hv0 : v ≠ 0 := fun h => by
    have := hρ.inner_apply (probe ι 0)
    rw [show ρ (probe ι 0) Θ = 0 from h, inner_zero_right, hφa] at this
    norm_num at this
  refine hv0 ?_
  rw [← Submodule.starProjection_eq_self_iff.2 ((hmemS v).2 hv), ← hp, hp0]
  rfl

/-- The even mixture of two states is a state. -/
theorem isState_mixture {ω₀ ω₁ : A →ₗ[ℂ] ℂ} (h₀ : CStarAlgebra.IsState ω₀)
    (h₁ : CStarAlgebra.IsState ω₁) : CStarAlgebra.IsState ((1 / 2 : ℂ) • (ω₀ + ω₁)) := by
  refine ⟨fun a => ?_, ?_⟩
  · exact mul_nonneg (by norm_num [Complex.le_def])
      (add_nonneg (h₀.apply_star_mul_self_nonneg a) (h₁.apply_star_mul_self_nonneg a))
  · show (1 / 2 : ℂ) * (ω₀ 1 + ω₁ 1) = 1
    rw [h₀.apply_one, h₁.apply_one]
    norm_num

/-- The even mixture of the all-zero and the all-one state does not split. -/
theorem exists_not_isSplit (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω, CStarAlgebra.IsState ω ∧ ¬ hι.IsSplit (Set.Ici 0) ω := by
  obtain ⟨ω₀, ω₁, h₀, h₁, k₀, k₁⟩ := exists_flipped hι
  exact ⟨_, isState_mixture h₀ h₁, not_isSplit_mixture hι h₀ h₁ k₀ k₁⟩

/-- A state need not split although the product of its two restrictions is a state: the product of
the restrictions of the mixture is the even mixture of four states with a wall between the half
chains. -/
theorem exists_product_not_isSplit (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω φ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧ CStarAlgebra.IsState φ ∧
      (∀ a ∈ hι.regionAlgebra (Set.Ici 0), ∀ b ∈ hι.regionAlgebra (Set.Ici 0)ᶜ,
        φ (a * b) = ω a * ω b) ∧ ¬ hι.IsSplit (Set.Ici 0) ω := by
  classical
  obtain ⟨v, hv⟩ := exists_isVacuum hι
  have hflip : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  let P : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ := ![1, ⟨_, hflip⟩]
  choose α hα using fun s t : Fin 2 =>
    hι.exists_siteAut fun x : ℤ => if 0 ≤ x then P s else P t
  let w : Fin 2 → Fin 2 → A →ₗ[ℂ] ℂ := fun s t => v.comp (α s t).toAlgEquiv.toLinearMap
  have hws : ∀ s t, CStarAlgebra.IsState (w s t) := fun s t => by
    refine ⟨fun a => ?_, ?_⟩
    · show 0 ≤ v (α s t (star a * a))
      rw [map_mul, map_star]
      exact hv.isState.apply_star_mul_self_nonneg _
    · show v (α s t 1) = 1
      rw [map_one, hv.isState.apply_one]
  have hcont : ∀ s t, Continuous (α s t) := fun s t =>
    AddMonoidHomClass.continuous_of_bound (α s t) 1 fun a => by
      simp [StarAlgEquiv.norm_map]
  have hmem : ∀ s t (Γ : Set ℤ), ∀ a ∈ hι.regionAlgebra Γ, α s t a ∈ hι.regionAlgebra Γ :=
    fun s t Γ a ha => hι.map_mem_regionAlgebra (α s t).toStarAlgHom (fun X hX x => by
      show α s t (ι X x) ∈ _
      rw [hα]
      exact hι.apply_mem_regionAlgebra hX _) ha
  have hagree : ∀ (s t s' t' : Fin 2) (Γ : Set ℤ),
      (∀ x ∈ Γ, (if 0 ≤ x then P s else P t) = if 0 ≤ x then P s' else P t') →
      ∀ a ∈ hι.regionAlgebra Γ, α s t a = α s' t' a := fun s t s' t' Γ hP a ha =>
    hι.regionAlgebra_le (C := StarAlgHom.equalizer (α s t).toStarAlgHom (α s' t').toStarAlgHom)
      (isClosed_eq (hcont s t) (hcont s' t'))
      (fun X hX x => by
        show α s t (ι X x) = α s' t' (ι X x)
        rw [hα, hα]
        have he : (fun y : X => ((if 0 ≤ (y : ℤ) then P s else P t :
            Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) =
            fun y : X => ((if 0 ≤ (y : ℤ) then P s' else P t' :
              Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) :=
          funext fun y => by rw [hP y (hX y.2)]
        rw [he]) ha
  have hw : ∀ s t, ∀ a ∈ hι.regionAlgebra (Set.Ici 0), ∀ b ∈ hι.regionAlgebra (Set.Ici 0)ᶜ,
      w s t (a * b) = w s s a * w t t b := fun s t a ha b hb => by
    show v (α s t (a * b)) = v (α s s a) * v (α t t b)
    rw [map_mul, hv.apply_mul_region hι (hmem s t _ a ha) (hmem s t _ b hb),
      hagree s t s s _ (fun x hx => by simp [Set.mem_Ici.1 hx]) a ha,
      hagree s t t t _ (fun x hx => by simp [show ¬ (0 : ℤ) ≤ x from hx]) b hb]
  have hk : ∀ (s : Fin 2) (x : ℤ) a, w s s (a * site ι s x) = w s s a := fun s x a => by
    show v (α s s (a * site ι s x)) = v (α s s a)
    rw [map_mul, site, hα, star_productOp, productOp_mul, productOp_mul]
    refine Eq.trans ?_ (hv.isState.apply_compress (isStarProjection_site 0 x) (by
      rw [site]; exact hv.apply_proj {x}) _).2
    refine congrArg (fun u => v (α s s a * ι {x} (productOp u))) (funext fun y => ?_)
    ext i j
    fin_cases s <;> fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.single, Matrix.vecHead, Matrix.vecTail]
  let φ : A →ₗ[ℂ] ℂ := (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (w 0 0 + w 1 1) + (1 / 2 : ℂ) • (w 0 1 + w 1 0))
  refine ⟨_, φ, isState_mixture (hws 0 0) (hws 1 1),
    isState_mixture (isState_mixture (hws 0 0) (hws 1 1)) (isState_mixture (hws 0 1) (hws 1 0)),
    fun a ha b hb => ?_, not_isSplit_mixture hι (hws 0 0) (hws 1 1) (hk 0) (hk 1)⟩
  show (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (w 0 0 (a * b) + w 1 1 (a * b)) +
    (1 / 2 : ℂ) * (w 0 1 (a * b) + w 1 0 (a * b))) =
    (1 / 2 : ℂ) * (w 0 0 a + w 1 1 a) * ((1 / 2 : ℂ) * (w 0 0 b + w 1 1 b))
  rw [hw 0 0 a ha b hb, hw 1 1 a ha b hb, hw 0 1 a ha b hb, hw 1 0 a ha b hb]
  ring

end chain

end Quantum.Lattice.SplitStateSanity
