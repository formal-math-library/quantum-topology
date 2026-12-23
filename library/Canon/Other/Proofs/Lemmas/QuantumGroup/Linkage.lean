import Canon.Other.Proofs.Lemmas.QuantumGroup.LinkageOrbit
import Canon.Other.Proofs.Lemmas.QuantumGroup.PartialQuantumTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Operator
import Canon.Other.Proofs.Lemmas.QuantumGroup.SpecialisationWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace

/-!
# The linkage principle

At a root of unity the monodromy of the R-matrix of two modules, traced over the second one with
`K_{2ρ}`, is an endomorphism of the first; modulo a submodule it multiplies a vector of weight `μ`
with no higher weights outside the submodule by a sum over the weights of the second module that
depends only on `μ + ρ`. For a subquotient of a Weyl module of highest weight `λ` and all Weyl
modules as second factors this puts `μ + ρ` in the orbit of `λ + ρ` under the affine Weyl group.

## Main statements

* `Canon.LusztigSpecialisation.trace_pivotalElement_eq_weightedCharacterSum`
* `Canon.LusztigSpecialisation.partialTrace_monodromy_sub_mem`
* `Canon.LusztigSpecialisation.exists_affineWeyl_of_weightedCharacterSum_eq`
* `Canon.LusztigSpecialisation.exists_affineWeyl_of_subquotient`: the linkage principle.
-/

noncomputable section

open Finsupp TensorProduct Module

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

variable {word : List I}

/-- The weight of a monomial is the image of a non-negative combination of the roots. -/
lemma exists_monomialWeight_eq (hD : D.IsFiniteType) (hw : D.IsReducedWord word)
    (m : Fin word.length → ℕ) :
    ∃ δ : I →₀ ℤ, δ = ∑ r, m r • D.wordRoot word r ∧
      monomialWeight D word m = D.weightLattice.rootHom δ ∧ 0 ≤ δ ∧ (m ≠ 0 → δ ≠ 0) := by
  refine ⟨_, rfl, by simp [monomialWeight, map_sum, map_nsmul],
    Finset.sum_nonneg fun r _ => nsmul_nonneg (hw.wordRoot_nonneg hD r) _, fun hm h => ?_⟩
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ => nsmul_nonneg (hw.wordRoot_nonneg hD r) (m r))).1 h r (Finset.mem_univ r)
  exact D.wordRoot_ne_zero word r ((smul_eq_zero_iff_right hr).1 h0)

variable [Fintype I]

omit [Fintype I] in
/-- The monomial `E^(m)` raises weights by the weight of `m`. -/
lemma formMonomialE_smul_mem (hD : D.IsFiniteType) (hw : D.IsReducedWord word)
    (m : Fin word.length → ℕ) {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) :
    ofForm D ζ (formMonomialE D word m) • v ∈ weightSpace D ζ V (μ + monomialWeight D word m) := by
  obtain ⟨δ, rfl, hδ, -⟩ := exists_monomialWeight_eq hD hw m
  rw [hδ]
  exact ofForm_smul_mem_weightSpace_add (isHomogeneous_formMonomialE hD hw m) hv

omit [Fintype I] in
/-- A vector of weight `ν` has no coordinate at a basis vector of another weight. -/
lemma coord_eq_zero_of_ne {ι : Type*} [Fintype ι] (b : Basis ι k V) {wt : ι → I → ℤ}
    (hb : ∀ a, b a ∈ weightSpace D ζ V (wt a)) {ν : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D ζ V ν) {a : ι} (ha : wt a ≠ ν) : b.coord a v = 0 := by
  classical
  set f : ι → k := fun j => if wt j = ν then 0 else b.coord j v with hf
  have h1 : ∑ j, f j • b j ∈ weightSpace D ζ V ν := by
    have : ∑ j, f j • b j = v - ∑ j, (if wt j = ν then b.coord j v else 0) • b j := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      conv_rhs => rw [← b.sum_repr v]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : wt j = ν <;> simp [hf, h]
    rw [this]
    refine sub_mem hv (sum_mem fun j _ => ?_)
    split_ifs with h
    · exact Submodule.smul_mem _ _ (h ▸ hb j)
    · rw [zero_smul]; exact zero_mem _
  have h2 : ∑ j, f j • b j ∈ ⨆ ρ ≠ ν, weightSpace D ζ V ρ := sum_mem fun j _ => by
    rw [hf]
    dsimp only
    split_ifs with h
    · rw [zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (wt j)
        (Submodule.mem_iSup_of_mem h (hb j)))
  have h0 := Submodule.disjoint_def.1 (iSupIndep_weightSpace ν) _ h1 h2
  simpa [hf, ha] using Fintype.linearIndependent_iff.1 b.linearIndependent f h0 a

/-- Twice `g (η | ρ)` is `L` times the pairing of `η` with `2ρ`, for `g` the gcd of the
symmetrisers and `L` the denominator of the form on weights. -/
lemma two_mul_weightExponent_weylVector (hD : D.IsFiniteType) (η : I → ℤ) :
    2 * ((D.symmetriserGcd : ℤ) * D.weightExponent η D.weylVector) =
      (D.weightDenominator : ℤ) * D.weightPairing η D.twoRho := by
  have e := hD.gcd_mul_weightExponent_rootHom η D.twoRho
  rw [show D.weightLattice.rootHom D.twoRho = (2 : ℤ) • D.weylVector from funext fun i => by
    simp [CartanDatum.weightLattice_rootHom_apply, hD.coroot_twoRho, CartanDatum.weylVector],
    D.weightExponent_zsmul_right] at e
  linear_combination e

variable {s : kˣ} {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k V] [FiniteDimensional k W]

variable (D ζ W) in
/-- The sum over the weights `η` of `W` of their multiplicity times `s ^ (2 g L (x | η))`. -/
def weightedCharacterSum (s : kˣ) (x : I → ℤ) : k :=
  ∑ᶠ η : I → ℤ, (finrank k (weightSpace D ζ W η) : k) * D.monodromyCharacter s x (.ofAdd η)

omit [Fintype I] [FiniteDimensional k W] in
/-- The multiplicity of a weight is the number of vectors of a weight basis of that weight. -/
lemma finrank_weightSpace_eq_card_basis {ι : Type*} [Fintype ι] [DecidableEq (I → ℤ)]
    (b : Basis ι k W) {wt : ι → I → ℤ} (hb : ∀ a, b a ∈ weightSpace D ζ W (wt a)) (η : I → ℤ) :
    finrank k (weightSpace D ζ W η) = (Finset.univ.filter fun a => wt a = η).card := by
  have hspan : weightSpace D ζ W η =
      Submodule.span k (Set.range fun a : {a // wt a = η} => b a) := by
    refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
    · rw [← b.sum_repr w]
      refine sum_mem fun a _ => ?_
      by_cases ha : wt a = η
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
      · rw [show b.repr w a = 0 from coord_eq_zero_of_ne b hb hw ha, zero_smul]
        exact zero_mem _
    · rintro _ ⟨⟨a, rfl⟩, rfl⟩
      exact hb a
  rw [hspan]
  exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans
    (Fintype.card_subtype _)

omit [FiniteDimensional k W] in
/-- The weighted character sum is the sum of the characters over a weight basis. -/
lemma weightedCharacterSum_eq_sum_basis {ι : Type*} [Fintype ι] (b : Basis ι k W)
    {wt : ι → I → ℤ} (hb : ∀ a, b a ∈ weightSpace D ζ W (wt a)) (x : I → ℤ) :
    weightedCharacterSum D ζ W s x = ∑ a, D.monodromyCharacter s x (.ofAdd (wt a)) := by
  classical
  rw [weightedCharacterSum, finsum_eq_sum_of_support_subset _
      (s := Finset.univ.image wt) (fun η hη => by
        simp only [Function.mem_support, ne_eq] at hη
        by_contra h
        refine hη ?_
        rw [finrank_weightSpace_eq_card_basis b hb,
          Finset.filter_eq_empty_iff.2 fun a _ ha => h (by simp [← ha]), Finset.card_empty,
          Nat.cast_zero, zero_mul]),
    ← Finset.sum_fiberwise_of_maps_to (g := wt) (t := Finset.univ.image wt)
      (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [finrank_weightSpace_eq_card_basis b hb, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

omit [FiniteDimensional k W] in
/-- On a module of type one the trace of `K_{2ρ}` is the weighted character sum at `ρ`. -/
theorem trace_pivotalElement_eq_weightedCharacterSum (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hV : IsTypeOne D ζ V) :
    LinearMap.trace k V (Algebra.lsmul k k V (pivotalElement D ζ)) =
      weightedCharacterSum D ζ V s D.weylVector := by
  classical
  have hexp : ∀ η, ((ζ ^ D.weightPairing η D.twoRho : kˣ) : k) =
      D.monodromyCharacter s D.weylVector (.ofAdd η) := fun η => by
    simp only [CartanDatum.monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [← hs, ← zpow_natCast, ← zpow_mul, D.weightExponent_comm D.weylVector]
    congr 2
    linear_combination -two_mul_weightExponent_weylVector hD η
  rw [show Algebra.lsmul k k V (pivotalElement D ζ) = Algebra.lsmul k k V (pivotalElement D ζ) ∘ₗ
      (LinearMap.id : V →ₗ[LusztigSpecialisation D ζ] V).restrictScalars k from rfl,
    hV.trace_eq_sum _ fun μ x hx => pivotalElement_smul_mem hx, weightedCharacterSum,
    finsum_eq_sum_of_support_subset _
      (s := (finite_weights (D := D) (ζ := ζ) (V := V)).toFinset) fun η hη => by
        simp only [Function.mem_support, Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hη ⊢
        exact fun h0 => hη (by rw [h0, finrank_bot, Nat.cast_zero, zero_mul])]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [hexp, mul_comm]
  congr 1
  exact LinearMap.trace_id k _

/-- The monodromy traced over `W` with `K_{2ρ}` multiplies a vector `u` of weight `μ` of a
submodule `N'` by the sum over the weights of `W` at `μ + ρ`, modulo a submodule `N` that contains
the higher weight vectors of `N'`. -/
theorem partialTrace_monodromy_sub_mem (hD : D.IsFiniteType)
    {R : V ⊗[k] W →ₗ[k] V ⊗[k] W} (hR : IsRMatrixAction D ζ s word V W R)
    {R' : W ⊗[k] V →ₗ[k] W ⊗[k] V} (hR' : IsRMatrixAction D ζ s word W V R')
    (N N' : Submodule (LusztigSpecialisation D ζ) V) {μ : I → ℤ} {u : V}
    (hu : u ∈ weightSpace D ζ V μ) (huN : u ∈ N')
    (htop : ∀ δ : I →₀ ℤ, 0 ≤ δ → δ ≠ 0 →
      ∀ x ∈ weightSpace D ζ V (μ + D.weightLattice.rootHom δ), x ∈ N' → x ∈ N) :
    partialTraceRight (((TensorProduct.comm k W V).toLinearMap ∘ₗ R' ∘ₗ
        (TensorProduct.comm k V W).toLinearMap ∘ₗ R : Module.End k (V ⊗[k] W)) *
          LinearMap.lTensor V (Algebra.lsmul k k W (pivotalElement D ζ))) u -
      weightedCharacterSum D ζ W s (μ + D.weylVector) • u ∈ N.restrictScalars k := by
  classical
  obtain ⟨hs, hword, hV, hW, hRf⟩ := hR
  obtain ⟨-, -, -, -, hR'f⟩ := hR'
  obtain ⟨σ, _, b, wt, hb⟩ := exists_weightBasis D ζ W hW
  set flip := (TensorProduct.comm k V W).toLinearMap
  set G : V ⊗[k] W →ₗ[k] V ⊗[k] W := (TensorProduct.comm k W V).toLinearMap ∘ₗ R' ∘ₗ flip
  -- `N ⊗ W` is stable
  set P : Submodule k (V ⊗[k] W) :=
    LinearMap.range ((N.restrictScalars k).subtype.rTensor W) with hP
  have hmemP : ∀ {n : V}, n ∈ N → ∀ w : W, n ⊗ₜ[k] w ∈ P := fun {n} hn w =>
    ⟨(⟨n, hn⟩ : N.restrictScalars k) ⊗ₜ w, rfl⟩
  have hG : ∀ z ∈ P, G z ∈ P := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => rw [map_add, map_add]; exact add_mem ha hc
    | tmul n w =>
      have hN1 : IsTypeOne D ζ N := hV.submodule N
      have hn : (⟨n.1, n.2⟩ : N) ∈ ⨆ ν, weightSpace D ζ N ν := by
        rw [show ⨆ ν, weightSpace D ζ N ν = ⊤ from hN1]; trivial
      suffices h : ∀ z : N, G ((z : V) ⊗ₜ w) ∈ P from h ⟨n.1, n.2⟩
      intro z
      have hz : z ∈ ⨆ ν, weightSpace D ζ N ν := by
        rw [show ⨆ ν, weightSpace D ζ N ν = ⊤ from hN1]; trivial
      induction hz using Submodule.iSup_induction' with
      | mem ν z hz =>
        rw [← b.sum_repr w, tmul_sum, map_sum]
        refine sum_mem fun a _ => ?_
        rw [tmul_smul, map_smul]
        refine Submodule.smul_mem _ _ ?_
        simp only [G, flip, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
        obtain ⟨hfin, e⟩ := hR'f _ _ _ (hb a) _ ((mem_weightSpace_submodule N).1 hz)
        rw [e, finsum_eq_sum _ hfin, map_sum]
        refine sum_mem fun m _ => ?_
        rw [rMatrixTerm, map_smul, TensorProduct.comm_tmul]
        exact Submodule.smul_mem _ _ (hmemP (N.smul_mem _ z.2) _)
      | zero => simp
      | add a c _ _ ha hc => rw [Submodule.coe_add, add_tmul, map_add]; exact add_mem ha hc
  -- on `u ⊗ b a` only the leading terms count
  have hterm : ∀ a, TensorProduct.rid k V ((b.coord a).lTensor V (G (R (u ⊗ₜ b a)))) -
      ((s ^ (2 * ((D.symmetriserGcd : ℤ) * D.weightExponent μ (wt a))) : kˣ) : k) • u ∈
        N.restrictScalars k := by
    intro a
    set c : k := ((s ^ ((D.symmetriserGcd : ℤ) * D.weightExponent μ (wt a)) : kˣ) : k)
    have hR1 : R (u ⊗ₜ b a) - c • (u ⊗ₜ b a) ∈ P := by
      obtain ⟨hfin, e⟩ := hRf _ _ _ hu _ (hb a)
      rw [e, finsum_eq_sum_of_support_subset _
        (s := insert 0 hfin.toFinset) (by simp),
        ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 _)]
      have hlead : rMatrixTerm D ζ s word V W 0 μ (wt a) u (b a) =
          c • (u ⊗ₜ b a) := by
        rw [rMatrixTerm, formMonomialE_zero, formMonomialF_zero, map_one, one_smul, one_smul]
        simp [c, rMatrixCoefficient, monomialWeight, qFactorial_zero]
      rw [hlead, add_sub_cancel_left]
      refine sum_mem fun m hm => Submodule.smul_mem _ _ (hmemP ?_ _)
      have hm0 : m ≠ 0 := (Finset.mem_erase.1 hm).1
      obtain ⟨δ, -, hδ, hpos, hne⟩ := exists_monomialWeight_eq hD hword.1 m
      exact htop δ hpos (hne hm0) _ (hδ ▸ formMonomialE_smul_mem hD hword.1 m hu)
        (N'.smul_mem _ huN)
    have hmap : ∀ z ∈ P, TensorProduct.rid k V ((b.coord a).lTensor V z) ∈
        N.restrictScalars k := by
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul n w =>
        simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          Submodule.subtype_apply]
        exact Submodule.smul_mem _ _ n.2
      | add a c ha hc => rw [map_add, map_add, map_add]; exact add_mem ha hc
    have hR2 : TensorProduct.rid k V ((b.coord a).lTensor V (G (u ⊗ₜ b a))) = c • u := by
      simp only [G, flip, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
      obtain ⟨hfin, e⟩ := hR'f _ _ _ (hb a) _ hu
      rw [e, finsum_eq_sum_of_support_subset _ (s := insert 0 hfin.toFinset) (by simp), map_sum,
        map_sum, map_sum, Finset.sum_eq_single 0]
      · rw [rMatrixTerm, formMonomialE_zero, formMonomialF_zero, map_one, one_smul, one_smul]
        simp [c, rMatrixCoefficient, monomialWeight, qFactorial_zero,
          D.weightExponent_comm (wt a) μ]
      · intro m _ hm
        rw [rMatrixTerm, map_smul, map_smul, map_smul, TensorProduct.comm_tmul,
          LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          coord_eq_zero_of_ne b hb (formMonomialE_smul_mem hD hword.1 m (hb a)),
          zero_smul, smul_zero]
        obtain ⟨δ, -, hδ, -, hne⟩ := exists_monomialWeight_eq hD hword.1 m
        rw [hδ]
        intro h
        exact hne hm (hD.rootHom_injective (by
          rw [map_zero]; exact add_left_cancel (a := wt a) (by rw [add_zero, ← h])))
      · exact fun h => absurd (Finset.mem_insert_self 0 _) h
    have := hmap _ (hG _ hR1)
    rw [map_sub, map_smul, map_sub, map_sub, map_smul, map_smul, hR2, smul_smul,
      ← Units.val_mul, ← zpow_add, ← two_mul] at this
    exact this
  rw [partialTraceRight_apply b]
  simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, Algebra.lsmul_coe,
    pivotalElement_smul_mem (hb _), tmul_smul, map_smul]
  have hsum : weightedCharacterSum D ζ W s (μ + D.weylVector) =
      ∑ a, ((ζ ^ D.weightPairing (wt a) D.twoRho : kˣ) : k) *
        ((s ^ (2 * ((D.symmetriserGcd : ℤ) * D.weightExponent μ (wt a))) : kˣ) : k) := by
    rw [weightedCharacterSum_eq_sum_basis b hb]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [CartanDatum.monodromyCharacter]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [← Units.val_mul, ← hs, ← zpow_natCast s, ← zpow_mul, ← zpow_add]
    congr 2
    rw [CartanDatum.weightExponent_add_left, CartanDatum.weightExponent_comm D.weylVector]
    linear_combination two_mul_weightExponent_weylVector hD (wt a)
  rw [hsum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine sum_mem fun a _ => ?_
  have := (N.restrictScalars k).smul_mem
    ((ζ ^ D.weightPairing (wt a) D.twoRho : kˣ) : k) (hterm a)
  rwa [smul_sub, smul_smul] at this

/-- Two weights differing by an element of the root lattice at which the weights of every Weyl
module have equal sums are in one orbit of the affine Weyl group at the order of `ζ ^ g`. -/
theorem exists_affineWeyl_of_weightedCharacterSum_eq (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) {x y : I → ℤ} {c : I →₀ ℤ}
    (hc : y = x + D.weightLattice.rootHom c)
    (hsum : ∀ q : I → ℕ, weightedCharacterSum D ζ (WeylModule D ζ q) s x =
      weightedCharacterSum D ζ (WeylModule D ζ q) s y) :
    ∃ a ∈ D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)), a x = y := by
  classical
  have hfin : ∀ ν : I → ℕ, {η | weightSpace D ζ (WeylModule D ζ ν) η ≠ ⊥}.Finite := fun ν =>
    have := finiteDimensional_weylModule (ζ := ζ) (n := ν) hD
    finite_weights
  set m : (I → ℤ) → (I → ℤ) →₀ ℕ := fun ν => Finsupp.onFinset
    (hfin fun i => (ν i).toNat).toFinset
    (fun η => finrank k (weightSpace D ζ (WeylModule D ζ fun i => (ν i).toNat) η))
    (fun η hη => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact fun h => hη (by rw [h, finrank_bot]))
  have hdom : ∀ ν : I → ℤ, D.weightLattice.IsDominant ν →
      (fun i => (((ν i).toNat : ℕ) : ℤ)) = ν := fun ν hν =>
    funext fun i => Int.toNat_of_nonneg (hν i)
  have heq : ∀ ν, D.weightLattice.IsDominant ν →
      ((m ν).sum fun η p => (p : k) * D.monodromyCharacter s x (.ofAdd η)) =
      (m ν).sum fun η p => (p : k) * D.monodromyCharacter s y (.ofAdd η) := by
    intro ν hν
    set q : I → ℕ := fun i => (ν i).toNat
    have := finiteDimensional_weylModule (ζ := ζ) (n := q) hD
    have hsum' : ∀ x, weightedCharacterSum D ζ (WeylModule D ζ q) s x =
        (m ν).sum fun η p => (p : k) * D.monodromyCharacter s x (.ofAdd η) := by
      intro x
      rw [weightedCharacterSum, Finsupp.sum, finsum_eq_sum_of_support_subset _
        (s := (m ν).support) fun η hη => by
          simp only [Function.mem_support] at hη
          exact Finsupp.mem_support_iff.2 fun h => hη (by
            rw [show finrank k (weightSpace D ζ (WeylModule D ζ q) η) = 0 from h, Nat.cast_zero,
              zero_mul])]
      rfl
    rw [← hsum', ← hsum']
    exact hsum q
  have horbit := hD.orbitSum_eq_of_weightedSum_eq (s := s)
    (x := x) (y := y) m
    (fun ν _ w hw η => by
      have := finiteDimensional_weylModule (ζ := ζ) (n := fun i => (ν i).toNat) hD
      simpa [m] using finrank_weightSpace_weylGroup (D := D) (ζ := ζ) hw η)
    (fun ν hν => by
      have := finiteDimensional_weylModule (ζ := ζ) (n := fun i => (ν i).toNat) hD
      simp only [m, Finsupp.onFinset_apply, ne_eq, Submodule.finrank_eq_zero]
      exact (Submodule.ne_bot_iff _).2 ⟨_, hdom ν hν ▸ weylVector_mem_weightSpace,
        weylVector_ne_zero D ζ _⟩)
    (fun ν hν η hη => by
      obtain ⟨-, -, hw⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ)
        (n := fun i => (ν i).toNat) hD
      simp only [m, Finsupp.onFinset_apply] at hη
      have := finiteDimensional_weylModule (ζ := ζ) (n := fun i => (ν i).toNat) hD
      obtain ⟨e, he, hee⟩ := hw η fun h => hη (by rw [h, finrank_bot])
      exact ⟨e, he, (hdom ν hν).symm.trans hee⟩)
    heq
  exact hD.exists_affineWeyl_of_orbitSum_eq hs
    hc horbit

/-- The linkage principle: given R-matrices commuting with the action, a weight `μ` that is
maximal among the weights of a subquotient of the Weyl module of highest weight `n` is in the dot
orbit of `n` under the affine Weyl group at the order of `ζ ^ g`, `g` the gcd of the
symmetrisers. -/
theorem exists_affineWeyl_of_subquotient (hD : D.IsFiniteType) (n : I → ℕ)
    (hs : s ^ D.weightDenominator = ζ)
    (hmono : ∀ ν : I → ℕ, ∃ (R : WeylModule D ζ n ⊗[k] WeylModule D ζ ν →ₗ[k]
        WeylModule D ζ n ⊗[k] WeylModule D ζ ν)
      (R' : WeylModule D ζ ν ⊗[k] WeylModule D ζ n →ₗ[k]
        WeylModule D ζ ν ⊗[k] WeylModule D ζ n),
      IsRMatrixAction D ζ s word (WeylModule D ζ n) (WeylModule D ζ ν) R ∧
      IsRMatrixAction D ζ s word (WeylModule D ζ ν) (WeylModule D ζ n) R' ∧
      ∀ h, Commute ((TensorProduct.comm k _ _).toLinearMap ∘ₗ R' ∘ₗ
          (TensorProduct.comm k _ _).toLinearMap ∘ₗ R :
            Module.End k (WeylModule D ζ n ⊗[k] WeylModule D ζ ν))
        (tensorPairAction _ _ (Coalgebra.comul (R := k) (A := LusztigSpecialisation D ζ) h)))
    (N N' : Submodule (LusztigSpecialisation D ζ) (WeylModule D ζ n)) {μ : I → ℤ}
    {u : WeylModule D ζ n} (hu : u ∈ weightSpace D ζ (WeylModule D ζ n) μ) (huN' : u ∈ N')
    (huN : u ∉ N)
    (htop : ∀ δ : I →₀ ℤ, 0 ≤ δ → δ ≠ 0 → ∀ x ∈ weightSpace D ζ (WeylModule D ζ n)
      (μ + D.weightLattice.rootHom δ), x ∈ N' → x ∈ N) :
    ∃ a ∈ D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)),
      a ((fun i => (n i : ℤ)) + D.weylVector) = μ + D.weylVector := by
  classical
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  obtain ⟨-, -, hweights⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := n) hD
  have hu0 : u ≠ 0 := fun h => huN (h ▸ N.zero_mem)
  obtain ⟨c, -, hc⟩ := hweights μ ((Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩)
  refine exists_affineWeyl_of_weightedCharacterSum_eq hD hs (c := -c)
    (by rw [map_neg, hc]; abel) fun q => ?_
  have := finiteDimensional_weylModule (ζ := ζ) (n := q) hD
  obtain ⟨R, R', hR, hR', hcomm⟩ := hmono q
  set z := partialTraceRight (((TensorProduct.comm k _ _).toLinearMap ∘ₗ R' ∘ₗ
      (TensorProduct.comm k _ _).toLinearMap ∘ₗ R :
        Module.End k (WeylModule D ζ n ⊗[k] WeylModule D ζ q)) *
    LinearMap.lTensor _ (Algebra.lsmul k k _ (pivotalElement D ζ)))
  have hz : ∀ (a : LusztigSpecialisation D ζ) v, z (a • v) = a • z v := fun a v =>
    (LinearMap.congr_fun (commute_partialTraceRight_pivotal
      (isPivotalElement_pivotalElement hD) hcomm a).eq v).symm
  have hv := weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := n)
  have h1 := partialTrace_monodromy_sub_mem hD hR hR' ⊥ ⊤ hv Submodule.mem_top
    (fun δ hδ hne x hx _ => by
      by_contra hx0
      obtain ⟨e, he, hee⟩ := hweights _ ((Submodule.ne_bot_iff _).2
        ⟨x, hx, fun h => hx0 (h ▸ Submodule.zero_mem _)⟩)
      rw [add_assoc, ← map_add, eq_comm, add_eq_left] at hee
      exact hne (le_antisymm (by
        rw [← hD.eq_zero_of_rootHom_eq_zero hee]
        exact le_add_of_nonneg_right he) hδ))
  rw [Submodule.restrictScalars_mem, Submodule.mem_bot, sub_eq_zero] at h1
  have h2 := partialTrace_monodromy_sub_mem hD hR hR' N N' hu huN' htop
  rw [Submodule.restrictScalars_mem] at h2
  obtain ⟨a, rfl⟩ := WeylModule.mk_surjective u
  rw [WeylModule.mk_eq_smul] at h2 huN
  change z (a • weylVector D ζ n) - _ ∈ N at h2
  rw [hz, show z (weylVector D ζ n) = _ from h1, smul_comm a, ← sub_smul] at h2
  by_contra hne
  exact huN ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 h2)

end LusztigSpecialisation

end Canon

end
