import Canon.Other.Proofs.Lemmas.LinearAlgebra.KernelTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Roots
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightReflection
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Canon.Other.Proofs.QuantumGroup.Alcove
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Traces of endomorphisms on weight spaces

For an endomorphism of a finite-dimensional module over the specialised Lusztig form its traces on
the weight spaces are invariant under the Weyl group, as the multiplicities are. In finite type
`2ρ` and its negative are conjugate, so on modules of type one the endomorphism has the same trace
after multiplication by `K_{2ρ}` and by its inverse.

## Main statements

* `Canon.LusztigSpecialisation.trace_restrict_weightSpace_weylGroup`
* `Canon.LusztigSpecialisation.trace_pivotalElement_comp`
-/

noncomputable section

open Finsupp Module Polynomial

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace CartanDatum

/-- Reflecting a weight and an element of the root lattice together keeps their pairing. -/
lemma weightPairing_reflection_simpleReflection (μ : I → ℤ) (x : I →₀ ℤ) (i : I) :
    D.weightPairing (D.weightLattice.reflection i μ) (D.simpleReflection i x) =
      D.weightPairing μ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single j n =>
    rw [show single j n = n • single j (1 : ℤ) by simp, map_smul, map_smul, map_smul,
      simpleReflection, RootDatum.reflection_apply, RootDatum.reflection_apply]
    simp only [rootLattice, weightLattice, linearCombination_single, map_sub, map_smul,
      weightPairing_single, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      D.a_self]
    have h : (D.d i : ℤ) * D.a i j = D.d j * D.a j i := D.symmetrizable i j
    linear_combination (n * μ i) * h

/-- The element of the Weyl group of the weight lattice with the same word preserves pairings. -/
lemma exists_weightPairing_wordProd (w : List I) :
    ∃ g ∈ D.weightLattice.weylGroup, ∀ μ x,
      D.weightPairing (g μ) (D.wordProd w x) = D.weightPairing μ x := by
  induction w with
  | nil => exact ⟨1, one_mem _, fun μ x => rfl⟩
  | cons i w ih =>
    obtain ⟨g, hg, h⟩ := ih
    exact ⟨D.weightLattice.reflection i * g,
      mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) hg, fun μ x => by
        rw [wordProd_cons, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
          weightPairing_reflection_simpleReflection, h]⟩

/-- The longest element sends `2ρ` to its negative. -/
lemma IsLongestWord.wordProd_twoRho {w : List I} (h : D.IsLongestWord w) (hD : D.IsFiniteType) :
    D.wordProd w D.twoRho = -D.twoRho := by
  classical
  have hle : ∀ x : I →₀ ℤ, 0 ≤ x → D.wordProd w x ≤ 0 := fun x hx => by
    conv_lhs => rw [← x.sum_single]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonpos fun l _ => ?_
    rw [show single l (x l) = x l • single l (1 : ℤ) by simp, map_smul]
    exact smul_nonpos_of_nonneg_of_nonpos (hx l) (h.2 l)
  have hfin := hD.finite_positiveRoots
  have hmem : ∀ β ∈ hfin.toFinset, -D.wordProd w β ∈ hfin.toFinset := fun β hβ => by
    obtain ⟨⟨g, hg, j, rfl⟩, hpos⟩ := hfin.mem_toFinset.1 hβ
    refine hfin.mem_toFinset.2 ⟨⟨D.wordProd w * g * D.simpleReflection j,
      mul_mem (mul_mem (D.wordProd_mem_weylGroup w) hg) (D.simpleReflection_mem_weylGroup j), j,
      ?_⟩, neg_nonneg.2 (hle _ hpos)⟩
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, simpleReflection_single_self, map_neg,
      map_neg]
  have himage : hfin.toFinset.image (fun β => -D.wordProd w β) = hfin.toFinset :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmem) (by
      rw [Finset.card_image_of_injective _ fun a b e =>
        (D.wordProd w).injective (neg_injective e)])
  rw [twoRho, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, eq_neg_iff_add_eq_zero]
  conv_lhs =>
    arg 2
    rw [← himage, Finset.sum_image fun a _ b _ e => (D.wordProd w).injective (neg_injective e)]
  simp

/-- In finite type some element of the Weyl group changes the sign of the pairing with `2ρ`. -/
lemma IsFiniteType.exists_weightPairing_twoRho_neg (hD : D.IsFiniteType) :
    ∃ g ∈ D.weightLattice.weylGroup, ∀ μ,
      D.weightPairing (g μ) D.twoRho = -D.weightPairing μ D.twoRho := by
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  obtain ⟨g, hg, h⟩ := exists_weightPairing_wordProd (D := D) w
  refine ⟨g, hg, fun μ => ?_⟩
  have e := h μ D.twoRho
  rw [hw.wordProd_twoRho hD, map_neg] at e
  linarith

end CartanDatum

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

open lusztigForm in
/-- `K γ` acts on a weight vector of weight `μ` by `ζ ^ (γ | μ)`. -/
lemma ofForm_K_smul_of_mem {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) (γ : I →₀ ℤ) :
    ofForm D ζ (lusztigForm.K D γ) • v = ((ζ ^ D.weightPairing μ γ : kˣ) : k) • v := by
  have hadd : ∀ γ δ, lusztigForm.K D (γ + δ) = lusztigForm.K D γ * lusztigForm.K D δ :=
    fun γ δ => Subtype.ext (QuantumGroup.K_mul_K γ δ).symm
  have h0 : lusztigForm.K D 0 = 1 := Subtype.ext QuantumGroup.K_zero
  have step : ∀ γ δ,
      ofForm D ζ (lusztigForm.K D γ) • v = ((ζ ^ D.weightPairing μ γ : kˣ) : k) • v →
      ofForm D ζ (lusztigForm.K D δ) • v = ((ζ ^ D.weightPairing μ δ : kˣ) : k) • v →
      ofForm D ζ (lusztigForm.K D (γ + δ)) • v =
        ((ζ ^ D.weightPairing μ (γ + δ) : kˣ) : k) • v := fun γ δ hγ hδ => by
    rw [hadd, map_mul, mul_smul, hδ, smul_comm, hγ, smul_smul, ← Units.val_mul, ← zpow_add,
      map_add, add_comm]
  have hneg : ∀ δ,
      ofForm D ζ (lusztigForm.K D δ) • v = ((ζ ^ D.weightPairing μ δ : kˣ) : k) • v →
      ofForm D ζ (lusztigForm.K D (-δ)) • v = ((ζ ^ D.weightPairing μ (-δ) : kˣ) : k) • v :=
    fun δ h => by
    conv_lhs => rw [show v = ((ζ ^ (-D.weightPairing μ δ) : kˣ) : k) •
      ofForm D ζ (lusztigForm.K D δ) • v by
        rw [h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_smul]]
    rw [smul_comm, ← mul_smul, ← map_mul, ← hadd, neg_add_cancel, h0, map_one, one_smul, map_neg]
  have h1 : ∀ i, ofForm D ζ (lusztigForm.K D (single i 1)) • v =
      ((ζ ^ D.weightPairing μ (single i 1) : kˣ) : k) • v := fun i => by
    rw [(mem_weightSpace.1 hv).1 i, CartanDatum.weightPairing_single, one_mul, ← zpow_natCast,
      ← zpow_mul]
  induction γ using Finsupp.induction_linear with
  | zero => rw [h0, map_one, one_smul, map_zero, zpow_zero, Units.val_one, one_smul]
  | add γ δ hγ hδ => exact step γ δ hγ hδ
  | single i a =>
    induction a using Int.induction_on with
    | zero => rw [single_zero, h0, map_one, one_smul, map_zero, zpow_zero, Units.val_one, one_smul]
    | succ a ha => rw [single_add]; exact step _ _ ha (h1 i)
    | pred a ha =>
      rw [sub_eq_add_neg, single_add, single_neg (a := i) (b := (1 : ℤ))]
      exact step _ _ ha (hneg _ (h1 i))

/-- `K_{2ρ}` acts on a weight vector of weight `μ` by `ζ ^ (2ρ | μ)`. -/
lemma pivotalElement_smul_mem {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) :
    pivotalElement D ζ • v = ((ζ ^ D.weightPairing μ D.twoRho : kˣ) : k) • v :=
  ofForm_K_smul_of_mem hv _

/-- A map of modules preserves the weight spaces. -/
lemma mapsTo_weightSpace (f : V →ₗ[LusztigSpecialisation D ζ] V) (μ : I → ℤ) :
    ∀ x ∈ weightSpace D ζ V μ, f.restrictScalars k x ∈ weightSpace D ζ V μ := fun x hx => by
  have h := mem_weightSpace.1 hx
  refine mem_weightSpace.2 ⟨fun i => ?_, fun i t => ?_⟩
  · rw [LinearMap.restrictScalars_apply, ← map_smul, h.1, LinearMap.map_smul_of_tower]
  · rw [LinearMap.restrictScalars_apply, ← map_smul, h.2, LinearMap.map_smul_of_tower]

/-- A polynomial in a map of modules commutes with the action. -/
lemma aeval_restrictScalars_smul (f : V →ₗ[LusztigSpecialisation D ζ] V) (p : k[X])
    (u : LusztigSpecialisation D ζ) (x : V) :
    aeval (f.restrictScalars k : Module.End k V) p (u • x) =
      u • aeval (f.restrictScalars k : Module.End k V) p x := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => rw [aeval_C, Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_comm]
  | add p q hp hq => simp [hp, hq]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval (f.restrictScalars k : Module.End k V)), aeval_X,
      Module.End.mul_apply, Module.End.mul_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, map_smul, h]

/-- The kernel of a polynomial in a map of modules, as a submodule. -/
def polynomialKer (f : V →ₗ[LusztigSpecialisation D ζ] V) (p : k[X]) :
    Submodule (LusztigSpecialisation D ζ) V where
  carrier := {x | aeval (f.restrictScalars k : Module.End k V) p x = 0}
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero _
  smul_mem' u x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [aeval_restrictScalars_smul, hx, smul_zero]

/-- The weight space of the kernel is the kernel on the weight space. -/
def weightSpacePolynomialKerEquiv (f : V →ₗ[LusztigSpecialisation D ζ] V) (p : k[X])
    (μ : I → ℤ) :
    weightSpace D ζ (polynomialKer f p) μ ≃ₗ[k]
      LinearMap.ker (aeval ((f.restrictScalars k : Module.End k V).restrict
        (mapsTo_weightSpace f μ)) p) where
  toFun x := ⟨⟨(x.1 : V), (mem_weightSpace_submodule _).1 x.2⟩, LinearMap.mem_ker.2 (Subtype.ext
    ((LinearMap.coe_aeval_restrict _ _ p _).trans x.1.2))⟩
  invFun y := ⟨⟨(y.1 : V), (LinearMap.coe_aeval_restrict _ _ p y.1).symm.trans
    (congrArg Subtype.val (LinearMap.mem_ker.1 y.2))⟩, (mem_weightSpace_submodule _).2 y.1.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [FiniteDimensional k V]

/-- The traces of a map of modules on the weight spaces are invariant under the Weyl group. -/
theorem trace_restrict_weightSpace_weylGroup (f : V →ₗ[LusztigSpecialisation D ζ] V)
    {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup) (μ : I → ℤ) :
    LinearMap.trace k _ ((f.restrictScalars k).restrict (mapsTo_weightSpace f (g μ))) =
      LinearMap.trace k _ ((f.restrictScalars k).restrict (mapsTo_weightSpace f μ)) := by
  refine LinearMap.trace_eq_of_finrank_ker_aeval_eq _ _ fun p => ?_
  have : FiniteDimensional k (polynomialKer f p) :=
    FiniteDimensional.of_injective ((polynomialKer f p).subtype.restrictScalars k)
      Subtype.coe_injective
  rw [← (weightSpacePolynomialKerEquiv f p _).finrank_eq,
    ← (weightSpacePolynomialKerEquiv f p μ).finrank_eq]
  exact finrank_weightSpace_weylGroup hg μ

/-- An element acting by the scalar `c μ` on each weight space: the trace of its product with a
map of modules of type one is the weighted sum of the traces on the weight spaces. -/
lemma IsTypeOne.trace_eq_sum (hV : IsTypeOne D ζ V) (f : V →ₗ[LusztigSpecialisation D ζ] V)
    {a : Module.End k V} {c : (I → ℤ) → k}
    (ha : ∀ μ, ∀ x ∈ weightSpace D ζ V μ, a x = c μ • x) :
    LinearMap.trace k V (a ∘ₗ f.restrictScalars k) =
      ∑ μ ∈ (finite_weights (D := D) (ζ := ζ) (V := V)).toFinset, c μ *
        LinearMap.trace k _ ((f.restrictScalars k).restrict (mapsTo_weightSpace f μ)) := by
  classical
  have hint : DirectSum.IsInternal (weightSpace D ζ V) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep_weightSpace, hV⟩
  have hmaps : ∀ μ, Set.MapsTo (a ∘ₗ f.restrictScalars k) (weightSpace D ζ V μ : Set V)
      (weightSpace D ζ V μ) := fun μ x hx => by
    rw [SetLike.mem_coe, LinearMap.comp_apply, ha μ _ (mapsTo_weightSpace f μ x hx)]
    exact Submodule.smul_mem _ _ (mapsTo_weightSpace f μ x hx)
  rw [LinearMap.trace_eq_sum_trace_restrict' hint finite_weights hmaps]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  exact congrArg _ (LinearMap.ext fun x =>
    Subtype.ext (ha μ _ (mapsTo_weightSpace f μ x.1 x.2)))

/-- In finite type a map of modules of type one has the same trace after multiplication by
`K_{2ρ}` and by its inverse. -/
theorem trace_pivotalElement_comp (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
    (f : V →ₗ[LusztigSpecialisation D ζ] V) {g' : Module.End k V}
    (hg' : ∀ x, g' (pivotalElement D ζ • x) = x) :
    LinearMap.trace k V (Algebra.lsmul k k V (pivotalElement D ζ) ∘ₗ f.restrictScalars k) =
      LinearMap.trace k V (g' ∘ₗ f.restrictScalars k) := by
  classical
  have hinv : ∀ μ, ∀ x ∈ weightSpace D ζ V μ,
      g' x = ((ζ ^ (-D.weightPairing μ D.twoRho) : kˣ) : k) • x := fun μ x hx => by
    have h := hg' x
    rw [pivotalElement_smul_mem hx, map_smul] at h
    conv_rhs => rw [← h]
    rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  rw [hV.trace_eq_sum f (c := fun μ => ((ζ ^ D.weightPairing μ D.twoRho : kˣ) : k))
    fun μ x hx => pivotalElement_smul_mem hx, hV.trace_eq_sum f hinv]
  obtain ⟨g, hg, hneg⟩ := hD.exists_weightPairing_twoRho_neg
  refine Finset.sum_nbij' g g.symm (fun μ hμ => ?_) (fun μ hμ => ?_) (fun μ _ => by simp)
    (fun μ _ => by simp) fun μ _ => ?_
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ ⊢
    exact weightSpace_weylGroup_ne_bot hg hμ
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ ⊢
    exact weightSpace_weylGroup_ne_bot (inv_mem hg) hμ
  · rw [hneg, neg_neg, trace_restrict_weightSpace_weylGroup f hg]

end LusztigSpecialisation

end Canon

end
