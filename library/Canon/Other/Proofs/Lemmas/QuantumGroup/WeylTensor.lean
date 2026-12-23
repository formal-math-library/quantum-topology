import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericTensorBound
import Canon.Other.Proofs.Lemmas.QuantumGroup.MinusOneBraided
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTopWeight

/-!
# Weyl filtrations of tensor products

In finite type, at every parameter, the tensor product of two Weyl modules `W(λ) ⊗ W(μ)` has a
Weyl filtration, by the vectors `v ⊗ G b v_μ` of the global elements with `G b v_μ ≠ 0` and
`ε_i b ≤ λ_i`, taken by degree: each layer is a quotient of a Weyl module, and the dimensions
leave no room for a proper one.

## Main statements

* `Canon.LusztigSpecialisation.hasWeylFiltration_weylTensorObject`
* `Canon.LusztigSpecialisation.finite_weylModule_of_isFiniteType`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open Finsupp (single)
open scoped TensorProduct

namespace Canon

open NegativeHalf (GlobalLabel globalElement)
open lusztigForm (labelWeight)
open QuantumGroup (crystalLabelling crystalLabelling_isCompatible tensorWeight tensorLabel
    tensorWeight_nonneg IsDownClosed finite_surviving
  HighestWeightModule projHighestWeight highestWeightVector)

universe u

variable {I : Type} {D : CartanDatum I}

namespace lusztigForm

variable (D) in
/-- The global element of a label in the integral form. -/
def globalFormElement (b : GlobalLabel D) : lusztigForm D :=
  (exists_negativePart_of_mem_integralForm ((crystalLabelling D).isGlobal_globalVec
    (crystalLabelling_isCompatible D) b).mem_integralForm).choose

lemma globalFormElement_mem (b : GlobalLabel D) : globalFormElement D b ∈ negativePart D :=
  (exists_negativePart_of_mem_integralForm ((crystalLabelling D).isGlobal_globalVec
    (crystalLabelling_isCompatible D) b).mem_integralForm).choose_spec.1

lemma coe_globalFormElement (b : GlobalLabel D) :
    (globalFormElement D b : GenericQuantumGroup D) =
      NegativeHalf.toQuantumGroup D.rootLattice (globalElement D b) :=
  (exists_negativePart_of_mem_integralForm ((crystalLabelling D).isGlobal_globalVec
    (crystalLabelling_isCompatible D) b).mem_integralForm).choose_spec.2

/-- The negative part lies in the span of the global elements. -/
lemma mem_span_globalFormElement {g : lusztigForm D} (hg : g ∈ negativePart D) :
    g ∈ Submodule.span (LaurentPolynomial ℚ) (Set.range (globalFormElement D)) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨g, hg, e⟩ := exists_mem_span_of_coe coe_globalFormElement
      ((crystalLabelling D).mem_span_globalVec (crystalLabelling_isCompatible D)
        (NegativeHalf.dividedWord_mem w))
    rw [← coe_fMonomial] at e
    exact Subtype.ext e ▸ hg
  | zero => simp
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

end lusztigForm

namespace LusztigSpecialisation

open lusztigForm

variable {k : Type u} [Field k] [CharZero k] {ζ : kˣ} {n m : I → ℕ}

/-- A divided power of `F` on the tensor of a weight vector with a vector. -/
lemma tensorAction_dividedF (X Y : FinDimModule k (LusztigSpecialisation D ζ)) {ν : I → ℤ} {x : X}
    (hx : x ∈ weightSpace D ζ X ν) (y : Y) (i : I) (r : ℕ) :
    ∃ c : ℕ → kˣ, FinDimModule.tensorAction X Y (ofForm D ζ (dividedF D i r)) (x ⊗ₜ[k] y) =
      ∑ j ∈ Finset.range (r + 1), (c j : k) • (X.action (ofForm D ζ (dividedF D i j)) x ⊗ₜ[k]
        Y.action (ofForm D ζ (dividedF D i (r - j))) y) := by
  refine ⟨fun j => ζ ^ ((D.d i : ℤ) * ((j : ℤ) * ((r : ℤ) - j))) *
    (ζ ^ D.d i) ^ ((-((r - j : ℕ) : ℤ)) * ν i), ?_⟩
  refine (smul_tmul_of_comul_eq_sum (comul_ofForm_of_eq_sum
    (lusztigForm.comul_dividedF i r)) X Y x y).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [ofForm_smul, map_mul (ofForm D ζ), evalLaurent_T, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, ← FinDimModule.smul_def X (ofForm D ζ (K D _)),
    K_single_smul_of_mem hx, map_smul, smul_smul, ← Units.val_mul, ← TensorProduct.smul_tmul']

/-- If `F^(j) x = 0` for `j ≥ a` and a submodule contains every `x ⊗ F^(l) y`, `l < a`, it contains
`x ⊗ F^(a) y`. -/
lemma tmul_dividedF_mem {X Y : FinDimModule k (LusztigSpecialisation D ζ)}
    (S : Submodule (LusztigSpecialisation D ζ) (X ⊗ Y : FinDimModule k _)) {ν : I → ℤ} {x : X}
    (hx : x ∈ weightSpace D ζ X ν) (y : Y) (i : I) (a : ℕ)
    (hF : ∀ j, a ≤ j → X.action (ofForm D ζ (dividedF D i j)) x = 0)
    (h : ∀ l < a, (x ⊗ₜ[k] Y.action (ofForm D ζ (dividedF D i l)) y : X ⊗[k] Y) ∈ S) :
    (x ⊗ₜ[k] Y.action (ofForm D ζ (dividedF D i a)) y : X ⊗[k] Y) ∈ S := by
  let T : Submodule k (X ⊗[k] Y) := S.restrictScalars k
  let f : ℕ → X := fun j => X.action (ofForm D ζ (dividedF D i j)) x
  let g : ℕ → Y := fun l => Y.action (ofForm D ζ (dividedF D i l)) y
  have hact : ∀ (z : X ⊗[k] Y) j, z ∈ T →
      FinDimModule.tensorAction X Y (ofForm D ζ (dividedF D i j)) z ∈ T :=
    fun z j hz => S.smul_mem _ hz
  have hone : f 0 = x := by simp [f]
  have h1 : ∀ j l, j + l < a → f j ⊗ₜ[k] g l ∈ T := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro l hl
      obtain ⟨c, hc⟩ := tensorAction_dividedF X Y hx (g l) i j
      have hrest : ∀ p ∈ Finset.range j, (c p : k) • (f p ⊗ₜ[k]
          Y.action (ofForm D ζ (dividedF D i (j - p))) (g l)) ∈ T := fun p hp => by
        rw [show Y.action (ofForm D ζ (dividedF D i (j - p))) (g l) =
            evalLaurent ζ (qBinom (laurentQ ^ D.d i) (j - p + l) (j - p)) • g (j - p + l) by
          show Y.action _ (Y.action _ y) = _
          rw [← Module.End.mul_apply, ← map_mul, ← map_mul, lusztigForm.dividedF_mul_dividedF,
            ofForm_smul, map_smul, LinearMap.smul_apply],
          TensorProduct.tmul_smul]
        have := Finset.mem_range.1 hp
        exact T.smul_mem _ (T.smul_mem _ (ih p this _ (by omega)))
      have hl0 : x ⊗ₜ[k] g l ∈ T := h l (by omega)
      have hsum := hc ▸ hact _ j hl0
      rw [Finset.sum_range_succ, Nat.sub_self] at hsum
      have := (T.add_mem_iff_right (Submodule.sum_mem _ hrest)).1 hsum
      rw [lusztigForm.dividedF_zero, map_one, map_one, Module.End.one_apply] at this
      simpa using T.smul_mem ((c j)⁻¹ : kˣ) this
  have h2 : ∀ d p, p ≤ a → a ≤ p + d → f p ⊗ₜ[k] g (a - p) ∈ T := by
    intro d
    induction d with
    | zero =>
      intro p hp hd
      rw [show f p = 0 from hF p (by omega), TensorProduct.zero_tmul]
      exact zero_mem _
    | succ d ih =>
      intro p hp hd
      rcases eq_or_lt_of_le hp with rfl | hp'
      · rw [show f p = 0 from hF p le_rfl, TensorProduct.zero_tmul]
        exact zero_mem _
      have hfp : f p ∈ weightSpace D ζ X (ν - (p : ℤ) • D.weightLattice.root i) :=
        dividedF_smul_mem_weightSpace_sub i hx p
      obtain ⟨c, hc⟩ := tensorAction_dividedF X Y hfp y i (a - p)
      have hyl : f p ⊗ₜ[k] y ∈ T := by
        have := h1 p 0 (by omega)
        rwa [show g 0 = y by simp [g]] at this
      have hsum := hc ▸ hact _ (a - p) hyl
      rw [Finset.sum_range_succ', Nat.sub_zero] at hsum
      have hrest : ∀ l ∈ Finset.range (a - p), (c (l + 1) : k) •
          (X.action (ofForm D ζ (dividedF D i (l + 1))) (f p) ⊗ₜ[k] g (a - p - (l + 1))) ∈ T :=
        fun l hl => by
          have hl' := Finset.mem_range.1 hl
          rw [show X.action (ofForm D ζ (dividedF D i (l + 1))) (f p) =
              evalLaurent ζ (qBinom (laurentQ ^ D.d i) (l + 1 + p) (l + 1)) • f (l + 1 + p) by
            show X.action _ (X.action _ x) = _
            rw [← Module.End.mul_apply, ← map_mul, ← map_mul, lusztigForm.dividedF_mul_dividedF,
              ofForm_smul, map_smul, LinearMap.smul_apply],
            ← TensorProduct.smul_tmul', show a - p - (l + 1) = a - (l + 1 + p) by omega]
          exact T.smul_mem _ (T.smul_mem _ (ih _ (by omega) (by omega)))
      have := (T.add_mem_iff_right (Submodule.sum_mem _ hrest)).1 hsum
      rw [lusztigForm.dividedF_zero, map_one, map_one, Module.End.one_apply] at this
      simpa using T.smul_mem ((c 0)⁻¹ : kˣ) this
  have h3 := h2 a 0 (Nat.zero_le _) (by omega)
  simp only [hone, Nat.sub_zero] at h3
  exact h3

variable (D ζ m) in
/-- The vector `G b v` of the Weyl module. -/
def weylElementVector (b : GlobalLabel D) : WeylModule D ζ m :=
  ofForm D ζ (globalFormElement D b) • weylVector D ζ m

lemma weylElementVector_mem_weightSpace (b : GlobalLabel D) :
    weylElementVector D ζ m b ∈ weightSpace D ζ (WeylModule D ζ m) (labelWeight m b) := by
  have hg := (crystalLabelling D).isGlobal_globalVec (crystalLabelling_isCompatible D) b
  obtain ⟨g, hP, e⟩ := exists_fMonomial_induction hg.mem_integralForm hg.mem_weightSpace
    (fun g => ofForm D ζ g • weylVector D ζ m ∈
      weightSpace D ζ (WeylModule D ζ m) (labelWeight m b)) (by simp)
    (fun x y hx hy => by rw [map_add, add_smul]; exact add_mem hx hy)
    (fun c x hx => by rw [ofForm_smul, smul_assoc]; exact Submodule.smul_mem _ _ hx)
    fun w hw => by
      have h := fMonomial_smul_weylVector_mem_weightSpace D ζ m w
      rwa [fWeight, hw] at h
  rw [weylElementVector, show globalFormElement D b = g from
    Subtype.ext ((coe_globalFormElement b).trans e.symm)]
  exact hP

lemma weylElementVector_eq_zero {b : GlobalLabel D}
    (hb : b ∉ (crystalLabelling D).surviving m) : weylElementVector D ζ m b = 0 :=
  negativePart_smul_eq_zero (fun i r hr => dividedF_smul_weylVector i hr)
    (globalFormElement_mem b) (by
      rw [coe_globalFormElement, ← QuantumGroup.projHighestWeight_apply]
      exact (crystalLabelling D).projHighestWeight_globalVec (crystalLabelling_isCompatible D) hb)

lemma negativePart_smul_mem_span {g : lusztigForm D} (hg : g ∈ negativePart D) :
    ofForm D ζ g • weylVector D ζ m ∈ Submodule.span k
      (weylElementVector D ζ m '' (crystalLabelling D).surviving m) := by
  have h := mem_span_globalFormElement hg
  clear hg
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    by_cases hb : b ∈ (crystalLabelling D).surviving m
    · exact Submodule.subset_span ⟨b, hb, rfl⟩
    · rw [show ofForm D ζ (globalFormElement D b) • weylVector D ζ m = 0 from
        weylElementVector_eq_zero hb]
      exact zero_mem _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_smul]; exact add_mem ha hb
  | smul c a _ ha => rw [ofForm_smul, smul_assoc]; exact Submodule.smul_mem _ _ ha

lemma span_weylElementVector :
    Submodule.span k (weylElementVector D ζ m '' (crystalLabelling D).surviving m) = ⊤ := by
  rw [eq_top_iff, ← span_fMonomial_smul_weylVector, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact negativePart_smul_mem_span (Submodule.subset_span ⟨w, rfl⟩)

lemma labelWeight_eq_sub_iff (hD : D.IsFiniteType) {c : GlobalLabel D} {η : I →₀ ℕ} :
    labelWeight m c = (fun i => (m i : ℤ)) -
      D.weightLattice.rootHom (η.mapRange Nat.cast Nat.cast_zero) ↔
        (crystalLabelling D).deg c = η := by
  refine ⟨fun h => ?_, fun h => by rw [labelWeight, h]⟩
  exact Finsupp.mapRange_injective _ _ Nat.cast_injective
    (hD.rootHom_injective (sub_right_injective h))

/-- A vector of a weight lies in the span of the `G c v` of that degree. -/
lemma mem_span_weylElementVector (hD : D.IsFiniteType) {η : I →₀ ℕ} {y : WeylModule D ζ m}
    (hy : y ∈ weightSpace D ζ (WeylModule D ζ m) ((fun i => (m i : ℤ)) -
      D.weightLattice.rootHom (η.mapRange Nat.cast Nat.cast_zero))) :
    y ∈ Submodule.span k (weylElementVector D ζ m ''
      {c ∈ (crystalLabelling D).surviving m | (crystalLabelling D).deg c = η}) := by
  refine Submodule.span_mono ?_ (mem_span_of_mem_of_iSupIndep iSupIndep_weightSpace
    (f := weylElementVector D ζ m) (wt := labelWeight m)
    (s := (crystalLabelling D).surviving m) (fun c _ => weylElementVector_mem_weightSpace c) hy
    (by rw [span_weylElementVector]; trivial))
  rintro _ ⟨c, ⟨hc, hw⟩, rfl⟩
  exact ⟨c, ⟨hc, (labelWeight_eq_sub_iff hD).1 hw⟩, rfl⟩

/-- In finite type Weyl modules are finite-dimensional at every parameter. -/
theorem finite_weylModule_of_isFiniteType (hD : D.IsFiniteType) (n : I → ℕ) :
    Module.Finite k (WeylModule D ζ n) := by
  have := QuantumGroup.finiteDimensional_highestWeightModule (n := n) hD
  have : Finite (weylLabels D n) := (QuantumGroup.lowBasis D n).linearIndependent.finite
  exact Module.Finite.of_basis (weylGlobalBasis D ζ n)

/-- At every parameter the Weyl module has the dimension of `V(λ)`. -/
theorem finrank_weylModule_eq (n : I → ℕ) : finrank k (WeylModule D ζ n) =
    finrank (RatFunc ℚ) (HighestWeightModule D n) := by
  rw [finrank_eq_nat_card_basis (weylGlobalBasis D ζ n),
    finrank_eq_nat_card_basis (QuantumGroup.lowBasis D n)]

section Layer

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]

/-- A highest weight vector modulo `P` generates a quotient of a Weyl module. -/
lemma exists_surjective_layer {ν : I → ℕ} {P P' : Submodule (LusztigSpecialisation D ζ) V} {z : V}
    (hP' : Submodule.span (LusztigSpecialisation D ζ) {z} ⊔ P = P')
    (hzw : z ∈ weightSpace D ζ V fun l => (ν l : ℤ))
    (hE : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • z ∈ P) :
    ∃ f : WeylModule D ζ ν →ₗ[LusztigSpecialisation D ζ] ↥P' ⧸ P.submoduleOf P',
      Function.Surjective f := by
  have hz : z ∈ P' := hP' ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self z)
  have : FiniteDimensional k ↥P' :=
    Module.Finite.of_injective (P'.subtype.restrictScalars k) P'.injective_subtype
  have : FiniteDimensional k (↥P' ⧸ P.submoduleOf P') :=
    Module.Finite.of_surjective ((P.submoduleOf P').mkQ.restrictScalars k)
      (Submodule.mkQ_surjective (P.submoduleOf P'))
  obtain ⟨f, hf⟩ := exists_weylModuleHom_of_highest
    (v := (P.submoduleOf P').mkQ ⟨z, hz⟩)
    (map_mem_weightSpace (P.submoduleOf P').mkQ (mem_weightSpace_subtype hzw))
    (fun i r hr => by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hE i r hr)
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨a, ha, p, hp, rfl⟩ := Submodule.mem_sup.1 (hP'.ge hy)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    refine ⟨c • weylVector D ζ ν, ?_⟩
    rw [map_smul, hf, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    show c • z - (c • z + p) ∈ P
    simpa using hp
  exact ⟨f, hsurj⟩

/-- A highest weight vector modulo `P` adds at most a Weyl module, and if it adds as many
dimensions it keeps Weyl filtrations. -/
lemma finrank_sup_span_le (hD : D.IsFiniteType) {ν : I → ℕ}
    {P : Submodule (LusztigSpecialisation D ζ) V} {z : V}
    (hzw : z ∈ weightSpace D ζ V fun l => (ν l : ℤ))
    (hE : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • z ∈ P) :
    finrank k ↥(Submodule.span (LusztigSpecialisation D ζ) {z} ⊔ P) ≤
        finrank (RatFunc ℚ) (HighestWeightModule D ν) + finrank k ↥P ∧
      (finrank (RatFunc ℚ) (HighestWeightModule D ν) + finrank k ↥P ≤
          finrank k ↥(Submodule.span (LusztigSpecialisation D ζ) {z} ⊔ P) →
        HasWeylFiltration D ζ ↥P →
          HasWeylFiltration D ζ ↥(Submodule.span (LusztigSpecialisation D ζ) {z} ⊔ P)) := by
  obtain ⟨P', hP'⟩ : ∃ P', Submodule.span (LusztigSpecialisation D ζ) {z} ⊔ P = P' := ⟨_, rfl⟩
  rw [hP']
  have : FiniteDimensional k ↥P' :=
    Module.Finite.of_injective (P'.subtype.restrictScalars k) P'.injective_subtype
  have : FiniteDimensional k (↥P' ⧸ P.submoduleOf P') :=
    Module.Finite.of_surjective ((P.submoduleOf P').mkQ.restrictScalars k)
      (Submodule.mkQ_surjective (P.submoduleOf P'))
  obtain ⟨f, hsurj⟩ := exists_surjective_layer hP' hzw hE
  have : Module.Finite k (WeylModule D ζ ν) := finite_weylModule_of_isFiniteType hD _
  have hle : finrank k (↥P' ⧸ P.submoduleOf P') ≤
      finrank (RatFunc ℚ) (HighestWeightModule D ν) := by
    rw [← finrank_weylModule_eq (k := k) (ζ := ζ)]
    exact LinearMap.finrank_le_finrank_of_surjective (f := f.restrictScalars k) hsurj
  have hq : finrank k (↥P' ⧸ P.submoduleOf P') + finrank k ↥P = finrank k ↥P' := by
    rw [show finrank k ↥P = finrank k ↥(P.submoduleOf P') from (LinearEquiv.finrank_eq
      ((Submodule.submoduleOfEquivOfLe (hP' ▸ le_sup_right : P ≤ P')).restrictScalars k)).symm]
    exact ((P.submoduleOf P').restrictScalars k).finrank_quotient_add_finrank
  refine ⟨by omega, fun hge hP => ?_⟩
  have hbij : Function.Bijective f := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.restrictScalars k) (by rw [finrank_weylModule_eq]; omega)).2 hsurj, hsurj⟩
  refine HasWeylFiltration.of_exact (f := Submodule.inclusion (hP' ▸ le_sup_right : P ≤ P'))
    (g := (LinearEquiv.ofBijective f hbij).symm.toLinearMap ∘ₗ (P.submoduleOf P').mkQ)
    (Submodule.inclusion_injective _)
    ((LinearEquiv.ofBijective f hbij).symm.surjective.comp (Submodule.mkQ_surjective _))
    (fun y => ?_) hP (hasWeylFiltration_weylModule _)
  show (LinearEquiv.ofBijective f hbij).symm ((P.submoduleOf P').mkQ y) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h => ⟨⟨_, h⟩, Subtype.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

end Layer

variable (hD : D.IsFiniteType)

variable (D ζ) in
/-- The Weyl module as a finite-dimensional module, in finite type. -/
def weylModuleObject (n : I → ℕ) : FinDimModule k (LusztigSpecialisation D ζ) :=
  haveI : Module.Finite k (WeylModule D ζ n) := finite_weylModule_of_isFiniteType hD n
  FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ n)

variable (D ζ) in
/-- The highest weight vector, in the object. -/
def weylObjectVector (n : I → ℕ) : weylModuleObject D ζ hD n := weylVector D ζ n

variable (D ζ n m) in
/-- `W(λ) ⊗ W(μ)`. -/
abbrev weylTensorObject : FinDimModule k (LusztigSpecialisation D ζ) :=
  weylModuleObject D ζ hD n ⊗ weylModuleObject D ζ hD m

variable (D ζ n m) in
/-- The map `y ↦ v ⊗ y`. -/
def vectorTensor : WeylModule D ζ m →ₗ[k] weylTensorObject D ζ n m hD :=
  TensorProduct.mk k (weylModuleObject D ζ hD n) (weylModuleObject D ζ hD m)
    (weylObjectVector D ζ hD n)

variable (D ζ n m) in
/-- The module generated by the `v ⊗ G b v` of a set of labels. -/
def tensorSpan (s : Set (GlobalLabel D)) :
    Submodule (LusztigSpecialisation D ζ) (weylTensorObject D ζ n m hD) :=
  Submodule.span _ (vectorTensor D ζ n m hD '' (weylElementVector D ζ m '' s))

lemma vectorTensor_mem_tensorSpan {s : Set (GlobalLabel D)} {y : WeylModule D ζ m}
    (hy : y ∈ Submodule.span k (weylElementVector D ζ m '' s)) :
    vectorTensor D ζ n m hD y ∈ tensorSpan D ζ n m hD s := by
  have h := Submodule.mem_map_of_mem (f := vectorTensor D ζ n m hD) hy
  rw [Submodule.map_span] at h
  exact Submodule.span_le_restrictScalars k (LusztigSpecialisation D ζ) _ h

/-- The vector of a label that is not low lies in the module of the labels of lower degree. -/
lemma vectorTensor_mem_of_notMem_lowLabels {b : GlobalLabel D}
    (hlow : b ∉ (crystalLabelling D).lowLabels n) {s : Set (GlobalLabel D)}
    (hs : ∀ c ∈ (crystalLabelling D).surviving m,
      ((crystalLabelling D).deg c).degree < ((crystalLabelling D).deg b).degree → c ∈ s) :
    vectorTensor D ζ n m hD (weylElementVector D ζ m b) ∈ tensorSpan D ζ n m hD s := by
  obtain ⟨i, hi⟩ : ∃ i, n i < (crystalLabelling D).eps i b := by
    simpa [NegativeHalf.CrystalLabelling.lowLabels] using hlow
  let f : ℕ × GlobalLabel D → WeylModule D ζ m := fun p =>
    ofForm D ζ (dividedF D i p.1) • weylElementVector D ζ m p.2
  let wt : ℕ × GlobalLabel D → I → ℤ := fun p =>
    labelWeight m p.2 - (p.1 : ℤ) • D.weightLattice.root i
  set A : Set (ℕ × GlobalLabel D) :=
    {p | n i + 1 ≤ p.1 ∧ p.2 ∈ (crystalLabelling D).surviving m}
  have hb : weylElementVector D ζ m b ∈ Submodule.span k (f '' A) := by
    suffices key : ∀ y ∈ AddSubmonoid.closure {y | ∃ a, n i + 1 ≤ a ∧
        ∃ u ∈ NegativeHalf.integralForm D, y = NegativeHalf.dividedPower i a * u},
        ∃ g : lusztigForm D, (g : GenericQuantumGroup D) =
          NegativeHalf.toQuantumGroup D.rootLattice y ∧
            ofForm D ζ g • weylVector D ζ m ∈ Submodule.span k (f '' A) by
      obtain ⟨g, hg, h⟩ := key _ ((crystalLabelling D).mem_span_integral_leftMultiples
        (crystalLabelling_isCompatible D) hi)
      rwa [weylElementVector,
        show globalFormElement D b = g from Subtype.ext ((coe_globalFormElement b).trans hg.symm)]
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, u, hu, rfl⟩ := hy
      obtain ⟨g, hg, eg⟩ := exists_negativePart_of_mem_integralForm hu
      refine ⟨dividedF D i a * g, ?_, ?_⟩
      · rw [map_mul, NegativeHalf.toQuantumGroup_dividedPower, MulMemClass.coe_mul, eg]
        rfl
      · rw [map_mul, mul_smul]
        have h := Submodule.mem_map_of_mem
          (f := Algebra.lsmul k k (WeylModule D ζ m) (ofForm D ζ (dividedF D i a)))
          (negativePart_smul_mem_span (ζ := ζ) (m := m) hg)
        rw [Submodule.map_span] at h
        refine Submodule.span_mono ?_ h
        rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨(a, c), ⟨ha, hc⟩, rfl⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add a c _ _ ha hc =>
      obtain ⟨g, eg, hg⟩ := ha
      obtain ⟨g', eg', hg'⟩ := hc
      exact ⟨g + g', by rw [AddMemClass.coe_add, eg, eg', map_add],
        by rw [map_add, add_smul]; exact add_mem hg hg'⟩
  have hb' := mem_span_of_mem_of_iSupIndep iSupIndep_weightSpace (f := f) (wt := wt) (s := A)
    (fun p _ => dividedF_smul_mem_weightSpace_sub i (weylElementVector_mem_weightSpace p.2) p.1)
    (weylElementVector_mem_weightSpace b) hb
  suffices key : Submodule.span k (f '' {p ∈ A | wt p = labelWeight m b}) ≤
      ((tensorSpan D ζ n m hD s).restrictScalars k).comap (vectorTensor D ζ n m hD) from key hb'
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨a, c⟩, ⟨⟨ha, -⟩, hwt⟩, rfl⟩
  have hdeg : (crystalLabelling D).deg c + single i a = (crystalLabelling D).deg b := by
    refine ((labelWeight_eq_sub_iff (m := m) hD).1 ?_).symm
    rw [← hwt]
    simp only [wt, labelWeight]
    rw [Finsupp.mapRange_add Nat.cast_add, Finsupp.mapRange_single, map_add,
      RootDatum.rootHom_single, sub_sub]
  refine tmul_dividedF_mem (X := weylModuleObject D ζ hD n) (Y := weylModuleObject D ζ hD m)
    (tensorSpan D ζ n m hD s) (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := n))
    (weylElementVector D ζ m c : WeylModule D ζ m) i a
    (fun j hj => dividedF_smul_weylVector i (lt_of_lt_of_le ha hj)) fun l hl => ?_
  show vectorTensor D ζ n m hD (ofForm D ζ (dividedF D i l) • weylElementVector D ζ m c) ∈ _
  refine vectorTensor_mem_tensorSpan hD (Submodule.span_mono ?_ (mem_span_weylElementVector hD
    (η := (crystalLabelling D).deg c + single i l) ?_))
  · rintro _ ⟨d, ⟨hd, hdd⟩, rfl⟩
    refine ⟨d, hs d hd ?_, rfl⟩
    rw [hdd, ← hdeg]
    simp only [map_add, Finsupp.degree_single]
    omega
  · rw [Finsupp.mapRange_add Nat.cast_add, Finsupp.mapRange_single, map_add,
      RootDatum.rootHom_single, ← sub_sub]
    exact dividedF_smul_mem_weightSpace_sub i (weylElementVector_mem_weightSpace c) l

/-- `E_i^(r)` takes the vector of a label into the module of the labels of lower degree. -/
lemma dividedE_smul_vectorTensor_mem {b : GlobalLabel D} {s : Set (GlobalLabel D)}
    (hs : ∀ c ∈ (crystalLabelling D).surviving m,
      ((crystalLabelling D).deg c).degree < ((crystalLabelling D).deg b).degree → c ∈ s)
    (i : I) {r : ℕ} (hr : r ≠ 0) :
    ofForm D ζ (dividedE D i r) • vectorTensor D ζ n m hD (weylElementVector D ζ m b) ∈
      tensorSpan D ζ n m hD s := by
  let y : weylModuleObject D ζ hD m := weylElementVector D ζ m b
  show FinDimModule.tensorAction (weylModuleObject D ζ hD n) (weylModuleObject D ζ hD m)
    (ofForm D ζ (dividedE D i r)) (weylObjectVector D ζ hD n ⊗ₜ[k] y) ∈ _
  rw [tensorAction_dividedE]
  refine Submodule.sum_mem _ fun j _ => ?_
  refine Submodule.smul_of_tower_mem (M := weylTensorObject D ζ n m hD) _ _ ?_
  rcases eq_or_ne j 0 with rfl | hj
  · rw [Nat.cast_zero, Finsupp.single_zero, lusztigForm.K_zero, one_mul, Nat.sub_zero,
      lusztigForm.dividedE_zero, map_one, map_one, Module.End.one_apply]
    show vectorTensor D ζ n m hD (ofForm D ζ (dividedE D i r) • weylElementVector D ζ m b) ∈ _
    refine vectorTensor_mem_tensorSpan hD (Submodule.span_mono ?_ (mem_span_of_mem_of_iSupIndep
      iSupIndep_weightSpace (f := weylElementVector D ζ m) (wt := labelWeight m)
      (s := (crystalLabelling D).surviving m) (fun c _ => weylElementVector_mem_weightSpace c)
      (dividedE_smul_mem_weightSpace_add i (weylElementVector_mem_weightSpace b) r)
      (by rw [span_weylElementVector]; trivial)))
    rintro _ ⟨c, ⟨hc, hw⟩, rfl⟩
    refine ⟨c, hs c hc ?_, rfl⟩
    have e : (crystalLabelling D).deg c + single i r = (crystalLabelling D).deg b := by
      refine ((labelWeight_eq_sub_iff (m := m) hD).1 ?_).symm
      rw [Finsupp.mapRange_add Nat.cast_add, Finsupp.mapRange_single, map_add,
        RootDatum.rootHom_single, ← sub_sub]
      exact eq_sub_of_add_eq hw.symm
    rw [← e]
    simp only [map_add, Finsupp.degree_single]
    omega
  · rw [show (weylModuleObject D ζ hD n).action (ofForm D ζ (dividedE D i j))
        (weylObjectVector D ζ hD n) = 0 from dividedE_smul_weylVector i hj,
      TensorProduct.zero_tmul]
    exact Submodule.zero_mem _

open scoped Classical in
/-- A down closed set generates at most the sum of the Weyl modules of its low labels, and with
equality it has a Weyl filtration. -/
lemma finrank_tensorSpan_le (s : Finset (GlobalLabel D)) :
    IsDownClosed m (↑s : Set (GlobalLabel D)) →
      finrank k ↥(tensorSpan D ζ n m hD ↑s) ≤
          ∑ b ∈ s with b ∈ (crystalLabelling D).lowLabels n,
            finrank (RatFunc ℚ) (HighestWeightModule D (tensorLabel D n m b)) ∧
        (∑ b ∈ s with b ∈ (crystalLabelling D).lowLabels n,
            finrank (RatFunc ℚ) (HighestWeightModule D (tensorLabel D n m b)) ≤
          finrank k ↥(tensorSpan D ζ n m hD ↑s) →
            HasWeylFiltration D ζ ↥(tensorSpan D ζ n m hD ↑s)) := by
  induction s using Finset.induction_on_max_value fun b => ((crystalLabelling D).deg b).degree with
  | empty =>
    intro _
    have h0 : tensorSpan D ζ n m hD ↑(∅ : Finset (GlobalLabel D)) = ⊥ := by simp [tensorSpan]
    rw [h0]
    exact ⟨by rw [finrank_zero_of_subsingleton]; exact Nat.zero_le _,
      fun _ => ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun j => j.elim0⟩⟩
  | insert b s hbs hmax ih =>
    intro hs'
    have hb : b ∈ (crystalLabelling D).surviving m := hs'.1 (Finset.mem_insert_self b s)
    have hlower : ∀ c ∈ (crystalLabelling D).surviving m,
        ((crystalLabelling D).deg c).degree < ((crystalLabelling D).deg b).degree →
          c ∈ (↑s : Set (GlobalLabel D)) := fun c hc h => by
      rcases Finset.mem_insert.1 (hs'.2 b (Finset.mem_insert_self b s) c hc h) with rfl | h'
      · exact absurd h (lt_irrefl _)
      · exact h'
    have hs : IsDownClosed m (↑s : Set (GlobalLabel D)) := by
      refine ⟨fun c hc => hs'.1 (Finset.mem_insert_of_mem hc), fun c hc d hd h => ?_⟩
      rcases Finset.mem_insert.1 (hs'.2 c (Finset.mem_insert_of_mem hc) d hd h) with rfl | h'
      · exact absurd (hmax c hc) (not_le.2 h)
      · exact h'
    set P := tensorSpan D ζ n m hD ↑s with hP
    set z := vectorTensor D ζ n m hD (weylElementVector D ζ m b) with hzdef
    have hins : tensorSpan D ζ n m hD ↑(insert b s) =
        Submodule.span (LusztigSpecialisation D ζ) {z} ⊔ P := by
      simp only [tensorSpan, Finset.coe_insert, Set.image_insert_eq, hP, hzdef,
        Submodule.span_insert]
    by_cases hlow : b ∈ (crystalLabelling D).lowLabels n
    swap
    · rw [Finset.filter_insert, if_neg hlow, hins, sup_eq_right.2
        ((Submodule.span_singleton_le_iff_mem
        _ _).2 (vectorTensor_mem_of_notMem_lowLabels hD hlow hlower))]
      exact ih hs
    rw [Finset.filter_insert, if_pos hlow,
      Finset.sum_insert (fun h => hbs (Finset.mem_filter.1 h).1), hins]
    have hzw : z ∈ weightSpace D ζ (weylTensorObject D ζ n m hD)
        fun l => (tensorLabel D n m b l : ℤ) := by
      have e : (fun l => (tensorLabel D n m b l : ℤ)) = (fun l => (n l : ℤ)) + labelWeight m b :=
        funext fun l => Int.toNat_of_nonneg (tensorWeight_nonneg hD hb hlow l)
      rw [e]
      exact tmul_mem_weightSpace (X := weylModuleObject D ζ hD n)
        (Y := weylModuleObject D ζ hD m) weylVector_mem_weightSpace
        (weylElementVector_mem_weightSpace b)
    obtain ⟨hle, hstep⟩ := finrank_sup_span_le hD hzw
      (fun i r hr => dividedE_smul_vectorTensor_mem hD hlower i hr : ∀ i r, r ≠ 0 →
        ofForm D ζ (dividedE D i r) • z ∈ P)
    obtain ⟨hle', hfil⟩ := ih hs
    exact ⟨hle.trans (Nat.add_le_add_left hle' _), fun hge => hstep
      (le_trans (Nat.add_le_add_left hle' _) hge) (hfil (Nat.le_of_add_le_add_left
        (hge.trans hle)))⟩

/-- The vectors of the surviving labels generate the tensor product. -/
lemma tensorSpan_surviving :
    tensorSpan D ζ n m hD ((crystalLabelling D).surviving m) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun t => ?_
  induction (t : weylModuleObject D ζ hD n ⊗[k] weylModuleObject D ζ hD m)
    using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul x y =>
    obtain ⟨a, rfl⟩ := WeylModule.mk_surjective (D := D) (ζ := ζ) (n := n) x
    rw [WeylModule.mk_eq_smul]
    refine FinDimModule.mem_of_left (weylModuleObject D ζ hD n) (weylModuleObject D ζ hD m) _
      (x := (weylVector D ζ n : WeylModule D ζ n)) (fun y => ?_) a y
    exact vectorTensor_mem_tensorSpan hD (by rw [span_weylElementVector]; trivial)

open scoped Classical in
/-- In finite type the tensor product of two Weyl modules has a Weyl filtration. -/
theorem hasWeylFiltration_weylTensorObject :
    HasWeylFiltration D ζ (weylTensorObject D ζ n m hD) := by
  have hs : IsDownClosed m (↑(finite_surviving (m := m) hD).toFinset : Set (GlobalLabel D)) := by
    rw [Set.Finite.coe_toFinset]
    exact ⟨subset_rfl, fun _ _ b hb _ => hb⟩
  obtain ⟨-, hfil⟩ := finrank_tensorSpan_le (ζ := ζ) (n := n) hD _ hs
  rw [Set.Finite.coe_toFinset, tensorSpan_surviving] at hfil
  refine (hfil ?_).of_linearEquiv Submodule.topEquiv
  refine (QuantumGroup.sum_finrank_highestWeightModule_le hD).trans (le_of_eq ?_)
  rw [(Submodule.topEquiv.restrictScalars k).finrank_eq]
  show _ = finrank k (weylModuleObject D ζ hD n ⊗[k] weylModuleObject D ζ hD m)
  rw [finrank_tensorProduct]
  exact (congrArg₂ (· * ·) (finrank_weylModule_eq n) (finrank_weylModule_eq m)).symm

end LusztigSpecialisation

end Canon

end
