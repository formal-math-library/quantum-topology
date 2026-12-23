import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.ContinuousBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.PairDimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.PairForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Path
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.PathPositive
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.PositiveProduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SimpleBelowLevel
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.WeylPositive

/-!
# Positivity of the product with a generator at the root of the level

Let `ν`, `λ` be weights of the alcove and `g` one that is minuscule or the highest short root. On
the singular vectors of weight `ν` of `V(λ) ⊗ V(g)` the form, times the conjugate of the phase of
`ν`, is positive at the start of the path, nondegenerate before its end and Hermitian, and the
space has constant dimension. So it is non-negative at the root of the level.

## Main results

* `Canon.LusztigSpecialisation.conj_twistPhase_mul_weylPairForm_nonneg`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct ComplexConjugate ComplexOrder Module Set

namespace Canon.LusztigSpecialisation

open FinDimModule (flipPairing)
open lusztigForm (labelWeight)

variable {I : Type} {D : CartanDatum I}

section Pair

variable {ζ : ℂˣ} {m n : I → ℕ} [FiniteDimensional ℂ (WeylModule D ζ m)]
  [FiniteDimensional ℂ (WeylModule D ζ n)]

/-- A tensor of two global basis vectors has the sum of their weights. -/
lemma tmul_weylGlobalBasis_mem_weightSpace (p : weylLabels D m × weylLabels D n) :
    (weylGlobalBasis D ζ m p.1 ⊗ₜ[ℂ] weylGlobalBasis D ζ n p.2 :
        WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n) ∈ weightSpace D ζ
      (FinDimModule.of ℂ (LusztigSpecialisation D ζ) (WeylModule D ζ m) ⊗
        FinDimModule.of ℂ (LusztigSpecialisation D ζ) (WeylModule D ζ n) :
        FinDimModule ℂ (LusztigSpecialisation D ζ))
      (labelWeight m p.1.1 + labelWeight n p.2.1) := by
  let X := FinDimModule.of ℂ (LusztigSpecialisation D ζ) (WeylModule D ζ m)
  let Y := FinDimModule.of ℂ (LusztigSpecialisation D ζ) (WeylModule D ζ n)
  have hx : weylGlobalVector D ζ m p.1 ∈ weightSpace D ζ X (labelWeight m p.1.1) :=
    weylGlobalVector_mem_weightSpace ζ p.1.1
  have hy : weylGlobalVector D ζ n p.2 ∈ weightSpace D ζ Y (labelWeight n p.2.1) :=
    weylGlobalVector_mem_weightSpace ζ p.2.1
  rw [weylGlobalBasis_apply, weylGlobalBasis_apply]
  exact tmul_mem_weightSpace (X := X) (Y := Y) hx hy

/-- At parameter one the product form without phases is positive. -/
lemma re_weylPairForm_one_pos (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ)) (hD : D.IsFiniteType)
    (h1 : ζ = 1) {v : WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n} (hv : v ≠ 0) :
    0 < (weylPairForm hζ 1 1 LinearMap.id v v).re := by
  subst h1
  show 0 < (flipPairing ((1 : ℂ) • weylForm hζ m) ((1 : ℂ) • weylForm hζ n) v
    (TensorProduct.comm ℂ _ _ v)).re
  rw [one_smul, one_smul]
  exact FinDimModule.re_flipPairing_comm_pos (fun x y => conj_weylForm hζ m y x)
    (fun _ hx => re_weylForm_one_pos hD hζ hx) (fun x y => conj_weylForm hζ n y x)
    (fun _ hx => re_weylForm_one_pos hD hζ hx) hv

end Pair

section Continuity

variable [Fintype I] {T : Type*} [TopologicalSpace T] {s ζ : T → ℂˣ}
  (hs : Continuous fun t => ((s t : ℂˣ) : ℂ)) (hζc : Continuous fun t => ((ζ t : ℂˣ) : ℂ))
  (hζ : ∀ t, conj (ζ t : ℂ) = (((ζ t)⁻¹ : ℂˣ) : ℂ)) {m n : I → ℕ}
  [Fintype (weylLabels D m)] [Fintype (weylLabels D n)] {word : T → List I}
  {R : ∀ t, WeylModule D (ζ t) m ⊗[ℂ] WeylModule D (ζ t) n →ₗ[ℂ]
    WeylModule D (ζ t) m ⊗[ℂ] WeylModule D (ζ t) n}

include hs hζc in
/-- The entries of the form of two Weyl modules are continuous in the parameter. -/
lemma continuous_weylPairForm (hD : D.IsFiniteType)
    (hR : ∀ t, IsRMatrixAction D (ζ t) (s t) (word t) (WeylModule D (ζ t) m)
      (WeylModule D (ζ t) n) (R t)) {a b : T → ℂ} (ha : Continuous a) (hb : Continuous b)
    (p q : weylLabels D m × weylLabels D n) :
    Continuous fun t => weylPairForm (hζ t) (a t) (b t) (R t)
      (weylGlobalBasis D (ζ t) m p.1 ⊗ₜ[ℂ] weylGlobalBasis D (ζ t) n p.2)
      (weylGlobalBasis D (ζ t) m q.1 ⊗ₜ[ℂ] weylGlobalBasis D (ζ t) n q.2) := by
  refine Continuous.congr (continuous_finsetSum Finset.univ fun p' _ =>
    (IsRMatrixAction.continuous_repr hD hs hR q.1 q.2 p').mul
      ((hb.mul (continuous_weylForm hζc hζ n p.2 p'.2)).mul
        (ha.mul (continuous_weylForm hζc hζ m p.1 p'.1)))) fun t => ?_
  rw [weylPairForm_apply]
  refine Eq.trans ?_ (congrArg (fun z => flipPairing (a t • weylForm (hζ t) m)
      (b t • weylForm (hζ t) n)
      (weylGlobalBasis D (ζ t) m p.1 ⊗ₜ[ℂ] weylGlobalBasis D (ζ t) n p.2)
      (TensorProduct.comm ℂ _ _ z))
    (((weylGlobalBasis D (ζ t) m).tensorProduct (weylGlobalBasis D (ζ t) n)).sum_repr
      (R t (weylGlobalBasis D (ζ t) m q.1 ⊗ₜ[ℂ] weylGlobalBasis D (ζ t) n q.2))))
  simp only [map_sum, map_smul, Basis.tensorProduct_apply', TensorProduct.comm_tmul,
    FinDimModule.flipPairing_tmul, LinearMap.smul_apply, Pi.mul_apply, smul_eq_mul]

end Continuity

section Path

variable [Fintype I] {s ζ : ℝ → ℂˣ} {a b : ℝ → ℂ} {m g n : I → ℕ}
  [∀ t, FiniteDimensional ℂ (WeylModule D (ζ t) m)]
  [∀ t, FiniteDimensional ℂ (WeylModule D (ζ t) g)] {word : List I}

/-- The form of two Weyl modules is non-negative on singular vectors at the end of a path from
one on which they stay simple and before whose end singular vectors are seen by maps to the Weyl
module of their weight. -/
theorem conj_mul_weylPairForm_nonneg_of_path (hD : D.IsFiniteType)
    (hs : ∀ t, s t ^ D.weightDenominator = ζ t) (hsc : Continuous fun t => ((s t : ℂˣ) : ℂ))
    (hs0 : s 0 = 1) (hs1 : ∀ t, conj (s t : ℂ) = (((s t)⁻¹ : ℂˣ) : ℂ))
    (hζ : ∀ t, conj (ζ t : ℂ) = (((ζ t)⁻¹ : ℂˣ) : ℂ))
    (ha : Continuous a) (ha0 : a 0 = 1) (ha1 : ∀ t, conj (a t) * a t = 1)
    (ha2 : ∀ t, a t ^ 2 = ((s t ^ weylTwistExponent D m : ℂˣ) : ℂ))
    (hb : Continuous b) (hb0 : b 0 = 1) (hb1 : ∀ t, conj (b t) * b t = 1)
    (hb2 : ∀ t, b t ^ 2 = ((s t ^ weylTwistExponent D g : ℂˣ) : ℂ))
    {p : ℝ → ℂ} (hp : Continuous p) (hp0 : p 0 = 1) (hp1 : ∀ t, conj (p t) * p t = 1)
    (hp2 : ∀ t, p t ^ 2 = ((s t ^ weylTwistExponent D n : ℂˣ) : ℂ))
    {R : ∀ t, WeylModule D (ζ t) m ⊗[ℂ] WeylModule D (ζ t) g →ₗ[ℂ]
      WeylModule D (ζ t) m ⊗[ℂ] WeylModule D (ζ t) g}
    (hR : ∀ t, IsRMatrixAction D (ζ t) (s t) word (WeylModule D (ζ t) m) (WeylModule D (ζ t) g)
      (R t))
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l ∈ ({m, g} : Set (I → ℕ)),
      IsSimpleModule (LusztigSpecialisation D (ζ t)) (WeylModule D (ζ t) l) ∧
        IsTilting D (ζ t) (WeylModule D (ζ t) l))
    (hsee : ∀ t ∈ Ico (0 : ℝ) 1,
      ∀ v : (FinDimModule.of ℂ (LusztigSpecialisation D (ζ t)) (WeylModule D (ζ t) m) ⊗
        FinDimModule.of ℂ (LusztigSpecialisation D (ζ t)) (WeylModule D (ζ t) g) :
          FinDimModule ℂ (LusztigSpecialisation D (ζ t))),
      v ∈ singularSpace D (ζ t) _ (fun i => (n i : ℤ)) → v ≠ 0 →
        ∃ f : _ →ₗ[LusztigSpecialisation D (ζ t)] WeylModule D (ζ t) n, f v ≠ 0)
    {v : (FinDimModule.of ℂ (LusztigSpecialisation D (ζ 1)) (WeylModule D (ζ 1) m) ⊗
      FinDimModule.of ℂ (LusztigSpecialisation D (ζ 1)) (WeylModule D (ζ 1) g) :
        FinDimModule ℂ (LusztigSpecialisation D (ζ 1)))}
    (hv : v ∈ singularSpace D (ζ 1) _ fun i => (n i : ℤ)) :
    0 ≤ conj (p 1) * weylPairForm (hζ 1) (a 1) (b 1) (R 1) v v := by
  classical
  have hζc : Continuous fun t => ((ζ t : ℂˣ) : ℂ) := by
    simp only [← hs, Units.val_pow_eq_pow_val]
    exact hsc.pow D.weightDenominator
  have : Finite (weylLabels D m) := finite_weylLabels hD m
  have : Finite (weylLabels D g) := finite_weylLabels hD g
  cases nonempty_fintype (weylLabels D m)
  cases nonempty_fintype (weylLabels D g)
  let X : ∀ t, FinDimModule ℂ (LusztigSpecialisation D (ζ t)) := fun t =>
    FinDimModule.of ℂ (LusztigSpecialisation D (ζ t)) (WeylModule D (ζ t) m) ⊗
      FinDimModule.of ℂ (LusztigSpecialisation D (ζ t)) (WeylModule D (ζ t) g)
  let e : ∀ t, Basis (weylLabels D m × weylLabels D g) ℂ (X t) := fun t =>
    ((weylGlobalBasis D (ζ t) m).tensorProduct (weylGlobalBasis D (ζ t) g) :
      Basis _ ℂ (WeylModule D (ζ t) m ⊗[ℂ] WeylModule D (ζ t) g))
  have he : ∀ t p, e t p = (weylGlobalBasis D (ζ t) m p.1 ⊗ₜ[ℂ] weylGlobalBasis D (ζ t) g p.2 :
      WeylModule D (ζ t) m ⊗[ℂ] WeylModule D (ζ t) g) := fun t p =>
    Basis.tensorProduct_apply' _ _ _
  let B : ∀ t, X t →ₗ⋆[ℂ] X t →ₗ[ℂ] ℂ := fun t => weylPairForm (hζ t) (a t) (b t) (R t)
  have hprop := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    haveI := (hW t ht m (Or.inl rfl)).1
    haveI := (hW t ht g (Or.inr rfl)).1
    weylPairForm_properties (hζ t) hD (hs t) (hs1 t) (ha1 t) (ha2 t) (hb1 t) (hb2 t) (hR t)
  refine @conj_mul_nonneg_of_path I D _ (weylLabels D m × weylLabels D g) _
    (fun q => labelWeight m q.1.1 + labelWeight g q.2.1) (fun i => (n i : ℤ)) ζ
    (fun t => (X t : Type)) (fun t => inferInstance) (fun t => inferInstance)
    (fun t => inferInstance) (fun t => inferInstance) 0 1 zero_le_one p hp.continuousOn
    (fun t _ => hp1 t) e
    (fun t q => (congrArg (fun z : X t => z ∈ weightSpace D (ζ t) (X t) _) (he t q)).mpr
      (tmul_weylGlobalBasis_mem_weightSpace q)) B (fun i r q q' => ?_) (fun q q' => ?_)
    (finrank ℂ (singularSpace D (ζ 0) (X 0) fun i => (n i : ℤ)))
    (fun t ht => ?_) (fun t ht v hv w hw => ?_) (fun t ht v hv h => ?_) (fun v _ hv => ?_) v hv
  · refine (Continuous.congr (continuous_repr_dividedE_tensor hζc
      (X := fun t => FinDimModule.of ℂ (LusztigSpecialisation D (ζ t)) (WeylModule D (ζ t) m))
      (Y := fun t => FinDimModule.of ℂ (LusztigSpecialisation D (ζ t)) (WeylModule D (ζ t) g))
      (fun t => weylGlobalBasis D (ζ t) m) (fun t => weylGlobalBasis D (ζ t) g)
      (continuous_repr_ofForm_smul hζc m) (continuous_repr_ofForm_smul hζc g) i r q q')
      fun t => ?_).continuousOn
    exact (congrArg (fun z : X t => (e t).repr
      (ofForm D (ζ t) (lusztigForm.dividedE D i r) • z) q') (he t q)).symm
  · refine (Continuous.congr (continuous_weylPairForm hsc hζc hζ hD hR ha hb q q')
      fun t => ?_).continuousOn
    exact (congrArg₂ (fun x y : X t => B t x y) (he t q) (he t q')).symm
  · exact finrank_singularSpace_weylModule_tensor_eq hD (hW t ht m (Or.inl rfl)).2
      (hW t ht g (Or.inr rfl)).2 (hW 0 ⟨le_rfl, zero_le_one⟩ m (Or.inl rfl)).2
      (hW 0 ⟨le_rfl, zero_le_one⟩ g (Or.inr rfl)).2 _
  · rw [hp2]
    exact (hprop t ht).2.2.2 n v hv w hw
  · by_contra hv0
    obtain ⟨f, hf⟩ := hsee t ht v hv hv0
    obtain ⟨hinv, hinj, hsurj, -⟩ := hprop t (Ico_subset_Icc_self ht)
    obtain ⟨w, hw, hne⟩ := exists_singular_apply_ne_zero (hζ t) hD hinv hinj hsurj f hv hf
    exact hne (h w hw)
  · rw [hp0, map_one, one_mul]
    have hR0 : R 0 = LinearMap.id := (hR 0).eq_id_of_eq_one hD hs0
    have eB : B 0 v v = weylPairForm (hζ 0) 1 1 LinearMap.id v v := by
      simp only [B, hR0, ha0, hb0]
      rfl
    rw [eB]
    exact re_weylPairForm_one_pos (hζ 0) hD (by rw [← hs, hs0, one_pow]) hv

end Path

variable [Fintype I] (hD : D.IsNormalisedSimple) {ℓ : ℕ} (hℓd : D.lacingNumber ∣ ℓ) (hℓ : ℓ ≠ 0)
  (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ)

include hD hℓd hℓ h0

/-- On the path the Weyl modules of the alcove are simple and tilting. -/
theorem isSimpleModule_weylModule_levelPath {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSimpleModule (LusztigSpecialisation D (D.levelPath ℓ t ^ D.weightDenominator))
        (WeylModule D (D.levelPath ℓ t ^ D.weightDenominator) n) ∧
      IsTilting D (D.levelPath ℓ t ^ D.weightDenominator)
        (WeylModule D (D.levelPath ℓ t ^ D.weightDenominator) n) := by
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [D.levelPath_one]
    exact ⟨(isSimpleModule_weylModule_levelRoot hD hℓ hn).1,
      (isSimpleModule_weylModule_levelRoot hD hℓ hn).2.1⟩
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  refine And.imp_right (fun h => h.1) (isSimpleModule_weylModule_of_lt_orderOf hD
    (s := D.levelPath ℓ t) rfl hword hℓd h0 (D.levelPath_pow_eq_one_or_lt_orderOf ht.1 h1)
    fun θ hθ => ?_)
  linarith [hD.weightPairing_add_le_of_mem_fundamentalAlcove hℓd hn hθ,
    Int.natCast_nonneg D.lacingNumber]

/-- **The form of `V(λ) ⊗ V(g)` is non-negative on singular vectors at the root of the level.** -/
theorem conj_twistPhase_mul_weylPairForm_nonneg
    {m g n : I → ℕ} (hm : (fun i => (m i : ℤ)) ∈ D.fundamentalAlcove ℓ)
    (hg : (fun i => (g i : ℤ)) ∈ D.fundamentalAlcove ℓ)
    (hsmall : ∀ φ, D.IsHighestShortRoot φ →
      D.weightPairing (fun i => (g i : ℤ)) φ ≤ D.form φ φ)
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ) {s ζ : ℂˣ} (hs : s = D.levelRoot ℓ)
    (hsζ : s ^ D.weightDenominator = ζ) (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ)) {word : List I}
    [FiniteDimensional ℂ (WeylModule D ζ m)] [FiniteDimensional ℂ (WeylModule D ζ g)]
    {R : WeylModule D ζ m ⊗[ℂ] WeylModule D ζ g →ₗ[ℂ] WeylModule D ζ m ⊗[ℂ] WeylModule D ζ g}
    (hR : IsRMatrixAction D ζ s word (WeylModule D ζ m) (WeylModule D ζ g) R)
    {v : (FinDimModule.of ℂ (LusztigSpecialisation D ζ) (WeylModule D ζ m) ⊗
      FinDimModule.of ℂ (LusztigSpecialisation D ζ) (WeylModule D ζ g) :
        FinDimModule ℂ (LusztigSpecialisation D ζ))}
    (hv : v ∈ singularSpace D ζ _ fun i => (n i : ℤ)) :
    0 ≤ conj (D.twistPhase ℓ 1 n) *
      weylPairForm hζ (D.twistPhase ℓ 1 m) (D.twistPhase ℓ 1 g) R v v := by
  subst hsζ
  obtain rfl : s = D.levelPath ℓ 1 := hs.trans (D.levelPath_one ℓ).symm
  have hword : D.IsLongestWord word := hR.2.1
  have := fun t l => finiteDimensional_weylModule (k := ℂ)
    (ζ := D.levelPath ℓ t ^ D.weightDenominator) (n := l) hD.1.1
  let Rt := fun t => rMatrixOperator word (D.levelPath ℓ t)
    (isTypeOne_weylModule D (D.levelPath ℓ t ^ D.weightDenominator) m)
    (isTypeOne_weylModule D (D.levelPath ℓ t ^ D.weightDenominator) g)
  have hRt : ∀ t, IsRMatrixAction D (D.levelPath ℓ t ^ D.weightDenominator) (D.levelPath ℓ t) word
      (WeylModule D (D.levelPath ℓ t ^ D.weightDenominator) m)
      (WeylModule D (D.levelPath ℓ t ^ D.weightDenominator) g) (Rt t) := fun t =>
    isRMatrixAction_rMatrixOperator hD.1.1 hword (isTypeOne_weylModule D _ m)
      (isTypeOne_weylModule D _ g) rfl
  rw [hR.eq_of_isFiniteType hD.1.1 (hRt 1)]
  refine conj_mul_weylPairForm_nonneg_of_path hD.1.1
    (s := D.levelPath ℓ) (ζ := fun t => D.levelPath ℓ t ^ D.weightDenominator)
    (p := fun t => D.twistPhase ℓ t n) (a := fun t => D.twistPhase ℓ t m)
    (b := fun t => D.twistPhase ℓ t g) (fun _ => rfl) (D.continuous_levelPath ℓ)
    (D.levelPath_zero ℓ) (D.conj_levelPath ℓ)
    (fun t => by simp [D.conj_levelPath, inv_pow]) (D.continuous_twistPhase ℓ m)
    (D.twistPhase_zero ℓ m) (fun t => D.conj_twistPhase_mul ℓ t m)
    (fun t => D.twistPhase_sq ℓ t m) (D.continuous_twistPhase ℓ g) (D.twistPhase_zero ℓ g)
    (fun t => D.conj_twistPhase_mul ℓ t g) (fun t => D.twistPhase_sq ℓ t g)
    (D.continuous_twistPhase ℓ n) (D.twistPhase_zero ℓ n)
    (fun t => D.conj_twistPhase_mul ℓ t n) (fun t => D.twistPhase_sq ℓ t n) hRt
    (fun t ht l hl => ?_) (fun t ht w hw hw0 => ?_) hv
  · rcases hl with rfl | rfl
    exacts [isSimpleModule_weylModule_levelPath hD hℓd hℓ h0 hm ht,
      isSimpleModule_weylModule_levelPath hD hℓd hℓ h0 hg ht]
  · have := isSemisimpleModule_tensor_weylModule (k := ℂ) hD (s := D.levelPath ℓ t) rfl
      hword hℓd h0 (D.levelPath_pow_eq_one_or_lt_orderOf ht.1 ht.2) hm hsmall
    obtain ⟨f, hf⟩ := exists_hom_weylModule_apply_eq
      (isSimpleModule_weylModule_levelPath hD hℓd hℓ h0 hn (Ico_subset_Icc_self ht)).1 hw hw0
    exact ⟨f, hf.trans_ne (weylVector_ne_zero D _ n)⟩

end Canon.LusztigSpecialisation

end
