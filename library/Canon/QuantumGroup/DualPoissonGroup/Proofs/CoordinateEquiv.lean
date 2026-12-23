/-
The isomorphism of the regular functions of the dual group with the l-centre.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CoordinateDerivations
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CotangentTriangular
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.BracketFormula

/-!
# The translations of `Z₀` are the invariant fields of `G*`

The coordinates on `G*` given by the two Lie algebras of derivations identify the regular
functions with `Z₀` in such a way that the translation by a tangent vector acts on every matrix
coefficient as the left invariant field of that vector.

## Main results

* `Uq.exists_coordinateEquiv`: the isomorphism.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent InfinitesimalTranslation MvPolynomial DerivationPairing
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumGroup

namespace Uq

universe u

variable {I : Type u} {C : CartanDatum I} {w : List I} [Fintype I] [DecidableEq I]

section Equiv

variable (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
  {bp : Module.Basis (Fin w.length) ℂ (CartanMatrix.posNilradical C.cartan)}
  {bm : Module.Basis (Fin w.length) ℂ (CartanMatrix.negNilradical C.cartan)}
  {ρp : CartanMatrix.posNilradical C.cartan →ₗ⁅ℂ⁆
    Derivation ℂ (MvPolynomial (Fin w.length) ℂ) (MvPolynomial (Fin w.length) ℂ)}
  {ρm : CartanMatrix.negNilradical C.cartan →ₗ⁅ℂ⁆
    Derivation ℂ (MvPolynomial (Fin w.length) ℂ) (MvPolynomial (Fin w.length) ℂ)}
  (hdeg : ∀ i j, ∀ a ∈ (ρp (bp i) (X j)).support,
    Finsupp.weight (rootHeight C w) a + rootHeight C w i ≤ rootHeight C w j)
  (hδ : ∀ i j, constantCoeff (ρp (bp i) (X j)) = if i = j then 1 else 0)
  (hkdeg : ∀ i j, ∀ a ∈ (ρm (bm i) (X j)).support,
    Finsupp.weight (rootHeight C w) a + rootHeight C w i ≤ rootHeight C w j)
  (hkδ : ∀ i j, constantCoeff (ρm (bm i) (X j)) = if i = j then 1 else 0)

include hdeg hδ hkdeg hkδ

/-- The regular functions of `G*` in the coordinates of `Z₀`. -/
def coordinateEquiv : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ]
    AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  (C.functionsEquiv hC ρm ρp hkdeg (rootHeight_pos (hw := hw)) hkδ hdeg
    (rootHeight_pos (hw := hw)) hδ).trans (coordinateChange C w)

variable {ν : I →₀ ℤ} {φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
  (hφ : ∀ γ, γ ≠ ν → ∀ z ∈ C.rootSpace γ, φ z = 0) {x : Matrix.ToLieAlgebra ℂ C.cartan}
  {f : MvPolynomial (Fin w.length) ℂ}

include hφ

/-- A coefficient of the first factor in the coordinates of `Z₀`. -/
theorem coordinateEquiv_zero
    (hf : ∀ u, DerivationPairing.pairing ρp f u =
      φ (UniversalEnvelopingAlgebra.lift ℂ (C.adIncl _) u x)) :
    coordinateEquiv hC hw hdeg hδ hkdeg hkδ (CartanMatrix.coefficientFamily C.cartan 0 φ x) =
      AddMonoidAlgebra.single (0, -ν, 0) 1 * twistedEmbed C w f := by
  obtain ⟨g, hg, hg'⟩ := C.exists_coefficientPolynomial hC
    (C.posNilradical_le_degreeFiltration hC) (rootHeight_pos (hw := hw)) hdeg hδ φ x
  obtain rfl : f = g := sub_eq_zero.1 <| eq_zero_of_forall_pairing_eq_zero hdeg
    (rootHeight_pos (hw := hw)) hδ fun u => by rw [map_sub, LinearMap.sub_apply, hf, hg', sub_self]
  rw [coordinateEquiv, AlgEquiv.trans_apply, CartanMatrix.coefficientFamily_apply,
    C.functionsEquiv_coefficient_zero hC ρm ρp hkdeg _ hkδ hdeg _ hδ hφ hg, map_mul,
    coordinateChange_single, coordinateChange_inclPos, map_zero, zero_sub]

/-- A coefficient of the second factor in the coordinates of `Z₀`. -/
theorem coordinateEquiv_one
    (hf : ∀ u, DerivationPairing.pairing ρm f u =
      φ (UniversalEnvelopingAlgebra.lift ℂ (C.adIncl _) u x)) :
    coordinateEquiv hC hw hdeg hδ hkdeg hkδ (CartanMatrix.coefficientFamily C.cartan 1 φ x) =
      AddMonoidAlgebra.single (0, ν, 0) 1 * posEmbed w f := by
  obtain ⟨g, hg, hg'⟩ := C.exists_coefficientPolynomial hC
    (C.negNilradical_le_degreeFiltration hC) (rootHeight_pos (hw := hw)) hkdeg hkδ φ x
  obtain rfl : f = g := sub_eq_zero.1 <| eq_zero_of_forall_pairing_eq_zero hkdeg
    (rootHeight_pos (hw := hw)) hkδ fun u => by rw [map_sub, LinearMap.sub_apply, hf, hg', sub_self]
  rw [coordinateEquiv, AlgEquiv.trans_apply, CartanMatrix.coefficientFamily_apply,
    C.functionsEquiv_coefficient_one hC ρm ρp hkdeg _ hkδ hdeg _ hδ hφ hg, map_mul,
    coordinateChange_single, coordinateChange_inclNeg, map_zero, zero_sub, neg_neg]

end Equiv

variable {hC : C.IsFiniteType} {ζ : ℂˣ} {l : ℕ} {hl : 1 < l}
  {hodd : Odd l} {hd : ∀ i, l.Coprime (C.d i)} {hζ : IsPrimitiveRoot (ζ : ℂ) l}
  {hw : C.IsLongestWord w}
  {Δ : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[ℂ]
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
  (hε : ∀ f, contractRight (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
  (hz : ∀ μ : I →₀ ℤ, Δ (AddMonoidAlgebra.single (0, μ, 0) 1) =
    AddMonoidAlgebra.single (0, μ, 0) 1 ⊗ₜ AddMonoidAlgebra.single (0, μ, 0) 1)
  (hneg : ∀ a : Fin w.length → ℕ, Δ (AddMonoidAlgebra.single (a, 0, 0) 1) ∈ Submodule.span ℂ
    {X | ∃ a₁ a₂, posWeight C w a₁ + posWeight C w a₂ = posWeight C w a ∧
      X = AddMonoidAlgebra.single (a₁, -posWeight C w a₂, 0) 1 ⊗ₜ
        AddMonoidAlgebra.single (a₂, 0, 0) 1})
  (hpos : ∀ b : Fin w.length → ℕ, Δ (posMonomial ℂ w b) ∈ Submodule.span ℂ
    {X | ∃ b₁ b₂, posWeight C w b₁ + posWeight C w b₂ = posWeight C w b ∧
      X = AddMonoidAlgebra.single (0, 0, b₁) 1 ⊗ₜ
        AddMonoidAlgebra.single (0, posWeight C w b₁, b₂) 1})

include hz hneg in
/-- A translation whose functional vanishes where the `x`-coordinates do kills the polynomials
in the `y_r z ^ β_r`. -/
theorem translationMap_twistedEmbed_eq_zero {d : Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ u, u.2.2 = 0 → tangentFunctional hC hl hodd hd hζ hw d u = 0)
    (f : MvPolynomial (Fin w.length) ℂ) :
    translationMap hC hl hodd hd hζ hw hε d (twistedEmbed C w f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    have e : twistedEmbed C w (X j) =
        AddMonoidAlgebra.single (Pi.single j 1, posWeight C w (Pi.single j 1), 0) 1 := by
      simp [twistedEmbed, posWeight_single]
    have hX : translationMap hC hl hodd hd hζ hw hε d (twistedEmbed C w (X j)) = 0 :=
      (Submodule.mem_bot ℂ).1 <| e.symm ▸ translationMap_twisted_mem hε hz hneg d _
        fun a₁ a₂ _ hne => absurd (h _ (linCoordinates_neg_side _ _)) hne
    rw [map_mul, Derivation.leibniz, hf, hX, smul_zero, smul_zero, add_zero]

include hpos in
/-- A translation whose functional vanishes where the `y`-coordinates do kills the polynomials
in the `x_r`. -/
theorem translationMap_posEmbed_eq_zero {d : Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ u, u.1 = 0 → tangentFunctional hC hl hodd hd hζ hw d u = 0)
    (f : MvPolynomial (Fin w.length) ℂ) :
    translationMap hC hl hodd hd hζ hw hε d (posEmbed w f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    have e : posEmbed (I := I) w (X j) = posMonomial ℂ w (Pi.single j 1) := by
      simp [posEmbed, posMonomial]
    have hX : translationMap hC hl hodd hd hζ hw hε d (posEmbed w (X j)) = 0 :=
      (Submodule.mem_bot ℂ).1 <| e.symm ▸ translationMap_posMonomial_mem hε hpos d _
        fun b₁ b₂ _ hne => absurd (h _ (linCoordinates_pos_side _ _)) hne
    rw [map_mul, Derivation.leibniz, hf, hX, smul_zero, smul_zero, add_zero]

variable
  (hε' : ∀ f, contractLeft (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
  (hP : ∀ f g, Δ ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      (lCenterBracket hC hl hodd hd hζ hw).tensorBracket (Δ f) (Δ g))
  (hx : ∀ i r, C.wordRoot w r = Finsupp.single i 1 → Δ (rootCoordinate ℂ w (.inl r)) =
      rootCoordinate ℂ w (.inl r) ⊗ₜ AddMonoidAlgebra.single (0, Finsupp.single i 1, 0) 1 +
        1 ⊗ₜ rootCoordinate ℂ w (.inl r))
  (hy : ∀ i r, C.wordRoot w r = Finsupp.single i 1 → Δ (rootCoordinate ℂ w (.inr r)) =
      rootCoordinate ℂ w (.inr r) ⊗ₜ 1 +
        AddMonoidAlgebra.single (0, -Finsupp.single i 1, 0) 1 ⊗ₜ rootCoordinate ℂ w (.inr r))
  (hΔ : ∀ f, TensorProduct.assoc ℂ _ _ _ (Δ.toLinearMap.rTensor _ (Δ f)) =
      Δ.toLinearMap.lTensor _ (Δ f))

include hz hneg hpos hε' hP hx hy hΔ

/-- **The translations are the left invariant fields of `G*`.** -/
theorem exists_coordinateEquiv :
    ∃ θ : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ]
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)),
      (∀ s φ x, aug ℂ (Fin w.length) I (Fin w.length)
        (θ (CartanMatrix.coefficientFamily C.cartan s φ x)) = φ x) ∧
      ∀ d s φ x, translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw d)
          (θ (CartanMatrix.coefficientFamily C.cartan s φ x)) =
        θ (CartanMatrix.coefficientFamily C.cartan s φ ⁅C.factorHalfAdjoint hC s d, x⁆) := by
  classical
  obtain ⟨bp, hbp⟩ := exists_posBasis hC hl hodd hd hζ hw
  obtain ⟨bm, hbm⟩ := exists_negBasis hC hl hodd hd hζ hw
  obtain ⟨ρp, hρp, hdeg, hδ⟩ := exists_posDerivations hε hz hneg hε' hP hx hy hΔ hbp
  obtain ⟨ρm, hρm, hkdeg, hkδ⟩ := exists_negDerivations hε hpos hε' hP hx hy hΔ hbm
  have hh0 := rootHeight_pos (hw := hw)
  have hn := C.posNilradical_le_degreeFiltration hC
  have hm := C.negNilradical_le_degreeFiltration hC
  set θ := coordinateEquiv hC hw hdeg hδ hkdeg hkδ
  refine ⟨θ, fun s φ x => ?_, fun d => ?_⟩
  · refine C.dual_induction hC (p := fun φ => aug ℂ (Fin w.length) I (Fin w.length)
      (θ (CartanMatrix.coefficientFamily C.cartan s φ x)) = φ x) (fun ν φ hφ => ?_) (by simp)
      (fun φ ψ h h' => by simp [h, h']) φ
    fin_cases s
    · obtain ⟨f, -, hf⟩ := C.exists_coefficientPolynomial hC hn hh0 hdeg hδ φ x
      rw [Fin.zero_eta, coordinateEquiv_zero hC hw hdeg hδ hkdeg hkδ hφ hf, map_mul, aug_single,
        aug_twistedEmbed, if_pos ⟨rfl, rfl⟩, one_mul]
      simpa [DerivationPairing.pairing_apply] using hf 1
    · obtain ⟨f, -, hf⟩ := C.exists_coefficientPolynomial hC hm hh0 hkdeg hkδ φ x
      rw [Fin.mk_one, coordinateEquiv_one hC hw hdeg hδ hkdeg hkδ hφ hf, map_mul, aug_single,
        aug_posEmbed, if_pos ⟨rfl, rfl⟩, one_mul]
      simpa [DerivationPairing.pairing_apply] using hf 1
  intro s φ x
  change translationMap hC hl hodd hd hζ hw hε d _ = _
  refine C.dual_induction hC (p := fun φ => translationMap hC hl hodd hd hζ hw hε d
      (θ (CartanMatrix.coefficientFamily C.cartan s φ x)) =
        θ (CartanMatrix.coefficientFamily C.cartan s φ ⁅C.factorHalfAdjoint hC s d, x⁆))
    (fun ν φ hφ => ?_) (by simp) (fun φ ψ h h' => by simp [h, h']) φ
  obtain ⟨p, hp, η', hη', m, hm', rfl⟩ := C.exists_triangular d
  obtain ⟨η, hη, rfl⟩ : ∃ η ∈ CartanMatrix.cartanSpan C.cartan, (2 : ℂ) • η = η' :=
    ⟨(2 : ℂ)⁻¹ • η', Submodule.smul_mem _ _ hη', by rw [smul_smul, mul_inv_cancel₀ two_ne_zero,
      one_smul]⟩
  obtain ⟨c, hc, hcu, hcν⟩ := exists_cartanWeight hC hl hodd hd hζ hw hη
  set P : CartanMatrix.posNilradical C.cartan := ⟨p, hp⟩
  set M : CartanMatrix.negNilradical C.cartan := ⟨-m, neg_mem hm'⟩
  have hpT : ∀ μ, translationMap hC hl hodd hd hζ hw hε p
      (AddMonoidAlgebra.single (0, μ, 0) 1) = 0 := fun μ => by
    rw [translationMap_torus hε hz, tangentFunctional_pos_eq_zero hC hl hodd hd hζ hw hp (u := torusVector ℂ w μ) rfl,
      zero_smul]
  have hmT : ∀ μ, translationMap hC hl hodd hd hζ hw hε m
      (AddMonoidAlgebra.single (0, μ, 0) 1) = 0 := fun μ => by
    rw [translationMap_torus hε hz,
      tangentFunctional_neg_eq_zero hC hl hodd hd hζ hw hm' (u := torusVector ℂ w μ) rfl,
      zero_smul]
  obtain ⟨e0, e1⟩ := C.factorHalfAdjoint_sub hC hp M.2 hη
  have hd' : p + (2 : ℂ) • η + m = p - (M : Matrix.ToLieAlgebra ℂ C.cartan) + (2 : ℂ) • η := by
    show p + (2 : ℂ) • η + m = p - -m + (2 : ℂ) • η
    abel
  have hfix : ∀ z, translationMap hC hl hodd hd hζ hw hε (p + (2 : ℂ) • η + m) z =
      translationMap hC hl hodd hd hζ hw hε p z +
        translationMap hC hl hodd hd hζ hw hε ((2 : ℂ) • η) z +
        translationMap hC hl hodd hd hζ hw hε m z := fun z => by
    simp only [map_add, Derivation.add_apply]
  rw [hfix, hd']
  have hφc : φ ∘ₗ LieAlgebra.ad ℂ _ η = c ν • φ :=
    C.linearMap_ext_rootSpace fun γ z hz' => by
      rw [LinearMap.comp_apply, LieAlgebra.ad_apply, hc γ z hz', map_smul, LinearMap.smul_apply]
      rcases eq_or_ne γ ν with rfl | hne
      · rfl
      · rw [hφ γ hne z hz', smul_zero, smul_zero]
  fin_cases s
  · rw [Fin.zero_eta, e0]
    obtain ⟨f, -, hf⟩ := C.exists_coefficientPolynomial hC hn hh0 hdeg hδ φ x
    obtain ⟨g, -, hg⟩ := C.exists_coefficientPolynomial hC hn hh0 hdeg hδ φ ⁅η, x⁆
    have hfp : ∀ u, DerivationPairing.pairing ρp (ρp P f) u =
        φ (UniversalEnvelopingAlgebra.lift ℂ (C.adIncl _) u ⁅p, x⁆) := fun u => by
      rw [← toEnd_ι_apply, ← pairing_apply_mul, hf, map_mul, Module.End.mul_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    rw [coordinateEquiv_zero hC hw hdeg hδ hkdeg hkδ hφ hf, add_lie, map_add, map_add,
      coordinateEquiv_zero hC hw hdeg hδ hkdeg hkδ hφ hfp,
      coordinateEquiv_zero hC hw hdeg hδ hkdeg hkδ hφ hg]
    simp only [Derivation.leibniz, smul_eq_mul, hpT, hmT,
      translationMap_torus hε hz _ (-ν), hcν, mul_zero, add_zero]
    rw [← hρp P f, translationMap_twistedEmbed_eq_zero hε hz hneg
      (fun u hu => tangentFunctional_neg_eq_zero hC hl hodd hd hζ hw hm' hu) f, mul_zero, add_zero]
    have hn' : ∀ y : CartanMatrix.posNilradical C.cartan,
        ⁅η, (y : Matrix.ToLieAlgebra ℂ C.cartan)⁆ ∈ CartanMatrix.posNilradical C.cartan := by
      intro y
      have hy' := C.posNilradical_le_iSup hC y.2
      rw [iSup_subtype'] at hy'
      generalize (y : Matrix.ToLieAlgebra ℂ C.cartan) = z at hy' ⊢
      induction hy' using Submodule.iSup_induction' with
      | mem γ z hz' =>
        rw [hc _ z hz']
        exact (CartanMatrix.posNilradical C.cartan).smul_mem _
          (C.rootSpace_le_posNilradical γ.2 hz')
      | zero => simp
      | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    set θη : CartanMatrix.posNilradical C.cartan →ₗ[ℂ] CartanMatrix.posNilradical C.cartan :=
      { toFun := fun y => ⟨_, hn' y⟩
        map_add' := fun y z => Subtype.ext (lie_add _ _ _)
        map_smul' := fun r y => Subtype.ext (lie_smul _ _ _) }
    set D := pullDerivation (twistedEmbed_injective C w)
      (translationMap hC hl hodd hd hζ hw hε ((2 : ℂ) • η))
      (fun j => translationMap_twistedEmbed_X_mem hε hz hneg _ j)
    have hPD : ∀ g, twistedEmbed C w (D g) =
        translationMap hC hl hodd hd hζ hw hε ((2 : ℂ) • η) (twistedEmbed C w g) :=
      apply_pullDerivation _ _ _
    have key : D f = g - c ν • f := by
      refine apply_eq_sub_of_normalizer (C.adIncl _) D (LieAlgebra.ad ℂ _ η) θη (fun y => ?_)
        (fun y => ?_) hdeg hh0 hδ (fun q => ?_) hf hg fun u => ?_
      · refine Derivation.ext fun q => twistedEmbed_injective C w ?_
        obtain ⟨a1, a2, a3⟩ := C.proj_of_mem_pos hC y.2
        obtain ⟨b1, b2, b3⟩ := C.proj_of_mem_cartan hC hη
        have e : dualBracket hC ((2 : ℂ) • η) (y : Matrix.ToLieAlgebra ℂ C.cartan) =
            (θη y : Matrix.ToLieAlgebra ℂ C.cartan) := by
          simp [θη, dualBracket, CartanDatum.posHalf, CartanDatum.negHalf, a1, a2, a3, b1, b2, b3,
            smul_smul]
        rw [hρp, ← e, Derivation.commutator_apply, map_sub, hPD, hρp, hρp, hPD]
        exact translation_commutator hC hl hodd hd hζ hw hε hε' hP hx hy hΔ _ _ _
      · exact ((LieAlgebra.ad ℂ _).map_lie η (y : Matrix.ToLieAlgebra ℂ C.cartan)).symm
      · rw [← aug_twistedEmbed C w, hPD]
        show aug _ _ _ _ (translation Δ lin_mul hε _ _) = 0
        rw [apply_translation lin_mul Δ hε hε', hcu, neg_eq_zero]
        induction q using MvPolynomial.induction_on' with
        | monomial a r =>
          rw [twistedEmbed_monomial, lin_single]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases ha : (⇑a : Fin w.length → ℕ) = 0
          · simp [linCoordinates, ha]
          · simp [linCoordinates, ha]
        | add q q' hq hq' =>
          simp only [map_add, Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul,
            Finset.sum_add_distrib, hq, hq', add_zero]
      · rw [hφc, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hf, smul_eq_mul]
    rw [← hPD, key, map_sub, map_smul]
    simp only [mul_sub, Algebra.smul_def, map_neg]
    ring
  · rw [Fin.mk_one, e1]
    obtain ⟨f, -, hf⟩ := C.exists_coefficientPolynomial hC hm hh0 hkdeg hkδ φ x
    obtain ⟨g, -, hg⟩ := C.exists_coefficientPolynomial hC hm hh0 hkdeg hkδ φ ⁅-η, x⁆
    have hfm : ∀ u, DerivationPairing.pairing ρm (ρm M f) u =
        φ (UniversalEnvelopingAlgebra.lift ℂ (C.adIncl _) u ⁅(M : Matrix.ToLieAlgebra ℂ C.cartan),
          x⁆) := fun u => by
      rw [← toEnd_ι_apply, ← pairing_apply_mul, hf, map_mul, Module.End.mul_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    rw [coordinateEquiv_one hC hw hdeg hδ hkdeg hkδ hφ hf, sub_eq_add_neg _ η, add_lie, map_add,
      map_add, coordinateEquiv_one hC hw hdeg hδ hkdeg hkδ hφ hfm,
      coordinateEquiv_one hC hw hdeg hδ hkdeg hkδ hφ hg]
    simp only [Derivation.leibniz, smul_eq_mul, hpT, hmT,
      translationMap_torus hε hz _ ν, hcν, mul_zero, add_zero]
    rw [translationMap_posEmbed_eq_zero hε hpos
      (fun u hu => tangentFunctional_pos_eq_zero hC hl hodd hd hζ hw hp hu) f, mul_zero, zero_add,
      show translationMap hC hl hodd hd hζ hw hε m (posEmbed w f) = posEmbed w (ρm M f) by
        rw [hρm, show -(M : Matrix.ToLieAlgebra ℂ C.cartan) = m from neg_neg m]]
    have hn' : ∀ y : CartanMatrix.negNilradical C.cartan,
        ⁅-η, (y : Matrix.ToLieAlgebra ℂ C.cartan)⁆ ∈ CartanMatrix.negNilradical C.cartan := by
      intro y
      have hy' := C.negNilradical_le_iSup hC y.2
      rw [iSup_subtype'] at hy'
      generalize (y : Matrix.ToLieAlgebra ℂ C.cartan) = z at hy' ⊢
      induction hy' using Submodule.iSup_induction' with
      | mem γ z hz' =>
        rw [neg_lie, hc _ z hz']
        exact neg_mem ((CartanMatrix.negNilradical C.cartan).smul_mem _
          (C.rootSpace_le_negNilradical γ.2 hz'))
      | zero => simp
      | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    set θη : CartanMatrix.negNilradical C.cartan →ₗ[ℂ] CartanMatrix.negNilradical C.cartan :=
      { toFun := fun y => ⟨_, hn' y⟩
        map_add' := fun y z => Subtype.ext (lie_add _ _ _)
        map_smul' := fun r y => Subtype.ext (lie_smul _ _ _) }
    set D := pullDerivation (posEmbed_injective w)
      (translationMap hC hl hodd hd hζ hw hε ((2 : ℂ) • η))
      (fun j => translationMap_posEmbed_X_mem hε hpos _ j)
    have hPD : ∀ g, posEmbed w (D g) =
        translationMap hC hl hodd hd hζ hw hε ((2 : ℂ) • η) (posEmbed w g) :=
      apply_pullDerivation _ _ _
    have key : D f = g - (-c ν) • f := by
      refine apply_eq_sub_of_normalizer (C.adIncl _) D (LieAlgebra.ad ℂ _ (-η)) θη (fun y => ?_)
        (fun y => ?_) hkdeg hh0 hkδ (fun q => ?_) hf hg fun u => ?_
      · refine Derivation.ext fun q => posEmbed_injective w ?_
        obtain ⟨a1, a2, a3⟩ := C.proj_of_mem_neg hC y.2
        obtain ⟨b1, b2, b3⟩ := C.proj_of_mem_cartan hC hη
        have e : dualBracket hC ((2 : ℂ) • η) (-(y : Matrix.ToLieAlgebra ℂ C.cartan)) =
            -(θη y : Matrix.ToLieAlgebra ℂ C.cartan) := by
          simp [θη, dualBracket, CartanDatum.posHalf, CartanDatum.negHalf, a1, a2, a3, b1, b2, b3,
            smul_smul]
        rw [hρm, ← e, Derivation.commutator_apply, map_sub, hPD, hρm, hρm, hPD]
        exact translation_commutator hC hl hodd hd hζ hw hε hε' hP hx hy hΔ _ _ _
      · exact ((LieAlgebra.ad ℂ _).map_lie (-η) (y : Matrix.ToLieAlgebra ℂ C.cartan)).symm
      · rw [← aug_posEmbed (I := I) w, hPD]
        show aug _ _ _ _ (translation Δ lin_mul hε _ _) = 0
        rw [apply_translation lin_mul Δ hε hε', hcu, neg_eq_zero]
        induction q using MvPolynomial.induction_on' with
        | monomial a r =>
          rw [posEmbed_monomial, lin_single]
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [linCoordinates]
        | add q q' hq hq' =>
          simp only [map_add, Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul,
            Finset.sum_add_distrib, hq, hq', add_zero]
      · rw [map_neg, LinearMap.comp_neg, hφc, LinearMap.neg_apply, LinearMap.smul_apply,
          map_smul, LinearMap.smul_apply, hf, smul_eq_mul, smul_eq_mul, neg_mul]
    rw [← hPD, key, map_sub, map_smul]
    simp only [mul_sub, Algebra.smul_def, map_neg]
    ring

end Uq

end QuantumGroup
