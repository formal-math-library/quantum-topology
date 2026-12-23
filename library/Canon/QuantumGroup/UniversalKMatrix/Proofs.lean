/-
Proofs of the theorems on universal K-matrices of quantum symmetric pairs.
-/
import Canon.QuantumGroup.UniversalKMatrix.Statements
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Factors
import Canon.Lemmas.QuantumGroup.KMatrix.Existence
import Canon.Lemmas.QuantumGroup.KMatrix.Hexagon
import Canon.Lemmas.QuantumGroup.KMatrix.Reflection
import Canon.Lemmas.QuantumGroup.KMatrix.TypeB
import Canon.Lemmas.QuantumGroup.SymmetricPair.Coideal
import Canon.Lemmas.QuantumGroup.SymmetricPair.TwistingCharacter

/-!
# Proofs: universal K-matrices of quantum symmetric pairs

* `QuantumGroup.OIntRep.exists_universalKMatrix_proved`
* `QuantumGroup.OIntRep.universalKMatrix_reflection_equation_proved`
* `QuantumGroup.OIntRep.exists_typeB_braidGroup_action_proved`
-/

universe u

open scoped TensorProduct

open FurtherTheorems.QuasiKMatrix

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [CharZero k] (s : kˣ) [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- The universal R-matrix exists and is unique. -/
theorem existsUnique_isUniversalRMatrix :
    ∃! R : completionTwo C (s ^ C.index), IsUniversalRMatrix R :=
  ⟨_, isUniversalRMatrix_universalRMatrix C s, fun _ h => h.eq_universalRMatrix⟩

/-- **Existence of the universal K-matrix** of a quantum symmetric pair coideal subalgebra.

Route: as Balagović–Kolb, `K = Υ ξ T_(w_X)⁻¹ T_(w₀)⁻¹`
(`OIntRep.exists_isUniversalKMatrix`), with the function `ξ` of
`FurtherTheorems.QuasiKMatrix.exists_scalar`.  The results they cite: Lusztig's commutativity
isomorphisms are `OIntRep.exists_isBasicRMatrix_quasiFamily` and `OIntRep.IsBasicRMatrix.eq`, his
hexagons (`OIntRep.IsBasicRMatrix.hexagonIdentities`) needed only for the R-matrix being
universal; his operators on modules carry the action of `u` to that of `T_w u`
(`OIntRep.wordOp_mul`), and his formulas for the values of `T_(w₀)` and for `T_i` on tensor products
are `Uq.braidWord_longest_E`, `Uq.braidWord_longest_F`, `OIntRep.wordOp_tensor_tmul`,
`OIntRep.IsBasicRMatrix.mul_wordOp_tensor`; Kolb's coideal property is
`Uq.isRightCoideal_of_isAdmissiblePair`; the symmetry `ν_i = 1` of the root vectors, for finite
type a result of their earlier paper, is `Uq.sigma_derRU_braidImageE`; that `τ₀` preserves `X` is
`CartanDatum.IsFormAdmissiblePair.oppositionInvolution_mem_iff`, not an inspection of the Satake
diagrams; that `U` embeds in `𝒰` is `OIntRep.ofUq_injective`.  Departures: the bar involutions of
`U` and of `B` are not used, so the parameters need only be admissible: the quasi-K-matrix is
that of the parameters moved by `φ`, from the recursion of its skew derivations
(`Uq.exists_isQuasiKFamily`, `OIntRep.exists_quasiK`), the intertwining property is checked on
the generators (`OIntRep.kMatrix_mul_ofUq`), and the coproduct of `K` is compared on a highest
weight vector and spread by the coideal (`OIntRep.kMatrix_comul_eq`), without the coproduct of
the quasi-K-matrix or the factorisation of the quasi-R-matrix. -/
theorem exists_universalKMatrix_proved [IsAlgClosed k] (hs : Transcendental ℚ (s : k)) (X : Set I)
    (τ : Equiv.Perm I) (hd : ∀ i, C.d (τ i) = C.d i) (hadm : C.IsAdmissiblePair X τ)
    (c t : {i // i ∉ X} → k) (hct : C.IsAdmissibleParameters X τ c t) :
    (∃ σ : I → k, C.IsTwistingCharacter X τ σ) ∧ ∀ σ : {σ : I → k // C.IsTwistingCharacter X τ σ},
    Function.Injective (ofUq C (s ^ C.index)) ∧
      (∃! R : completionTwo C (s ^ C.index), IsUniversalRMatrix R) ∧
      IsUniversalRMatrix (universalRMatrix C s) ∧
      (∃! τ₀, C.IsOppositionInvolution τ₀) ∧
      ∀ τ₀, C.IsOppositionInvolution τ₀ →
        ∃ (hφ : C.IsDiagramAutomorphism (τ₀.trans τ))
          (hd' : ∀ i, C.d ((τ₀.trans τ) i) = C.d i),
          Function.Involutive (τ₀.trans τ) ∧
            ∃ K, IsUniversalKMatrix (Uq.diagramEquiv k (s ^ C.index) (τ₀.trans τ) hφ hd')
              (Uq.symmetricPairSubalgebra k (s ^ C.index) C X τ σ
                (fun i => -(σ.1 (τ i))⁻¹ * c i) t) K := by
  have hC : C.IsFiniteType := Fact.out
  have hF : C.IsFormAdmissiblePair X τ := ⟨hadm, hd⟩
  have hw := C.isLongestWordIn_longestWordOf hadm.exists_isLongestWordIn
  obtain ⟨e, he'⟩ := exists_ringHom_map_X_zpow hs (C.index_ne_zero hC)
  refine ⟨hadm.exists_isTwistingCharacter, fun σ => ⟨ofUq_injective two_ne_zero hC,
    existsUnique_isUniversalRMatrix C s,
    isUniversalRMatrix_universalRMatrix C s, CartanDatum.existsUnique_isOppositionInvolution hC,
    fun τ₀ hτ₀ => ?_⟩⟩
  have hφ := hF.isFormAutomorphism_trans hτ₀
  refine ⟨hφ.toIsDiagramAutomorphism, hφ.d_apply, hF.involutive_trans hτ₀, ?_⟩
  rw [Uq.symmetricPairSubalgebra_neg_inv_mul]
  exact exists_isUniversalKMatrix hC he' hF hw hct hτ₀ hφ

/-- **The twisted reflection equation** for a universal K-matrix of a quantum symmetric pair.

Route: as Balagović–Kolb, the naturality of `K` for the braiding, which is a homomorphism
(`OIntRep.IsBasicRMatrix.isRepHom_braiding`), and the coproduct formula give the equation
(`OIntRep.IsUniversalKMatrix.reflection_equation`).  The source also uses that the diagram
automorphism keeps the braiding; this is not needed here, since `K` is natural for the braiding
without a twist.  The universal R-matrix is from `OIntRep.exists_isBasicRMatrix_quasiFamily`, with
uniqueness, invertibility and Lusztig's hexagons from `OIntRep.IsBasicRMatrix.eq`,
`OIntRep.IsBasicRMatrix.isUnit` and `OIntRep.IsBasicRMatrix.hexagonIdentities`; the coideal property
of Kolb is `Uq.isRightCoideal_of_isAdmissiblePair`; the finite extension adjoins a square root of
`s` and roots of the `-c_i` (`OIntRep.exists_finiteExtension_roots`), and over it `K` exists by
`OIntRep.exists_isUniversalKMatrix_of_roots`.  The two results that the source puts together for
this are `OIntRep.kMatrix_mul_ofUq`, that `K` intertwines the action of `B` with its twist, and
`OIntRep.kMatrix_comul_eq`, the coproduct of `K`; the departures in their proofs are named at
`OIntRep.exists_universalKMatrix_proved`. -/
theorem universalKMatrix_reflection_equation_proved (hs : Transcendental ℚ (s : k)) (X : Set I)
    (τ : Equiv.Perm I) (hd : ∀ i, C.d (τ i) = C.d i) (hadm : C.IsAdmissiblePair X τ)
    (c t : {i // i ∉ X} → k) (hct : C.IsAdmissibleParameters X τ c t) :
    (∃ σ : I → k, C.IsTwistingCharacter X τ σ) ∧ ∀ σ : {σ : I → k // C.IsTwistingCharacter X τ σ},
      let B := Uq.symmetricPairSubalgebra k (s ^ C.index) C X τ σ
        (fun i => -(σ.1 (τ i))⁻¹ * c i) t
      @Bialgebra.IsRightCoideal k _ _ _
          (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B ∧
        Function.Injective (ofUq C (s ^ C.index)) ∧
        (∃! R : completionTwo C (s ^ C.index), IsUniversalRMatrix R) ∧
        IsUniversalRMatrix (universalRMatrix C s) ∧
        (∃! τ₀, C.IsOppositionInvolution τ₀) ∧
        ∃ R : completionTwo C (s ^ C.index), R.1 = flipTwo (universalRMatrix C s).1 ∧ IsUnit R ∧
          (∀ u, R.1 * (comul C _ (ofUq C _ u)).1 = flipTwo (comul C _ (ofUq C _ u)).1 * R.1) ∧
          (∀ M N, (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ R.1 M N = braiding M N) ∧
          ∀ τ₀, C.IsOppositionInvolution τ₀ →
            ∃ (hφ : C.IsDiagramAutomorphism (τ₀.trans τ))
              (hd' : ∀ i, C.d ((τ₀.trans τ) i) = C.d i),
              let φ := Uq.diagramEquiv k (s ^ C.index) (τ₀.trans τ) hφ hd'
              (∀ K, IsUniversalKMatrix φ B K → ∀ M N : OIntRep C (s ^ C.index),
                R.1 M N * (K.1 M).rTensor N.V * flipTwo (twistTwo φ R.1) M N *
                    (K.1 N).lTensor M.V =
                  (K.1 N).lTensor M.V * twistTwo φ R.1 M N * (K.1 M).rTensor N.V *
                    flipTwo R.1 M N) ∧
              ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), FiniteDimensional k L ∧
                ∃ (_ : CharZero L)
                  (_ : Fact (∀ n : ℕ, n ≠ 0 →
                    (Units.map (algebraMap k L : k →* L) s ^ C.index) ^ n ≠ 1)),
                  ∀ σ' : {σ' : I → L // C.IsTwistingCharacter X τ σ'}, ∃ K, IsUniversalKMatrix
                    (Uq.diagramEquiv L (Units.map (algebraMap k L : k →* L) s ^ C.index)
                      (τ₀.trans τ) hφ hd')
                    (Uq.symmetricPairSubalgebra L
                      (Units.map (algebraMap k L : k →* L) s ^ C.index) C X τ σ'
                      (fun i => -(σ'.1 (τ i))⁻¹ * algebraMap k L (c i))
                      (algebraMap k L ∘ t)) K := by
  have hC : C.IsFiniteType := Fact.out
  have hF : C.IsFormAdmissiblePair X τ := ⟨hadm, hd⟩
  have hw := C.isLongestWordIn_longestWordOf hadm.exists_isLongestWordIn
  obtain ⟨e, he'⟩ := exists_ringHom_map_X_zpow hs (C.index_ne_zero hC)
  have hR := (isKasselRMatrix_kasselRMatrix C s).isBasicRMatrix
  refine ⟨hadm.exists_isTwistingCharacter, fun σ => ⟨
    by rw [Uq.symmetricPairSubalgebra_neg_inv_mul]
       exact Uq.isRightCoideal_of_isAdmissiblePair he' hC hadm hw,
    ofUq_injective two_ne_zero hC, existsUnique_isUniversalRMatrix C s,
    isUniversalRMatrix_universalRMatrix C s, CartanDatum.existsUnique_isOppositionInvolution hC,
    kasselRMatrix C s, flipTwo_universalRMatrix.symm, hR.isUnit, fun u => ?_,
    fun M N => (braiding_eq_exchange M N).symm, fun τ₀ hτ₀ => ?_⟩⟩
  · exact funext fun M => funext fun N => (hR.2 M N u).trans
      (congrArg (· * (kasselRMatrix C s).1 M N) (flipTwo_comul_ofUq u M N).symm)
  have hφ := hF.isFormAutomorphism_trans hτ₀
  refine ⟨hφ.toIsDiagramAutomorphism, hφ.d_apply,
    fun K hK M N => hK.reflection_equation M N, ?_⟩
  obtain ⟨L, hL, hkL, hfd, hsq, hroot⟩ :=
    exists_finiteExtension_roots (s : k) (fun i => -c i)
      (Int.natAbs_ne_zero.2 (C.index_ne_zero hC))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set sL := Units.map (algebraMap k L : k →* L) s
  have hL' : Fact (∀ n : ℕ, n ≠ 0 → (sL ^ C.index) ^ n ≠ 1) := ⟨fun n hn h => by
    refine (Fact.out : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) n hn (Units.ext ?_)
    refine (algebraMap k L).injective ?_
    simpa [sL] using congrArg Units.val h⟩
  refine ⟨L, hL, hkL, hfd, this, hL', fun σ' => ?_⟩
  rw [Uq.symmetricPairSubalgebra_neg_inv_mul]
  refine exists_isUniversalKMatrix_of_roots hC (σ := (algebraMap k L).comp e) ?_ hF hw
    (isAdmissibleParameters_map (algebraMap k L) hct) hτ₀ hφ hsq fun i => ?_
  · simp [he']
  · obtain ⟨r, hr⟩ := hroot i
    exact ⟨r, by rw [hr, map_neg]⟩

/-- **Braid group actions of type B** on tensor powers commuting with the coideal subalgebra.

Route: as Balagović–Kolb, a universal K-matrix gives a cylinder braiding, whose relations are
checked on the generators (`OIntRep.IsUniversalKMatrix.exists_typeB_hom`) from Lusztig's
hexagons (`OIntRep.IsBasicRMatrix.hexagonIdentities`) and Kolb's coideal property
(`Uq.isRightCoideal_of_isAdmissiblePair`); the quasi-K-matrix is the sum of the solution of its
recursion (`FurtherTheorems.QuasiKMatrix.existsUnique_isQuasiKMatrix`), and the product with any `ξ` is
a universal K-matrix (`FurtherTheorems.QuasiKMatrix.isUniversalKMatrix_of_factors`), with the
departures named at `OIntRep.exists_universalKMatrix_proved`. -/
theorem exists_typeB_braidGroup_action_proved [IsAlgClosed k] (hs : Transcendental ℚ (s : k))
    (X : Set I) (τ : Equiv.Perm I) (hadm : C.IsAdmissiblePair X τ)
    (c t : {i // i ∉ X} → k) (hct : C.IsAdmissibleParameters X τ c t) (τ₀ : Equiv.Perm I)
    (hτ₀ : C.IsOppositionInvolution τ₀) (hττ₀ : τ₀.trans τ = 1) :
    (∀ i, (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)).comul (Uq.E k _ _ i) =
          Uq.E k _ _ i ⊗ₜ 1 + Uq.K k _ _ (.single i 1) ⊗ₜ Uq.E k _ _ i ∧
        (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)).comul (Uq.F k _ _ i) =
          Uq.F k _ _ i ⊗ₜ Uq.K k _ _ (-.single i 1) + 1 ⊗ₜ Uq.F k _ _ i) ∧
    (∀ (M N : OIntRep C (s ^ C.index)) u, (M.tensor N).ρ u =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (TensorProduct.map M.ρ.toLinearMap N.ρ.toLinearMap
          ((Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)).comul u))) ∧
    (∃ σ : I → k, C.IsTwistingCharacter X τ σ) ∧ ∀ σ : {σ : I → k // C.IsTwistingCharacter X τ σ},
      let c' : {i // i ∉ X} → k := fun i => -(σ.1 (τ i))⁻¹ * c i
      let B := Uq.symmetricPairSubalgebra k (s ^ C.index) C X τ σ c' t
      @Bialgebra.IsRightCoideal k _ _ _
          (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B ∧
        (∃! R : completionTwo C (s ^ C.index), IsUniversalRMatrix R) ∧
        IsUniversalRMatrix (universalRMatrix C s) ∧
        (∃! 𝔛 : completion C (s ^ C.index), IsQuasiKMatrix X τ σ c' t 𝔛) ∧
        (∃ ξ : completion C (s ^ C.index), IsWeightScalar X τ σ c' ξ) ∧
        (∀ (𝔛 ξ : completion C (s ^ C.index)) (w w₀ : List I), IsQuasiKMatrix X τ σ c' t 𝔛 →
          IsWeightScalar X τ σ c' ξ → C.IsLongestWordIn X w → C.IsLongestWord w₀ →
            IsUniversalKMatrix (BialgEquiv.refl k _) B
              (𝔛 * ξ * ((lusztigElement C _ w)⁻¹).val * ((lusztigElement C _ w₀)⁻¹).val)) ∧
        (∃ K, IsUniversalKMatrix (BialgEquiv.refl k _) B K) ∧
        ∀ K, IsUniversalKMatrix (BialgEquiv.refl k _) B K →
          ∀ (M : OIntRep C (s ^ C.index)) (n : ℕ), 1 ≤ n →
            ∃ f : (CoxeterMatrix.B n).BraidGroup →* (Module.End k (M.tensorPower n).V)ˣ,
              (∀ i : Fin n, (f ((CoxeterMatrix.B n).braidGenerator i.rev) :
                  Module.End k (M.tensorPower n).V) = cylinderGenerator K M n i) ∧
              ∀ g, ∀ b ∈ B, (f g : Module.End k (M.tensorPower n).V) * (M.tensorPower n).ρ b =
                (M.tensorPower n).ρ b * (f g : Module.End k (M.tensorPower n).V) := by
  have hC : C.IsFiniteType := Fact.out
  have hd : ∀ i, C.d (τ i) = C.d i := fun i => by
    obtain ⟨j, rfl⟩ := τ₀.surjective i
    rw [show τ (τ₀ j) = j from DFunLike.congr_fun hττ₀ j]
    exact (hτ₀.isFormAutomorphism.d_apply j).symm
  have hF : C.IsFormAdmissiblePair X τ := ⟨hadm, hd⟩
  have hw := C.isLongestWordIn_longestWordOf hadm.exists_isLongestWordIn
  obtain ⟨e, he'⟩ := exists_ringHom_map_X_zpow hs (C.index_ne_zero hC)
  have hB := Uq.isRightCoideal_of_isAdmissiblePair (c := c) (s := t) he' hC hF.toIsAdmissiblePair hw
  have hφ := hF.isFormAutomorphism_trans hτ₀
  have he : hφ.equiv k (s ^ C.index) = BialgEquiv.refl k _ := by
    refine BialgEquiv.ext fun u => ?_
    change Uq.diagramHom k (s ^ C.index) _ hφ.toIsDiagramAutomorphism hφ.d_apply u =
      AlgHom.id k _ u
    refine DFunLike.congr_fun (Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_) u <;>
      simp [hττ₀]
  refine ⟨fun i => ⟨Uq.comulOp_E i, Uq.comulOp_F i⟩, fun _ _ _ => rfl,
    hadm.exists_isTwistingCharacter, fun σ => ?_⟩
  intro c' B
  have hB' : B = Uq.wordSubalgebra k (s ^ C.index) C X τ (C.longestWordOf X) c t :=
    Uq.symmetricPairSubalgebra_neg_inv_mul σ c t
  have hc : (fun i : {i // i ∉ X} => -σ.1 (τ i) * c' i) = c := funext fun i => by
    simp only [c', neg_mul, mul_neg, neg_neg, mul_inv_cancel_left₀ (σ.2.2.1 _)]
  have hct' : C.IsAdmissibleParameters X τ (fun i => -σ.1 (τ i) * c' i) t := hc.symm ▸ hct
  have hi : ∀ (i : {i // i ∉ X}) (h : (τ₀.trans τ) i ∉ X), i = ⟨_, h⟩ := fun i h =>
    Subtype.ext (DFunLike.congr_fun hττ₀ (i : I)).symm
  refine ⟨hB' ▸ hB, existsUnique_isUniversalRMatrix C s, isUniversalRMatrix_universalRMatrix C s,
    existsUnique_isQuasiKMatrix he' hd hct', exists_isWeightScalar hd fun i => ?_,
    fun 𝔛 ξ w w₀ h𝔛 hξ hw hw₀ => ?_, ?_, fun K hK M n _ => ?_⟩
  · exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (σ.2.2.1 _))) (hct.1 i)
  · exact he ▸ isUniversalKMatrix_of_factors he' hd hct' hτ₀ hφ
      (fun i h => congrArg (fun j : {i // i ∉ X} => -σ.1 (τ j) * c' j) (hi i h))
      (fun i h => congrArg t (hi i h)) h𝔛 hξ hw hw₀
  · exact hB' ▸ he ▸ exists_isUniversalKMatrix hC he' hF hw hct hτ₀ hφ
  · obtain ⟨f, hf⟩ := IsUniversalKMatrix.exists_typeB_hom (hB' ▸ hK) hB M n
    exact ⟨f, hB' ▸ hf⟩

end QuantumGroup.OIntRep
