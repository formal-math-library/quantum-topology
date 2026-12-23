import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.NegativeImage
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.FormPairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.RootVectors

/-!
# The root vectors under bar, the exchange and the reversal, with integral scalars

Bar takes each root vector of a reduced word in the `E j` to a multiple of its reversal, and its
exchange is a multiple of the root vector in the `F j`; the multiples are units of `ℤ[q, q⁻¹]`.

## Main statements

* `Canon.QuantumGroup.exists_laurentUnits_rootVector`
-/

noncomputable section

open Finsupp (single)

namespace Canon

variable {I : Type*} {D : CartanDatum I}

/-- Bar keeps the units of `ℤ[q, q⁻¹]`. -/
lemma map_barQ_mem_laurentUnits {u : (RatFunc ℚ)ˣ} (hu : u ∈ laurentUnits) :
    Units.map (barQ : RatFunc ℚ →* RatFunc ℚ) u ∈ laurentUnits :=
  ⟨NegativeHalf.barQ_mem_integralLaurent hu.1,
    show barQ ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ integralLaurent from
      NegativeHalf.barQ_mem_integralLaurent hu.2⟩

namespace QuantumGroup

open RootDatum.TriangularModel (Pos)
open NegativeHalf (qVar_pow_ne_one)

/-- The scalar of the exchange is a unit of `ℤ[q, q⁻¹]`. -/
lemma exists_laurentUnits_flipChar (i : I) (ν : I →₀ ℤ) :
    ∃ u ∈ laurentUnits, (u : RatFunc ℚ) = flipChar D qVar i ν := by
  classical
  have h : ∀ l, ∃ u ∈ laurentUnits, (u : RatFunc ℚ) = flipScalar D qVar i l := fun l => by
    rw [flipScalar]
    split_ifs
    · exact ⟨_, Subgroup.zpow_mem _ (qVar_pow_mem_laurentUnits _) _, rfl⟩
    · refine ⟨(-(qVar ^ D.d i) ^ (1 : ℤ)) ^ (-D.a i l).toNat, Subgroup.pow_mem _
        (neg_mem_laurentUnits (Subgroup.zpow_mem _ (qVar_pow_mem_laurentUnits _) _)) _, ?_⟩
      rw [Units.val_pow_eq_pow_val, Units.val_neg, qp]
  choose u hu e using h
  refine ⟨ν.prod fun l n => u l ^ n, Subgroup.prod_mem _ fun l _ => Subgroup.zpow_mem _ (hu l) _,
    ?_⟩
  rw [flipChar, Finsupp.prod, Finsupp.prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun l _ => by rw [Units.val_zpow_eq_zpow_val, e]

/-- Bar on the positive half is `barPos` after the map to `f`. -/
lemma bar_posHom (x : Pos D qVar) :
    bar (posHom D qVar x) = posHom D qVar (NegativeHalf.barPos D (Pos.toHalf x)) := by
  induction x using Pos.induction with
  | algebraMap r => simp [NegativeHalf.barPos_apply]
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The exchange of a root vector and its bar are the root vector in the `F j` and its reversal,
up to units of `ℤ[q, q⁻¹]`. -/
theorem exists_laurentUnits_rootVector (hD : D.IsFiniteType) :
    ∀ {w : List I}, D.IsReducedWord w → ∀ r : Fin w.length,
      (∃ u ∈ laurentUnits, rootVectorF D.rootLattice qVar w r =
          (u : RatFunc ℚ) • flipHom D.rootLattice qVar (rootVectorE D.rootLattice qVar w r)) ∧
        ∃ u ∈ laurentUnits, bar (rootVectorE D.rootLattice qVar w r) =
          (u : RatFunc ℚ) • revMap D.rootLattice qVar (rootVectorE D.rootLattice qVar w r) := by
  intro w
  induction w with
  | nil => exact fun _ r => r.elim0
  | cons i w ih =>
    intro hw r
    induction r using Fin.cases with
    | zero =>
      refine ⟨⟨1, one_mem _, (rootVectorF_cons_zero i w).trans ?_⟩, 1, one_mem _, ?_⟩
      · rw [rootVectorE_cons_zero, flipHom_E, Units.val_one, one_smul]
      · rw [rootVectorE_cons_zero, bar_E, revMap_E, Units.val_one, one_smul]
    | succ r =>
      obtain ⟨B⟩ := nonempty_wordBasis qVar_pow_ne_one hD hw.of_cons
      obtain ⟨⟨u, hu, e⟩, u', hu', e'⟩ := ih hw.of_cons r
      obtain ⟨c, hc, ec⟩ := exists_laurentUnits_flipChar (D := D) i (D.wordRoot w r)
      have hT : braidEquiv D qVar_pow_ne_one i (negHom D qVar (B.vec r)) =
          (c : RatFunc ℚ) • flipHom D.rootLattice qVar
            (braidEquiv D qVar_pow_ne_one i (posHom D qVar (B.vec r))) := by
        rw [ec]
        exact braidHom_negHom qVar_pow_ne_one i (B.mem_degree r)
      refine ⟨⟨u * c, mul_mem hu hc, ?_⟩,
        Units.map (barQ : RatFunc ℚ →* RatFunc ℚ) c⁻¹ * u',
        mul_mem (map_barQ_mem_laurentUnits (inv_mem hc)) hu', ?_⟩
      · rw [rootVectorF_cons_succ qVar_pow_ne_one, rootVectorE_cons_succ qVar_pow_ne_one, e,
          map_smul, ← B.posHom_vec, flipHom_posHom, hT, smul_smul, Units.val_mul]
      · have hX : braidEquiv D qVar_pow_ne_one i (posHom D qVar (B.vec r)) =
            ((c⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • flipHom D.rootLattice qVar
              (braidEquiv D qVar_pow_ne_one i (negHom D qVar (B.vec r))) := by
          rw [hT, map_smul, flipHom_flipHom, smul_smul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_smul]
        rw [rootVectorE_cons_succ qVar_pow_ne_one, ← B.posHom_vec]
        conv_lhs => rw [hX, bar_smul, bar_flipHom_braidEquiv, ← flipHom_posHom, flipHom_flipHom,
          B.posHom_vec, e', map_smul, braidEquiv_symm_apply, revMap_revMap, smul_smul,
          ← B.posHom_vec]
        rw [Units.val_mul]
        rfl

end QuantumGroup

end Canon

end
