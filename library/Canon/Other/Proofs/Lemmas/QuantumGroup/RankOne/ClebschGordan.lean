import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Simple
import Canon.Other.Proofs.Lemmas.QuantumGroup.TrivialTilting
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The Clebsch–Gordan rule below the first vanishing quantum integer

When `[1], …, [j + 2]` are non-zero the tensor product of the Weyl modules of weights `1` and
`j + 1` is the direct sum of those of weights `j` and `j + 2`.

## Main results

* `Canon.LusztigSpecialisation.rankOneWeylZeroIso`
* `Canon.LusztigSpecialisation.exists_clebschGordan`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)
open lusztigForm (dividedE dividedF)

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

variable (ζ) in
/-- The Weyl module of weight zero is the trivial module. -/
def rankOneWeylZeroIso : rankOneWeyl ζ 0 ≅ 𝟙_ (FinDimModule k (RankOneAlgebra ζ)) :=
  let e := equivWeylZero (D := typeA 1) (ζ := ζ)
    (V := (𝟙_ (FinDimModule k (RankOneAlgebra ζ)) :
      FinDimModule k (RankOneAlgebra ζ)))
    (LinearEquiv.refl k k) unit_smul
  { hom := ofModuleMap (X := rankOneWeyl ζ 0) e.symm.toLinearMap
    inv := ofModuleMap (Y := rankOneWeyl ζ 0) e.toLinearMap
    hom_inv_id := moduleMap_injective (LinearMap.ext fun x => e.apply_symm_apply x)
    inv_hom_id := moduleMap_injective (LinearMap.ext fun x => e.symm_apply_apply x) }

variable (ζ) in
/-- The lower vector of the Weyl module of weight one. -/
abbrev rankOneBottom : rankOneWeyl ζ 1 :=
  ofForm (typeA 1) ζ (dividedF (typeA 1) 0 1) • rankOneTop ζ 1

lemma rankOneBottom_mem :
    rankOneBottom ζ ∈ weightSpace (typeA 1) ζ (rankOneWeyl ζ 1) fun _ => (-1 : ℤ) := by
  convert dividedF_smul_mem_weightSpace (0 : Fin 1) (rankOneTop_mem (ζ := ζ) 1) 1 using 2
  norm_num

lemma dividedE_one_smul_rankOneBottom :
    ofForm (typeA 1) ζ (dividedE (typeA 1) 0 1) • rankOneBottom ζ = rankOneTop ζ 1 := by
  rw [dividedE_smul_dividedF_smul_rankOneTop, if_pos le_rfl, Nat.sub_self,
    lusztigForm.dividedF_zero, map_one, one_smul,
    show ((1 : ℕ) : ℤ) + (1 : ℕ) - (1 : ℕ) = ((1 : ℕ) : ℤ) by ring, qChoose_natCast, qBinom_one,
    qNat_one, one_smul]

lemma dividedE_smul_rankOneBottom {r : ℕ} (hr : 1 < r) :
    ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r) • rankOneBottom ζ = 0 := by
  rw [dividedE_smul_dividedF_smul_rankOneTop, if_neg (by omega)]

/-- A divided power of `E` on a tensor of vectors of which the left one is killed by all of
them. -/
lemma tensorAction_dividedE_top {Y : FinDimModule k (RankOneAlgebra ζ)} (r : ℕ)
    (y : Y) :
    FinDimModule.tensorAction (rankOneWeyl ζ 1) Y
        (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r)) (rankOneTop ζ 1 ⊗ₜ[k] y) =
      rankOneTop ζ 1 ⊗ₜ[k] (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r) • y) := by
  rw [tensorAction_dividedE, Finset.sum_eq_single 0 (fun l _ hl => ?_) (by simp),
    lusztigForm.dividedE_zero, map_one, map_one, Module.End.one_apply, Finsupp.single_eq_zero.2
      Nat.cast_zero, lusztigForm.K_zero, one_mul, Nat.sub_zero, FinDimModule.smul_def,
    Nat.cast_zero, zero_mul, neg_zero, zpow_zero, Units.val_one, one_smul]
  rw [← FinDimModule.smul_def, dividedE_smul_rankOneTop 1 hl, TensorProduct.zero_tmul, smul_zero]

/-- A divided power of `E` on a tensor with the lower vector of weight one and a highest weight
vector on the right. -/
lemma tensorAction_dividedE_bottom {j : ℕ} (r : ℕ) :
    FinDimModule.tensorAction (rankOneWeyl ζ 1) (rankOneWeyl ζ j)
        (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r)) (rankOneBottom ζ ⊗ₜ[k] rankOneTop ζ j) =
      if r = 0 then rankOneBottom ζ ⊗ₜ[k] rankOneTop ζ j
      else if r = 1 then ((ζ ^ (j : ℤ) : kˣ) : k) • (rankOneTop ζ 1 ⊗ₜ[k] rankOneTop ζ j)
      else 0 := by
  rw [tensorAction_dividedE, Finset.sum_eq_single r (fun l hl hne => ?_) (by simp)]
  · rw [Nat.sub_self, lusztigForm.dividedE_zero, mul_one, ← FinDimModule.smul_def,
      ← FinDimModule.smul_def, K_single_smul_of_mem (rankOneTop_mem j), sub_self,
      mul_zero, neg_zero, zpow_zero, Units.val_one, one_smul]
    rcases r with _ | _ | r
    · simp
    · rw [dividedE_one_smul_rankOneBottom, TensorProduct.tmul_smul]
      simp [CartanDatum.typeA]
    · rw [dividedE_smul_rankOneBottom (by omega), TensorProduct.zero_tmul, if_neg (by omega),
        if_neg (by omega)]
  · rw [map_mul, map_mul, Module.End.mul_apply, ← FinDimModule.smul_def (rankOneWeyl ζ j)
      (ofForm (typeA 1) ζ (dividedE (typeA 1) 0 (r - l))),
      dividedE_smul_rankOneTop j (by have := Finset.mem_range.1 hl; omega), map_zero,
      TensorProduct.tmul_zero, smul_zero]

/-- Below the first vanishing quantum integer the product with the module of weight one is the sum
of the two neighbours. -/
theorem exists_clebschGordan {j : ℕ} (hj : ∀ m < j + 2, qNat ζ (m + 1) ≠ 0) :
    ∃ (i₀ : rankOneWeyl ζ j ⟶ rankOneWeyl ζ 1 ⊗ rankOneWeyl ζ (j + 1))
      (p₀ : rankOneWeyl ζ 1 ⊗ rankOneWeyl ζ (j + 1) ⟶ rankOneWeyl ζ j)
      (i₂ : rankOneWeyl ζ (j + 2) ⟶ rankOneWeyl ζ 1 ⊗ rankOneWeyl ζ (j + 1))
      (p₂ : rankOneWeyl ζ 1 ⊗ rankOneWeyl ζ (j + 1) ⟶ rankOneWeyl ζ (j + 2)),
      i₀ ≫ p₀ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ p₀ ≫ i₀ + p₂ ≫ i₂ = 𝟙 _ := by
  classical
  let X : FinDimModule k (RankOneAlgebra ζ) := rankOneWeyl ζ 1
  let Y : FinDimModule k (RankOneAlgebra ζ) := rankOneWeyl ζ (j + 1)
  let T : FinDimModule k (RankOneAlgebra ζ) := X ⊗ Y
  let a : T := (rankOneTop ζ 1 ⊗ₜ[k] rankOneTop ζ (j + 1) : X ⊗[k] Y)
  let c : k := qNat ζ (j + 1)
  have hc : c ≠ 0 := hj j (by omega)
  let y : Y := ofForm (typeA 1) ζ (dividedF (typeA 1) 0 1) • rankOneTop ζ (j + 1)
  let u : T := (c • (rankOneBottom ζ ⊗ₜ[k] rankOneTop ζ (j + 1)) -
    ((ζ ^ ((j + 1 : ℕ) : ℤ) : kˣ) : k) • (rankOneTop ζ 1 ⊗ₜ[k] y) : X ⊗[k] Y)
  -- the two highest weight vectors
  have hbasis := ((rankOneBasis ζ 1).tensorProduct (rankOneBasis ζ (j + 1))).linearIndependent
  have ha0 : a ≠ 0 := by
    have := hbasis.ne_zero (0, 0)
    simpa [a, rankOneBasis_apply] using this
  have hu0 : u ≠ 0 := fun h => by
    have hpair := hbasis.comp ![(1, 0), (0, 1)] (by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all [Prod.ext_iff])
    have := Fintype.linearIndependent_iff.1 hpair ![c, -((ζ ^ ((j + 1 : ℕ) : ℤ) : kˣ) : k)] (by
      rw [Fin.sum_univ_two]
      simp only [Function.comp_apply, Basis.tensorProduct_apply, rankOneBasis_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, ← sub_eq_add_neg]
      refine Eq.trans ?_ h
      simp [u, y]) 0
    exact hc this
  have haw : a ∈ weightSpace (typeA 1) ζ T fun l => (((fun _ => j + 2) l : ℕ) : ℤ) := by
    convert tmul_mem_weightSpace (rankOneTop_mem (ζ := ζ) 1) (rankOneTop_mem (j + 1)) using 2
    funext l
    simp only [Pi.add_apply]
    push_cast
    ring
  have hum : u ∈ weightSpace (typeA 1) ζ T fun l => (((fun _ => j) l : ℕ) : ℤ) := by
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · convert tmul_mem_weightSpace (rankOneBottom_mem (ζ := ζ)) (rankOneTop_mem (j + 1)) using 2
      funext l
      simp only [Pi.add_apply]
      push_cast
      ring
    · convert tmul_mem_weightSpace (rankOneTop_mem (ζ := ζ) 1)
        (dividedF_smul_mem_weightSpace (0 : Fin 1) (rankOneTop_mem (ζ := ζ) (j + 1)) 1) using 2
      funext l
      simp only [Pi.add_apply]
      push_cast
      ring
  have haE : ∀ r, r ≠ 0 → ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r) • a = 0 := fun r hr => by
    show FinDimModule.tensorAction X Y _ (rankOneTop ζ 1 ⊗ₜ[k] rankOneTop ζ (j + 1)) = 0
    rw [tensorAction_dividedE_top, dividedE_smul_rankOneTop _ hr, TensorProduct.tmul_zero]
  have huE : ∀ r, r ≠ 0 → ofForm (typeA 1) ζ (dividedE (typeA 1) 0 r) • u = 0 :=
    fun r hr => by
      show FinDimModule.tensorAction X Y _ u = 0
      simp only [u, X, Y, map_sub, map_smul, tensorAction_dividedE_top,
        tensorAction_dividedE_bottom, y,
        dividedE_smul_dividedF_smul_rankOneTop, if_neg hr]
      rcases eq_or_ne r 1 with rfl | hr1
      · rw [if_pos rfl, if_pos le_rfl, Nat.sub_self, lusztigForm.dividedF_zero, map_one, one_smul,
          show ((j + 1 : ℕ) : ℤ) + (1 : ℕ) - (1 : ℕ) = ((j + 1 : ℕ) : ℤ) by ring, qChoose_natCast,
          qBinom_one, TensorProduct.tmul_smul, smul_smul, smul_smul]
        simp [c, mul_comm]
      · rw [if_neg hr1, if_neg (by omega), TensorProduct.tmul_zero, smul_zero, smul_zero, sub_zero]
  let f₂ : rankOneWeyl ζ (j + 2) →ₗ[RankOneAlgebra ζ] T :=
    weylDesc (D := typeA 1) (ζ := ζ) (i := (0 : Fin 1)) (n := fun _ => j + 2) haw haE
  let f₀ : rankOneWeyl ζ j →ₗ[RankOneAlgebra ζ] T :=
    weylDesc (D := typeA 1) (ζ := ζ) (i := (0 : Fin 1)) (n := fun _ => j) hum huE
  have h₂ : f₂ (rankOneTop ζ (j + 2)) = a := weylDesc_weylVector haw haE
  have h₀ : f₀ (rankOneTop ζ j) = u := weylDesc_weylVector hum huE
  have hi₂ : Function.Injective f₂ :=
    injective_of_apply_rankOneTop_ne_zero hj f₂ (h₂ ▸ ha0)
  have hi₀ : Function.Injective f₀ :=
    injective_of_apply_rankOneTop_ne_zero (fun m hm => hj m (by omega)) f₀ (h₀ ▸ hu0)
  -- the two images meet in zero
  have hdis : ∀ x z, f₀ x = f₂ z → x = 0 := fun x z h => by
    by_contra hx
    let P : Submodule (RankOneAlgebra ζ) (rankOneWeyl ζ j) := (LinearMap.range f₂).comap f₀
    obtain ⟨w, hw⟩ : rankOneTop ζ j ∈ P :=
      rankOneTop_mem_of_ne_bot (fun m hm => hj m (by omega)) fun hP => hx <| by
        have : x ∈ P := ⟨z, h.symm⟩
        rwa [hP, Submodule.mem_bot] at this
    rw [h₀] at hw
    have hw0 : ofForm (typeA 1) ζ (dividedE (typeA 1) 0 1) • w = 0 :=
      hi₂ (by rw [map_smul, hw, huE 1 one_ne_zero, map_zero])
    obtain ⟨d, rfl⟩ := exists_eq_smul_rankOneTop_of_dividedE_one hj hw0
    rw [f₂.map_smul_of_tower, h₂] at hw
    have hu2 : u ∈ weightSpace (typeA 1) ζ T fun l => (((fun _ => j + 2) l : ℕ) : ℤ) :=
      hw ▸ Submodule.smul_mem _ d haw
    refine hu0 (Submodule.disjoint_def.1 ((iSupIndep_weightSpace (D := typeA 1) (ζ := ζ)
      (V := T)).pairwiseDisjoint fun e => ?_) _ hum hu2)
    have := congrFun e 0
    simp at this
  let F : (rankOneWeyl ζ j × rankOneWeyl ζ (j + 2)) →ₗ[RankOneAlgebra ζ] T := f₀.coprod f₂
  have hF : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).2 fun ⟨x, z⟩ h => ?_
    have hx : x = 0 := hdis x (-z) (by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left h)
    subst hx
    have hz : f₂ z = 0 := by simpa [F] using h
    rw [(injective_iff_map_eq_zero f₂).1 hi₂ z hz]
    rfl
  have hFbij : Function.Bijective F := by
    refine ⟨hF, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := F.restrictScalars k) ?_).1 hF⟩
    rw [Module.finrank_prod]
    show _ = finrank k (X ⊗[k] Y)
    rw [finrank_tensorProduct]
    simp only [X, Y, finrank_weylObject]
    ring
  let e := LinearEquiv.ofBijective F hFbij
  refine ⟨ofModuleMap f₀, ofModuleMap (LinearMap.fst (RankOneAlgebra ζ) _ _ ∘ₗ e.symm.toLinearMap),
    ofModuleMap f₂, ofModuleMap (LinearMap.snd (RankOneAlgebra ζ) _ _ ∘ₗ e.symm.toLinearMap),
    moduleMap_injective (LinearMap.ext fun x => ?_),
    moduleMap_injective (LinearMap.ext fun x => ?_),
    moduleMap_injective (LinearMap.ext fun t => ?_)⟩
  · show (e.symm (f₀ x)).1 = x
    rw [show f₀ x = e (x, 0) by simp [e, F], e.symm_apply_apply]
  · show (e.symm (f₂ x)).2 = x
    rw [show f₂ x = e (0, x) by simp [e, F], e.symm_apply_apply]
  · show f₀ (e.symm t).1 + f₂ (e.symm t).2 = t
    exact (show f₀ (e.symm t).1 + f₂ (e.symm t).2 = F (e.symm t) by simp [F]).trans
      (e.apply_symm_apply t)

end Canon.LusztigSpecialisation

end
