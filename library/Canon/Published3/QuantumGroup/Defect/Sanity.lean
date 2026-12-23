/-
Tests of Drinfeld's coproducts into sets of legs and of the defects.
-/
import Canon.Lemmas.Links3.QuantumGroup.IteratedComulValues
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Published3.QuantumGroup.Defect

/-!
# The coproducts `Δ_T` and the defects `δ_S` of `U_h(𝔤)`, tested

* The values of `Δ_T` at the generators.  It is the iterated coproduct into all places, followed by
  the counit in the places outside `T`.
* `Δ_S` is the sum of the defects at the subsets of `S`, and the defect at the set of all places is
  `(id - ε)^{⊗ n} ∘ Δ^(n)`, the official `Export.uhDefect`.
* The defect of a product, and the values of the defects at `1` and at the generators.
-/

noncomputable section

namespace Published3.DefectSanity

open PowerSeries QuantumGroup DrinfeldJimbo Export Export.DrinfeldLattice

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧} {n : ℕ}

/-! ### The coproducts into sets of places -/

/-- The value of the map into the places of `T` at a pure tensor. -/
private theorem placeLegs_pure (T : Finset (Fin n)) (e : Fin T.card → UhB k C t)
    (f : Fin n → UhB k C t) (h1 : ∀ m, f (T.orderEmbOfFin rfl m) = e m) (h2 : ∀ l ∉ T, f l = 1) :
    Hadic.completionMap k (placeLegs T) (pure k e) = pure k f := by
  rw [Hadic.completionMap_toCompletion, placeLegs, PiTensorProduct.liftAlgHom_apply,
    PiTensorProduct.lift.tprod, placeTensor_apply]
  congr 2 with l
  split_ifs with hl
  · obtain ⟨m, hm⟩ := (T.orderIsoOfFin rfl).surjective ⟨l, hl⟩
    rw [← hm, OrderIso.symm_apply_apply, ← h1]
    exact congrArg f (congrArg Subtype.val hm)
  · exact (h2 l hl).symm

/-- A sum over `Fin |T|` as a sum over `T`. -/
private theorem sum_eq_sum_places {M : Type*} [AddCommMonoid M] (T : Finset (Fin n))
    (f : Fin T.card → M) (g : Fin n → M) (h : ∀ m, f m = g (T.orderEmbOfFin rfl m)) :
    ∑ m, f m = ∑ j ∈ T, g j := by
  rw [← Finset.sum_coe_sort T, ← (T.orderIsoOfFin rfl).toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun m _ => h m

/-- Value: the sum over the places `j` of `T` of the tensors with `H_i` in the place `j` and `1` in
all others. -/
theorem comulLegs_H (T : Finset (Fin n)) (i : I) :
    comulLegs k C t T (UhB.H k C t i) =
      ∑ j ∈ T, pure k fun l => if l = j then UhB.H k C t i else 1 := by
  rw [comulLegs, AlgHom.comp_apply, iteratedComul_values_H, map_sum]
  refine sum_eq_sum_places T _ _ fun m => placeLegs_pure T _ _ (fun l => ?_) fun l hl => ?_
  · simp
  · exact if_neg (ne_of_mem_of_not_mem (T.orderEmbOfFin_mem rfl m) hl).symm

/-- Value: the sum over the places `j` of `T` of the tensors with `E_i` in the place `j`, with `K_i`
in the earlier places of `T` and with `1` in all others. -/
theorem comulLegs_E (T : Finset (Fin n)) (i : I) :
    comulLegs k C t T (UhB.E k C t i) = ∑ j ∈ T, pure k fun l =>
      if l = j then UhB.E k C t i
      else if l ∈ T ∧ l < j then (UhB.K k C t i : UhB k C t) else 1 := by
  rw [comulLegs, AlgHom.comp_apply, iteratedComul_values_E, map_sum]
  refine sum_eq_sum_places T _ _ fun m => placeLegs_pure T _ _ (fun l => ?_) fun l hl => ?_
  · rcases lt_trichotomy l m with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.ne', h.not_gt]
  · rw [if_neg (ne_of_mem_of_not_mem (T.orderEmbOfFin_mem rfl m) hl).symm, if_neg fun h => hl h.1]

/-- Value: the sum over the places `j` of `T` of the tensors with `F_i` in the place `j`, with
`K_i⁻¹` in the later places of `T` and with `1` in all others. -/
theorem comulLegs_F (T : Finset (Fin n)) (i : I) :
    comulLegs k C t T (UhB.F k C t i) = ∑ j ∈ T, pure k fun l =>
      if l = j then UhB.F k C t i
      else if l ∈ T ∧ j < l then (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) else 1 := by
  rw [comulLegs, AlgHom.comp_apply, iteratedComul_values_F, map_sum]
  refine sum_eq_sum_places T _ _ fun m => placeLegs_pure T _ _ (fun l => ?_) fun l hl => ?_
  · rcases lt_trichotomy l m with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  · rw [if_neg (ne_of_mem_of_not_mem (T.orderEmbOfFin_mem rfl m) hl).symm, if_neg fun h => hl h.1]

/-- Property: the coproduct into `T` is the iterated coproduct into all places, followed by the
counit in the places outside `T`. -/
theorem comulLegs_eq_gMap (T : Finset (Fin n)) (x : UhB k C t) :
    comulLegs k C t T x = gMap (UhB.counit k C t) T (iteratedComul k C t n x) := by
  classical
  have hz {e : Fin n → UhB k C t} {l : Fin n} (h : e l = 0) : pure k e = 0 :=
    (congrArg _ (MultilinearMap.map_coord_zero _ l h)).trans (map_zero _)
  refine DFunLike.congr_fun (f := comulLegs k C t T)
    (g := (gMap (UhB.counit k C t) T).comp (iteratedComul k C t n))
    (UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_) x
  · rw [comulLegs_E, AlgHom.comp_apply, iteratedComul_values_E, map_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ T) (fun j hj => ?_) fun j hj => ?_
    · rw [gMap_pure]
      exact hz (l := j) (by simp [(Finset.mem_sdiff.1 hj).2, augUnit_apply, UhB.counit_E])
    · rw [gMap_pure]
      congr 1 with l
      rcases lt_trichotomy l j with h | rfl | h
      · by_cases hl : l ∈ T <;> simp [h, h.ne, hl, augUnit_apply, UhB.counit_K]
      · simp [hj]
      · simp [h.ne', h.not_gt]
  · rw [comulLegs_F, AlgHom.comp_apply, iteratedComul_values_F, map_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ T) (fun j hj => ?_) fun j hj => ?_
    · rw [gMap_pure]
      exact hz (l := j) (by simp [(Finset.mem_sdiff.1 hj).2, augUnit_apply, UhB.counit_F])
    · rw [gMap_pure]
      congr 1 with l
      rcases lt_trichotomy l j with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp [hj]
      · by_cases hl : l ∈ T <;> simp [h, h.ne', h.not_gt, hl, augUnit_apply, UhB.counit_K_inv]
  · rw [comulLegs_H, AlgHom.comp_apply, iteratedComul_values_H, map_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ T) (fun j hj => ?_) fun j hj => ?_
    · rw [gMap_pure]
      exact hz (l := j) (by simp [(Finset.mem_sdiff.1 hj).2, augUnit_apply, UhB.counit_H])
    · rw [gMap_pure]
      congr 1 with l
      by_cases h : l = j
      · simp [h, hj]
      · simp [h]

/-- Value: the coproduct into the empty set of places is the counit. -/
theorem comulLegs_empty (x : UhB k C t) :
    comulLegs k C t (∅ : Finset (Fin n)) x = algebraMap k⟦X⟧ _ (UhB.counit k C t x) := by
  refine DFunLike.congr_fun (f := comulLegs k C t (∅ : Finset (Fin n)))
    (g := (Algebra.ofId _ _).comp (UhB.counit k C t))
    (UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_) x
  · rw [comulLegs_E, Finset.sum_empty, AlgHom.comp_apply, UhB.counit_E, map_zero]
  · rw [comulLegs_F, Finset.sum_empty, AlgHom.comp_apply, UhB.counit_F, map_zero]
  · rw [comulLegs_H, Finset.sum_empty, AlgHom.comp_apply, UhB.counit_H, map_zero]

/-- Value: the coproduct into the set of all places is the iterated coproduct. -/
theorem comulLegs_univ (x : UhB k C t) :
    comulLegs k C t (Finset.univ : Finset (Fin n)) x = iteratedComul k C t n x := by
  have h : gMap (UhB.counit k C t) (Finset.univ : Finset (Fin n)) = AlgHom.id _ _ :=
    AlgHom.toLinearMap_injective (linearMap_ext_pure _ _ fun e => by
      rw [AlgHom.toLinearMap_apply, gMap_pure]
      simp)
  rw [comulLegs_eq_gMap, h, AlgHom.id_apply]

/-- Value: the coproduct into one place puts the element there. -/
theorem comulLegs_singleton (j : Fin n) (x : UhB k C t) :
    comulLegs k C t {j} x = leg k j x := by
  refine DFunLike.congr_fun (f := comulLegs k C t {j}) (g := (Hadic.toCompletion k _).comp
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin n => UhB k C t) j))
    (UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_) x
  · rw [comulLegs_E, Finset.sum_singleton]
    refine congrArg (pure k) (funext fun l => ?_)
    by_cases h : l = j <;> simp [h]
  · rw [comulLegs_F, Finset.sum_singleton]
    refine congrArg (pure k) (funext fun l => ?_)
    by_cases h : l = j <;> simp [h]
  · rw [comulLegs_H, Finset.sum_singleton]
    refine congrArg (pure k) (funext fun l => ?_)
    by_cases h : l = j <;> simp [h]

/-! ### The defects -/

/-- The defect as a map of the iterated coproduct. -/
private theorem defect_eq_qMap (S : Finset (Fin n)) (x : UhB k C t) :
    DrinfeldJimbo.defect k C t S x = qMap (UhB.counit k C t) S (iteratedComul k C t n x) := by
  have h := Finset.sum_powerset_neg_one_pow_smul_eq (fun T =>
    sum_powerset_qMap (UhB.counit k C t) T (iteratedComul k C t n x)) S
  rw [DrinfeldJimbo.defect, LinearMap.sum_apply, ← h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, comulLegs_eq_gMap]

/-- Property: the coproduct into `S` is the sum of the defects at the subsets of `S`. -/
theorem sum_powerset_defect (S : Finset (Fin n)) (x : UhB k C t) :
    ∑ T ∈ S.powerset, DrinfeldJimbo.defect k C t T x = comulLegs k C t S x := by
  simp only [defect_eq_qMap, sum_powerset_qMap, comulLegs_eq_gMap]

/-- Link: the defect at the set of all places is `(id - ε)^{⊗ n} ∘ Δ^(n)`. -/
theorem defect_univ (x : UhB k C t) :
    DrinfeldJimbo.defect k C t (Finset.univ : Finset (Fin n)) x = uhDefect k C t n x := by
  rw [defect_eq_qMap, qMap_univ]
  rfl

open Classical in
/-- Property: the defect of a product is the sum of the products of the defects at two sets whose
union is `S`. -/
theorem defect_mul (S : Finset (Fin n)) (x y : UhB k C t) :
    DrinfeldJimbo.defect k C t S (x * y) =
      ∑ p ∈ (S.powerset ×ˢ S.powerset).filter fun p => p.1 ∪ p.2 = S,
        DrinfeldJimbo.defect k C t p.1 x * DrinfeldJimbo.defect k C t p.2 y := by
  simp only [defect_eq_qMap, map_mul, qMap_mul]

/-- Value: the defects of `1` at non-empty sets vanish. -/
theorem defect_one {S : Finset (Fin n)} (hS : S.Nonempty) : DrinfeldJimbo.defect k C t S 1 = 0 := by
  rw [defect_eq_qMap]
  exact DrinfeldLattice.defect_one (UhB.counit k C t) (fun n => iteratedComul k C t n) hS

/-- Value: the defect at one place is the element in this place minus its counit. -/
theorem defect_singleton (j : Fin n) (x : UhB k C t) :
    DrinfeldJimbo.defect k C t {j} x = leg k j x - algebraMap k⟦X⟧ _ (UhB.counit k C t x) := by
  rw [← comulLegs_singleton, ← comulLegs_empty (n := n), eq_sub_iff_add_eq,
    ← sum_powerset_defect {j}, ← sum_powerset_defect ∅]
  rw [← insert_empty_eq, Finset.sum_powerset_insert (Finset.notMem_empty j)]
  simp [add_comm]

/-- Value: the defects of `H_i` at sets of more than one place vanish. -/
theorem defect_H {S : Finset (Fin n)} (hS : S.Nontrivial) (i : I) :
    DrinfeldJimbo.defect k C t S (UhB.H k C t i) = 0 := by
  classical
  rw [defect_eq_qMap, iteratedComul_values_H, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨l, hl, hj⟩ := hS.exists_ne j
  rw [qMap_pure]
  refine (congrArg _ (MultilinearMap.map_coord_zero _ l ?_)).trans (map_zero _)
  simp [hl, hj]

end Published3.DefectSanity

end
