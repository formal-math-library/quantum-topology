import Canon.Topology.Knot.Khovanov.Lee

noncomputable section

open scoped TensorProduct

universe u

namespace Khovanov.Lee.CounitMerge

theorem lid_map_form_map_equiv_comul (K : Type u) [Field K] (u : DualNumber K) :
    TensorProduct.lid K _ (TensorProduct.map (Khovanov.Lee.frobeniusAlgebra K).form LinearMap.id
      (TensorProduct.map (Khovanov.Lee.equiv K).toLinearMap (Khovanov.Lee.equiv K).toLinearMap
        (Khovanov.Lee.comul K u))) = Khovanov.Lee.equiv K u := by
  have ea : ∀ v : DualNumber K, equiv K v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  have hf : ∀ x : LeeAlgebra K ⊗[K] LeeAlgebra K,
      TensorProduct.lid K _ (TensorProduct.map (frobeniusAlgebra K).form LinearMap.id x) =
        TensorProduct.lid K _ (TensorProduct.map (QuadraticAlgebra.imₗ (1 : K) 0) LinearMap.id x) :=
    fun _ => rfl
  refine (hf _).trans ?_
  simp only [comul, Khovanov.comul, comulPhi, LinearMap.add_apply, LinearMap.smulRight_apply,
    TrivSqZeroExt.sndHom_apply, AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply, map_add,
    map_smul, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    LinearMap.id_coe, id_eq, QuadraticAlgebra.imₗ_apply, ea]
  ext <;> simp

variable {R : Type u} [CommRing R] {ι κ : Type*}

theorem prod_singleAlgHom {A : Type*} [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (x : ι → A) :
    ∏ i, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i) (x i) =
      ⨂ₜ[R] k, ∏ i ∈ Finset.univ.filter (fun i => f i = k), x i := by
  simp only [PiTensorProduct.singleAlgHom_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext k
  rw [Finset.prod_apply, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : f i = k
  · subst h
    simp
  · simp [h]

theorem mulAlong_tprod [Fintype ι] [DecidableEq κ] (f : ι → κ) (v : ι → DualNumber R) :
    mulAlong (R := R) f (⨂ₜ[R] i, v i) =
      ⨂ₜ[R] k, (equiv R).symm
        (∏ i ∈ Finset.univ.filter (fun i => f i = k), equiv R (v i)) := by
  simp only [mulAlong, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
    PiTensorProduct.congr_tprod, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
  rw [prod_singleAlgHom, PiTensorProduct.congr_symm_tprod]

theorem equiv_symm_mul (u w : DualNumber R) :
    (equiv R).symm (equiv R u * equiv R w) = mul R (u ⊗ₜ w) := by
  have ea : ∀ v : DualNumber R, equiv R v = ⟨v.fst, v.snd⟩ := fun _ => rfl
  rw [LinearEquiv.symm_apply_eq]
  ext <;> simp [ea, mul, mulPhi, LinearMap.mul'_apply, TrivSqZeroExt.algebraMap_eq_inl]

theorem card_fibre_of_card_eq_succ [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ)
    (hf : Function.Surjective f) (hcard : Fintype.card ι = Fintype.card κ + 1) {i j : ι}
    (hij : i ≠ j) (hfij : f i = f j) :
    (Finset.univ.filter fun t => f t = f i).card = 2 ∧
      ∀ k, k ≠ f i → (Finset.univ.filter fun t => f t = k).card ≤ 1 := by
  have hpos : ∀ k, 1 ≤ (Finset.univ.filter fun t => f t = k).card := fun k => by
    obtain ⟨t, rfl⟩ := hf k
    exact Finset.card_pos.2 ⟨t, by simp⟩
  have h2 : 2 ≤ (Finset.univ.filter fun t => f t = f i).card := by
    classical
    have hsub : ({i, j} : Finset ι) ⊆ Finset.univ.filter fun t => f t = f i := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [hfij]
    calc 2 = ({i, j} : Finset ι).card := (Finset.card_pair hij).symm
      _ ≤ _ := Finset.card_le_card hsub
  have htot : ∑ k, (Finset.univ.filter fun t => f t = k).card = Fintype.card ι := by
    rw [← Finset.card_univ (α := ι)]
    exact (Finset.card_eq_sum_card_fiberwise (fun x _ => by simp)).symm
  have hsplit : ∑ k, (Finset.univ.filter fun t => f t = k).card =
      ∑ k, ((Finset.univ.filter fun t => f t = k).card - 1) + Fintype.card κ := by
    rw [← Finset.card_univ (α := κ), Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (Nat.sub_add_cancel (hpos k)).symm
  have hdi : ((Finset.univ.filter fun t => f t = f i).card - 1) +
      ∑ k ∈ Finset.univ.erase (f i), ((Finset.univ.filter fun t => f t = k).card - 1) =
      ∑ k, ((Finset.univ.filter fun t => f t = k).card - 1) :=
    Finset.add_sum_erase _ (fun k => (Finset.univ.filter fun t => f t = k).card - 1)
      (Finset.mem_univ _)
  have hrest :
      ∑ k ∈ Finset.univ.erase (f i), ((Finset.univ.filter fun t => f t = k).card - 1) = 0 := by
    omega
  refine ⟨by omega, fun k hk => ?_⟩
  have := (Finset.sum_eq_zero_iff.1 hrest) k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  have := hpos k
  omega

theorem eq_of_map_eq_of_ne [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ)
    (hf : Function.Surjective f) (hcard : Fintype.card ι = Fintype.card κ + 1) {i j : ι}
    (hij : i ≠ j) (hfij : f i = f j) {l l' : ι} (hl : f l = f l') (hne : f l ≠ f i) : l = l' :=
  Finset.card_le_one.1 ((card_fibre_of_card_eq_succ f hf hcard hij hfij).2 _ hne) l
    (by simp) l' (by simp [hl])

theorem mulAlong_tprod_of_card_eq_succ [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ)
    (hf : Function.Surjective f) (hcard : Fintype.card ι = Fintype.card κ + 1) {i j : ι}
    (hij : i ≠ j) (hfij : f i = f j) (u : ι → DualNumber R) :
    Khovanov.Lee.mulAlong f (⨂ₜ[R] t, u t) =
      ⨂ₜ[R] k, if k = f i then Khovanov.Lee.mul R (u i ⊗ₜ u j)
        else u (Function.surjInv hf k) := by
  classical
  obtain ⟨h2, h1⟩ := card_fibre_of_card_eq_succ f hf hcard hij hfij
  rw [mulAlong_tprod]
  congr 1
  funext k
  by_cases hk : k = f i
  · subst hk
    have hpair : (Finset.univ.filter fun t => f t = f i) = {i, j} := by
      refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [hfij]
      · rw [h2, Finset.card_pair hij]
    rw [if_pos rfl, hpair, Finset.prod_pair hij, equiv_symm_mul]
  · have hone : (Finset.univ.filter fun t => f t = k) = {Function.surjInv hf k} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [Function.surjInv_eq hf k], ?_⟩
      intro t ht
      refine Finset.card_le_one.1 (h1 k hk) t ht _ ?_
      simp [Function.surjInv_eq hf k]
    rw [if_neg hk, hone, Finset.prod_singleton, LinearEquiv.symm_apply_apply]

end Khovanov.Lee.CounitMerge
