import Canon.Other.Proofs.Lemmas.Topology.ConnectedCompactCover
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push

/-!
# Slabs in the standard handlebodies

A compact subset of the translated standard handlebodies lies in finitely many disjoint slabs
inside them, products of connected compact planar sets with intervals of heights.

## Main definitions

* `Canon.planeHeightCLE`: space as the product of the plane and the heights.

## Main results

* `Canon.exists_slabs_standardHandlebodyUnion`
-/

noncomputable section

open Set Function

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as the product of the plane of its first two coordinates and the line of heights. -/
def planeHeightCLE : E3 ≃L[ℝ] E2 × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (WithLp.toLp 2 ![p 0, p 1], p 2)
      invFun := fun q => WithLp.toLp 2 ![q.1 0, q.1 1, q.2]
      map_add' := fun p q => by
        refine Prod.ext ?_ rfl
        ext i; fin_cases i <;> simp
      map_smul' := fun c p => by
        refine Prod.ext ?_ rfl
        ext i; fin_cases i <;> simp
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun q => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp }

theorem planeHeightCLE_apply (p : E3) :
    planeHeightCLE p = (WithLp.toLp 2 ![p 0, p 1], p 2) :=
  rfl

theorem planeCoord_planeHeightCLE_symm (u : E2) (s : ℝ) :
    planeCoord (planeHeightCLE.symm (u, s)) = ⟨u 0, u 1⟩ := by
  rw [planeCoord_apply]
  rfl

/-- A compact subset of the translated standard handlebodies lies in finitely many disjoint slabs
inside them. -/
theorem exists_slabs_standardHandlebodyUnion (genera : List ℕ) {K : Set E3} (hK : IsCompact K)
    (c : E3) (hKc : ∀ x ∈ K, x + c ∈ standardHandlebodyUnion genera) :
    ∃ (ι : Type) (_ : Finite ι) (P : ι → Set E2) (a b : ι → ℝ),
      (∀ i, IsCompact (P i) ∧ IsPreconnected (P i) ∧ (P i).Nonempty ∧ a i < b i ∧
        ∀ x ∈ planeHeightCLE ⁻¹' P i ×ˢ Icc (a i) (b i),
          x + c ∈ standardHandlebodyUnion genera) ∧
      Pairwise (Disjoint on fun i => planeHeightCLE ⁻¹' P i ×ˢ Icc (a i) (b i)) ∧
      K ⊆ ⋃ i, planeHeightCLE ⁻¹' P i ×ˢ Icc (a i) (b i) := by
  classical
  set L := planeHeightCLE
  -- the planar region of each handlebody
  let W : Fin genera.length → Set E2 := fun k => {u | ‖planeCoord (L.symm (u, 0))‖ <
      3 * genera.get k + 2 ∧
    ∀ i : Fin (genera.get k), 1 < ‖planeCoord (L.symm (u, 0)) - 3 * ((i : ℂ) + 1)‖}
  have hW : ∀ k, IsOpen (W k) := fun k => by
    have hc : Continuous fun u : E2 => planeCoord (L.symm (u, 0)) := by fun_prop
    simp only [W, ofPred_and, ofPred_forall]
    exact (isOpen_lt hc.norm continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc.sub continuous_const).norm)
  have hmem : ∀ u s, L.symm (u, s) ∈ standardHandlebodyUnion genera ↔
      ∃ k : Fin genera.length, u ∈ W k ∧ s - 2 * k ∈ Ioo (0 : ℝ) 1 := fun u s => by
    rw [mem_standardHandlebodyUnion]
    simp only [W, mem_ofPred_eq, L, planeCoord_planeHeightCLE_symm, and_assoc]
    rfl
  set Q : Fin genera.length → Set E3 := fun k =>
    (fun x => x + c) '' K ∩ {y | (L y).2 ∈ Icc (2 * (k : ℝ)) (2 * k + 1)}
  have hQ : ∀ k, IsCompact (Q k) := fun k => (hK.image (by fun_prop)).inter_right
    (isClosed_Icc.preimage (continuous_snd.comp L.continuous))
  have hQW : ∀ k, ∀ y ∈ Q k, (L y).1 ∈ W k ∧ (L y).2 - 2 * k ∈ Ioo (0 : ℝ) 1 := by
    rintro k y ⟨⟨x, hx, rfl⟩, hy1, hy2⟩
    obtain ⟨j, hj, hjs⟩ := (hmem (L (x + c)).1 (L (x + c)).2).1
      (by rw [Prod.mk.eta, L.symm_apply_apply]; exact hKc x hx)
    obtain rfl : j = k := by
      have h1 : (j : ℕ) < (k : ℕ) + 1 := by
        exact_mod_cast (show (j : ℝ) < (k : ℝ) + 1 by linarith [hjs.1])
      have h2 : (k : ℕ) < (j : ℕ) + 1 := by
        exact_mod_cast (show (k : ℝ) < (j : ℝ) + 1 by linarith [hjs.2])
      exact Fin.ext (by omega)
    exact ⟨hj, hjs⟩
  choose n P hP hPd hPc using fun k => exists_connected_compact_cover
    ((hQ k).image (continuous_fst.comp L.continuous)) (hW k)
    (image_subset_iff.2 fun y hy => (hQW k y hy).1)
  -- the heights
  let T : Fin genera.length → Set ℝ := fun k =>
    insert (2 * (k : ℝ) + 1 / 3) (insert (2 * (k : ℝ) + 2 / 3) ((fun y => (L y).2) '' Q k))
  have hT : ∀ k, IsCompact (T k) := fun k =>
    (((hQ k).image (continuous_snd.comp L.continuous)).insert _).insert _
  have hTI : ∀ k, ∀ t ∈ T k, t - 2 * k ∈ Ioo (0 : ℝ) 1 := by
    rintro k t (rfl | rfl | ⟨y, hy, rfl⟩)
    · constructor <;> norm_num
    · constructor <;> norm_num
    · exact (hQW k y hy).2
  have hTne : ∀ k, (T k).Nonempty := fun k => insert_nonempty _ _
  let ι := Σ k, Fin (n k)
  let shift : ι → Set E2 := fun i => (fun u => u + (L c).1) ⁻¹' P i.1 i.2
  refine ⟨ι, inferInstance, shift, fun i => sInf (T i.1) - (L c).2,
    fun i => sSup (T i.1) - (L c).2, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (Homeomorph.addRight (L c).1).isCompact_preimage.2 (hP i.1 i.2).1
  · exact (hP i.1 i.2).2.1.preimage_of_isOpenMap (add_left_injective _)
      (Homeomorph.addRight (L c).1).isOpenMap
      (fun u _ => (Homeomorph.addRight (L c).1).surjective u)
  · exact (hP i.1 i.2).2.2.1.preimage (Homeomorph.addRight (L c).1).surjective
  · have h1 := csInf_le (hT i.1).bddBelow (mem_insert _ _ : _ ∈ T i.1)
    have h2 := le_csSup (hT i.1).bddAbove
      (mem_insert_of_mem _ (mem_insert _ _) : 2 * (i.1 : ℝ) + 2 / 3 ∈ T i.1)
    linarith
  · rintro x ⟨hx, hx1, hx2⟩
    have hadd : L (x + c) = L x + L c := map_add L x c
    rw [← L.symm_apply_apply (x + c), show L (x + c) = ((L x).1 + (L c).1, (L x).2 + (L c).2) from
      hadd, hmem]
    refine ⟨i.1, (hP i.1 i.2).2.2.2 hx, ?_⟩
    have h1 := hTI i.1 _ ((hT i.1).sInf_mem (hTne i.1))
    have h2 := hTI i.1 _ ((hT i.1).sSup_mem (hTne i.1))
    constructor <;> linarith [h1.1, h2.2]
  · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
    refine disjoint_left.2 fun x ⟨hu, hs1, hs2⟩ ⟨hu', hs1', hs2'⟩ => hne ?_
    have h1 := hTI k _ ((hT k).sInf_mem (hTne k))
    have h2 := hTI k _ ((hT k).sSup_mem (hTne k))
    have h1' := hTI k' _ ((hT k').sInf_mem (hTne k'))
    have h2' := hTI k' _ ((hT k').sSup_mem (hTne k'))
    dsimp only at hs1 hs2 hs1' hs2' hu hu'
    obtain rfl : k = k' := by
      have e1 : (k : ℕ) < (k' : ℕ) + 1 := by
        exact_mod_cast (show (k : ℝ) < (k' : ℝ) + 1 by linarith [h1.1, h2'.2])
      have e2 : (k' : ℕ) < (k : ℕ) + 1 := by
        exact_mod_cast (show (k' : ℝ) < (k : ℝ) + 1 by linarith [h1'.1, h2.2])
      exact Fin.ext (by omega)
    by_contra hjj
    exact disjoint_left.1 (hPd k fun e => hne (Sigma.ext rfl (heq_of_eq e))) hu hu'
  · intro x hx
    obtain ⟨k, -, hk⟩ := (hmem (L (x + c)).1 (L (x + c)).2).1
      (by rw [Prod.mk.eta, L.symm_apply_apply]; exact hKc x hx)
    have hy : x + c ∈ Q k := ⟨⟨x, hx, rfl⟩, by linarith [hk.1], by linarith [hk.2]⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hPc k ⟨_, hy, rfl⟩)
    have hT' : (L (x + c)).2 ∈ T k := .inr (.inr ⟨_, hy, rfl⟩)
    have hadd : L (x + c) = L x + L c := map_add L x c
    refine mem_iUnion.2 ⟨⟨k, j⟩, ?_, ?_, ?_⟩
    · show (L x).1 + (L c).1 ∈ P k j
      rw [comp_apply, hadd] at hj
      exact hj
    · have := csInf_le (hT k).bddBelow hT'
      rw [hadd] at this
      simp only [Prod.snd_add] at this
      linarith
    · have := le_csSup (hT k).bddAbove hT'
      rw [hadd] at this
      simp only [Prod.snd_add] at this
      linarith

end Canon
