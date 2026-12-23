import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Stability

/-!
# The rescaled lattice in the tensor powers from the lattice in one leg

The rescaled lattice is closed under sums and contains the products over the legs of elements of
the rescaled lattice of `U_ℏ`, so a comparison of the lattices of two words in `U_ℏ` passes to all
completed tensor powers and to the powers of the core subalgebra.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.tensorLeg_mem_rescaledLattice_iff`: one leg.
* `Canon.FormalQuantumGroup.IsStandardData.prod_tensorLeg_mem_rescaledLattice`: products.
* `Canon.FormalQuantumGroup.IsStandardData.rescaledLattice_le_of_one_le`: comparison of words.
* `Canon.FormalQuantumGroup.IsStandardData.map_mem_coreTensorPower_one_of_rescaledLattice`: maps
  of `U_√ℏ` from maps of `U_ℏ`.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w w' : List I} (h : IsStandardData D d w) {n : ℕ}

/-- A sum of elements of the rescaled lattice lies in it. -/
theorem mem_rescaledLattice_of_hasAdicSum {ι : Type*} {f : ι → TensorPower D.a d n}
    {x : TensorPower D.a d n} (hf : ∀ i, f i ∈ rescaledLattice D d w h n)
    (hx : HasAdicSum (X : PowerSeries k) f x) : x ∈ rescaledLattice D d w h n := by
  classical
  obtain ⟨c, -, hc⟩ := exists_hasAdicSum_pbwTensor h.isTopologicalBasis x
  refine (mem_rescaledLattice_iff_coeff h.isTopologicalBasis h hc).2 fun P ↦ ?_
  obtain ⟨χ, hχ⟩ := exists_pbwTensorCoordinate (n := n) h.isTopologicalBasis P
  have hd : ∀ i, X ^ (∑ j, (P j).degree) ∣ χ (f i) := fun i ↦ by
    obtain ⟨e, he⟩ := hf i
    rw [he.apply_eq χ hχ, mul_one]
    exact dvd_mul_left _ _
  obtain ⟨s, hs⟩ := hx (∑ j, (P j).degree)
  obtain ⟨y, hy⟩ := hs s subset_rfl
  have hcP : χ x = c P := by simpa using hc.apply_eq χ hχ
  rw [← hcP, show x = (x - ∑ i ∈ s, f i) + ∑ i ∈ s, f i by abel, hy, map_add, map_smul,
    map_sum, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun i _ ↦ hd i)

/-- An element of `U_ℏ` lies, in the only leg, in the rescaled lattice exactly when it is a sum
of rescaled monomials. -/
theorem tensorLeg_mem_rescaledLattice_iff {x : FormalQuantumGroup D.a d} :
    tensorLeg D.a d (0 : Fin 1) x ∈ rescaledLattice D d w h 1 ↔
      ∃ c : PBWIndex w → PowerSeries k, HasAdicSum (X : PowerSeries k)
        (fun J ↦ (c J * X ^ J.degree) • pbwMonomial D d w J.1 J.2.1 J.2.2) x := by
  classical
  have hleg : ∀ (c : PBWIndex w → PowerSeries k) {x : FormalQuantumGroup D.a d},
      HasAdicSum (X : PowerSeries k) (fun J ↦ c J • pbwMonomial D d w J.1 J.2.1 J.2.2) x →
      HasAdicSum (X : PowerSeries k) (fun J : Fin 1 → PBWIndex w ↦ c (J 0) • pbwTensor D d w J)
        (tensorLeg D.a d (0 : Fin 1) x) := fun c x hc ↦ by
    have := (hc.map (tensorLeg D.a d (0 : Fin 1)).toLinearMap).comp_equiv
      (Equiv.funUnique (Fin 1) (PBWIndex w))
    convert this using 1
    · funext J
      simp [pbwTensor, Equiv.funUnique]
    · rfl
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨fun J ↦ c (J 0), by simpa using hleg _ hc⟩⟩
  obtain ⟨c, hc, -⟩ := h.isTopologicalBasis.existsUnique x
  have hsum : HasAdicSum (X : PowerSeries k)
      (fun J : PBWIndex w ↦ c J • pbwMonomial D d w J.1 J.2.1 J.2.2) x := fun N ↦ by
    obtain ⟨s, hs, y, hy⟩ := hc N
    refine ⟨s, fun s' hss ↦ ?_⟩
    choose g hg using hs
    refine ⟨y - ∑ J ∈ s' \ s,
      (if h : J ∉ s then g J h else 0) • pbwMonomial D d w J.1 J.2.1 J.2.2, ?_⟩
    rw [← Finset.sum_sdiff hss, add_comm, ← sub_sub, hy, smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun J hJ ↦ by
      rw [dif_pos (Finset.mem_sdiff.1 hJ).2, smul_smul, ← hg]
  choose e he using (mem_rescaledLattice_iff_coeff h.isTopologicalBasis h (hleg c hsum)).1 hx
  refine ⟨fun J ↦ e fun _ ↦ J, ?_⟩
  convert hsum using 1
  funext J
  congr 1
  have := he fun _ : Fin 1 ↦ J
  simp only [Fin.sum_univ_one] at this
  rw [this, mul_comm]

/-- Products over the legs of elements of the rescaled lattice of `U_ℏ` lie in the rescaled
lattice of the tensor power. -/
theorem prod_tensorLeg_mem_rescaledLattice {g : Fin n → FormalQuantumGroup D.a d}
    (hg : ∀ i, tensorLeg D.a d (0 : Fin 1) (g i) ∈ rescaledLattice D d w h 1) :
    (List.ofFn fun i ↦ tensorLeg D.a d i (g i)).prod ∈ rescaledLattice D d w h n := by
  classical
  suffices ∀ (s : Finset (Fin n)) (g : Fin n → FormalQuantumGroup D.a d),
      (∀ i ∈ s, tensorLeg D.a d (0 : Fin 1) (g i) ∈ rescaledLattice D d w h 1) →
      (∀ i ∉ s, ∃ J : PBWIndex w,
        g i = (X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2) →
      legProduct g ∈ rescaledLattice D d w h n by
    simpa [legProduct] using this Finset.univ g (fun i _ ↦ hg i) fun i hi ↦
      absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g _ hg
    choose J hJ using fun i ↦ hg i (Finset.notMem_empty i)
    rw [funext hJ, MultilinearMap.map_smul_univ, Finset.prod_pow_eq_pow_sum]
    simpa [legProduct, pbwTensor] using X_pow_smul_pbwTensor_mem h J
  | insert i s hi ih =>
    intro g hs hb
    rw [← Function.update_eq_self i g]
    obtain ⟨c, hc⟩ := h.tensorLeg_mem_rescaledLattice_iff.1 (hs i (Finset.mem_insert_self i s))
    refine h.mem_rescaledLattice_of_hasAdicSum (fun J ↦ ?_)
      (hc.map ((legProduct (D := D) (d := d)).toLinearMap g i))
    simp only [map_smul, mul_smul]
    rw [← map_smul ((legProduct (D := D) (d := d)).toLinearMap g i)]
    refine Submodule.smul_mem _ _ (ih _ (fun j hj ↦ ?_) fun j hj ↦ ?_)
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact hs j (Finset.mem_insert_of_mem hj)
    · rcases eq_or_ne j i with rfl | hne
      · exact ⟨J, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne hne]
        exact hb j (by simp [hne, hj])

/-- If the rescaled lattice of one word lies in that of another in `U_ℏ`, so it does in every
completed tensor power. -/
theorem rescaledLattice_le_of_one_le (h' : IsStandardData D d w')
    (h1 : ∀ x, tensorLeg D.a d (0 : Fin 1) x ∈ rescaledLattice D d w' h' 1 →
      tensorLeg D.a d (0 : Fin 1) x ∈ rescaledLattice D d w h 1) :
    rescaledLattice D d w' h' n ≤ rescaledLattice D d w h n := by
  rintro x ⟨c, hc⟩
  refine h.mem_rescaledLattice_of_hasAdicSum (fun J ↦ ?_) hc
  rw [mul_smul]
  refine Submodule.smul_mem _ _ ?_
  have e := (legProduct (D := D) (d := d) (n := n)).map_smul_univ
    (fun i ↦ (X : PowerSeries k) ^ (J i).degree)
    fun i ↦ pbwMonomial D d w' (J i).1 (J i).2.1 (J i).2.2
  rw [Finset.prod_pow_eq_pow_sum] at e
  simp only [legProduct, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, AlgHom.toLinearMap_apply] at e
  rw [pbwTensor, ← e]
  refine h.prod_tensorLeg_mem_rescaledLattice fun i ↦ h1 _ ?_
  simpa [pbwTensor] using X_pow_smul_pbwTensor_mem h' fun _ : Fin 1 ↦ J i

/-- A map of `U_√ℏ` that extends one of `U_ℏ` preserving the rescaled lattice preserves the core
subalgebra. -/
theorem map_mem_coreTensorPower_one_of_rescaledLattice
    (f : FormalQuantumGroup D.a d →ₗ[PowerSeries k] FormalQuantumGroup D.a d)
    (F : RootPower D.a d 1 →ₗ[PowerSeries k] RootPower D.a d 1)
    (hF : ∀ y, F (rootLeg D.a d 0 y) = rootLeg D.a d 0 (f y))
    (hf : ∀ y, tensorLeg D.a d (0 : Fin 1) y ∈ rescaledLattice D d w h 1 →
      tensorLeg D.a d (0 : Fin 1) (f y) ∈ rescaledLattice D d w h 1)
    {x : RootPower D.a d 1} (hx : x ∈ coreTensorPower D d w h 1) :
    F x ∈ coreTensorPower D d w h 1 := by
  refine h.map_mem_coreTensorPower F (fun J ↦ ?_) hx
  simp only [coreTensorBasis, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, map_smul, hF]
  rw [← tensorToRoot_tensorLeg]
  refine h.X_pow_smul_tensorToRoot_mem_coreTensorPower ?_
  rw [← map_smul (tensorLeg D.a d (0 : Fin 1)), ← map_smul f]
  refine hf _ ?_
  rw [map_smul]
  simpa [pbwTensor] using X_pow_smul_pbwTensor_mem h J

end Canon.FormalQuantumGroup.IsStandardData

end
