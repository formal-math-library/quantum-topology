import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CellularChains

/-!
# Real chains relative to the skeleta of a finite CW complex

The real chains of the union of the cells of dimension at most `k` relative to those of dimension
less than `k` have homology in degree `k` only, where the cells are a basis. This follows from the
integral statement by writing a real chain as a combination of integral ones with coefficients
independent over the integers.
-/

noncomputable section

open CategoryTheory Set Topology

namespace Canon

open SingularChainsOver (repr repr_simplexChain map_eq_zero_of_mem)

variable {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}

theorem d_coeffChain_pred (R : Type) [CommRing R] (c : singularChains X n) :
    ((singularChainsOver R X).d n (n - 1)).hom (coeffChain R n c) =
      coeffChain R (n - 1) (((singularChainComplex X).d n (n - 1)).hom c) := by
  cases n with
  | zero =>
    rw [(singularChainsOver R X).shape _ _ (by simp), (singularChainComplex X).shape _ _ (by simp)]
    simp
  | succ n => exact d_coeffChain R c

/-- When a combination with coefficients independent over the integers lies in a subset, so does
each of the integral chains. -/
theorem mem_chainsWithin_of_sum_smul_coeffChain_mem {r : ℕ} {c : Fin r → ℝ}
    (hc : LinearIndependent ℤ c) {a : Fin r → singularChains X n}
    (h : ∑ j, c j • coeffChain ℝ n (a j) ∈ chainsSupportedIn ℝ n A) (j : Fin r) :
    a j ∈ chainsWithin A n := by
  classical
  let π := Finsupp.linearCombination ℝ
    (fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) ↦ if range σ ⊆ A then 0 else simplexChain ℝ σ) ∘ₗ
      (repr ℝ X n).toLinearMap
  have hπ : ∀ x, π (coeffChain ℝ n x) =
      coeffChain ℝ n x - coeffChain ℝ n (chainProjection A n x) := fun x ↦ by
    refine (DFunLike.congr_fun (singularChains_addHom_ext
      (f := π.toAddMonoidHom.comp (coeffChain ℝ n))
      (g := coeffChain ℝ n - (coeffChain ℝ n).comp (chainProjection A n)) fun σ ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, LinearMap.toAddMonoidHom_coe, π,
        LinearMap.comp_apply, LinearEquiv.coe_coe, coeffChain, chainProjection, evalChain_toChain,
        repr_simplexChain, Finsupp.linearCombination_single, one_smul]
      split_ifs <;> simp) x).trans ?_
    rfl
  have h0 : π (∑ j, c j • coeffChain ℝ n (a j)) = 0 := map_eq_zero_of_mem (fun σ hσ ↦ by
    simp [π, repr_simplexChain, hσ]) h
  simp only [map_sum, map_smul, hπ, ← map_sub] at h0
  rw [sub_eq_zero.1 (eq_zero_of_sum_smul_coeffChain_eq_zero hc h0 j)]
  exact chainsWithin_mono inter_subset_left
    (chainProjection_mem (B := univ) (by rw [chainsWithin_univ]; exact trivial))

theorem d_mem_chainsWithin_of_sum_smul_coeffChain {r : ℕ} {c : Fin r → ℝ}
    (hc : LinearIndependent ℤ c) {a : Fin r → singularChains X n}
    (h : ((singularChainsOver ℝ X).d n (n - 1)).hom (∑ j, c j • coeffChain ℝ n (a j)) ∈
      chainsSupportedIn ℝ (n - 1) A) (j : Fin r) :
    ((singularChainComplex X).d n (n - 1)).hom (a j) ∈ chainsWithin A (n - 1) := by
  refine mem_chainsWithin_of_sum_smul_coeffChain_mem (X := X) hc
    (a := fun j ↦ ((singularChainComplex X).d n (n - 1)).hom (a j)) ?_ j
  simpa only [map_sum, map_smul, d_coeffChain_pred] using h

theorem d_sum_smul_coeffChain {r : ℕ} (c : Fin r → ℝ) (a : Fin r → singularChains X (n + 1)) :
    ((singularChainsOver ℝ X).d (n + 1) n).hom (∑ j, c j • coeffChain ℝ (n + 1) (a j)) =
      ∑ j, c j • coeffChain ℝ n (singularBoundary X n (a j)) := by
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) (d_coeffChain ℝ (a j))

/-- Finitely many reals are integral combinations of reals independent over the integers. -/
theorem exists_linearIndependent_int {ι : Type} [Finite ι] (c : ι → ℝ) :
    ∃ (r : ℕ) (b : Fin r → ℝ) (m : ι → Fin r → ℤ), LinearIndependent ℤ b ∧
      ∀ i, ∑ l, m i l • b l = c i := by
  let M : Submodule ℤ ℝ := Submodule.span ℤ (range c)
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (finite_range c)
  let b := Module.finBasis ℤ M
  refine ⟨_, fun l ↦ (b l : ℝ), fun i ↦ b.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩,
    b.linearIndependent.map' M.subtype M.ker_subtype, fun i ↦ ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (b.sum_repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩)

theorem sum_smul_coeffChain_sum {ι : Type} [Fintype ι] {r : ℕ} (b : Fin r → ℝ)
    (m : ι → Fin r → ℤ) (a : ι → singularChains X n) :
    ∑ l, b l • coeffChain ℝ n (∑ i, m i l • a i) =
      ∑ i, (∑ l, m i l • b l) • coeffChain ℝ n (a i) := by
  simp only [map_sum, map_zsmul, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_comm, smul_assoc]

variable [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

/-- A real relative cycle of the `n`-skeleton is a combination of the cells up to boundaries. -/
theorem exists_sub_sum_realCells_mem [Fintype (Cell X n)] {z : (singularChainsOver ℝ X).X n}
    (hz : z ∈ chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X))
    (hd : ((singularChainsOver ℝ X).d n (n - 1)).hom z ∈
      chainsSupportedIn ℝ (n - 1) (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) :
    ∃ v : Cell X n → ℝ, ∃ w ∈ chainsSupportedIn ℝ (n + 1)
        (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X),
      z - ∑ a, v a • simplexChain ℝ ((cellMap n a).comp (simplexToCube n))
          - ((singularChainsOver ℝ X).d (n + 1) n).hom w ∈
        chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) := by
  obtain ⟨r, c, a, hc, ha, rfl⟩ := exists_eq_sum_smul_coeffChain hz
  choose m w hw hm using fun j ↦
    exists_sub_sum_cells_mem (ha j) (d_mem_chainsWithin_of_sum_smul_coeffChain hc hd j)
  refine ⟨fun e ↦ ∑ j, (m j e : ℝ) * c j, ∑ j, c j • coeffChain ℝ (n + 1) (w j),
    sum_smul_coeffChain_mem c hw, ?_⟩
  convert sum_smul_coeffChain_mem c hm using 1
  rw [d_sum_smul_coeffChain]
  simp only [map_sub, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_sum, map_zsmul, coeffChain, evalChain_toChain, Finset.smul_sum,
    ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [mul_comm]

/-- The cells are independent among the relative real chains modulo boundaries. -/
theorem eq_zero_of_sum_realCells_mem [Fintype (Cell X n)] (v : Cell X n → ℝ)
    {w : (singularChainsOver ℝ X).X (n + 1)}
    (hw : w ∈ chainsSupportedIn ℝ (n + 1)
      (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X))
    (h : (∑ a, v a • simplexChain ℝ ((cellMap n a).comp (simplexToCube n)))
        - ((singularChainsOver ℝ X).d (n + 1) n).hom w ∈
      chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) : v = 0 := by
  obtain ⟨r, c, a, -, ha, rfl⟩ := exists_eq_sum_smul_coeffChain hw
  obtain ⟨s, b, m, hb, hm⟩ := exists_linearIndependent_int (Sum.elim v c)
  have key : ∀ l, (fun e ↦ m (.inl e) l) = 0 := fun l ↦ by
    refine eq_zero_of_sum_cells_mem _ (w := ∑ j, m (.inr j) l • a j)
      (sum_mem fun j _ ↦ zsmul_mem (ha j) _) ?_
    refine mem_chainsWithin_of_sum_smul_coeffChain_mem hb
      (a := fun l ↦ (∑ e, m (.inl e) l • SingularSimplex.toChain
          ((cellMap n e).comp (simplexToCube n))) -
        singularBoundary X n (∑ j, m (.inr j) l • a j)) ?_ l
    convert h using 1
    rw [d_sum_smul_coeffChain]
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, map_sum (singularBoundary X n),
      map_zsmul (singularBoundary X n), sum_smul_coeffChain_sum, hm, Sum.elim_inl, Sum.elim_inr]
    simp only [coeffChain, evalChain_toChain]
  funext e
  exact (hm (.inl e)).symm.trans (Finset.sum_eq_zero fun l _ ↦ by
    rw [show m (.inl e) l = 0 from congrFun (key l) e, zero_smul])

/-- Below the degree `k` a real relative cycle of the `k`-skeleton is a boundary there. -/
theorem exists_sub_d_mem_skeletonLT {k : ℕ} (hnk : n < k) {z : (singularChainsOver ℝ X).X n}
    (hz : z ∈ chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X))
    (hd : ((singularChainsOver ℝ X).d n (n - 1)).hom z ∈
      chainsSupportedIn ℝ (n - 1) (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) :
    ∃ w ∈ chainsSupportedIn ℝ (n + 1)
        (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X),
      z - ((singularChainsOver ℝ X).d (n + 1) n).hom w ∈
        chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) := by
  obtain ⟨r, c, a, hc, ha, rfl⟩ := exists_eq_sum_smul_coeffChain hz
  choose w hw hm using fun j ↦ exists_sub_boundary_mem_skeletonLT hnk (ha j)
    (d_mem_chainsWithin_of_sum_smul_coeffChain hc hd j)
  refine ⟨∑ j, c j • coeffChain ℝ (n + 1) (w j), sum_smul_coeffChain_mem c hw, ?_⟩
  convert sum_smul_coeffChain_mem c hm using 1
  rw [d_sum_smul_coeffChain]
  simp only [map_sub, smul_sub, Finset.sum_sub_distrib]

end Canon

end
