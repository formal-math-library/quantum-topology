import Canon.RepresentationTheory.Modular.SymmetricGroup

section

open Equiv MonoidAlgebra
open scoped MonoidAlgebra TensorProduct

/-- Characterisation (at most `N` parts): `λ₀ + ⋯ + λ_{k-1} = r` once `k ≥ N`.
Catalogue: rt-def-dominance-order-partitions. -/
theorem BoundedPartition.rowLenSum_of_le {N r : ℕ} (μ : BoundedPartition N r) {k : ℕ}
    (hk : N ≤ k) : μ.diagram.rowLenSum k = r := by
  rw [YoungDiagram.rowLenSum, Finset.filter_true_of_mem fun c hc => (μ.fst_lt c hc).trans_le hk,
    μ.card_cells]

/-- The partition `(2,2) ∈ Λ⁺(2,4)`. Catalogue: rt-def-dominance-order-partitions. -/
def p22 : BoundedPartition 2 4 := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), by decide, by decide⟩

/-- The partition `(3,1) ∈ Λ⁺(2,4)`. Catalogue: rt-def-dominance-order-partitions. -/
def p31 : BoundedPartition 2 4 := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), by decide, by decide⟩
/-- `(3,1,1,1) ∈ Λ⁺(4,6)`. Catalogue: rt-def-dominance-order-partitions. -/
def p3111 : BoundedPartition 4 6 :=
  ⟨YoungDiagram.ofRowLens [3, 1, 1, 1] (by decide), by decide, by decide⟩
/-- `(2,2,2) ∈ Λ⁺(4,6)`. Catalogue: rt-def-dominance-order-partitions. -/
def p222 : BoundedPartition 4 6 :=
  ⟨YoungDiagram.ofRowLens [2, 2, 2] (by decide), by decide, by decide⟩

/-- `(2,2) ⊴ (3,1)` in dominance (false for inclusion of diagrams).
Catalogue: rt-def-dominance-order-partitions. -/
theorem p22_le_p31 : p22 ≤ p31 := by
  rintro (_ | _ | k)
  · decide
  · decide
  · rw [p22.rowLenSum_of_le (by omega), p31.rowLenSum_of_le (by omega)]

/-- Non-instance: `(3,1) ⋬ (2,2)`. Catalogue: rt-def-dominance-order-partitions. -/
theorem not_p31_le_p22 : ¬ p31 ≤ p22 := fun h => absurd (h 1) (by decide)

/-- Non-instance: dominance is not total; `(3,1,1,1)` and `(2,2,2)` are incomparable.
Catalogue: rt-def-dominance-order-partitions. -/
theorem p3111_incomparable_p222 : ¬ p3111 ≤ p222 ∧ ¬ p222 ≤ p3111 :=
  ⟨fun h => absurd (h 1) (by decide), fun h => absurd (h 3) (by decide)⟩

/-- Degenerate: `Λ⁺(0,1) = ∅` (no partition of `1` into `0` parts).
Catalogue: rt-def-dominance-order-partitions. -/
theorem BoundedPartition.isEmpty_zero_one : IsEmpty (BoundedPartition 0 1) :=
  ⟨fun μ => by
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by rw [μ.card_cells]; exact Nat.one_pos)
    exact absurd (μ.fst_lt c hc) (Nat.not_lt_zero _)⟩

/-- Degenerate: `Λ⁺(1,2) = {(2)}` has one element (`(1,1)` has two parts).
Catalogue: rt-def-dominance-order-partitions. -/
theorem BoundedPartition.subsingleton_one_two : Subsingleton (BoundedPartition 1 2) := by
  have h (μ : BoundedPartition 1 2) (k : ℕ) : μ.diagram.rowLenSum k = if k = 0 then 0 else 2 := by
    rcases k with _ | k
    · simp [YoungDiagram.rowLenSum]
    · rw [μ.rowLenSum_of_le (by omega)]; simp
  exact ⟨fun μ ν => le_antisymm (fun k => ((h μ k).trans (h ν k).symm).le)
    (fun k => ((h ν k).trans (h μ k).symm).le)⟩

/-- The one-row diagram `(n)`. Catalogue: rt-con-specht-module. -/
abbrev rowDiagram (n : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens [n] (List.sortedGE_iff_pairwise.2 (List.pairwise_singleton _ _))

/-- `π_{(n)}` is the unit representation: `Sₙ` fixes every vector of `S^{(n)}`.
Catalogue: rt-con-specht-module. -/
theorem spechtModule_row_trivial (k : Type*) [CommRing k] (n : ℕ)
    (σ : Perm (Fin (rowDiagram n).cells.card)) (x : k[Fin (rowDiagram n).cells.card → ℕ])
    (hx : x ∈ (YoungDiagram.spechtSubrep k (rowDiagram n)).toSubmodule) :
    Representation.placePermutationFun k _ ℕ σ x = x := by
  have h0 (c : (rowDiagram n).cells) : c.1.1 = 0 := by
    obtain ⟨h, -⟩ := YoungDiagram.mem_ofRowLens.1 c.2
    simpa using h
  change x ∈ Submodule.span k (Set.range (YoungDiagram.polytabloid k _)) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, rfl⟩ := hy
    simp only [YoungDiagram.polytabloid, map_sum, map_zsmul, Representation.placePermutationFun,
      Representation.ofMulAction_single]
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 2; funext a
    show ((t.trans π).symm (σ⁻¹ a)).1.1 = ((t.trans π).symm a).1.1
    rw [h0, h0]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

/-- `π_{(1ⁿ)}` is the sign representation: `σ` acts on `S^{(1ⁿ)}` by `sgn σ`.
Catalogue: rt-con-specht-module. -/
theorem spechtModule_column_sign (k : Type*) [CommRing k] (n : ℕ)
    (σ : Perm (Fin (rowDiagram n).transpose.cells.card))
    (x : k[Fin (rowDiagram n).transpose.cells.card → ℕ])
    (hx : x ∈ (YoungDiagram.spechtSubrep k (rowDiagram n).transpose).toSubmodule) :
    Representation.placePermutationFun k _ ℕ σ x = (Perm.sign σ : ℤ) • x := by
  have hc (c : (rowDiagram n).transpose.cells) : c.1.2 = 0 := by
    obtain ⟨h, -⟩ := YoungDiagram.mem_ofRowLens.1 (YoungDiagram.mem_transpose.1 c.2)
    simpa using h
  change x ∈ Submodule.span k (Set.range (YoungDiagram.polytabloid k _)) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, rfl⟩ := hy
    have hall : (Finset.univ.filter fun π : Perm (Fin (rowDiagram n).transpose.cells.card) =>
        ∀ a, (t.symm (π a)).1.2 = (t.symm a).1.2) = Finset.univ :=
      Finset.filter_true_of_mem fun π _ a => by rw [hc, hc]
    simp only [YoungDiagram.polytabloid, hall, map_sum, map_zsmul,
      Representation.placePermutationFun, Representation.ofMulAction_single, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
    simp only [Equiv.coe_mulLeft]
    rw [smul_smul, Perm.sign_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- Non-degeneracy: `S^μ ≠ 0` over a nontrivial ring, for every `μ` (`{t}` has coefficient `1`
in `e_t`). Catalogue: rt-con-specht-module. -/
theorem spechtModule_ne_bot (k : Type*) [CommRing k] [Nontrivial k] (μ : YoungDiagram) :
    (YoungDiagram.spechtSubrep k μ).toSubmodule ≠ ⊥ := by
  obtain ⟨t⟩ : Nonempty (μ.cells ≃ Fin μ.cells.card) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  intro h
  have h1 : YoungDiagram.polytabloid k μ t = 0 := by
    rw [← Submodule.mem_bot k, ← h]; exact Submodule.subset_span ⟨t, rfl⟩
  have key : ∀ π ∈ Finset.univ.filter (fun π : Perm (Fin μ.cells.card) =>
      ∀ a, (t.symm (π a)).1.2 = (t.symm a).1.2), π ≠ 1 → μ.tabloid (t.trans π) ≠ μ.tabloid t := by
    intro π hπ hne heq
    refine hne (Equiv.ext fun b => t.symm.injective (Subtype.ext (Prod.ext ?_
      ((Finset.mem_filter.1 hπ).2 b))))
    have := congrFun heq (π b)
    simpa [YoungDiagram.tabloid] using this.symm
  have h2 := congrArg (fun x => x.coeff (μ.tabloid t)) h1
  simp only [YoungDiagram.polytabloid, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [Finset.sum_eq_single_of_mem 1 (by simp)
    (fun π hπ hne => by rw [if_neg (key π hπ hne), smul_zero])] at h2
  have ht : t.trans (1 : Perm (Fin μ.cells.card)) = t := Equiv.trans_refl t
  simp [ht] at h2

/-- `σ • e_t = e_{σt}`. Catalogue: rt-con-specht-module. -/
theorem YoungDiagram.placePermutationFun_polytabloid (k : Type*) [CommRing k] (μ : YoungDiagram)
    (σ : Perm (Fin μ.cells.card)) (t : μ.cells ≃ Fin μ.cells.card) :
    Representation.placePermutationFun k _ ℕ σ (YoungDiagram.polytabloid k μ t) =
      YoungDiagram.polytabloid k μ (t.trans σ) := by
  simp only [YoungDiagram.polytabloid, map_sum, map_zsmul, Representation.placePermutationFun,
    Representation.ofMulAction_single]
  refine Finset.sum_nbij' (fun π => σ * π * σ⁻¹) (fun π => σ⁻¹ * π * σ) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun π h a => by
      simpa only [symm_trans, Perm.mul_apply, Perm.coe_inv, trans_apply, symm_apply_apply] using
        h (σ.symm a)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun π h a => by
      simpa only [Perm.mul_apply, Perm.coe_inv, symm_trans, trans_apply, symm_apply_apply] using
        h (σ a)
  · intro π _; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  · intro π _; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · intro π _
    rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_right_comm, Int.units_mul_self, one_mul]
    congr 2; funext a
    show (t.symm (π.symm (σ.symm a))).1.1 = (t.symm (σ.symm ((σ * π * σ⁻¹).symm a))).1.1
    simp only [← Perm.inv_def]
    simp only [Perm.coe_inv, mul_inv_rev, inv_inv, Perm.coe_mul, Function.comp_apply,
      symm_apply_apply]

/-- Over a field, if every `σ` moves each polytabloid `e_t` inside the line `K e_t`, then `S^μ`
has rank one. Catalogue: rt-con-specht-module. -/
theorem finrank_spechtModule_of_mem_span (K : Type*) [Field K] (μ : YoungDiagram)
    (h : ∀ (σ : Perm (Fin μ.cells.card)) (t : μ.cells ≃ Fin μ.cells.card),
      Representation.placePermutationFun K _ ℕ σ (YoungDiagram.polytabloid K μ t) ∈
        K ∙ YoungDiagram.polytabloid K μ t) :
    Module.finrank K (YoungDiagram.spechtSubrep K μ).toSubmodule = 1 := by
  obtain ⟨t₀⟩ : Nonempty (μ.cells ≃ Fin μ.cells.card) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have hS : (YoungDiagram.spechtSubrep K μ).toSubmodule = K ∙ YoungDiagram.polytabloid K μ t₀ := by
    refine le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨t₀, rfl⟩)))
    rintro _ ⟨t, rfl⟩
    have ht : t₀.trans (t₀.symm.trans t) = t := by ext; simp
    rw [← ht, ← YoungDiagram.placePermutationFun_polytabloid]
    exact h _ _
  have hne : YoungDiagram.polytabloid K μ t₀ ≠ 0 := fun h0 =>
    spechtModule_ne_bot K μ (by rw [hS, h0, Submodule.span_singleton_eq_bot.2 rfl])
  rw [hS, finrank_span_singleton hne]

/-- `S^∅` has rank one over a field. Catalogue: rt-con-specht-module. -/
theorem finrank_spechtModule_bot (K : Type*) [Field K] :
    Module.finrank K (YoungDiagram.spechtSubrep K ⊥).toSubmodule = 1 :=
  finrank_spechtModule_of_mem_span K ⊥ fun σ _ => by
    have : Subsingleton (Perm (Fin (⊥ : YoungDiagram).cells.card)) := by
      rw [show (⊥ : YoungDiagram).cells.card = 0 by simp]; infer_instance
    rw [Subsingleton.elim σ 1, map_one]
    exact Submodule.mem_span_singleton_self _

/-- Degenerate: `S_k(N,1) = End_k(kᴺ)` (`S₁` is trivial). Catalogue: rt-def-schur-algebra. -/
theorem schurAlgebra_one_eq_top (k : Type*) [CommRing k] (N : ℕ) : schurAlgebra k N 1 = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  rw [schurAlgebra, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨σ, rfl⟩
  rw [Subsingleton.elim σ 1, map_one, one_mul, mul_one]

/-- Characterisation (Schur–Weyl): `φ^{⊗r}` lies in `S_k(N,r)` for every map `φ` of `{1, …, N}`.
Catalogue: rt-def-schur-algebra. -/
theorem mapDomain_comp_mem_schurAlgebra (k : Type*) [CommRing k] (N r : ℕ) (φ : Fin N → Fin N) :
    MonoidAlgebra.mapDomainLinearMap k k (fun f : Fin r → Fin N => φ ∘ f) ∈ schurAlgebra k N r := by
  rw [schurAlgebra, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨σ, rfl⟩
  refine MonoidAlgebra.lhom_ext' fun f => LinearMap.ext_ring ?_
  simp [Representation.placePermutationFun, Representation.ofMulAction_single]
  rfl

/-- `σ • {f} = {f ∘ σ⁻¹}` on basis vectors. Catalogue: rt-def-schur-algebra. -/
theorem Representation.placePermutationFun_single (k : Type*) [CommRing k] (n : ℕ) (X : Type*)
    (σ : Perm (Fin n)) (f : Fin n → X) (a : k) :
    Representation.placePermutationFun k n X σ (single f a) = single (f ∘ ⇑σ⁻¹) a := by
  simp only [Representation.placePermutationFun, Representation.ofMulAction_single]
  rfl

/-- The projection of `(ℚ²)^{⊗2}` onto the line of `e₀ ⊗ e₁`.
Catalogue: rt-def-schur-algebra. -/
noncomputable def projW01 : Module.End ℚ ℚ[Fin 2 → Fin 2] :=
  MonoidAlgebra.lsingle ![0, 1] ∘ₗ Finsupp.lapply ![0, 1] ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- Non-instance: the projection onto `e₀ ⊗ e₁` does not commute with the swap of the two tensor
factors, so it is not in `S_ℚ(2,2)` (`S_k(N,r)` is not all of `End_k((kᴺ)^{⊗r})`).
Catalogue: rt-def-schur-algebra. -/
theorem projW01_not_mem_schurAlgebra : projW01 ∉ schurAlgebra ℚ 2 2 := by
  rw [schurAlgebra, Subalgebra.mem_centralizer_iff]
  intro h
  have := LinearMap.congr_fun (h _ ⟨swap 0 1, rfl⟩) (single ![1, 0] 1)
  simp only [Module.End.mul_apply, Representation.placePermutationFun_single] at this
  have hw : (![1, 0] : Fin 2 → Fin 2) ∘ ⇑(swap (0 : Fin 2) 1)⁻¹ = ![0, 1] := by
    funext i; fin_cases i <;> rfl
  rw [hw] at this
  simp [projW01, MonoidAlgebra.coeff_single] at this
  exact one_ne_zero (MonoidAlgebra.single_eq_zero.1 this.symm)

/-- The sign change `1 ↔ 1'` in `W₂`.
Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
def flip0 : hyperoctahedralGroup 2 := ⟨swap (0, false) (0, true), by
  rw [hyperoctahedralGroup, Subgroup.mem_centralizer_singleton_iff]; decide⟩

/-- The permutation `(1 2)(1' 2')` in `W₂`.
Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
def diagSwap : hyperoctahedralGroup 2 := ⟨swap (0, false) (1, false) * swap (0, true) (1, true), by
  rw [hyperoctahedralGroup, Subgroup.mem_centralizer_singleton_iff]; decide⟩

/-- `χ₂(1 ↔ 1') = -1` (one primed point among `σ(1), σ(2)`).
Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
theorem signChar_flip0 : hyperoctahedralGroup.signChar 2 flip0 = -1 := by
  show Perm.sign (swap ((0 : Fin 2), false) (0, true)) = -1
  exact Perm.sign_swap (by decide)

/-- `χ₂((1 2)(1' 2')) = 1` although its image in `S₂` is odd.
Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
theorem signChar_diagSwap : hyperoctahedralGroup.signChar 2 diagSwap = 1 := by
  show Perm.sign (swap ((0 : Fin 2), false) (1, false) * swap (0, true) (1, true)) = 1
  rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; rfl

/-- `(1 2)(1' 2') ↦ (1 2)` under `W₂ → S₂`.
Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
theorem toPerm_diagSwap : hyperoctahedralGroup.toPerm 2 diagSwap = swap 0 1 := by decide

/-- Degenerate: `W₀` is the trivial group. Catalogue: rt-def-homomorphism-wn-sn-sign-character-n. -/
theorem hyperoctahedralGroup.subsingleton_zero : Subsingleton (hyperoctahedralGroup 0) :=
  ⟨fun _ _ => Subtype.ext (Equiv.ext fun p => p.1.elim0)⟩

/-- The central involution `i ↔ i'` of `Wₙ`.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
def primeInv (n : ℕ) : hyperoctahedralGroup n :=
  ⟨Equiv.prodCongr (Equiv.refl _) Equiv.boolNot, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩

/-- Characterisation: `W_k × W_l ↪ W_{k+l}` sends `(ι, ι)` to `ι`.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem prodEmbedding_primeInv (k l : ℕ) :
    hyperoctahedralGroup.prodEmbedding k l (primeInv k, primeInv l) = primeInv (k + l) := by
  apply Subtype.ext
  show ((Equiv.sumProdDistrib _ _ _).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool))).permCongr
      (Perm.sumCongr (primeInv k).1 (primeInv l).1) = (primeInv (k + l)).1
  ext ⟨i, b⟩ : 1
  induction i using Fin.addCases <;> simp [primeInv, Equiv.permCongr_apply]

/-- Test (central character): `ι = (1 1')(2 2')⋯` acts on `E^{α,β}` by `(-1)^{|β|}`; e.g.
`E^{(n),∅}` sees `ι` trivially, `E^{∅,(1ⁿ)}` by `(-1)ⁿ`.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem bipartitionRep_primeInv (k : Type*) [CommRing k] (α β : YoungDiagram)
    (f : Representation.coindV (hyperoctahedralGroup.prodEmbedding _ _)
      (hyperoctahedralGroup.bipartitionInducing k α β)) :
    hyperoctahedralGroup.bipartitionRep k α β (primeInv _) f = ((-1 : k) ^ β.cells.card) • f := by
  have hperm (m : ℕ) : hyperoctahedralGroup.toPerm m (primeInv m) = 1 := Perm.ext fun _ => rfl
  have hsign (m : ℕ) : hyperoctahedralGroup.signChar m (primeInv m) = (-1) ^ m := by
    have hnot : Equiv.boolNot = swap false true := Equiv.ext fun b => by cases b <;> decide
    have : (primeInv m).1 = Equiv.prodCongrRight fun _ => Equiv.boolNot := Equiv.ext fun _ => rfl
    show Perm.sign (primeInv m).1 = _
    rw [this, Perm.sign_prodCongrRight, hnot, Perm.sign_swap (by decide), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hρ : hyperoctahedralGroup.bipartitionInducing k α β (primeInv _, primeInv _) =
      ((-1 : k) ^ β.cells.card) • 1 := TensorProduct.ext' fun x y => by
    simp [hyperoctahedralGroup.bipartitionInducing, Representation.scaleAction, hperm, hsign]
  apply Subtype.ext; funext h₁
  show f.1 (h₁ * primeInv _) = ((-1 : k) ^ β.cells.card) • f.1 h₁
  rw [show h₁ * primeInv _ = primeInv _ * h₁ from
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 h₁.2), ← prodEmbedding_primeInv,
    (Representation.mem_coindV _ _ _).1 f.2 (primeInv _, primeInv _) h₁, hρ]
  rfl

/-- `W_k × W_l ↪ W_{k+l}` is injective.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem prodEmbedding_injective (k l : ℕ) :
    Function.Injective (hyperoctahedralGroup.prodEmbedding k l) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg Subtype.val h
  have h2 := Perm.sumCongrHom_injective (MulEquiv.injective (((sumProdDistrib _ _ _).symm.trans
    (finSumFinEquiv.prodCongr (Equiv.refl Bool))).permCongrHom) h1)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h2)) (Subtype.ext (congrArg Prod.snd h2))

/-- `W_m` is trivial when `m = 0`.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem subsingleton_of_eq_zero {m : ℕ} (hm : m = 0) : Subsingleton (hyperoctahedralGroup m) := by
  subst hm; exact hyperoctahedralGroup.subsingleton_zero

/-- `W_k × W_l ↪ W_{k+l}` is onto when `k = 0` or `l = 0`.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem prodEmbedding_surjective (k l : ℕ) (h : k = 0 ∨ l = 0) :
    Function.Surjective (hyperoctahedralGroup.prodEmbedding k l) := by
  refine ((prodEmbedding_injective k l).bijective_of_nat_card_le ?_).surjective
  have hW (m : ℕ) (hm : m = 0) : Nat.card (hyperoctahedralGroup m) = 1 :=
    haveI := subsingleton_of_eq_zero hm; Nat.card_of_subsingleton 1
  rw [Nat.card_prod]
  rcases h with rfl | rfl
  · rw [hW 0 rfl, one_mul, zero_add]
  · rw [hW 0 rfl, mul_one, add_zero]

/-- The inducing module is `π_α ⊠ (π_β ⊗ χ_{|β|})` on pure tensors.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem bipartitionInducing_tmul (k : Type*) [CommRing k] (α β : YoungDiagram)
    (a : hyperoctahedralGroup α.cells.card) (b : hyperoctahedralGroup β.cells.card)
    (x : (α.spechtSubrep k).toSubmodule) (y : (β.spechtSubrep k).toSubmodule) :
    hyperoctahedralGroup.bipartitionInducing k α β (a, b) (x ⊗ₜ y) =
      (α.spechtSubrep k).toRepresentation (hyperoctahedralGroup.toPerm _ a) x ⊗ₜ
        (((hyperoctahedralGroup.signChar _ b : ℤ) : k) •
          (β.spechtSubrep k).toRepresentation (hyperoctahedralGroup.toPerm _ b) y) := by
  simp [hyperoctahedralGroup.bipartitionInducing, Representation.scaleAction]

/-- If `W_{|α|} × W_{|β|} ↪ W_n` is onto and `(a, b)` acts on the inducing module by the scalar
`c(a, b)`, `c` a character of `W_n`, then `W_n` acts on `E^{α,β}` by `c`.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem bipartitionRep_eq_smul (k : Type*) [CommRing k] (α β : YoungDiagram)
    (c : hyperoctahedralGroup (α.cells.card + β.cells.card) →* ℤˣ)
    (hs : Function.Surjective (hyperoctahedralGroup.prodEmbedding α.cells.card β.cells.card))
    (hρ : ∀ p, hyperoctahedralGroup.bipartitionInducing k α β p =
      ((c (hyperoctahedralGroup.prodEmbedding _ _ p) : ℤ) : k) • 1)
    (σ : hyperoctahedralGroup (α.cells.card + β.cells.card))
    (f : Representation.coindV (hyperoctahedralGroup.prodEmbedding _ _)
      (hyperoctahedralGroup.bipartitionInducing k α β)) :
    hyperoctahedralGroup.bipartitionRep k α β σ f = ((c σ : ℤ) : k) • f := by
  apply Subtype.ext; funext h₁
  show f.1 (h₁ * σ) = ((c σ : ℤ) : k) • f.1 h₁
  obtain ⟨p, hp⟩ := hs (h₁ * σ * h₁⁻¹)
  have hh : h₁ * σ = hyperoctahedralGroup.prodEmbedding _ _ p * h₁ := by rw [hp]; group
  rw [hh, (Representation.mem_coindV _ _ _).1 f.2 p h₁, hρ, hp, map_mul, map_mul, map_inv,
    mul_inv_cancel_comm]
  rfl

/-- `E^{(n),∅}` is the unit representation (this is also the degenerate case `β = ∅`).
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem bipartitionRep_row_bot (k : Type*) [CommRing k] (n : ℕ)
    (σ : hyperoctahedralGroup ((rowDiagram n).cells.card + (⊥ : YoungDiagram).cells.card))
    (f : Representation.coindV (hyperoctahedralGroup.prodEmbedding _ _)
      (hyperoctahedralGroup.bipartitionInducing k (rowDiagram n) ⊥)) :
    hyperoctahedralGroup.bipartitionRep k (rowDiagram n) ⊥ σ f = f := by
  have h := bipartitionRep_eq_smul k (rowDiagram n) ⊥ 1
    (prodEmbedding_surjective _ _ (Or.inr (by simp))) (fun ⟨a, b⟩ => ?_) σ f
  · simpa only [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul] using h
  have := subsingleton_of_eq_zero (m := (⊥ : YoungDiagram).cells.card) (by simp)
  obtain rfl : b = 1 := Subsingleton.elim _ _
  refine TensorProduct.ext' fun x y => ?_
  rw [bipartitionInducing_tmul, map_one, map_one, map_one, Units.val_one, Int.cast_one, one_smul,
    Module.End.one_apply, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul,
    Module.End.one_apply]
  exact congrArg (· ⊗ₜ[k] y) (Subtype.ext (spechtModule_row_trivial k n _ x.1 x.2))

/-- `χ_{k+l}(σ, τ) = χ_k(σ) χ_l(τ)` on `W_k × W_l`.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem signChar_prodEmbedding (k l : ℕ) (a : hyperoctahedralGroup k)
    (b : hyperoctahedralGroup l) :
    hyperoctahedralGroup.signChar _ (hyperoctahedralGroup.prodEmbedding k l (a, b)) =
      hyperoctahedralGroup.signChar k a * hyperoctahedralGroup.signChar l b := by
  show Perm.sign (((sumProdDistrib _ _ _).symm.trans
    (finSumFinEquiv.prodCongr (Equiv.refl Bool))).permCongr (Perm.sumCongr a.1 b.1)) = _
  rw [Perm.sign_permCongr, Perm.sign_sumCongr]
  rfl

/-- `sgn ∘ (W_{k+l} → S_{k+l})` restricts to the product of the two signs on `W_k × W_l`.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem sign_toPerm_prodEmbedding (k l : ℕ) (a : hyperoctahedralGroup k)
    (b : hyperoctahedralGroup l) :
    Perm.sign (hyperoctahedralGroup.toPerm _ (hyperoctahedralGroup.prodEmbedding k l (a, b))) =
      Perm.sign (hyperoctahedralGroup.toPerm k a) *
        Perm.sign (hyperoctahedralGroup.toPerm l b) := by
  have : hyperoctahedralGroup.toPerm _ (hyperoctahedralGroup.prodEmbedding k l (a, b)) =
      finSumFinEquiv.permCongr (Perm.sumCongr (hyperoctahedralGroup.toPerm k a)
        (hyperoctahedralGroup.toPerm l b)) := by
    ext i : 1
    induction i using Fin.addCases <;>
      simp [hyperoctahedralGroup.toPerm, hyperoctahedralGroup.prodEmbedding, permCongr_apply]
  rw [this, Perm.sign_permCongr, Perm.sign_sumCongr]

/-- `Wₙ` acts on `E^{∅,(1ⁿ)}` by the character `σ ↦ sgn(σ̄) χₙ(σ)`, `σ̄` the image of `σ`
in `Sₙ`. Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem bipartitionRep_bot_column (k : Type*) [CommRing k] (n : ℕ)
    (σ : hyperoctahedralGroup
      ((⊥ : YoungDiagram).cells.card + (rowDiagram n).transpose.cells.card))
    (f : Representation.coindV (hyperoctahedralGroup.prodEmbedding _ _)
      (hyperoctahedralGroup.bipartitionInducing k ⊥ (rowDiagram n).transpose)) :
    hyperoctahedralGroup.bipartitionRep k ⊥ (rowDiagram n).transpose σ f =
      (((Perm.sign (hyperoctahedralGroup.toPerm _ σ) * hyperoctahedralGroup.signChar _ σ : ℤˣ) :
        ℤ) : k) • f := by
  have key := bipartitionRep_eq_smul k ⊥ _
    (Perm.sign.comp (hyperoctahedralGroup.toPerm _) * hyperoctahedralGroup.signChar _)
    (prodEmbedding_surjective _ _ (Or.inl (by simp))) ?_ σ f
  · rw [key, MonoidHom.mul_apply, MonoidHom.comp_apply]
  rintro ⟨a, b⟩
  have := subsingleton_of_eq_zero (m := (⊥ : YoungDiagram).cells.card) (by simp)
  obtain rfl : a = 1 := Subsingleton.elim _ _
  refine TensorProduct.ext' fun x y => ?_
  have hy : (YoungDiagram.spechtSubrep k (rowDiagram n).transpose).toRepresentation
      (hyperoctahedralGroup.toPerm _ b) y = (Perm.sign (hyperoctahedralGroup.toPerm _ b) : ℤ) • y :=
    Subtype.ext (spechtModule_column_sign k n _ y.1 y.2)
  rw [bipartitionInducing_tmul, hy, MonoidHom.mul_apply, MonoidHom.comp_apply,
    sign_toPerm_prodEmbedding, signChar_prodEmbedding]
  simp only [map_one, one_mul, LinearMap.smul_apply, Module.End.one_apply]
  rw [← Int.cast_smul_eq_zsmul k, smul_smul, TensorProduct.tmul_smul, Units.val_mul, Int.cast_mul,
    mul_comm]

/-- If `W_{|α|} × W_{|β|} ↪ W_n` is onto, `f ↦ f 1` is a linear equivalence from `E^{α,β}` onto
`π_α ⊗ π_β`. Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem nonempty_coindV_equiv_of_surjective (k : Type*) [CommRing k] (α β : YoungDiagram)
    (hs : Function.Surjective (hyperoctahedralGroup.prodEmbedding α.cells.card β.cells.card)) :
    Nonempty (Representation.coindV (hyperoctahedralGroup.prodEmbedding _ _)
      (hyperoctahedralGroup.bipartitionInducing k α β) ≃ₗ[k]
        ((α.spechtSubrep k).toSubmodule ⊗[k] (β.spechtSubrep k).toSubmodule)) := by
  set φ := hyperoctahedralGroup.prodEmbedding α.cells.card β.cells.card
  set ρ := hyperoctahedralGroup.bipartitionInducing k α β
  let L : Representation.coindV φ ρ →ₗ[k] _ :=
    (LinearMap.proj 1).comp (Representation.coindV φ ρ).subtype
  choose s hsφ using hs
  have hsmul (p h) : s (φ p * h) = p * s h :=
    prodEmbedding_injective _ _ (by rw [hsφ, map_mul, hsφ])
  have hs1 : s 1 = 1 := prodEmbedding_injective _ _ (by rw [hsφ, map_one])
  refine ⟨LinearEquiv.ofBijective L ⟨fun f g hfg => ?_, fun v => ?_⟩⟩
  · apply Subtype.ext; funext h
    rw [← hsφ h, ← mul_one (φ (s h)), (Representation.mem_coindV _ _ _).1 f.2,
      (Representation.mem_coindV _ _ _).1 g.2]
    exact congrArg _ hfg
  · refine ⟨⟨fun h => ρ (s h) v, fun p h => ?_⟩, ?_⟩
    · simp only [hsmul, map_mul, Module.End.mul_apply]
    · show ρ (s 1) v = v
      rw [hs1, map_one, Module.End.one_apply]

/-- Test (dimension): `E^{(n),∅}` is one-dimensional over a field; in particular it is nonzero.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem finrank_bipartitionRep_row_bot (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (Representation.coindV (hyperoctahedralGroup.prodEmbedding _ _)
      (hyperoctahedralGroup.bipartitionInducing K (rowDiagram n) ⊥)) = 1 := by
  obtain ⟨e⟩ := nonempty_coindV_equiv_of_surjective K (rowDiagram n) ⊥
    (prodEmbedding_surjective _ _ (Or.inr (by simp)))
  rw [e.finrank_eq, Module.finrank_tensorProduct, finrank_spechtModule_bot,
    finrank_spechtModule_of_mem_span K _ fun σ t => by
      rw [spechtModule_row_trivial K n σ _ (Submodule.subset_span ⟨t, rfl⟩)]
      exact Submodule.mem_span_singleton_self _]

/-- Test (dimension): `E^{∅,(1ⁿ)}` is one-dimensional over a field; in particular it is nonzero.
Catalogue: rt-con-simple-wn-modules-e-indexed-pairs-partitions. -/
theorem finrank_bipartitionRep_bot_column (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (Representation.coindV (hyperoctahedralGroup.prodEmbedding _ _)
      (hyperoctahedralGroup.bipartitionInducing K ⊥ (rowDiagram n).transpose)) = 1 := by
  obtain ⟨e⟩ := nonempty_coindV_equiv_of_surjective K ⊥ (rowDiagram n).transpose
    (prodEmbedding_surjective _ _ (Or.inl (by simp)))
  rw [e.finrank_eq, Module.finrank_tensorProduct, finrank_spechtModule_bot,
    finrank_spechtModule_of_mem_span K _ fun σ t => by
      rw [spechtModule_column_sign K n σ _ (Submodule.subset_span ⟨t, rfl⟩)]
      exact zsmul_mem (Submodule.mem_span_singleton_self _) _]

/-- The diagram `(1,1)`. Catalogue: rt-con-rational-functions-h-g. -/
abbrev yd11 : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
/-- The diagram `(1)`. Catalogue: rt-con-rational-functions-h-g. -/
abbrev yd1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

/-- Degenerate: `H_∅ = 1`. Catalogue: rt-con-rational-functions-h-g. -/
theorem lusztigH_bot : YoungDiagram.lusztigH ⊥ = 1 := by
  simp [YoungDiagram.lusztigH, YoungDiagram.rowLen_eq_card, YoungDiagram.row]

/-- `H_{(1,1)}(q) = q⁻¹(1 + q)`, whereas `H_{(2)}(q) = 1 + q`: the sign representation of
`S₂` and the unit representation have different values.
Catalogue: rt-con-rational-functions-h-g. -/
theorem lusztigH_11 : YoungDiagram.lusztigH yd11 =
    LaurentPolynomial.T (-2) * (1 + LaurentPolynomial.T 2) := by
  have hc : yd11.cells = {(0, 0), (1, 0)} := by decide
  have r0 : yd11.rowLen 0 = 1 := by rw [YoungDiagram.rowLen_eq_card]; decide
  have r1 : yd11.rowLen 1 = 1 := by rw [YoungDiagram.rowLen_eq_card]; decide
  have c0 : yd11.colLen 0 = 2 := by rw [YoungDiagram.colLen_eq_card]; decide
  rw [YoungDiagram.lusztigH, hc, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp [r0, r1, c0, Finset.sum_range_succ]

namespace AdditionalLemmas.LusztigSchurElement

open LaurentPolynomial

/-- A sum over the cells of a diagram, column by column. -/
theorem sum_cells_eq_sum_colLen {M : Type*} [AddCommMonoid M] (α : YoungDiagram)
    (f : ℕ × ℕ → M) : ∑ c ∈ α.cells, f c =
      ∑ j ∈ Finset.range (α.rowLen 0), ∑ i ∈ Finset.range (α.colLen j), f (i, j) :=
  Finset.sum_finset_product_right _ _ _ fun c => by
    rw [YoungDiagram.mem_cells, Finset.mem_range, Finset.mem_range,
      ← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_colLen]
    exact ⟨fun h => ⟨α.up_left_mem (Nat.zero_le _) le_rfl h, h⟩, And.right⟩

/-- The legs of the cells of `α` have total length `Σⱼ C(α'ⱼ,2)`. -/
theorem sum_leg (α : YoungDiagram) : ∑ c ∈ α.cells, (α.colLen c.2 - 1 - c.1) =
    ∑ j ∈ Finset.range (α.rowLen 0), (α.colLen j).choose 2 := by
  rw [sum_cells_eq_sum_colLen]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_reflect (fun i => i), Finset.sum_range_id, Nat.choose_two_right]

/-- The arms of the cells of `α` have total length `Σᵢ C(αᵢ,2)`. -/
theorem sum_arm (α : YoungDiagram) : ∑ c ∈ α.cells, (α.rowLen c.1 - 1 - c.2) =
    ∑ i ∈ Finset.range (α.colLen 0), (α.rowLen i).choose 2 := by
  have h := sum_leg α.transpose
  simp only [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose] at h
  rw [← h]
  exact Finset.sum_bij' (fun c _ => c.swap) (fun c _ => c.swap)
    (fun c hc => by simpa using hc) (fun c hc => by simpa using hc) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

/-- The hook polynomial `(q^h - 1)/(q - 1)` at `q⁻¹` is `q^{-(h-1)}` times itself. -/
theorem invert_sum_T (h : ℕ) :
    LaurentPolynomial.invert (∑ m ∈ Finset.range h, T (R := ℤ) (2 * (m : ℤ))) =
      T (-2 * ((h - 1 : ℕ) : ℤ)) * ∑ m ∈ Finset.range h, T (2 * (m : ℤ)) := by
  rw [map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [invert_T, ← T_add]
  congr 1
  have := Finset.mem_range.1 hm
  push_cast [Nat.cast_sub (by omega : m ≤ h - 1)]
  ring

/-- Duality: `H_{α'}(q) = H_α(q⁻¹)`, `α'` the dual partition. -/
theorem lusztigH_transpose (α : YoungDiagram) :
    α.transpose.lusztigH = LaurentPolynomial.invert α.lusztigH := by
  have hook (c : ℕ × ℕ) (hc : c ∈ α.cells) :
      α.rowLen c.1 - c.2 + (α.colLen c.2 - c.1) - 1 - 1 =
        (α.rowLen c.1 - 1 - c.2) + (α.colLen c.2 - 1 - c.1) := by
    have h₁ := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells c).1 hc)
    have h₂ := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells c).1 hc)
    omega
  have hswap : ∏ c ∈ α.transpose.cells, ∑ m ∈ Finset.range
        (α.transpose.rowLen c.1 - c.2 + (α.transpose.colLen c.2 - c.1) - 1),
        T (R := ℤ) (2 * (m : ℤ)) =
      ∏ c ∈ α.cells, ∑ m ∈ Finset.range (α.rowLen c.1 - c.2 + (α.colLen c.2 - c.1) - 1),
        T (2 * (m : ℤ)) :=
    Finset.prod_bij' (fun c _ => c.swap) (fun c _ => c.swap)
      (fun c hc => by simpa using hc) (fun c hc => by simpa using hc) (fun _ _ => rfl)
      (fun _ _ => rfl) fun c _ => by
        simp only [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose, Prod.fst_swap,
          Prod.snd_swap, Nat.add_comm]
  rw [YoungDiagram.lusztigH, YoungDiagram.lusztigH, hswap, map_mul, invert_T, map_prod,
    Finset.prod_congr rfl fun c _ => invert_sum_T _, Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  have hT (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ) :
      ∏ c ∈ s, T (R := ℤ) (f c) = T (∑ c ∈ s, f c) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons c s hc ih => rw [Finset.prod_cons, Finset.sum_cons, T_add, ih]
  have key := Finset.sum_congr rfl hook
  rw [Finset.sum_add_distrib, sum_arm, sum_leg] at key
  rw [hT, ← T_add, ← Finset.mul_sum, ← Nat.cast_sum α.cells, key]
  simp only [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]
  push_cast
  congr 1
  ring

/-- For the unit representation of `Sₙ`, `H_{(n)}(q) = ∏_{i ≤ n} (q^i - 1)/(q - 1)`, the Poincaré
polynomial of `Sₙ`, with no power of `q` in front. -/
theorem lusztigH_row (n : ℕ) : (rowDiagram n).lusztigH =
    ∏ i ∈ Finset.range n, ∑ m ∈ Finset.range (i + 1), T (2 * (m : ℤ)) := by
  have hmem (c : ℕ × ℕ) : c ∈ rowDiagram n ↔ c.1 = 0 ∧ c.2 < n := by
    obtain ⟨i, j⟩ := c
    rw [YoungDiagram.mem_ofRowLens]
    constructor
    · rintro ⟨hi, hj⟩
      obtain rfl : i = 0 := by simpa using hi
      exact ⟨rfl, hj⟩
    · rintro ⟨rfl, hj⟩
      exact ⟨Nat.zero_lt_one, hj⟩
  have hr : (rowDiagram n).rowLen 0 = n :=
    eq_of_forall_lt_iff fun j => by rw [← YoungDiagram.mem_iff_lt_rowLen, hmem]; simp
  have hc (j : ℕ) (hj : j < n) : (rowDiagram n).colLen j = 1 :=
    eq_of_forall_lt_iff fun i => by rw [← YoungDiagram.mem_iff_lt_colLen, hmem]; simp [hj]
  rw [YoungDiagram.lusztigH, hr, Finset.sum_eq_zero fun j hj => by
    rw [hc j (Finset.mem_range.1 hj)]; rfl, mul_zero, T_zero, one_mul,
    ← Finset.prod_range_reflect]
  refine (Finset.prod_bij' (fun j _ => (0, j)) (fun c _ => c.2)
    (fun j hj => (YoungDiagram.mem_cells _).2 ((hmem _).2 ⟨rfl, Finset.mem_range.1 hj⟩))
    (fun c h => Finset.mem_range.2 ((hmem c).1 ((YoungDiagram.mem_cells _).1 h)).2)
    (fun _ _ => rfl)
    (fun c h => Prod.ext ((hmem c).1 ((YoungDiagram.mem_cells _).1 h)).1.symm rfl)
    fun j hj => ?_).symm
  have hj := Finset.mem_range.1 hj
  rw [hr, hc j hj]
  congr 2
  omega

/-- The diagram `(2,1)`. -/
abbrev yd21 : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

/-- `H_{(2,1)}(q) = q⁻¹(1 + q + q²)`. -/
theorem lusztigH_21 : yd21.lusztigH = T (-2) * (1 + T 2 + T 4) := by
  have hc : yd21.cells = {(0, 0), (0, 1), (1, 0)} := by decide
  have r0 : yd21.rowLen 0 = 2 := by rw [YoungDiagram.rowLen_eq_card]; decide
  have r1 : yd21.rowLen 1 = 1 := by rw [YoungDiagram.rowLen_eq_card]; decide
  have c0 : yd21.colLen 0 = 2 := by rw [YoungDiagram.colLen_eq_card]; decide
  have c1 : yd21.colLen 1 = 1 := by rw [YoungDiagram.colLen_eq_card]; decide
  rw [YoungDiagram.lusztigH, hc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp [r0, r1, c0, c1, Finset.sum_range_succ]

/-- The values of the simple modules `E` of the Hecke algebra of `S₂` satisfy `Σ_E dim E / H_E = 1`,
the value at `1` of the trace form (Lusztig, 19.2); here without denominators. -/
theorem lusztigH_trace_two : (rowDiagram 2).lusztigH + YoungDiagram.lusztigH yd11 =
    (rowDiagram 2).lusztigH * YoungDiagram.lusztigH yd11 := by
  have h : T (R := ℤ) 2 * T (-2) = 1 := by rw [← T_add]; simp
  rw [lusztigH_row, lusztigH_11]
  simp only [Finset.prod_range_succ, Finset.sum_range_succ]
  norm_num
  linear_combination (-1 - T 2) * h

/-- The same identity for `S₃`: `1/H_{(3)} + 2/H_{(2,1)} + 1/H_{(1,1,1)} = 1`, without
denominators. -/
theorem lusztigH_trace_three :
    yd21.lusztigH * (rowDiagram 3).transpose.lusztigH +
        2 * ((rowDiagram 3).lusztigH * (rowDiagram 3).transpose.lusztigH) +
        (rowDiagram 3).lusztigH * yd21.lusztigH =
      (rowDiagram 3).lusztigH * yd21.lusztigH * (rowDiagram 3).transpose.lusztigH := by
  have h : T (R := ℤ) 2 * T (-2) = 1 := by rw [← T_add]; simp
  have h4 : T (R := ℤ) 4 = T 2 * T 2 := by rw [← T_add]; norm_num
  have h4' : T (R := ℤ) (-4) = T (-2) * T (-2) := by rw [← T_add]; norm_num
  have e₃ : (rowDiagram 3).lusztigH = (1 + T 2) * (1 + T 2 + T 2 * T 2) := by
    simp only [lusztigH_row, Finset.prod_range_succ, Finset.sum_range_succ]
    norm_num [h4]
  have e₁ : (rowDiagram 3).transpose.lusztigH =
      (1 + T (-2)) * (1 + T (-2) + T (-2) * T (-2)) := by
    simp only [lusztigH_transpose, lusztigH_row, Finset.prod_range_succ, Finset.sum_range_succ]
    norm_num [h4']
  have e₂ : yd21.lusztigH = T (-2) + 1 + T 2 := by
    rw [lusztigH_21, h4]
    linear_combination (1 + T 2) * h
  rw [e₁, e₂, e₃]
  generalize T (R := ℤ) 2 = x at h ⊢
  generalize T (R := ℤ) (-2) = y at h ⊢
  linear_combination (-3 - 5 * y - 4 * y ^ 2 - 2 * y ^ 3 - 5 * x - 7 * x * y - 5 * x * y ^ 2 -
    2 * x * y ^ 3 - 4 * x ^ 2 - 5 * x ^ 2 * y - 3 * x ^ 2 * y ^ 2 - x ^ 2 * y ^ 3 - 2 * x ^ 3 -
    2 * x ^ 3 * y - x ^ 3 * y ^ 2) * h

end AdditionalLemmas.LusztigSchurElement

/-- `G_{(1),∅}(q,y) = y + 1`. Catalogue: rt-con-rational-functions-h-g. -/
theorem lusztigG_1_bot : YoungDiagram.lusztigG yd1 ⊥ = Polynomial.X + 1 := by
  have hc : yd1.cells = {(0, 0)} := by decide
  have r0 : yd1.rowLen 0 = 1 := by rw [YoungDiagram.rowLen_eq_card]; decide
  rw [YoungDiagram.lusztigG, hc, Finset.prod_singleton]
  simp [r0, YoungDiagram.colLen_eq_card, YoungDiagram.col]

/-- `G_{(1),(1)}(q,y) = q^{-1/2}(q y + 1)`. Catalogue: rt-con-rational-functions-h-g. -/
theorem lusztigG_1_1 : YoungDiagram.lusztigG yd1 yd1 =
    Polynomial.C (LaurentPolynomial.T (-1)) *
      (Polynomial.C (LaurentPolynomial.T 2) * Polynomial.X + 1) := by
  have hc : yd1.cells = {(0, 0)} := by decide
  have r0 : yd1.rowLen 0 = 1 := by rw [YoungDiagram.rowLen_eq_card]; decide
  have c0 : yd1.colLen 0 = 1 := by rw [YoungDiagram.colLen_eq_card]; decide
  rw [YoungDiagram.lusztigG, hc, Finset.prod_singleton]
  simp [r0, c0]

/-- `(1, -1) ∈ G̃` acts trivially on `𝔤` (it acts through `t²`).
Catalogue: rt-con-group-g-g-g-m-squaring-map-action-g. -/
theorem tildeAction_one_neg_one {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] (ρ : Representation R G V) : ρ.tildeAction (1, -1) = 1 := by
  simp [Representation.tildeAction, Representation.scaleAction, Representation.squaringMap]

/-- `(1, 2) ∈ G̃(ℚ)` acts on the trivial line by `4`.
Catalogue: rt-con-group-g-g-g-m-squaring-map-action-g. -/
theorem tildeAction_two : (Representation.trivial ℚ Unit ℚ).tildeAction
    (1, Units.mk0 2 two_ne_zero) 1 = 4 := by
  simp [Representation.tildeAction, Representation.scaleAction, Representation.squaringMap]
  norm_num

/-- Non-instance: `G̃ → G × 𝔾ₘ` is not injective (`(1, -1) ↦ (1, 1)`).
Catalogue: rt-con-group-g-g-g-m-squaring-map-action-g. -/
theorem squaringMap_not_injective : ¬ Function.Injective (Representation.squaringMap Unit ℚ) := by
  intro h
  have := congrArg (fun p : Unit × ℚˣ => ((p.2 : ℚˣ) : ℚ))
    (@h (1, -1) (1, 1) (by simp [Representation.squaringMap]))
  norm_num at this

end
