import Canon.Lemmas.QuantumGroup.FreeOrthogonal.HaarInstances
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLGraph
import Canon.Published.FreeOrthogonal.IrreducibleSubspace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Sanity checks for the irreducible subspaces

The spaces for `k = 0, 1, 2` are computed for every matrix.  For the quantum group `SU_q(2)` the
`k`-th space has dimension `k + 1`, as for the classical group `SU(2)`.

For every parameter `F` with `F F̄` a real scalar, the `k`-th space is the orthogonal complement of
the ranges of all intertwiners into the `k`-th tensor power of the fundamental corepresentation of
`O⁺(F)` from a lower tensor power.
-/

namespace Published.FreeOrthogonal

open Function

variable {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)

/-- The trivial corepresentation. -/
theorem irreducibleDim_zero : irreducibleDim F 0 = 1 := by
  have h : irreducibleSubspace F 0 = ⊤ := eq_top_iff.2 fun v _ i => i.elim0
  rw [irreducibleDim, h, finrank_top, finrank_euclideanSpace, Fintype.card_unique]

/-- The fundamental corepresentation. -/
theorem irreducibleSubspace_one : irreducibleSubspace F 1 = ⊤ :=
  eq_top_iff.2 fun v _ i j hij => absurd hij (by omega)

theorem irreducibleDim_one : irreducibleDim F 1 = n := by
  rw [irreducibleDim, irreducibleSubspace_one, finrank_top, finrank_euclideanSpace,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]

/-- For `k = 2` the space is the orthogonal complement of `t_F = ∑ a, e_a ⊗ F e_a`. -/
theorem irreducibleSubspace_two :
    irreducibleSubspace F 2 =
      (ℂ ∙ WithLp.toLp 2 fun w : Fin 2 → Fin n => F (w 1) (w 0))ᗮ := by
  ext v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h : inner ℂ (WithLp.toLp 2 fun w : Fin 2 → Fin n => F (w 1) (w 0)) v =
      ∑ a, ∑ b, star (F b a) * v ![a, b] := by
    rw [PiLp.inner_apply, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    simp [mul_comm]
  have h' (w : Fin 2 → Fin n) (a b : Fin n) : update (update w 0 a) 1 b = ![a, b] := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  constructor
  · intro hv
    rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨c⟩⟩
    · simp
    · simpa only [h'] using hv 0 1 rfl fun _ => c
  · intro hv i j hij w
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    simpa only [h'] using hv

theorem irreducibleDim_two (hF : F ≠ 0) : irreducibleDim F 2 = n ^ 2 - 1 := by
  have ht : (WithLp.toLp 2 fun w : Fin 2 → Fin n => F (w 1) (w 0)) ≠ 0 := fun h =>
    hF (Matrix.ext fun b a => congrArg (· ![a, b]) h)
  have h := Submodule.finrank_add_finrank_orthogonal
    (ℂ ∙ WithLp.toLp 2 fun w : Fin 2 → Fin n => F (w 1) (w 0))
  rw [finrank_span_singleton ht, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ← irreducibleSubspace_two] at h
  exact Nat.eq_sub_of_add_eq' h

/-- The embedding of the fundamental corepresentation is onto. -/
theorem irreducibleEmbedding_one_surjective : Surjective (irreducibleEmbedding F 1) :=
  LinearMap.range_eq_top.1 ((range_irreducibleEmbedding F 1).trans (irreducibleSubspace_one F))

/-- For `k = 2` the image of the embedding is orthogonal to `t_F`. -/
theorem inner_irreducibleEmbedding_two (x : EuclideanSpace ℂ (Fin (irreducibleDim F 2))) :
    inner ℂ (WithLp.toLp 2 fun w : Fin 2 → Fin n => F (w 1) (w 0)) (irreducibleEmbedding F 2 x) =
      0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← irreducibleSubspace_two,
    ← range_irreducibleEmbedding]
  exact LinearMap.mem_range_self _ x

/-- A function on words in two letters that does not change when two neighbouring letters are
exchanged depends only on the number of letters `1`. -/
theorem eq_of_swap_invariant {α : Type*} {k : ℕ} {u : (Fin k → Fin 2) → α}
    (hu : ∀ i j : Fin k, (i : ℕ) + 1 = j → ∀ w, u (w ∘ Equiv.swap i j) = u w)
    {w w' : Fin k → Fin 2} (h : Fintype.card {i // w i = 1} = Fintype.card {i // w' i = 1}) :
    u w = u w' := by
  have hall (σ : Equiv.Perm (Fin k)) : ∀ w, u (w ∘ σ) = u w := by
    cases k with
    | zero => exact fun w => congrArg u (Subsingleton.elim _ _)
    | succ k =>
      have hσ : σ ∈ Submonoid.closure
          (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        trivial
      induction hσ using Submonoid.closure_induction with
      | mem σ hσ =>
        obtain ⟨i, rfl⟩ := hσ
        exact hu _ _ (by simp)
      | one => exact fun w => rfl
      | mul σ τ _ _ hσ hτ => exact fun w => (hτ (w ∘ σ)).trans (hσ w)
  have e (c : Fin 2) : Nonempty ({i // w i = c} ≃ {i // w' i = c}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    by_cases hc : c = 1
    · exact hc ▸ h
    · obtain rfl : c = 0 := by omega
      have hz (x : Fin k → Fin 2) (i : Fin k) : x i = 0 ↔ ¬ x i = 1 := by omega
      simp only [hz]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]
  have he : w' ∘ Equiv.ofFiberEquiv (fun c => (e c).some) = w :=
    funext fun i => Equiv.ofFiberEquiv_map _ i
  rw [← he, hall]

/-- For `SU_q(2)` the `k`-th irreducible corepresentation has dimension `k + 1`. -/
theorem irreducibleDim_suq {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    irreducibleDim !![0, 1; -(q : ℂ)⁻¹, 0] k = k + 1 := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  let g (l : Fin k) (c : Fin 2) : ℂ := if c = 1 then (q : ℂ) ^ (l : ℕ) else 1
  have hg (l c) : g l c ≠ 0 := by
    by_cases hc : c = 1 <;> simp [g, hc, hq']
  let W (w : Fin k → Fin 2) : ℂ := ∏ l, g l (w l)
  have hW (w : Fin k → Fin 2) {i j : Fin k} (hij : (i : ℕ) + 1 = j) :
      W (update (update w i 1) j 0) = (q : ℂ)⁻¹ * W (update (update w i 0) j 1) := by
    have hne : i ∈ Finset.univ \ {j} := by simp [Fin.ext_iff]; omega
    simp only [W, apply_update g, Finset.prod_update_of_mem (Finset.mem_univ j),
      Finset.prod_update_of_mem hne]
    simp only [g, ← hij, pow_succ, if_true, zero_ne_one, if_false]
    field_simp
  have hswap (w : Fin k → Fin 2) {i j : Fin k} (hij : (i : ℕ) + 1 = j) (a b : Fin 2) :
      update (update w i a) j b ∘ Equiv.swap i j = update (update w i b) j a := by
    have hne : i ≠ j := by simp [Fin.ext_iff]; omega
    ext l
    by_cases hi : l = i
    · simp [hi, hne]
    by_cases hj : l = j
    · simp [hj, hne]
    simp [hi, hj, Equiv.swap_apply_of_ne_of_ne]
  have hmem (v : EuclideanSpace ℂ (Fin k → Fin 2)) :
      v ∈ irreducibleSubspace !![0, 1; -(q : ℂ)⁻¹, 0] k ↔ ∀ i j : Fin k, (i : ℕ) + 1 = j →
        ∀ w, v (update (update w i 1) j 0) = (q : ℂ)⁻¹ * v (update (update w i 0) j 1) := by
    rw [mem_irreducibleSubspace]
    refine forall₄_congr fun i j _ w => ?_
    simp [Fin.sum_univ_two, neg_add_eq_zero, eq_comm (a := (q : ℂ)⁻¹ * _)]
  have hWne (w) : W w ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hg l _
  let N (w : Fin k → Fin 2) : Fin (k + 1) :=
    ⟨Fintype.card {l // w l = 1},
      Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (by simp))⟩
  let T : (Fin (k + 1) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin k → Fin 2) :=
    { toFun f := WithLp.toLp 2 fun w => W w * f (N w)
      map_add' f f' := PiLp.ext fun w => mul_add _ _ _
      map_smul' c f := PiLp.ext fun w => mul_left_comm _ _ _ }
  let s (m : Fin (k + 1)) (l : Fin k) : Fin 2 := if (l : ℕ) < m then 1 else 0
  have hs (m) : N (s m) = m := by
    refine Fin.ext ?_
    simpa [N, s] using Fintype.card_fin_lt_of_le (Nat.le_of_lt_succ m.2)
  have hT : Injective T := fun f f' h => funext fun m =>
    hs m ▸ mul_left_cancel₀ (hWne (s m)) (congrArg (· (s m)) h)
  have hrange : LinearMap.range T = irreducibleSubspace !![0, 1; -(q : ℂ)⁻¹, 0] k := by
    refine le_antisymm ?_ fun v hv => ⟨fun m => v (s m) / W (s m), PiLp.ext fun w => ?_⟩
    · rintro _ ⟨f, rfl⟩
      refine (hmem _).2 fun i j hij w => ?_
      have h : N (update (update w i 1) j 0) = N (update (update w i 0) j 1) := by
        rw [← hswap w hij]
        exact Fin.ext (Fintype.card_congr ((Equiv.swap i j).subtypeEquiv
          (q := fun l => update (update w i 0) j 1 l = 1) fun _ => Iff.rfl))
      change W _ * f _ = _ * (W _ * f _)
      rw [hW w hij, h, mul_assoc]
    · change W w * (v (s (N w)) / W (s (N w))) = v w
      have hu := eq_of_swap_invariant (u := fun w => v w / W w) (w := s (N w)) (w' := w) ?_
        (congrArg Fin.val (hs (N w)))
      · rw [hu, mul_div_cancel₀ _ (hWne w)]
      · intro i j hij w
        have key : v (update (update w i 1) j 0) / W (update (update w i 1) j 0) =
            v (update (update w i 0) j 1) / W (update (update w i 0) j 1) := by
          rw [hW w hij, (hmem v).1 hv i j hij w, mul_div_mul_left _ _ (inv_ne_zero hq')]
        have hw : w = update (update w i (w i)) j (w j) := by simp
        beta_reduce
        rw [hw, hswap w hij]
        generalize w i = a, w j = b
        fin_cases a <;> fin_cases b
        exacts [rfl, key, key.symm, rfl]
  rw [irreducibleDim, ← hrange, LinearMap.finrank_range_of_inj hT, Module.finrank_pi,
    Fintype.card_fin]

section Intertwiners

open Matrix CompactMatrixQuantumGroup FreeOrth FreeOrth.CupData

variable [NeZero n]

/-- The space in terms of the contractions with a multiple of the vector `t_F`. -/
theorem mem_irreducibleSubspace_iff_killed {F : Matrix (Fin n) (Fin n) ℂ} {D : CupData n} {z : ℂ}
    (hz : z ≠ 0) (hD : D.mat = z • Fᵀ) {k : ℕ} {v : EuclideanSpace ℂ (Fin k → Fin n)} :
    v ∈ irreducibleSubspace F k ↔ Killed D (Matrix.replicateCol Unit v) := by
  rcases lt_or_ge k 2 with hk | hk
  · exact iff_of_true (fun i j hij => absurd j.2 (by omega)) (Killed.of_lt_two _ hk)
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hins (i : Fin (p + 1)) (w : Fin (p + 2) → Fin n) (a b : Fin n) :
        ins i (fun l => w (skip i l)) a b =
          update (update w ⟨i, by omega⟩ a) ⟨i + 1, by omega⟩ b := by
      funext l
      have hi := i.isLt
      simp only [ins, skip, update_apply, Fin.ext_iff]
      grind
    have key (i : Fin (p + 1)) (w : Fin (p + 2) → Fin n) :
        ((D.cupAt i)ᴴ * replicateCol Unit v) (fun l => w (skip i l)) () =
          star z * ∑ a, ∑ b, star (F b a) *
            v (update (update w ⟨i, by omega⟩ a) ⟨i + 1, by omega⟩ b) := by
      simp only [capAt_mul_apply, hins, hD, Finset.mul_sum]
      simp [mul_assoc]
    rw [killed_add_two_iff]
    constructor
    · intro hv i
      ext J u
      rw [← ins_comp_skip i J 0 0, key, hv _ _ rfl, mul_zero]
      rfl
    · rintro hv ⟨i, hi⟩ ⟨j, hj⟩ hij w
      obtain rfl : i + 1 = j := hij
      have h := key ⟨i, by omega⟩ w
      rw [hv] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (star_ne_zero.2 hz)

/-- For an admissible parameter the space consists of the vectors that are killed by the adjoint of
every intertwiner from a lower tensor power of the fundamental corepresentation. -/
theorem mem_irreducibleSubspace_iff_intertwiner {F : GL (Fin n) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c) {k : ℕ} {v : EuclideanSpace ℂ (Fin k → Fin n)} :
    v ∈ irreducibleSubspace F k ↔
      ∀ r < k, ∀ T : Matrix (Fin k → Fin n) (Fin r → Fin n) ℂ,
        T.map (algebraMap ℂ (freeOrthogonal F).carrier) *
            Matrix.of (fun w x => (List.ofFn fun i => (freeOrthogonal F).fund (w i) (x i)).prod) =
          Matrix.of (fun w x => (List.ofFn fun i => (freeOrthogonal F).fund (w i) (x i)).prod) *
            T.map (algebraMap ℂ (freeOrthogonal F).carrier) →
        Tᴴ *ᵥ v = 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    have h := F.isUnit.mul_right_eq_zero.1 (hF.trans (by simp))
    exact F.ne_zero (Matrix.ext fun i j => star_eq_zero.1 (congrFun (congrFun h i) j))
  obtain ⟨z, hz, hD⟩ := CupData.exists_ofAdmissible_mat F.1 c hc hF
  generalize CupData.ofAdmissible F.1 c hc hF = D at hD
  have hM := isTLModel_freeOrthogonal hc hz hF hD
  rw [mem_irreducibleSubspace_iff_killed hz hD]
  constructor
  · intro hv r hr T hT
    have key : ∀ a ∈ NF D D r k, a.1ᴴ * replicateCol Unit v = 0 := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨j, z, u, u', x, x', hu, hx, e, -⟩ := ha
        have hj : j ≠ k := (hx.le.trans_lt hr).ne
        have h0 := ((hu.eq_one_or_killed hv).resolve_left fun h => hj h.1).2
        rw [e, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.smul_mul,
          Matrix.mul_assoc, h0, Matrix.mul_zero, smul_zero]
      | zero => simp
      | add a b _ _ ha hb => simp [Matrix.add_mul, ha, hb]
      | smul r a _ ha => simp [ha]
    have h := key _ (TLPair.mem_NF rfl (show TLPair D D T T from hM.intertwiners_le r k hT))
    rwa [← replicateCol_mulVec, replicateCol_eq_zero] at h
  · intro hv p hp i
    have h := hv p (by omega) (castM rfl hp (D.cupAt i))
      (hM.le_intertwiners p k (TLPair.cast rfl hp (cupAt_mem_TL D i)))
    rw [← replicateCol_mulVec, h]
    rfl

end Intertwiners

end Published.FreeOrthogonal
