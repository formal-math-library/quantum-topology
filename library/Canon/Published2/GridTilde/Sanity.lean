import Canon.Grid.Complex
import Canon.Grid.Homology
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.TileSurface.AvoidingComplex
import Canon.Published2.GridTilde

/-!
# Tests for the tilde grid complex

* properties: the differential squares to zero, lowers the Maslov grading by one and keeps the
  Alexander grading (`differential_comp_self`, `differential_mem_supported`), and the corners of
  the squares with an `X`, or with an `O`, form a cycle (`differential_single_marking`);
* links: it is the part of the differential of the grid complex that is left when the variables
  are zero and the Alexander grading is kept (`differential_apply_eq_constantCoeff`), and its
  homology is the tilde version of grid homology (`nonempty_gridHomology_linearEquiv`);
* signs: a single rectangle counts with its sign (`differential_apply_of_unique`), and over the
  field with two elements the signs play no role (`differential_zmod_two`);
* examples: it vanishes for the smallest diagram of the unknot, all of whose squares carry
  markings (`differential_unknotTwo`), but not for the next one (`differential_unknotThree`).
-/

noncomputable section

namespace Published2.GridTildeSanity

open Finsupp GridTilde

variable {n : ℕ} (k : Type*) [CommRing k] (G : Grid.Diagram n) (S : Grid.SignAssignment n)

/-- The differential, in the words of the complexes of rectangles that avoid given cells. -/
private theorem differential_eq :
    differential k G S = Grid.avoidingBoundary k S.sign G.markCells := by
  classical
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, Grid.avoidingBoundary_single, differential,
    linearCombination_single, one_smul]
  refine Finset.sum_congr (Finset.filter_congr fun r _ => and_congr_right fun _ => ?_)
    fun _ _ => rfl
  exact ⟨fun h p hp => hp.elim (fun e => by rw [← h.1 p.1, e]) fun e => by rw [← h.2 p.1, e],
    fun h => ⟨fun i => h _ (Or.inl rfl), fun i => h _ (Or.inr rfl)⟩⟩

/-- The differential squares to zero. -/
theorem differential_comp_self : differential k G S ∘ₗ differential k G S = 0 := by
  rw [differential_eq]
  exact LinearMap.ext fun z => Grid.avoidingBoundary_avoidingBoundary G (S.isSignFunction k)
    (fun _ => Or.inl rfl) z

/-- The differential lowers the Maslov grading by one and keeps the Alexander grading. -/
theorem differential_mem_supported {d : ℤ} {s : G.Component → ℚ} {z : Grid.State n →₀ k}
    (hz : z ∈ supported k k {x | G.alexander x = s ∧ G.maslov x = d}) :
    differential k G S z ∈ supported k k {x | G.alexander x = s ∧ G.maslov x = d - 1} := by
  rw [differential_eq]
  exact Grid.Diagram.avoidingBoundary_mem G.containsMarks_markCells S.sign
    (C := {x | G.alexander x = s}) (C' := {x | G.alexander x = s})
    (fun r hr h => ((G.containsMarks_markCells.grading_tgt r hr).2.trans h :)) hz

/-- An empty rectangle without an `O` joins states of the same Alexander grading exactly when it
contains no `X` either. -/
private theorem alexander_eq_iff {r : Grid.EmptyRectB n}
    (hO : ∀ i, r.rect.chain (i, G.O i) = 0) :
    G.alexander r.src = G.alexander r.tgt ↔ ∀ i, r.rect.chain (i, G.X i) = 0 := by
  have key : ∀ c, G.alexander r.src c - G.alexander r.tgt c =
      ((∑ i ∈ G.columns c, r.rect.chain (i, G.X i) : ℤ) : ℚ) := fun c => by
    rw [G.alexander_src_sub_tgt]
    simp only [hO, sub_zero]
  refine ⟨fun h i => ?_, fun h => funext fun c => ?_⟩
  · have hc := key (G.comp i)
    rw [h, sub_self, eq_comm, Int.cast_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun j _ => r.rect.chain_nonneg _] at hc
    exact hc i (G.mem_columns.2 rfl)
  · have hc := key c
    rw [Finset.sum_eq_zero fun i _ => h i, Int.cast_zero] at hc
    exact sub_eq_zero.1 hc

/-- **The construction of the source.**  The matrix of the differential comes from the one of the
grid complex `C⁻(G)`: all variables are set to zero, and the entries between states of different
Alexander gradings are dropped. -/
theorem differential_apply_eq_constantCoeff (x y : Grid.State n) :
    (G.alexander x = G.alexander y → differential k G S (single x 1) y =
      MvPolynomial.constantCoeff (G.gridDifferential k S.sign (single x 1) y)) ∧
    (G.alexander x ≠ G.alexander y → differential k G S (single x 1) y = 0) := by
  classical
  have h : differential k G S (single x 1) y =
      if G.alexander x = G.alexander y then
        MvPolynomial.constantCoeff (G.gridDifferential k S.sign (single x 1) y) else 0 := by
    rw [G.gridDifferential_sign, Grid.Diagram.differential, differential]
    simp only [linearCombination_single, one_smul, finsetSum_apply, single_apply, map_sum]
    rw [← Finset.filter_filter, Finset.sum_filter]
    split_ifs with hA
    · refine Finset.sum_congr rfl fun r hr => ?_
      obtain rfl := (Finset.mem_filter.1 hr).2
      by_cases hy : r.tgt = y
      · subst hy
        rw [if_pos rfl, if_pos rfl, map_mul, map_intCast, map_prod]
        simp only [map_pow, MvPolynomial.constantCoeff_X]
        by_cases hO : ∀ i, r.rect.chain (i, G.O i) = 0
        · rw [if_pos ⟨(alexander_eq_iff G hO).1 hA, hO⟩]
          simp [hO]
        · obtain ⟨i, hi⟩ := not_forall.1 hO
          have := r.rect.chain_nonneg (i, G.O i)
          rw [if_neg fun h => hi (h.2 i), Finset.prod_eq_zero (Finset.mem_univ i)
            (zero_pow (by omega)), mul_zero]
      · simp [hy]
    · refine Finset.sum_eq_zero fun r hr => ?_
      obtain rfl := (Finset.mem_filter.1 hr).2
      by_cases hy : r.tgt = y
      · subst hy
        rw [if_neg fun h => hA ((alexander_eq_iff G h.2).2 h.1)]
      · simp [hy]
  exact ⟨fun e => by rw [h, if_pos e], fun e => by rw [h, if_neg e]⟩

/-- The homology of the complex, in each pair of gradings, is the tilde version of the grid
homology of the diagram. -/
theorem nonempty_gridHomology_linearEquiv (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S.sign Finset.univ d s ≃ₗ[k]
      Grid.cyclesModBoundaries (differential k G S)
        (supported k k {x | G.maslov x = d ∧ G.alexander x = s})
        (supported k k {x | G.maslov x = d + 1 ∧ G.alexander x = s})) := by
  rw [G.gridHomology_eq k S.sign _ (S.isSignFunction k)]
  exact G.nonempty_blockedHomology_univ_linearEquiv k S.sign d s

/-- Over the field with two elements the signs play no role. -/
theorem differential_zmod_two (S' : Grid.SignAssignment n) :
    differential (ZMod 2) G S = differential (ZMod 2) G S' := by
  have h : ∀ T : Grid.SignAssignment n, ∀ r, ((T.sign r : ℤ) : ZMod 2) = 1 := fun T r => by
    rcases Int.units_eq_one_or (T.sign r) with e | e <;> rw [e] <;> decide
  simp only [differential, h]

/-- The state whose points are the lower left corners of the squares with an `X` is a cycle: every
rectangle that leaves one of these corners contains the square.  The same holds for the `O`s. -/
theorem differential_single_marking :
    differential k G S (single G.X 1) = 0 ∧ differential k G S (single G.O 1) = 0 := by
  have h : ∀ r : Grid.EmptyRectB n, r.rect.chain (r.rect.left, r.src r.rect.left) = 1 := fun r =>
    if_pos ⟨Grid.inArc_left r.rect.left_ne_right, by
      rw [r.src_left]
      exact Grid.inArc_left r.rect.bottom_ne_top⟩
  simp only [differential, linearCombination_single, one_smul]
  refine ⟨Finset.sum_eq_zero fun r hr => ?_, Finset.sum_eq_zero fun r hr => ?_⟩
  · obtain ⟨hs, hX, -⟩ := (Finset.mem_filter.1 hr).2
    exact absurd ((hX r.rect.left).symm.trans (hs ▸ h r)) (by decide)
  · obtain ⟨hs, -, hO⟩ := (Finset.mem_filter.1 hr).2
    exact absurd ((hO r.rect.left).symm.trans (hs ▸ h r)) (by decide)

/-- **Example.**  The differential vanishes for the diagram of the unknot with two rows and two
columns, in which every square carries a marking. -/
theorem differential_unknotTwo (S : Grid.SignAssignment 2) :
    differential k ⟨1, Equiv.swap 0 1, by decide⟩ S = 0 := by
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, differential, linearCombination_single,
    one_smul, LinearMap.zero_comp, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨-, hX, hO⟩ := (Finset.mem_filter.1 hr).2
  have hc : r.rect.chain (r.rect.left, r.rect.bottom) = 1 := by
    have h : ∀ a b : Fin 2, a ≠ b → Grid.InArc a b a := by decide
    exact if_pos ⟨h _ _ r.rect.left_ne_right, h _ _ r.rect.bottom_ne_top⟩
  have h : ∀ a b : Fin 2, Equiv.swap 0 1 a = b ∨ (1 : Equiv.Perm (Fin 2)) a = b := by decide
  rcases h r.rect.left r.rect.bottom with e | e
  · exact absurd ((hX r.rect.left).symm.trans (e ▸ hc)) (by decide)
  · exact absurd ((hO r.rect.left).symm.trans (e ▸ hc)) (by decide)

/-- The matrix entry of two states joined by exactly one rectangle without an `O`, which contains
no `X` either, is the sign of this rectangle. -/
theorem differential_apply_of_unique (q : Grid.EmptyRectB n)
    (hX : ∀ i, q.rect.chain (i, G.X i) = 0) (hO : ∀ i, q.rect.chain (i, G.O i) = 0)
    (h : ∀ r : Grid.EmptyRectB n, r.src = q.src → r.tgt = q.tgt →
      (∀ i, r.rect.chain (i, G.O i) = 0) → r = q) :
    differential k G S (single q.src 1) q.tgt = ((S.sign q : ℤ) : k) := by
  rw [differential, linearCombination_single, one_smul, finsetSum_apply,
    Finset.sum_eq_single q, single_eq_same]
  · intro r hr hne
    obtain ⟨hs, -, hr⟩ := (Finset.mem_filter.1 hr).2
    exact single_eq_of_ne fun ht => hne (h r hs ht.symm hr)
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ q, rfl, hX, hO⟩) h

/-- **Example.**  For a diagram of the unknot with three rows and columns the differential is not
zero: a square without marking joins the state `i ↦ i - 1` to the state that exchanges `0` and
`2`, and their matrix entry is a sign. -/
theorem differential_unknotThree (S : Grid.SignAssignment 3) :
    IsUnit (differential ℤ ⟨1, finRotate 3, by decide⟩ S (single (finRotate 3)⁻¹ 1)
      (Equiv.swap 0 2)) := by
  have hE : Grid.EmptyAt (finRotate 3)⁻¹ 1 2 := by
    unfold Grid.EmptyAt
    decide
  obtain ⟨q, hq⟩ : ∃ q, q = Grid.EmptyRectB.ofCols (finRotate 3)⁻¹ 1 2 (by decide) hE := ⟨_, rfl⟩
  have hs : q.src = (finRotate 3)⁻¹ := by rw [hq]; rfl
  have ht : q.tgt = Equiv.swap 0 2 := by
    rw [hq]
    exact (by decide : (finRotate 3)⁻¹ * Equiv.swap 1 2 = Equiv.swap 0 2)
  have hX : ∀ i, q.rect.chain (i, finRotate 3 i) = 0 := by
    rw [hq]
    exact fun i => if_neg ((by decide : ∀ i : Fin 3, ¬ (Grid.InArc 1 2 i ∧
      Grid.InArc ((finRotate 3)⁻¹ 1) ((finRotate 3)⁻¹ 2) (finRotate 3 i))) i)
  have hO : ∀ i, q.rect.chain (i, (1 : Equiv.Perm (Fin 3)) i) = 0 := by
    rw [hq]
    exact fun i => if_neg ((by decide : ∀ i : Fin 3, ¬ (Grid.InArc 1 2 i ∧
      Grid.InArc ((finRotate 3)⁻¹ 1) ((finRotate 3)⁻¹ 2) i)) i)
  rw [← hs, ← ht, differential_apply_of_unique ℤ _ S q hX hO]
  · exact ⟨S.sign q, rfl⟩
  · intro r hr hr' hO
    rw [hs] at hr
    have h : ∀ a b : Fin 3, a ≠ b → (finRotate 3)⁻¹ * Equiv.swap a b = Equiv.swap 0 2 →
        (∀ i, ¬ (Grid.InArc a b i ∧ Grid.InArc ((finRotate 3)⁻¹ a) ((finRotate 3)⁻¹ b) i)) →
          a = 1 ∧ b = 2 := by decide
    obtain ⟨hl, hr''⟩ := h _ _ r.rect.left_ne_right (by rw [← hr, ← r.tgt_eq, hr', ht])
      fun i hi => by
        rw [← hr, r.src_left, r.src_right] at hi
        exact one_ne_zero ((if_pos hi).symm.trans (hO i))
    rw [hq]
    exact Grid.EmptyRectB.ext_cols hr hl hr''

end Published2.GridTildeSanity

end
