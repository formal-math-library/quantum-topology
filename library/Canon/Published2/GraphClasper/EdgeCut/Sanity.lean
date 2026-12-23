/-
Tests for the cut of an edge of a graph clasper.
-/
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Links2.Clasper.CutChord
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Published2.GraphClasper.EdgeCut

/-!
# Tests for the cut of an edge

The cut adds two leaves and one edge and changes neither the disk-leaves nor the nodes; so no graph clasper
is its own cut.  The new leaves are clasped: the core of one of them meets the disc spanned by the other in
one point.  The example is an edge between two disk-leaves, which is cut into two edges between a disk-leaf
and a leaf.
-/

namespace Published2.GraphClasper.EdgeCutSanity

open Clasper Real Set
open scoped Manifold ContDiff

section Picture

/-- **The new leaves are clasped.**  The core of one of them meets the disc spanned by the core of the other
in exactly one point. -/
theorem core_inter_disc : clasped true '' {p | p.1 = 0 ∧ ‖p.2‖ = 1} ∩
    clasped false '' {p | p.1 = 0 ∧ ‖p.2‖ ≤ 1} = {((0 : ℝ), (-1 : ℂ))} := by
  have h0 : smoothTransition (-1 + 1 / 2) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : smoothTransition (1 + 1 / 2) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hm : clasped true (0, -1) = ((0 : ℝ), (-1 : ℂ)) := by
    simp [clasped]
    norm_num
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨(0, -1), ⟨rfl, by simp⟩, hm⟩, ?_⟩)
  · rintro _ ⟨⟨p, ⟨hp, hp1⟩, rfl⟩, q, ⟨hq, hq1⟩, h⟩
    obtain ⟨c, hc, h2⟩ := clasped_height hp hq (congrArg Prod.snd h.symm)
    have h3 : p.2.im = 0 := by
      rw [h] at h2
      exact (mul_eq_zero.1 (left_eq_add.1 h2)).resolve_left hc.ne'
    have h4 : p.2 = p.2.re := Complex.ext rfl h3
    rw [h4, Complex.norm_real, norm_eq_abs, abs_eq zero_le_one] at hp1
    rcases hp1 with h5 | h5
    · have h6 : -(q.2.re + 4 * smoothTransition (q.2.re + 1 / 2)) = p.2.re +
          4 * smoothTransition (p.2.re + 1 / 2) := by
        simpa [clasped] using congrArg (fun x : ℝ × ℂ => x.2.re) h
      rw [h5, h1] at h6
      linarith [smoothTransition.nonneg (q.2.re + 1 / 2), (abs_le.1 ((Complex.abs_re_le_norm _).trans hq1)).1]
    · have h7 : p = (0, -1) := Prod.ext hp (by rw [h4, h5]; simp)
      rw [h7, hm]
      rfl
  · obtain ⟨x, hx, hx1⟩ : (1 : ℝ) ∈ (fun x : ℝ => x + 4 * smoothTransition (x + 1 / 2)) '' Icc (-1) 1 := by
      refine intermediate_value_Icc (by norm_num) (Continuous.continuousOn ?_) ?_
      · exact continuous_id.add (continuous_const.mul (smoothTransition.continuous.comp
          (continuous_id.add continuous_const)))
      · simp only [h0, h1]
        norm_num
    refine ⟨(0, x), ⟨rfl, by simpa using abs_le.2 hx⟩, ?_⟩
    have hx2 : (x : ℂ) + 4 * smoothTransition (x + 1 / 2) = 1 := by exact_mod_cast hx1
    refine Prod.ext ?_ ?_
    · simp [clasped]
    · simp only [clasped, Complex.ofReal_re, hx2]
      simp

/-- **The sense of the clasp.**  Over points with positive imaginary part, the leaf whose edge leads to the left
lies above the leaf whose edge leads to the right. -/
theorem clasped_true_lt_clasped_false {p q : ℝ × ℂ} (hp : p ∈ stdAnnulus) (hq : q ∈ stdAnnulus)
    (h : (clasped true p).2 = (clasped false q).2) (h0 : 0 < (clasped true p).2.im) :
    (clasped true p).1 < (clasped false q).1 := by
  obtain ⟨c, hc, h1⟩ := clasped_height hp.1.1 hq.1.1 h
  have h2 : (clasped true p).2.im = p.2.im := by simp [clasped]
  rw [h1]
  exact lt_add_of_pos_right _ (mul_pos hc (h2 ▸ h0))

end Picture

section Count

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The pieces of different constituents are different. -/
theorem eq_of_image_stdPiece_eq {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn}
    (hc : χ c '' stdPiece c = χ c' '' stdPiece c') : c = c' := by
  have h1 : ((0 : ℝ), (-1 : ℂ)) ∈ stdAnnulus := by
    refine ⟨⟨rfl, by norm_num, fun k => ?_⟩, by norm_num⟩
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, norm_slotDir]
    norm_num
  have h2 : ((0 : ℝ), (-1 : ℂ)) ∈ stdPiece c := by
    rcases c with l | d | v
    · exact h1
    · exact h1.1
    · exact h1.1
  obtain ⟨p, hp, hpc⟩ := hc ▸ mem_image_of_mem (χ c) h2
  rcases (h.2.2.2.2.2.2.1 c c' _ p (stdPiece_subset_chartDomain c h2)
    (stdPiece_subset_chartDomain c' hp)).1 hpc.symm with h3 | ⟨x, y, -, -, -, -, q, hq, h4, -⟩
  · exact h3.1
  · have h5 : ‖q.2‖ = 1 := by
      have h6 := congrArg (fun x : ℝ × ℂ => ‖x.2‖) h4
      simp only [slotRot, norm_mul, norm_slotDir, norm_neg, norm_one, one_mul] at h6
      exact h6.symm
    linarith [hq.2.1, Complex.re_le_norm q.2]

theorem ends_card (G : Clasper.GraphClasper o γ) :
    2 * G.numEdges = G.numLeaves + G.numDiskLeaves + 3 * G.numNodes := by
  obtain ⟨ends, -⟩ := G.exists_atlas'
  have h := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

/-- The leaves, the disk-leaves and the nodes of a graph clasper are listed without repetition. -/
theorem injective_pieces (G : Clasper.GraphClasper o γ) :
    Function.Injective G.leaf ∧ Function.Injective G.diskLeaf ∧ Function.Injective G.node := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  refine ⟨fun l l' hl => ?_, fun d d' hd => ?_, fun v v' hv => ?_⟩
  · rw [h.2.2.1 l, h.2.2.1 l'] at hl
    exact Sum.inl_injective (eq_of_image_stdPiece_eq h hl)
  · rw [h.2.2.2.1 d, h.2.2.2.1 d'] at hd
    exact Sum.inl_injective (Sum.inr_injective (eq_of_image_stdPiece_eq h hd))
  · rw [h.2.2.2.2.1 v, h.2.2.2.2.1 v'] at hv
    exact Sum.inr_injective (Sum.inr_injective (eq_of_image_stdPiece_eq h hv))

omit [TopologicalSpace M] in
theorem ncard_range_fin {n : ℕ} {A : Fin n → Set M} (hA : Function.Injective A) :
    (range A).ncard = n := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hA, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The clasped leaves and their edges lie in the box. -/
theorem clasped_mem_cutBox (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdAnnulus ∪ stdBand) :
    clasped b p ∈ cutBox := by
  have h1 : p.1 = 0 ∧ -3 < p.2.re ∧ p.2.re < 4 ∧ |p.2.im| < 3 := by
    rcases hp with hp | hp
    · have h2 := hp.1.2.1
      have h3 := abs_le.1 ((Complex.abs_re_le_norm p.2).trans h2)
      exact ⟨hp.1.1, by linarith, by linarith, by linarith [Complex.abs_im_le_norm p.2]⟩
    · exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  have h2 := smoothTransition.nonneg (p.2.re + 1 / 2)
  have h3 := smoothTransition.le_one (p.2.re + 1 / 2)
  refine ⟨?_, ?_, ?_⟩
  · have h4 : |(1 - smoothTransition (p.2.re + 1 / 2)) * p.2.im| ≤ |p.2.im| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h3)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    simpa [clasped, h1.1] using h4.trans_lt h1.2.2.2
  · have h4 : |p.2.re + 4 * smoothTransition (p.2.re + 1 / 2)| < 8 := abs_lt.2 (by
      constructor <;> linarith [h1.2.1, h1.2.2.1])
    cases b
    · simpa [clasped, abs_sub_comm, ← abs_neg (p.2.re + _), add_comm] using h4
    · simpa [clasped] using h4
  · cases b <;> simpa [clasped] using h1.2.2.2

variable {G G' : Clasper.GraphClasper o γ} {k : Fin G.numEdges}

/-- The cut adds two leaves and one edge, and no disk-leaf and no node. -/
theorem numLeaves_eq (h : IsEdgeCut G k G') : G'.numLeaves = G.numLeaves + 2 ∧
    G'.numDiskLeaves = G.numDiskLeaves ∧ G'.numNodes = G.numNodes ∧ G'.numEdges = G.numEdges + 1 := by
  obtain ⟨Φ, -, hinj, -, -, hG, hl, hd, hn, -⟩ := h
  obtain ⟨i1, i2, i3⟩ := injective_pieces G
  obtain ⟨j1, j2, j3⟩ := injective_pieces G'
  have h2 : G'.numDiskLeaves = G.numDiskLeaves := by
    rw [← ncard_range_fin j2, hd, ncard_range_fin i2]
  have h3 : G'.numNodes = G.numNodes := by
    rw [← ncard_range_fin j3, hn, ncard_range_fin i3]
  have h1 : G'.numLeaves = G.numLeaves + 2 := by
    have h4 : ((0 : ℝ), (-1 + Complex.I : ℂ)) ∈ stdAnnulus := by
      have h5 : ‖(-1 + Complex.I : ℂ)‖ * ‖(-1 + Complex.I : ℂ)‖ = 2 := by
        rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
        norm_num
      have h6 := norm_nonneg (-1 + Complex.I : ℂ)
      refine ⟨⟨rfl, by nlinarith, fun k => (Complex.re_le_norm _).trans ?_⟩, by nlinarith⟩
      rw [norm_mul, RCLike.norm_conj, norm_slotDir]
      nlinarith
    rw [← ncard_range_fin j1, hl, Set.ncard_union_eq, ncard_range_fin i1, Bool.range_eq, Set.ncard_pair]
    · intro h5
      obtain ⟨q, hq, hq'⟩ := h5 ▸ mem_image_of_mem (Φ ∘ clasped false) h4
      have h6 := hinj (clasped_mem_cutBox true (Or.inl hq)) (clasped_mem_cutBox false (Or.inl h4)) hq'
      have h7 : ∀ p ∈ stdAnnulus, -3 < p.2.re := fun p hp => by
        linarith [(abs_le.1 ((Complex.abs_re_le_norm p.2).trans hp.1.2.1)).1]
      exact clasped_true_ne_clasped_false hq.1.1 rfl (h7 q hq) (h7 _ h4) hq.2 h4.2 h6
    · rw [disjoint_left]
      rintro _ ⟨l, rfl⟩ ⟨b, hb⟩
      have h5 : Φ (clasped b (0, -1 + Complex.I)) ∈ G.carrier :=
        G.leaf_subset_carrier l (hb ▸ mem_image_of_mem (Φ ∘ clasped b) h4)
      have h6 : smoothTransition ((-1 + Complex.I : ℂ).re + 1 / 2) = 0 :=
        smoothTransition.zero_of_nonpos (by norm_num)
      have h7 := hG _ ⟨clasped_mem_cutBox b (Or.inl h4), ?_⟩ h5
      · have h8 := h7.1
        simp only [clasped, h6] at h8
        norm_num at h8
      · simp only [clasped, h6]
        cases b <;> norm_num
  have h4 := ends_card G
  have h5 := ends_card G'
  omega

/-- No graph clasper results from itself by a cut. -/
theorem not_isEdgeCut_self : ¬ IsEdgeCut G k G := fun h => by
  have := (numLeaves_eq h).1
  omega

end Count

/-- **An example of a cut.**  An edge between two disk-leaves is cut into two edges, each of them between a
disk-leaf and a leaf. -/
theorem isEdgeCut_cutChord : IsEdgeCut longChord (0 : Fin 1) cutChord := by
  obtain ⟨hl, hd, hn, he⟩ := range_cutChord
  have h0 : longChord.edge (0 : Fin 1) = longBand := range_longChord.2.2.2.le (mem_range_self (0 : Fin 1))
  refine ⟨id, contMDiff_id.contMDiffOn, Function.injective_id.injOn, fun p _ =>
    ⟨by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _,
      Manifold.Orientation.preservesAt_id _ _, notMem_empty _⟩, ?_,
    fun _ => mem_longBand_of_mem_longChord, ?_, hd, hn, ?_⟩
  · rw [image_id, h0]
  · rw [hl, range_longChord.1, empty_union]
    rfl
  · rw [he, range_longChord.2.2.2, h0, sdiff_self, empty_union]
    rfl

end Published2.GraphClasper.EdgeCutSanity
