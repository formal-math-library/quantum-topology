/-
Welding an edge of barycentric weights.
-/
import Canon.Bridge.Proofs.Stellar.Linked
import Canon.SpineCalculus.HMoves.Proofs.Carried.Exact

/-!
# Welding weights

Weights on a complex in which an edge is starred come from weights on the complex before: half
the weight of the new vertex is given back to each end of the edge.

## Main results

* `SpineCalculus.mem_stellar_faces_iff`: starring weights stars their complex.
* `SpineCalculus.exists_weld`: weights on a starred complex come from weights on the complex.
-/

noncomputable section

open Set Manifold3
open Canon.Stellar (IsComplex starEdge verts)

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {U : Type*} [DecidableEq U]

omit [DecidableEq U] in
/-- A vertex is in a complex exactly when its singleton is a member. -/
theorem singleton_mem_iff_mem_verts {A : Set (Finset U)} (hA : IsComplex A) {x : U} :
    {x} ∈ A ↔ x ∈ verts A :=
  ⟨fun h => ⟨{x}, h, Finset.mem_singleton_self x⟩,
    fun ⟨_, hs, hx⟩ => hA.mono hs (Finset.singleton_subset_iff.2 hx)⟩

/-- The simplices of starred weights are the non-empty members of the starred complex. -/
theorem mem_stellar_faces_iff {W : Weights M U} {A : Set (Finset U)} (hA : IsComplex A)
    (hW : W.faces = {s ∈ A | s.Nonempty}) {a w c : U} (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w)
    (he : {a, w} ∈ W.faces) (hc : {c} ∉ W.faces) :
    (W.stellar haw hca hcw he hc).faces = {s ∈ starEdge a w c A | s.Nonempty} := by
  have hcA : ∀ s ∈ A, c ∉ s := fun s hs hcs => hc (hW ▸
    ⟨hA.mono hs (Finset.singleton_subset_iff.2 hcs), Finset.singleton_nonempty c⟩)
  ext s
  show s ∈ W.stellarFaces a w c ↔ _
  simp only [Weights.stellarFaces, hW, starEdge, mem_ofPred_eq]
  constructor
  · rintro (⟨⟨hs, hne⟩, hn⟩ | ⟨hcs, hn, hs, -⟩)
    · exact ⟨⟨hn, by rwa [if_neg (hcA s hs)]⟩, hne⟩
    · refine ⟨⟨fun h => hn (fun x hx => Finset.mem_erase.2 ⟨?_, h hx⟩), by rwa [if_pos hcs]⟩,
        ⟨c, hcs⟩⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hca.symm
      · exact Finset.mem_singleton.1 hx ▸ hcw.symm
  · rintro ⟨⟨hn, hs⟩, hne⟩
    split_ifs at hs with hcs
    · exact Or.inr ⟨hcs, fun h => hn (h.trans (Finset.erase_subset c s)), hs,
        ⟨a, Finset.mem_union_right _ (Finset.mem_insert_self a {w})⟩⟩
    · exact Or.inl ⟨⟨hs, hne⟩, hn⟩

/-- **Welding.** Weights whose simplices form a complex with a starred edge are the starring of
weights on the complex itself. -/
theorem exists_weld [T2Space M] {W' : Weights M U} {A : Set (Finset U)} (hA : IsComplex A)
    {a w c : U} (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w) (hc : c ∉ verts A) (he : {a, w} ∈ A)
    (hW' : W'.faces = {s ∈ starEdge a w c A | s.Nonempty}) (hfin : W'.faces.Finite) :
    ∃ (W : Weights M U) (he' : {a, w} ∈ W.faces) (hc' : {c} ∉ W.faces),
      W.faces = {s ∈ A | s.Nonempty} ∧
        ∀ x p, (W.stellar haw hca hcw he' hc').weight x p = W'.weight x p := by
  classical
  have := compactSpace_of_finite W' hfin
  set σ : U → ℝ := Weights.stellarShift a w c
  have hσc : σ c = 2 := by simp [σ, Weights.stellarShift, hca, hcw]
  have hσa : σ a = -1 := by simp [σ, Weights.stellarShift, hca.symm, haw]
  have hσw : σ w = -1 := by simp [σ, Weights.stellarShift, hcw.symm, haw.symm]
  have hσo : ∀ v, v ≠ c → v ≠ a → v ≠ w → σ v = 0 := fun v h1 h2 h3 =>
    Weights.stellarShift_of_ne h1 h2 h3
  have hcA : ∀ s ∈ A, c ∉ s := fun s hs hcs => hc ⟨s, hs, hcs⟩
  let m : M → ℝ := fun p => W'.weight c p / 2
  have hm0 : ∀ p, 0 ≤ m p := fun p => div_nonneg (W'.weight_nonneg c p) zero_le_two
  let wt : U → M → ℝ := fun v p => W'.weight v p - m p * σ v
  have hnn : ∀ v p, 0 ≤ wt v p := fun v p => by
    have := W'.weight_nonneg v p
    have := hm0 p
    rcases eq_or_ne v c with rfl | h1
    · simp only [wt, m, hσc]; linarith
    rcases eq_or_ne v a with rfl | h2
    · simp only [wt, hσa]; linarith
    rcases eq_or_ne v w with rfl | h3
    · simp only [wt, hσw]; linarith
    simp only [wt, hσo v h1 h2 h3]; linarith
  have hwc : ∀ p, wt c p = 0 := fun p => by simp only [wt, m, hσc]; ring
  have hsupp : ∀ p v, v ∉ insert a (insert w (W'.carrier p)) → wt v p = 0 := fun p v hv => by
    simp only [Finset.mem_insert, not_or] at hv
    rcases eq_or_ne v c with rfl | h1
    · exact hwc p
    simp only [wt, hσo v h1 hv.1 hv.2.1, Weights.weight_eq_zero hv.2.2, mul_zero, sub_zero]
  have hoff : ∀ p, c ∉ W'.carrier p → ∀ v, wt v p = W'.weight v p := fun p hp v => by
    simp [wt, m, Weights.weight_eq_zero hp]
  have hend : ∀ p, W'.weight a p = 0 ∨ W'.weight w p = 0 := fun p => by
    by_contra! h
    have hp := W'.carrier_mem p
    rw [hW'] at hp
    refine hp.1.1 (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_))
    · exact W'.mem_carrier.2 ((W'.weight_nonneg a p).lt_of_ne' h.1)
    · exact W'.mem_carrier.2 ((W'.weight_nonneg w p).lt_of_ne' h.2)
  have hmin : ∀ p, min (wt a p) (wt w p) = m p := fun p => by
    have := W'.weight_nonneg a p
    have := W'.weight_nonneg w p
    simp only [wt, hσa, hσw]
    rcases hend p with h | h <;> rw [h]
    · rw [min_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith)]; ring
  have hrec : ∀ v p, wt v p + m p * σ v = W'.weight v p := fun v p => sub_add_cancel _ _
  let car : M → Finset U := fun p =>
    (insert a (insert w (W'.carrier p))).filter fun v => 0 < wt v p
  have hmem : ∀ {v p}, v ∈ car p ↔ 0 < wt v p := fun {v p} =>
    ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
      ⟨by_contra fun hv => h.ne' (hsupp p v hv), h⟩⟩
  have hsum : ∀ p, ∑ v ∈ car p, wt v p = 1 := fun p => by
    set T := insert a (insert w (W'.carrier p)) with hT
    have h1 : ∑ v ∈ car p, wt v p = ∑ v ∈ T, wt v p :=
      Finset.sum_filter_of_ne fun v _ hv => (hnn v p).lt_of_ne' hv
    have h2 : ∑ v ∈ T, W'.weight v p = 1 :=
      Weights.sum_eq_one ((Finset.subset_insert w _).trans (Finset.subset_insert a _))
    rw [h1, show ∑ v ∈ T, wt v p = ∑ v ∈ T, W'.weight v p - m p * ∑ v ∈ T, σ v by
      simp only [wt, Finset.sum_sub_distrib, Finset.mul_sum], h2]
    by_cases hcp : c ∈ W'.carrier p
    · have hT' : ∑ v ∈ T, σ v = 0 := by
        simp only [σ, Weights.stellarShift, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        rw [if_pos (by simp [T, hcp]), if_pos (by simp [T]), if_pos (by simp [T])]
        norm_num
      rw [hT', mul_zero, sub_zero]
    · simp [m, Weights.weight_eq_zero hcp]
  have hcar : ∀ p, car p ∈ A := fun p => by
    have hp := W'.carrier_mem p
    rw [hW'] at hp
    obtain ⟨⟨-, hp⟩, -⟩ := hp
    split_ifs at hp with hcp
    · refine hA.mono hp fun v hv => ?_
      have hvc : v ≠ c := fun h => (hmem.1 hv).ne' (h ▸ hwc p)
      have := (Finset.mem_filter.1 hv).1
      simp only [Finset.mem_insert] at this
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · refine hA.mono hp fun v hv => W'.mem_carrier.2 ?_
      rw [← hoff p hcp v]
      exact hmem.1 hv
  have hne : ∀ p, (car p).Nonempty := fun p => Finset.nonempty_of_ne_empty fun h => by
    simpa [h] using hsum p
  have hwtc : ∀ v, Continuous (wt v) := fun v =>
    (W'.continuous_weight v).sub (((W'.continuous_weight c).div_const 2).mul continuous_const)
  have hpoint : ∀ r ∈ A, r.Nonempty → ∀ z : U → ℝ, (∀ v ∈ r, 0 ≤ z v) → ∑ v ∈ r, z v = 1 →
      ∃ p, ∀ v, wt v p = (↑r : Set U).indicator z v := by
    intro r hr hrne z hz hz1
    set Z : U → ℝ := (↑r : Set U).indicator z
    have hZ : ∀ v, 0 ≤ Z v := fun v => indicator_nonneg (fun x hx => hz x hx) v
    have hZo : ∀ v, v ∉ r → Z v = 0 := fun v hv => indicator_of_notMem (mt Finset.mem_coe.1 hv) z
    have hcr : c ∉ r := hcA r hr
    set μ := min (Z a) (Z w) with hμ
    have hμ0 : 0 ≤ μ := le_min (hZ a) (hZ w)
    set u : U → ℝ := fun v => Z v + μ * σ v
    have hu : ∀ v, 0 ≤ u v := fun v => by
      have := hZ v
      rcases eq_or_ne v c with rfl | h1
      · simp only [u, hσc]; positivity
      rcases eq_or_ne v a with rfl | h2
      · simp only [u, hσa]; linarith [min_le_left (Z v) (Z w)]
      rcases eq_or_ne v w with rfl | h3
      · simp only [u, hσw]; linarith [min_le_right (Z a) (Z v)]
      simp only [u, hσo v h1 h2 h3]; linarith
    have huc : u c = 2 * μ := by simp only [u, hσc, hZo c hcr]; ring
    have hu0 : ∀ v, v ∉ insert c r → u v = 0 := fun v hv => by
      simp only [Finset.mem_insert, not_or] at hv
      have hσv : μ * σ v = 0 := by
        rcases eq_or_ne v a with rfl | h2
        · simp [μ, hZo v hv.2, hZ w]
        rcases eq_or_ne v w with rfl | h3
        · simp [μ, hZo v hv.2, hZ a]
        simp [hσo v hv.1 h2 h3]
      simp only [u, hσv, hZo v hv.2, add_zero]
    have huend : u a = 0 ∨ u w = 0 := by
      rcases min_choice (Z a) (Z w) with h | h
      · exact Or.inl (by simp only [u, hσa, hμ, h]; ring)
      · exact Or.inr (by simp only [u, hσw, hμ, h]; ring)
    have husum : ∑ v ∈ insert c r, u v = 1 := by
      have hZs : ∑ v ∈ insert c r, Z v = 1 := by
        rw [Finset.sum_insert hcr, hZo c hcr, zero_add, ← hz1]
        exact Finset.sum_congr rfl fun v hv => indicator_of_mem (Finset.mem_coe.2 hv) z
      have hσs : μ * ∑ v ∈ insert c r, σ v = 0 := by
        rcases eq_or_lt_of_le hμ0 with h | h
        · rw [← h, zero_mul]
        have har : a ∈ r := by_contra fun h' => (lt_min_iff.1 h).1.ne' (hZo a h')
        have hwr : w ∈ r := by_contra fun h' => (lt_min_iff.1 h).2.ne' (hZo w h')
        simp only [σ, Weights.stellarShift, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        rw [if_pos (Finset.mem_insert_self c r), if_pos (Finset.mem_insert_of_mem har),
          if_pos (Finset.mem_insert_of_mem hwr)]
        ring
      simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hZs, hσs, add_zero]
    set s := (insert c r).filter fun v => 0 < u v
    have hsu : ∑ v ∈ s, u v = 1 :=
      (Finset.sum_filter_of_ne fun v _ hv => (hu v).lt_of_ne' hv).trans husum
    have hsW : s ∈ W'.faces := by
      rw [hW']
      refine ⟨⟨fun h => ?_, ?_⟩, Finset.nonempty_of_ne_empty fun h => by simp [h] at hsu⟩
      · rcases huend with h' | h'
        · exact (Finset.mem_filter.1 (h (Finset.mem_insert_self a {w}))).2.ne' h'
        · exact (Finset.mem_filter.1
            (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))).2.ne' h'
      · have hsr : s.erase c ⊆ r := fun v hv => by
          obtain ⟨hvc, hvs⟩ := Finset.mem_erase.1 hv
          exact (Finset.mem_insert.1 (Finset.mem_filter.1 hvs).1).resolve_left hvc
        split_ifs with hcs
        · have hμp : 0 < μ := by linarith [(Finset.mem_filter.1 hcs).2, huc]
          refine hA.mono hr (Finset.union_subset hsr (Finset.insert_subset ?_ ?_))
          · exact by_contra fun h' => (lt_min_iff.1 hμp).1.ne' (hZo a h')
          · exact Finset.singleton_subset_iff.2
              (by_contra fun h' => (lt_min_iff.1 hμp).2.ne' (hZo w h'))
        · exact hA.mono hr (Finset.erase_eq_of_notMem hcs ▸ hsr)
    obtain ⟨p, hp⟩ := W'.exists_point s hsW u (fun v _ => hu v) hsu
    have hp' : ∀ v, W'.weight v p = u v := fun v => by
      rw [hp v]
      by_cases hv : v ∈ s
      · exact indicator_of_mem (Finset.mem_coe.2 hv) u
      · rw [indicator_of_notMem (mt Finset.mem_coe.1 hv)]
        by_cases hv' : v ∈ insert c r
        · exact (le_antisymm (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨hv', h⟩)) (hu v)).symm
        · exact (hu0 v hv').symm
    refine ⟨p, fun v => ?_⟩
    simp only [wt, m, hp', huc, u]
    ring
  let W : Weights M U :=
    { faces := {s ∈ A | s.Nonempty}
      nonempty := fun s hs => hs.2
      mono := fun s hs t hts ht => ⟨hA.mono hs.1 hts, ht⟩
      weight := wt
      continuous_weight := hwtc
      weight_nonneg := hnn
      carrier := car
      mem_carrier := hmem
      carrier_mem := fun p => ⟨hcar p, hne p⟩
      sum_carrier := hsum
      eq_of_weight := fun p q h => W'.eq_of_weight p q fun v => by
        rw [← hrec v p, ← hrec v q, ← hmin p, ← hmin q, h a, h w, h v]
      exists_point := fun r hr z hz hz1 => hpoint r hr.1 hr.2 z hz hz1
      finite_star := fun v => hA.finite.subset fun s hs => hs.1.1
      isCompact_face := fun r _ => by
        have h : {p | car p ⊆ r} = ⋂ v ∈ (↑r : Set U)ᶜ, {p | wt v p ≤ 0} := by
          ext p
          simp only [mem_iInter₂, mem_compl_iff, Finset.mem_coe, mem_ofPred_eq]
          exact ⟨fun h v hv => not_lt.1 fun h' => hv (h (hmem.2 h')),
            fun h v hv => by_contra fun hvs => (h v hvs).not_gt (hmem.1 hv)⟩
        rw [h]
        exact (isClosed_biInter fun v _ => isClosed_le (hwtc v) continuous_const).isCompact }
  refine ⟨W, ⟨he, Finset.insert_nonempty a {w}⟩,
    fun h => hc ⟨_, h.1, Finset.mem_singleton_self c⟩, rfl, fun x p => ?_⟩
  show wt x p + min (wt a p) (wt w p) * σ x = _
  rw [hmin, hrec]

end SpineCalculus

end
