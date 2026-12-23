/-
Flips of regular triangulations as flips of triangulated cones.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Steps
import Canon.ThreeDIndex.Invariance.Proofs.Regular.ConeFlips

/-!
# Flips of cones over configurations

For vectors over a configuration of points in convex position in space, the flips of the regular
triangulations of the points are flips of the cones.

## Main definitions

* `SpineCalculus.CellFlips.IsCellStep`: one flip.

## Main results

* `SpineCalculus.CellFlips.isTwoThree_of_twoThreeFlip`
* `SpineCalculus.CellFlips.exists_isTwoTwo_of_twoTwoFlip`
-/

noncomputable section

open Finset
open SpineCalculus.Regular SpineCalculus.Regular.IsConeOver
open scoped Classical

namespace SpineCalculus.CellFlips

variable {ι E V : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E] [AddCommGroup V]
  [Module ℝ V] {τ : V →ₗ[ℝ] ℝ} {π : V →ₗ[ℝ] E} {P : Set ι} {pt : ι → E} {v : ι → V}
  {s : Finset ι} {R R' : Finset (Finset E)}

/-- One flip of the triangulated cone over `A`, in either direction. -/
def IsCellStep (w : ι → V) (A : Finset ι) (T T' : Finset (Finset ι)) : Prop :=
  IsTwoThree w T T' ∨ IsTwoThree w T' T ∨ ∃ q Q, IsTwoTwo w A q Q T T'

omit [DecidableEq ι] [AddCommGroup E] [Module ℝ E] in
/-- The indices over the points of a set of indices are that set. -/
theorem indices_image {G : Finset ι} (hinj : Set.InjOn pt s) (hG : G ⊆ s) :
    indices s pt (G.image pt) = G := by
  ext i
  simp only [indices, mem_filter, mem_image]
  exact ⟨fun ⟨hi, j, hj, e⟩ => hinj (mem_coe.2 (hG hj)) (mem_coe.2 hi) e ▸ hj,
    fun hi => ⟨hG hi, i, hi, rfl⟩⟩

omit [AddCommGroup E] [Module ℝ E] in
/-- Exchanged simplices of points are exchanged simplices of indices. -/
theorem exchange_indices (hR : ∀ F ∈ R, F ⊆ s.image pt) (hR' : ∀ F ∈ R', F ⊆ s.image pt)
    {S X Y : Finset (Finset E)} (eR : R = S ∪ X) (eR' : R' = S ∪ Y) (hX : Disjoint S X)
    (hY : Disjoint S Y) :
    R.image (indices s pt) = S.image (indices s pt) ∪ X.image (indices s pt) ∧
      R'.image (indices s pt) = S.image (indices s pt) ∪ Y.image (indices s pt) ∧
      Disjoint (S.image (indices s pt)) (X.image (indices s pt)) ∧
      Disjoint (S.image (indices s pt)) (Y.image (indices s pt)) := by
  subst eR eR'
  refine ⟨image_union _ _, image_union _ _, ?_, ?_⟩ <;>
    refine disjoint_left.2 fun G hG hG' => ?_ <;>
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hG <;> obtain ⟨F', hF', e⟩ := mem_image.1 hG' <;>
    have h₁ := image_indices (hR F (mem_union_left _ hF))
  · have h₂ := image_indices (hR F' (mem_union_right _ hF'))
    rw [e, h₁] at h₂
    exact disjoint_left.1 hX hF (h₂ ▸ hF')
  · have h₂ := image_indices (hR' F' (mem_union_right _ hF'))
    rw [e, h₁] at h₂
    exact disjoint_left.1 hY hF (h₂ ▸ hF')

variable (hC : IsConeOver τ π P pt v) (hs : (s : Set ι) ⊆ P)
include hC hs

omit [DecidableEq ι] in
/-- A dependence of points gives one of their vectors. -/
theorem sum_dependence {G : Finset ι} (hG : G ⊆ s) {w : E → ℝ}
    (hw : IsDependence (G.image pt) w) : ∑ i ∈ G, (w (pt i) / τ (v i)) • v i = 0 := by
  refine hC.injective ?_
  rw [map_sum, map_zero]
  have hinj : Set.InjOn pt G := hC.injOn.mono ((coe_subset.2 hG).trans hs)
  have e : ∀ i ∈ G, τ.prod π ((w (pt i) / τ (v i)) • v i) = (w (pt i), w (pt i) • pt i) :=
    fun i hi => by
      simp [hC.proj i (hs (hG hi)), smul_smul, (hC.pos i (hs (hG hi))).ne']
  rw [sum_congr rfl e]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact (sum_image hinj).symm.trans hw.2.1
  · rw [Prod.snd_sum]
    exact (sum_image (f := fun q => w q • q) hinj).symm.trans hw.2.2

/-- A flip between two and three simplices of points is one of the cones. -/
theorem isTwoThree_of_twoThreeFlip (hR : ∀ F ∈ R, F ⊆ s.image pt)
    (hR' : ∀ F ∈ R', F ⊆ s.image pt) (hf : IsTwoThreeFlip R R') :
    IsTwoThree v (R.image (indices s pt)) (R'.image (indices s pt)) := by
  obtain ⟨a, b, c₀, c₁, c₂, w, S, hnd, hw, ha, hb, h₀, h₁, h₂, eR, eR', dR, dR'⟩ := hf
  have m₁ := hR {a, c₀, c₁, c₂} (by simp [eR])
  have m₂ := hR {b, c₀, c₁, c₂} (by simp [eR])
  simp only [insert_subset_iff, singleton_subset_iff, mem_image] at m₁ m₂
  obtain ⟨⟨a, ias, rfl⟩, ⟨c₀, i₀, rfl⟩, ⟨c₁, i₁, rfl⟩, ⟨c₂, i₂, rfl⟩⟩ := m₁
  obtain ⟨⟨b, ibs, rfl⟩, -⟩ := m₂
  have hnd' : List.Nodup [a, b, c₀, c₁, c₂] := List.Nodup.of_map pt (by simpa using hnd)
  have hz := sum_dependence hC hs (G := {a, b, c₀, c₁, c₂})
    (by simp [insert_subset_iff, ias, ibs, i₀, i₁, i₂]) (w := w) (by simpa using hw)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  obtain ⟨⟨hab, ha0, ha1, ha2⟩, ⟨hb0, hb1, hb2⟩, ⟨h01, h02⟩, h12, -⟩ := hnd'
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, hab, ha0, ha1, ha2, hb0, hb1,
    hb2, h01, h02, h12, or_self, not_false_eq_true] at hz
  obtain ⟨e₁, e₂, d₁, d₂⟩ := exchange_indices hR hR' eR eR' dR dR'
  have pa := hC.pos a (hs ias)
  have pb := hC.pos b (hs ibs)
  have p₀ := hC.pos c₀ (hs i₀)
  have p₁ := hC.pos c₁ (hs i₁)
  have p₂ := hC.pos c₂ (hs i₂)
  have hinj : Set.InjOn pt s := hC.injOn.mono hs
  have hidx : ∀ {x y z u : ι}, x ∈ s → y ∈ s → z ∈ s → u ∈ s →
      indices s pt {pt x, pt y, pt z, pt u} = {x, y, z, u} := fun {x y z u} hx hy hz hu => by
    rw [← indices_image (s := s) (G := {x, y, z, u}) hinj
      (by simp [insert_subset_iff, hx, hy, hz, hu])]
    simp
  simp only [image_insert, image_singleton, hidx ias i₀ i₁ i₂, hidx ibs i₀ i₁ i₂,
    hidx ias ibs i₁ i₂, hidx ias ibs i₀ i₂, hidx ias ibs i₀ i₁] at e₁ e₂ d₁ d₂
  refine ⟨a, b, c₀, c₁, c₂, w (pt a) / τ (v a), w (pt b) / τ (v b), -w (pt c₀) / τ (v c₀),
    -w (pt c₁) / τ (v c₁), -w (pt c₂) / τ (v c₂), S.image (indices s pt), ?_, div_pos ha pa,
    div_pos hb pb, div_pos (neg_pos.2 h₀) p₀, div_pos (neg_pos.2 h₁) p₁,
    div_pos (neg_pos.2 h₂) p₂, ?_, e₁, e₂, d₁, d₂⟩
  · simp [hab, ha0, ha1, ha2, hb0, hb1, hb2, h01, h02, h12]
  · rw [← sub_eq_zero, ← hz]
    simp only [neg_div, neg_smul]
    abel

/-- A flip of two diagonals of points is one of the cones. -/
theorem exists_isTwoTwo_of_twoTwoFlip (hR : ∀ F ∈ R, F ⊆ s.image pt)
    (hR' : ∀ F ∈ R', F ⊆ s.image pt) (hf : IsTwoTwoFlip (s.image pt) R R') :
    ∃ q Q, IsTwoTwo v s q Q (R.image (indices s pt)) (R'.image (indices s pt)) := by
  obtain ⟨a, b, c, d, w, g, Q, S, hnd, hw, ha, hb, hc, hd, ga, gb, gc, gd, hQA, hQ, eR, eR',
    dR, dR'⟩ := hf
  obtain ⟨r₀, hr₀⟩ : Q.Nonempty := by
    rcases hQ with ⟨r, rfl, -⟩ | ⟨r, r', rfl, -⟩ <;> simp
  have m₁ := hR {a, b, c, r₀} (eR ▸ mem_union_right _ (mem_biUnion.2 ⟨r₀, hr₀, by simp⟩))
  have m₂ := hR {a, c, d, r₀} (eR ▸ mem_union_right _ (mem_biUnion.2 ⟨r₀, hr₀, by simp⟩))
  simp only [insert_subset_iff, singleton_subset_iff, mem_image] at m₁ m₂
  obtain ⟨⟨a, ias, rfl⟩, ⟨b, ibs, rfl⟩, ⟨c, ics, rfl⟩, -⟩ := m₁
  obtain ⟨-, -, ⟨d, ids, rfl⟩, -⟩ := m₂
  have hnd' : List.Nodup [a, b, c, d] := List.Nodup.of_map pt (by simpa using hnd)
  have hz := sum_dependence hC hs (G := {a, b, c, d})
    (by simp [insert_subset_iff, ias, ibs, ics, ids]) (w := w) (by simpa using hw)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hnd'
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, hab, hac, had, hbc, hbd, hcd,
    or_self, not_false_eq_true] at hz
  have pa := hC.pos a (hs ias)
  have pb := hC.pos b (hs ibs)
  have pc := hC.pos c (hs ics)
  have pd := hC.pos d (hs ids)
  have hinj : Set.InjOn pt s := hC.injOn.mono hs
  set Q' := indices s pt Q
  have hQ' : Q = Q'.image pt := (image_indices hQA).symm
  obtain ⟨φ, hφ⟩ := hC.exists_linear g
  have hidx : ∀ {x y z u : ι}, x ∈ s → y ∈ s → z ∈ s → u ∈ s →
      indices s pt {pt x, pt y, pt z, pt u} = insert u {x, y, z} := fun {x y z u} hx hy hz hu => by
    rw [← indices_image (s := s) (G := insert u {x, y, z}) hinj
      (by simp [insert_subset_iff, hx, hy, hz, hu])]
    congr 1
    ext p
    simp only [image_insert, image_singleton, mem_insert, mem_singleton]
    tauto
  have hQs : ∀ r ∈ Q', r ∈ s := fun r hr => (mem_filter.1 hr).1
  have key : ∀ x y z x' y' z', x ∈ s → y ∈ s → z ∈ s → x' ∈ s → y' ∈ s → z' ∈ s →
      (Q.biUnion fun r => {{pt x, pt y, pt z, r}, {pt x', pt y', pt z', r}}).image (indices s pt) =
        coneOn Q' {{x, y, z}, {x', y', z'}} := by
    intro x y z x' y' z' hx hy hz hx' hy' hz'
    ext G
    simp only [mem_image, mem_biUnion, mem_coneOn, mem_insert, mem_singleton, hQ']
    constructor
    · rintro ⟨F, ⟨_, ⟨r, hr, rfl⟩, e | e⟩, rfl⟩
      · exact ⟨r, hr, _, Or.inl rfl, by rw [e, hidx hx hy hz (hQs r hr)]⟩
      · exact ⟨r, hr, _, Or.inr rfl, by rw [e, hidx hx' hy' hz' (hQs r hr)]⟩
    · rintro ⟨r, hr, t, e | e, rfl⟩
      · exact ⟨_, ⟨_, ⟨r, hr, rfl⟩, Or.inl rfl⟩, by rw [e, hidx hx hy hz (hQs r hr)]⟩
      · exact ⟨_, ⟨_, ⟨r, hr, rfl⟩, Or.inr rfl⟩, by rw [e, hidx hx' hy' hz' (hQs r hr)]⟩
  obtain ⟨e₁, e₂, d₁, d₂⟩ := exchange_indices hR hR' eR eR' dR dR'
  rw [key a b c a c d ias ibs ics ias ics ids] at e₁ d₁
  rw [key b c d a b d ibs ics ids ias ibs ids, Finset.pair_comm] at e₂ d₂
  refine ⟨![a, b, c, d], Q', ⟨?_, ?_, ⟨φ, ?_, ?_⟩, S.image (indices s pt), d₁, d₂, e₁, e₂⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hab, hac, had, hbc, hbd, hcd, Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc,
        Ne.symm hbd, Ne.symm hcd] at hij ⊢
  · refine ⟨(w (pt a) / τ (v a)) / (-(w (pt d) / τ (v d))),
      (-(w (pt b) / τ (v b))) / (-(w (pt d) / τ (v d))),
      (w (pt c) / τ (v c)) / (-(w (pt d) / τ (v d))), ?_, ?_, ?_, ?_⟩
    all_goals have nd : 0 < -(w (pt d) / τ (v d)) := neg_pos.2 (div_neg_of_neg_of_pos hd pd)
    · exact div_pos (div_pos ha pa) nd
    · exact div_pos (neg_pos.2 (div_neg_of_neg_of_pos hb pb)) nd
    · exact div_pos (div_pos hc pc) nd
    · apply smul_right_injective V nd.ne'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_sub,
        smul_smul, mul_div_cancel₀ _ nd.ne']
      rw [← sub_eq_zero, ← neg_eq_zero, ← hz]
      simp only [neg_smul]
      abel
  · intro i
    fin_cases i <;> simp [hφ _ (hs ias), hφ _ (hs ibs), hφ _ (hs ics), hφ _ (hs ids), ga, gb, gc,
      gd]
  · rcases hQ with ⟨r, rfl, hgr, hall⟩ | ⟨r, r', rfl, hgr, hgr'⟩
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 (hQA (mem_singleton_self r))
      refine Or.inl ⟨r, ?_, ?_, fun i hi => ?_⟩
      · rw [← indices_image hinj (singleton_subset_iff.2 hr), image_singleton]
      · rw [hφ r (hs hr)]
        exact mul_pos (hC.pos r (hs hr)) hgr
      · rw [hφ i (hs hi)]
        exact mul_nonneg (hC.pos i (hs hi)).le (hall _ (mem_image_of_mem pt hi))
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 (hQA (mem_insert_self r {r'}))
      obtain ⟨r', hr', rfl⟩ := mem_image.1 (hQA (mem_insert_of_mem (mem_singleton_self r')))
      refine Or.inr ⟨r, r', ?_, ?_, ?_⟩
      · rw [← indices_image (s := s) (G := {r, r'}) hinj (by simp [insert_subset_iff, hr, hr'])]
        simp [Q']
      · rw [hφ r (hs hr)]
        exact mul_pos (hC.pos r (hs hr)) hgr
      · rw [hφ r' (hs hr')]
        exact mul_neg_of_pos_of_neg (hC.pos r' (hs hr')) hgr'

end SpineCalculus.CellFlips

end
