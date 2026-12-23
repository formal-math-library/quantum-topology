import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.StrandDirections

/-!
# Directions of diagrams which agree outside a closed set

Two diagrams with the same points outside a closed set have the same directions, and so the same
crossings, outside it. Strands at a crossing are found again from their directions, and a curve
passes through a point at finitely many parameters.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D D' : CurveDiagram S} {W : Set S.carrier} {x : S.carrier}
  {u u' : EuclideanSpace ℝ (Fin 2)}

/-- At an unmarked point every nonzero multiple of the velocity of a strand is a direction of the
strand. -/
lemma isStrandDirection_smul {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ innerDomain (D.isArc i))
    {r : ℝ} (hr : r ≠ 0) :
    D.IsStrandDirection i t (r • curveVelocityWithin S (D.isArc i) (D.curve i) t) := by
  refine ⟨r, hr, fun hi => ?_, rfl⟩
  rw [hi] at ht
  exact ⟨fun h => absurd ht.1 (by simp [h]), fun h => absurd ht.2 (by simp [h])⟩

/-- A parameter whose point is unmarked is interior. -/
lemma mem_innerDomain_of_notMem_marked {i : Fin D.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) (hx : D.curve i t ∉ S.marked) :
    t ∈ innerDomain (D.isArc i) :=
  (mem_innerDomain_or_eq_endParam ht).resolve_right fun h =>
    hx ((D.isTransverse.mem_marked_iff ht).2 h)

/-- Two strands at one point which share a direction have the same directions. -/
lemma IsStrandDirection.transfer {i : Fin D.numCurves} {s : ℝ} {j : Fin D'.numCurves} {t : ℝ}
    (hu : D.IsStrandDirection i s u) (hu' : D.IsStrandDirection i s u')
    (hw : D'.IsStrandDirection j t u) (hs : s ∈ paramDomain (D.isArc i))
    (he : D.curve i s = D'.curve j t) :
    D'.IsStrandDirection j t u' := by
  obtain ⟨r, hr, hri, rfl⟩ := hu
  obtain ⟨r', hr', hri', rfl⟩ := hu'
  obtain ⟨q, hq, hqj, hw⟩ := hw
  refine ⟨r' / r * q, mul_ne_zero (div_ne_zero hr' hr) hq, fun hj => ?_, ?_⟩
  · have hend : ∀ c : Bool, t = endParam c →
        0 < r' / r := fun c hc => by
      obtain ⟨hi, b, rfl⟩ := (D.isTransverse.mem_marked_iff hs).1
        (he ▸ hc ▸ D'.isTransverse.end_mem_marked hj c)
      cases b
      · exact div_pos ((hri' hi).1 rfl) ((hri hi).1 rfl)
      · exact div_pos_of_neg_of_neg ((hri' hi).2 rfl) ((hri hi).2 rfl)
    exact ⟨fun h => mul_pos (hend false h) ((hqj hj).1 h),
      fun h => mul_neg_of_pos_of_neg (hend true h) ((hqj hj).2 h)⟩
  · rw [mul_smul, ← hw, smul_smul, div_mul_cancel₀ _ hr]

/-- Two diagrams with the same points outside a closed set have the same directions there. -/
theorem directions_eq_of_image_sdiff_eq (hW : IsClosed W) (h : D.image \ W = D'.image \ W)
    (hx : x ∉ W) : D.directions x = D'.directions x :=
  (directions_subset_of_inter_subset hW.isOpen_compl hx fun _ hy => (h.le hy).1).antisymm
    (directions_subset_of_inter_subset hW.isOpen_compl hx fun _ hy => (h.ge hy).1)

/-- Two strands at a crossing have directions which belong to two strands of any diagram with the
same directions there. -/
lemma exists_crossing_of_directions_subset (hd : D.directions x ⊆ D'.directions x)
    {i j : Fin D.numCurves} {s t : ℝ} (hs : s ∈ innerDomain (D.isArc i))
    (ht : t ∈ innerDomain (D.isArc j)) (hsx : D.curve i s = x) (htx : D.curve j t = x)
    (hne : ¬(i = j ∧ ∃ k : ℤ, t = s + k)) :
    ∃ k l : Fin D'.numCurves, ∃ a ∈ innerDomain (D'.isArc k), ∃ b ∈ innerDomain (D'.isArc l),
      D'.curve k a = x ∧ D'.curve l b = x ∧ ¬(k = l ∧ ∃ m : ℤ, b = a + m) ∧
      D'.IsStrandDirection k a (curveVelocityWithin S (D.isArc i) (D.curve i) s) ∧
      D'.IsStrandDirection l b (curveVelocityWithin S (D.isArc j) (D.curve j) t) := by
  have hm : x ∉ S.marked := hsx ▸ D.isTransverse.notMem_marked hs
  obtain ⟨k, a, ha, hax, hu⟩ := hd ⟨i, s, innerDomain_subset _ hs, hsx,
    by simpa using isStrandDirection_smul hs one_ne_zero⟩
  obtain ⟨l, b, hb, hbx, hw⟩ := hd ⟨j, t, innerDomain_subset _ ht, htx,
    by simpa using isStrandDirection_smul ht one_ne_zero⟩
  have ha' := mem_innerDomain_of_notMem_marked ha (hax ▸ hm)
  have hb' := mem_innerDomain_of_notMem_marked hb (hbx ▸ hm)
  obtain ⟨ρ, -, -, hρ⟩ := id hu
  obtain ⟨σ, -, -, hσ⟩ := id hw
  exact ⟨k, l, a, ha', b, hb', hax, hbx, not_samePlace_of_linearIndependent
    (D.isTransverse.2.2.2.2.2.1 i j s hs t ht (hsx.trans htx.symm) hne) ha' hb' ⟨ρ, hρ⟩ ⟨σ, hσ⟩,
    hu, hw⟩

/-- At each point a curve passes at finitely many parameters of the unit interval. -/
lemma finite_fibre (D : CurveDiagram S) (i : Fin D.numCurves) (x : S.carrier) :
    {t ∈ Icc (0 : ℝ) 1 | D.curve i t = x}.Finite := by
  have hsub : {t ∈ Ioo (0 : ℝ) 1 | D.curve i t = x}.Finite := by
    by_contra hinf
    have hinf' : ({t ∈ Ioo (0 : ℝ) 1 | D.curve i t = x}).Infinite := hinf
    obtain ⟨a, ha⟩ := hinf'.nonempty
    obtain ⟨b, hb, hba⟩ := (hinf'.sdiff (Set.finite_singleton a)).nonempty
    obtain ⟨c, hc, hcab⟩ := (hinf'.sdiff (Set.toFinite {a, b})).nonempty
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ innerDomain (D.isArc i) := fun t ht => by
      cases D.isArc i <;> simp [innerDomain, ht.1, ht.2]
    have hshift : ∀ {p q : ℝ}, p ∈ Ioo (0 : ℝ) 1 → q ∈ Ioo (0 : ℝ) 1 →
        (i = i ∧ ∃ m : ℤ, q = p + m) → q = p := by
      rintro p q hp hq ⟨-, m, rfl⟩
      have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hp.1, hq.2]
      have h2 : (((-1 : ℤ)) : ℝ) < m := by push_cast; linarith [hp.2, hq.1]
      rw [Int.cast_lt] at h1 h2
      obtain rfl : m = 0 := by omega
      simp
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcab
    rcases D.isTransverse.2.2.2.2.2.2.1 i i i a (hin _ ha.1) b (hin _ hb.1) c (hin _ hc.1)
      (ha.2.trans hb.2.symm) (hb.2.trans hc.2.symm) with h | h | h
    · exact hba (hshift ha.1 hb.1 h)
    · exact hcab.2 (hshift hb.1 hc.1 h)
    · exact hcab.1 (hshift ha.1 hc.1 h)
  refine (hsub.union (Set.toFinite {0, 1})).subset fun t ⟨ht, hte⟩ => ?_
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact .inr (.inl h0.symm)
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact .inr (.inr h1)
  · exact .inl ⟨⟨h0, h1⟩, hte⟩

end Canon.MarkedSurface.CurveDiagram

end
