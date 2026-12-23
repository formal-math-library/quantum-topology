import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Band
import Canon.Other.Proofs.Lemmas.Skein.MarkedOrderCharacter

/-!
# The twist and the number of the pairs of ends at marked points

Both depend only on the ends, their positive pairs and the comparisons of their heights; so links
with the same points and crossing data have the same.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

lemma isPositiveFrame_smul_iff {x : S.carrier} {u v : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IsPositiveFrame x (a • u) (b • v) ↔ IsPositiveFrame x u v := by
  obtain ⟨k, -, hk⟩ := exists_isPositiveFrame_iff x
  rw [hk, hk]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show k * (a * u 0 * (b * v 1) - b * v 0 * (a * u 1)) =
    a * b * (k * (u 0 * v 1 - v 0 * u 1)) by ring, mul_pos_iff_of_pos_left (mul_pos ha hb)]

namespace Link

variable {L L' : Link S}

open Classical in
/-- The number of unordered pairs of ends at a common marked point, each counted in its positive
order. -/
def numEndPairs (L : Link S) : ℕ :=
  (Finset.univ.filter fun p : L.ends × L.ends => L.endPoint p.1 = L.endPoint p.2 ∧
    IsPositiveFrame (L.endPoint p.1) (L.endVec p.1) (L.endVec p.2)).card

open Classical in
lemma endpointTwist_eq_sum (L : Link S) : L.endpointTwist = ∑ a : L.ends, ∑ b : L.ends,
    if L.endPoint a = L.endPoint b ∧
        IsPositiveFrame (L.endPoint a) (L.endVec a) (L.endVec b) then
      ((SignType.sign (L.endHeight a - L.endHeight b) : SignType) : ℤ) else 0 := by
  rw [endpointTwist, ← Finset.sum_coe_sort L.ends]
  exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_coe_sort L.ends]; rfl

/-- A bijection of ends which keeps the points and the positive pairs keeps the number of pairs. -/
lemma numEndPairs_eq_of_equiv (E : L'.ends ≃ L.ends)
    (hpt : ∀ a, L.endPoint (E a) = L'.endPoint a)
    (hfr : ∀ a b, L'.endPoint a = L'.endPoint b →
      (IsPositiveFrame (L'.endPoint a) (L'.endVec a) (L'.endVec b) ↔
        IsPositiveFrame (L.endPoint (E a)) (L.endVec (E a)) (L.endVec (E b)))) :
    L'.numEndPairs = L.numEndPairs := by
  classical
  refine Finset.card_equiv (E.prodCongr E) fun p => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, hpt]
  exact and_congr_right fun hp => by rw [hfr _ _ hp, hpt]

/-- A bijection of ends which keeps the points, the positive pairs and the order of the heights
keeps the twist. -/
lemma endpointTwist_eq_of_equiv (E : L'.ends ≃ L.ends)
    (hpt : ∀ a, L.endPoint (E a) = L'.endPoint a)
    (hfr : ∀ a b, L'.endPoint a = L'.endPoint b →
      (IsPositiveFrame (L'.endPoint a) (L'.endVec a) (L'.endVec b) ↔
        IsPositiveFrame (L.endPoint (E a)) (L.endVec (E a)) (L.endVec (E b))))
    (hlt : ∀ a b, L'.endPoint a = L'.endPoint b →
      (L'.endHeight a < L'.endHeight b ↔ L.endHeight (E a) < L.endHeight (E b))) :
    L'.endpointTwist = L.endpointTwist := by
  classical
  rw [endpointTwist_eq_sum, endpointTwist_eq_sum]
  refine Fintype.sum_equiv E _ _ fun a => Fintype.sum_equiv E _ _ fun b => ?_
  by_cases hp : L'.endPoint a = L'.endPoint b
  · simp only [hp, hpt, true_and]
    have h := hfr a b hp
    rw [hpt, hp] at h
    rw [if_congr h rfl rfl]
    refine if_congr Iff.rfl ?_ rfl
    rcases lt_trichotomy (L'.endHeight a) (L'.endHeight b) with h1 | h1 | h1
    · rw [sign_neg (sub_neg.2 h1), sign_neg (sub_neg.2 ((hlt a b hp).1 h1))]
    · have h2 : ¬L.endHeight (E a) < L.endHeight (E b) := fun h => h1.not_lt ((hlt a b hp).2 h)
      have h3 : ¬L.endHeight (E b) < L.endHeight (E a) :=
        fun h => h1.symm.not_lt ((hlt b a hp.symm).2 h)
      rw [h1, sub_self, le_antisymm (not_lt.1 h3) (not_lt.1 h2), sub_self]
    · rw [sign_pos (sub_pos.2 h1), sign_pos (sub_pos.2 ((hlt b a hp.symm).1 h1))]
  · simp [hp, hpt]

/-- Links with the same points outside a closed set free of marked points have the same number of
pairs. -/
lemma numEndPairs_eq_of_sdiff_eq {W : Set S.carrier} (hW : IsClosed W)
    (hWm : ∀ y ∈ S.marked, y ∉ W) (h : L.image \ W = L'.image \ W) :
    L.numEndPairs = L'.numEndPairs := by
  obtain ⟨E, hE⟩ := CurveDiagram.exists_endEquiv (D := L'.toCurveDiagram)
    (D' := L.toCurveDiagram) hW hWm h
  refine numEndPairs_eq_of_equiv E (fun a => (hE a).1) fun a b _ => ?_
  obtain ⟨r, hr, hra⟩ := (hE a).2
  obtain ⟨s, hs, hsb⟩ := (hE b).2
  rw [(hE a).1, hra, hsb]
  exact isPositiveFrame_smul_iff hr hs

/-- Links with the same points outside a closed set free of marked points and the same crossing
data at the marked points have the same twist and number of pairs. -/
lemma endpointTwist_numEndPairs_eq_of_sdiff_eq {W : Set S.carrier} (hW : IsClosed W)
    (hWm : ∀ y ∈ S.marked, y ∉ W) (h : L.image \ W = L'.image \ W)
    (h' : ∀ y ∈ S.marked, L.IsOver y = L'.IsOver y) :
    L.endpointTwist = L'.endpointTwist ∧ L.numEndPairs = L'.numEndPairs := by
  obtain ⟨E, hE⟩ := CurveDiagram.exists_endEquiv (D := L'.toCurveDiagram)
    (D' := L.toCurveDiagram) hW hWm h
  have hfr : ∀ a b, L.endPoint a = L.endPoint b →
      (IsPositiveFrame (L.endPoint a) (L.endVec a) (L.endVec b) ↔
        IsPositiveFrame (L'.endPoint (E a)) (L'.endVec (E a)) (L'.endVec (E b))) := fun a b _ => by
    obtain ⟨r, hr, hra⟩ := (hE a).2
    obtain ⟨s, hs, hsb⟩ := (hE b).2
    rw [(hE a).1, hra, hsb]
    exact isPositiveFrame_smul_iff hr hs
  refine ⟨endpointTwist_eq_of_equiv E (fun a => (hE a).1) hfr fun a b hp => ?_,
    numEndPairs_eq_of_sdiff_eq hW hWm h⟩
  obtain ⟨r, hr, hra⟩ := (hE a).2
  obtain ⟨s, hs, hsb⟩ := (hE b).2
  rw [← isOver_end_iff hp.symm one_pos one_pos,
    h' _ (L.endPoint_mem_marked b), one_smul, one_smul,
    hra, hsb, ← (hE b).1, isOver_end_iff (by rw [(hE b).1, (hE a).1, hp]) hs hr]

/-- Links with the same points and crossing data have the same twist and number of pairs. -/
lemma endpointTwist_numEndPairs_eq_of_eq (h : L.image = L'.image) (h' : L.IsOver = L'.IsOver) :
    L.endpointTwist = L'.endpointTwist ∧ L.numEndPairs = L'.numEndPairs :=
  endpointTwist_numEndPairs_eq_of_sdiff_eq isClosed_empty (fun _ _ => id) (by rw [h])
    fun y _ => by rw [h']

end Link

end Canon.MarkedSurface
