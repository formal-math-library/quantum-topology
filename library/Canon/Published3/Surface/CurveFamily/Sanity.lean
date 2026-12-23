/-
Tests of the notions on families of curves.
-/
import Canon.Lemmas.Links3.Surface.TorusCurveClass
import Canon.Lemmas.Surface.Intersection
import Canon.Published3.Surface.CurveFamily

/-!
# Tests of families of curves

On the torus the essential curves are the `torusClass` of coprime pairs, with the intersection
numbers `|p s - q r|`: a curve has an empty link, and meridian and longitude together fill the
torus. On every surface, chains of crossing curves do not pass a separating curve. -/

namespace Published3

open Set Surface
open scoped Classical

/-- The curve of the pair `(p, q)` meets meridian and longitude together `|p| + |q|` times. -/
theorem familyIntersection_torus {p q : ℤ} (h : IsCoprime p q) :
    familyIntersection {meridianClass, longitudeClass} (torusClass h) = p.natAbs + q.natAbs := by
  rw [familyIntersection, Finset.sum_pair meridianClass_ne_longitudeClass,
    intersection_meridianClass, intersection_longitudeClass, add_comm]

/-- The intersection number with a family of disjoint curves is at most the number of points that
members have in common. -/
theorem familyIntersection_le {X : Type} [TopologicalSpace X] {F : Finset (CurveClass X)}
    {C : Set X} (hC : IsSimpleClosedCurve C) {D : CurveClass X → Set X}
    (hD : ∀ b ∈ F, ∃ h, CurveClass.mk (D b) h = b)
    (hd : (F : Set (CurveClass X)).PairwiseDisjoint D) :
    familyIntersection F (CurveClass.mk C hC) ≤ (C ∩ ⋃ b ∈ F, D b).encard := by
  have key : ∑ b ∈ F, (C ∩ D b).encard = (C ∩ ⋃ b ∈ F, D b).encard := by
    clear hD
    induction F using Finset.induction_on with
    | empty => simp
    | insert b F hb ih =>
      rw [Finset.sum_insert hb, ih (hd.subset (by simp)), Finset.set_biUnion_insert,
        inter_union_distrib_left, encard_union_eq]
      refine Disjoint.mono inter_subset_right inter_subset_right (disjoint_iUnion₂_right.2 ?_)
      exact fun c hc => hd (by simp) (by simp [hc]) (ne_of_mem_of_not_mem hc hb).symm
  rw [← key]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨h, hb⟩ := hD b hb
  rw [← hb]
  conv_rhs => rw [hb]
  exact geometricIntersection_le_encard_inter_self C _

/-- No essential curve on the torus avoids the meridian, except the meridian itself. -/
theorem multicurveLink_meridian : multicurveLink {meridianClass} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨⟨C, hC, rfl⟩, hne, h⟩
  obtain ⟨p, q, hpq, he⟩ := exists_torusClass hC
  have hq := h _ (Finset.mem_singleton_self _)
  rw [he] at hne hq
  rw [intersection_meridianClass, Nat.cast_eq_zero, Int.natAbs_eq_zero] at hq
  subst hq
  exact hne (Finset.mem_singleton.2 (torusClass_eq_meridianClass hpq))

/-- The link of the empty multicurve consists of all essential curves. -/
theorem torusClass_mem_multicurveLink_empty {p q : ℤ} (h : IsCoprime p q) :
    torusClass h ∈ multicurveLink ∅ :=
  ⟨⟨_, isEssentialCurve_torus h, rfl⟩, by simp, by simp⟩

/-- Meridian and longitude fill the torus. -/
theorem fillsComplement_torus : FillsComplement ∅ {meridianClass, longitudeClass} := by
  rintro _ ⟨⟨C, hC, rfl⟩, -⟩
  obtain ⟨p, q, hpq, he⟩ := exists_torusClass hC
  rw [he]
  by_cases hq : q = 0
  · refine ⟨longitudeClass, by simp, ?_⟩
    rw [intersection_longitudeClass, Ne, Nat.cast_eq_zero, Int.natAbs_eq_zero]
    rintro rfl
    exact not_isCoprime_zero_zero (hq ▸ hpq)
  · refine ⟨meridianClass, by simp, ?_⟩
    rwa [intersection_meridianClass, Ne, Nat.cast_eq_zero, Int.natAbs_eq_zero]

/-- The meridian alone does not fill the torus: it does not cross itself. -/
theorem not_fillsComplement_meridian : ¬FillsComplement ∅ {meridianClass} := fun h => by
  obtain ⟨b, rfl, hb⟩ := h _
    (torusClass_mem_multicurveLink_empty (p := 1) (q := 0) isCoprime_one_left)
  exact hb (intersection_meridianClass _)

/-- Meridian and longitude cross, so they are joined by a chain. -/
theorem isChainedOff_torus : IsChainedOff ∅ meridianClass longitudeClass :=
  ⟨torusClass_mem_multicurveLink_empty _, .single ⟨torusClass_mem_multicurveLink_empty _, by
    rw [meridianClass, intersection_longitudeClass]
    simp⟩⟩

/-- **Chains do not pass a separating curve.** If the curve `W` divides the surface into the open
parts `U` and `V`, then a chain in the link of `W` that starts with a curve in `U` ends with a curve
in `U`. -/
theorem IsChainedOff.exists_subset {X : Type} [TopologicalSpace X] {W U V : Set X}
    (hW : IsSimpleClosedCurve W) (hUV : Wᶜ ⊆ U ∪ V) (hdisj : Disjoint U V) (hU : IsOpen U)
    (hV : IsOpen V) {a b : CurveClass X} (hab : IsChainedOff {CurveClass.mk W hW} a b)
    (ha : ∃ C ⊆ U, ∃ hC, CurveClass.mk C hC = a) : ∃ C ⊆ U, ∃ hC, CurveClass.mk C hC = b := by
  obtain ⟨-, h⟩ := hab
  induction h with
  | refl => exact ha
  | @tail c d _ h ih =>
    obtain ⟨C, hCU, hC, rfl⟩ := ih
    obtain ⟨⟨-, -, hd⟩, hne⟩ := h
    obtain ⟨D, hD, rfl⟩ := d.exists_mk
    obtain ⟨D', hD', he⟩ := exists_isotopic_encard_inter_eq W D
    have h0 : geometricIntersection D W = 0 := hd _ (Finset.mem_singleton_self _)
    rw [geometricIntersection_comm, h0, encard_eq_zero, ← disjoint_iff_inter_eq_empty] at he
    obtain ⟨k, hk⟩ := hD'.exists_homeomorph
    have hDk : IsSimpleClosedCurve D' := hk ▸ hD.image k.isEmbedding
    have hclass : CurveClass.mk D' hDk = CurveClass.mk D hD := (CurveClass.mk_eq_mk_iff.2 hD').symm
    have hconn : IsPreconnected D' := by
      obtain ⟨γ, hγ, rfl⟩ := hDk
      exact isPreconnected_range hγ.continuous
    rcases hconn.subset_or_subset hU hV hdisj ((subset_compl_iff_disjoint_left.2 he).trans hUV) with
      h | h
    · exact ⟨D', h, hDk, hclass⟩
    · refine absurd ?_ hne
      rw [← hclass]
      exact geometricIntersection_eq_zero_of_disjoint_self (hdisj.mono hCU h)

end Published3
