/-
Tests of `Published3.linkUnion`.
-/
import Canon.Published3.Knot.LinkUnion
import Canon.Knot.SplitUnion
import Canon.Knot.Standard
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Tests of the union of two links

The components and the set of points of a union; every link is the union of its first and its
last components; the Hopf link is the union of two circles, which are linked; the union of two
links in disjoint balls is their split union.
-/

namespace Published3.LinkUnionSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m n : ℕ}

/-! ### General properties -/

/-- The first components of the union form the first link. -/
theorem sublink_castAddEmb (L : Knot.Link I M m) (L' : Knot.Link I M n)
    (h : Disjoint L.carrier L'.carrier) :
    (linkUnion L L' h).sublink (Fin.castAddEmb n) = L :=
  Knot.Link.ext fun i t => congrFun (Fin.append_left L.toFun L'.toFun i) t

/-- The last components of the union form the second link. -/
theorem sublink_natAddEmb (L : Knot.Link I M m) (L' : Knot.Link I M n)
    (h : Disjoint L.carrier L'.carrier) :
    (linkUnion L L' h).sublink (Fin.natAddEmb m) = L' :=
  Knot.Link.ext fun i t => congrFun (Fin.append_right L.toFun L'.toFun i) t

/-- The points of the union are those of the two links. -/
theorem carrier_linkUnion (L : Knot.Link I M m) (L' : Knot.Link I M n)
    (h : Disjoint L.carrier L'.carrier) :
    (linkUnion L L' h).carrier = L.carrier ∪ L'.carrier := by
  simp only [Knot.Link.carrier, ← finSumFinEquiv.surjective.iUnion_comp, Set.iUnion_sum,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  exact congrArg₂ _ (Set.iUnion_congr fun i => congrArg _ (Fin.append_left L.toFun L'.toFun i))
    (Set.iUnion_congr fun i => congrArg _ (Fin.append_right L.toFun L'.toFun i))

/-- The first and the last components of a link have no point in common. -/
theorem disjoint_carrier_sublink (L : Knot.Link I M (m + n)) :
    Disjoint (L.sublink (Fin.castAddEmb n)).carrier (L.sublink (Fin.natAddEmb m)).carrier := by
  simp only [Set.disjoint_left, Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, not_exists]
  rintro x ⟨i, s, rfl⟩ j t hst
  have := congrArg Fin.val (L.injective hst).1
  simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at this
  omega

/-- Every link is the union of the link of its first components and that of its last ones. -/
theorem linkUnion_sublink (L : Knot.Link I M (m + n)) :
    linkUnion (L.sublink (Fin.castAddEmb n)) (L.sublink (Fin.natAddEmb m))
      (disjoint_carrier_sublink L) = L :=
  Knot.Link.ext fun i t => congrFun (congrFun Fin.append_castAdd_natAdd i) t

/-- A link with at least one component is not disjoint from itself, so it has no union with
itself. -/
theorem not_disjoint_self (L : Knot.Link I M (n + 1)) : ¬ Disjoint L.carrier L.carrier := by
  rw [disjoint_self]
  exact Set.Nonempty.ne_empty ⟨L 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩

/-! ### Links of three-space -/

/-- The Hopf link is the union of the plane unit circle and of its second circle. -/
theorem exists_linkUnion_eq_hopfLink :
    ∃ h, linkUnion Knot.unknot (Knot.hopfLink.component 1) h = Knot.hopfLink := by
  have h₀ : Knot.hopfLink.sublink (Fin.castAddEmb 1 : Fin 1 ↪ Fin (1 + 1)) = Knot.unknot :=
    Knot.Link.ext fun i t => by
      rw [Subsingleton.elim i 0]
      exact congrFun Knot.hopfCurve_zero t
  have h₁ : Knot.hopfLink.sublink (Fin.natAddEmb 1 : Fin 1 ↪ Fin (1 + 1)) =
      Knot.hopfLink.component 1 :=
    Knot.Link.ext fun i t => by
      rw [Subsingleton.elim i 0]
      rfl
  rw [← h₀, ← h₁]
  exact ⟨disjoint_carrier_sublink (m := 1) (n := 1) Knot.hopfLink,
    linkUnion_sublink (m := 1) (n := 1) Knot.hopfLink⟩

/-- The two circles of this union are linked. -/
theorem linkingNumber_linkUnion_hopfLink (h) :
    (linkUnion Knot.unknot (Knot.hopfLink.component 1) h).linkingNumber 0 1 = -1 := by
  have e : linkUnion Knot.unknot (Knot.hopfLink.component 1) h = Knot.hopfLink :=
    exists_linkUnion_eq_hopfLink.2
  rw [e]
  exact Knot.Link.linkingNumber_hopfLink zero_ne_one

/-- The union of two links that lie in disjoint balls is their split union. -/
theorem isSplitUnion_linkUnion
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {p p' : EuclideanSpace ℝ (Fin 3)} {r r' : ℝ}
    (hd : Disjoint (Metric.closedBall p r) (Metric.closedBall p' r'))
    (hL : L.carrier ⊆ Metric.closedBall p r) (hL' : L'.carrier ⊆ Metric.closedBall p' r') :
    L.IsSplitUnion L' (linkUnion L L' (hd.mono hL hL')) := by
  refine ⟨linkUnion L L' (hd.mono hL hL'), p, p', r, r', .refl _, hd,
    ⟨.of_eq (sublink_castAddEmb L L' _), fun i t => hL ?_⟩,
    .of_eq (sublink_natAddEmb L L' _), fun i t => hL' ?_⟩
  · exact Set.mem_iUnion.2 ⟨i, t, (congrFun (Fin.append_left L.toFun L'.toFun i) t).symm⟩
  · exact Set.mem_iUnion.2 ⟨i, t, (congrFun (Fin.append_right L.toFun L'.toFun i) t).symm⟩

end Published3.LinkUnionSanity
