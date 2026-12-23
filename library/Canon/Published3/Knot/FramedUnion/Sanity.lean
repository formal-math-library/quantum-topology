/-
Tests of `Published3.framedUnion`.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Framed
import Canon.Published3.Knot.FramedUnion

/-!
# Tests of the union of two framed links

* The components, the fields and the points of a union; a framed link that has the components and
  the fields of two framed links is their union; the union with the empty link changes nothing.
* The union of two framed knots does not depend on their order, up to equivalence.
* The blackboard framing is kept; two framed links that meet have no union.
* The Hopf link is the union of two framed circles.
-/

namespace Published3.FramedUnionSanity

open scoped Manifold ContDiff
open Knot

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}

/-- **Characterisation.**  A framed link is the union of `L` and `L'` if and only if its first
components are the components of `L`, with their fields, and its last components are those
of `L'`. -/
theorem eq_framedUnion_iff (L : FramedLink F m) (L' : FramedLink F n)
    (h : Disjoint L.carrier L'.carrier) (K : FramedLink F (m + n)) :
    K = framedUnion L L' h ↔
      (∀ i t, K.toFun (Fin.castAdd n i) t = L.toFun i t ∧
        K.framing (Fin.castAdd n i) t = L.framing i t) ∧
      ∀ j t, K.toFun (Fin.natAdd m j) t = L'.toFun j t ∧
        K.framing (Fin.natAdd m j) t = L'.framing j t := by
  have hl (i : Fin m) : (framedUnion L L' h).toFun (Fin.castAdd n i) = L.toFun i ∧
      (framedUnion L L' h).framing (Fin.castAdd n i) = L.framing i :=
    ⟨Fin.append_left L.toFun L'.toFun i, Fin.append_left L.framing L'.framing i⟩
  have hr (j : Fin n) : (framedUnion L L' h).toFun (Fin.natAdd m j) = L'.toFun j ∧
      (framedUnion L L' h).framing (Fin.natAdd m j) = L'.framing j :=
    ⟨Fin.append_right L.toFun L'.toFun j, Fin.append_right L.framing L'.framing j⟩
  constructor
  · rintro rfl
    exact ⟨fun i t => ⟨congrFun (hl i).1 t, congrFun (hl i).2 t⟩,
      fun j t => ⟨congrFun (hr j).1 t, congrFun (hr j).2 t⟩⟩
  · rintro ⟨h1, h2⟩
    refine FramedLink.ext' (Fin.addCases (fun i t => ?_) fun j t => ?_)
      (Fin.addCases (fun i t => ?_) fun j t => ?_)
    · exact (h1 i t).1.trans (congrFun (hl i).1 t).symm
    · exact (h2 j t).1.trans (congrFun (hr j).1 t).symm
    · exact (h1 i t).2.trans (congrFun (hl i).2 t).symm
    · exact (h2 j t).2.trans (congrFun (hr j).2 t).symm

/-- The points of the union are the points of the two links. -/
theorem carrier_framedUnion (L : FramedLink F m) (L' : FramedLink F n)
    (h : Disjoint L.carrier L'.carrier) :
    (framedUnion L L' h).carrier = L.carrier ∪ L'.carrier := by
  obtain ⟨h1, h2⟩ := (eq_framedUnion_iff L L' h _).1 rfl
  ext x
  simp only [Link.carrier, Set.mem_union, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, t, (h1 i t).1.symm⟩
    | right j => exact .inr ⟨j, t, (h2 j t).1.symm⟩
  · rintro (⟨i, t, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, t, (h1 i t).1⟩
    · exact ⟨_, t, (h2 j t).1⟩

/-- The union with the empty link changes nothing. -/
theorem framedUnion_empty (L : FramedLink F m) (L' : FramedLink F 0)
    (h : Disjoint L.carrier L'.carrier) : framedUnion L L' h = L :=
  ((eq_framedUnion_iff L L' h L).2 ⟨fun _ _ => ⟨rfl, rfl⟩, fun j => j.elim0⟩).symm

/-- **The union is commutative**: the unions of two framed knots in the two orders are equivalent,
they differ only by the numbers of the components. -/
theorem framedUnion_comm (K K' : FramedLink F 1) (h : Disjoint K.carrier K'.carrier) :
    (framedUnion K K' h).Equivalent (framedUnion K' K h.symm) := by
  obtain ⟨h1, h2⟩ := (eq_framedUnion_iff K K' h _).1 rfl
  refine FramedLink.equivalent_iff.2 ⟨Equiv.swap 0 1, ?_⟩
  have e : (framedUnion K K' h).reindex (Equiv.swap (0 : Fin 2) 1) = framedUnion K' K h.symm := by
    refine (eq_framedUnion_iff K' K h.symm _).2 ⟨fun i t => ?_, fun i t => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact h2 0 t
    · rw [Subsingleton.elim i 0]
      exact h1 0 t
  rw [e]
  exact FramedLink.isotopic_equivalence.refl _

/-- **Only disjoint framed links have a union**: if `L` and `L'` meet, no framed link has the
components of `L` as its first and those of `L'` as its last components. -/
theorem not_exists_of_not_disjoint (L : FramedLink F m) (L' : FramedLink F n)
    (h : ¬ Disjoint L.carrier L'.carrier) :
    ¬ ∃ K : FramedLink F (m + n), (∀ i t, K.toFun (Fin.castAdd n i) t = L.toFun i t) ∧
      ∀ j t, K.toFun (Fin.natAdd m j) t = L'.toFun j t := by
  rintro ⟨K, h1, h2⟩
  obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.1 h
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨j, t, e⟩ := Set.mem_iUnion.1 hx'
  have hk := congrArg Fin.val
    (K.toLink.injective (((h1 i s).trans e.symm).trans (h2 j t).symm)).1
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hk
  omega

end General

/-- **The blackboard framing is kept**: the union of two framed links in `ℝ³` with the blackboard
framing has the blackboard framing. -/
theorem isBlackboard_framedUnion {m n : ℕ} (L : FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (L' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (h : Disjoint L.carrier L'.carrier)
    (hL : L.IsBlackboard) (hL' : L'.IsBlackboard) : (framedUnion L L' h).IsBlackboard := by
  obtain ⟨h1, h2⟩ := (eq_framedUnion_iff L L' h _).1 rfl
  refine Fin.addCases (fun i t => ?_) fun j t => ?_
  · exact (h1 i t).2.trans (hL i t)
  · exact (h2 j t).2.trans (hL' j t)

/-- Example.  The Hopf link is the union of two framed circles: the horizontal circle with the
field `(0, 0, 1)` and the vertical one with the field `(0, 1, 0)`. -/
theorem exists_framedUnion_hopfLink :
    ∃ (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (h : Disjoint K.carrier K'.carrier),
      (∀ t, K.toFun 0 t = !₂[Real.cos t, Real.sin t, 0] ∧ K.framing 0 t = !₂[0, 0, 1]) ∧
      (∀ t, K'.toFun 0 t = !₂[1 + Real.cos t, 0, Real.sin t] ∧ K'.framing 0 t = !₂[0, 1, 0]) ∧
        (framedUnion K K' h).toLink = hopfLink ∧
          ∀ t, (framedUnion K K' h).framing 0 t = !₂[0, 0, 1] ∧
            (framedUnion K K' h).framing 1 t = !₂[0, 1, 0] := by
  have hK : ∀ (i : Fin 1) (t c : ℝ), (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠
      c • deriv (hopfLink.component 0 i) t := by
    intro i t c h
    have e : deriv (hopfCurve 0) t = !₂[-Real.sin t, Real.cos t, 0] := by
      rw [hopfCurve_zero]
      exact (hasDerivAt_unknotCurve t).deriv
    have h2 := congrArg (fun v => v 2) (h.trans (congrArg (c • ·) e))
    simp at h2
  have hK' : ∀ (i : Fin 1) (t c : ℝ), (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ≠
      c • deriv (hopfLink.component 1 i) t := by
    intro i t c h
    have e : deriv (hopfCurve 1) t = !₂[-Real.sin t, 0, Real.cos t] := by
      rw [hopfCurve_one]
      exact (hasDerivAt_xzCircle 1 t).deriv
    have h1 := congrArg (fun v => v 1) (h.trans (congrArg (c • ·) e))
    simp at h1
  have h : Disjoint (FramedLink.blackboard _ _ hK).carrier
      (FramedLink.blackboard _ _ hK').carrier := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, t, e⟩ := Set.mem_iUnion.1 hx'
    exact absurd (hopfLink.injective (i := 1) (j := 0) (s := t) (t := s) e).1 (by decide)
  obtain ⟨h1, h2⟩ := (eq_framedUnion_iff _ _ h _).1 rfl
  refine ⟨FramedLink.blackboard _ _ hK, FramedLink.blackboard _ _ hK', h,
    fun t => ⟨?_, rfl⟩, fun t => ⟨?_, rfl⟩, Link.ext fun i t => ?_,
    fun t => ⟨(h1 0 t).2, (h2 0 t).2⟩⟩
  · exact congrFun hopfCurve_zero t
  · exact congrFun hopfCurve_one t
  · fin_cases i
    · exact (h1 0 t).1
    · exact (h2 0 t).1

end Published3.FramedUnionSanity
