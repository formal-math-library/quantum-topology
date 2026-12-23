import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slot
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Outlets and the tangles that fill them

An outlet is a slot with the framed points and signed ends of a tangle outside it, which keep away
from the part of the slot at distance less than one from the edge. A stated tangle fills it with a
configuration of curves if it consists of these and of the configuration, whose ends at distance
zero are its ends on the edge.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet endSet IsStripTangle)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- The signed ends of a configuration on the edge. -/
def edgeEnds {m : ℕ} (arc : Fin m → StripCurve) (ν μ : Fin m → ℤˣ) :
    Set ((ℝ × ℝ × ℝ) × ℤˣ) :=
  {e ∈ endSet arc ν μ | e.1.1 = 0}

/-- An end with first coordinate zero is an edge end. -/
lemma mem_edgeEnds {m : ℕ} {arc : Fin m → StripCurve} {ν μ : Fin m → ℤˣ} (i : Fin m) (b : Bool)
    (h : (arc i).x (endTime b) = 0) :
    ((arc i).coord (endTime b), cond b (μ i) (ν i)) ∈ edgeEnds arc ν μ :=
  ⟨⟨(i, b), rfl⟩, h⟩

/-- The edge ends are ends with first coordinate zero. -/
lemma exists_of_mem_edgeEnds {m : ℕ} {arc : Fin m → StripCurve} {ν μ : Fin m → ℤˣ}
    {e : (ℝ × ℝ × ℝ) × ℤˣ} (he : e ∈ edgeEnds arc ν μ) :
    ∃ i b, e = ((arc i).coord (endTime b), cond b (μ i) (ν i)) ∧ (arc i).x (endTime b) = 0 := by
  obtain ⟨⟨⟨i, b⟩, rfl⟩, h⟩ := he
  exact ⟨i, b, rfl, h⟩

variable (o) in
/-- A slot and what lies outside it. -/
structure Outlet extends Slot o where
  /-- The framed points outside. -/
  rest : Set (FramedPoint F)
  /-- The signed ends outside. -/
  restEnds : Set ((F × ℝ) × ℤˣ)
  avoids : ∀ k ∈ rest, k.proj ∉ toSlot.inner
  avoids_ends : ∀ e ∈ restEnds, e.1 ∉ toSlot.inner
  gap : IsHeightGap (toSlot.surf 0 0) center (size / 4) rest

namespace Outlet

variable (O : Outlet o)

/-- A stated tangle made of the outside and a configuration in the slot. -/
structure IsFilled {n m : ℕ} (loop : Fin n → StripCurve) (arc : Fin m → StripCurve)
    (ν μ : Fin m → ℤˣ) (T : StatedTangle F) : Prop where
  support_eq : T.support = O.rest ∪ O.frame '' coordSet loop arc
  statedEnds_eq : T.statedEnds = O.restEnds ∪ Prod.map O.point id '' edgeEnds arc ν μ

variable {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve} {ν μ : Fin m → ℤˣ}
  {T T' : StatedTangle F}

variable {O}

/-- The framed points of the configuration belong to the tangle. -/
lemma IsFilled.frame_mem (h : O.IsFilled loop arc ν μ T) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ coordSet loop arc) : O.frame q ∈ T.support :=
  h.support_eq ▸ .inr (mem_image_of_mem _ hq)

/-- A framed point of the tangle is outside or in the configuration. -/
lemma IsFilled.cases (h : O.IsFilled loop arc ν μ T) {p : FramedPoint F} (hp : p ∈ T.support) :
    p ∈ O.rest ∨ ∃ q ∈ coordSet loop arc, p = O.frame q := by
  rw [h.support_eq] at hp
  exact hp.imp id fun ⟨q, hq, e⟩ => ⟨q, hq, e.symm⟩

/-- Tangles that fill an outlet with the same configuration are isotopic. -/
theorem IsFilled.isIsotopic [T2Space F] (h : O.IsFilled loop arc ν μ T)
    (h' : O.IsFilled loop arc ν μ T') : T.IsIsotopic T' := by
  refine StatedTangle.isIsotopic_of_support_eq (h.support_eq.trans h'.support_eq.symm)
    fun p q e => ?_
  obtain ⟨q', hq'⟩ : ((T.endPoint p).proj, T.state p) ∈ T'.statedEnds :=
    (h.statedEnds_eq.trans h'.statedEnds_eq.symm) ▸ ⟨p, rfl⟩
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hq'
  obtain rfl : q' = q := T'.endPoint_injective (e1.trans e)
  exact e2

/-- Other signs at the edge ends of the configuration. -/
theorem IsFilled.exists_restate (h : O.IsFilled loop arc ν μ T)
    (hs : IsStripTangle loop arc) (ν' μ' : Fin m → ℤˣ) :
    ∃ T', O.IsFilled loop arc ν' μ' T' ∧ T'.toTangle = T.toTangle := by
  let s : Fin m × Bool → ℤˣ := fun p => cond p.2 (μ' p.1) (ν' p.1)
  let key : {p : Fin m × Bool // (arc p.1).x (endTime p.2) = 0} → F × ℝ := fun p =>
    O.point ((arc p.1.1).coord (endTime p.1.2))
  have hkey : Injective key := by
    rintro ⟨⟨i, b⟩, hi⟩ ⟨⟨j, c⟩, hj⟩ e
    have e' := O.point_injOn (show 0 ≤ ((arc i).coord (endTime b)).1 from hi.ge)
      (show 0 ≤ ((arc j).coord (endTime c)).1 from hj.ge) e
    obtain rfl : i = j := by_contra fun hij =>
      (hs.arcs_disjoint i j hij).coord_ne _ (endTime_mem b) _ (endTime_mem c) e'
    have := (hs.arcs i).injective _ (endTime_mem b) _ (endTime_mem c) e'
    refine Subtype.ext (Prod.ext rfl ?_)
    cases b <;> cases c <;> simp_all [endTime]
  have hin : ∀ p, key p ∈ O.inner := fun ⟨⟨i, b⟩, hi⟩ =>
    ⟨_, ⟨⟨hi.ge, show (arc i).x (endTime b) < 1 by rw [hi]; exact one_pos⟩,
      (hs.arcs i).height _ (endTime_mem b)⟩, rfl⟩
  let st : T.End → ℤˣ := fun e =>
    Function.extend key (fun p => s p.1) (fun _ => T.state e) (T.endPoint e).proj
  refine ⟨⟨T.toTangle, st⟩, ⟨h.support_eq, ?_⟩, rfl⟩
  have hold : ∀ e : T.End, ((T.endPoint e).proj, T.state e) ∈
      O.restEnds ∪ Prod.map O.point id '' edgeEnds arc ν μ := fun e => h.statedEnds_eq ▸ ⟨e, rfl⟩
  ext z
  constructor
  · rintro ⟨e, rfl⟩
    rcases hold e with hr | ⟨q, hq, hqe⟩
    · refine .inl ?_
      show ((T.endPoint e).proj, st e) ∈ O.restEnds
      simp only [st]
      rw [extend_apply' _ _ _ fun ⟨p, hp⟩ => O.avoids_ends _ hr (hp ▸ hin p : _)]
      exact hr
    · obtain ⟨i, b, rfl, hi⟩ := exists_of_mem_edgeEnds hq
      refine .inr ⟨_, mem_edgeEnds (ν := ν') (μ := μ') i b hi, ?_⟩
      have e1 : key ⟨(i, b), hi⟩ = (T.endPoint e).proj := congrArg Prod.fst hqe
      refine Prod.ext e1 ?_
      show s (i, b) = st e
      simp only [st]
      rw [← e1, hkey.extend_apply]
  · rintro (hz | ⟨q, hq, rfl⟩)
    · obtain ⟨e, he⟩ : z ∈ T.statedEnds := h.statedEnds_eq ▸ .inl hz
      refine ⟨e, ?_⟩
      show ((T.endPoint e).proj, st e) = z
      subst he
      simp only [st]
      rw [extend_apply' _ _ _ fun ⟨p, hp⟩ => O.avoids_ends _ hz
        (show (T.endPoint e).proj ∈ O.inner from hp ▸ hin p)]
    · obtain ⟨i, b, rfl, hi⟩ := exists_of_mem_edgeEnds hq
      obtain ⟨e, he⟩ : (O.point ((arc i).coord (endTime b)), cond b (μ i) (ν i)) ∈ T.statedEnds :=
        h.statedEnds_eq ▸ .inr ⟨_, mem_edgeEnds i b hi, rfl⟩
      refine ⟨e, ?_⟩
      have e1 : (T.endPoint e).proj = key ⟨(i, b), hi⟩ := congrArg Prod.fst he
      refine Prod.ext e1 ?_
      show st e = s (i, b)
      simp only [st]
      rw [e1, hkey.extend_apply]

end Outlet

end Canon.Skein.Splitting

end
