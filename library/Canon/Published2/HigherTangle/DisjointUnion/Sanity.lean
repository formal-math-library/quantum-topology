/-
Tests of the disjoint unions of framed tangles.
-/
import Canon.Lemmas.Tangle.Higher.Juxtapose
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Published2.HigherTangle.DisjointUnion

/-!
# Tests of the disjoint unions

A family of tangles has at most one disjoint union; two disjoint tangles with the same intervals
have one, the empty family has the empty tangle, two framed points have one after a translation, and
a tangle with points is not the disjoint union of two copies of itself.
-/

namespace Published2.HigherTangle.DisjointUnionSanity

open Set _root_.HigherTangle HigherBord

variable {ι : Type*} {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-- **Property.** A nonempty family of tangles has at most one disjoint union. -/
theorem IsDisjointUnion.unique [Nonempty ι] {f : ι → TangSimplex r e n k l}
    {ρ ρ' : TangSimplex r e n k l} (h : IsDisjointUnion f ρ) (h' : IsDisjointUnion f ρ') :
    ρ = ρ' := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine TangSimplex.ext_framing (PBordSimplex.ext ((h.1 i₀).symm.trans (h'.1 i₀))
    (h.2.2.1.trans h'.2.2.1.symm)) fun s v hv hv' t => ?_
  have hmem : v ∈ fibre (⋃ i, (f i).M) s := h.2.2.1 ▸ hv
  obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
  rw [h.2.2.2 i s v hi hv t, h'.2.2.2 i s v hi hv' t]

/-- **Property.** Two tangles with the same intervals and disjoint manifolds have a disjoint
union. -/
theorem exists_isDisjointUnion_pair (σ τ : TangSimplex r e n k l) (hI : τ.I = σ.I)
    (hd : Disjoint σ.M τ.M) : ∃ ρ, IsDisjointUnion (fun b => bif b then σ else τ) ρ := by
  refine ⟨σ.union τ hI hd, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact hI
    · rfl
  · rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact hd.symm
    · exact hd
    · exact (h rfl).elim
  · exact Set.union_eq_iUnion.trans (iUnion_congr fun b => by cases b <;> rfl)
  · rintro (_ | _) s v hv hv' t
    · exact TangSimplex.union_toFun_right σ τ hI hd s v hv hv' t
    · exact TangSimplex.union_toFun_left σ τ hI hd s v hv hv' t

/-- **Property.** The disjoint unions of the empty family are the empty tangles. -/
theorem isDisjointUnion_empty_iff [IsEmpty ι] (f : ι → TangSimplex r e n k l)
    (ρ : TangSimplex r e n k l) : IsDisjointUnion f ρ ↔ ρ.M = ∅ := by
  simp [IsDisjointUnion, Pairwise]

/-- **Property.** A tangle is the disjoint union of itself alone. -/
theorem isDisjointUnion_self [Unique ι] (σ : TangSimplex r e n k l) :
    IsDisjointUnion (fun _ : ι => σ) σ :=
  ⟨fun _ => rfl, fun i j h => (h (Subsingleton.elim i j)).elim, (iUnion_const _).symm,
    fun _ _ _ _ _ _ => rfl⟩

/-- **Example.** A framed point and a suitable translate of it have a disjoint union, the framed
tangle with two points. -/
theorem exists_isDisjointUnion_points : ∃ (a : Fin 1 → ℝ) (ρ : TangSimplex 1 0 0 ![] 0),
    IsDisjointUnion (fun b => bif b then TangSimplex.point 1 0 0 ![] 0 else
      (TangSimplex.point 1 0 0 ![] 0).translate a) ρ := by
  obtain ⟨a, ha⟩ := TangSimplex.exists_disjoint_translate one_pos (TangSimplex.point 1 0 0 ![] 0)
    (TangSimplex.point 1 0 0 ![] 0)
  exact ⟨a, exists_isDisjointUnion_pair _ _ rfl ha⟩

/-- **Non-example.** A tangle with points is not the disjoint union of two copies of itself. -/
theorem not_isDisjointUnion_two : ¬ IsDisjointUnion (fun _ : Bool => TangSimplex.point 1 0 0 ![] 0)
    (TangSimplex.point 1 0 0 ![] 0) := by
  intro h
  obtain ⟨x, hx⟩ := TangSimplex.point_M_nonempty (e := 0) (n := 0) (k := ![]) 1 0 fun i => i.elim0
  exact Set.disjoint_left.1 (h.2.1 Bool.false_ne_true) hx hx

/-- **Non-example.** The empty tangle is not the disjoint union of a framed point alone. -/
theorem not_isDisjointUnion_point : ¬ IsDisjointUnion (fun _ : Unit => TangSimplex.point 1 0 0 ![] 0)
    (TangSimplex.empty 1 (TangSimplex.point 1 0 0 ![] 0).I) := by
  intro h
  obtain ⟨x, hx⟩ := TangSimplex.point_M_nonempty (e := 0) (n := 0) (k := ![]) 1 0 fun i => i.elim0
  have hx' : x ∈ (∅ : Set _) := h.2.2.1.symm.subset (mem_iUnion_of_mem () hx)
  exact hx'

end Published2.HigherTangle.DisjointUnionSanity
