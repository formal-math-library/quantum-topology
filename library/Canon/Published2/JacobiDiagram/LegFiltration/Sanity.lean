import Canon.Published2.JacobiDiagram.LegFiltration
import Canon.Jacobi.LegFiltration.Sanity
import Canon.Lemmas.Jacobi.CompletedSymmetrization

/-!
# Tests for the filtration by the number of legs

The terms increase and exhaust the space.  In one degree they are the filtration by subspaces
`C_n^m`, spanned by the diagrams of degree `n` with at most `m` legs.  Two chords have four legs and
do not lie in the term `3`.  On a circle the first term is spanned by the empty circle, so that
`C_n^1 = 0` for `n > 0`, and the tripod, which has three legs, lies in the term `2`.
-/

namespace Published2.JacobiDiagram.AtMostLegsSanity

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace Jacobi.SmallDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The class of a diagram lies in the term of its number of legs. -/
theorem of_mem_atMostLegs (D : TangleDiagram S) : of k κ D ∈ atMostLegs k κ (Fintype.card D.L) :=
  Submodule.subset_span ⟨D, le_rfl, rfl⟩

/-- The terms increase. -/
theorem atMostLegs_mono : Monotone (atMostLegs k κ) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨D, hD, hx⟩ => ⟨D, hD.trans h, hx⟩

/-- The terms exhaust the space. -/
theorem iSup_atMostLegs : ⨆ m, atMostLegs k κ m = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  induction x using TangleSpace.induction_on with
  | h0 => exact zero_mem _
  | hof D => exact Submodule.mem_iSup_of_mem _ (of_mem_atMostLegs k κ D)
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ r hx

/-- **The filtration of one degree.**  The part of degree `n` of the term `m` is spanned by the
diagrams of degree `n` with at most `m` legs. -/
theorem degreePart_inf_atMostLegs (n m : ℕ) :
    degreePart k κ n ⊓ atMostLegs k κ m = Submodule.span k
      {x | ∃ D : TangleDiagram S, D.degree = n ∧ Fintype.card D.L ≤ m ∧ x = of k κ D} := by
  refine le_antisymm ?_ (le_inf (Submodule.span_mono ?_) (Submodule.span_mono ?_))
  · rintro x ⟨hn, hm⟩
    have h : atMostLegs k κ m ≤ (Submodule.span k {x | ∃ D : TangleDiagram S,
        D.degree = n ∧ Fintype.card D.L ≤ m ∧ x = of k κ D}).comap (degreeComponent k κ n) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, degreeComponent_of]
      split_ifs with h
      · exact Submodule.subset_span ⟨D, h, hD, rfl⟩
      · exact zero_mem _
    rw [← degreeComponent_of_mem k κ hn]
    exact h hm
  · rintro _ ⟨D, hn, -, rfl⟩
    exact ⟨D, hn, rfl⟩
  · rintro _ ⟨D, -, hm, rfl⟩
    exact ⟨D, hm, rfl⟩

/-- The functional that finds the diagrams with `n` legs and no trivalent vertex vanishes on the
terms below `n`. -/
theorem vertexFree_eq_zero {m n : ℕ} (hmn : m < n) {x : TangleSpace k κ}
    (hx : x ∈ atMostLegs k κ m) : vertexFree k κ n x = 0 := by
  have hle : atMostLegs k κ m ≤ LinearMap.ker (vertexFree k κ n) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of]
    exact if_neg fun h => by omega
  exact LinearMap.mem_ker.mp (hle hx)

/-- Two chords side by side have four legs: their class lies in the term `4` and not in the
term `3`, whether they are placed on a line, on a circle or hang free. -/
theorem parallelChords_mem_and_notMem [Nontrivial k] (κ : Unit → SiteKind) :
    of k κ parallelChords ∈ atMostLegs k κ 4 ∧ of k κ parallelChords ∉ atMostLegs k κ 3 := by
  refine ⟨of_mem_atMostLegs k κ parallelChords, fun h => ?_⟩
  have h0 := vertexFree_eq_zero k κ (n := 4) (by norm_num) h
  rw [vertexFree_of, if_pos ⟨rfl, rfl⟩] at h0
  exact one_ne_zero h0

/-- On a circle the diagrams with at most one leg span the multiples of the empty circle: a closed
diagram with one leg is zero. -/
theorem atMostLegs_circle_one :
    atMostLegs k (fun _ : Unit => SiteKind.circle) 1 =
      Submodule.span k {of k (fun _ : Unit => SiteKind.circle) (TangleDiagram.empty Unit)} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨D, hD, rfl⟩
    rcases Nat.lt_or_ge (Fintype.card D.L) 1 with h0 | h1
    · have hL : IsEmpty D.L := Fintype.card_eq_zero_iff.mp (by omega)
      have hV : IsEmpty D.V := ⟨fun v => (D.linked_leg v).elim fun l _ => hL.elim l⟩
      have hdeg : D.degree = 0 := by
        unfold degree
        rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
      rw [of_iso (D.iso_empty_of_degree_eq_zero hdeg)]
      exact Submodule.subset_span rfl
    · rw [of_eq_zero_of_numLegs_eq_one D
        ((PrimitiveSanity.card_legs_eq_numLegs D).symm.trans (le_antisymm hD h1))]
      exact zero_mem _
  · rintro _ rfl
    exact Submodule.subset_span
      ⟨TangleDiagram.empty Unit, (Fintype.card_eq_zero (α := Empty)).trans_le zero_le_one, rfl⟩

/-- On a circle a diagram of positive degree with at most one leg is zero: `C_n^1 = 0`. -/
theorem degreePart_inf_atMostLegs_circle_one {n : ℕ} (hn : n ≠ 0) :
    degreePart k (fun _ : Unit => SiteKind.circle) n ⊓
      atMostLegs k (fun _ : Unit => SiteKind.circle) 1 = ⊥ := by
  have h : atMostLegs k (fun _ : Unit => SiteKind.circle) 1 ≤
      LinearMap.ker (degreeComponent k (fun _ : Unit => SiteKind.circle) n) := by
    rw [atMostLegs_circle_one, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      degreeComponent_of, if_neg fun h => hn (h.symm.trans degree_empty)]
  refine eq_bot_iff.mpr fun x ⟨hx, hx'⟩ => ?_
  rw [← degreeComponent_of_mem k _ hx]
  exact h hx'

/-- On a circle the number of legs is no grading: the tripod has three legs and lies in the
term `2`. -/
theorem of_tripod_mem_atMostLegs [Invertible (2 : k)] :
    of k (fun _ : Unit => SiteKind.circle) tripod
      ∈ atMostLegs k (fun _ : Unit => SiteKind.circle) 2 := by
  obtain ⟨x, hx, hx'⟩ := Jacobi.LegFiltrationSanity.of_tripod_mem_legFiltration k
  rw [← hx']
  refine Submodule.span_mono (fun y => ?_) hx
  rintro ⟨D, -, -, hl, rfl⟩
  exact ⟨D, (PrimitiveSanity.card_legs_eq_numLegs D).trans_le hl, rfl⟩

/-- The filtration of the primitive space of closed diagrams lies in the filtration of the space
of closed diagrams. -/
theorem primitiveFiltration_le_atMostLegs (n j : ℕ) :
    primitiveFiltration k n j ≤ atMostLegs k (fun _ : Unit => SiteKind.circle) j :=
  Submodule.span_mono fun _ ⟨D, _, _, hl, hx⟩ =>
    ⟨D, (PrimitiveSanity.card_legs_eq_numLegs D).trans_le hl, hx⟩

end Published2.JacobiDiagram.AtMostLegsSanity
