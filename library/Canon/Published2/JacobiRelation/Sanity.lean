import Canon.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.AdjacentLegsChords
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Published2.JacobiRelation

/-!
# Tests for the terms of the relations between Jacobi diagrams

* Exchanging two univalent vertices twice changes nothing, and makes two crossing chords out of two
  chords side by side.
* Attaching an edge gives one trivalent vertex more and one univalent vertex less, and keeps the
  other edges and the order on the skeleton; two chords side by side become a tripod.
* The STU relation and the link relation hold between these diagrams.
* The relations among the diagrams of a class grow with the class, do not leave it, and do not kill
  the diagrams without trivalent vertices.
-/

namespace Published2.JacobiRelation.Sanity

open Jacobi TangleDiagram TangleSpace SmallDiagram Finsupp

variable {S : Type}

/-! ### The operations on a diagram -/

/-- Exchanging the places of two legs twice gives the diagram back. -/
theorem exchangeLegs_exchangeLegs (D : TangleDiagram Unit) (p q : D.L) :
    exchangeLegs (exchangeLegs D p q) p q = D := by
  have h := permLegs_permLegs D (Equiv.swap p q) (Equiv.swap p q)
  rw [Equiv.swap_mul_self, permLegs_one] at h
  exact h

/-- Two chords side by side, with the ends `0, 1` and `2, 3`, become two crossing chords when the
ends `1` and `2` exchange their places. -/
theorem exchangeLegs_parallelChords (k : Type*) [CommRing k] :
    of k (fun _ : Unit => SiteKind.circle) (exchangeLegs parallelChords (1 : Fin 4) (2 : Fin 4)) =
      of k _ crossedChords :=
  of_swapAt_one_parallelChords

/-- The exchange of the legs at the places `i` and `i + 1` is the operation `U_i`. -/
theorem exchangeLegs_getElem (D : TangleDiagram Unit) {i : ℕ} (h : i + 1 < (D.legs ()).length) :
    exchangeLegs D (D.legs ())[i] (D.legs ())[i + 1] = D.swapAt i :=
  (swapAt_of_lt D h).symm

/-- Two chords side by side, with the ends `0, 1` and `2, 3`, after the edge at `2` has been
attached to the edge at `1`. -/
def attachedChords : TangleDiagram Unit :=
  attachLeg parallelChords (1 : Fin 4) (2 : Fin 4) (show (1 : Fin 4) ≠ 2 by decide)

/-- The univalent vertex of the new diagram with the old name `l`. -/
def end' (l : Fin 4) (h : l ≠ 2 := by decide) : attachedChords.L :=
  ⟨l, h⟩

/-- When the edge at `2` is attached to the edge at `1`, the new vertex is joined to the ends `1`,
`3` and `0`, in this cyclic order, and these ends lie on the line in the order `0`, `1`, `3`. -/
theorem attachLeg_parallelChords :
    attachedChords.graph.pair (Sum.inl (none, 0)) = Sum.inr (end' 1) ∧
      attachedChords.graph.pair (Sum.inl (none, 1)) = Sum.inr (end' 3) ∧
      attachedChords.graph.pair (Sum.inl (none, 2)) = Sum.inr (end' 0) ∧
      attachedChords.legs () = [end' 0, end' 1, end' 3] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The new diagram has one trivalent vertex more and one univalent vertex less. -/
theorem card_attachLeg (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q) :
    Fintype.card (attachLeg D p q hpq).V = Fintype.card D.V + 1 ∧
      Fintype.card (attachLeg D p q hpq).L + 1 = Fintype.card D.L := by
  refine ⟨Fintype.card_option, ?_⟩
  have h : Fintype.card {l : D.L // l ≠ q} + 1 = Fintype.card D.L := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  exact h

/-- The other univalent vertices keep their places on the skeleton and among the free legs. -/
theorem map_legs_attachLeg (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) (s : S) :
    ((attachLeg D p q hpq).legs s).map Subtype.val = (D.legs s).filter (· ≠ q) := by
  change ((D.legs s).filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q})
    else none).map Subtype.val = _
  induction D.legs s with
  | nil => rfl
  | cons a l ih => by_cases h : a = q <;> simp_all

/-- The half-edges of the new diagram are those of the old one and the two halves of a new edge,
under new names, and the old edges are kept. -/
theorem pair_attachLeg (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) (x : HalfEdge D.V D.L) :
    (attachLeg D p q hpq).graph.pair (Diagram.fuseEquiv p q hpq (Sum.inl x)) =
      Diagram.fuseEquiv p q hpq (Sum.inl (D.graph.pair x)) := by
  change Diagram.fuseEquiv p q hpq (Equiv.sumCongr D.graph.pair (Equiv.swap 0 1)
    ((Diagram.fuseEquiv p q hpq).symm (Diagram.fuseEquiv p q hpq (Sum.inl x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The edge that joins `p` to `q` becomes a loop at the new vertex. -/
theorem pair_attachLeg_of_pair (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q)
    (h : D.graph.pair (Sum.inr q) = Sum.inr p) :
    (attachLeg D p q hpq).graph.pair (Sum.inl (none, 1)) = Sum.inl (none, 2) := by
  have h1 := pair_attachLeg D hpq (Sum.inr q)
  rw [h, show Diagram.fuseEquiv p q hpq (Sum.inl (Sum.inr q)) = Sum.inl (none, 1) from dif_pos rfl,
    show Diagram.fuseEquiv p q hpq (Sum.inl (Sum.inr p)) = Sum.inl (none, 2) from
      (dif_neg hpq).trans (if_pos rfl)] at h1
  exact h1

/-! ### The relations made of them -/

variable (k : Type*) [CommRing k]

/-- The STU relation `S = T - U`: for two univalent vertices that follow each other on a component
of the skeleton. -/
theorem of_attachLeg (κ : S → SiteKind) (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    of k κ (attachLeg D p q hpq) = of k κ D - of k κ (exchangeLegs D p q) :=
  of_stu D hpq hs hl

/-- On the circle the tripod made of two chords side by side is the difference of these and the two
crossing chords. -/
theorem of_attachedChords : of k (fun _ : Unit => SiteKind.circle) attachedChords =
    of k _ parallelChords - of k _ crossedChords := by
  rw [← exchangeLegs_parallelChords]
  exact of_attachLeg k _ parallelChords (s := ()) (l₁ := [(0 : Fin 4)]) (l₂ := [(3 : Fin 4)])
    (p := (1 : Fin 4)) (q := (2 : Fin 4)) _ (Or.inr rfl) rfl

/-- On the circle a chord whose one end is attached to its own edge vanishes. -/
theorem of_attachLeg_strut : of k (fun _ : Unit => SiteKind.circle)
    (attachLeg strut (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1)) = 0 := by
  rw [of_attachLeg k _ strut (s := ()) (l₁ := []) (l₂ := []) (p := (0 : Fin 2)) (q := (1 : Fin 2))
    (by decide : (0 : Fin 2) ≠ 1) (Or.inr rfl) rfl, sub_eq_zero]
  refine (of_iso (show TangleDiagram.Iso (fun _ : Unit => SiteKind.circle) strut
    (strut.permLegs (Equiv.swap (0 : Fin 2) (1 : Fin 2))) from
      ⟨Equiv.refl Empty, Equiv.swap (0 : Fin 2) (1 : Fin 2), ?_, fun s => ?_⟩)).symm
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · exact List.IsRotated.refl _

/-- The link relation of a leg `ℓ` is the sum of the diagrams in which the edge at `ℓ` is attached
to the edges at the other legs with the same label. -/
theorem linkRelation_eq {X Y : Type} (closed : X → Bool) (D : TangleDiagram (X ⊕ Y)) (y : Y)
    (ℓ : {l : D.L // l ∈ D.legs (Sum.inr y)}) :
    linkRelation k closed D y ℓ = ∑ v : {v : D.L // v ≠ ℓ.1},
      if v.1 ∈ D.legs (Sum.inr y) then single (Quot.mk _ (attachLeg D v.1 ℓ.1 v.2)) 1 else 0 :=
  rfl

/-! ### Relations among the diagrams of a class -/

variable (κ : S → SiteKind) (P Q : TangleDiagram S → Prop)

/-- If all diagrams are allowed, all relations are allowed, and the quotient is the space of Jacobi
diagrams. -/
theorem relationsAmong_true :
    relationsAmong k κ (fun _ => True) = LinearMap.ker (TangleSpace.mk k κ) := by
  refine Eq.trans (congrArg (Submodule.span k) ?_) (Submodule.ker_mkQ _).symm
  ext x
  simp

/-- The relations among the diagrams of a class are combinations of these diagrams. -/
theorem relationsAmong_le_supported :
    relationsAmong k κ P ≤ Finsupp.supported k k {D | P D} :=
  Submodule.span_le.mpr fun _ hx => hx.2

/-- For a larger class there are more relations. -/
theorem relationsAmong_mono (h : ∀ D, P D → Q D) : relationsAmong k κ P ≤ relationsAmong k κ Q :=
  Submodule.span_mono fun _ hx => ⟨hx.1, fun D hD => h D (hx.2 D hD)⟩

/-- The diagrams on a directed line with at most `n` external vertices. -/
def AtMost (n : ℕ) (D : TangleDiagram Unit) : Prop :=
  D.numLegs () ≤ n

/-- The STU relation at the places `i` and `i + 1` of a diagram with at most `n` external vertices
is one of the relations among such diagrams: `S_i D = D - U_i D` holds in `D_n / I_n`. -/
theorem stu_mem_relationsAmong (D : TangleDiagram Unit) {i n : ℕ} (h : i + 1 < D.numLegs ())
    (hD : AtMost n D) : single (D.fuseAt i) (1 : k) - single D 1 + single (D.swapAt i) 1 ∈
      relationsAmong k (fun _ => SiteKind.interval) (AtMost n) := by
  classical
  refine Submodule.subset_span ⟨fuseAt_sub_add_swapAt_mem_relators (Or.inl rfl) D h, fun E hE => ?_⟩
  have h₁ := D.numLegs_fuseAt h
  have h₂ := D.numLegs_swapAt i
  have hD' : D.numLegs () ≤ n := hD
  have hE' : E = D.fuseAt i ∨ E = D ∨ E = D.swapAt i := by
    by_contra hE'
    push Not at hE'
    refine Finsupp.mem_support_iff.mp hE ?_
    simp [hE'.1.symm, hE'.2.1.symm, hE'.2.2.symm]
  change E.numLegs () ≤ n
  rcases hE' with rfl | rfl | rfl <;> omega

/-- The relation that expresses two crossing chords by two chords side by side and a diagram with a
trivalent vertex is no relation among diagrams with at most three external vertices. -/
theorem stu_notMem_relationsAmong :
    single (parallelChords.fuseAt 1) (1 : ℚ) - single parallelChords 1 +
      single (parallelChords.swapAt 1) 1 ∉
        relationsAmong ℚ (fun _ => SiteKind.interval) (AtMost 3) := fun h => by
  have h₁ := relationsAmong_le_supported ℚ _ _ h
  have h₂ : parallelChords.fuseAt 1 ≠ parallelChords := fun h => by
    have := parallelChords.numLegs_fuseAt (i := 1) (by decide)
    rw [h] at this
    omega
  have h₃ : parallelChords.swapAt 1 ≠ parallelChords := fun h => by
    have hQ : ∃ a b l, parallelChords.legs () = a :: b :: l ∧
        parallelChords.graph.pair (Sum.inr a) = Sum.inr b := ⟨(0 : Fin 4), (1 : Fin 4), _, rfl, rfl⟩
    rw [← h, swapAt_of_lt parallelChords (i := 1) (by decide)] at hQ
    obtain ⟨a, b, l, hl, hp⟩ := hQ
    have hl' : ([0, 2, 1, 3] : List (Fin 4)) = a :: b :: l := hl
    obtain ⟨rfl, hl₂⟩ := List.cons_eq_cons.mp hl'
    obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hl₂
    exact absurd (Sum.inr_injective hp) (by decide)
  have h₄ : parallelChords.numLegs () ≤ 3 := h₁ (by simp [h₂, h₃])
  exact absurd h₄ (by decide)

/-- A diagram without trivalent vertices is not zero modulo the relations. -/
theorem single_notMem_relationsAmong [Nontrivial k] (D : TangleDiagram S)
    (hD : Fintype.card D.V = 0) : single D 1 ∉ relationsAmong k κ P := fun h =>
  of_ne_zero_of_card_eq_zero k κ D hD
    (LinearMap.mem_ker.mp
      (relationsAmong_true k κ ▸ relationsAmong_mono k κ P _ (fun _ _ => trivial) h))

end Published2.JacobiRelation.Sanity
