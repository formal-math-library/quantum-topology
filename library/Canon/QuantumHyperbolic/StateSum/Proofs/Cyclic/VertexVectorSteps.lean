/-
Charges along the steps of the sweep of a vertex.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.VertexVector
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.TwoThree
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.Bubble
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.Renaming
import Canon.RelativeModular.Spherical.StateSum.Proofs.Gauge.Complement
import Canon.RelativeModular.Spherical.StateSum.Proofs.Gauge.Start
import Canon.RelativeModular.Spherical.StateSum.Proofs.Gauge.Step

/-!
# Charges along the steps of a sweep

The three steps of the sweep of a vertex pass charges in both directions: the first split, by a
bubble and a 2–3 move; a step across one side, by a 2–3 move; and the exchange of the old and
the new vertex.

## Main results

* `SpineCalculus.TetComplex.Decoration.passes_split_singleton`: the first split.
* `SpineCalculus.TetComplex.IsSideStep.passes_split`: a step.
* `SpineCalculus.TetComplex.Decoration.passes_split_complement`: the exchange.
-/

noncomputable section

open QuantumHyperbolic
open scoped Classical

namespace SpineCalculus.TetComplex

open Dilogarithm

variable {K : TetComplex} {N : ℕ} [NeZero N] {v : K.Vertex} {X Y : Finset K.Tet}

namespace Decoration

variable (D : K.Decoration) (y : Fin 2 → ℂ)

/-- The last vector put at a vertex stays. -/
theorem setPoint_setPoint (z : Fin 2 → ℂ) : (D.setPoint v y).setPoint v z = D.setPoint v z := by
  simp [setPoint]

/-- Putting the vector of a vertex at it changes nothing. -/
theorem setPoint_self : D.setPoint v (D.point v) = D := by
  simp [setPoint]

/-- The new vector. -/
theorem point_setPoint : (D.setPoint v y).point v = y := by
  simp [setPoint]

/-- Edges away from the vertex keep their squared brackets. -/
theorem sqBracket_setPoint_of_notMem {e : K.Edge} (h : v ∉ K.ends e) :
    (D.setPoint v y).sqBracket e = D.sqBracket e := by
  obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
  have he := K.ends_edge t a b hab
  rw [he, Sym2.mem_iff, not_or] at h
  rw [(D.setPoint v y).sqBracket_eq he, D.sqBracket_eq he]
  simp [setPoint, Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]

/-- The exchange of the two vertices keeps the squared brackets, the vectors being exchanged. -/
theorem sqBracket_split_swap (hX : K.IsSplitSet v X) (hY : K.IsSplitSet v Y) (eS eN : K.Edge)
    (x : (splitData hX eS).complex.Edge) (x' : (splitData hY eN).complex.Edge)
    (h : x'.1 = K.swapEdge v x.1) :
    ((D.setPoint v y).split (D.point v) hY eN).sqBracket x' =
      (D.split y hX eS).sqBracket x := by
  rw [sqBracket_split, sqBracket_split, h]
  obtain ⟨⟨e, m⟩ | u, -⟩ := x
  · rw [setPoint_setPoint, setPoint_self]
    by_cases hv : v ∈ K.ends e
    · cases m <;> simp [swapEdge, hv]
    · cases m <;> simp [swapEdge, hv, sqBracket_setPoint_of_notMem D y hv]
  · simp only [swapEdge, Sum.elim_inr, point_setPoint]
    rw [det2_comm, neg_sq]

/-- **The exchange of the old and the new vertex passes charges.** -/
theorem passes_split_complement (hN : Odd N) (hX : K.IsSplitSet v X) (hY : K.IsSplitSet v Y)
    (hXY : ∀ t, (∃ i, K.vertex t i = v) → (t ∈ Y ↔ t ∉ X)) {eS eN : K.Edge}
    (hS : v ∈ K.ends eS) (hN' : v ∈ K.ends eN) (hne : eS ≠ eN)
    (hlink : ∀ e, e ∈ K.link ∧ v ∈ K.ends e ↔ e = eS ∨ e = eN) (hD : D.IsFull)
    (hD' : (D.setPoint v y).IsFull) (hy : det2 (D.point v) y ≠ 0) :
    (D.split y hX eS).Passes N ((D.setPoint v y).split (D.point v) hY eN) ∧
      ((D.setPoint v y).split (D.point v) hY eN).Passes N (D.split y hX eS) := by
  have key : ∀ (D : K.Decoration) (y : Fin 2 → ℂ) (X Y : Finset K.Tet) (hX : K.IsSplitSet v X)
      (hY : K.IsSplitSet v Y), (∀ t, (∃ i, K.vertex t i = v) → (t ∈ Y ↔ t ∉ X)) →
      ∀ eS eN : K.Edge, v ∈ K.ends eS → v ∈ K.ends eN → eS ≠ eN →
      (∀ e, e ∈ K.link ∧ v ∈ K.ends e ↔ e = eS ∨ e = eN) → D.IsFull →
      (D.setPoint v y).IsFull → det2 (D.point v) y ≠ 0 →
      (D.split y hX eS).Passes N ((D.setPoint v y).split (D.point v) hY eN) := by
    intro D y X Y hX hY hXY eS eN hS hN' hne hlink hD hD' hy
    exact (splitRenaming hX hY hXY hS hN' hne hlink).passes hN (D.isFull_split y hX eS hD hD' hy)
      fun e => D.sqBracket_split_swap y hX hY eS eN e _ rfl
  refine ⟨key D y X Y hX hY hXY eS eN hS hN' hne hlink hD hD' hy, ?_⟩
  have h := key (D.setPoint v y) (D.point v) Y X hY hX (complement_symm hXY) eN eS hN' hS hne.symm
    (fun e => (hlink e).trans or_comm) hD' (by rwa [setPoint_setPoint, setPoint_self])
    (by rwa [point_setPoint, det2_comm, neg_ne_zero])
  rwa [setPoint_setPoint, setPoint_self, point_setPoint] at h

end Decoration

/-- In a split with a side that looks out every vertex is a vertex of a tetrahedron. -/
theorem exists_vertex_splitData (hK : ∀ z : K.Vertex, ∃ t a, K.vertex t a = z)
    (hX : K.IsSplitSet v X) (eS : K.Edge) (p : K.CutSide v X)
    (z : (splitData hX eS).complex.Vertex) :
    ∃ t a, (splitData hX eS).complex.vertex t a = z := by
  rcases z with _ | z
  · exact ⟨.inl p.1.1, p.1.2.2, if_pos ⟨p.2.1, p.2.2.1⟩⟩
  by_cases hz : z = v
  · subst hz
    exact ⟨.inr p, p.1.2.2, (if_neg p.2.2.2.1).trans (congrArg some p.2.2.1)⟩
  · obtain ⟨t, a, rfl⟩ := hK z
    exact ⟨.inl t, a, if_neg fun h => hz h.2⟩

/-- **A step across one side passes charges.** -/
theorem IsSideStep.passes_split {t : K.Tet} {P : Equiv.Perm (Fin 4)}
    (h : K.IsSideStep v X t P) (hN : Odd N) (hK : ∀ z : K.Vertex, ∃ t a, K.vertex t a = z)
    (hX : K.IsSplitSet v X) (hX' : K.IsSplitSet v (insert t X)) {eS : K.Edge}
    (hS : K.edge t (P 0) (P 2) ≠ eS) {D : K.Decoration} {y : Fin 2 → ℂ} (hD : D.IsFull)
    (hD' : (D.setPoint v y).IsFull) (hy : det2 (D.point v) y ≠ 0) :
    (D.split y hX eS).Passes N (D.split y hX' eS) ∧
      (D.split y hX' eS).Passes N (D.split y hX eS) := by
  have hne := exists_vertex_splitData hK hX' eS (h.newSide 1 (.inl rfl))
  have hDD' : ∀ e, (D.split y hX' eS).sqBracket ((h.twoThree hX hX' eS hS).edgeMap (.inl e)) =
      (D.split y hX eS).sqBracket e := fun e => by
    rw [Decoration.sqBracket_split, Decoration.sqBracket_split, h.edgeMap_inl_val]
  have hfull := D.isFull_split y hX' eS hD hD' hy
  exact ⟨(h.twoThree hX hX' eS hS).passes_big hN hne hfull hDD',
    (h.twoThree hX hX' eS hS).passes_small hN hne hfull hDD'⟩

namespace Pillow

variable (P : K.Pillow) (hX : K.IsSplitSet P.centre {P.base}) (D : K.Decoration) (y : Fin 2 → ℂ)

/-- The decoration after the bubble. -/
def decoration : P.complex.Decoration where
  value e z := (D.split y hX P.linkEdge).value (P.splitEdgeEquiv hX (.inl e)) z
  value_inv e u w h := (D.split y hX P.linkEdge).value_inv _ u w <| by
    show (P.split hX).ends ((P.splitMove hX).edgeMap (.inl e)) = _
    rw [(P.splitMove hX).ends_edgeMap, h]
    rfl
  value_mul := by
    set Ψ := D.split y hX P.linkEdge
    have hkept : ∀ (t : P.Kept) a b c, a ≠ b → b ≠ c → a ≠ c →
        Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge (P.tetBefore (.inl t)) a c)))
            (P.vertex (P.tetBefore (.inl t)) a) =
          Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge (P.tetBefore (.inl t)) a b)))
              (P.vertex (P.tetBefore (.inl t)) a) *
            Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge (P.tetBefore (.inl t)) b c)))
              (P.vertex (P.tetBefore (.inl t)) b) := by
      intro t a b c hab hbc hac
      have h := Ψ.value_mul ((P.splitMove hX).tet' (.inl t)) a b c hab hbc hac
      have he := fun a b h => (P.splitMove hX).edge_kept t a b h
      have hv := fun a => (P.splitMove hX).vertex_kept t a
      exact (congrArg₂ Ψ.value (he a c hac).symm (hv a).symm).trans (h.trans (congrArg₂ (· * ·)
        (congrArg₂ Ψ.value (he a b hab) (hv a)) (congrArg₂ Ψ.value (he b c hbc) (hv b))))
    intro t a b c hab hbc hac
    change Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge t a c))) (P.vertex t a) =
      Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge t a b))) (P.vertex t a) *
        Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge t b c))) (P.vertex t b)
    rcases t with t | j
    · exact D.value_mul t a b c hab hbc hac
    · rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · exact hkept (.inr ()) a b c hab hbc hac
      · rw [← (P.mirror 1 a).1, ← (P.mirror 1 b).1, ← (P.mirror 1 c).2 a, ← (P.mirror 1 b).2 a,
          ← (P.mirror 1 c).2 b]
        exact hkept (.inr ()) _ _ _ ((Equiv.injective _).ne hab) ((Equiv.injective _).ne hbc)
          ((Equiv.injective _).ne hac)
  point := (D.split y hX P.linkEdge).point

/-- The 2–3 move keeps the squared brackets of the kept edges. -/
theorem sqBracket_decoration (e : P.complex.Edge) :
    (D.split y hX P.linkEdge).sqBracket ((P.splitMove hX).edgeMap (.inl e)) =
      (P.decoration hX D y).sqBracket e := by
  obtain ⟨⟨u, w⟩, he⟩ : ∃ p : P.complex.Vertex × P.complex.Vertex,
      P.complex.ends e = s(p.1, p.2) :=
    Sym2.ind (fun u w => ⟨(u, w), rfl⟩) (P.complex.ends e)
  have he' : (P.split hX).ends ((P.splitMove hX).edgeMap (.inl e)) = s(u, w) := by
    rw [(P.splitMove hX).ends_edgeMap, he]
    rfl
  rw [(D.split y hX P.linkEdge).sqBracket_eq he', (P.decoration hX D y).sqBracket_eq he]
  rfl

/-- The bubble and the 2–3 move pass charges in both directions. -/
theorem passes (hN : Odd N) (hK : ∀ z : K.Vertex, ∃ t a, K.vertex t a = z) (hD : D.IsFull)
    (hD' : (D.setPoint P.centre y).IsFull) (hy : det2 (D.point P.centre) y ≠ 0) :
    D.Passes N (D.split y hX P.linkEdge) ∧ (D.split y hX P.linkEdge).Passes N D := by
  have hfull := D.isFull_split y hX P.linkEdge hD hD' hy
  have hDD' := P.sqBracket_decoration hX D y
  have hb : (P.decoration hX D y).IsFull := fun e => by
    rw [← hDD' e]
    exact hfull _
  have hbub : ∀ e, (P.decoration hX D y).sqBracket (P.bubble.edge (.inl e)) = D.sqBracket e :=
    fun e => by
      rw [← hDD', D.sqBracket_split y hX P.linkEdge]
      rfl
  have hcard : Fintype.card P.complex.Vertex = Fintype.card K.Vertex + 1 := Fintype.card_option
  have hne := exists_vertex_splitData hK hX P.linkEdge (P.cut 1 (by decide))
  exact ⟨(P.bubble.passes_big hN hcard hb hbub fun v => Option.some_ne_none v).trans
      ((P.splitMove hX).passes_big hN hne hfull hDD'),
    ((P.splitMove hX).passes_small hN hne hfull hDD').trans
      (P.bubble.passes_small hN hcard hb hbub)⟩

end Pillow

/-- **The first split passes charges.** -/
theorem Decoration.passes_split_singleton (hN : Odd N)
    (hK : ∀ z : K.Vertex, ∃ t a, K.vertex t a = z) {t₀ : K.Tet} {i s : Fin 4}
    (hi : K.vertex t₀ i = v) (his : s ≠ i) (hl : K.edge t₀ i s ∈ K.link)
    (hX : K.IsSplitSet v {t₀}) {D : K.Decoration} {y : Fin 2 → ℂ} (hD : D.IsFull)
    (hD' : (D.setPoint v y).IsFull) (hy : det2 (D.point v) y ≠ 0) :
    D.Passes N (D.split y hX (K.edge t₀ i s)) ∧
      (D.split y hX (K.edge t₀ i s)).Passes N D := by
  obtain ⟨P, rfl, rfl, rfl⟩ := exists_pillow t₀ his.symm hl
  subst hi
  exact P.passes hX D y hN hK hD hD' hy

end SpineCalculus.TetComplex

end
