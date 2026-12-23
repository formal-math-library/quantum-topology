import Canon.WFoam.Wiring
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Tactic

/-!
# Tests for wiring diagrams

Examples of directed wiring diagrams (the identity on any list of ends, the closure of a
strand, a diagram with a closed circle, diagrams with two and with three inputs), what fails
to be one (a wire from a boundary point to itself, a wire between two points where wires
start), the numbering of the boundary points, and the first properties: the pairing is an
involution without fixed points that exchanges the points where wires start and stop, so there
are as many of the one kind as of the other, and a diagram without inputs has an even number
of output ends. Forgetting the directions gives the wiring diagrams of the source: every
pairing of the boundary points is the pairing of a directed wiring diagram for suitable
directions of the ends. The composite of two wiring diagrams is built by following the wires
through the glued points; composing with the closure of a strand creates a closed circle, and
the identity diagrams are units for the composition on both sides. The composite
`D(D₁, …, Dₘ)` in all the inputs at once is the composite with the disjoint union of the
`Dᵢ`. The skeleton `P` of a crossing is a wiring diagram without inputs, one of the two with
its ends, and the skeleton of a composite is computed by composing wiring diagrams.
Without directions a wiring diagram is a pairing of its boundary points with a number of
closed circles, as in Definition 2.9 of the source: any two points may be joined, only the
numbers of the ends matter, the number of boundary points is even, and the directed wiring
diagrams are those whose wires respect the directions.
-/

namespace WFoamB.WiringSanity

open WiringDiagram

/-- The points of a wiring diagram from one strand to one strand: a wire stops at the outgoing
end of the output and at the incoming end of the input. -/
theorem wireStops_strand :
    wireStops [[false, true]] [false, true] = [false, true, true, false] := by
  decide

/-- The boundary points are the ends of the output and of all the inputs. -/
theorem wireStops_length (ins : List (List Bool)) (out : List Bool) :
    (wireStops ins out).length = out.length + (ins.map List.length).sum := by
  simp [wireStops, List.length_flatten, Function.comp_def]

/-- The identity wiring diagram on one strand: the incoming end of the output is joined to the
incoming end of the input, and the outgoing end of the input to that of the output. -/
def idStrand : WiringDiagram [[false, true]] [false, true] :=
  ofList [2, 3, 0, 1] 0 (by decide)

/-- The closure of a strand: the two ends of the input are joined, and the output is empty. -/
def closure : WiringDiagram [[false, true]] [] :=
  ofList [1, 0] 0 (by decide)

/-- The wiring diagram with no input that is a through strand and a closed circle. -/
def strandAndCircle : WiringDiagram [] [false, true] :=
  ofList [1, 0] 1 (by decide)

/-- The wiring diagram with no input that is a through strand. -/
def strandOnly : WiringDiagram [] [false, true] :=
  ofList [1, 0] 0 (by decide)

/-- The wiring diagram with two inputs that puts a strand after a strand: the incoming end of
the output is wired to the incoming end of the first input, the outgoing end of the first
input to the incoming end of the second, and the outgoing end of the second input to the
outgoing end of the output. -/
def stackStrands : WiringDiagram [[false, true], [false, true]] [false, true] :=
  ofList [2, 5, 0, 4, 3, 1] 0 (by decide)

/-- A wiring diagram with three inputs of four ends each and an output of six ends, the sizes
of the example drawn in the source: the three incoming ends of the output are wired to the
first incoming ends of the inputs, a second outgoing end of each input to an outgoing end of
the output, and the remaining ends of the inputs to each other in a cycle. -/
def threeInputs : WiringDiagram [[false, false, true, true], [false, false, true, true],
    [false, false, true, true]] [false, false, false, true, true, true] :=
  ofList [6, 10, 14, 9, 13, 17, 0, 16, 11, 3, 1, 8, 15, 4, 2, 12, 7, 5] 0 (by decide)

theorem idStrand_pair :
    (List.finRange 4).map (fun p => (idStrand.pair p : ℕ)) = [2, 3, 0, 1] := by
  decide

theorem closure_pair : (List.finRange 2).map (fun p => (closure.pair p : ℕ)) = [1, 0] := by
  decide

theorem strandAndCircle_circles : strandAndCircle.circles = 1 :=
  rfl

/-- The closed circles are part of a wiring diagram: the strand with a circle and the strand
alone have the same wires and are different diagrams. -/
theorem strandAndCircle_ne_strandOnly :
    strandAndCircle.pair = strandOnly.pair ∧ strandAndCircle ≠ strandOnly :=
  ⟨rfl, fun h => absurd (congrArg WiringDiagram.circles h) (by decide)⟩

/-- The wires of the diagram that stacks two strands. -/
theorem stackStrands_pair :
    (List.finRange 6).map (fun p => (stackStrands.pair p : ℕ)) = [2, 5, 0, 4, 3, 1] := by
  decide

/-- The diagram with three inputs has eighteen boundary points and nine wires; the first
incoming end of the output is wired to the first input, and the second end of the first
input to the third input. -/
theorem threeInputs_pair :
    (List.finRange 18).map (fun p => (threeInputs.pair p : ℕ)) =
      [6, 10, 14, 9, 13, 17, 0, 16, 11, 3, 1, 8, 15, 4, 2, 12, 7, 5] ∧
    threeInputs.starts.length = 9 := by
  decide

/-- The wires of the identity diagram start at the incoming end of the output and at the
outgoing end of the input. -/
theorem idStrand_starts : idStrand.starts.map (fun p => (p : ℕ)) = [0, 3] := by
  decide

/-- The list of partners and the number of circles are what `ofList` records. -/
theorem ofList_pair {ins : List (List Bool)} {out : List Bool} (l : List ℕ) (c : ℕ)
    (h : IsDirectedPairing (wireStops ins out) (listPair (wireStops ins out).length l))
    (p : Fin (wireStops ins out).length) :
    ((ofList l c h).pair p : ℕ) = l.getD p (wireStops ins out).length ∧
      (ofList l c h).circles = c := by
  refine ⟨?_, rfl⟩
  change ((listPair (wireStops ins out).length l p : Fin _) : ℕ) = _
  by_cases hq : l.getD p (wireStops ins out).length < (wireStops ins out).length
  · unfold listPair
    rw [dif_pos hq]
  · exfalso
    have h2 := (h p).2
    have h3 : listPair (wireStops ins out).length l p = p := by
      unfold listPair
      rw [dif_neg hq]
    simp only [h3] at h2
    cases hb : (wireStops ins out)[p] <;> simp [hb] at h2

/-- The pairing is an involution. -/
theorem pair_involutive {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) :
    Function.Involutive D.pair :=
  fun p => (D.isPairing p).1

/-- No wire joins a boundary point to itself. -/
theorem pair_ne_self {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (p : Fin (wireStops ins out).length) : D.pair p ≠ p := by
  intro h
  have := (D.isPairing p).2
  simp only [h] at this
  cases hb : (wireStops ins out)[p] <;> simp [hb] at this

/-- No wire joins two points at which wires start: in a diagram from one strand to one strand,
the incoming end of the output is not joined to the outgoing end of the input. -/
theorem pair_zero_ne_three (D : WiringDiagram [[false, true]] [false, true])
    (p : Fin (wireStops [[false, true]] [false, true]).length) (hp : (p : ℕ) = 0) :
    (D.pair p : ℕ) ≠ 3 := by
  intro h
  have key : ∀ p q : Fin (wireStops [[false, true]] [false, true]).length, (p : ℕ) = 0 →
      (q : ℕ) = 3 → (wireStops [[false, true]] [false, true]).get q ≠
        !(wireStops [[false, true]] [false, true]).get p := by
    decide
  exact key p (D.pair p) hp h (D.isPairing p).2

/-- The identity wiring diagram of a single outgoing end exists. -/
theorem nonempty_single : Nonempty (WiringDiagram [[true]] [true]) :=
  ⟨ofList [1, 0] 0 (by decide)⟩

/-- There is no wiring diagram without inputs whose output is a single end. -/
theorem isEmpty_single : IsEmpty (WiringDiagram [] [true]) := by
  refine ⟨fun D => ?_⟩
  have key : ∀ p q : Fin (wireStops [] [true]).length,
      (wireStops [] [true]).get q ≠ !(wireStops [] [true]).get p := by
    decide
  exact key ⟨0, Nat.succ_pos 0⟩ (D.pair ⟨0, Nat.succ_pos 0⟩)
    (D.isPairing ⟨0, Nat.succ_pos 0⟩).2

/-- The pairing exchanges the points where wires start with the points where they stop. -/
theorem pair_mem_starts_iff {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (p : Fin (wireStops ins out).length) :
    D.pair p ∈ D.starts ↔ p ∉ D.starts := by
  have := (D.isPairing p).2
  simp only [starts, List.mem_filter, List.mem_finRange, true_and, Fin.getElem_fin] at this ⊢
  cases hb : (wireStops ins out)[(p : ℕ)] <;> simp_all

/-- There is one point where a wire starts for each `false` in the list of the boundary
points. -/
theorem length_starts {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) :
    D.starts.length = (wireStops ins out).count false := by
  have h : (wireStops ins out).count false =
      ((List.finRange (wireStops ins out).length).map (wireStops ins out).get).count false := by
    rw [List.map_get_finRange]
  rw [h, List.count, List.countP_map, List.countP_eq_length_filter, starts]
  congr 2
  funext p
  simp only [Fin.getElem_fin, Function.comp_apply, List.get_eq_getElem]
  cases (wireStops ins out)[(p : ℕ)] <;> rfl

/-- There are as many points where a wire stops as points where a wire starts: the number of
boundary points is twice the number of wires. -/
theorem two_mul_length_starts {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) : 2 * D.starts.length = (wireStops ins out).length := by
  classical
  set N := (wireStops ins out).length with hN
  set s : Finset (Fin N) := Finset.univ.filter (fun p => (wireStops ins out)[p] = false) with hs
  have h1 : D.starts.length = s.card := by
    have hnd : D.starts.Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext p
    simp [starts, hs]
  have h2 : sᶜ.card = s.card := by
    refine Finset.card_bij' (fun p _ => D.pair p) (fun p _ => D.pair p) ?_ ?_ ?_ ?_
    · intro p hp
      have := (D.isPairing p).2
      simp only [hs, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_false] at hp ⊢
      rw [this, hp]; rfl
    · intro p hp
      have := (D.isPairing p).2
      simp only [hs, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_false] at hp ⊢
      rw [this, hp]; rfl
    · intro p _; exact (D.isPairing p).1
    · intro p _; exact (D.isPairing p).1
  have h3 := Finset.card_compl_add_card s
  rw [Fintype.card_fin] at h3
  omega

/-- The wires match the incoming ends of the output and the outgoing ends of the inputs with
the outgoing ends of the output and the incoming ends of the inputs, so the two counts
agree. -/
theorem count_sources_eq_count_sinks {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) :
    out.count false + ins.flatten.count true = out.count true + ins.flatten.count false := by
  have h := two_mul_length_starts D
  rw [length_starts] at h
  have hlen : ∀ l : List Bool, l.count true + l.count false = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp <;> omega
  have hnot : ∀ (l : List Bool) (b : Bool), (l.map not).count b = l.count (!b) := by
    intro l b
    induction l with
    | nil => rfl
    | cons c l ih => cases b <;> cases c <;> simp [ih]
  have h1 := hlen out
  have h2 := hlen ins.flatten
  simp only [wireStops, List.count_append, List.length_append, List.length_map, hnot,
    Bool.not_false] at h
  omega

/-- A wiring diagram without inputs pairs the incoming ends of its output with the outgoing
ones, so the output has as many ends of the one kind as of the other. -/
theorem count_out_eq (out : List Bool) (D : WiringDiagram [] out) :
    out.count false = out.count true := by
  simpa using count_sources_eq_count_sinks D

/-- A wiring diagram without inputs has an even number of output ends: the circuits with `n`
legs of the circuit algebra of skeleta exist only for even `n`. -/
theorem even_length_out (out : List Bool) (D : WiringDiagram [] out) : Even out.length := by
  have h := two_mul_length_starts D
  have h2 := wireStops_length [] out
  simp only [List.map_nil, List.sum_nil, add_zero] at h2
  exact ⟨D.starts.length, by omega⟩

/-- The inputs are numbered in order after the output: with a first input of two outgoing
ends and a second input of one incoming end, the outgoing end of the output can be wired to
the first end of the first input, where a wire starts, and never to the end of the second
input, where a wire stops. -/
theorem pair_first_input :
    (∃ D : WiringDiagram [[true, true], [false]] [true],
      (D.pair ⟨0, Nat.succ_pos 3⟩ : ℕ) = 1) ∧
    ∀ D : WiringDiagram [[true, true], [false]] [true],
      (D.pair ⟨0, Nat.succ_pos 3⟩ : ℕ) ≠ 3 := by
  refine ⟨⟨ofList [1, 0, 3, 2] 0 (by decide), by decide⟩, fun D h => ?_⟩
  have key : ∀ q : Fin (wireStops [[true, true], [false]] [true]).length, (q : ℕ) = 3 →
      (wireStops [[true, true], [false]] [true]).get q ≠
        !(wireStops [[true, true], [false]] [true]).get ⟨0, Nat.succ_pos 3⟩ := by
    decide
  exact key _ h (D.isPairing ⟨0, Nat.succ_pos 3⟩).2

/-! ### The wiring diagrams of the source -/

/-- Forgetting the directions gives the wiring diagrams of the source, and all of them: every
pairing of the `m + l.sum` boundary points of an output with `m` ends and inputs with the
numbers `l` of ends, that is every involution without fixed points, with any number `c` of
closed circles, is the pairing of a directed wiring diagram with these numbers of ends, for
suitable directions of the ends. (A wire is directed from its lower end to its higher end.) -/
theorem exists_directions (m : ℕ) (l : List ℕ) (c : ℕ) (σ : Fin (m + l.sum) → Fin (m + l.sum))
    (hσ : ∀ p, σ (σ p) = p ∧ σ p ≠ p) :
    ∃ (out : List Bool) (ins : List (List Bool)) (D : WiringDiagram ins out),
      out.length = m ∧ ins.map List.length = l ∧ D.circles = c ∧
      ∀ (p : Fin (wireStops ins out).length) (q : Fin (m + l.sum)), (p : ℕ) = q →
        (D.pair p : ℕ) = σ q := by
  set W : List Bool := List.ofFn fun p : Fin (m + l.sum) => decide ((σ p : ℕ) < p) with hWdef
  have hWlen : W.length = m + l.sum := by simp [W]
  have hrest : ((W.drop m).map not).length = l.sum := by simp [hWlen]
  have hW : wireStops (((W.drop m).map not).splitWrtCompositionAux l) (W.take m) = W := by
    unfold wireStops
    rw [List.flatten_splitWrtCompositionAux hrest.symm, List.map_map,
      show (not ∘ not) = id from funext Bool.not_not, List.map_id, List.take_append_drop]
  have hlen : (wireStops (((W.drop m).map not).splitWrtCompositionAux l) (W.take m)).length =
      m + l.sum := by rw [hW, hWlen]
  have hget : ∀ p : Fin (wireStops (((W.drop m).map not).splitWrtCompositionAux l)
      (W.take m)).length,
      (wireStops (((W.drop m).map not).splitWrtCompositionAux l) (W.take m))[p] =
        decide ((σ (Fin.cast hlen p) : ℕ) < (Fin.cast hlen p : ℕ)) := by
    intro p
    rw [Fin.getElem_fin, List.getElem_of_eq hW p.2, List.getElem_ofFn]
    rfl
  refine ⟨W.take m, ((W.drop m).map not).splitWrtCompositionAux l,
    ⟨fun p => Fin.cast hlen.symm (σ (Fin.cast hlen p)), fun p => ⟨?_, ?_⟩, c⟩, ?_, ?_, rfl, ?_⟩
  · apply Fin.ext
    simp [(hσ _).1]
  · have h1 := (hσ (Fin.cast hlen p)).1
    have h3 : (σ (Fin.cast hlen p) : ℕ) ≠ (Fin.cast hlen p : ℕ) :=
      fun h => (hσ (Fin.cast hlen p)).2 (Fin.ext h)
    rw [hget, hget, ← decide_not, decide_eq_decide]
    change (σ (σ (Fin.cast hlen p)) : ℕ) < (σ (Fin.cast hlen p) : ℕ) ↔ _
    rw [h1]
    omega
  · simp [hWlen]
  · exact List.map_length_splitWrtCompositionAux (by rw [hrest])
  · intro p q hpq
    have : Fin.cast hlen p = q := Fin.ext hpq
    simp [this]

/-! ### The identity wiring diagrams -/

/-- The boundary points of a wiring diagram with one input equal to the output: the ends of
the output, then the same ends again with a wire stopping where it started before. -/
theorem wireStops_self (out : List Bool) : wireStops [out] out = out ++ out.map not := by
  simp [wireStops]

theorem length_wireStops_self (out : List Bool) :
    (wireStops [out] out).length = out.length + out.length := by
  simp [wireStops]

/-- The identity wiring diagram on any list of ends: every end of the output is wired to the
same end of the input, and there is no closed circle. -/
def idWiring (out : List Bool) : WiringDiagram [out] out where
  pair p :=
    if h : (p : ℕ) < out.length then
      ⟨(p : ℕ) + out.length, by have := length_wireStops_self out; omega⟩
    else ⟨(p : ℕ) - out.length, by have := p.2; have := length_wireStops_self out; omega⟩
  isPairing p := by
    have hp := p.2
    have hlen := length_wireStops_self out
    by_cases h : (p : ℕ) < out.length
    · refine ⟨?_, ?_⟩
      · apply Fin.ext
        simp [h]
      · simp only [dif_pos h, Fin.getElem_fin, wireStops_self]
        rw [List.getElem_append_right (by omega), List.getElem_append_left h]
        simp
    · have h' : (p : ℕ) - out.length < out.length := by omega
      refine ⟨?_, ?_⟩
      · apply Fin.ext
        simp [h, h']
        omega
      · simp only [dif_neg h, Fin.getElem_fin, wireStops_self]
        rw [List.getElem_append_left h', List.getElem_append_right (by omega)]
        simp
  circles := 0

/-- The identity wiring diagram wires the end number `i` of the output to the end number `i`
of the input, and it has no closed circle. -/
theorem idWiring_pair (out : List Bool) (i : ℕ) (hi : i < out.length) :
    (∀ h : i < (wireStops [out] out).length,
        ((idWiring out).pair ⟨i, h⟩ : ℕ) = i + out.length) ∧
      (∀ h : i + out.length < (wireStops [out] out).length,
        ((idWiring out).pair ⟨i + out.length, h⟩ : ℕ) = i) ∧
      (idWiring out).circles = 0 := by
  simp [idWiring, hi]

/-- The identity wiring diagram on one strand is the diagram `idStrand` above. -/
theorem idWiring_strand : (idWiring [false, true]).pair = idStrand.pair := by
  decide

/-! ### Composition of wiring diagrams -/

section Walk

variable {X : Type} (σ γ : X → X) (O : X → Bool)

/-- Follow wires until an outer point is reached: from an outer point the walk stops; from
another point it crosses to the point glued to it (`γ`) and follows the wire there (`σ`).
The first argument bounds the number of steps. -/
def walk : ℕ → X → X
  | 0, x => x
  | k + 1, x => if O x then x else walk k (σ (γ x))

/-- A walk with enough steps stops at the first outer point of the sequence
`x, σ (γ x), σ (γ (σ (γ x))), …`. -/
theorem walk_eq_iterate (k m : ℕ) (x : X) (hm : m ≤ k) (h1 : O ((σ ∘ γ)^[m] x) = true)
    (h2 : ∀ i < m, O ((σ ∘ γ)^[i] x) = false) : walk σ γ O k x = (σ ∘ γ)^[m] x := by
  induction k generalizing m x with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ k ih =>
    by_cases hx : O x = true
    · have hm0 : m = 0 := by
        by_contra hne
        have := h2 0 (by omega)
        simp [hx] at this
      subst hm0
      simp [walk, hx]
    · have hm0 : m ≠ 0 := by
        rintro rfl
        exact hx h1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [walk, if_neg hx, Function.iterate_succ_apply]
      apply ih m _ (by omega)
      · rwa [Function.iterate_succ_apply] at h1
      · intro i hi
        have := h2 (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this

/-- A walk from an outer point stops there. -/
theorem walk_of_outer (k : ℕ) (x : X) (h : O x = true) : walk σ γ O k x = x :=
  walk_eq_iterate σ γ O k 0 x (Nat.zero_le _) h (by simp)

/-- A walk from a point that is not outer to an outer point takes one step. -/
theorem walk_one (k : ℕ) (hk : 1 ≤ k) (x : X) (h : O x = false) (h' : O (σ (γ x)) = true) :
    walk σ γ O k x = σ (γ x) :=
  walk_eq_iterate σ γ O k 1 x hk h' (by
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using h)

variable [Fintype X] (hσ : ∀ x, σ (σ x) = x) (hγ : ∀ x, γ (γ x) = x)
  (hO : ∀ x, O x = true → γ x = x)

include hσ hγ hO

/-- The walk from an outer point reaches an outer point again, within as many steps as there
are points: otherwise it would run into a cycle, which cannot contain its outer starting
point. -/
theorem exists_outer (p : X) (hp : O p = true) :
    ∃ m, m ≤ Fintype.card X ∧ O ((σ ∘ γ)^[m] (σ p)) = true := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (σ ∘ γ) := by
    intro x y hxy
    have h1 : σ (γ x) = σ (γ y) := hxy
    have h2 := congrArg σ h1
    rw [hσ, hσ] at h2
    have h3 := congrArg γ h2
    rwa [hγ, hγ] at h3
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card X + 1) => (σ ∘ γ)^[(i : ℕ)] (σ p)) (by simp)
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hf.symm (by
      have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      omega)
  have hf' : (σ ∘ γ)^[(i : ℕ)] (σ p) = (σ ∘ γ)^[(i : ℕ)] ((σ ∘ γ)^[(j : ℕ) - i] (σ p)) := by
    rw [← Function.iterate_add_apply]
    have : (i : ℕ) + ((j : ℕ) - i) = j := by omega
    rw [this]
    exact hf
  have h0 := (hinj.iterate _) hf'
  obtain ⟨t, ht⟩ : ∃ t, (j : ℕ) - i = t + 1 := ⟨(j : ℕ) - i - 1, by omega⟩
  rw [ht, Function.iterate_succ_apply'] at h0
  have h1 : σ p = σ (γ ((σ ∘ γ)^[t] (σ p))) := h0
  have h2 := congrArg σ h1
  rw [hσ, hσ] at h2
  have h3 := congrArg γ h2
  rw [hγ, hO p hp] at h3
  have h4 := hcon t (by have := j.2; omega)
  rw [← h3] at h4
  exact h4 hp

/-- The walk from an outer point ends at an outer point, and the walk from that point leads
back. -/
theorem walk_walk (N : ℕ) (hN : Fintype.card X ≤ N) (p : X) (hp : O p = true) :
    O (walk σ γ O N (σ p)) = true ∧ walk σ γ O N (σ (walk σ γ O N (σ p))) = p := by
  classical
  have hex := exists_outer σ γ O hσ hγ hO p hp
  have hex' : ∃ m, O ((σ ∘ γ)^[m] (σ p)) = true := by
    obtain ⟨m, -, h⟩ := hex
    exact ⟨m, h⟩
  set m := Nat.find hex' with hm
  have hm1 : O ((σ ∘ γ)^[m] (σ p)) = true := Nat.find_spec hex'
  have hm2 : ∀ i < m, O ((σ ∘ γ)^[i] (σ p)) = false := by
    intro i hi
    have := Nat.find_min hex' hi
    simpa using this
  have hmN : m ≤ N := by
    obtain ⟨m', hm', h⟩ := hex
    exact ((Nat.find_min' hex' h).trans hm').trans hN
  have hq := walk_eq_iterate σ γ O _ m (σ p) hmN hm1 hm2
  rw [hq]
  refine ⟨hm1, ?_⟩
  have hOγ : ∀ z, O z = false → O (γ z) = false := by
    intro z hz
    by_contra h
    have h' : O (γ z) = true := by simpa using h
    have := hO _ h'
    rw [hγ] at this
    rw [← this, hz] at h'
    exact Bool.false_ne_true h'
  have key : ∀ i, i ≤ m → (σ ∘ γ)^[i] (σ ((σ ∘ γ)^[m] (σ p))) =
      if i = m then p else γ ((σ ∘ γ)^[m - 1 - i] (σ p)) := by
    intro i
    induction i with
    | zero =>
      intro _
      by_cases h0 : m = 0
      · simp [h0, hσ]
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [if_neg (Ne.symm h0), ht]
        simp only [Function.iterate_zero, id_eq, Nat.succ_sub_one, Nat.sub_zero]
        rw [Function.iterate_succ_apply']
        exact hσ _
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), if_neg (by omega)]
      change σ (γ (γ _)) = _
      rw [hγ]
      by_cases h1 : i + 1 = m
      · rw [if_pos h1]
        have : m - 1 - i = 0 := by omega
        rw [this]
        exact hσ _
      · rw [if_neg h1]
        have : m - 1 - i = (m - 1 - (i + 1)) + 1 := by omega
        rw [this, Function.iterate_succ_apply']
        exact hσ _
  have hfin := key m le_rfl
  rw [if_pos rfl] at hfin
  refine (walk_eq_iterate σ γ O _ m _ hmN ?_ ?_).trans hfin
  · rw [hfin]
    exact hp
  · intro i hi
    rw [key i hi.le, if_neg (by omega)]
    exact hOγ _ (hm2 _ (by omega))

omit [Fintype X] hσ hγ hO in
/-- Along a walk the kind of the point (a wire starts or stops there) does not change, when
following a wire and crossing at a glued point both change it. -/
theorem flag_walk (w : X → Bool) (hwσ : ∀ x, w (σ x) = !w x)
    (hwγ : ∀ x, O x = false → w (γ x) = !w x) (k : ℕ) (x : X) :
    w (walk σ γ O k x) = w x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases hx : O x = true
    · simp [walk, hx]
    · rw [walk, if_neg hx, ih, hwσ, hwγ _ (by simpa using hx), Bool.not_not]

end Walk

section Comp

variable {n out : List Bool} {ins : List (List Bool)}

theorem length_wireStops_one (n out : List Bool) :
    (wireStops [n] out).length = out.length + n.length := by
  simp [wireStops]

theorem length_wireStops_flatten (ins : List (List Bool)) (out : List Bool) :
    (wireStops ins out).length = out.length + ins.flatten.length := by
  unfold wireStops
  rw [List.length_append, List.length_map]

/-- The point glued to a point when a diagram with inputs `ins` and output `n` is plugged
into the only input of a diagram with output `out`: the end number `k` of the input of the
outer diagram, `Sum.inl (out.length + k)`, is glued to the end number `k` of the output of
the inner diagram, `Sum.inr k`; the other points, which are the boundary points of the
composite, are glued to nothing and sent to themselves. -/
def glue (n out : List Bool) (ins : List (List Bool)) :
    Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length →
      Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length
  | Sum.inl i =>
    if h : out.length ≤ (i : ℕ) then
      Sum.inr ⟨(i : ℕ) - out.length, by
        have := i.2; have := length_wireStops_one n out
        have := length_wireStops_flatten ins n; omega⟩
    else Sum.inl i
  | Sum.inr j =>
    if h : (j : ℕ) < n.length then
      Sum.inl ⟨out.length + (j : ℕ), by have := length_wireStops_one n out; omega⟩
    else Sum.inr j

/-- The boundary points of the composite among the points of the two diagrams: the ends of
the output of the outer diagram and the ends of the inputs of the inner diagram. -/
def isOuter (n out : List Bool) (ins : List (List Bool)) :
    Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length → Bool
  | Sum.inl i => decide ((i : ℕ) < out.length)
  | Sum.inr j => decide (n.length ≤ (j : ℕ))

/-- A boundary point of the composite, as a point of the outer or of the inner diagram. -/
def ofPoint (n : List Bool) (p : Fin (wireStops ins out).length) :
    Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length :=
  if h : (p : ℕ) < out.length then
    Sum.inl ⟨p, by have := length_wireStops_one n out; omega⟩
  else
    Sum.inr ⟨(p : ℕ) - out.length + n.length, by
      have := p.2; have := length_wireStops_flatten ins out
      have := length_wireStops_flatten ins n; omega⟩

/-- The boundary point of the composite that a point of the outer or of the inner diagram
is; the point `p₀` stands in for the glued points. -/
def toPoint (p₀ : Fin (wireStops ins out).length) :
    Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length →
      Fin (wireStops ins out).length
  | Sum.inl i =>
    if h : (i : ℕ) < out.length then
      ⟨i, by have := length_wireStops_flatten ins out; omega⟩
    else p₀
  | Sum.inr j =>
    if h : n.length ≤ (j : ℕ) then
      ⟨(j : ℕ) - n.length + out.length, by
        have := j.2; have := length_wireStops_flatten ins out
        have := length_wireStops_flatten ins n; omega⟩
    else p₀

theorem glue_glue (x : Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length) :
    glue n out ins (glue n out ins x) = x := by
  rcases x with i | j
  · by_cases h : out.length ≤ (i : ℕ)
    · have h2 : (i : ℕ) - out.length < n.length := by
        have := i.2; have := length_wireStops_one n out; omega
      simp only [glue, dif_pos h, h2, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp only
      omega
    · simp [glue, h]
  · by_cases h : (j : ℕ) < n.length
    · simp [glue, h]
    · simp [glue, h]

theorem glue_of_isOuter (x : Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length)
    (hx : isOuter n out ins x = true) : glue n out ins x = x := by
  rcases x with i | j
  · have h : ¬ out.length ≤ (i : ℕ) := by simpa [isOuter] using hx
    simp [glue, h]
  · have h : ¬ (j : ℕ) < n.length := by simpa [isOuter] using hx
    simp [glue, h]

theorem isOuter_ofPoint (p : Fin (wireStops ins out).length) :
    isOuter n out ins (ofPoint n p) = true := by
  unfold ofPoint
  split_ifs with h
  · simpa [isOuter] using h
  · simp [isOuter]

theorem toPoint_ofPoint (p₀ p : Fin (wireStops ins out).length) :
    toPoint p₀ (ofPoint n p) = p := by
  unfold ofPoint
  split_ifs with h
  · simp [toPoint, h]
  · apply Fin.ext
    simp [toPoint]
    omega

theorem ofPoint_toPoint (p₀ : Fin (wireStops ins out).length)
    (x : Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length)
    (hx : isOuter n out ins x = true) : ofPoint n (toPoint p₀ x) = x := by
  rcases x with i | j
  · have h : (i : ℕ) < out.length := by simpa [isOuter] using hx
    simp [toPoint, ofPoint, h]
  · have h : n.length ≤ (j : ℕ) := by simpa [isOuter] using hx
    simp only [toPoint, dif_pos h, ofPoint]
    rw [dif_neg (by simp)]
    congr 1
    apply Fin.ext
    simp only
    omega

theorem wireStops_one (n out : List Bool) : wireStops [n] out = out ++ n.map not := by
  simp [wireStops]

/-- Whether a wire stops at a point of the outer or of the inner diagram. -/
def flag (n out : List Bool) (ins : List (List Bool)) :
    Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length → Bool
  | Sum.inl i => (wireStops [n] out)[i]
  | Sum.inr j => (wireStops ins n)[j]

theorem getElem_wireStops_lt (ins : List (List Bool)) (out : List Bool) (i : ℕ)
    (h : i < out.length) (h' : i < (wireStops ins out).length) :
    (wireStops ins out)[i] = out[i] :=
  List.getElem_append_left h

theorem getElem_wireStops_ge (ins : List (List Bool)) (out : List Bool) (i : ℕ)
    (h : out.length ≤ i) (h' : i < (wireStops ins out).length) :
    (wireStops ins out)[i] = !(ins.flatten[i - out.length]'(by
      have := length_wireStops_flatten ins out; omega)) := by
  have h2 := List.getElem_append_right (as := out) (bs := ins.flatten.map not) h (h₂ := h')
  rw [List.getElem_map] at h2
  exact h2

theorem flag_ofPoint (p : Fin (wireStops ins out).length) :
    flag n out ins (ofPoint n p) = (wireStops ins out)[p] := by
  have hp := p.2
  have hlen := length_wireStops_flatten ins out
  unfold ofPoint
  split_ifs with h
  · simp only [flag, Fin.getElem_fin]
    rw [getElem_wireStops_lt _ _ _ h, getElem_wireStops_lt _ _ _ h]
  · simp only [flag, Fin.getElem_fin]
    rw [getElem_wireStops_ge _ _ _ (by omega), getElem_wireStops_ge _ _ _ (by omega)]
    congr 2
    omega

theorem flag_glue (x : Fin (wireStops [n] out).length ⊕ Fin (wireStops ins n).length)
    (hx : isOuter n out ins x = false) :
    flag n out ins (glue n out ins x) = !flag n out ins x := by
  rcases x with i | j
  · have h : out.length ≤ (i : ℕ) := by simpa [isOuter] using hx
    have hi := i.2
    have hlen := length_wireStops_one n out
    simp only [glue, dif_pos h, flag, Fin.getElem_fin]
    rw [getElem_wireStops_lt _ _ _ (by omega), getElem_wireStops_ge _ _ _ h, Bool.not_not]
    simp
  · have h : (j : ℕ) < n.length := by simpa [isOuter] using hx
    simp only [glue, dif_pos h, flag, Fin.getElem_fin]
    rw [getElem_wireStops_lt _ _ _ h, getElem_wireStops_ge _ _ _ (by omega)]
    simp

/-- The end number `k` of `n` lies on a closed path through glued points, when a diagram `E`
with output `n` is plugged into a diagram `D` with the only input `n`, and it is the least
end of `n` on this path. The path is followed in both directions, for as many steps as there
are points. -/
def IsLeastOnCircle (D : WiringDiagram [n] out) (E : WiringDiagram ins n)
    (k : Fin (wireStops ins n).length) : Prop :=
  (k : ℕ) < n.length ∧
    ∀ i ∈ List.range ((wireStops [n] out).length + (wireStops ins n).length + 1),
      isOuter n out ins ((Sum.map D.pair E.pair ∘ glue n out ins)^[i] (Sum.inr k)) = false ∧
      ∀ k' : Fin (wireStops ins n).length,
        ((Sum.map D.pair E.pair ∘ glue n out ins)^[i] (Sum.inr k) = Sum.inr k' ∨
          (Sum.map D.pair E.pair ∘ glue n out ins)^[i] (Sum.inr (E.pair k)) = Sum.inr k') →
        (k : ℕ) ≤ k'

instance (D : WiringDiagram [n] out) (E : WiringDiagram ins n)
    (k : Fin (wireStops ins n).length) : Decidable (IsLeastOnCircle D E k) := by
  unfold IsLeastOnCircle
  infer_instance

/-- The number of closed circles that appear when `E` is plugged into `D`: the closed paths
through glued points, each counted at the least end of `n` on it. -/
def newCircles (D : WiringDiagram [n] out) (E : WiringDiagram ins n) : ℕ :=
  ((List.finRange (wireStops ins n).length).filter fun k =>
    decide (IsLeastOnCircle D E k)).length

/-- The composite of two wiring diagrams: the diagram `E`, with output `n`, is plugged into
the only input of the diagram `D`. A wire of the composite is a path of wires of `D` and of
`E` through the points at which they are glued, from a boundary point of the composite to
the next one; the closed circles are those of `D`, those of `E`, and the closed paths through
glued points. -/
def comp (D : WiringDiagram [n] out) (E : WiringDiagram ins n) : WiringDiagram ins out where
  pair p := toPoint p (walk (Sum.map D.pair E.pair) (glue n out ins) (isOuter n out ins)
    ((wireStops [n] out).length + (wireStops ins n).length)
    (Sum.map D.pair E.pair (ofPoint n p)))
  isPairing p := by
    have hσ : ∀ x, Sum.map D.pair E.pair (Sum.map D.pair E.pair x) = x := by
      rintro (i | j)
      · simp [(D.isPairing i).1]
      · simp [(E.isPairing j).1]
    have hfσ : ∀ x, flag n out ins (Sum.map D.pair E.pair x) = !flag n out ins x := by
      rintro (i | j)
      · exact (D.isPairing i).2
      · exact (E.isPairing j).2
    obtain ⟨h1, h2⟩ := walk_walk (Sum.map D.pair E.pair) (glue n out ins) (isOuter n out ins)
      hσ glue_glue glue_of_isOuter ((wireStops [n] out).length + (wireStops ins n).length)
      (by simp) (ofPoint n p) (isOuter_ofPoint p)
    refine ⟨?_, ?_⟩
    · simp only [ofPoint_toPoint _ _ h1, h2, toPoint_ofPoint]
    · rw [← flag_ofPoint (n := n), ofPoint_toPoint _ _ h1,
        flag_walk _ _ _ _ hfσ flag_glue, hfσ, flag_ofPoint]
  circles := D.circles + E.circles + newCircles D E

/-- The wires of an identity diagram composed with a diagram `E` are the wires of `E`: the walk
from a boundary point follows one wire of `E` and then at most one wire of the identity
diagram. -/
theorem comp_idWiring_pair (E : WiringDiagram ins out) (p : Fin (wireStops ins out).length) :
    (comp (idWiring out) E).pair p = E.pair p := by
  have hp := p.2
  have hlen := length_wireStops_flatten ins out
  have hlen1 := length_wireStops_one out out
  have hj := (E.pair p).2
  have e2 : ∀ (k : ℕ) (hk : k < out.length),
      glue out out ins (Sum.inl ⟨k + out.length, by omega⟩) = Sum.inr ⟨k, by omega⟩ := by
    intro k hk
    simp [glue]
  have e3 : ∀ (k : ℕ) (hk : k < out.length),
      Sum.map (idWiring out).pair E.pair (glue out out ins (Sum.inr ⟨k, by omega⟩)) =
        Sum.inl ⟨k, by omega⟩ := by
    intro k hk
    simp [glue, hk, idWiring]
  -- after one wire of `E` from the point `p`
  have key : ∀ k, 2 ≤ k → toPoint p (walk (Sum.map (idWiring out).pair E.pair)
      (glue out out ins) (isOuter out out ins) k (Sum.inr (E.pair p))) = E.pair p := by
    intro k hk
    by_cases hjL : out.length ≤ (E.pair p : ℕ)
    · have ho : isOuter out out ins (Sum.inr (E.pair p)) = true := decide_eq_true hjL
      rw [walk_of_outer _ _ _ _ _ ho]
      apply Fin.ext
      simp only [toPoint, dif_pos hjL]
      omega
    · have hjL' : (E.pair p : ℕ) < out.length := by omega
      have ho : isOuter out out ins (Sum.inr (E.pair p)) = false := decide_eq_false hjL
      have ho' : isOuter out out ins (Sum.inl ⟨(E.pair p : ℕ), by omega⟩) = true :=
        decide_eq_true hjL'
      rw [walk_one _ _ _ _ (by omega) _ ho (by rw [e3 _ hjL']; exact ho'), e3 _ hjL']
      apply Fin.ext
      simp only [toPoint, dif_pos hjL']
  by_cases hpL : (p : ℕ) < out.length
  · have e1 : Sum.map (idWiring out).pair E.pair (ofPoint out p) =
        Sum.inl ⟨(p : ℕ) + out.length, by omega⟩ := by
      simp [ofPoint, hpL, idWiring]
    have ho : ¬ isOuter out out ins (Sum.inl ⟨(p : ℕ) + out.length, by omega⟩) = true := by
      simp [isOuter]
    unfold comp
    simp only
    rw [e1]
    generalize hN : (wireStops [out] out).length + (wireStops ins out).length = N
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [walk, if_neg ho, e2 _ hpL]
    exact key k (by omega)
  · have e1 : Sum.map (idWiring out).pair E.pair (ofPoint out p) = Sum.inr (E.pair p) := by
      simp only [ofPoint, dif_neg hpL, Sum.map_inr]
      congr 2
      apply Fin.ext
      simp only
      omega
    unfold comp
    simp only
    rw [e1]
    by_cases h0 : out.length = 0
    · have hjL : out.length ≤ (E.pair p : ℕ) := by omega
      have ho : isOuter out out ins (Sum.inr (E.pair p)) = true := decide_eq_true hjL
      rw [walk_of_outer _ _ _ _ _ ho]
      apply Fin.ext
      simp only [toPoint, dif_pos hjL]
      omega
    · exact key _ (by omega)

/-- Two wiring diagrams with the same pairing and the same number of closed circles are
equal. -/
theorem ext' {D D' : WiringDiagram ins out} (h1 : D.pair = D'.pair)
    (h2 : D.circles = D'.circles) : D = D' := by
  cases D
  cases D'
  simp_all

/-- One step from an end of the output of the inner identity diagram. -/
theorem step_idWiring_right (D : WiringDiagram [n] out) (k : ℕ) (hk : k < n.length) :
    Sum.map D.pair (idWiring n).pair (glue n out [n] (Sum.inr ⟨k, by
      have := length_wireStops_one n n; omega⟩)) =
      Sum.inl (D.pair ⟨out.length + k, by have := length_wireStops_one n out; omega⟩) := by
  simp [glue, hk]

/-- One step from an end of the input of the outer diagram. -/
theorem step_idWiring_right' (D : WiringDiagram [n] out) (j : Fin (wireStops [n] out).length)
    (hj : out.length ≤ (j : ℕ)) :
    Sum.map D.pair (idWiring n).pair (glue n out [n] (Sum.inl j)) =
      Sum.inr ⟨(j : ℕ) - out.length + n.length, by
        have := j.2; have := length_wireStops_one n out; have := length_wireStops_one n n
        omega⟩ := by
  have := j.2
  have := length_wireStops_one n out
  have h2 : (j : ℕ) - out.length < n.length := by omega
  simp [glue, hj, idWiring, h2]

/-- The wires of a diagram `D` composed with an identity diagram are the wires of `D`. -/
theorem comp_idWiring_right_pair (D : WiringDiagram [n] out)
    (p : Fin (wireStops [n] out).length) : (comp D (idWiring n)).pair p = D.pair p := by
  have hp := p.2
  have hlen := length_wireStops_one n out
  have hlen1 := length_wireStops_one n n
  have hj := (D.pair p).2
  have key : ∀ k, 1 ≤ k → toPoint p (walk (Sum.map D.pair (idWiring n).pair)
      (glue n out [n]) (isOuter n out [n]) k (Sum.inl (D.pair p))) = D.pair p := by
    intro k hk
    by_cases hjL : (D.pair p : ℕ) < out.length
    · have ho : isOuter n out [n] (Sum.inl (D.pair p)) = true := decide_eq_true hjL
      rw [walk_of_outer _ _ _ _ _ ho]
      apply Fin.ext
      simp only [toPoint, dif_pos hjL]
    · have ho : isOuter n out [n] (Sum.inl (D.pair p)) = false := decide_eq_false hjL
      have e := step_idWiring_right' D (D.pair p) (by omega)
      have ho' : isOuter n out [n] (Sum.inr ⟨(D.pair p : ℕ) - out.length + n.length, by
          omega⟩) = true := decide_eq_true (by simp)
      rw [walk_one _ _ _ _ hk _ ho (by rw [e]; exact ho'), e]
      apply Fin.ext
      simp only [toPoint, dif_pos (show n.length ≤ (D.pair p : ℕ) - out.length + n.length by
        omega)]
      omega
  unfold comp
  simp only
  generalize hN : (wireStops [n] out).length + (wireStops [n] n).length = N
  by_cases hpL : (p : ℕ) < out.length
  · have e1 : Sum.map D.pair (idWiring n).pair (ofPoint n p) = Sum.inl (D.pair p) := by
      simp [ofPoint, hpL]
    rw [e1]
    by_cases hM : n.length = 0
    · have hjL : (D.pair p : ℕ) < out.length := by omega
      have ho : isOuter n out [n] (Sum.inl (D.pair p)) = true := decide_eq_true hjL
      rw [walk_of_outer _ _ _ _ _ ho]
      apply Fin.ext
      simp only [toPoint, dif_pos hjL]
    · exact key N (by omega)
  · have e1 : Sum.map D.pair (idWiring n).pair (ofPoint n p) =
        Sum.inr ⟨(p : ℕ) - out.length, by omega⟩ := by
      simp [ofPoint, hpL, idWiring]
    have ho : ¬ isOuter n out [n] (Sum.inr ⟨(p : ℕ) - out.length, by omega⟩) = true := by
      simp [isOuter]
      omega
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [e1, walk, if_neg ho, step_idWiring_right D _ (by omega)]
    have e2 : (⟨out.length + ((p : ℕ) - out.length), by omega⟩ :
        Fin (wireStops [n] out).length) = p := Fin.ext (by simp only; omega)
    rw [e2]
    exact key k (by omega)


/-- One step from an end of the output of the inner diagram, under an identity diagram. -/
theorem step_idWiring_left (E : WiringDiagram ins out) (k : Fin (wireStops ins out).length)
    (hk : (k : ℕ) < out.length) :
    Sum.map (idWiring out).pair E.pair (glue out out ins (Sum.inr k)) =
      Sum.inl ⟨k, by have := length_wireStops_one out out; omega⟩ := by
  simp [glue, hk, idWiring]

/-- Plugging a diagram into an identity diagram creates no closed circle. -/
theorem newCircles_idWiring_left (E : WiringDiagram ins out) :
    newCircles (idWiring out) E = 0 := by
  unfold newCircles
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro k _ hk
  obtain ⟨hkL, h⟩ := of_decide_eq_true hk
  have h1 := (h 1 (List.mem_range.2 (by have := k.2; omega))).1
  rw [Function.iterate_one, Function.comp_apply, step_idWiring_left E k hkL] at h1
  simp [isOuter, hkL] at h1

/-- Plugging an identity diagram into a diagram creates no closed circle. -/
theorem newCircles_idWiring_right (D : WiringDiagram [n] out) :
    newCircles D (idWiring n) = 0 := by
  unfold newCircles
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro k _ hk
  obtain ⟨hkL, h⟩ := of_decide_eq_true hk
  have hlen := length_wireStops_one n out
  have h1 := (h 1 (List.mem_range.2 (by omega))).1
  have h2 := (h 2 (List.mem_range.2 (by omega))).1
  rw [Function.iterate_succ_apply, Function.iterate_one, Function.comp_apply,
    Function.comp_apply] at h2
  rw [Function.iterate_one, Function.comp_apply] at h1
  have e := step_idWiring_right D k hkL
  rw [Fin.eta] at e
  rw [e] at h1 h2
  by_cases hj : ((D.pair ⟨out.length + k, by omega⟩ : Fin _) : ℕ) < out.length
  · simp [isOuter, hj] at h1
  · rw [step_idWiring_right' D _ (by omega)] at h2
    simp [isOuter] at h2

/-- The identity wiring diagrams are units for the composition, on the left. -/
theorem comp_idWiring (E : WiringDiagram ins out) : comp (idWiring out) E = E :=
  ext' (funext (comp_idWiring_pair E)) (by
    change (idWiring out).circles + E.circles + newCircles (idWiring out) E = E.circles
    rw [newCircles_idWiring_left]
    simp [idWiring])

/-- The identity wiring diagrams are units for the composition, on the right. -/
theorem comp_idWiring_right (D : WiringDiagram [n] out) : comp D (idWiring n) = D :=
  ext' (funext (comp_idWiring_right_pair D)) (by
    change D.circles + (idWiring n).circles + newCircles D (idWiring n) = D.circles
    rw [newCircles_idWiring_right]
    simp [idWiring])

end Comp

section Union

variable {n₁ n₂ : List Bool} {ins₁ ins₂ : List (List Bool)}

theorem wireStops_union (ins₁ ins₂ : List (List Bool)) (n₁ n₂ : List Bool) :
    wireStops (ins₁ ++ ins₂) (n₁ ++ n₂) =
      n₁ ++ (n₂ ++ (ins₁.flatten.map not ++ ins₂.flatten.map not)) := by
  simp [wireStops]

theorem length_wireStops_union (ins₁ ins₂ : List (List Bool)) (n₁ n₂ : List Bool) :
    (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂)).length =
      n₁.length + n₂.length + ins₁.flatten.length + ins₂.flatten.length := by
  rw [wireStops_union]
  simp only [List.length_append, List.length_map]
  omega

/-- A boundary point of the disjoint union of two wiring diagrams, as a point of the first or
of the second diagram: the outputs come first, then the inputs. -/
def unionSplit (n₁ n₂ : List Bool) (ins₁ ins₂ : List (List Bool))
    (p : Fin (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂)).length) :
    Fin (wireStops ins₁ n₁).length ⊕ Fin (wireStops ins₂ n₂).length :=
  if h1 : (p : ℕ) < n₁.length then
    Sum.inl ⟨p, by have := length_wireStops_flatten ins₁ n₁; omega⟩
  else if h2 : (p : ℕ) < n₁.length + n₂.length then
    Sum.inr ⟨(p : ℕ) - n₁.length, by have := length_wireStops_flatten ins₂ n₂; omega⟩
  else if h3 : (p : ℕ) < n₁.length + n₂.length + ins₁.flatten.length then
    Sum.inl ⟨(p : ℕ) - n₂.length, by have := length_wireStops_flatten ins₁ n₁; omega⟩
  else
    Sum.inr ⟨(p : ℕ) - n₁.length - ins₁.flatten.length, by
      have := p.2; have := length_wireStops_union ins₁ ins₂ n₁ n₂
      have := length_wireStops_flatten ins₂ n₂; omega⟩

/-- A point of the first or of the second diagram, as a boundary point of their disjoint
union. -/
def unionPoint (n₁ n₂ : List Bool) (ins₁ ins₂ : List (List Bool)) :
    Fin (wireStops ins₁ n₁).length ⊕ Fin (wireStops ins₂ n₂).length →
      Fin (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂)).length
  | Sum.inl i =>
    if h : (i : ℕ) < n₁.length then
      ⟨i, by have := length_wireStops_union ins₁ ins₂ n₁ n₂; omega⟩
    else
      ⟨(i : ℕ) + n₂.length, by
        have := i.2; have := length_wireStops_union ins₁ ins₂ n₁ n₂
        have := length_wireStops_flatten ins₁ n₁; omega⟩
  | Sum.inr j =>
    if h : (j : ℕ) < n₂.length then
      ⟨n₁.length + (j : ℕ), by
        have := length_wireStops_union ins₁ ins₂ n₁ n₂; omega⟩
    else
      ⟨n₁.length + ins₁.flatten.length + (j : ℕ), by
        have := j.2; have := length_wireStops_union ins₁ ins₂ n₁ n₂
        have := length_wireStops_flatten ins₂ n₂; omega⟩

theorem unionPoint_unionSplit (p : Fin (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂)).length) :
    unionPoint n₁ n₂ ins₁ ins₂ (unionSplit n₁ n₂ ins₁ ins₂ p) = p := by
  have hp := p.2
  have hlen := length_wireStops_union ins₁ ins₂ n₁ n₂
  apply Fin.ext
  unfold unionSplit
  split_ifs with h1 h2 h3
  · simp [unionPoint, h1, -List.length_flatten]
  · have : (p : ℕ) - n₁.length < n₂.length := by omega
    simp [unionPoint, this, -List.length_flatten]
    omega
  · have : ¬ (p : ℕ) - n₂.length < n₁.length := by omega
    simp [unionPoint, this, -List.length_flatten]
    omega
  · have : ¬ (p : ℕ) - n₁.length - ins₁.flatten.length < n₂.length := by omega
    simp [unionPoint, this, -List.length_flatten]
    omega

theorem unionSplit_unionPoint
    (x : Fin (wireStops ins₁ n₁).length ⊕ Fin (wireStops ins₂ n₂).length) :
    unionSplit n₁ n₂ ins₁ ins₂ (unionPoint n₁ n₂ ins₁ ins₂ x) = x := by
  have h1 := length_wireStops_flatten ins₁ n₁
  have h2 := length_wireStops_flatten ins₂ n₂
  rcases x with i | j
  · have hi := i.2
    by_cases h : (i : ℕ) < n₁.length
    · simp [unionPoint, unionSplit, h, -List.length_flatten]
    · have e1 : ¬ (i : ℕ) + n₂.length < n₁.length := by omega
      have e2 : ¬ (i : ℕ) + n₂.length < n₁.length + n₂.length := by omega
      have e3 : (i : ℕ) + n₂.length < n₁.length + n₂.length + ins₁.flatten.length := by
        omega
      simp [unionPoint, unionSplit, h, e1, e2, e3, -List.length_flatten]
  · have hj := j.2
    by_cases h : (j : ℕ) < n₂.length
    · have e1 : ¬ n₁.length + (j : ℕ) < n₁.length := by omega
      simp [unionPoint, unionSplit, h, e1, -List.length_flatten]
    · have e1 : ¬ n₁.length + ins₁.flatten.length + (j : ℕ) < n₁.length := by omega
      have e2 : ¬ n₁.length + ins₁.flatten.length + (j : ℕ) < n₁.length + n₂.length := by
        omega
      have e3 : ¬ n₁.length + ins₁.flatten.length + (j : ℕ) <
          n₁.length + n₂.length + ins₁.flatten.length := by omega
      simp [unionPoint, unionSplit, h, e1, e2, e3, -List.length_flatten]
      apply Fin.ext
      simp only
      omega

theorem getElem?_union_left (ins₁ ins₂ : List (List Bool)) (n₁ n₂ : List Bool) (i : ℕ)
    (hi : i < n₁.length + ins₁.flatten.length) :
    (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂))[if i < n₁.length then i else i + n₂.length]? =
      (wireStops ins₁ n₁)[i]? := by
  have hA : (ins₁.flatten.map not).length = ins₁.flatten.length := List.length_map _
  rw [wireStops_union]
  unfold wireStops
  split_ifs with h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
    congr 1
    omega

theorem getElem?_union_right (ins₁ ins₂ : List (List Bool)) (n₁ n₂ : List Bool) (j : ℕ) :
    (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂))[if j < n₂.length then n₁.length + j
      else n₁.length + ins₁.flatten.length + j]? = (wireStops ins₂ n₂)[j]? := by
  have hA : (ins₁.flatten.map not).length = ins₁.flatten.length := List.length_map _
  rw [wireStops_union]
  unfold wireStops
  split_ifs with h
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left h]
    congr 1
    omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    congr 1
    omega

/-- Whether a wire stops at a boundary point of the disjoint union is read off in the diagram
to which the point belongs. -/
theorem getElem_unionPoint_inl (i : Fin (wireStops ins₁ n₁).length) :
    (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂))[unionPoint n₁ n₂ ins₁ ins₂ (Sum.inl i)] =
      (wireStops ins₁ n₁)[i] := by
  have e := getElem?_union_left ins₁ ins₂ n₁ n₂ i
    (by have := i.2; have := length_wireStops_flatten ins₁ n₁; omega)
  have hv : ((unionPoint n₁ n₂ ins₁ ins₂ (Sum.inl i) :
      Fin (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂)).length) : ℕ) =
      if (i : ℕ) < n₁.length then (i : ℕ) else (i : ℕ) + n₂.length := by
    simp only [unionPoint]
    split_ifs <;> rfl
  rw [← hv, List.getElem?_eq_getElem (Fin.isLt _), List.getElem?_eq_getElem i.2] at e
  exact Option.some.inj e

theorem getElem_unionPoint_inr (j : Fin (wireStops ins₂ n₂).length) :
    (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂))[unionPoint n₁ n₂ ins₁ ins₂ (Sum.inr j)] =
      (wireStops ins₂ n₂)[j] := by
  have e := getElem?_union_right ins₁ ins₂ n₁ n₂ j
  have hv : ((unionPoint n₁ n₂ ins₁ ins₂ (Sum.inr j) :
      Fin (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂)).length) : ℕ) =
      if (j : ℕ) < n₂.length then n₁.length + (j : ℕ)
      else n₁.length + ins₁.flatten.length + (j : ℕ) := by
    simp only [unionPoint]
    split_ifs <;> rfl
  rw [← hv, List.getElem?_eq_getElem (Fin.isLt _), List.getElem?_eq_getElem j.2] at e
  exact Option.some.inj e

/-- The disjoint union of two wiring diagrams: outputs and inputs side by side, the wires
and the closed circles of both. -/
def union (E₁ : WiringDiagram ins₁ n₁) (E₂ : WiringDiagram ins₂ n₂) :
    WiringDiagram (ins₁ ++ ins₂) (n₁ ++ n₂) where
  pair p :=
    unionPoint n₁ n₂ ins₁ ins₂ (Sum.map E₁.pair E₂.pair (unionSplit n₁ n₂ ins₁ ins₂ p))
  isPairing p := by
    have hσ : ∀ x, Sum.map E₁.pair E₂.pair (Sum.map E₁.pair E₂.pair x) = x := by
      rintro (i | j)
      · simp [(E₁.isPairing i).1]
      · simp [(E₂.isPairing j).1]
    have key : ∀ x q, unionPoint n₁ n₂ ins₁ ins₂ x = q →
        (wireStops (ins₁ ++ ins₂) (n₁ ++ n₂))[unionPoint n₁ n₂ ins₁ ins₂
          (Sum.map E₁.pair E₂.pair x)] = !(wireStops (ins₁ ++ ins₂) (n₁ ++ n₂))[q] := by
      rintro (i | j) q rfl
      · exact (getElem_unionPoint_inl (E₁.pair i)).trans
          ((E₁.isPairing i).2.trans (congrArg _ (getElem_unionPoint_inl i).symm))
      · exact (getElem_unionPoint_inr (E₂.pair j)).trans
          ((E₂.isPairing j).2.trans (congrArg _ (getElem_unionPoint_inr j).symm))
    dsimp only
    exact ⟨by rw [unionSplit_unionPoint, hσ, unionPoint_unionSplit],
      key _ p (unionPoint_unionSplit p)⟩
  circles := E₁.circles + E₂.circles

/-- A wiring diagram read over other inputs and another output with the same list of boundary
points, for instance with two inputs taken as one. -/
def recast {ins ins' : List (List Bool)} {out out' : List Bool}
    (h : wireStops ins' out' = wireStops ins out) (D : WiringDiagram ins out) :
    WiringDiagram ins' out' where
  pair p := Fin.cast (congrArg List.length h).symm (D.pair (Fin.cast (congrArg List.length h) p))
  isPairing p := by
    have key : ∀ (l l' : List Bool) (e : l' = l) (q : Fin l.length),
        l'[Fin.cast (congrArg List.length e).symm q] = l[q] := by
      rintro l _ rfl q
      rfl
    refine ⟨?_, ?_⟩
    · simp [(D.isPairing _).1]
    · rw [key _ _ h, (D.isPairing _).2]
      exact congrArg _ (key _ _ h _).symm
  circles := D.circles

/-- The wiring diagram with no input, no output, no wire and no circle. -/
def emptyWiring : WiringDiagram [] [] :=
  ofList [] 0 (by decide)

/-- The disjoint union of a list of wiring diagrams, each given with its inputs and its
output. -/
def unionAll : ∀ l : List (Σ (ins : List (List Bool)) (n : List Bool), WiringDiagram ins n),
    WiringDiagram (l.map fun x => x.1).flatten (l.map fun x => x.2.1).flatten
  | [] => emptyWiring
  | x :: l => union x.2.2 (unionAll l)

/-- The composite `D(D₁, …, Dₘ)` of a wiring diagram `D` with `m` inputs and a list of `m`
wiring diagrams whose outputs are the inputs of `D`: the diagrams of the list are put side by
side, the inputs of `D` are taken as one, and the diagrams are composed. Its inputs are the
inputs of all the diagrams of the list. -/
def compAll {out : List Bool}
    (l : List (Σ (ins : List (List Bool)) (n : List Bool), WiringDiagram ins n))
    (D : WiringDiagram (l.map fun x => x.2.1) out) :
    WiringDiagram (l.map fun x => x.1).flatten out :=
  comp (recast (by simp [wireStops]) D) (unionAll l)

end Union

/-- Closing a strand creates a circle: the closure diagram composed with the through strand
has no boundary point and one closed circle, although neither diagram has one. -/
theorem comp_closure_strandOnly : (comp closure strandOnly).circles = 1 := by
  decide

/-- The closure diagram composed with the identity diagram is the closure diagram. -/
theorem comp_closure_idStrand :
    (comp closure idStrand).pair = closure.pair ∧ (comp closure idStrand).circles = 0 := by
  decide

/-- The identity diagram composed with the diagram that stacks two strands is that diagram,
and so is the identity diagram on any list of ends composed with the diagram with three
inputs. -/
theorem comp_id :
    (comp idStrand stackStrands).pair = stackStrands.pair ∧
      (comp idStrand stackStrands).circles = 0 ∧
      (comp (idWiring _) threeInputs).pair = threeInputs.pair ∧
      (comp (idWiring _) threeInputs).circles = 0 := by
  decide

/-- The closure diagram composed with the diagram that stacks two strands joins the outgoing
end of each input to the incoming end of the other. -/
theorem comp_closure_stackStrands :
    (List.finRange 4).map (fun p => ((comp closure stackStrands).pair p : ℕ)) = [3, 2, 1, 0] ∧
      (comp closure stackStrands).circles = 0 := by
  decide

/-- The diagram with two inputs, each of one strand, that joins the outgoing end of each
input to the incoming end of the other. -/
def loopStrands : WiringDiagram [[false, true], [false, true]] [] :=
  ofList [3, 2, 1, 0] 0 (by decide)

/-- Composition in all the inputs at once: the diagram that stacks two strands, with the
identity diagram plugged into each input, is itself; with the diagram that stacks two strands
plugged into each input it puts four strands one after the other; and plugging a through
strand into each of the two inputs of the loop diagram creates one closed circle. -/
theorem compAll_values :
    (List.finRange 6).map (fun p =>
        ((compAll [⟨_, _, idStrand⟩, ⟨_, _, idStrand⟩] stackStrands).pair p : ℕ)) =
        [2, 5, 0, 4, 3, 1] ∧
      (compAll [⟨_, _, idStrand⟩, ⟨_, _, idStrand⟩] stackStrands).circles = 0 ∧
      (List.finRange 10).map (fun p => ((compAll [⟨_, _, stackStrands⟩,
          ⟨_, _, stackStrands⟩] stackStrands).pair p : ℕ)) = [2, 9, 0, 4, 3, 6, 5, 8, 7, 1] ∧
      (compAll [⟨_, _, strandOnly⟩, ⟨_, _, strandOnly⟩] loopStrands).circles = 1 := by
  decide

/-- The diagram with three inputs, with an identity diagram plugged into each of them, is
itself. -/
theorem compAll_threeInputs :
    (List.finRange 18).map (fun p => ((compAll [⟨_, _, idWiring _⟩, ⟨_, _, idWiring _⟩,
        ⟨_, _, idWiring _⟩] threeInputs).pair p : ℕ)) =
      [6, 10, 14, 9, 13, 17, 0, 16, 11, 3, 1, 8, 15, 4, 2, 12, 7, 5] ∧
    (compAll [⟨_, _, idWiring _⟩, ⟨_, _, idWiring _⟩,
        ⟨_, _, idWiring _⟩] threeInputs).circles = 0 := by
  decide

/-- The skeleton `P` of a crossing: of two incoming ends followed by two outgoing ends, the
first incoming end is joined to the first outgoing end and the second to the second (the
pairing of 1 & 3 and 2 & 4). A skeleton is a wiring diagram without inputs. -/
def crossingSkeleton : WiringDiagram [] [false, false, true, true] :=
  ofList [2, 3, 0, 1] 0 (by decide)

/-- The other pairing of two incoming ends with two outgoing ends (1 & 4 and 2 & 3). -/
def swappedSkeleton : WiringDiagram [] [false, false, true, true] :=
  ofList [3, 2, 1, 0] 0 (by decide)

/-- Two incoming ends followed by two outgoing ends can be joined by wires in exactly two
ways: as in `P`, or the first incoming end with the second outgoing end and the second with
the first. -/
theorem pair_eq_crossingSkeleton_or (D : WiringDiagram [] [false, false, true, true]) :
    crossingSkeleton.pair ≠ swappedSkeleton.pair ∧
      (D.pair = crossingSkeleton.pair ∨ D.pair = swappedSkeleton.pair) := by
  have key : ∀ f : Fin (wireStops [] [false, false, true, true]).length →
      Fin (wireStops [] [false, false, true, true]).length,
      IsDirectedPairing _ f → f = crossingSkeleton.pair ∨ f = swappedSkeleton.pair := by
    set_option maxRecDepth 100000 in decide
  exact ⟨by decide, key D.pair D.isPairing⟩

/-- The skeleton of a composite is found by plugging the skeleta of the pieces into the same
wiring diagram: with `P` in each input of the diagram with three inputs, the three incoming
ends of the output are joined to the outgoing ends in the order second, third, first; with
the other pairing in each input they are joined in order, and the remaining wires close up
to one circle. -/
theorem compAll_crossingSkeleton :
    (List.finRange 6).map (fun p => ((compAll [⟨_, _, crossingSkeleton⟩,
        ⟨_, _, crossingSkeleton⟩, ⟨_, _, crossingSkeleton⟩] threeInputs).pair p : ℕ)) =
      [4, 5, 3, 2, 0, 1] ∧
    (compAll [⟨_, _, crossingSkeleton⟩, ⟨_, _, crossingSkeleton⟩,
        ⟨_, _, crossingSkeleton⟩] threeInputs).circles = 0 ∧
    (List.finRange 6).map (fun p => ((compAll [⟨_, _, swappedSkeleton⟩,
        ⟨_, _, swappedSkeleton⟩, ⟨_, _, swappedSkeleton⟩] threeInputs).pair p : ℕ)) =
      [3, 4, 5, 0, 1, 2] ∧
    (compAll [⟨_, _, swappedSkeleton⟩, ⟨_, _, swappedSkeleton⟩,
        ⟨_, _, swappedSkeleton⟩] threeInputs).circles = 1 := by
  decide

end WFoamB.WiringSanity

namespace WFoamB.WiringSanity

open WiringDiagram

/-! ### Wiring diagrams without directions -/

/-- Without directions a wiring diagram is a pairing of its boundary points, that is an
involution without fixed points, together with a natural number, the number of closed
circles: the wiring diagrams of Definition 2.9 of the source, in combinatorial terms. -/
def undirectedEquiv (ins : List (List Bool)) (out : List Bool) :
    WiringDiagram ins out false ≃
      {σ : Fin (wireStops ins out).length → Fin (wireStops ins out).length //
        ∀ p, σ (σ p) = p ∧ σ p ≠ p} × ℕ where
  toFun D := (⟨D.pair, D.isPairing⟩, D.circles)
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The pairing and the number of circles of a wiring diagram without directions are those
of the pair that it gives. -/
theorem undirectedEquiv_apply {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out false) :
    ((undirectedEquiv ins out D).1 : Fin (wireStops ins out).length →
        Fin (wireStops ins out).length) = D.pair ∧ (undirectedEquiv ins out D).2 = D.circles :=
  ⟨rfl, rfl⟩

/-- A directed wiring diagram without its directions: the same wires and the same number of
closed circles. -/
def forget {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) :
    WiringDiagram ins out false :=
  ⟨D.pair, fun p => ⟨(D.isPairing p).1, pair_ne_self D p⟩, D.circles⟩

/-- A directed wiring diagram is determined by its wires and its number of circles: the
directed wiring diagrams are among the wiring diagrams without directions. -/
theorem forget_injective {ins : List (List Bool)} {out : List Bool} :
    Function.Injective (forget (ins := ins) (out := out)) := by
  intro D D' h
  have h1 : D.pair = D'.pair := congrArg (fun E : WiringDiagram ins out false => E.pair) h
  have h2 : D.circles = D'.circles :=
    congrArg (fun E : WiringDiagram ins out false => E.circles) h
  exact ext' h1 h2

/-- A wiring diagram without directions is directed exactly when each of its wires joins a
point where a wire starts to a point where a wire stops. -/
theorem exists_forget_eq_iff {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out false) :
    (∃ D' : WiringDiagram ins out, forget D' = D) ↔
      ∀ p, (wireStops ins out)[D.pair p] = !(wireStops ins out)[p] := by
  constructor
  · rintro ⟨D', rfl⟩ p
    exact (D'.isPairing p).2
  · intro h
    exact ⟨⟨D.pair, fun p => ⟨(D.isPairing p).1, h p⟩, D.circles⟩, rfl⟩

/-- The wire between the two outgoing ends of an output, without inputs and without closed
circles: a wiring diagram without directions. -/
def joinOut : WiringDiagram [] [true, true] false :=
  ⟨listPair (wireStops [] [true, true]).length [1, 0], by decide, 0⟩

/-- The wire of `joinOut` joins the two ends of the output. -/
theorem joinOut_pair : (List.finRange 2).map (fun p => (joinOut.pair p : ℕ)) = [1, 0] := by
  decide

/-- Two outgoing ends cannot be joined in a directed wiring diagram: there is no directed
wiring diagram without inputs whose output has two outgoing ends. -/
theorem isEmpty_two_out : IsEmpty (WiringDiagram [] [true, true]) := by
  refine ⟨fun D => ?_⟩
  have h := count_out_eq [true, true] D
  revert h
  decide

/-- Without directions the two outgoing ends of an output can be joined. -/
theorem nonempty_undirected_two_out : Nonempty (WiringDiagram [] [true, true] false) :=
  ⟨⟨listPair (wireStops [] [true, true]).length [1, 0], by decide, 0⟩⟩

/-- The wiring diagram `joinOut` is not a directed wiring diagram without its directions. -/
theorem joinOut_ne_forget : ¬∃ D : WiringDiagram [] [true, true], forget D = joinOut :=
  fun ⟨D, _⟩ => isEmpty_two_out.false D

/-- The number of boundary points of a wiring diagram without directions is even: its wires
pair them. -/
theorem even_length_undirected {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out false) : Even (wireStops ins out).length := by
  classical
  let τ : Equiv.Perm (Fin (wireStops ins out).length) :=
    ⟨D.pair, D.pair, fun p => (D.isPairing p).1, fun p => (D.isPairing p).1⟩
  have h := Equiv.Perm.two_dvd_card_support (σ := τ) (Equiv.ext fun p => (D.isPairing p).1)
  have hs : τ.support = Finset.univ := by
    ext p
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact (D.isPairing p).2
  rw [hs, Finset.card_univ, Fintype.card_fin] at h
  exact even_iff_two_dvd.2 h

/-- A single boundary point cannot be paired: there is no wiring diagram, with or without
directions, whose only boundary point is one end of the output. -/
theorem isEmpty_undirected_single : IsEmpty (WiringDiagram [] [true] false) := by
  refine ⟨fun D => ?_⟩
  have h := even_length_undirected D
  revert h
  decide

/-- Wires may cross, as circuit algebras are planar algebras without planarity: the first end of an
output can be joined to the third and the second to the fourth. -/
theorem exists_crossed_wires : ∃ D : WiringDiagram [] [true, true, true, true] false,
    (List.finRange 4).map (fun p => (D.pair p : ℕ)) = [2, 3, 0, 1] :=
  ⟨⟨listPair (wireStops [] [true, true, true, true]).length [2, 3, 0, 1], by decide, 0⟩, by decide⟩

/-- Without directions only the numbers of the ends matter: for inputs and outputs with the
same numbers of ends, whatever their directions, the wiring diagrams without directions are
the same, a pairing of the boundary points being read through their common numbering. -/
theorem exists_undirected_of_length_eq {ins ins' : List (List Bool)} {out out' : List Bool}
    (ho : out'.length = out.length) (hi : ins'.map List.length = ins.map List.length)
    (D : WiringDiagram ins out false) :
    ∃ D' : WiringDiagram ins' out' false, D'.circles = D.circles ∧
      ∀ (p : Fin (wireStops ins' out').length) (q : Fin (wireStops ins out).length),
        (p : ℕ) = q → (D'.pair p : ℕ) = D.pair q := by
  have hlen : (wireStops ins' out').length = (wireStops ins out).length := by
    rw [wireStops_length, wireStops_length, ho, hi]
  refine ⟨⟨fun p => Fin.cast hlen.symm (D.pair (Fin.cast hlen p)), fun p => ⟨?_, ?_⟩,
    D.circles⟩, rfl, ?_⟩
  · apply Fin.ext
    simp [(D.isPairing _).1]
  · intro h
    apply (D.isPairing (Fin.cast hlen p)).2
    apply Fin.ext
    have h' := congrArg Fin.val h
    simpa using h'
  · intro p q hpq
    have : Fin.cast hlen p = q := Fin.ext hpq
    simp [this]

/-- Every wiring diagram without directions is a directed wiring diagram, for suitable
directions of its ends: with the same numbers of ends of the output and of the inputs, the
same wires and the same number of closed circles. -/
theorem exists_directed (ins : List (List Bool)) (out : List Bool)
    (D : WiringDiagram ins out false) :
    ∃ (out' : List Bool) (ins' : List (List Bool)) (D' : WiringDiagram ins' out'),
      out'.length = out.length ∧ ins'.map List.length = ins.map List.length ∧
      D'.circles = D.circles ∧
      ∀ (p : Fin (wireStops ins' out').length) (q : Fin (wireStops ins out).length),
        (p : ℕ) = q → (D'.pair p : ℕ) = D.pair q := by
  have hlen := wireStops_length ins out
  obtain ⟨out', ins', D', h1, h2, h3, h4⟩ := exists_directions out.length
    (ins.map List.length) D.circles
    (fun p => Fin.cast hlen (D.pair (Fin.cast hlen.symm p)))
    (fun p => ⟨by apply Fin.ext; simp [(D.isPairing _).1], fun h =>
      (D.isPairing (Fin.cast hlen.symm p)).2 (by
        apply Fin.ext
        have h' := congrArg Fin.val h
        simpa using h')⟩)
  refine ⟨out', ins', D', h1, h2, h3, fun p q hpq => ?_⟩
  have h5 := h4 p (Fin.cast hlen q) (by simpa using hpq)
  simpa using h5

end WFoamB.WiringSanity
