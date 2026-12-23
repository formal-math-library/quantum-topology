import Canon.Lemmas.Links2.LongManifold.Extension
import Canon.Published2.LongManifold.Cuts

/-!
# The long manifold of a morphism of the cobordism category

A morphism of the cobordism category is a compact manifold in `[a₀, a₁] × ℝ^∞` that is a product
near its two ends.  With a half-infinite cylinder attached to each end it becomes a long manifold,
which is straight at the cuts `a₀` and `a₁`.

## Main definition

* `Published2.LongManifold.ofHom f`: the long manifold of the morphism `f`, with its two cuts.
-/

namespace Published2.LongManifold

open Bundle CobordismProgram HigherBord

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l : ℕ} {A B : CobObj F E d l}

/-- A manifold in `[a₀, a₁] × ℝ^∞` together with the cylinders `(-∞, a₀] × M₀` and
`[a₁, ∞) × M₁`. -/
def withCylinders (A B : CobObj F E d l) (G : Set (GraphInf F E 1 l)) : Set (GraphInf F E 1 l) :=
  A.cylinder ∩ {z | graphTime z ≤ A.time (graphParam z)} ∪ G ∪
    B.cylinder ∩ {z | B.time (graphParam z) ≤ graphTime z}

/-- Up to the incoming end it is the product with the incoming manifold. -/
theorem mem_withCylinders_of_le (W : Bordism A B) {z : GraphInf F E 1 l}
    (hz : graphTime z ≤ A.time (graphParam z)) :
    z ∈ withCylinders A B W.graph ↔ z ∈ A.cylinder := by
  refine ⟨?_, fun h => .inl (.inl ⟨h, hz⟩)⟩
  rintro ((h | h) | h)
  · exact h.1
  · obtain ⟨ε, -, hpos, hε⟩ := W.collar_left
    exact (hε z (W.time_le_graphTime z h) (by linarith [hpos (graphParam z)])).1 h
  · exact absurd h.2 (hz.trans_lt (W.time_lt _)).not_ge

/-- From the outgoing end on it is the product with the outgoing manifold. -/
theorem mem_withCylinders_of_ge (W : Bordism A B) {z : GraphInf F E 1 l}
    (hz : B.time (graphParam z) ≤ graphTime z) :
    z ∈ withCylinders A B W.graph ↔ z ∈ B.cylinder := by
  refine ⟨?_, fun h => .inr ⟨h, hz⟩⟩
  rintro ((h | h) | h)
  · exact absurd h.2 ((W.time_lt _).trans_le hz).not_ge
  · obtain ⟨ε, -, hpos, hε⟩ := W.collar_right
    exact (hε z (W.graphTime_le_time z h) (by linarith [hpos (graphParam z)])).1 h
  · exact h.1

/-- Between the ends it is the bordism. -/
theorem mem_withCylinders_iff (W : Bordism A B) {z : GraphInf F E 1 l}
    (hA : A.time (graphParam z) ≤ graphTime z) (hB : graphTime z ≤ B.time (graphParam z)) :
    z ∈ withCylinders A B W.graph ↔ z ∈ W.graph := by
  refine ⟨?_, fun h => .inl (.inr h)⟩
  rintro ((h | h) | h)
  · obtain ⟨ε, -, hpos, hε⟩ := W.collar_left
    have ht : graphTime z ≤ A.time (graphParam z) := h.2
    exact (hε z hA (by linarith [hpos (graphParam z)])).2 h.1
  · exact h
  · obtain ⟨ε, -, hpos, hε⟩ := W.collar_right
    have ht : B.time (graphParam z) ≤ graphTime z := h.2
    exact (hε z hB (by linarith [hpos (graphParam z)])).2 h.1

/-- The **long manifold of a morphism** of the cobordism category from `(a₀, M₀)` to `(a₁, M₁)`,
given by a manifold `W` in `[a₀, a₁] × ℝ^∞`: the union of `W` with the cylinders `(-∞, a₀] × M₀` and
`[a₁, ∞) × M₁`, with the cuts `a₀` and `a₁`.  For an identity it is the cylinder `ℝ × M`.

See more: gmtw-homotopy-type-cobordism p.18 -/
def ofHom : {A B : CobObj F E d l} → CobHom A B → LongCuts F E d 1 l
  | A, _, .id _ =>
    { graph := A.cylinder
      isFamily := A.isFamily
      cut := fun _ => A.time
      isSmooth_cut := fun _ => A.isSmooth_time
      monotone_cut := monotone_const
      isOpen_cut_eq := fun _ _ => by simp
      isTransverseAt := fun _ _ hz _ => CobObj.exists_upright hz }
  | A, B, .bordism W =>
    { graph := withCylinders A B W.graph
      isFamily := W.isStructuredFamily_extension (fun _ hz => mem_withCylinders_of_le W hz.le)
        (fun _ => mem_withCylinders_iff W) fun _ hz => mem_withCylinders_of_ge W hz.le
      cut := ![A.time, B.time]
      isSmooth_cut := Fin.forall_fin_two.2 ⟨A.isSmooth_time, B.isSmooth_time⟩
      monotone_cut := Fin.monotone_iff_le_succ.2 fun i s => by
        rw [Subsingleton.elim i 0]
        exact (W.time_lt s).le
      isOpen_cut_eq := fun i j => by
        have h : ∀ s, A.time s ≠ B.time s := fun s => (W.time_lt s).ne
        fin_cases i <;> fin_cases j <;> simp [h, (h _).symm]
      isTransverseAt := Fin.forall_fin_two.2
        ⟨fun z hz ht => by
          obtain ⟨w, hw, hwz, hw0⟩ := CobObj.exists_upright ((mem_withCylinders_of_le W ht.le).1 hz)
          refine ⟨w, (mem_withCylinders_of_le W ?_).2 hw, hwz, hw0⟩
          rw [graphTime, graphParam, hwz]
          exact ht.le,
        fun z hz ht => by
          obtain ⟨w, hw, hwz, hw0⟩ := CobObj.exists_upright ((mem_withCylinders_of_ge W ht.ge).1 hz)
          refine ⟨w, (mem_withCylinders_of_ge W ?_).2 hw, hwz, hw0⟩
          rw [graphTime, graphParam, hwz]
          exact ht.ge⟩ }

end Published2.LongManifold
