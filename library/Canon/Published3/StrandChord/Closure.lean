/-
The closure of chord diagrams on strands to chord diagrams on loops.
-/
import Canon.Lemmas.StrandChord.ClosuresRational
import Canon.StrandChord.CrossedProduct
import Mathlib.Algebra.DirectSum.Module

/-!
# The closure of chord diagrams on strands

A pair `(D, s)` of a chord diagram `D` on `n` vertical strands and a permutation `s` of the strands
closes up, like a braid, to a chord diagram on loops: the strands of every cycle of `s` are joined
end to end.  This defines a linear map from the crossed product of the algebra of chord diagrams on
`n` strands with the symmetric group to the chord diagrams on any number of loops.

## Main definitions

* `Published3.strandClosure R n`: the closure `(D, s) ↦ ⟨(D, s)⟩`.
-/

namespace Published3

open ChordDiagram StrandChord

namespace strandClosure

variable {n : ℕ} (s : Equiv.Perm (Fin n))

/-- The leftmost strands of the loops to which the strands close up along the permutation `s`, one
strand for each cycle of `s`. -/
def leftmost : Finset (Fin n) := {a | ∀ b, s.SameCycle a b → a ≤ b}

/-- The leftmost strand of the loop number `c`.  The loops are numbered from left to right by their
leftmost strands. -/
def first (c : Fin (leftmost s).card) : Fin n := (leftmost s).orderEmbOfFin rfl c

/-- Every strand lies on exactly one loop. -/
theorem existsUnique_sameCycle (a : Fin n) : ∃! c, s.SameCycle (first s c) a := by
  have hne : (Finset.univ.filter fun b => s.SameCycle a b).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Equiv.Perm.SameCycle.refl s a⟩⟩
  obtain ⟨m, ham, hmin⟩ : ∃ m, s.SameCycle a m ∧ ∀ b, s.SameCycle a b → m ≤ b :=
    ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun b hb =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)⟩
  have hleft : m ∈ Set.range ((leftmost s).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, fun b hb => hmin b (ham.trans hb)⟩)
  obtain ⟨c, hc⟩ := hleft
  refine ⟨c, show s.SameCycle ((leftmost s).orderEmbOfFin rfl c) a from hc.symm ▸ ham.symm,
    fun c' hc' => ?_⟩
  have h := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (leftmost s) rfl c')).2
  refine ((leftmost s).orderEmbOfFin rfl).injective (le_antisymm ?_ ?_)
  · exact h _ (hc.symm ▸ hc'.trans ham)
  · exact hc.symm ▸ hmin _ hc'.symm

/-- The number of the loop on which the strand `a` lies. -/
noncomputable def loop (a : Fin n) : Fin (leftmost s).card := (existsUnique_sameCycle s a).choose

/-- The strands of the loop number `c` in the order in which the loop runs down them: it starts at
the top of its leftmost strand, and goes on from the bottom of a strand `a` at the top of the strand
`s⁻¹ a`. -/
def strands (c : Fin (leftmost s).card) : List (Fin n) :=
  List.iterate (⇑s⁻¹) (first s c) (Finset.card {a | s.SameCycle (first s c) a})

/-- The closure of a formal sum of chord diagrams on the strands along a permutation `s`, term by
term: a formal sum of chord diagrams on the loops. -/
noncomputable def along (R : Type*) [CommRing R] :
    CompletedChordAlgebra R (Fin n) →ₗ[R] Space.Completed R (leftmost s).card where
  toFun D d := ⟨ChordAlgebra.closures R (loop s) (strands s)
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d D), by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (GradedCompletion.component_mem d D)
    · rintro _ ⟨E, hE, rfl⟩
      exact hE ▸ ChordAlgebra.closures_of_mem_degree R (loop s) (strands s) E
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro z a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ z ha⟩
  map_add' D E := by
    funext d
    exact Subtype.ext (by simp only [map_add]; rfl)
  map_smul' r D := by
    funext d
    exact Subtype.ext (by simp only [map_smul]; rfl)

end strandClosure

open strandClosure in
/-- The **closure of chord diagrams on strands**: the linear map `P_n ⋊ R[S_n] → Ω` that closes the
strands of a pair `(D, s)` along the permutation `s` to a diagram `⟨(D, s)⟩` on loops.  Here `P_n`
is the algebra of chord diagrams on `n` vertical strands, `S_n` permutes the strands, and `Ω` is the
direct sum over `l` of the spaces of chord diagrams on `l` numbered loops.

The loops are those of a braid with the permutation `s`, closed by arcs from its bottom to its top:
each cycle of `s` gives one loop, which runs down a strand `a` and goes on at the top of the strand
`s⁻¹ a`.  The chords of `D` stay where they are on the strands.

Convention: all spaces are completed in the number of chords, over any commutative ring; the product of `P_n ⋊ R[S_n]` is `(D, s) (E, t) = (D · s(E), s t)` with the first factor on top, which makes the strand after `a` the strand `s⁻¹ a`; the loops are numbered from left to right by their leftmost strands.

See more: le-murakami-universal-vk p.23
See more: standard textbooks -/
noncomputable def strandClosure (R : Type*) [CommRing R] (n : ℕ) :
    crossedProduct R n →ₗ[R] DirectSum ℕ fun l => Space.Completed R l :=
  Finsupp.lsum R (fun s => DirectSum.lof R ℕ (fun l => Space.Completed R l) (leftmost s).card ∘ₗ
    along s R) ∘ₗ SkewMonoidAlgebra.coeffLinearEquiv.toLinearMap

end Published3
