import Canon.Diagram.Linking
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Published3.Diagram.TorusLinkDiagram

/-!
# Tests for the torus link diagrams

* Counts: the diagram of `T(p, q)` has `q (p - 1)` crossings, all positive, and `gcd p q`
  components, and it is the closure of the torus braid.
* For coprime `p` and `q` it is a diagram of the torus knot in the three-sphere.
* Small cases: the unlinks, the curl `T(2, 1)`, the Hopf link `T(2, 2)` with linking number `1`,
  the right-handed trefoil `T(2, 3)`, which is not the left-handed one, and `T(3, 3)`.
-/

namespace Published3.TorusLinkDiagramSanity

open Diagram

/-- The word `(σ₁ ⋯ σ_{p-1}) ^ q` of the standard diagram. -/
def word (p q : ℕ) : List (Fin (p - 1) × Bool) :=
  (List.replicate q ((List.finRange (p - 1)).map fun i => (i, true))).flatten

/-! ### Counts -/

/-- The diagram of `T(p, q)` has `q (p - 1)` crossings. -/
theorem numCrossings_torusLinkDiagram (p q : ℕ) :
    (torusLinkDiagram p q).1.numCrossings = q * (p - 1) := by
  simp [torusLinkDiagram, Braid.closureDiagram]

/-- Every crossing of the diagram of `T(p, q)` is positive. -/
theorem sign_torusLinkDiagram (p q : ℕ) (c : (torusLinkDiagram p q).1.Crossing) :
    (torusLinkDiagram p q).1.sign (torusLinkDiagram p q).2 c = 1 := by
  refine (Braid.sign_closureOrientation (word p q) c).trans (if_pos ?_)
  have h : (word p q).get c ∈ word p q := List.get_mem _ c
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.1 h
  rw [List.eq_of_mem_replicate hl] at hc
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hc
  rw [← hi]

/-- The writhe of the diagram of `T(p, q)` is the number of its crossings, `q (p - 1)`. -/
theorem writhe_torusLinkDiagram (p q : ℕ) :
    (torusLinkDiagram p q).1.writhe (torusLinkDiagram p q).2 = (q * (p - 1) : ℕ) := by
  rw [PD.writhe, Finset.sum_congr rfl fun c _ => sign_torusLinkDiagram p q c]
  simp [numCrossings_torusLinkDiagram]

/-- The braid whose closure is drawn is the torus braid on `p` strands with `q` twists. -/
theorem mk_word (p q : ℕ) :
    Braid.BraidGroup.mk p (FreeGroup.mk (word p q)) = Braid.torusBraid p q := by
  rw [word, Braid.ClosedBraid.mk_flatten_replicate, Braid.mk_map_true_eq_prod,
    Braid.torusBraid_natCast]

/-- The link `T(p, q)` has `gcd p q` components, for `p ≥ 1`. -/
theorem numComponents_torusLinkDiagram {p : ℕ} (hp : 0 < p) (q : ℕ) :
    (torusLinkDiagram p q).1.numComponentsB = Nat.gcd p q := by
  have h := Braid.numComponents_closureDiagram (word p q)
  rw [mk_word, numCycles_eq_natCard, Braid.card_quotient_sameCycle_toPerm_torusBraid hp,
    Int.gcd_natCast_natCast] at h
  exact h

/-- For coprime `p ≥ 2` and `q ≥ 1` the diagram is one of the torus knot in the three-sphere. -/
theorem isDiagramOfSphere_torusLinkDiagram {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : Int.gcd (q : ℤ) (p : ℤ) = 1) :
    (torusLinkDiagram p q).1.IsDiagramOfSphere (torusLinkDiagram p q).2
      (Knot.torusKnot (q : ℤ) (p : ℤ) h) :=
  Knot.isDiagramOfSphere_closureDiagram_torusKnot hq hp h

/-! ### Small cases -/

/-- For `q = 0` the diagram consists of `p` circles without crossings. -/
theorem torusLinkDiagram_zero (p : ℕ) :
    (torusLinkDiagram p 0).1.numCrossings = 0 ∧ (torusLinkDiagram p 0).1.loops = p := by
  simp [torusLinkDiagram, Braid.closureDiagram]

/-- On two strands the diagram is the closure of the `q`-th power of the generator. -/
theorem torusLinkDiagram_two (q : ℕ) :
    torusLinkDiagram 2 q =
      ⟨Braid.closureDiagram (n := 2) (List.replicate q (0, true)),
        Braid.closureOrientation (n := 2) (List.replicate q (0, true))⟩ := by
  have h : word 2 q = List.replicate q (0, true) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [word, List.replicate_succ, List.flatten_cons, ← word, ih, List.replicate_succ]
      rfl
  exact congrArg (fun w => (⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ :
    Σ D : PD, D.Orientation)) h

/-- The diagram of `T(2, 1)` is the positive curl: the diagram of the unknot with one positive
crossing. -/
theorem torusLinkDiagram_two_one :
    (torusLinkDiagram 2 1).1.Iso Example.kink ∧ (torusLinkDiagram 2 1).1.numComponentsB = 1 := by
  refine ⟨⟨by decide, Equiv.refl _, fun _ => 0, ?_, ?_⟩, by decide⟩ <;> decide

/-- The diagram of `T(2, 2)` is the standard diagram of the Hopf link, and its two components have
linking number `1`. -/
theorem torusLinkDiagram_two_two :
    (torusLinkDiagram 2 2).1.Iso Example.hopf ∧ (torusLinkDiagram 2 2).1.numComponentsB = 2 ∧
      ∀ a b, a ≠ b → (torusLinkDiagram 2 2).1.linking (torusLinkDiagram 2 2).2 a b = 1 := by
  refine ⟨⟨by decide, Equiv.refl _, ![0, 2], ?_, ?_⟩, by decide, by decide⟩ <;> decide

set_option maxRecDepth 4000 in
/-- The diagram of `T(2, 3)` is the standard diagram of the right-handed trefoil, and not that of
the left-handed one. -/
theorem torusLinkDiagram_two_three :
    (torusLinkDiagram 2 3).1.Iso Example.trefoilRight ∧
      ¬ (torusLinkDiagram 2 3).1.Iso Example.trefoilLeft := by
  refine ⟨⟨by decide, Equiv.refl _, fun _ => 1, ?_, ?_⟩, ?_⟩ <;> decide

set_option maxRecDepth 20000 in
/-- The link `T(3, 3)` has three components, any two of them with linking number `1`. -/
theorem linking_torusLinkDiagram_three_three :
    (torusLinkDiagram 3 3).1.numComponentsB = 3 ∧
      ∀ a b, a ≠ b → (torusLinkDiagram 3 3).1.linking (torusLinkDiagram 3 3).2 a b = 1 := by
  decide

end Published3.TorusLinkDiagramSanity
