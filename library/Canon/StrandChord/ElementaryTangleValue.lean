/-
The values of the invariant of Le, Murakami and Ohtsuki on the elementary tangle diagrams.
-/
import Canon.StrandChord.ElementaryValues
import Canon.StrandChord.SignChange
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.SignChange

/-!
# The elements `Z(T)` of the elementary tangle diagrams

Le, Murakami and Ohtsuki cut a link diagram by horizontal lines into elementary tangle diagrams:
a crossing `X⁺_{k,n}` or `X⁻_{k,n}` between two neighbours among `n` strands, a cup `U_{k,n}` or
a cap `V_{k,n}` beside `n - 2` strands, each with any orientation of its components.  To each
of them they attach an element `Z(T)` of the completed space of chord diagrams on the components
of `T`, built from the elements `x⁺_{k,n}`, `x⁻_{k,n}`, `u_{k,n}` and `v_{k,n}` of the completed
algebra of chord diagrams on `n` strands and from the orientation-reversal maps `S_C`.

A component of a tangle diagram is an interval, so the chord diagrams on the components of `T`
are chord diagrams on strands, one strand for each component, and gluing the cup or the cap to
`n` strands is gluing two of the strands end to end.

## Main definitions

* `StrandChord.ElementaryTangle m`: the elementary tangle diagrams on `m + 1` points, with any
  orientation.
* `StrandChord.ElementaryTangle.value T`: the element `Z(T)`.
-/

namespace StrandChord

/-- The **elementary tangle diagrams** of Le, Murakami and Ohtsuki, between two horizontal
lines, for `n = m + 1`: a diagram `X⁺_{k,n}`, `X⁻_{k,n}`, `U_{k,n}` or `V_{k,n}` of Figure 2, for
a pair of neighbours `k`, `k + 1` among `n` points, possibly with the reverse orientation on
some of its components.

* `pos k reversed`, `neg k reversed`: `X⁺_{k,n}`, `X⁻_{k,n}`, with `n` strands from the upper
  line to the lower line, the `k`-th and the `(k + 1)`-th of which cross once; with all strands
  oriented downwards, as in Figure 2, the crossing is positive in `X⁺` and negative in `X⁻`.
* `cup k reversed`: `U_{k,n}`, with `n` upper points and `n - 2` lower points; the `k`-th and
  the `(k + 1)`-th upper points are joined by an arc, which in Figure 2 goes from its left end to
  its right end, and the others are the ends of vertical strands, which point down.
* `cap k reversed`: `V_{k,n}`, the same with the two lines exchanged.

`reversed` is the set of the components whose orientation is opposite to that of Figure 2: any
set, empty for the figure itself.  A crossing has `n` components, a cup or a cap `n - 1`.

See more: le-murakami-ohtsuki p.7
Convention: points and components are numbered from `0`, left to right: `k : Fin m` is the pair `k.castSucc`, `k.succ` among `m + 1` points, the source's `k + 1`, `k + 2`. The strands that cross are the components `k`, `k + 1`, numbered by their lower ends; the arc of a cup or a cap is the component `k`. -/
inductive ElementaryTangle (m : ℕ)
  | pos (k : Fin m) (reversed : Finset (Fin (m + 1)))
  | neg (k : Fin m) (reversed : Finset (Fin (m + 1)))
  | cup (k : Fin m) (reversed : Finset (Fin m))
  | cap (k : Fin m) (reversed : Finset (Fin m))
  deriving DecidableEq

namespace ElementaryTangle

variable {m : ℕ}

/-- The number of the components of an elementary tangle diagram on `n = m + 1` points: `n` for
a crossing, and `n - 1` for a cup or a cap, the arc and `n - 2` strands. -/
def components : ElementaryTangle m → ℕ
  | pos _ _ => m + 1
  | neg _ _ => m + 1
  | cup _ _ => m
  | cap _ _ => m

/-- The gluing of `n = m + 1` strands onto the components of the cup or the cap of the pair
`k`, `k + 1`: the strands `k` and `k + 1` become the two halves of the arc, which is the
component `k`, the strand `k + 1` as the first piece and the strand `k` as the second; a strand
on the left of them is the component of the same number, and a strand on their right is the
component of the number less by one. -/
def arcPiece (k : Fin m) (s : Fin (m + 1)) : Fin m × ℕ :=
  (k.predAbove s, if s = k.castSucc then 1 else 0)

/-- The orientation-reversal map `S_C` of the strand `c`, on the completed algebra of chord
diagrams on `n` strands: the sign-change operation of the strand, `StrandChord.signChange`,
applied to every term of a formal sum.  It sends a chord diagram to the diagram with the end
points on the strand `c` in the opposite order, times `-1` to the number of these end points. -/
noncomputable def reverseStrand (n : ℕ) (c : Fin n) :
    Module.End ℂ (CompletedChordAlgebra ℂ (Fin n)) :=
  GradedCompletion.mapL (signChange ℂ n c) (signChange_mem_degreePart ℂ c)

/-- The orientation-reversal map of the strand `c` is the gluing that keeps every strand in its
place and turns exactly the strand `c` upside down. -/
theorem reverseStrand_eq_glue (n : ℕ) (c : Fin n) :
    reverseStrand n c =
      CompletedChordAlgebra.glue ℂ (fun s => (s, 0)) (fun s => decide (s = c)) := by
  simp only [reverseStrand, CompletedChordAlgebra.glue, signChange_eq_glue]

/-- The orientation-reversal maps of the strands of a set commute with each other. -/
theorem pairwise_commute_reverseStrand (n : ℕ) (s : Set (Fin n)) :
    s.Pairwise (Function.onFun Commute (reverseStrand n)) := by
  have inj : Function.Injective (fun s : Fin n => (s, 0)) := fun _ _ h => (Prod.mk.inj h).1
  have key : ∀ (a b : Fin n) (x : CompletedChordAlgebra ℂ (Fin n)),
      reverseStrand n a (reverseStrand n b x) =
        CompletedChordAlgebra.glue ℂ (fun s => (s, 0))
          (fun s => xor (decide (s = a)) (decide (s = b))) x := fun a b x => by
    rw [reverseStrand_eq_glue, reverseStrand_eq_glue]
    exact CompletedChordAlgebra.glue_glue ℂ inj inj _ _ inj (fun _ => rfl)
      (fun _ _ _ h => absurd h (lt_irrefl _)) (fun _ => Bool.xor_comm _ _) x
  intro a _ b _ _
  refine LinearMap.ext fun x => (key a b x).trans ?_
  rw [show (reverseStrand n b * reverseStrand n a) x = reverseStrand n b (reverseStrand n a x)
    from rfl, key b a x]
  exact congrArg (fun t => CompletedChordAlgebra.glue ℂ (fun s => (s, 0)) t x)
    (funext fun _ => Bool.xor_comm _ _)

/-- The product `S_{C_1} ⋯ S_{C_r}` of the orientation-reversal maps of the strands
`C_1, …, C_r` of a set; these maps commute, so the product does not depend on an order of the
strands.  For the empty set it is the identity. -/
noncomputable def reverseStrands {n : ℕ} (rev : Finset (Fin n)) :
    Module.End ℂ (CompletedChordAlgebra ℂ (Fin n)) :=
  rev.noncommProd (reverseStrand n) (pairwise_commute_reverseStrand n _)

open CompletedChordAlgebra in
/-- The element **`Z(T)`** of an elementary tangle diagram `T`, in the completed algebra of
chord diagrams on the components of `T` over `ℂ`; the components are strands, numbered from left
to right.  For the diagrams of Figure 2, oriented as drawn there:

1. `Z(X⁺_{k,n}) = x⁺_{k,n}`, and
2. `Z(X⁻_{k,n}) = x⁻_{k,n}`: the crossing without chords on top of the element of the completed
   algebra of chord diagrams on `n` strands.
3. `Z(U_{k,n})` is `S_{C_{k+1}}(u_{k,n})` with the cup without chords glued below it: the strand
   `k + 1` of `u_{k,n}` is reversed, each diagram taking the sign `-1` to the number of its end
   points on it, and the strands `k`, `k + 1` are joined at their lower ends into the arc.
4. `Z(V_{k,n})` is `S_{C_k}(v_{k,n})` with the cap without chords glued on top of it: the strand
   `k` of `v_{k,n}` is reversed, with that sign, and the strands `k`, `k + 1` are joined at
   their upper ends into the arc.
5. For `T` obtained from a diagram `T'` of Figure 2 by reversing the components `C_1, …, C_r`,
   the set `reversed` of `T`: `Z(T) = S_{C_1}(⋯ S_{C_r}(Z(T')) ⋯)`.

See more: le-murakami-ohtsuki p.8
See more: le-murakami-ohtsuki p.8
Convention: components are numbered from `0`, left to right, a crossing strand by its lower end. The library's strands point up: a component is read against its arrow (no sign: a chord has two ends), an arc of Figure 2 from its right end, its right half first. The product over the reversed components needs no order: the maps `S_C` commute. -/
noncomputable def value : (T : ElementaryTangle m) → CompletedChordAlgebra ℂ (Fin T.components)
  | pos k rev => reverseStrands rev (permute ℂ (Equiv.swap k.castSucc k.succ) (xPlus k))
  | neg k rev => reverseStrands rev (permute ℂ (Equiv.swap k.castSucc k.succ) (xMinus k))
  | cup k rev => reverseStrands rev
      (glue ℂ (arcPiece k) (fun _ => false) (reverseStrand (m + 1) k.succ (uElement k)))
  | cap k rev => reverseStrands rev
      (glue ℂ (arcPiece k) (fun _ => false) (reverseStrand (m + 1) k.castSucc (vElement k)))

end ElementaryTangle

end StrandChord
