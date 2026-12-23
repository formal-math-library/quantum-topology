/-
Tests for the closure of chord diagrams on strands.
-/
import Canon.Lemmas.ChordDiagram.ReducedSmall
import Canon.Lemmas.FurtherTheory.StrandClosure
import Canon.Lemmas.Links3.StrandChord.Closure
import Canon.Published3.StrandChord.Closure

/-!
# Tests for the closure of chord diagrams on strands

A chord between two strands closes up to a chord between two loops, or, along the transposition, to
a loop with one chord.  On three strands joined to one loop the order of the strands matters.  The
part of the closure on one loop is a trace on the crossed product, and for one strand the closure is
a bijection.
-/

namespace Published3.StrandClosureSanity

open ChordDiagram StrandChord strandClosure

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The formal sum whose only term is the class of the chord diagram `D`. -/
noncomputable def single (D : Diagram (Fin n)) : CompletedChordAlgebra R (Fin n) :=
  GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R (Fin n)) D.degree
    ⟨ChordAlgebra.of R (Fin n) D, ChordAlgebra.of_mem_degreePart R (Fin n) D⟩

/-- The product of the chords of a list, the first of them on top.  A chord is given by its name and
its two strands. -/
def chords (cs : List (ℕ × Fin n × Fin n)) : Diagram (Fin n) :=
  (cs.map fun c => Diagram.chord c.2.1 c.2.2).prod

/-- A product of `d` chords has degree `d`. -/
theorem degree_chords (cs : List (ℕ × Fin n × Fin n)) : (chords cs).degree = cs.length := by
  induction cs with
  | nil => exact Diagram.degree_one
  | cons c cs ih =>
    rw [List.length_cons, ← ih, chords, List.map_cons, List.prod_cons, Diagram.degree_mul,
      Diagram.degree_chord, add_comm]
    rfl

/-- The closure of the pair `(D, s)` on `l` loops, in degree `d`. -/
noncomputable def closeUp (l d : ℕ) (D : Diagram (Fin n)) (s : Equiv.Perm (Fin n)) : Space R l :=
  (DirectSum.component R ℕ (fun l => Space.Completed R l) l
    (strandClosure R n (crossedProduct.pair R (single R D) s))).term d

/-- Value. The closure of a product of chords between different strands: every loop reads on each of
its strands the names of the chords that end there, from the top. -/
theorem closeUp_chords (s : Equiv.Perm (Fin n)) {l : ℕ} (h : (leftmost s).card = l)
    (cs : List (ℕ × Fin n × Fin n)) (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2)
    (hT : (cs.map Prod.fst).Nodup) :
    closeUp R l cs.length (chords cs) s =
      Space.ofWords R fun c => (strands s (Fin.cast h.symm c)).flatMap fun a =>
        (cs.filter fun c => c.2.1 = a ∨ c.2.2 = a).map Prod.fst := by
  rw [← degree_chords, closeUp, component_strandClosure_pair s R h,
    ← closures_prod_chord s R h cs hcs hT, single, GradedCompletion.component_ofHomogeneous_self]
  congr 1
  exact (map_list_prod (ChordAlgebra.of R (Fin n)) _).trans (congrArg _ List.map_map)

/-- Value. Two strands joined by a chord close up along the transposition to the diagram `Θ`, a
loop with one chord. -/
theorem closeUp_swap :
    closeUp ℚ 1 1 (chords [(0, 0, 1)]) (Equiv.swap (0 : Fin 2) 1) =
      Space.of ℚ (OnCircles.mk ![[0, 0]] (by decide)) := by
  refine (closeUp_chords ℚ _ (by decide) [(0, 0, 1)] (by decide) (by decide)).trans ?_
  rw [← Space.ofWords_of_isCode]
  congr 1
  decide +kernel

/-- Value. Three strands close up along the cycle `0 ↦ 1 ↦ 2 ↦ 0` to one loop, which runs through
them in the order `0, 2, 1`.  A chord between the strands `0` and `1` above a chord between the
strands `0` and `2` gives two chords that do not cross, and in the other order two that cross. -/
theorem closeUp_cycle :
    closeUp ℚ 1 2 (chords [(0, 0, 1), (1, 0, 2)]) (finRotate 3) =
        Space.of ℚ (OnCircles.mk ![[0, 1, 1, 0]] (by decide)) ∧
      closeUp ℚ 1 2 (chords [(0, 0, 2), (1, 0, 1)]) (finRotate 3) =
        Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  constructor
  · refine (closeUp_chords ℚ _ (by decide +kernel) [(0, 0, 1), (1, 0, 2)] (by decide)
      (by decide)).trans ?_
    rw [← Space.ofWords_of_isCode]
    congr 1
    decide +kernel
  · refine (closeUp_chords ℚ _ (by decide +kernel) [(0, 0, 2), (1, 0, 1)] (by decide)
      (by decide)).trans ?_
    rw [← Space.ofWords_of_isCode]
    congr 1
    decide +kernel

/-- Value. Along the identity two strands joined by a chord close up to two loops joined by a
chord. -/
theorem closeUp_one :
    closeUp ℚ 2 1 (chords [(0, 0, 1)]) (1 : Equiv.Perm (Fin 2)) =
      Space.of ℚ (OnCircles.mk ![[0], [0]] (by decide)) := by
  have hs : ∀ c, strands (1 : Equiv.Perm (Fin 2)) c = [first 1 c] := fun c => by
    have h : Finset.card {b | (1 : Equiv.Perm (Fin 2)).SameCycle (first 1 c) b} = 1 :=
      Finset.card_eq_one.mpr ⟨first 1 c, by ext b; simp [Equiv.Perm.sameCycle_one, eq_comm]⟩
    rw [strands, h]
    rfl
  refine (closeUp_chords ℚ _ (by decide) [(0, 0, 1)] (by decide) (by decide)).trans ?_
  rw [← Space.ofWords_of_isCode]
  congr 1
  funext c
  rw [hs]
  generalize first 1 (Fin.cast _ c) = a
  revert a c
  decide

/-- Property. The part of the closure on one loop is a trace on the crossed product: it has the same
value at the products `(D, s) (E, t)` and `(E, t) (D, s)`. -/
theorem strandClosure_mul_comm (D E : CompletedChordAlgebra R (Fin n)) (s t : Equiv.Perm (Fin n))
    (hst : (leftmost (s * t)).card = 1) (hts : (leftmost (t * s)).card = 1) :
    DirectSum.component R ℕ (fun l => Space.Completed R l) 1
        (strandClosure R n (crossedProduct.pair R D s * crossedProduct.pair R E t)) =
      DirectSum.component R ℕ (fun l => Space.Completed R l) 1
        (strandClosure R n (crossedProduct.pair R E t * crossedProduct.pair R D s)) := by
  have hpair : ∀ (D E : CompletedChordAlgebra R (Fin n)) (s t : Equiv.Perm (Fin n)),
      crossedProduct.pair R D s * crossedProduct.pair R E t =
        crossedProduct.pair R (D * CompletedChordAlgebra.permute R s E) (s * t) := fun D E s t =>
    letI := CompletedChordAlgebra.permAction R n
    SkewMonoidAlgebra.single_mul_single
  have hpull : ∀ (s : Equiv.Perm (Fin n)) (E : CompletedChordAlgebra R (Fin n)) (d : ℕ),
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
          (CompletedChordAlgebra.permute R s E) =
        ChordAlgebra.pull R (fun i => some (s.symm i))
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d E) := fun s E d =>
    CompletedChordAlgebra.component_pull R _ _ _
  let a := first (s * t) (Fin.cast hst.symm 0)
  rw [hpair, hpair]
  funext d
  refine Subtype.ext ((component_one_strandClosure_pair _ R hst a _ d).trans
    (Eq.trans ?_ (component_one_strandClosure_pair _ R hts a _ d).symm))
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, hpull, hpull]
  exact ChordAlgebra.closurePerm_mul_comm R s t a a _ _

/-- Property. For one strand the closure is a bijection from the formal sums of chord diagrams on
the strand onto those on a circle. -/
theorem strandClosure_one_bijective :
    Function.Bijective fun D : CompletedChordAlgebra R (Fin 1) =>
      DirectSum.component R ℕ (fun l => Space.Completed R l) 1
        (strandClosure R 1 (crossedProduct.pair R D 1)) := by
  convert FurtherTheory.bijective_circleClosure (R := R) using 1
  funext D d
  refine Subtype.ext ((component_one_strandClosure_pair 1 R (by decide) 0 D d).trans ?_)
  rfl

end Published3.StrandClosureSanity
