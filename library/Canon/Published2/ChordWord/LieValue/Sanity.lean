import Canon.Lemmas.Links2.ChordWord.Horizontal
import Canon.Lemmas.Links2.ChordWord.Rename
import Canon.Lemmas.Links2.ChordWord.StrandWeight
import Canon.Published2.ChordWord.LieValue

/-!
# Tests for the values of chord diagrams on lines
-/

namespace Published2.ChordWord.LieValue.Sanity

open UniversalEnvelopingAlgebra

open scoped TensorProduct

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {n m : ℕ}

/-- The formula of Le and Murakami: for `t = ∑ gₛ ⊗ gₛ` the value is the sum over the states, which
give an index `s` to every chord; in a state the elements `gₛ` are multiplied along every line. -/
theorem lieValue_orthonormal {κ : Type*} [Fintype κ] (x : κ → g)
    (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    w.lieValue (∑ s, x s ⊗ₜ[k] x s) = ∑ σ : Fin m → κ, PiTensorProduct.tprod k fun l =>
      ((w.word (.inl l)).map fun a => ι k (x (σ a))).prod :=
  w.lieValue_sum_self x

/-- The ends of two chords on two lines. -/
theorem ends_two (w : ChordWord (Fin 2) (Fin 0) (Fin m)) :
    w.ends = (w.word (.inl 0)).map (Prod.mk 0) ++ (w.word (.inl 1)).map (Prod.mk 1) := by
  simp [ends, List.finRange_succ]

/-- The value in terms of the list of the ends. -/
theorem lieValue_eq_of_ends (t : g ⊗[k] g) (w : ChordWord (Fin n) (Fin 0) (Fin m))
    {E : List (Fin n × Fin m)} (h : w.ends = E) :
    w.lieValue t = mulAlong k g (fun p : Fin E.length => E[p].1) (List.ofFn fun a =>
      ∑ p : Fin E.length, ∑ q : Fin E.length,
        if p < q ∧ E[p].2 = a ∧ E[q].2 = a then legPair k g _ p q t else 0).prod := by
  subst h
  rfl

/-- A tensor in two factors, multiplied along the lines. -/
theorem mulAlong_legPair (l : Fin 2 → Fin n) (t : g ⊗[k] g) :
    mulAlong k g l (legPair k g 2 0 1 t) = legPair k g n (l 0) (l 1) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
  | tmul a b =>
    have h : legPair k g 2 0 1 (a ⊗ₜ b) = PiTensorProduct.tprod k ![ι k a, ι k b] := by
      refine (PiTensorProduct.tprod_mul_tprod (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g)
        _ _).trans (congrArg (PiTensorProduct.tprod k) (funext fun i => ?_))
      fin_cases i <;> simp [Pi.mulSingle, Function.update]
    rw [h, mulAlong, PiTensorProduct.lift.tprod]
    simp [List.ofFn_succ]
    exact (PiTensorProduct.tprod_mul_tprod (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) _ _).symm

/-- The value of one chord is `t` in the factors of the lines of its two ends. -/
theorem lieValue_one_chord (t : g ⊗[k] g) (w : ChordWord (Fin n) (Fin 0) (Fin 1)) {l l' : Fin n}
    (h : w.ends = [(l, 0), (l', 0)]) : w.lieValue t = legPair k g n l l' t := by
  have hl : (fun p : Fin [(l, (0 : Fin 1)), (l', 0)].length => [(l, (0 : Fin 1)), (l', 0)][p].1) =
      ![l, l'] := by
    funext p
    fin_cases p <;> rfl
  rw [lieValue_eq_of_ends t w h, hl]
  exact Eq.trans (by simp [List.ofFn_succ, Fin.sum_univ_succ]) (mulAlong_legPair ![l, l'] t)

/-- A chord between two lines has the value `t`, the first factor on the first line. -/
theorem lieValue_horizontal (t : g ⊗[k] g) (w : ChordWord (Fin 2) (Fin 0) (Fin 1))
    (h0 : w.word (.inl 0) = [0]) (h1 : w.word (.inl 1) = [0]) :
    w.lieValue t = legPair k g 2 0 1 t :=
  lieValue_one_chord t w <| by
    rw [ends_two, h0, h1]
    rfl

/-- A chord on one line has the value `a * b` for `t = a ⊗ b`. For the tensor of an invariant form
this is the Casimir element. -/
theorem lieValue_isolated (a b : g) (w : ChordWord (Fin 1) (Fin 0) (Fin 1))
    (h0 : w.word (.inl 0) = [0, 0]) :
    w.lieValue (a ⊗ₜ[k] b) = PiTensorProduct.tprod k fun _ => ι k a * ι k b := by
  have h : w.ends = [(0, 0), (0, 0)] := by
    simp [ends, List.finRange_succ, h0]
  refine (lieValue_one_chord _ w h).trans ((PiTensorProduct.tprod_mul_tprod (R := k)
    (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) _ _).trans
      (congrArg (PiTensorProduct.tprod k) (funext fun i => ?_)))
  rw [Subsingleton.elim i 0]
  simp [Pi.mulSingle, Function.update]

/-- The value does not depend on the names of the chords. -/
theorem lieValue_eq_of_equivalent (t : g ⊗[k] g) {w v : ChordWord (Fin n) (Fin 0) (Fin m)}
    (h : w.Equivalent v) : w.lieValue t = v.lieValue t :=
  ChordWord.lieValue_eq_of_equivalent h t

/-- For a symmetric invariant tensor the value of horizontal chords is the value of the library for
words in horizontal chords. -/
theorem lieValue_horizontal_chords {t : g ⊗[k] g} (ht : LieAlgebra.IsSymmInvariantTensor k t)
    (c : Fin m → ChordDiagram.Chord n) : (horizontal c).lieValue t =
      InvariantTensor.chordValue ht n (ChordDiagram.HorizontalAlgebra.ofWord k (List.ofFn c)) :=
  ChordWord.lieValue_horizontal ht c

/-- For an orthonormal basis `b` of a Lie algebra the value at `∑ b s ⊗ b s` is the value in the
library's weight system for chord diagrams on strands. There the elements on a strand are multiplied
from its end to its start, so the diagram is turned upside down. -/
theorem lieValue_eq_strandLieWeight {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : LinearMap.BilinForm k g) (hB : B.lieInvariant g) (b : Module.Basis κ k g)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    w.lieValue (∑ s, b s ⊗ₜ[k] b s) = Published3.strandLieWeight B hB b hb (Fin n)
      (StrandChord.ChordAlgebra.glue k (fun s => (s, 0)) (fun _ => true)
        (.of k (Fin n) w.strand)) :=
  ChordWord.lieValue_eq_strandLieWeight b B hB hb w

end Published2.ChordWord.LieValue.Sanity
