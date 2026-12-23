import Canon.Topology.Knot.QuantumInvariant.ReshetikhinTuraev
import Mathlib.Algebra.BigOperators.Fin

/-!
# Evaluation of the operator of a product of simple tangles

The entry `TangleData.stackEntry` of a product of simple tangles is a sum over the indices at all
heights between the simple tangles.  Here it is written as a value at the upper indices and a
function of the lower indices, which is evaluated from the top to the bottom.  With any matrices, it
does not change when two simple tangles side by side exchange their heights or are put at one
height, and vertical strands on both sides keep their indices.
-/

namespace ComplementaryLemmas.ReshetikhinTuraev

open TangleGenerator _root_.ReshetikhinTuraev

variable {k : Type*} [CommRing k] {N : ℕ}

/-- The sum of the values of a function at the words of length `n`. -/
def wordSum (n : ℕ) (f : List (Fin N) → k) : k := ((TangleData.basisWords N n).map f).sum

theorem wordSum_zero (f : List (Fin N) → k) : wordSum 0 f = f [] := by
  simp [wordSum, TangleData.basisWords]

theorem wordSum_succ (n : ℕ) (f : List (Fin N) → k) :
    wordSum (n + 1) f = ∑ i, wordSum n fun m => f (i :: m) := by
  simp only [wordSum, TangleData.basisWords, Fin.sum_univ_def, List.flatMap_def, List.map_flatten,
    List.map_map, List.sum_flatten, Function.comp_def]

theorem wordSum_congr {n : ℕ} {f g : List (Fin N) → k} (h : ∀ m, m.length = n → f m = g m) :
    wordSum n f = wordSum n g := by
  induction n generalizing f g with
  | zero => rw [wordSum_zero, wordSum_zero, h _ rfl]
  | succ n ih =>
    rw [wordSum_succ, wordSum_succ]
    exact Finset.sum_congr rfl fun i _ => ih fun m hm => h _ (by simp [hm])

theorem wordSum_add (p q : ℕ) (f : List (Fin N) → k) :
    wordSum (p + q) f = wordSum p fun m => wordSum q fun m' => f (m ++ m') := by
  induction p generalizing f with
  | zero => simp [wordSum_zero]
  | succ p ih => simp only [Nat.succ_add, wordSum_succ, ih, List.cons_append]

theorem wordSum_mul (n : ℕ) (c : k) (f : List (Fin N) → k) :
    (wordSum n fun m => c * f m) = c * wordSum n f := by
  simp only [wordSum, List.sum_map_mul_left]

theorem wordSum_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → List (Fin N) → k) :
    (wordSum n fun m => ∑ i ∈ s, f i m) = ∑ i ∈ s, wordSum n (f i) := by
  induction n generalizing f with
  | zero => simp only [wordSum_zero]
  | succ n ih => simp only [wordSum_succ, ih, Finset.sum_comm (s := s)]

theorem wordSum_comm (p q : ℕ) (f : List (Fin N) → List (Fin N) → k) :
    (wordSum p fun m => wordSum q fun m' => f m m') =
      wordSum q fun m' => wordSum p fun m => f m m' := by
  induction p generalizing f with
  | zero => simp only [wordSum_zero]
  | succ p ih => simp only [wordSum_succ, ih, wordSum_sum]

variable (D : TangleData k N)

/-- The value of a simple tangle `w` at the upper indices `t` and a function `f` of the lower
indices. -/
def layerValue (w : List (TangleGenerator × Bool)) (t : List (Fin N)) (f : List (Fin N) → k) : k :=
  wordSum (w.flatMap bottomSigns).length fun m => D.wordEntry w t m * f m

/-- The value of a product of simple tangles at the upper indices `t` and a function `f` of the
lower indices. -/
def stackValue : List (List (TangleGenerator × Bool)) → List (Fin N) → (List (Fin N) → k) → k
  | [], t, f => f t
  | w :: ws, t, f => layerValue D w t fun m => stackValue ws m f

theorem stackEntry_eq_stackValue (ws : List (List (TangleGenerator × Bool))) (t b : List (Fin N)) :
    D.stackEntry ws t b = stackValue D ws t fun m => if m = b then 1 else 0 := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    simp only [stackValue, ← ih]
    rfl

theorem stackValue_append (u v : List (List (TangleGenerator × Bool))) (t : List (Fin N))
    (f : List (Fin N) → k) :
    stackValue D (u ++ v) t f = stackValue D u t fun m => stackValue D v m f := by
  induction u generalizing t with
  | nil => rfl
  | cons w u ih => simp only [List.cons_append, stackValue, ih]

theorem layerValue_congr {w : List (TangleGenerator × Bool)} {t : List (Fin N)}
    {f g : List (Fin N) → k} (h : ∀ m, m.length = (w.flatMap bottomSigns).length → f m = g m) :
    layerValue D w t f = layerValue D w t g :=
  wordSum_congr fun m hm => by rw [h m hm]

theorem layerValue_nil (t : List (Fin N)) (f : List (Fin N) → k) :
    layerValue D [] t f = if t = [] then f [] else 0 := by
  simp [layerValue, wordSum_zero, TangleData.wordEntry]

theorem layerValue_cons (g : TangleGenerator × Bool) (w : List (TangleGenerator × Bool))
    (t : List (Fin N)) (f : List (Fin N) → k) :
    layerValue D (g :: w) t f = wordSum (bottomSigns g).length fun m =>
      D.generatorEntry g (t.take (topSigns g).length) m *
        layerValue D w (t.drop (topSigns g).length) fun m' => f (m ++ m') := by
  rw [layerValue, List.flatMap_cons, List.length_append, wordSum_add]
  refine wordSum_congr fun m hm => ?_
  rw [layerValue, ← wordSum_mul]
  refine wordSum_congr fun m' hm' => ?_
  rw [TangleData.wordEntry, ← hm, List.take_left', List.drop_left', mul_assoc] <;> rfl

theorem layerValue_append (u v : List (TangleGenerator × Bool)) (t : List (Fin N))
    (f : List (Fin N) → k) :
    layerValue D (u ++ v) t f = layerValue D u (t.take (u.flatMap topSigns).length) fun m =>
      layerValue D v (t.drop (u.flatMap topSigns).length) fun m' => f (m ++ m') := by
  induction u generalizing t f with
  | nil => simp [layerValue_nil]
  | cons g u ih =>
    simp only [List.cons_append, layerValue_cons, ih, List.flatMap_cons, List.length_append,
      List.take_take, List.drop_drop, List.append_assoc, List.drop_take, Nat.add_sub_cancel_left,
      inf_of_le_left (Nat.le_add_right _ _)]

theorem generatorEntry_of_length_ne {g : TangleGenerator × Bool} {t b : List (Fin N)}
    (h : t.length ≠ (topSigns g).length) : D.generatorEntry g t b = 0 := by
  unfold TangleData.generatorEntry
  split <;> first | rfl | exact (h rfl).elim

theorem layerValue_of_length_ne {w : List (TangleGenerator × Bool)} {t : List (Fin N)}
    (h : t.length ≠ (w.flatMap topSigns).length) (f : List (Fin N) → k) :
    layerValue D w t f = 0 := by
  have h0 (n : ℕ) : (wordSum n fun _ : List (Fin N) => (0 : k)) = 0 := by simp [wordSum]
  induction w generalizing t f with
  | nil => rw [layerValue_nil, if_neg (by simpa using h)]
  | cons g w ih =>
    rw [layerValue_cons]
    by_cases hg : (t.take (topSigns g).length).length = (topSigns g).length
    · have hw : (t.drop (topSigns g).length).length ≠ (w.flatMap topSigns).length := by
        rw [List.flatMap_cons, List.length_append] at h
        rw [List.length_take] at hg
        rw [List.length_drop]
        omega
      simp only [ih hw, mul_zero, h0]
    · simp only [generatorEntry_of_length_ne D hg, zero_mul, h0]

/-- The values of two products of simple tangles agree if they agree at upper indices of the right
length. -/
theorem stackValue_cons_congr {u u' : List (TangleGenerator × Bool)}
    {v v' : List (List (TangleGenerator × Bool))} {n : ℕ} (hu : (u.flatMap topSigns).length = n)
    (hu' : (u'.flatMap topSigns).length = n) (h : ∀ t : List (Fin N), t.length = n →
      ∀ f, stackValue D (u :: v) t f = stackValue D (u' :: v') t f) :
    stackValue D (u :: v) = stackValue D (u' :: v') := by
  funext t f
  by_cases ht : t.length = n
  · exact h t ht f
  · rw [stackValue, stackValue, layerValue_of_length_ne D (hu ▸ ht),
      layerValue_of_length_ne D (hu' ▸ ht)]

theorem layerValue_id_cons (r : Bool) (w : List (TangleGenerator × Bool)) (a : Fin N)
    (t : List (Fin N)) (f : List (Fin N) → k) :
    layerValue D ((id, r) :: w) (a :: t) f = layerValue D w t fun m => f (a :: m) := by
  rw [layerValue_cons]
  simp [bottomSigns, topSigns, wordSum_succ, wordSum_zero, TangleData.generatorEntry]

theorem layerValue_idWord (e : List ℤˣ) (t : List (Fin N)) (f : List (Fin N) → k) :
    layerValue D (idWord e) t f = if t.length = e.length then f t else 0 := by
  induction e generalizing t f with
  | nil =>
    rw [idWord, List.map_nil, layerValue_nil]
    by_cases h : t = [] <;> simp [h]
  | cons u e ih =>
    cases t with
    | nil =>
      rw [layerValue_of_length_ne]
      · simp
      · simp [idWord, topSigns]
    | cons a t =>
      rw [idWord, List.map_cons, ← idWord, layerValue_id_cons, ih]
      simp

theorem length_flatMap_topSigns_idWord (e : List ℤˣ) :
    ((idWord e).flatMap topSigns).length = e.length := by
  simp [idWord, List.flatMap_map, topSigns]

theorem length_flatMap_bottomSigns_idWord (e : List ℤˣ) :
    ((idWord e).flatMap bottomSigns).length = e.length := by
  simp [idWord, List.flatMap_map, bottomSigns]

/-- Vertical strands on both sides of a simple tangle keep their indices. -/
theorem layerValue_pad {a b : List ℤˣ} (s : List (TangleGenerator × Bool)) {x y : List (Fin N)}
    (hx : x.length = a.length) (hy : y.length = b.length) (t : List (Fin N))
    (f : List (Fin N) → k) :
    layerValue D (idWord a ++ s ++ idWord b) (x ++ t ++ y) f =
      layerValue D s t fun m => f (x ++ m ++ y) := by
  by_cases ht : t.length = (s.flatMap topSigns).length
  · have hxt : (x ++ t).length = ((idWord a ++ s).flatMap topSigns).length := by
      simp only [List.flatMap_append, List.length_append, length_flatMap_topSigns_idWord, hx, ht]
    have hx' : x.length = ((idWord a).flatMap topSigns).length := by
      rw [length_flatMap_topSigns_idWord, hx]
    rw [layerValue_append, List.take_left' hxt, List.drop_left' hxt, layerValue_append,
      List.take_left' hx', List.drop_left' hx', layerValue_idWord, if_pos hx]
    simp only [layerValue_idWord, if_pos hy]
  · rw [layerValue_of_length_ne D ht, layerValue_of_length_ne]
    simp only [List.flatMap_append, List.length_append, length_flatMap_topSigns_idWord, hx, hy]
    omega

/-- Vertical strands on both sides of a product of simple tangles keep their indices. -/
theorem stackValue_pad {a b : List ℤˣ} {ws : List (List (TangleGenerator × Bool))}
    {x y : List (Fin N)}
    (hx : x.length = a.length) (hy : y.length = b.length) (t : List (Fin N))
    (f : List (Fin N) → k) :
    stackValue D (ws.map fun s => idWord a ++ s ++ idWord b) (x ++ t ++ y) f =
      stackValue D ws t fun m => f (x ++ m ++ y) := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, stackValue, layerValue_pad D w hx hy, ih]

theorem layerValue_comm (u v : List (TangleGenerator × Bool)) (t t' : List (Fin N))
    (f : List (Fin N) → List (Fin N) → k) :
    (layerValue D u t fun m => layerValue D v t' fun m' => f m m') =
      layerValue D v t' fun m' => layerValue D u t fun m => f m m' := by
  simp only [layerValue, ← wordSum_mul, mul_left_comm (D.wordEntry u t _)]
  exact wordSum_comm _ _ _

/-- Two simple tangles side by side, one higher than the other, have the value of the simple tangle
that consists of both. -/
theorem stackValue_level (S₁ S₂ : List (TangleGenerator × Bool)) : stackValue D
    [S₁ ++ idWord (S₂.flatMap topSigns), idWord (S₁.flatMap bottomSigns) ++ S₂] =
      stackValue D [S₁ ++ S₂] := by
  funext t f
  simp only [stackValue]
  by_cases ht : t.length = ((S₁ ++ S₂).flatMap topSigns).length
  · have ht₂ : (t.drop (S₁.flatMap topSigns).length).length = (S₂.flatMap topSigns).length := by
      rw [List.flatMap_append, List.length_append] at ht
      rw [List.length_drop, ht, Nat.add_sub_cancel_left]
    rw [layerValue_append, layerValue_append]
    refine layerValue_congr D fun m hm => ?_
    rw [layerValue_idWord, if_pos ht₂, layerValue_append, length_flatMap_topSigns_idWord,
      List.take_left' hm, List.drop_left' hm, layerValue_idWord, if_pos hm]
  · rw [layerValue_of_length_ne D ht, layerValue_of_length_ne]
    simpa only [List.flatMap_append, List.length_append, length_flatMap_topSigns_idWord] using ht

theorem stackValue_level' (S₁ S₂ : List (TangleGenerator × Bool)) : stackValue D
    [idWord (S₁.flatMap topSigns) ++ S₂, S₁ ++ idWord (S₂.flatMap bottomSigns)] =
      stackValue D [S₁ ++ S₂] := by
  funext t f
  simp only [stackValue]
  by_cases ht : t.length = ((S₁ ++ S₂).flatMap topSigns).length
  · have ht₁ : (t.take (S₁.flatMap topSigns).length).length = (S₁.flatMap topSigns).length := by
      rw [List.flatMap_append, List.length_append] at ht
      rw [List.length_take, ht]
      exact min_eq_left (Nat.le_add_right _ _)
    rw [layerValue_append, length_flatMap_topSigns_idWord, layerValue_idWord, if_pos ht₁,
      layerValue_append D S₁ S₂, layerValue_comm]
    refine layerValue_congr D fun m hm => ?_
    simp only [layerValue_append, List.take_left' ht₁, List.drop_left' ht₁, layerValue_idWord,
      if_pos hm]
  · rw [layerValue_of_length_ne D ht, layerValue_of_length_ne]
    simpa only [List.flatMap_append, List.length_append, length_flatMap_topSigns_idWord] using ht

theorem ne_nil_of_orientedTuraevMove {w w' : List (List (TangleGenerator × Bool))}
    (h : OrientedTuraevMove w w') : w ≠ [] ∧ w' ≠ [] := by
  induction h with
  | pad a b u v h ih => simp [ih]
  | _ => simp

theorem diagramWrithe_append (u v : List (List (TangleGenerator × Bool))) :
    TangleData.diagramWrithe (u ++ v) =
      TangleData.diagramWrithe u + TangleData.diagramWrithe v := by
  simp [TangleData.diagramWrithe]

theorem diagramWrithe_pad (a b : List ℤˣ) (w : List (List (TangleGenerator × Bool))) :
    TangleData.diagramWrithe (w.map fun s => idWord a ++ s ++ idWord b) =
      TangleData.diagramWrithe w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [List.map_cons, ← List.singleton_append, diagramWrithe_append, ih, ← List.singleton_append,
      diagramWrithe_append]
    simp [TangleData.diagramWrithe, idWord, Function.comp_def]

/-- Further vertical strands on both sides do not disturb an equality of values. -/
theorem stackValue_pad_congr {w w' : List (List (TangleGenerator × Bool))} (hw : w ≠ [])
    (hw' : w' ≠ []) (h : stackValue D w = stackValue D w') (a b : List ℤˣ) :
    stackValue D (w.map fun s => idWord a ++ s ++ idWord b) =
      stackValue D (w'.map fun s => idWord a ++ s ++ idWord b) := by
  funext t f
  by_cases ht : a.length + b.length ≤ t.length
  · obtain ⟨x, m, y, rfl, hx, hy⟩ : ∃ x m y, t = x ++ m ++ y ∧ x.length = a.length ∧
        y.length = b.length :=
      ⟨t.take a.length, (t.drop a.length).take (t.length - a.length - b.length),
        (t.drop a.length).drop (t.length - a.length - b.length), by simp,
        by rw [List.length_take]; omega, by rw [List.length_drop, List.length_drop]; omega⟩
    rw [stackValue_pad D hx hy, stackValue_pad D hx hy, h]
  · have h0 {v : List (List (TangleGenerator × Bool))} (hv : v ≠ []) :
        stackValue D (v.map fun s => idWord a ++ s ++ idWord b) t f = 0 := by
      obtain ⟨s, v, rfl⟩ := List.exists_cons_of_ne_nil hv
      rw [List.map_cons, stackValue, layerValue_of_length_ne]
      simp only [List.flatMap_append, List.length_append, length_flatMap_topSigns_idWord]
      omega
    rw [h0 hw, h0 hw']

end ComplementaryLemmas.ReshetikhinTuraev
