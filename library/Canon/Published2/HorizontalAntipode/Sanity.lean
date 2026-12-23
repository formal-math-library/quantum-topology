import Canon.Published2.HorizontalAntipode
import Canon.ChordDiagram.Horizontal.Sanity
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoComul
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tests for the antipode of the algebra of horizontal chord diagrams
-/

namespace Published2.HorizontalAntipodeSanity

open HorizontalAntipode ChordDiagram HorizontalAlgebra DrinfeldKohnoLieAlgebra

open scoped TensorProduct

variable (k : Type*) [CommRing k] (n : ℕ)

/-! ### Values -/

/-- The antipode takes a diagram with one chord to its negative. -/
theorem antipode_chord (i j : Fin n) (h : i ≠ j) :
    antipode k n (chord k i j h) = -chord k i j h := by
  simp [antipode, chord]

/-- The antipode fixes the diagram without chords. -/
theorem antipode_one : antipode k n 1 = 1 := by
  simp [antipode]

/-- The antipode reverses the order of the factors of a product. -/
theorem antipode_mul (x y : HorizontalAlgebra k n) :
    antipode k n (x * y) = antipode k n y * antipode k n x := by
  simp [antipode]

/-- A diagram goes to the diagram with its chords in the opposite order, with one sign `-1` for each
chord. -/
theorem antipode_ofWord (w : List (Chord n)) :
    antipode k n (ofWord k w) = (-1) ^ w.length * ofWord k w.reverse := by
  induction w with
  | nil => simp [antipode_one, ofWord_nil]
  | cons c w ih =>
    have hc : antipode k n (ι k c) = -ι k c := by simp [antipode]
    rw [ofWord_cons, antipode_mul, ih, hc, List.reverse_cons, ofWord_append, ofWord_singleton,
      List.length_cons, pow_succ]
    simp [mul_assoc]

/-- On three strands two chords change their order, which makes a difference. -/
theorem antipode_chord_mul_chord [Nontrivial k] :
    antipode k 3 (chord k 0 1 (by decide) * chord k 1 2 (by decide)) =
        chord k 1 2 (by decide) * chord k 0 1 (by decide) ∧
      antipode k 3 (chord k 0 1 (by decide) * chord k 1 2 (by decide)) ≠
        chord k 0 1 (by decide) * chord k 1 2 (by decide) := by
  have h : antipode k 3 (chord k 0 1 (by decide) * chord k 1 2 (by decide)) =
      chord k 1 2 (by decide) * chord k 0 1 (by decide) := by
    rw [antipode_mul, antipode_chord, antipode_chord, neg_mul_neg]
  exact ⟨h, fun h' => HorizontalAlgebra.Sanity.chord_mul_chord_ne k (h'.symm.trans h)⟩

/-! ### The Hopf algebra -/

/-- The counit of the Hopf algebra, which takes every diagram with a chord to zero. -/
noncomputable def counit : HorizontalAlgebra k n →ₐ[k] k :=
  liftCommute (fun _ => 0) fun _ _ => Commute.zero_left _

/-- The antipode is the antipode of the Hopf algebra in which the diagrams with one chord are
primitive: `∑ S x₁ x₂ = ε x = ∑ x₁ S x₂` for the comultiplication `∑ x₁ ⊗ x₂` of `x`. -/
theorem mul_antipode_comul (x : HorizontalAlgebra k n) :
    LinearMap.mul' k _ ((antipode k n).rTensor _ (chordsComul k n x)) =
        algebraMap k _ (counit k n x) ∧
      LinearMap.mul' k _ ((antipode k n).lTensor _ (chordsComul k n x)) =
        algebraMap k _ (counit k n x) := by
  have h1 : ∀ (c : Chord n) (t : HorizontalAlgebra k n ⊗[k] HorizontalAlgebra k n),
      LinearMap.mul' k _ ((antipode k n).rTensor _ ((ι k c ⊗ₜ 1 + 1 ⊗ₜ ι k c) * t)) = 0 := by
    intro c t
    induction t with
    | zero => simp
    | tmul a b =>
      have hc : antipode k n (ι k c) = -ι k c := by simp [antipode]
      simp [add_mul, antipode_mul, hc, mul_assoc]
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, add_zero]
  have h2 : ∀ (c : Chord n) (t : HorizontalAlgebra k n ⊗[k] HorizontalAlgebra k n),
      LinearMap.mul' k _ ((antipode k n).lTensor _ (t * (ι k c ⊗ₜ 1 + 1 ⊗ₜ ι k c))) = 0 := by
    intro c t
    induction t with
    | zero => simp
    | tmul a b =>
      have hc : antipode k n (ι k c) = -ι k c := by simp [antipode]
      simp [mul_add, antipode_mul, hc, mul_assoc]
    | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_zero]
  have hΔ : ∀ c : Chord n, chordsComul k n (ι k c) = ι k c ⊗ₜ 1 + 1 ⊗ₜ ι k c := fun c => by
    obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    exact chordsComul_chord i j h
  have hx : x ∈ Submodule.span k (Set.range (ofWord k (n := n))) := by
    rw [HorizontalAlgebra.Sanity.span_range_ofWord]
    trivial
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx =>
    have e : algebraMap k (HorizontalAlgebra k n) (counit k n (r • x)) =
        r • algebraMap k _ (counit k n x) := by
      rw [map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def]
    rw [e, ← hx.1, map_smul, map_smul, map_smul, map_smul, map_smul, hx.1, hx.2]
    exact ⟨rfl, rfl⟩
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    constructor
    · cases w with
      | nil => simp [ofWord_nil, Algebra.TensorProduct.one_def, antipode_one]
      | cons c w => simp [ofWord_cons, hΔ, h1, counit]
    · induction w using List.reverseRecOn with
      | nil => simp [ofWord_nil, Algebra.TensorProduct.one_def, antipode_one]
      | append_singleton w c _ => simp [ofWord_append, hΔ, h2, counit]

/-! ### Series -/

/-- The antipode acts on the term of every degree. -/
theorem component_antipodeSeries (x : GradedCompletion (gradedPart k n)) (d : ℕ) :
    GradedCompletion.component _ d (antipodeSeries k n x) =
      antipode k n (GradedCompletion.component _ d x) :=
  GradedCompletion.component_mapL _ _ d x

/-- The antipode reverses the order of the factors of a product of series. -/
theorem antipodeSeries_mul (x y : GradedCompletion (gradedPart k n)) :
    antipodeSeries k n (x * y) = antipodeSeries k n y * antipodeSeries k n x := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_antipodeSeries, GradedCompletion.component_mul, GradedCompletion.component_mul,
    map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => by
    rw [antipode_mul, component_antipodeSeries, component_antipodeSeries, Prod.fst_swap,
      Prod.snd_swap]

end Published2.HorizontalAntipodeSanity
