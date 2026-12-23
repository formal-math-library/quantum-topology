import Canon.Published2.LegLabels.Substitution
import Canon.Lemmas.Links2.LegLabels.Reparametrize

/-!
# Tests for setting colours to zero, splitting and scaling colours

The three maps are computed on all diagrams and on struts. Splitting a colour in `n` and merging
the parts again multiplies a diagram with `j` legs by `n ^ j`.
-/

noncomputable section

namespace Published2.LegLabels.SubstitutionSanity

open Jacobi FiniteTypeFoundations FiniteTypeFoundations.DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

/-! ### Setting colours to zero -/

/-- A diagram with a leg of a colour in `X` goes to zero. -/
theorem setZero_of_mem (X : Set C) {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) (l : L) (hl : col l ∈ X) : setZero X (of k G col) = 0 := by
  classical
  rw [setZero, reparametrize_of]
  refine Finset.sum_eq_zero fun f hf => absurd (Fintype.mem_piFinset.mp hf l) ?_
  rw [if_pos hl]
  simp

/-- A diagram without a leg of a colour in `X` stays. -/
theorem setZero_of_notMem (X : Set C) {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) (h : ∀ l, col l ∉ X) : setZero X (of k G col) = of k G col := by
  classical
  have h1 : ∀ l, (if col l ∈ X then (0 : C →₀ k) else Finsupp.single (col l) 1) =
      Finsupp.single (col l) 1 := fun l => if_neg (h l)
  rw [setZero, reparametrize_of_eq_sum_piFinset _ G col (fun l => {col l})
    (fun l => (h1 l).symm ▸ Finsupp.support_single_subset), Fintype.piFinset_singleton,
    Finset.sum_singleton]
  simp [h1]

/-- Setting the first of two colours to zero kills the strut between them and keeps the strut with
both ends of the second colour, which is not zero. -/
theorem setZero_struts :
    setZero {0} (strut ℚ (0 : Fin 2) 1) = 0 ∧
      setZero {0} (strut ℚ (1 : Fin 2) 1) = strut ℚ 1 1 ∧ strut ℚ (1 : Fin 2) 1 ≠ 0 := by
  refine ⟨setZero_of_mem (L := Fin 2) (V := Empty) {0} SmallDiagram.strut.graph ![0, 1] 0 rfl,
    setZero_of_notMem (L := Fin 2) (V := Empty) {0} SmallDiagram.strut.graph ![1, 1] ?_, ?_⟩
  · intro l; fin_cases l <;> simp
  · intro h
    have h' := congrArg (crossEval ℚ fun _ a => if a = 0 then (1 : ℚ) else 0) h
    simp [crossEval_strut] at h'

/-- Setting all colours to zero keeps the diagrams without legs. -/
theorem setZero_theta :
    setZero Set.univ (of k Diagram.theta (Empty.elim : Empty → C)) = of k Diagram.theta Empty.elim :=
  setZero_of_notMem _ _ _ fun l => l.elim

/-! ### Splitting colours -/

/-- The value on a diagram is the sum over the colourings of the legs that lie over the given
one. -/
theorem splitColours_of (f : C → C') (hf : ∀ c', (f ⁻¹' {c'}).Finite) {V L : Type} [Fintype V]
    [Fintype L] (G : Diagram V L) (col : L → C') (s : Finset (L → C))
    (hs : ∀ g, g ∈ s ↔ f ∘ g = col) : splitColours f hf (of k G col) = ∑ g ∈ s, of k G g := by
  classical
  have h1 : ∀ c' c, (∑ b ∈ (hf c').toFinset, Finsupp.single b (1 : k)) c =
      if f c = c' then 1 else 0 := fun c' c => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h2 : ∀ g : L → C, g ∈ Fintype.piFinset (fun l => (hf (col l)).toFinset) ↔ f ∘ g = col :=
    fun g => by simp [funext_iff]
  rw [splitColours, reparametrize_of_eq_sum_piFinset _ G col (fun l => (hf (col l)).toFinset)
    fun l c hc => ?_]
  · refine Finset.sum_congr (Finset.ext fun g => (h2 g).trans (hs g).symm) fun g hg => ?_
    have hg' : ∀ l, f (g l) = col l := congrFun ((hs g).mp hg)
    simp [h1, hg']
  · rw [Finsupp.mem_support_iff, h1] at hc
    simpa using (ite_ne_right_iff.mp hc).1

/-- A strut with both ends of colour `x` goes to `αα + 2 αβ + ββ` when `x` is split in `α` and
`β`. -/
theorem splitColours_strut (hf : ∀ c', ((fun _ : Fin 2 => ()) ⁻¹' {c'}).Finite) :
    splitColours (fun _ : Fin 2 => ()) hf (strut ℚ () ()) =
      strut ℚ 0 0 + (2 : ℚ) • strut ℚ 0 1 + strut ℚ 1 1 := by
  have h : ∀ c : Fin 2, (∑ b ∈ (hf ()).toFinset, Finsupp.single b (1 : ℚ)) c = 1 := fun c => by
    rw [show (hf ()).toFinset = Finset.univ by ext; simp, Finsupp.finsetSum_apply,
      Finset.sum_eq_single c (fun b _ hb => Finsupp.single_eq_of_ne hb.symm) (by simp),
      Finsupp.single_eq_same]
  rw [splitColours, reparametrize_strut_eq_sum]
  simp only [h, Fin.sum_univ_two, strut_swap (1 : Fin 2) 0]
  module

/-- Splitting one colour in `n` and merging the parts again multiplies a diagram with `j` legs by
`n ^ j`. -/
theorem recolour_splitColours (n : ℕ) (hf : ∀ c', ((fun _ : Fin n => ()) ⁻¹' {c'}).Finite)
    (x : DiagramSpace k Unit) :
    recolour k (fun _ : Fin n => ()) (splitColours (fun _ : Fin n => ()) hf x) =
      scaleLegs (fun _ => (n : k)) x := by
  have h : (hf ()).toFinset = Finset.univ := by ext; simp
  rw [← reparametrize_single k, splitColours, reparametrize_reparametrize, scaleLegs]
  congr 2
  funext c
  rw [h, Finsupp.sum_fintype _ _ fun a => by simp]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-! ### Scaling colours -/

/-- A diagram is multiplied by the product of the scalars of its legs. -/
theorem scaleLegs_of (a : C → k) {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) : scaleLegs a (of k G col) = (∏ l, a (col l)) • of k G col := by
  classical
  rw [scaleLegs, reparametrize_of_eq_sum_piFinset _ G col (fun l => {col l})
    fun l => Finsupp.support_single_subset, Fintype.piFinset_singleton, Finset.sum_singleton]
  simp

/-- Doubling the variable multiplies a strut, which has two legs, by four. -/
theorem scaleLegs_strut :
    scaleLegs (fun _ : Unit => (2 : ℚ)) (strut ℚ () ()) = (4 : ℚ) • strut ℚ () () := by
  refine (scaleLegs_of (V := Empty) (L := Fin 2) (fun _ : Unit => (2 : ℚ))
    SmallDiagram.strut.graph ![(), ()]).trans ?_
  rw [Fin.prod_univ_two]
  exact congrArg (· • strut ℚ () ()) (by norm_num)

end Published2.LegLabels.SubstitutionSanity

end
