/-
Tests of proper links and of the linking number of a part of a link with the rest.
-/
import Canon.Published3.Diagram.ProperLink
import Canon.Published3.Diagram.TorusLinkDiagram
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Linking.Sanity

/-!
# Tests of proper link diagrams

* The linking number of a sublink with the rest is the sum of the linking numbers of components, and
  half the sum of the signs of all crossings between the two parts; it is symmetric.
* A link is proper exactly if every sublink has an even linking number with the rest of the link.
* Properness does not depend on the orientation, and it can be read off the link in space.
* Knots, the Whitehead link and the torus link `T(3, 3)` are proper; the Hopf link is not.
-/

namespace Published3.ProperLinkSanity

open Diagram Diagram.Example Diagram.PD Diagram.PD.LinkingSanity

open scoped Manifold

variable (D : PD) (o : D.Orientation)

/-! ### The linking number of a sublink with the rest -/

/-- The sum of the signs of the crossings at which a component in `S` passes over a component in
`T`. -/
theorem sum_sum_linking (S T : Finset D.Component) :
    ∑ a ∈ S, ∑ b ∈ T, D.linking o a b =
      ∑ c with D.overComponent c ∈ S ∧ D.underComponent c ∈ T, D.sign o c := by
  simp only [linking_eq_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : D.overComponent c ∈ S <;> by_cases h' : D.underComponent c ∈ T <;>
    simp [ite_and, h, h']

/-- Property: the linking number of two parts of a link is the sum of the linking numbers of their
components. -/
theorem sublinkLinking_eq (S : Finset D.Component) :
    sublinkLinking D o S = ∑ a ∈ S, ∑ b ∈ Sᶜ, D.linking o a b := by
  simp only [sum_sum_linking, Finset.mem_compl]
  rfl

/-- Property: the linking number is symmetric. -/
theorem sublinkLinking_compl (S : Finset D.Component) :
    sublinkLinking D o Sᶜ = sublinkLinking D o S := by
  rw [sublinkLinking_eq, sublinkLinking_eq, compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => linking_symm D o b a

/-- Property: twice the linking number is the sum of the signs of all crossings between the two
parts of the link. -/
theorem two_mul_sublinkLinking (S : Finset D.Component) : 2 * sublinkLinking D o S =
    ∑ c with ¬(D.overComponent c ∈ S ↔ D.underComponent c ∈ S), D.sign o c := by
  rw [two_mul]
  nth_rw 2 [← sublinkLinking_compl]
  simp only [sublinkLinking, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mem_compl]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : D.overComponent c ∈ S <;> by_cases h' : D.underComponent c ∈ S <;>
    simp [h, h']

/-- Value: the two components of the positive Hopf link have the linking number `1`. -/
theorem sublinkLinking_hopf :
    sublinkLinking hopf hopfOrientation {hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))} = 1 := by
  decide

/-! ### Proper links -/

/-- In a symmetric matrix the entries outside the diagonal have an even sum. -/
theorem even_sum_sum {ι : Type*} [DecidableEq ι] (f : ι → ι → ℤ) (hf : ∀ a b, f a b = f b a)
    (S : Finset ι) : Even (∑ a ∈ S, ∑ b ∈ S with b ≠ a, f a b) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have h1 : ∑ b ∈ insert x S with b ≠ x, f x b = ∑ b ∈ S, f x b := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun hb => hx (hb ▸ h)⟩⟩
    have h2 : ∀ a ∈ S, ∑ b ∈ insert x S with b ≠ a, f a b =
        f x a + ∑ b ∈ S with b ≠ a, f a b := by
      intro a ha
      have hxa : x ≠ a := fun h => hx (h ▸ ha)
      rw [Finset.filter_insert, if_pos hxa, Finset.sum_insert (by simp [hx]), hf a x]
    rw [Finset.sum_insert hx, h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← add_assoc]
    exact (Even.add_self _).add ih

/-- Property: a link is proper exactly if every sublink has an even linking number with the rest. -/
theorem isProperLink_iff_forall_sublink :
    IsProperLink D o ↔ ∀ S : Finset D.Component, Even (sublinkLinking D o S) := by
  simp only [sublinkLinking_eq]
  constructor
  · intro h S
    have h1 : ∑ a ∈ S, ∑ b with b ≠ a, D.linking o a b =
        ∑ a ∈ S, ∑ b ∈ Sᶜ, D.linking o a b + ∑ a ∈ S, ∑ b ∈ S with b ≠ a, D.linking o a b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ S), add_comm]
      congr 1 <;> refine Finset.sum_congr ?_ fun _ _ => rfl
      · ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        exact ⟨fun hb => hb.2, fun hb => ⟨fun hab => hb (hab ▸ ha), hb⟩⟩
      · ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
    have h2 : Even (∑ a ∈ S, ∑ b with b ≠ a, D.linking o a b) :=
      Finset.even_sum _ fun a _ => h a
    rw [h1, Int.even_add] at h2
    exact h2.2 (even_sum_sum _ (linking_symm D o) S)
  · intro h a
    have := h {a}
    rw [Finset.sum_singleton] at this
    convert this using 2
    ext b
    simp

/-- Property: properness does not depend on the orientation of the components. -/
theorem isProperLink_iff_of_orientation (o' : D.Orientation) :
    IsProperLink D o ↔ IsProperLink D o' := by
  have key : ∀ a b, Even (D.linking o a b - D.linking o' a b) := by
    intro a b
    unfold linking
    rw [← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun c _ => ?_
    rcases BasicTest.sign_eq_or D o c with h | h <;>
      rcases BasicTest.sign_eq_or D o' c with h' | h' <;> rw [h, h'] <;> decide
  refine forall_congr' fun a => ?_
  have := Finset.even_sum (s := Finset.univ.filter (· ≠ a)) _ fun b _ => key a b
  rw [Finset.sum_sub_distrib, Int.even_sub] at this
  exact this

/-- Property: a diagram of a link in the 3-sphere is proper exactly if every component of the link
has an even sum of linking numbers with the other components. -/
theorem isProperLink_iff_sphereLinkingNumber {k : ℕ} {D : PD} {o : D.Orientation}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : D.IsDiagramOfSphere o L) :
    IsProperLink D o ↔ ∀ i, Even (∑ j with j ≠ i, L.sphereLinkingNumber i j) := by
  obtain ⟨e, he⟩ := exists_equiv_linking_eq_sphereLinkingNumber h
  have key : ∀ a, ∑ b with b ≠ a, D.linking o a b =
      ∑ j with j ≠ e a, L.sphereLinkingNumber (e a) j := by
    intro a
    refine Finset.sum_bij (fun b _ => e b) (fun b hb => ?_) (fun _ _ _ _ hb => e.injective hb)
      (fun j hj => ⟨e.symm j, ?_, e.apply_symm_apply j⟩) fun b hb => he a b ?_
    · simpa using hb
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact fun hc => hj (by rw [← hc, e.apply_symm_apply])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hb.symm
  constructor
  · intro hp i
    have := hp (e.symm i)
    rwa [key, e.apply_symm_apply] at this
  · intro hp a
    rw [key]
    exact hp (e a)

/-- Example: every diagram with one component is proper. -/
theorem isProperLink_of_knot (h : Fintype.card D.Component = 1) : IsProperLink D o := by
  intro a
  rw [Finset.sum_eq_zero]
  · exact Even.zero
  · intro b hb
    exact absurd (Fintype.card_le_one_iff.1 h.le b a) (Finset.mem_filter.1 hb).2

/-- Counterexample: the Hopf link is not proper. -/
theorem not_isProperLink_hopf : ¬ IsProperLink hopf hopfOrientation := by
  unfold IsProperLink
  decide

/-- Example: the Whitehead link is proper. -/
theorem isProperLink_whitehead : IsProperLink whitehead whiteheadOrientation := by
  unfold IsProperLink
  decide

/-- Example: the torus link `T(3, 3)` is proper, although any two of its three components have the
odd linking number `1`. -/
theorem isProperLink_torusLinkDiagram :
    IsProperLink (torusLinkDiagram 3 3).1 (torusLinkDiagram 3 3).2 := by
  unfold IsProperLink
  decide

end Published3.ProperLinkSanity
