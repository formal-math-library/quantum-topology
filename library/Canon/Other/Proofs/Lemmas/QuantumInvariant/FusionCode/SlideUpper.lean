import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SlideAbsorb

/-!
# The value of a code does not see a slide of an upper circle in normal form

The colour of the circle slid over is summed with its dimension, so it absorbs the slid circle
along the copy. A slid circle without further crossings leaves a loop, which is the second factor
of the weight of a circle without crossings.

## Main results

* `Canon.CrossingCode.SlideUpperData.categoryValue_eq`: the slide keeps the value.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {ι : Type t} [Fintype ι] [DecidableEq ι] {J : ι → C} {g g' n n₁ : ℕ}
  {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁}

/-- A slide of an upper circle in normal form keeps the value. -/
theorem SlideUpperData.categoryValue_eq (hJ : IsCompleteSimpleFamily k J)
    (d : SlideUpperData c c₁) (h : c.IsSimple) (hc : c.IsPlanar) (h₁ : c₁.IsPlanar)
    (hl : c.upper d.over ≠ []) : c₁.categoryValue k J = c.categoryValue k J := by
  classical
  have hs := d.isSimple h
  rw [h.categoryValue_eq k J, hs.categoryValue_eq k J]
  let e := Equiv.funSplitAt d.over ι
  have he : ∀ (a b : ι) (R : {i // i ≠ d.over} → ι),
      e.symm (a, R) = Function.update (e.symm (b, R)) d.over a := by
    intro a b R
    funext i
    rcases eq_or_ne i d.over with rfl | hi
    · simp [e]
    · simp [e, hi]
  -- the factors of the other circles
  let f : (Fin g → ι) → Fin g → k := fun col i =>
    qdim k (J (col i)) * if c₁.upper i = [] then qdim k (J (col i)) else 1
  have hne : c₁.upper d.over ≠ [] ∧ c₁.upper d.slid ≠ [] := by
    simp [d.upper_of_ne _ d.slid_ne_over.symm, d.upper_slid, hl]
  have hslid : d.slid ∈ (Finset.univ : Finset (Fin g)).erase d.over :=
    Finset.mem_erase.2 ⟨d.slid_ne_over, Finset.mem_univ _⟩
  have hrest : ∀ (col : Fin g → ι) (a : ι),
      ∏ i ∈ (Finset.univ : Finset (Fin g)).erase d.over, f (Function.update col d.over a) i =
        ∏ i ∈ (Finset.univ : Finset (Fin g)).erase d.over, f col i := fun col a =>
    Finset.prod_congr rfl fun i hi => by simp [f, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hw₁ : ∀ (col : Fin g → ι) (a : ι),
      c₁.colourWeight k J (Function.update col d.over a) =
        qdim k (J a) * ∏ i ∈ (Finset.univ : Finset (Fin g)).erase d.over, f col i := by
    intro col a
    rw [colourWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d.over), ← hrest col a]
    simp [f, hne.1]
  have hw : ∀ (col : Fin g → ι) (a : ι),
      c.colourWeight k J (Function.update col d.over a) = qdim k (J a) *
        ((if c.upper d.slid = [] then qdim k (J (col d.slid)) else 1) *
          ∏ i ∈ (Finset.univ : Finset (Fin g)).erase d.over, f col i) := by
    intro col a
    rw [colourWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d.over)]
    simp only [Function.update_self, hl, if_false, mul_one]
    refine congrArg _ ?_
    rw [← Finset.mul_prod_erase _ _ hslid, ← Finset.mul_prod_erase _ (f col) hslid,
      Finset.prod_congr (g := f col) rfl fun i hi => ?_]
    · simp only [f, hne.2, if_false, mul_one, Function.update_of_ne d.slid_ne_over]
      ring
    · obtain ⟨hi', hio⟩ := Finset.mem_erase.1 hi
      have hio := Finset.ne_of_mem_erase hio
      simp [f, d.upper_of_ne i hi', Function.update_of_ne hio]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.sum_comm (γ := ι)]
  refine Finset.sum_congr rfl fun R _ => ?_
  let col := e.symm (R ⟨d.slid, d.slid_ne_over⟩, R)
  have key : ∀ G : (Fin g → ι) → k,
      ∑ a, G (e.symm (a, R)) = ∑ a, G (Function.update col d.over a) := fun G =>
    Finset.sum_congr rfl fun a _ => congrArg G (he a _ R)
  refine (key fun x => c₁.colourWeight k J x *
    c₁.colouredTerm k (hs.segmentColour_nextUpper J x)).trans (Eq.trans ?_ (key fun x =>
      c.colourWeight k J x * c.colouredTerm k (h.segmentColour_nextUpper J x)).symm)
  calc
    _ = (∏ i ∈ (Finset.univ : Finset (Fin g)).erase d.over, f col i) *
        ∑ a, qdim k (J a) * c₁.colouredTerm k
          (hs.segmentColour_nextUpper J (Function.update col d.over a)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hw₁]; ring
    _ = _ := by
      rw [d.sum_qdim_mul_colouredTerm J h hl col k hJ hc h₁, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hw]; ring

end Canon.CrossingCode
