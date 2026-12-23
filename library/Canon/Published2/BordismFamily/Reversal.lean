import Canon.Lemmas.Links2.BordismFamily.ReverseCoordinate

/-!
# Time reversal of families of embedded bordisms

A bordism embedded in `ℝ^r × ℝ^d` runs in `d` directions of time, and intervals in each direction
say where it may be cut.  Reversing the arrow of time in one direction exchanges the two ends of
the bordism there: the part that comes in becomes the part that goes out.

## Main definitions

* `Published2.BordismFamily.reverse i σ`: the family `σ` of embedded bordisms with time reversed in
  the `i`-th direction.
-/

open HigherBord

namespace Published2.BordismFamily

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The family `σ` of bordisms embedded in `ℝ^r × ℝ^d` with the arrow of **time reversed** in the
`i`-th of the `d` directions.  The bordisms are reflected in their `i`-th time, and so are the
intervals in the `i`-th direction where they may be cut.  What comes in at one end in this direction
goes out there after the reversal.

See more: freed-cobordism-hypothesis p.12
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: time is reversed at 0, by the map t ↦ -t of the i-th time; the other times, the position in ℝ^r and the parameter of the family stay. -/
def reverse (i : Fin d) (σ : PBordSimplex r n d k l) : PBordSimplex r n d k l where
  I := Function.update σ.I i (reverseIntervals (σ.I i))
  M := {x | (x.1, Function.update x.2.1 i (-x.2.1 i), x.2.2) ∈ σ.M}
  subset_box x hx := (mem_boxFamily_reverse i σ.I x.2).2 (σ.subset_box _ hx)
  isBounded := σ.isBounded.subset fun _ ⟨_, hx, h⟩ => ⟨_, hx, h⟩
  isClosed x hx hbox :=
    σ.isClosed _ ((continuous_reverseCoordinate i).closure_preimage_subset σ.M hx)
      ((mem_boxFamily_reverse i σ.I x.2).1 hbox)
  proper K hK hKc := by
    let g : (Fin d → ℝ) × ExtSimplex l → (Fin d → ℝ) × ExtSimplex l :=
      fun q => (Function.update q.1 i (-q.1 i), q.2)
    have hg : Continuous g := by fun_prop
    have hgg (q) : g (g q) = q := by simp [g]
    convert (σ.proper (g '' K) ?_ (hKc.image hg)).image (continuous_reverseCoordinate i)
      using 1
    · ext x
      constructor
      · rintro ⟨hx, hxK⟩
        exact ⟨reverseCoordinate i x, ⟨hx, x.2, hxK, rfl⟩, by simp⟩
      · rintro ⟨y, ⟨hy, q, hq, hqy⟩, rfl⟩
        have hyq : (reverseCoordinate i y).2 = q := by rw [← hgg q, hqy]; rfl
        refine ⟨?_, Set.mem_preimage.2 (hyq ▸ hq)⟩
        change reverseCoordinate i (reverseCoordinate i y) ∈ σ.M
        simpa using hy
    · rintro _ ⟨q, hq, rfl⟩
      exact (mem_boxFamily_reverse i σ.I q).1 (hK hq)
  submersion x hx := isSubmersiveOnAt_simplexProj_reverse i (σ.submersion _ hx)
  cut_submersive j a x hx h₁ h₂ := by
    by_cases h : j = i
    · subst h
      simp only [Function.update_self, reverseIntervals] at h₁ h₂
      refine isSubmersiveOnAt_cutProj_reverse j j (σ.cut_submersive j a.rev _ hx ?_ ?_) <;>
        simp only [reverseCoordinate, Function.update_self] <;> linarith
    · simp only [Function.update_of_ne h] at h₁ h₂
      refine isSubmersiveOnAt_cutProj_reverse i j (σ.cut_submersive j a _ hx ?_ ?_) <;>
        simpa only [reverseCoordinate, Function.update_of_ne h]

end Published2.BordismFamily
