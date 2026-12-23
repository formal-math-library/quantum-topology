import Canon.RingTheory.ZPlusRing.Examples.Widening.CheckBasedRingIso

noncomputable section

namespace GroupRingExt

/-- For every finite group `G` and `n ∈ ℕ`, the based ring `FusionRing.groupExt G n` meets the
hypotheses of `GroupRingExt.exists_ringEquiv_of_basedRing` (unit `b_1 = 1`, group law on the
`b_g`, coefficient `n` of `X` in `X²`), so that statement applies to it.
See more: egno-tensor-categories, §9.18.3, unnumbered.
Catalogue: qt-def-near-group-category. -/
theorem exists_ringEquiv_of_basedRing_groupExt (G : Type*) [Group G] [Fintype G] (n : ℕ) :
    ∃ f : GroupRingExt G n ≃+* GroupRingExt G n,
      ∀ o, f (GroupRingExt.basis G n o) = (FusionRing.groupExt G n).basis o := by
  classical
  have hb (o : Option G) : GroupRingExt.basis G n o = o.elim (.mk 0 1) fun g => .mk (.single g 1) 0 :=
    (GroupRingExt.basis G n).repr.injective <| by
      ext o'; cases o <;> cases o' <;> simp [Finsupp.single_apply]
  refine exists_ringEquiv_of_basedRing (FusionRing.groupExt G n).toBasedRing G n (Equiv.refl _)
    ?_ ?_ ?_
  · show GroupRingExt.basis G n (some 1) = 1
    rw [hb]
    ext1 <;> simp [MonoidAlgebra.one_def]
  · intro g h
    show GroupRingExt.basis G n (some g) * GroupRingExt.basis G n (some h) =
      GroupRingExt.basis G n (some (g * h))
    rw [hb, hb, hb]
    ext1 <;> simp
  · show (GroupRingExt.basis G n).repr
      (GroupRingExt.basis G n none * GroupRingExt.basis G n none) none = n
    rw [GroupRingExt.basis_repr, hb]
    simp

end GroupRingExt
