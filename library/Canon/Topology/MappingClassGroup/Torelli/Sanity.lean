import Canon.Topology.MappingClassGroup.Torelli

open CategoryTheory AlgebraicTopology Set Topology

universe u

noncomputable section Tests

/-- The Dehn twist of the model annulus moves `(0, ¼)` to `(¼, ¼)`: a positive twist, rotating
the circle at height `t ∈ [0, 1]` by the fraction `t` of a full turn. -/
theorem Homeomorph.dehnTwist_id_apply_quarter :
    Homeomorph.dehnTwist (S := UnitAddCircle × ℝ) IsOpenEmbedding.id
      ((0 : UnitAddCircle), (1 / 4 : ℝ)) = (((1 / 4 : ℝ) : UnitAddCircle), (1 / 4 : ℝ)) := by
  show Function.extend id (id ∘ Homeomorph.annulusTwist) id ((0 : UnitAddCircle), (1 / 4 : ℝ)) = _
  refine (Function.injective_id.extend_apply _ _ _).trans ?_
  show ((0 : UnitAddCircle) + ((max 0 (min (1 / 4 : ℝ) 1) : ℝ) : UnitAddCircle), (1 / 4 : ℝ)) = _
  rw [min_eq_left (by norm_num), max_eq_right (by norm_num), zero_add]

/-- A Dehn twist is the identity off its annulus `ψ(S¹ × [0, 1])`. -/
theorem Homeomorph.dehnTwist_apply_of_notMem {S : Type u} [TopologicalSpace S] [T2Space S]
    {ψ : UnitAddCircle × ℝ → S} (hψ : IsOpenEmbedding ψ) {x : S}
    (hx : x ∉ ψ '' (univ ×ˢ Icc (0 : ℝ) 1)) : Homeomorph.dehnTwist hψ x = x := by
  show Function.extend ψ (ψ ∘ Homeomorph.annulusTwist) id x = x
  by_cases h : ∃ p, ψ p = x
  · obtain ⟨⟨θ, t⟩, rfl⟩ := h
    have ht : t ∉ Icc (0 : ℝ) 1 := fun ht => hx ⟨(θ, t), ⟨mem_univ _, ht⟩, rfl⟩
    simp only [mem_Icc, not_and_or, not_le] at ht
    have h0 : ((max 0 (min t 1) : ℝ) : UnitAddCircle) = 0 := by
      rcases ht with ht | ht
      · rw [max_eq_left ((min_le_left _ _).trans ht.le), QuotientAddGroup.mk_zero]
      · rw [min_eq_right ht.le, max_eq_right zero_le_one, AddCircle.coe_period]
    rw [hψ.injective.extend_apply]
    show ψ (Homeomorph.annulusTwist (θ, t)) = ψ (θ, t)
    congr 1
    change (_, t) = (θ, t)
    rw [h0]
    simp
  · exact Function.extend_apply' _ _ _ h

/-- The action of a homeomorphism `f` on `H_n(S; ℤ)` is the map which Mathlib's singular homology
functor assigns to `f`. -/
theorem Homeomorph.homologyAction_apply_hom {S : Type u} [TopologicalSpace S] (n : ℕ)
    (f : S ≃ₜ S) :
    (Homeomorph.homologyAction n f).hom =
      ((singularHomologyFunctor AddCommGrpCat.{u} n).obj (AddCommGrpCat.of (ULift.{u} ℤ))).map
        (TopCat.ofHom (f : C(S, S))) :=
  rfl

end Tests
