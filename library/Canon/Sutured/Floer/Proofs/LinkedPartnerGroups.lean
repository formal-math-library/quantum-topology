/-
Groups passed on by partners on linked sets.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.Proofs.OuterMoves
import Canon.Sutured.Floer.Proofs.LinkedPartners
import Canon.Sutured.Floer.Proofs.LinkedSystems

/-!
# The groups of diagrams with linked partners

Partners on the linked sets of generators are enough to pass on the trivial group and the
integers, and one pair of systems is enough for the groups modulo two.  So single moves that give
such partners in both directions keep these groups; of the stabilisations those in outer regions are
enough.

## Main definitions

* `FarFloer.Sutured.HasMoveInvariance`: single moves give partners in both directions.

## Main results

* `FarFloer.Sutured.HasLinkedPartners.hasGroup`: the trivial group and the integers pass on.
* `FarFloer.Sutured.HasLinkedPartners.hasGroupModTwo_iff`: the groups modulo two agree.
* `FarFloer.Sutured.HasMoveInvariance.isKeptByMoves_hasGroup`,
  `FarFloer.Sutured.HasMoveInvariance.isKeptByMoves_hasGroupModTwo`: moves keep these groups.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The trivial group and the integers pass to the target.** -/
theorem HasLinkedPartners.hasGroup (hred : HasReductionModTwo γ) {D D' : BalancedDiagram γ}
    (h : HasLinkedPartners D D') (hD' : D'.IsAdmissible) {A : Type} [AddCommGroup A]
    (hA : Subsingleton A ∨ Nonempty (A ≃+ ℤ)) (hDA : HasGroup A D) : HasGroup A D' := by
  refine hasGroup_of_linked hred hD' hA fun {_} T' or' => ?_
  obtain ⟨⟨or₀, h₀⟩, hx⟩ := h T'
  have key : ∀ {or₁ : T'.Orientations}, HasPartnerOn D or₁ →
      T'.HoldsForGenericPath fun J' => Nonempty (T'.homology J' or₁ univ ≃+ A) := by
    rintro or₁ ⟨_, T, or, hiso⟩
    refine hiso.mono fun J' hJ' => ?_
    obtain ⟨J, ⟨e⟩, ⟨e'⟩⟩ := hJ'.exists_and (hDA T or)
    exact ⟨e.trans e'⟩
  refine ⟨⟨or₀, key h₀⟩, fun x => ?_⟩
  obtain ⟨or₁, ⟨f, hf⟩, h₁⟩ := hx or' x
  exact ⟨or₁, (key h₁).mono fun J hJ => ⟨hJ, f, hf J⟩⟩

/-- **Diagrams with linked partners have the same groups modulo two.** -/
theorem HasLinkedPartners.hasGroupModTwo_iff (hred : HasReductionModTwo γ)
    {D D' : BalancedDiagram γ} [Nonempty D'.Surface] (h : HasLinkedPartners D D')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (G : ModuleCat.{0} (ZMod 2)) :
    HasGroupModTwo G D ↔ HasGroupModTwo G D' := by
  obtain ⟨T'⟩ := D'.nonempty_surfaceFloerData
  obtain ⟨⟨or₁, _, T, or, hiso⟩, -⟩ := h T'
  exact hasGroupModTwo_iff_of_equiv hred hD hD' hiso G

variable (γ) in
/-- Single moves and diffeomorphisms give linked partners in both directions; of the stabilisations
only those in outer regions are needed. -/
structure HasMoveInvariance : Prop where
  /-- An isotopy gives partners in both directions. -/
  isotopy : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    D.IsIsotopy D' → HasLinkedPartners D D' ∧ HasLinkedPartners D' D
  /-- A handleslide gives partners in both directions. -/
  handleslide : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    D.IsHandleslide D' → HasLinkedPartners D D' ∧ HasLinkedPartners D' D
  /-- A stabilisation in an outer region gives partners in both directions. -/
  stabilisation : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    IsOuterStabilisation D D' → HasLinkedPartners D D' ∧ HasLinkedPartners D' D
  /-- A diffeomorphism gives partners in both directions. -/
  diffeomorphism : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    D.AreDiffeomorphic D' → HasLinkedPartners D D' ∧ HasLinkedPartners D' D

/-- Moves keep what diagrams with linked partners in both directions share. -/
theorem HasMoveInvariance.isKeptByMoves (h : HasMoveInvariance γ)
    {P : BalancedDiagram γ → Prop} (hP : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible →
      D'.IsAdmissible → HasLinkedPartners D D' → HasLinkedPartners D' D → (P D ↔ P D')) :
    IsKeptByMoves P := by
  have key : IsKeptByOuterMoves P :=
    { move := fun D D' hD hD' hm => by
        rcases hm with hi | hh
        · exact hP hD hD' (h.isotopy hD hD' hi).1 (h.isotopy hD hD' hi).2
        · exact hP hD hD' (h.handleslide hD hD' hh).1 (h.handleslide hD hD' hh).2
      stabilisation := fun D D' hD hD' hs =>
        hP hD hD' (h.stabilisation hD hD' hs).1 (h.stabilisation hD hD' hs).2
      diffeomorphic := fun D D' hD hD' hd =>
        hP hD hD' (h.diffeomorphism hD hD' hd).1 (h.diffeomorphism hD hD' hd).2 }
  exact ⟨fun D D' hm => ⟨fun hD => key.holds hm.1 hD hm.2.1, fun hD' => key.holds hm.2.1 hD' hm.1⟩,
    key.diffeomorphic⟩

/-- Moves keep the trivial group and the integers. -/
theorem HasMoveInvariance.isKeptByMoves_hasGroup (h : HasMoveInvariance γ)
    (hred : HasReductionModTwo γ) {A : Type} [AddCommGroup A]
    (hA : Subsingleton A ∨ Nonempty (A ≃+ ℤ)) : IsKeptByMoves (HasGroup (γ := γ) A) :=
  h.isKeptByMoves fun _ _ hD hD' h₁ h₂ =>
    ⟨fun hDA => h₁.hasGroup hred hD' hA @hDA, fun hDA => h₂.hasGroup hred hD hA @hDA⟩

/-- Moves keep every group modulo two. -/
theorem HasMoveInvariance.isKeptByMoves_hasGroupModTwo (h : HasMoveInvariance γ)
    (hγ : γ.IsBalanced) [Nonempty M] (hred : HasReductionModTwo γ) (G : ModuleCat.{0} (ZMod 2)) :
    IsKeptByMoves (HasGroupModTwo (γ := γ) G) :=
  h.isKeptByMoves fun _ D' hD hD' h₁ _ =>
    have := D'.nonempty_surface hγ
    h₁.hasGroupModTwo_iff hred hD hD' G

end FarFloer.Sutured

end
