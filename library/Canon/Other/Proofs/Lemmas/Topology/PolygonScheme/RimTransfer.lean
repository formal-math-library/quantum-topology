import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.RimRigidity

/-!
# Rigidity for surfaces homeomorphic to polygons

A correspondence of boundary path classes of two surfaces, each homeomorphic to one separated
polygon with the free rim as boundary, is induced by a homeomorphism extending the one of the
boundaries.

## Main results

* `Canon.PolygonScheme.exists_homeomorph_of_polygons`
-/

noncomputable section

open Set Topology

namespace Canon.PolygonScheme

/-- Surfaces made of one polygon are rigid rel boundary, when no end of a glued side of the one
goes to one of the other. -/
theorem exists_homeomorph_of_polygons {A A' F F' : Type*} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace F] [TopologicalSpace F'] {i : C(A, F)}
    {i' : C(A', F')} {α α' : Type} [Finite α] [Finite α'] {P : PolygonScheme Unit α PUnit.{1}}
    {T : PolygonScheme Unit α' PUnit.{1}} (hP : P.IsSeparated) (hT : T.IsSeparated)
    (hi : IsEmbedding i) (hi' : IsEmbedding i')
    (f : (P.unshift : PolygonScheme Unit α PUnit.{1}).Realisation ≃ₜ F)
    (f' : (T.unshift : PolygonScheme Unit α' PUnit.{1}).Realisation ≃ₜ F')
    (hrim : ∀ x, f x ∈ range i ↔ x ∈ P.freeRim) (hrim' : ∀ x, f' x ∈ range i' ↔ x ∈ T.freeRim)
    {b : A ≃ₜ A'}
    (hends : ∀ x a c, a ∈ P.word () → flipSide a ∈ P.word () → c ∈ T.word () →
      flipSide c ∈ T.word () → i x = f (P.unshift.sidePt 1 a 0) →
        i' (b x) ≠ f' (T.unshift.sidePt 1 c 0))
    (Θ : BoundaryPathIso i i' (b : C(A, A'))) :
    ∃ (g : F ≃ₜ F') (hg : ∀ x, g (i x) = i' (b x)),
      ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv g (hg x) (hg y) γ := by
  let e : P.freeRim ≃ₜ A := (f.subtype fun z => (hrim z).symm).trans hi.toHomeomorph.symm
  let e' : T.freeRim ≃ₜ A' := (f'.subtype fun z => (hrim' z).symm).trans hi'.toHomeomorph.symm
  have he : ∀ u, f (P.rimIncl u) = i (e u) := fun u =>
    (congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply
      ((f.subtype fun z => (hrim z).symm) u))).symm
  have hT' : ∀ u, f' (T.rimIncl u) = i' (e' u) := fun u =>
    (congrArg Subtype.val (hi'.toHomeomorph.apply_symm_apply
      ((f'.subtype fun z => (hrim' z).symm) u))).symm
  have he' : ∀ x, f'.symm (i' x) = T.rimIncl (e'.symm x) := fun x => by
    rw [f'.symm_apply_eq, hT', e'.apply_symm_apply]
  let b₀ : P.freeRim ≃ₜ T.freeRim := (e.trans b).trans e'.symm
  let Θ₀ : BoundaryPathIso P.rimIncl T.rimIncl (b₀ : C(P.freeRim, T.freeRim)) :=
    BoundaryPathIso.compHomeomorph (i'' := T.rimIncl)
      (Θ.precompHomeomorph (i'' := P.rimIncl) f (e : C(P.freeRim, A)) he) f'.symm
      (e'.symm : C(A', T.freeRim)) he'
  have hb₀ : ∀ a c, a ∈ P.word () → flipSide a ∈ P.word () → c ∈ T.word () →
      flipSide c ∈ T.word () → ∀ u : P.freeRim, P.rimIncl u = P.unshift.sidePt 1 a 0 →
        T.rimIncl (b₀ u) ≠ T.unshift.sidePt 1 c 0 := by
    intro a c ha ha' hc hc' u hu hbu
    refine hends (e u) a c ha ha' hc hc' ((he u).symm.trans (congrArg f hu)) ?_
    exact (f'.apply_symm_apply _).symm.trans (congrArg f' ((he' (b (e u))).trans hbu))
  obtain ⟨g₀, hg₀, hgΘ⟩ := exists_homeomorph_of_boundaryPathIso hP hT hb₀ Θ₀
  let g : F ≃ₜ F' := (f.symm.trans g₀).trans f'
  have hg : ∀ x, g (i x) = i' (b x) := fun x => by
    obtain ⟨u, rfl⟩ := e.surjective x
    show f' (g₀ (f.symm (i (e u)))) = _
    rw [← he, f.symm_apply_apply, hg₀]
    exact (congrArg f' (he' (b (e u))).symm).trans (f'.apply_symm_apply _)
  refine ⟨g, hg, fun x y γ => ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  have h := hgΘ u v ((quotientHomeomorphEquiv f (he u) (he v)).symm γ)
  change quotientHomeomorphEquiv f'.symm (he' (b (e u))) (he' (b (e v))) (Θ.toEquiv (e u) (e v)
    (quotientHomeomorphEquiv f (he u) (he v)
      ((quotientHomeomorphEquiv f (he u) (he v)).symm γ))) = _ at h
  rw [Equiv.apply_symm_apply] at h
  refine ((Equiv.eq_symm_apply _).2 h).trans ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))

end Canon.PolygonScheme
