/-
A triangulated surface carried along a diffeomorphism which exchanges marked points.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesReindex
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.MovedSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.RenumberedSurface

/-!
# Surfaces along diffeomorphisms exchanging marked points

An orientation-preserving diffeomorphism which carries the marked points of a triangulated surface
to marked points, in another order, carries the triangulation to one with the discs renamed and
the vertices the same.  Relabellings of closures by discs compose.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.trans`: relabellings compose.
* `ShortProofs.TuraevViroExtended.exists_carriedSurface`: a surface carried to another one.
* `ShortProofs.TuraevViroExtended.exists_exchangedSurface`: the case of one end.
-/

open Function Set BordismB TuraevViro PreAbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

namespace Pieces

variable {n n' n'' : ℕ} {ι ι' ι'' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P'' : Set (Fin 3 → Fin n'')} {v'' : ι'' → Fin n''} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {S'' : DiscClosure K'' P'' v''}

/-- Relabellings of closures by discs compose. -/
theorem IsRelabelling.trans {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'} {σ' : Fin n' ≃ Fin n''}
    {e' : ι' ≃ ι''} (h : IsRelabelling S S' σ e) (h' : IsRelabelling S' S'' σ' e') :
    IsRelabelling S S'' (σ.trans σ') (e.trans e') where
  edge_iff a b hab := (h'.edge_iff _ _ (σ.injective.ne hab)).trans (h.edge_iff a b hab)
  rot d d'' hd := by
    rw [h'.rot (h.mapDart d) d'' hd, h.rot d (h.mapDart d) rfl]
    rfl
  discBase a := by
    rw [Equiv.trans_apply, h'.discBase (e a), h.discBase a]
    rfl

end Pieces

variable {M M' : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) M'} {ι ι' : Type} {p : ι → M.carrier}
  {p' : ι' → M'.carrier}

/-- **A surface carried along a diffeomorphism** between surfaces with marked points on their ends:
the vertices are the same, in the same order, the discs are renamed. -/
theorem exists_carriedSurface (T : SurfaceTriangulation false S p)
    (h : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S'.carrier)
    (ho : S.orientation.Preserves S'.orientation h) (e : ι ≃ ι')
    (hp : ∀ a, h (S.outCollar (⟨0, le_rfl⟩, p a)) = S'.outCollar (⟨0, le_rfl⟩, p' (e a))) :
    ∃ (T' : SurfaceTriangulation false S' p')
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      StrictMono τ ∧ Pieces.IsRelabelling T.closure T'.closure τ e ∧
      (∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      (∀ (y : T.triangulation.complex.stdRealization)
        (y' : T'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin T.triangulation.numVertices → ℝ) u) →
        T'.triangulation.toHomeomorph y' = h (T.triangulation.toHomeomorph y)) ∧
      ∀ a b c, T'.triangulation.IsPositiveOrdering S'.orientation ![τ a, τ b, τ c] ↔
        T.triangulation.IsPositiveOrdering S.orientation ![a, b, c] := by
  classical
  have ho' : (orientBy false S.orientation).Preserves (orientBy false S'.orientation) h := ho
  have hP (s : Fin 3 → Fin T.triangulation.numVertices) :=
    isPositiveOrderingOver_mapHomeomorph_iff T.triangulation h.toHomeomorph h ho'
      (π := id) (π' := id) (fun _ => rfl) s
  obtain ⟨D⟩ := Excision.nonempty_discClosure_rename T.closure
    (K' := (T.triangulation.mapHomeomorph h.toHomeomorph).complex.toPreAbstractSimplicialComplex)
    (v' := T.marked ∘ e.symm) rfl (Set.ext hP) e
    (fun a => congrArg T.marked (e.symm_apply_apply a))
  let T' : SurfaceTriangulation false S' p' :=
    { triangulation := T.triangulation.mapHomeomorph h.toHomeomorph
      smooth := isSmoothlyOrientable_mapHomeomorph T.triangulation h.toHomeomorph h ho'
        (fun _ => rfl) T.smooth
      marked := T.marked ∘ e.symm
      simplex_marked := fun j => by
        obtain ⟨a, rfl⟩ := e.surjective j
        rw [comp_apply, e.symm_apply_apply, ← hp a]
        calc (T.triangulation.mapHomeomorph h.toHomeomorph).simplex {T.marked a}
            = h '' T.triangulation.simplex {T.marked a} :=
              (Set.image_image h T.triangulation.toHomeomorph _).symm
          _ = {h (S.outCollar (⟨0, le_rfl⟩, p a))} := by
              rw [T.simplex_marked a, Set.image_singleton]
      closure := D }
  refine ⟨T', Equiv.refl _, strictMono_id,
    Pieces.IsRelabelling.of_marked_eq T.closure D rfl (Set.ext hP) e
    (fun a => congrArg T.marked (e.symm_apply_apply a)), fun s => ?_, fun y y' hy => ?_,
    fun a b c => hP _⟩
  · rw [Equiv.coe_refl, Finset.image_id]
  · refine congrArg (fun x => h (T.triangulation.toHomeomorph x)) (?_ : (y' : _) = y)
    exact Subtype.ext (funext hy)

/-- **A surface carried along a diffeomorphism exchanging marked points**: the vertices are the
same, in the same order, the discs are renamed. -/
theorem exists_exchangedSurface {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
    {p' : ι' → M.carrier} (T : SurfaceTriangulation false S p)
    (h : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S'.carrier)
    (ho : S.orientation.Preserves S'.orientation h) (e : ι ≃ ι')
    (hp : ∀ a, h (S.outCollar (⟨0, le_rfl⟩, p a)) = S'.outCollar (⟨0, le_rfl⟩, p' (e a))) :
    ∃ (T' : SurfaceTriangulation false S' p')
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      StrictMono τ ∧ Pieces.IsRelabelling T.closure T'.closure τ e ∧
      (∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      ∀ (y : T.triangulation.complex.stdRealization) (y' : T'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin T.triangulation.numVertices → ℝ) u) →
        T'.triangulation.toHomeomorph y' = h (T.triangulation.toHomeomorph y) := by
  obtain ⟨T', τ, h₁, h₂, h₃, h₄, -⟩ := exists_carriedSurface T h ho e hp
  exact ⟨T', τ, h₁, h₂, h₃, h₄⟩

end ShortProofs.TuraevViroExtended
