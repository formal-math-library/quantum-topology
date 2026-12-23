/-
The value of an isomorphism into a renumbered piece.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelCopy
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Renumber
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueCarried
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueEquiv

/-!
# Values that are relabellings

A triangulated identity class between two numberings of one triangulated surface acts as the
relabelling of the states, so the value of an isomorphism from a piece to a piece with the carried
triangulation is the relabelling.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.coe_value_ofDiffeo_eq_relabel`: isomorphisms.
-/

universe w v u

open CategoryTheory hiding SimpleClass Injective
open Set Function MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open SurfaceTriangulation
open ShortProofs.TuraevViro (rangeValue)
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

omit [IsSpherical C] in
/-- A relabelling reads the carried surface as it reads the surface. -/
theorem relabel_transportEquiv {L : BordismB.ClosedOrientedManifold 1} {ι : Type}
    {S S' S'' : BordismB (BordismB.ClosedOrientedManifold.empty 1) L} {p : ι → L.carrier}
    {T : SurfaceTriangulation false S p} {T' : SurfaceTriangulation false S'' p}
    (q : CollarDiffeo S S')
    {σ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices}
    (h : IsRelabelling T.closure T'.closure σ (Equiv.refl ι))
    (h' : IsRelabelling (transportSurface T q).closure T'.closure σ (Equiv.refl ι))
    (Y : ι → Center C) (x : T.closure.space k Y) :
    h'.relabel k Y ⟨r.1, r.2.1⟩ (transportEquiv T q k Y x) = h.relabel k Y ⟨r.1, r.2.1⟩ x := by
  have e : h'.relabel k Y ⟨r.1, r.2.1⟩ =
      (h.of_copy (positiveOrderings_eq T q)).relabel k Y ⟨r.1, r.2.1⟩ := rfl
  have e' : transportEquiv T q k Y x = copyEquiv k (positiveOrderings_eq T q) T.closure Y x := rfl
  exact ((congrArg (h'.relabel k Y ⟨r.1, r.2.1⟩) e').trans (LinearEquiv.congr_fun e _)).trans
    (IsRelabelling.relabel_of_copy (S := T.closure) (S' := T'.closure) (σ := σ) (e := Equiv.refl ι)
      k Y ⟨r.1, r.2.1⟩ h (positiveOrderings_eq T q) x)

namespace Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f g : BordismB M N} (P : Piece A B f) (Q : Piece A B g)
  (Y : B.Letter → Center C) (X : A.Letter → Center C)

/-- A correspondence of the vertices over an isomorphism increases on the circles. -/
theorem strictMonoOn_of_carried (q : CollarDiffeo f g)
    (τ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices)
    (hfaces : ∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces)
    (hpt : ∀ (y : P.surface.triangulation.complex.stdRealization)
      (y' : Q.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
      Q.surface.triangulation.toHomeomorph y' =
        (bendInDiffeo q).toDiffeomorph (P.surface.triangulation.toHomeomorph y)) :
    StrictMonoOn τ {u | (transportSurface P.surface (bendInDiffeo q)).OnCircles {u}} := by
  classical
  obtain ⟨ι, hι, hιp⟩ := P.exists_endMap
  obtain ⟨κ, hκ, hκp⟩ := Q.exists_endMap
  have hcp : ∀ x c, P.surface.IsCirclePoint x c →
      Q.surface.IsCirclePoint (stdSimplex.map τ x) c := by
    rintro x c ⟨hx, he⟩
    refine ⟨map_mem_stdRealization τ.injective (fun s hs => (hfaces s).2 hs) hx, ?_⟩
    rw [hpt ⟨_, hx⟩ _ fun u => ?_, he]
    · obtain ⟨ε, hε, h⟩ := (bendInDiffeo q).outCollar
      exact h (⟨0, le_rfl⟩, c) hε
    · simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      rw [Finset.sum_eq_single u (fun b hb hne => absurd
        (τ.injective (Finset.mem_filter.1 hb).2) hne) (by simp)]
  have heq : ∀ z, τ (ι z) = κ z := by
    intro z
    obtain ⟨y, hy⟩ : ∃ y : (B.sum A.reverse).triangulation.complex.stdRealization,
        (y : Fin (B.sum A.reverse).triangulation.numVertices → ℝ) = Pi.single z 1 :=
      ⟨⟨_, mem_iUnion₂.2 ⟨{z}, (B.sum A.reverse).triangulation.singleton_mem z,
        single_mem_stdSimplex ℝ z, fun w hw => by simp [Finset.notMem_singleton.1 hw]⟩⟩, rfl⟩
    have hvz : (⟨y.1, (B.sum A.reverse).triangulation.complex.realization_subset_stdSimplex y.2⟩ :
        stdSimplex ℝ (Fin (B.sum A.reverse).triangulation.numVertices)) = stdSimplex.vertex z :=
      Subtype.ext hy
    have hP := hcp _ _ (hιp y)
    have hQ := hκp y
    rw [hvz] at hP hQ
    have e := hP.unique hQ
    rw [stdSimplex.map_vertex, stdSimplex.map_vertex, stdSimplex.map_vertex] at e
    have e' := congrFun (congrArg (fun s : stdSimplex ℝ _ => (s : _ → ℝ)) e) (κ z)
    by_contra hne
    simp [Ne.symm hne] at e'
  have hrange : ∀ u, (transportSurface P.surface (bendInDiffeo q)).OnCircles {u} →
      u ∈ Set.range ι := by
    rintro u ⟨x, c, ⟨hx, he⟩, hpos⟩
    obtain ⟨ε, hε, h⟩ := (bendInDiffeo q).outCollar
    have hxP : P.surface.IsCirclePoint x c := ⟨hx, (bendInDiffeo q).toDiffeomorph.injective
      (he.trans (h (⟨0, le_rfl⟩, c) hε).symm)⟩
    obtain ⟨y, rfl⟩ := (B.sum A.reverse).triangulation.toHomeomorph.surjective c
    obtain rfl := hxP.unique (hιp y)
    obtain ⟨z, hz, -⟩ := exists_pos_of_map_pos ι _ (hpos u (Finset.mem_singleton_self u))
    exact ⟨z, hz⟩
  intro u hu u' hu' huu
  obtain ⟨z, rfl⟩ := hrange u hu
  obtain ⟨z', rfl⟩ := hrange u' hu'
  rw [heq, heq]
  exact hκ (hι.lt_iff_lt.1 huu)

/-- **The value of an isomorphism into a piece with the carried triangulation is the relabelling
of the states.** -/
theorem coe_value_ofDiffeo_eq_relabel (hD₀ : D.1 ≠ 0) (q : CollarDiffeo f g)
    {τ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices}
    (h : IsRelabelling P.surface.closure Q.surface.closure τ (Equiv.refl _))
    (hfaces : ∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces)
    (hpt : ∀ (y : P.surface.triangulation.complex.stdRealization)
      (y' : Q.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
      Q.surface.triangulation.toHomeomorph y' =
        (bendInDiffeo q).toDiffeomorph (P.surface.triangulation.toHomeomorph y))
    (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    (P.value k r D Q Y X (Class.ofDiffeo q) x).1 =
      h.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩ x.1 := by
  obtain ⟨W, K, hW, hK⟩ := P.exists_value_ofDiffeo_carried k r Q Y X hD₀ q
  rw [hK x]
  let T := transportSurface P.surface (bendInDiffeo q)
  have h' : IsRelabelling T.closure Q.surface.closure τ (Equiv.refl _) :=
    h.of_copy (positiveOrderings_eq P.surface (bendInDiffeo q))
  have e1 := coe_rangeValue_eq_relabel k r D (Sum.elim Y X) (T₁ := T) (σ := τ) h' hfaces hpt
    (P.strictMonoOn_of_carried Q q τ hfaces hpt) hD₀ hW K
    ⟨_, transportEquiv_mem_range k r P Y X q x⟩
  exact e1.trans (relabel_transportEquiv k r (T := P.surface) (T' := Q.surface)
    (bendInDiffeo q) h h' (Sum.elim Y X) x.1)

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
