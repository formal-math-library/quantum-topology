/-
Cut surfaces and their spines under motions and renumberings.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.MovedSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.SpineSamePoints

/-!
# Spines under motions and renumberings

A surface moved by a diffeomorphism fixing the circles is cut through the same loops and the
moved arcs, with the same spines.  A map of spines into a surface gives one into each relabelled
surface.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.movedSurface`: the moved surface is cut through.
* `TuraevViro.Surfaces.isSpineMap_renumbered`: the map into a relabelled surface.
-/

open Function Set PreAbstractSimplicialComplex BordismB ShortProofs.TuraevViroExtended
  ShortProofs.TuraevViroExtended.Pieces
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ κ' : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}

/-- **A moved surface is cut through the moved arcs**, by the same vertices. -/
theorem IsCutThrough.movedSurface (hcut : IsCutThrough U ℓ γ N φ v)
    (L : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S'.carrier)
    (hL : S.orientation.Preserves S'.orientation L)
    (hfix : ∀ y, L (S.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, y)) :
    IsCutThrough (ShortProofs.TuraevViroExtended.movedSurface U L hL hfix) ℓ
      (fun i => L ∘ γ i) N φ v where
  strictMono := hcut.strictMono
  circle j a ha := by
    obtain ⟨h1, h2, h3⟩ := hcut.circle j a ha
    exact ⟨h1, h2, fun s hs hy => ((movedSurface_toHomeomorph U L hL hfix ⟨_, hy⟩).trans
      (congrArg L (h3 s hs hy))).trans (hfix _)⟩
  arc i a ha := by
    obtain ⟨h1, h2, h3⟩ := hcut.arc i a ha
    exact ⟨h1, h2, fun s hs hy => (movedSurface_toHomeomorph U L hL hfix ⟨_, hy⟩).trans
      (congrArg L (h3 s hs hy))⟩
  full := hcut.full

variable {D V E F : Type} [Finite D] {M₀ : CombinatorialMapB D V E F} {A₀ : Set F} {Γ₀ : Set E}
  {q' : κ' → M.carrier} {U' : SurfaceTriangulation false S' q'}
  {φ'' : Fin (n * N) → Fin U'.triangulation.numVertices} {A : Finset (Fin k)}

/-- **A map of spines into a relabelled surface**, its discs named anew. -/
theorem isSpineMap_renumbered
    {e : Fin U.triangulation.numVertices ≃ Fin U'.triangulation.numVertices}
    {ε : κ ≃ κ'}
    (h : IsRelabelling U.closure U'.closure e ε) {σ : Equiv.Perm (Fin n)}
    (hφ : ∀ j a, φ'' (finProdFinEquiv (j, a)) = e (φ (finProdFinEquiv (σ j, a))))
    {g : D → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hg : IsSpineMap M₀ A₀ Γ₀ U.closure.toMap (range Sum.inl) (spineEdges U φ v A) g) :
    IsSpineMap M₀ A₀ Γ₀ U'.closure.toMap (range Sum.inl)
      (spineEdges U' φ'' (fun i a => e (v i a)) A) (h.mapDart ∘ g) := by
  have hφ' : ∀ j a, e (φ (finProdFinEquiv (j, a))) = φ'' (finProdFinEquiv (σ.symm j, a)) :=
    fun j a => by rw [hφ, σ.apply_symm_apply]
  have hmem : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (h.mapDart d).edge ∈ spineEdges U' φ'' (fun i a => e (v i a)) A ↔
        d.edge ∈ spineEdges U φ v A := fun d => by
    have hpair : ∀ x y, (h.mapDart d).1 = (e x, e y) ↔ d.1 = (x, y) := fun x y => by
      show (e d.1.1, e d.1.2) = (e x, e y) ↔ _
      simp [Prod.ext_iff]
    rw [edge_mem_spineEdges, edge_mem_spineEdges]
    constructor
    · rintro (⟨j, a, he⟩ | ⟨i, hi, a, ha, he⟩)
      · refine Or.inl ⟨σ j, a, he.imp (fun e₁ => ?_) fun e₁ => ?_⟩ <;>
        · rw [hφ, hφ] at e₁
          exact (hpair _ _).1 e₁
      · exact Or.inr ⟨i, hi, a, ha, he.imp (hpair _ _).1 (hpair _ _).1⟩
    · rintro (⟨j, a, he⟩ | ⟨i, hi, a, ha, he⟩)
      · refine Or.inl ⟨σ.symm j, a, he.imp (fun e₁ => ?_) fun e₁ => ?_⟩ <;>
        · rw [← hφ', ← hφ']
          exact (hpair _ _).2 e₁
      · exact Or.inr ⟨i, hi, a, ha, he.imp (hpair _ _).2 (hpair _ _).2⟩
  have hface : ∀ d, (U'.closure.toMap.face (h.mapDart d) ∈ range Sum.inl ↔
      U.closure.toMap.face d ∈ range Sum.inl) := fun d => by
    show U'.closure.face (h.mapDart d) ∈ range Sum.inl ↔ U.closure.face d ∈ range Sum.inl
    rw [← h.mapFaceFun_face]
    rcases U.closure.face d with t | i
    · obtain ⟨t', ht'⟩ := h.exists_mapFaceFun_inl t
      rw [ht']
      simp
    · rw [h.mapFaceFun_inr]
      simp
  have hrot : ∀ m d, h.mapDart (U.closure.toMap.rot^[m] d) =
      U'.closure.toMap.rot^[m] (h.mapDart d) := fun m d =>
    (Function.Semiconj.iterate_right (f := h.mapDart) (ga := U.closure.toMap.rot)
      (gb := U'.closure.toMap.rot) h.mapDart_rot m) d
  refine ⟨fun d hd => (hmem _).2 (hg.edge_mem d hd),
    fun d d' hd hd' he => hg.injOn d d' hd hd' (h.mapDart.injective he), fun d' hd' => ?_,
    fun d hd => by rw [comp_apply, hg.flip_eq d hd]; rfl,
    fun d hd => (hface _).trans (hg.face_mem_iff d hd), fun d m hd hd' hmin => ?_⟩
  · obtain ⟨x, rfl⟩ := h.mapDart.surjective d'
    obtain ⟨d, hd, rfl⟩ := hg.surj x ((hmem x).1 hd')
    exact ⟨d, hd, rfl⟩
  · obtain ⟨m', hm', hmin'⟩ := hg.turn d m hd hd' hmin
    refine ⟨m', by rw [comp_apply, comp_apply, ← hrot, hm'], fun l hl he => hmin' l hl ?_⟩
    rw [comp_apply, ← hrot] at he
    exact (hmem _).1 he

end TuraevViro.Surfaces
