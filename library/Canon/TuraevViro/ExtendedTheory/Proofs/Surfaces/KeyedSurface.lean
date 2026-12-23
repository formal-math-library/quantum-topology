/-
A triangulated surface carried along a diffeomorphism, with its vertices in a given order.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.ExchangedSurface

/-!
# Carried surfaces in the order of a key

A diffeomorphism of surfaces that respects their marked points carries a triangulation of the first
surface to one of the second.  Its vertices can be put in the order of any key.  The simplices on
the circles of the two surfaces correspond, and a triangulation without chords goes to one without
chords.

## Main results

* `ShortProofs.TuraevViroExtended.exists_keyedSurface`: the carried surface in the order of a key.
* `ShortProofs.TuraevViroExtended.onCircles_carried_iff`: the vertices on the circles correspond.
* `ShortProofs.TuraevViroExtended.isChordFree_carried`: the carried surface has no chord.
-/

open Function Set BordismB TuraevViro PreAbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The relabelling backwards. -/
theorem Pieces.IsRelabelling.symm {n n' : ℕ} {ι ι' : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
    {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
    (h : IsRelabelling S S' σ e) : IsRelabelling S' S σ.symm e.symm where
  edge_iff a b hab := by
    rw [← h.edge_iff _ _ (σ.symm.injective.ne hab), σ.apply_symm_apply, σ.apply_symm_apply]
  rot d' d hd := by
    rw [h.rot d d' (by rw [hd, σ.apply_symm_apply, σ.apply_symm_apply]), σ.symm_apply_apply,
      σ.symm_apply_apply]
  discBase a := by
    have := h.discBase (e.symm a)
    rw [e.apply_symm_apply] at this
    rw [this, σ.symm_apply_apply, σ.symm_apply_apply]

variable {M M' : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) M'} {ι ι' : Type} {p : ι → M.carrier}
  {p' : ι' → M'.carrier}

/-- **A surface carried along a diffeomorphism, with its vertices in the order of a key.** -/
theorem exists_keyedSurface (T : SurfaceTriangulation false S p)
    (h : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S'.carrier)
    (ho : S.orientation.Preserves S'.orientation h) (e : ι ≃ ι')
    (hp : ∀ a, h (S.outCollar (⟨0, le_rfl⟩, p a)) = S'.outCollar (⟨0, le_rfl⟩, p' (e a)))
    {α : Type*} [LinearOrder α] {key : Fin T.triangulation.numVertices → α}
    (hkey : Injective key) :
    ∃ (T' : SurfaceTriangulation false S' p')
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      (∀ u v, key u < key v → τ u < τ v) ∧ Pieces.IsRelabelling T.closure T'.closure τ e ∧
      (∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      (∀ (y : T.triangulation.complex.stdRealization)
        (y' : T'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin T.triangulation.numVertices → ℝ) u) →
        T'.triangulation.toHomeomorph y' = h (T.triangulation.toHomeomorph y)) ∧
      ∀ a b c, T'.triangulation.IsPositiveOrdering S'.orientation ![τ a, τ b, τ c] ↔
        T.triangulation.IsPositiveOrdering S.orientation ![a, b, c] := by
  obtain ⟨σ, hσ⟩ := DefectTQFT.exists_perm_strictMono key hkey
  obtain ⟨T₁, τ₁, hle, hr₁, hf₁, hp₁, ho₁⟩ := TuraevViro.Surfaces.exists_renumberedSurface T σ
  obtain ⟨T₂, τ₂, hmono, hr₂, hf₂, hp₂, ho₂⟩ := exists_carriedSurface T₁ h ho e hp
  refine ⟨T₂, τ₁.trans τ₂, fun u v huv => hmono ?_, hr₁.trans hr₂, fun s => ?_, fun y y' hy => ?_,
    fun a b c => (ho₂ _ _ _).trans (ho₁ _ _ _)⟩
  · rw [← not_le, hle, not_le]
    exact hσ u v huv
  · rw [← hf₁ s, ← hf₂, Finset.image_image]
    rfl
  · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization τ₁.injective
      (fun s hs => (hf₁ s).2 hs) y
    have hzv : ∀ v, z.1 (τ₁ v) = y.1 v := fun v =>
      (congrFun hz _).trans (τ₁.injective.extend_apply _ _ v)
    refine (hp₂ z y' fun u => ?_).trans (congrArg h (hp₁ y z hzv))
    obtain ⟨u, rfl⟩ := τ₁.surjective u
    exact (hy u).trans (hzv u).symm

section Circles

variable {T : SurfaceTriangulation false S p} {T' : SurfaceTriangulation false S' p'}
  {h : S.carrier → S'.carrier} {ν : M.carrier → M'.carrier}
  {τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices}
  (hh : ∀ y, h (S.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, ν y))
  (hf : ∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces)
  (hτ : ∀ (y : T.triangulation.complex.stdRealization)
    (y' : T'.triangulation.complex.stdRealization),
    (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (τ u) =
      (y : Fin T.triangulation.numVertices → ℝ) u) →
    T'.triangulation.toHomeomorph y' = h (T.triangulation.toHomeomorph y))

include hh hf hτ

/-- A point of the circles goes to one. -/
theorem isCirclePoint_carried {x : stdSimplex ℝ (Fin T.triangulation.numVertices)} {y : M.carrier}
    (hxy : T.IsCirclePoint x y) : T'.IsCirclePoint (stdSimplex.map τ x) (ν y) := by
  obtain ⟨hx, hxy⟩ := hxy
  have hx' := TuraevViro.CobordismTriangulation.map_mem_stdRealization τ
    (L := T'.triangulation.complex) (fun s hs => (hf s).2 hs) x hx
  refine ⟨hx', (hτ ⟨_, hx⟩ ⟨_, hx'⟩ fun u => ?_).trans ((congrArg h hxy).trans (hh y))⟩
  exact ShortProofs.TuraevViro.map_coordinate τ.injective x u

/-- The simplices on the circles correspond. -/
theorem onCircles_carried_iff (hν : Surjective ν) (s : Finset (Fin T.triangulation.numVertices)) :
    T'.OnCircles (s.image τ) ↔ T.OnCircles s := by
  refine ⟨fun ⟨x', y', hxy, hpos⟩ => ?_, fun ⟨x, y, hxy, hpos⟩ => ⟨_, _,
    isCirclePoint_carried hh hf hτ hxy, fun w hw => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := hν y'
    obtain ⟨x, hx⟩ := T.exists_isCirclePoint y
    obtain rfl := (isCirclePoint_carried hh hf hτ hx).unique hxy
    refine ⟨x, y, hx, fun v hv => ?_⟩
    rw [← ShortProofs.TuraevViro.map_coordinate τ.injective x v]
    exact hpos _ (Finset.mem_image_of_mem _ hv)
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact SurfaceTriangulation.map_pos _ x (hpos v hv)

/-- A triangulation without chords goes to one. -/
theorem isChordFree_carried (hν : Surjective ν) (hT : T.IsChordFree) : T'.IsChordFree := by
  intro a ha hv
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin T.triangulation.numVertices), s.image τ = a :=
    ⟨a.image τ.symm, by rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]⟩
  refine (onCircles_carried_iff hh hf hτ hν s).2 (hT s ((hf s).1 ha) fun v hvs => ?_)
  refine (onCircles_carried_iff hh hf hτ hν {v}).1 ?_
  rw [Finset.image_singleton]
  exact hv _ (Finset.mem_image_of_mem _ hvs)

end Circles

end ShortProofs.TuraevViroExtended
