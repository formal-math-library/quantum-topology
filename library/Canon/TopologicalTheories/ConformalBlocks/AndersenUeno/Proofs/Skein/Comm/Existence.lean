/-
Handle cobordisms with given discs.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.HandleArc
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.CylinderSquare
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.DiscModel
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HandleFigureMotion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate

/-!
# Handle cobordisms along discs of a family

When the space of a handle has the discs of a fitting family at the two points, it carries the
graph of a handle cobordism along these discs: that of the handle of the parametrised surfaces,
its ends read at the marked points and the handle map followed by the motion about the arc.

## Main results

* `FarTopology.ConformalBlocks.IsHandleMap.comp_bordismEquiv`.
* `FarTopology.ConformalBlocks.Skein.IsGlueingFamily.exists_handleCobordism`.
-/

open BordismB BordismB.MarkedSurface BordismPresentation.ModularFunctor CategoryTheory DGGPR
open MonoidalCategory RibbonGraphB
open Function Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W W' : BordismB S.surface S'.surface} {P Q : ℂ → S.surface.carrier}
  {j : ℝ → S.surface.carrier → W.carrier}

/-- **A handle space carried by an equivalence of bordisms** is a handle space. -/
theorem IsHandleMap.comp_bordismEquiv (hj : IsHandleMap G W P Q j)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (hψ : CGP.IsBordismEquiv W W' ψ) :
    IsHandleMap G W' P Q fun t x => ψ (j t x) := by
  obtain ⟨hD, hjc, hjs, hiff, hreg, harc, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, hopen⟩ := hj
  obtain ⟨-, ⟨η, hη, hi⟩, η', hη', ho⟩ := hψ
  have harcMap : arcMap (fun t x => ψ (j t x)) P Q = ψ ∘ arcMap j P Q := funext fun v => by
    simp only [arcMap, comp_apply]
    split_ifs <;> rfl
  refine ⟨hD, ψ.continuous.comp_continuousOn hjc, fun w _ => ?_,
    fun t ht t' ht' x x' => ψ.injective.eq_iff.trans (hiff t ht t' ht' x x'),
    fun t ht x => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier (hreg t ht x)
      (ψ.isLocalDiffeomorph _),
    fun v hv => harcMap ▸ IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier (harc v hv)
      (ψ.isLocalDiffeomorph _),
    ⟨min ε η, lt_min hε hη, fun t ht x => ?_⟩, ⟨min ε' η', lt_min hε' hη',
      fun u hu y hy hfar => ?_⟩, fun y hy z hz hz0 => ?_⟩
  · obtain ⟨v, hv, e⟩ := hjs (mem_univ (ψ.symm w))
    exact ⟨v, hv, (congrArg ψ e).trans (ψ.apply_symm_apply w)⟩
  · show ψ (j t x) = _
    rw [hin t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ x]
    exact hi _ (by simpa [Manifold.halfLineMk, max_eq_left ht.1] using
      ht.2.trans_le (min_le_right _ _))
  · show _ = ψ (j (1 - u) (G.collapse y))
    rw [← hout u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩ y hy hfar]
    refine (ho (Manifold.halfLineMk u, y) ?_).symm
    simpa [Manifold.halfLineMk, max_eq_left hu.1] using hu.2.trans_le (min_le_right _ _)
  · have e : ψ (W.outEnd y) = W'.outEnd y :=
      ho (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hη')
    exact ⟨fun h => e.symm.trans (congrArg ψ ((hopen y hy z hz hz0).1 h)),
      fun h => e.symm.trans (congrArg ψ ((hopen y hy z hz hz0).2 h))⟩

namespace Skein

/-- The constant motion. -/
theorem isGlueingMotion_id (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))) :
    IsGlueingMotion c fun _ x => x := by
  have h : ∀ (x : S.surface.carrier) (v : EuclideanSpace ℝ (Fin 2)),
      pushAt (fun x : S.surface.carrier => x) x v = v := fun x v => by
    show mfderiv (𝓡 2) (𝓡 2) id x v = v
    rw [mfderiv_id]
    rfl
  refine ⟨contMDiff_snd, fun _ => rfl, ⟨_, contMDiff_snd, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ => rfl,
    fun _ => rfl, fun _ _ _ => Filter.Eventually.of_forall fun _ _ => rfl,
    fun t v hv _ => by rw [h], fun t v w hv hw e => ?_⟩
  simp only [h]
  exact ⟨hv, hw, e⟩

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : DiscFamily S} {D' : DiscFamily S'} {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'}
  {col : S.points → C} {col' : S'.points → C}

/-- **A handle cobordism along the discs of a family.** -/
theorem IsGlueingFamily.exists_handleCobordism (hD : IsGlueingFamily G D D')
    (hcol : ∀ y, col (G.keep y) = col' y) (f : col p ⟶ (col q)ᘁ)
    (hj : IsHandleMap G W (D.disc p) (D.disc q) j) :
    ∃ M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ),
      M.weight = 0 ∧ ∃ j', IsHandleMap G M.toBordismB (D.disc p) (D.disc q) j' ∧
        M.graph.figure = ConformalBlocks.handleFigure (δ.decorate col {p, q}ᶜ) j' (D.disc p)
          (D.disc q) f := by
  obtain ⟨H, hH, hHfig⟩ := hD.exists_arcMotion hj
  obtain ⟨K, hK⟩ := (hD.isHandleMap_model hj).exists_handleGraph col col' hcol f
  obtain ⟨K', hK'⟩ := exists_carriedGraph (R := D.model.decorate col)
    (S := D'.model.decorate col') (R' := δ.decorate col univ) (S' := δ'.decorate col' univ)
    (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (g := Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) K
    (Manifold.Orientation.Preserves.id _) (Manifold.Orientation.Preserves.id _)
    (D.sameRays_model δ col).map_refl (D'.sameRays_model δ' col').map_refl
  have hj' := hj.comp_bordismEquiv H hH
  refine ⟨⟨W, K', 0⟩, rfl, _, hj', ?_⟩
  show K'.figure = _
  rw [hK', hK, ← hHfig δ col f]
  exact hj.map_handleFigure hj' (isGlueingMotion_id c) (fun z _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) (fun w _ => H.isLocalDiffeomorph w) f

end Skein

end FarTopology.ConformalBlocks

end
