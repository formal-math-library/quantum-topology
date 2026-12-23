import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn

/-!
# Transporting decorations along a diffeomorphism

An orientation-preserving diffeomorphism of closed oriented surfaces carries a decoration of the
first to one of the second, relabelled from it.

## Main definitions

* `Canon.DecoratedSurface.transport`, `Canon.DecoratedSurface.Relabelling.ofTransport`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- An orientation-preserving diffeomorphism carries meridians of a set to meridians of the image.
-/
theorem IsPointMeridian.map_diffeomorph {X Y : ClosedOrientedManifold 2} {P : Set X.carrier}
    {Q : Set Y.carrier} {p : X.carrier} {γ : C(Circle, ↥Pᶜ)} (hγ : IsPointMeridian X P p γ)
    (D : X.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.carrier)
    (hD : IsOrientationPreserving X.orientation Y.orientation D)
    (hPQ : ∀ x, D x ∈ Q ↔ x ∈ P) (g : C(↥Pᶜ, ↥Qᶜ)) (hg : ∀ x, (g x : Y.carrier) = D x) :
    IsPointMeridian Y Q (D p) (g.comp γ) := by
  obtain ⟨φ, hφ, hinj, hpres, hP, h0, hw⟩ := hγ
  exact ⟨D ∘ φ, fun x ↦ (hφ x).comp (g := D) (hg := D.isLocalDiffeomorph _),
    D.injective.comp hinj, hD.comp hpres (D.mdifferentiable (by simp))
      (fun x ↦ (hφ x).mdifferentiableAt (by simp)), fun x ↦ (hPQ _).trans (hP x),
    congrArg D h0, fun w ↦ (hg _).trans (congrArg D (hw w))⟩

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r) {X : ClosedOrientedManifold 2}
  (D : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.carrier)

/-- The points of `S` carried along `D`, with their vectors. -/
def transportPoint (i : Fin S.numPoints) : TangentBundle (𝓡 2) X.carrier :=
  ⟨D (S.point i).proj, differential (𝓡 2) (𝓡 2) D (S.point i).proj (S.point i).2⟩

lemma range_transportPoint : range (fun i ↦ (S.transportPoint D i).proj) = D '' S.points :=
  (range_comp D fun i ↦ (S.point i).proj)

/-- The inverse diffeomorphism between the complements of the points. -/
def transportPunctured : C(↥(range fun i ↦ (S.transportPoint D i).proj)ᶜ, S.Punctured) :=
  ⟨fun y ↦ ⟨D.symm y, fun h ↦ y.2 ((S.range_transportPoint D).superset
      ⟨_, h, D.apply_symm_apply y.1⟩)⟩,
    (D.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma mapsTo_transportPunctured :
    MapsTo (S.transportPunctured D) (Subtype.val ⁻¹' range (D ∘ S.basePoint)) S.baseSet :=
  fun _ ⟨j, hj⟩ ↦ ⟨j, (D.symm_apply_apply _).symm.trans (congrArg D.symm hj)⟩

/-- The decoration of `X` carried from `S` by an orientation-preserving diffeomorphism. -/
def transport (hD : IsOrientationPreserving S.surface.orientation X.orientation D) :
    DecoratedSurface r where
  surface := X
  lagrangian := S.lagrangian.comap (RealFirstCohomology.map ⟨D, D.continuous⟩)
  isLagrangian := by
    refine Submodule.ext fun u ↦ ?_
    have hto := fun v ↦ RealFirstCohomology.map_map_of_leftInverse
      (f := ⟨D.symm, D.symm.continuous⟩) (g := ⟨D, D.continuous⟩) D.apply_symm_apply v
    have hfrom := fun v ↦ RealFirstCohomology.map_map_of_leftInverse
      (f := ⟨D, D.continuous⟩) (g := ⟨D.symm, D.symm.continuous⟩) D.symm_apply_apply v
    constructor
    · intro h
      refine le_of_eq S.isLagrangian (x := RealFirstCohomology.map ⟨D, D.continuous⟩ u) fun v hv ↦
        ?_
      show S.surface.cupForm v _ = 0
      rw [← ClosedOrientedManifold.cupForm_map D hD, hto]
      exact h _ (show RealFirstCohomology.map _ _ ∈ S.lagrangian by rw [hfrom]; exact hv)
    · intro h v hv
      show X.cupForm v u = 0
      rw [← hto v, ← hto u, ClosedOrientedManifold.cupForm_map D hD]
      exact le_of_eq S.isLagrangian.symm h _ hv
  numComponents := S.numComponents
  basePoint := D ∘ S.basePoint
  bijective_component := by
    refine Bijective.comp ?_ S.bijective_component
      (g := D.continuous.connectedComponentsMap)
    refine bijective_iff_has_inverse.2 ⟨D.symm.continuous.connectedComponentsMap, ?_, ?_⟩ <;>
      intro c <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c <;>
      refine congrArg ConnectedComponents.mk ?_
    · exact D.symm_apply_apply x
    · exact D.apply_symm_apply x
  numPoints := S.numPoints
  point := S.transportPoint D
  vector_ne_zero i h := S.vector_ne_zero i
    ((bijective_differential (D.isLocalDiffeomorph (S.point i).proj) (by simp)).1
      (h.trans (map_zero (differential (𝓡 2) (𝓡 2) D (S.point i).proj)).symm))
  injective_point := D.injective.comp S.injective_point
  point_ne_basePoint i j h := S.point_ne_basePoint i j (D.injective h)
  sign := S.sign
  colour := S.colour
  omega := RelativeCohomologyOne.map (S.transportPunctured D) (S.mapsTo_transportPunctured D)
    S.omega
  omega_meridian i γ hγ := by
    rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
    refine S.omega_meridian i _ ((show D.symm (S.transportPoint D i).proj = (S.point i).proj from
      D.symm_apply_apply _) ▸ hγ.map_diffeomorph D.symm hD.symm_diffeomorph (fun y ↦ ?_)
        (S.transportPunctured D) fun _ ↦ rfl)
    rw [range_transportPoint]
    exact ⟨fun h ↦ ⟨_, h, D.apply_symm_apply _⟩, fun ⟨x, hx, e⟩ ↦ by
      show D.symm y ∈ S.points
      rwa [← e, D.symm_apply_apply]⟩

/-- A surface is relabelled to its decoration carried along a diffeomorphism. -/
def Relabelling.ofTransport (hD : IsOrientationPreserving S.surface.orientation X.orientation D) :
    Relabelling S (S.transport D hD) where
  toDiffeomorph := D
  preserves := hD
  pointEquiv := Equiv.refl _
  range_basePoint := (range_comp D S.basePoint).symm
  point_eq _ := rfl
  sign_eq _ := rfl
  colour_eq _ := rfl
  omega_eq _ h hg := RelativeCohomologyOne.map_congr (ContinuousMap.ext fun y ↦
    Subtype.ext (hg y)) h (S.mapsTo_transportPunctured D) S.omega
  lagrangian_eq := rfl

end DecoratedSurface

end Canon

end
