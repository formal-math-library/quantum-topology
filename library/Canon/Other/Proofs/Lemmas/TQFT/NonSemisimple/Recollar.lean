import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion

/-!
# Other collars of a decorated cobordism

A decorated cobordism with other collars of the same parametrised boundary is diffeomorphic to
it by the identity.

## Main definitions

* `Canon.Bordism.AreCollars`, `Canon.Bordism.withCollars`;
* `Canon.DecoratedCobordism.withCollars`.

## Main results

* `Canon.DecoratedCobordism.isDiffeomorphic_withCollars`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- Collars of the two parts of the boundary of `W`, with the parametrisations it has. -/
structure AreCollars (W : Bordism X Y) (cI : X.Collar → W.carrier) (cO : Y.Collar → W.carrier) :
    Prop where
  isOpenEmbedding_left : IsOpenEmbedding cI
  isOpenEmbedding_right : IsOpenEmbedding cO
  isLocalDiffeomorph_left : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ cI
  isLocalDiffeomorph_right : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ cO
  isOrientationPreserving : IsOrientationPreserving X.collarOrientation W.orientation cI
  isOrientationReversing : IsOrientationReversing Y.collarOrientation W.orientation cO
  disjoint : Disjoint (range cI) (range cO)
  inFace_eq : ∀ x, cI (x, 0) = W.inFace x
  outFace_eq : ∀ y, cO (y, 0) = W.outFace y

variable {W : Bordism X Y} {cI : X.Collar → W.carrier} {cO : Y.Collar → W.carrier}

/-- The bordism with these collars. -/
@[reducible]
def withCollars (h : W.AreCollars cI cO) : Bordism X Y where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := cI
  outCollar := cO
  isOpenEmbedding_inCollar := h.isOpenEmbedding_left
  isOpenEmbedding_outCollar := h.isOpenEmbedding_right
  isLocalDiffeomorph_inCollar := h.isLocalDiffeomorph_left
  isLocalDiffeomorph_outCollar := h.isLocalDiffeomorph_right
  isOrientationPreserving_inCollar := h.isOrientationPreserving
  isOrientationReversing_outCollar := h.isOrientationReversing
  disjoint_collars := h.disjoint
  boundary_eq := by
    have hi : cI '' {p | p.2 = 0} = W.inCollar '' {p | p.2 = 0} :=
      image_congr fun p (hp : p.2 = 0) ↦ by
        rw [← Prod.mk.eta (p := p), hp]
        exact h.inFace_eq p.1
    have ho : cO '' {p | p.2 = 0} = W.outCollar '' {p | p.2 = 0} :=
      image_congr fun p (hp : p.2 = 0) ↦ by
        rw [← Prod.mk.eta (p := p), hp]
        exact h.outFace_eq p.1
    rw [hi, ho]
    exact W.boundary_eq

lemma inFace_withCollars (h : W.AreCollars cI cO) : (withCollars h).inFace = W.inFace :=
  funext h.inFace_eq

lemma outFace_withCollars (h : W.AreCollars cI cO) : (withCollars h).outFace = W.outFace :=
  funext h.outFace_eq

end Bordism

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r} (W : DecoratedCobordism R S)
  {cI : R.surface.Collar → W.Carrier} {cO : S.surface.Collar → W.Carrier}

private lemma mapsTo_basePoints (h : W.bordism.AreCollars cI cO) :
    MapsTo (ContinuousMap.id W.Complement)
      (Subtype.val ⁻¹' ((Bordism.withCollars h).inFace '' range R.basePoint ∪
        (Bordism.withCollars h).outFace '' range S.basePoint))
      (Subtype.val ⁻¹' W.basePoints) := fun p hp ↦ by
  rw [Bordism.inFace_withCollars, Bordism.outFace_withCollars] at hp
  exact hp

/-- The decorated cobordism with other collars of the same parametrised boundary. -/
@[reducible]
def withCollars (h : W.bordism.AreCollars cI cO) : DecoratedCobordism R S where
  bordism := Bordism.withCollars h
  weight := W.weight
  graph := W.graph
  endEquiv := W.endEquiv
  isMarkedEnd := by
    rw [Bordism.inFace_withCollars, Bordism.outFace_withCollars]
    exact W.isMarkedEnd
  image_inter_boundary := by
    rw [Bordism.inFace_withCollars, Bordism.outFace_withCollars]
    exact W.image_inter_boundary
  omega := RelativeCohomologyOne.map (ContinuousMap.id W.Complement) (mapsTo_basePoints W h)
    W.omega
  omega_inFace f hm hf := by
    rw [RelativeCohomologyOne.map_map]
    exact W.omega_inFace _ _ fun x ↦ (hf x).trans (h.inFace_eq _)
  omega_outFace f hm hf := by
    rw [RelativeCohomologyOne.map_map]
    exact W.omega_outFace _ _ fun y ↦ (hf y).trans (h.outFace_eq _)
  omega_meridian e γ hγ := by
    rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
    exact W.omega_meridian e γ hγ
  admissible x hx := by
    have hx' : Disjoint (connectedComponent x) W.bordism.inBoundary := by
      show Disjoint _ (range W.bordism.inFace)
      rw [← Bordism.inFace_withCollars h]
      exact hx
    refine (W.admissible x hx').imp_right fun ⟨γ, hγ, hm⟩ ↦ ⟨γ, hγ, fun m ↦ ?_⟩
    rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
    exact hm m

/-- Changing the collars keeps the diffeomorphism class. -/
theorem isDiffeomorphic_withCollars (h : W.bordism.AreCollars cI cO) :
    W.IsDiffeomorphic (W.withCollars h) := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
    fun x ↦ (h.inFace_eq x).symm, fun y ↦ (h.outFace_eq y).symm, W.graph.isCarriedBy_id,
    ContinuousMap.id _, fun p hp ↦ ?_, fun _ ↦ rfl, ?_⟩
  · show (p : W.Carrier) ∈ (W.withCollars h).basePoints
    rw [show (W.withCollars h).basePoints = W.basePoints by
      show _ ∪ _ = _
      rw [Bordism.inFace_withCollars h, Bordism.outFace_withCollars h]]
    exact hp
  · show RelativeCohomologyOne.map _ _
      (RelativeCohomologyOne.map (ContinuousMap.id W.Complement) (mapsTo_basePoints W h) W.omega) =
        W.omega
    exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_congr (g := ContinuousMap.id _) (ContinuousMap.ext fun _ ↦ rfl)
        _ (mapsTo_id _) _).trans (RelativeCohomologyOne.map_id _))

end DecoratedCobordism

end Canon
