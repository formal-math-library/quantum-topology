import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Moves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Shear

/-!
# Moving coloured graphs by maps of the plane

An injective continuous map of the plane that preserves orientation, keeps the part in which the
graphs lie and fixes the boundary points carries coloured graphs to coloured graphs; a family of
such maps that starts at the identity is an isotopy.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

/-- A map of the plane that keeps the set `U`, fixes the points of `Q` and is an
orientation-preserving embedding. -/
structure IsPlaneMove (U Q : Set ℂ) (Φ : ℂ → ℂ) : Prop where
  /-- It is continuous. -/
  continuous : Continuous Φ
  /-- It is injective. -/
  injective : Injective Φ
  /-- It keeps `U`. -/
  mapsTo : MapsTo Φ U U
  /-- It fixes `Q`. -/
  fixes : ∀ z ∈ Q, Φ z = z
  /-- It preserves orientation. -/
  positive : ∀ p, IsPlaneOrientationPreservingAt Φ p

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {U : Set ℂ} {B : BoundaryValue ℂ C} (G : ColouredGraph SurfaceOrientation.plane U B)
  {Φ : ℂ → ℂ}

/-- A move of the plane is a move of the plane as an oriented surface. -/
theorem IsPlaneMove.isMove {Q : Set ℂ} (hΦ : IsPlaneMove U Q Φ) :
    IsMove SurfaceOrientation.plane U Q Φ where
  continuous := hΦ.continuous
  injective := hΦ.injective
  mapsTo := hΦ.mapsTo
  mapsTo_interior _ _ := (SurfaceOrientation.isPositiveAt_plane (by fun_prop)
    (isPlaneOrientationPreservingAt_id _)).1
  fixes := hΦ.fixes
  positive _ _ hp :=
    (SurfaceOrientation.isPositiveAt_plane hΦ.continuous.continuousAt (hΦ.positive _)).comp
      hp.preserves hp.2.1 Filter.univ_mem hΦ.continuous.continuousOn hΦ.injective.injOn

/-- A graph in the plane moved by a map. -/
def ColouredGraph.mapPlane (hΦ : IsPlaneMove U (range B.point) Φ) :
    ColouredGraph SurfaceOrientation.plane U B :=
  G.mapMove hΦ.isMove

/-- A family of moves that starts at the identity carries a graph by an isotopy. -/
theorem ColouredGraph.isIsotopic_mapPlane (H : ℝ → ℂ → ℂ)
    (hc : Continuous fun x : ℝ × ℂ => H x.1 x.2)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, IsPlaneMove U (range B.point) (H t))
    (h0 : ∀ z, H 0 z = z) (h1 : ∀ z, H 1 z = Φ z) (hΦ : IsPlaneMove U (range B.point) Φ) :
    G.IsIsotopic (G.mapPlane hΦ) := by
  refine ⟨fun t v => H t (G.vertex v), fun t e s => H t (G.edge e s), fun v => ?_, fun e => ?_,
    ⟨funext fun v => h0 _, funext fun e => funext fun s => h0 _⟩,
    fun t ht => ⟨G.mapPlane (hH t ht), rfl⟩, ?_⟩
  · have hg : Continuous fun t : ℝ => (t, G.vertex v) := continuous_id.prodMk continuous_const
    exact (hc.comp hg).continuousOn
  · exact hc.comp_continuousOn (f := fun y : ℝ × ℝ => (y.1, G.edge e y.2))
      (continuous_fst.continuousOn.prodMk
        ((G.continuousOn_edge e).comp continuous_snd.continuousOn fun y hy => hy.2))
  · simp only [h1]
    rfl

end Canon.StringNet
