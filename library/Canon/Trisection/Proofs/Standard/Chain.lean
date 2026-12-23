/-
Stages of stabilisation of a side with cut systems and framed curves.
-/
import Canon.Trisection.Proofs.Standard.Stabilise

/-!
# Stages of stabilisation

A stage is a side of a splitting with a positive collar, two maximal cut systems of its surface
bounding discs on either side, and further curves on the surface.  Along a chain of bends a stage
is followed by stages one genus up, in which everything is lifted; flows carry stages along.  A
value of the manifold with the framed further curves passes from each stage to the next.

## Main definitions and results

* `HandleCalculus.Standard.Stage`, `HandleCalculus.Standard.Stage.LiftsTo`.
* `HandleCalculus.Standard.Stage.exists_of_bends`: a property kept by lifts holds along bends.
* `HandleCalculus.Standard.Stage.carriesValues_of_liftsTo`: values pass to the lift.
* `HandleCalculus.Standard.Stage.move`: a stage carried by flows.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Bridge.Stable

/-- A side of a splitting of genus `g` with a positive collar, two maximal cut systems bounding
discs on either side and `m` further curves on the surface. -/
structure Stage (M : ClosedOrientedManifold 3) (m g : ℕ) where
  /-- The side. -/
  side : Set M.carrier
  /-- A node whose lower side flows move to the side. -/
  node : SplittingNode M
  /-- The node has the genus of the stage. -/
  node_genus : node.genus = g
  /-- The lower side of the node is moved to the side. -/
  movable : IsFlowMovable 3 node.middle.lowSide side
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  /-- The surface is connected. -/
  connectedSpace : ConnectedSpace surface.carrier
  /-- The collar. -/
  collar : surface.carrier × ℝ → M.carrier
  /-- It is a collar of the side. -/
  isSideCollar : IsSideCollar collar side
  /-- It is positive. -/
  isOrientationPreserving : IsOrientationPreserving
    (surface.orientation.prod ManifoldOrientation.real) M.orientation collar
  /-- The system bounding discs in the side. -/
  left : CutVertex g surface.carrier
  /-- The system bounding discs outside the side. -/
  right : CutVertex g surface.carrier
  /-- The discs in the side. -/
  left_disc : ∀ i, BoundsSmoothDiscIn side ((fun p => collar (p, 0)) '' (left.curve i).range)
  /-- The discs outside the side. -/
  right_disc : ∀ i,
    BoundsSmoothDiscIn (closure side)ᶜ ((fun p => collar (p, 0)) '' (right.curve i).range)
  /-- The further curves. -/
  curve : Fin m → SimpleClosedCurve (𝓡 2) surface.carrier

instance {M : ClosedOrientedManifold 3} {m g : ℕ} (σ : Stage M m g) :
    ConnectedSpace σ.surface.carrier :=
  σ.connectedSpace

namespace Stage

variable {M : ClosedOrientedManifold 3} {m g : ℕ}

/-- The further curves framed by the collar. -/
def bands (σ : Stage M m g) (i : Fin m) : ℝ → TangentBundle (𝓡 3) M.carrier :=
  surfaceBand σ.collar (σ.curve i)

/-- The stage `τ` is a lift of the stage `σ` along a bend. -/
def LiftsTo (σ : Stage M m g) (τ : Stage M m (g + 1)) : Prop :=
  ∃ f O, IsBendLift σ.collar τ.collar σ.left σ.right τ.left τ.right f O ∧
    ∀ i, (σ.curve i).range ⊆ O ∧ ∀ t, τ.curve i t = f (σ.curve i t)

/-- A bend of the side of a stage has a lift. -/
theorem exists_liftsTo [ConnectedSpace M.carrier] (σ : Stage M m g) {V : Set M.carrier}
    (hb : IsBend σ.side V) : ∃ τ : Stage M m (g + 1), τ.side = V ∧ σ.LiftsTo τ := by
  obtain ⟨N', S', C', x', y', f, O, hg', hm, hcon, hC', hC'o, hx', hy', hlift, hγ⟩ :=
    exists_bendLift σ.node_genus σ.movable hb σ.isSideCollar σ.isOrientationPreserving σ.left
      σ.right σ.left_disc σ.right_disc σ.curve
  choose γ' hγ' using fun i => hlift.exists_curve (σ.curve i) (hγ i)
  exact ⟨⟨V, N', hg', hm, S', hcon, C', hC', hC'o, x', y', hx', hy', γ'⟩, rfl, f, O, hlift,
    fun i => ⟨hγ i, hγ' i⟩⟩

/-- A property of stages which passes to lifts holds for some stage at the end of bends. -/
theorem exists_of_bends [ConnectedSpace M.carrier] {P : ∀ {g : ℕ}, Stage M m g → Prop}
    (hP : ∀ {g : ℕ} (σ : Stage M m g) (τ : Stage M m (g + 1)), σ.LiftsTo τ → P σ → P τ)
    (σ : Stage M m g) (hσ : P σ) {W : Set M.carrier}
    (h : Relation.ReflTransGen IsBend σ.side W) :
    ∃ (n : ℕ) (τ : Stage M m (g + n)), τ.side = W ∧ P τ := by
  induction h with
  | refl => exact ⟨0, σ, rfl, hσ⟩
  | tail _ hb ih =>
    obtain ⟨n, τ, rfl, hτ⟩ := ih
    obtain ⟨τ', hτ's, hl⟩ := τ.exists_liftsTo hb
    exact ⟨n + 1, τ', hτ's, hP τ τ' hl hτ⟩

/-- A stage carried by a diffeomorphism to the place where flows move its side. -/
def move (σ : Stage M m g) (e : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (he : IsCompactlyIsotopicToId (𝓡 3) e) {V : Set M.carrier} (hV : e '' σ.side = V)
    (h : IsFlowMovable 3 σ.side V) : Stage M m g where
  side := V
  node := σ.node
  node_genus := σ.node_genus
  movable := σ.movable.trans h
  surface := σ.surface
  connectedSpace := σ.connectedSpace
  collar := e ∘ σ.collar
  isSideCollar := hV ▸ σ.isSideCollar.image e
  isOrientationPreserving := IsOrientationPreserving.comp he.isOrientationPreserving
    σ.isOrientationPreserving (e.mdifferentiable (by simp))
    (σ.isSideCollar.isLocalDiffeomorph.mdifferentiable (by simp))
  left := σ.left
  right := σ.right
  left_disc i := by
    have := (σ.left_disc i).image_of_isLocalDiffeomorph e.isLocalDiffeomorph e.injective
    rwa [hV, image_image] at this
  right_disc i := by
    have := (σ.right_disc i).image_of_isLocalDiffeomorph e.isLocalDiffeomorph e.injective
    rwa [show e '' (closure σ.side)ᶜ = (closure V)ᶜ from (image_compl_eq e.bijective).trans
      (congrArg (fun s => sᶜ) ((e.toHomeomorph.image_closure σ.side).trans
        (congrArg closure hV))), image_image] at this
  curve := σ.curve

section Values

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- The manifold with the framed curves `T` has the values of that with those of the stage. -/
def CarriesValues (T : Fin m → ℝ → TangentBundle (𝓡 3) M.carrier) (σ : Stage M m g) : Prop :=
  ∀ (W : Fin m → SimpleClass C → k) (z : k), HasPairValue M T W z ↔ HasPairValue M σ.bands W z

variable {k C} {T : Fin m → ℝ → TangentBundle (𝓡 3) M.carrier}

/-- A positive diffeomorphism carrying the framed curves of one family to those of another keeps
the values both ways. -/
theorem hasPairValue_iff_of_carry (D : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hD : IsOrientationPreserving M.orientation M.orientation D)
    {T T' : Fin m → ℝ → TangentBundle (𝓡 3) M.carrier}
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 3) D (T i t) = T' i t) (W : Fin m → SimpleClass C → k)
    (z : k) : HasPairValue M T W z ↔ HasPairValue M T' W z := by
  refine ⟨fun h => h.map D (fun p => (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (hD p))
    hT, fun h => h.map D.symm
      (fun p => (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (hD.symm_diffeomorph p))
      fun i t => ?_⟩
  rw [← hT, ← tangentMap_comp_at _ (D.symm.mdifferentiable (by simp) _)
    (D.mdifferentiable (by simp) _), show D.symm ∘ D = id from funext D.symm_apply_apply,
    tangentMap_id]
  rfl

/-- Values pass to a lift. -/
theorem carriesValues_of_liftsTo {σ : Stage M m g} {τ : Stage M m (g + 1)} (hl : σ.LiftsTo τ)
    (hσ : σ.CarriesValues k C T) : τ.CarriesValues k C T := by
  obtain ⟨f, O, hlift, hf⟩ := hl
  obtain ⟨D, hD, hband⟩ := hlift.exists_carry_band σ.isSideCollar.isLocalDiffeomorph
    τ.isSideCollar.isLocalDiffeomorph
  refine fun W z => (hσ W z).trans (hasPairValue_iff_of_carry D hD (fun i t => ?_) W z)
  refine (hband _ (hf i).1 t).trans ?_
  rw [show f ∘ (σ.curve i).toFun = (τ.curve i).toFun from funext fun u => ((hf i).2 u).symm]
  rfl

/-- Values pass along a move. -/
theorem carriesValues_move {σ : Stage M m g} (e : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (he : IsCompactlyIsotopicToId (𝓡 3) e) {V : Set M.carrier} (hV : e '' σ.side = V)
    (h : IsFlowMovable 3 σ.side V) (hσ : σ.CarriesValues k C T) :
    (σ.move e he hV h).CarriesValues k C T :=
  fun W z => (hσ W z).trans (hasPairValue_iff_of_carry e he.isOrientationPreserving (fun i t =>
    (tangentMap_comp_at _ ((e.mdifferentiable (by simp)) _)
      ((σ.isSideCollar.isLocalDiffeomorph.mdifferentiable (by simp)) _)).symm) W z)

end Values

end Stage

end HandleCalculus.Standard

end
