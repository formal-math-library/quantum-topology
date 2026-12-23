import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBall

/-!
# The ball as a state and as a test of the empty surface with a sphere

A decorated surface is relabelled as its union with an empty surface on the left. So the ball
with one arc is a state of the empty surface union `Ŝ₀`, and read backwards a test of it.

## Main definitions

* `Canon.DecoratedSurface.Relabelling.emptySum`;
* `Canon.BallArc.state r`, `Canon.BallArc.test r`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

variable (S : DecoratedSurface r)

/-- A surface is relabelled as its union with an empty one by a diffeomorphism onto the second
part. -/
def Relabelling.emptySum (A : DecoratedSurface r) [IsEmpty A.surface.carrier]
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (A.disjointUnion S).surface.carrier)
    (hf : IsOrientationPreserving S.surface.orientation (A.disjointUnion S).surface.orientation f)
    (h : ∀ x, f x = Sum.inr x) : Relabelling S (A.disjointUnion S) where
  toDiffeomorph := f
  preserves := hf
  pointEquiv :=
    have : IsEmpty (Fin A.numPoints) := Function.isEmpty fun i ↦ (A.point i).proj
    (Equiv.emptySum (Fin A.numPoints) (Fin S.numPoints)).symm.trans finSumFinEquiv
  range_basePoint := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨finSumFinEquiv (Sum.inr i), ?_⟩
      show Sum.map _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
      rw [Equiv.symm_apply_apply, h]
      rfl
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      rcases j with j | j
      · exact isEmptyElim (A.basePoint j)
      refine ⟨_, ⟨j, rfl⟩, (h _).trans ?_⟩
      show _ = Sum.map _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))
      rw [Equiv.symm_apply_apply]
      rfl
  point_eq p := by
    show A.sumPoint S (finSumFinEquiv (Sum.inr p)) = _
    rw [sumPoint, Equiv.symm_apply_apply, show ⇑f = Sum.inr from funext h]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 2)) _).symm
  sign_eq p := by
    show Sum.elim A.sign S.sign
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr p))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  colour_eq p := by
    show Sum.elim A.colour S.colour
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr p))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  omega_eq g hg hgv := by
    have : IsEmpty A.Punctured :=
      ⟨fun x ↦ isEmptyElim x.1⟩
    let k : C(A.Punctured ⊕ S.Punctured, S.Punctured) :=
      ⟨Sum.elim isEmptyElim id, continuous_sum_dom.2
        ⟨continuous_of_discreteTopology, continuous_id⟩⟩
    have hk : MapsTo k (Sum.elim (· ∈ A.baseSet) (· ∈ S.baseSet))
        S.baseSet := by
      rintro (x | x) hx
      exacts [isEmptyElim x, hx]
    have hsum : RelativeCohomologyOne.map k hk S.omega =
        RelativeCohomologyOne.sum A.omega S.omega := by
      obtain ⟨c, hc⟩ := RelativeCohomologyOne.mk_surjective S.omega
      obtain ⟨d, hd⟩ :=
        RelativeCohomologyOne.mk_surjective A.omega
      rw [← hc, ← hd]
      refine congrArg RelativeCohomologyOne.mk (Subtype.ext (funext fun σ ↦ ?_))
      rcases RelativeCohomologyOne.exists_comp_eq σ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
      · exact isEmptyElim (τ (stdSimplex.vertex 0))
      · exact (RelativeCohomologyOne.sumCochain_inr d.1 c.1 τ).symm
    show _ = RelativeCohomologyOne.map _ _ _
    rw [← hsum]
    refine (RelativeCohomologyOne.map_congr (g := k.comp (A.puncturedSplit S))
      (ContinuousMap.ext fun y ↦ Subtype.ext ?_) _ (hk.comp (A.mapsTo_puncturedSplit S)) _).trans
        (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    obtain ⟨(x | x), hx⟩ := y
    · exact False.elim (IsEmpty.false (α := A.surface.carrier) x)
    · exact (hgv _).trans ((congrArg f.symm (h x).symm).trans (f.symm_apply_apply x))
  lagrangian_eq := by
    have hA : A.lagrangian = ⊤ :=
      eq_top_iff.2 fun u _ ↦ Subsingleton.elim (0 : RealFirstCohomology A.surface.carrier) u ▸
        A.lagrangian.zero_mem
    show A.lagrangian.comap _ ⊓ _ = _
    rw [hA, Submodule.comap_top, top_inf_eq,
      show (⟨f, f.continuous⟩ : C(_, _)) = ⟨Sum.inr, continuous_inr⟩ from ContinuousMap.ext h]
    rfl

end DecoratedSurface

namespace BallArc

open DecoratedSurface (gradingSphere)

variable (r) (f : (gradingSphere r 0).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    ((DecoratedSurface.empty r).disjointUnion (gradingSphere r 0)).surface.carrier)
  (hf : IsOrientationPreserving (gradingSphere r 0).surface.orientation
    ((DecoratedSurface.empty r).disjointUnion (gradingSphere r 0)).surface.orientation f)
  (h : ∀ x, f x = Sum.inr x)

/-- The ball as a state of the empty surface union `Ŝ₀`. -/
def state : DecoratedCobordism (DecoratedSurface.empty r)
    ((DecoratedSurface.empty r).disjointUnion (gradingSphere r 0)) :=
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  (cobordism r).relabel (DecoratedSurface.Relabelling.emptySum _ _ f hf h)

/-- Every component of the ball meets the sphere. -/
theorem state_components (x : (state r f hf h).Carrier) :
    ¬ Disjoint (connectedComponent x) (state r f hf h).bordism.outBoundary := by
  have : PreconnectedSpace (state r f hf h).Carrier :=
    Subtype.preconnectedSpace
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  rw [PreconnectedSpace.connectedComponent_eq_univ, Set.univ_disjoint]
  exact (range_nonempty_iff_nonempty.2 ⟨f SphereCurves.southPole⟩).ne_empty

/-- The ball backwards, a test of the empty surface union `Ŝ₀`. -/
def test : DecoratedCobordism ((DecoratedSurface.empty r).disjointUnion (gradingSphere r 0))
    (DecoratedSurface.empty r) :=
  (state r f hf h).reverse rfl (state_components r f hf h)

end BallArc

end Canon

end
