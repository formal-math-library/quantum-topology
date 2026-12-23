import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Published5.ManifoldContinuity
import Canon.Published5.ManifoldFamily

/-!
# The planes of a tangential structure as closed manifolds

A tangential structure `θ : X → BO(d)` assigns to a point `x` of `X` a `d`-plane of `ℝ^∞`. If this
plane lies in `ℝ^n`, it is a closed manifold there, with a `θ`-structure that is constant at `x`.
These manifolds depend continuously on `x`.

## Main definitions

* `Published5.planeManifold θ n x`: the plane `θ x` as a closed manifold with a `θ`-structure.
-/

open Bundle CobordismProgram CobordismProgram.MadsenTillmann Filter HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace Published5

/-- A linear subspace of dimension `d` is a closed submanifold. -/
def submoduleManifold {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {d : ℕ} (L : Submodule ℝ V) (hL : Module.finrank ℝ L = d) :
    ClosedSubmanifold (univ : Set V) d :=
  ⟨L, subset_univ _, by simpa using L.closed_of_finiteDimensional.closure_eq.le, fun x _ => by
    let e : (V ⧸ L) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (V ⧸ L)) → ℝ) :=
      LinearEquiv.ofFinrankEq _ _ (by simp)
    let F : V →L[ℝ] (Fin (Module.finrank ℝ (V ⧸ L)) → ℝ) :=
      LinearMap.toContinuousLinearMap (e.toLinearMap.comp L.mkQ)
    refine ⟨_, F, hL ▸ L.finrank_quotient_add_finrank, F.contDiff, ?_, univ, isOpen_univ, trivial,
      ?_⟩
    · rw [F.fderiv]
      exact e.surjective.comp L.mkQ_surjective
    · ext y
      simp [F]⟩

/-- The tangent vectors of a linear subspace are the pairs of its points. -/
theorem mem_tangentVectors_coe {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℝ V} {q : V × V} :
    q ∈ tangentVectors (L : Set V) ↔ q.1 ∈ L ∧ q.2 ∈ L :=
  and_congr_right fun h => by
    rw [tangentSpace_coe_of_closedComplemented (Submodule.ClosedComplemented.of_finiteDimensional L)
      h]

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (n : ℕ)

/-- The plane `θ x` as a subspace of `ℝ^n`. -/
def thetaPlane (x : X) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (θ x).1.comap (TopCat.finiteCoordinates n)

/-- A plane contained in `ℝ^n` has dimension `d`. -/
theorem finrank_thetaPlane {x : X} (hx : x ∈ stage θ n) :
    Module.finrank ℝ (thetaPlane θ n x) = d :=
  (Submodule.comap_equiv_self_of_inj_of_le
    (TopCat.finiteCoordinates_injective n) hx).finrank_eq.trans
    (Module.finrank_eq_of_rank_eq (θ x).2)

/-- The plane `θ x` as a closed manifold in `ℝ^n` with a `θ`-structure: at each of its points a
vector of the plane is sent to itself, as a vector of the fibre of `θ^*γ_d` over `x`. -/
def planeManifold (x : stage θ n) :
    ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (EuclideanSpace ℝ (Fin n)) where
  manifold := submoduleManifold (thetaPlane θ n x) (finrank_thetaPlane θ n x.2)
  toFun q := ⟨x, ⟨TopCat.finiteCoordinates n q.1.2, (mem_tangentVectors_coe.1 q.2).2⟩⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_const.prodMk (continuous_pi fun i => by
    simp only [TangentialFibre.vec, TopCat.finiteCoordinates_apply]
    split_ifs <;> fun_prop))
  exists_linearEquiv y := by
    have h :
        tangentSpace (thetaPlane θ n x : Set (EuclideanSpace ℝ (Fin n))) y = thetaPlane θ n x :=
      tangentSpace_coe_of_closedComplemented (.of_finiteDimensional _) y.2
    exact ⟨x, (LinearEquiv.ofEq _ _ h).trans (Submodule.comap_equiv_self_of_inj_of_le
      (TopCat.finiteCoordinates_injective n) x.2), fun v => rfl⟩

/-- The planes in `ℝ^n` depend continuously on the point of `X`. -/
theorem continuous_planeManifold : Continuous (planeManifold θ n) := by
  refine ManifoldSpace.continuous_iff.2 ⟨continuous_iff_continuousAt.2 fun x₀ => ?_, ?_⟩
  · obtain ⟨m, b, hb⟩ := Theta.exists_mem_chartSet (θ x₀)
    -- the projections onto the planes along the orthogonal complement of the frame `b`
    let l : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap
      ((Theta.pairingFinsupp b).comp (TopCat.finiteCoordinates n))
    let v : stage θ n → (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun x c =>
      WithLp.toLp 2 fun i => Theta.chartLift b (θ x) c i
    let Λ : stage θ n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
      ∑ i, ((ContinuousLinearMap.proj i).comp l).smulRight (v x (Pi.single i 1))
    have hv : ∀ (x : stage θ n) (h : θ x ∈ Theta.chartSet b) c,
        TopCat.finiteCoordinates n (v x c) = (Theta.chartLiftLinear b (θ x) h c).1 := by
      intro x h c
      obtain ⟨u, hu⟩ := x.2 (Theta.chartLiftLinear b (θ x) h c).2
      rw [← hu]
      congr 1
      ext i
      simp only [v, Theta.chartLift, dif_pos h, ← hu, TopCat.finiteCoordinates_apply, i.2, dif_pos]
    have hΛ : ∀ x u, Λ x u = v x (l u) := by
      intro x u
      ext i
      simp only [v, Λ]
      rw [Theta.chartLift_eq_sum]
      simp
    have hl : ∀ x : stage θ n, θ x ∈ Theta.chartSet b → ∀ u, l (Λ x u) = l u := fun x h u => by
      rw [hΛ]
      change Theta.pairingFinsupp b (TopCat.finiteCoordinates n (v x (l u))) = l u
      rw [hv x h]
      exact (LinearEquiv.ofBijective _ h).apply_symm_apply (l u)
    have hev : ∀ᶠ x : stage θ n in 𝓝 x₀, θ x ∈ Theta.chartSet b :=
      (θ.continuous.comp continuous_subtype_val).continuousAt.eventually
        ((Theta.isOpen_chartSet b).mem_nhds hb)
    refine continuousAt_of_projection (Λ := Λ) ?_ (hev.mono fun x h u =>
      ⟨by rw [hΛ x, hl x₀ hb, ← hΛ x], by rw [hΛ x₀, hl x h, ← hΛ x₀]⟩) (hev.mono fun x h u => ?_)
    · refine tendsto_finsetSum _ fun i _ => ?_
      refine ((ContinuousLinearMap.smulRightL ℝ _ _ _).continuous.tendsto _).comp ?_
      refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun m => ?_)
      have h1 : ContinuousAt (fun x : X × EuclideanSpace ℝ (Fin d) =>
          Theta.chartLift b (θ x.1) x.2.ofLp) (x₀, WithLp.toLp 2 (Pi.single i 1)) :=
        (TangentialFibre.continuousOn_chartLift_comp θ b).continuousAt (prod_mem_nhds
          (((Theta.isOpen_chartSet b).preimage θ.continuous).mem_nhds hb) univ_mem)
      exact (tendsto_pi_nhds.1 (h1.comp (f := fun x : stage θ n => (x.1, _))
        (continuous_subtype_val.continuousAt.prodMk continuousAt_const)) m)
    · change TopCat.finiteCoordinates n u ∈ (θ x).1 ↔ _
      rw [hΛ, ← (TopCat.finiteCoordinates_injective n).eq_iff, hv x h]
      refine ⟨fun hu => ?_, fun hu => hu ▸ Subtype.prop _⟩
      exact congrArg Subtype.val ((LinearEquiv.ofBijective _ h).symm_apply_apply ⟨_, hu⟩)
  · refine continuous_induced_rng.2 (Continuous.prodMk ?_ (continuous_pi fun i => ?_))
    · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    · simp only [planeManifold, TangentialFibre.vec, TopCat.finiteCoordinates_apply]
      split_ifs <;> fun_prop

end Published5
