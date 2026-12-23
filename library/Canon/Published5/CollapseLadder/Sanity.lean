import Canon.Bordism.Higher.SubmanifoldSpace.Sanity
import Canon.Published5.CollapseLadder
import Canon.Published5.ManifoldDimension
import Canon.Published5.ManifoldSpectrum.Sanity
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Tests of the collapse maps on loop spaces

* A loop of affine planes goes to the loop of these planes, as manifolds with a constant structure;
  the base point goes to the empty manifold, and no other point does.
* Stabilisation turns a loop of planes `P` into the loop of the planes `P × {c}`.
* The maps of loop spaces form the map of sequences, and in the limit it is the map of infinite loop
  spaces.
* The maps are not constant up to homotopy: in the first place with `d`-planes the whole space `ℝ^d`
  goes to another component than the base point.
-/

namespace Published5.CollapseLadderSanity

open Bundle CategoryTheory CobordismProgram CobordismProgram.MadsenTillmann HigherBord Limits
  Opposite Set

/-- In `ℝ^d` a closed `d`-manifold other than the empty one cannot disappear. -/
theorem isClopen_empty {X F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {d : ℕ} :
    IsClopen ({.empty} : Set (ManifoldSpace F E d (EuclideanSpace ℝ (Fin d)))) := by
  let V := EuclideanSpace ℝ (Fin d)
  have hc : ({.empty} : Set (ManifoldSpace F E d V)) =
      ManifoldSpace.forget ⁻¹' {(.empty : ManifoldSpace F E d V).forget} :=
    ext fun M => ⟨fun h => congrArg ManifoldSpace.forget h,
      fun h => M.eq_empty (congrArg Subtype.val h)⟩
  have ho : ({.empty} : Set (ManifoldSpace F E d V)) = ManifoldSpace.forget ⁻¹'
      {M | Disjoint {(0 : V × V)} (tangentVectors M.1)} := by
    refine ext fun M => ⟨fun h => ?_, fun h => M.eq_empty
      ((M.eq_empty_or_eq_univ finrank_euclideanSpace_fin.le).resolve_right fun hM => ?_)⟩
    · obtain rfl := h
      exact disjoint_singleton_left.2 fun h => h.1
    · exact disjoint_singleton_left.1 h ⟨hM.ge trivial, zero_mem _⟩
  exact ⟨hc ▸ (@isClosed_singleton _ _ (SubmanifoldSpaceSanity.t1Space isOpen_univ) _).preimage
    ManifoldSpace.continuous_forget, ho ▸ (isOpen_setOf_tangentVectors_misses
      isCompact_singleton).preimage ManifoldSpace.continuous_forget⟩

open scoped Simplicial unitInterval

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  {k q : ℕ} {γ : loopStage (spectrumShift (madsenTillmann θ) k) q} {t : Fin q → I}

/-! ### The values -/

/-- Where a loop of planes has the value `(x, v)`, with a vector `v` of length less than one, the
loop of manifolds has the plane `θ x`, moved by the vector of `ℝ^(k+q)` for which `v` stands. -/
theorem mem_collapseLoops {p : Disc θ (k + q)} (h : γ.1 t = ThomSpace.mk θ p)
    {u : EuclideanSpace ℝ (Fin (k + q))} : u ∈ ((collapseLoops θ k q γ).1 t).manifold.1 ↔
      ‖p.1.2‖ < 1 ∧ u - ballPoint p.1.2 ∈ thetaPlane θ (k + q) p.1.1 := by
  rw [← mem_discManifold]
  exact (congrArg (fun z => u ∈ (thomManifold θ (k + q) z).manifold.1) h).to_iff

/-- The structure of the plane is constant: it sends a tangent vector to itself, over the point `x`
of `X`. -/
theorem incl_toFun {p : Disc θ (k + q)} (h : γ.1 t = ThomSpace.mk θ p)
    (z : tangentVectors ((collapseLoops θ k q γ).1 t).manifold.1) :
    TangentialFibre.incl (((collapseLoops θ k q γ).1 t).toFun z) =
      (p.1.1, ⇑(TopCat.finiteCoordinates (k + q) z.1.2)) := by
  generalize hM : (collapseLoops θ k q γ).1 t = M at z
  obtain rfl : M = discManifold θ (k + q) p :=
    hM.symm.trans (congrArg (thomManifold θ (k + q)) h)
  obtain ⟨-, _, h'⟩ := ManifoldSpace.mem_tangentVectors_of_translate z.2
  exact congrArg TangentialFibre.incl h'

/-- The loop of manifolds is empty where the loop of planes is at the base point, and only there. -/
theorem collapseLoops_eq_empty_iff :
    (collapseLoops θ k q γ).1 t = ManifoldSpace.empty ↔ γ.1 t = ThomSpace.base θ (k + q) := by
  refine ⟨fun h => ?_, fun h => congrArg (thomManifold θ (k + q)) h⟩
  obtain ⟨p | u, hp⟩ := Quot.exists_rep (γ.1 t)
  · refine hp.symm.trans (ThomSpace.mk_eq_base θ (p.2.2.2.antisymm (not_lt.1 fun hv => ?_)))
    have := (mem_collapseLoops hp.symm).2 ⟨hv, (sub_self (ballPoint p.1.2)).symm ▸ zero_mem _⟩
    rw [h] at this
    exact this
  · exact hp.symm

/-- The new loop has one more coordinate, and it moves the manifolds along one more axis: a loop of
planes `P` gives a loop of the planes `P × {c}`. -/
theorem mem_collapseLoops_succ (c : ℝ) (y : EuclideanSpace ℝ (Fin (k + (q + 1)))) :
    y ∈ ((collapseLoops θ k (q + 1) (loopStageSucc _ q γ)).1
        (Fin.cons (unitInterval.sigmoid c) t)).manifold.1 ↔
      WithLp.toLp 2 (fun i : Fin (k + q) => y i.castSucc) ∈
        ((collapseLoops θ k q γ).1 t).manifold.1 ∧ y (Fin.last (k + q)) = c := by
  have h := ConcreteCategory.congr_hom
    (loopStageMap_succ (spectrumShiftMap (spectrumCollapse θ) k) q) γ
  refine Iff.trans ?_ (ManifoldSpectrumSanity.mem_suspend_iff
    (M := (collapseLoops θ k q γ).1 t) (c := c) (y := y))
  exact (congrArg (fun γ => y ∈ (γ.1 (Fin.cons (unitInterval.sigmoid c) t)).manifold.1) h).to_iff

/-! ### The map of sequences -/

/-- The map of sequences consists of the maps of loop spaces. -/
theorem collapseLadder_app :
    (collapseLadder θ k).app q = TopCat.toSSet.map (collapseLoops θ k q) :=
  rfl

/-- In the limit the map of sequences is a map of infinite loop spaces. -/
theorem colimMap_collapseLadder : colimMap (collapseLadder θ k) =
    infiniteLoop.map (spectrumShiftMap (spectrumCollapse θ) k) :=
  rfl

/-- In the first place for `k = d` only the base point goes to the component of the empty
manifold. -/
theorem mapπ₀_eq_iff {v : ((loopSystem (spectrumShift (madsenTillmann θ) d)).obj 0) _⦋0⦌} :
    SSet.mapπ₀ ((collapseLadder θ d).app 0) (SSet.π₀.mk v) =
        SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm GenLoop.const) ↔
      v = TopCat.toSSetObj₀Equiv.symm GenLoop.const := by
  let e := TopCat.toSSetObj₀Equiv (X := loopStage (spectrumShift (madsenTillmann θ) d) 0)
  refine ⟨fun h => e.injective (GenLoop.ext _ _ fun t => ?_), fun h => ?_⟩
  · let Y := loopStage (spectrumShift (manifoldSpectrum (EuclideanSpace ℝ (Fin d))
      (TangentialFibre θ) d) d) 0
    have hc : Continuous fun δ : Y => δ.1 t :=
      (continuous_eval_const t).comp continuous_subtype_val
    have h1 : collapseLoops θ d 0 (e v) ∈ pathComponent (GenLoop.const : Y) := by
      rw [← ZerothHomotopy.preimage_singleton_eq_pathComponent]
      exact congrArg TopCat.zerothHomotopyEquiv.symm h
    exact collapseLoops_eq_empty_iff.1 ((isClopen_empty.preimage hc).connectedComponent_subset
      (x := GenLoop.const) rfl (pathComponent_subset_component _ h1))
  · rw [h]
    exact congrArg SSet.π₀.mk (TopCat.toSSetObj₀Equiv.injective (GenLoop.ext _ _ fun t => rfl))

end Published5.CollapseLadderSanity
