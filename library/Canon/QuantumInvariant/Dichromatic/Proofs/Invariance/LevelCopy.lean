/-
Copies of the level of a node and the framed circles of its tubes.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.CoreBand
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node

/-!
# Copies of a level

A node of an oriented four-manifold has as its level a closed three-manifold, oriented as the
boundary of the lower side, and in it the framed attaching circles of the 2-handles.

## Main definitions

* `HandleCalculus.IsLevelCopy`: a three-manifold is the oriented level of a node.
* `HandleCalculus.nodeBand`: the framed circle of a tube of a node.

## Main results

* `HandleCalculus.IsLevelCopy.bijective_mfderiv`: maps into a copy with bijective differential.
* `HandleCalculus.IsLevelCopy.band_eq`: the framed circle of a node seen in a copy of its level.
-/

noncomputable section

open Function Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The manifold `Y` with the map `j` is the level of the node `N`, oriented as the boundary of
the lower side: a vector along which the cut grows comes first. -/
def IsLevelCopy (N : Cerf.Node M) (o : Manifold.Orientation (𝓡 4) M)
    (Y : ClosedOrientedManifold 3) (j : Y.carrier → M) : Prop :=
  ContMDiff (𝓡 3) (𝓡 4) ∞ j ∧ Topology.IsEmbedding j ∧ Set.range j = N.level ∧
    (∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡 4) j y)) ∧
    ∃ h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)),
      ∀ (y : Y.carrier)
        (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y))
        (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡 4) (j y))),
        (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y) (c (Fin.cast h 0)) →
          (∀ i, c (Fin.cast h i.succ) = mfderiv (𝓡 3) (𝓡 4) j y (b i)) →
            (b.orientation = (Manifold.Orientation.ofOther Y.orientation).toFun y ↔
              c.orientation = o.toFun (j y))

/-- The core of the tube `i` of a node, of period one, with the framing direction of the tube. -/
def nodeBand (N : Cerf.Node M) (i : Fin N.count) (t : ℝ) : TangentBundle (𝓡 4) M :=
  ⟨N.tube i (2 * Real.pi * t, 0),
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube i) (2 * Real.pi * t, 0) ((0 : ℝ), (1 : ℂ))⟩

/-- A smooth map of a manifold carries the framed core of tubes. -/
theorem tangentMap_coreBand {Y : ClosedOrientedManifold 3} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {m : ℕ}
    {S : Fin m → ℝ × ℂ → Y.carrier} (hS : Cerf.IsTubes S) {g : Y.carrier → X}
    (hg : ContMDiff (𝓡 3) I ∞ g) (i : Fin m) (t : ℝ) :
    tangentMap (𝓡 3) I g (coreBand S i t) =
      ⟨g (S i (2 * Real.pi * t, 0)),
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I (fun p : ℝ × ℂ => g (S i p))
          (2 * Real.pi * t, 0) ((0 : ℝ), (1 : ℂ))⟩ := by
  rw [show (fun p : ℝ × ℂ => g (S i p)) = g ∘ S i from rfl,
    mfderiv_comp _ (hg.mdifferentiableAt (by simp)) ((hS.contMDiff i).mdifferentiableAt (by simp))]
  rfl

variable {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → M}

/-- A map of a three-dimensional manifold into a copy whose composite into the manifold has an
injective differential has a bijective one. -/
theorem IsLevelCopy.bijective_mfderiv (h : IsLevelCopy N o Y j) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {x : P}
    {f : P → Y.carrier} {F : P → M} (hf : MDifferentiableAt J (𝓡 3) f x)
    (hF : j ∘ f =ᶠ[𝓝 x] F) (hinj : Injective (mfderiv J (𝓡 4) F x)) :
    Bijective (mfderiv J (𝓡 3) f x) := by
  have hd : mfderiv J (𝓡 4) F x =
      (mfderiv (𝓡 3) (𝓡 4) j (f x)).comp (mfderiv J (𝓡 3) f x) := by
    rw [← hF.mfderiv_eq]
    exact mfderiv_comp x (h.1.mdifferentiableAt (by simp)) hf
  let D₁ : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j (f x)
  let D₀ : E →L[ℝ] E3 := mfderiv J (𝓡 3) f x
  let D₂ : E →L[ℝ] E4 := mfderiv J (𝓡 4) F x
  have hd' : D₂ = D₁.comp D₀ := hd
  have hi : Injective (mfderiv J (𝓡 3) f x) := fun u v (e : D₀ u = D₀ v) => hinj
    ((DFunLike.congr_fun hd' u).trans ((congrArg D₁ e).trans (DFunLike.congr_fun hd' v).symm))
  refine ⟨hi, ?_⟩
  let D : E →L[ℝ] E3 := mfderiv J (𝓡 3) f x
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by rw [hE, finrank_euclideanSpace_fin])).1 hi

/-- The band of a node seen in a copy of its level is the framed core of the lifted tube. -/
theorem IsLevelCopy.band_eq (hj : IsLevelCopy N o Y j) {S : Fin N.count → ℝ × ℂ → Y.carrier}
    (hS : Cerf.IsTubes S) (hjS : (fun i p => j (S i p)) = N.tube) {i : Fin N.count} {t : ℝ}
    {v : TangentBundle (𝓡 3) Y.carrier}
    (h : tangentMap (𝓡 3) (𝓡 4) j v = nodeBand N i t) : v = coreBand S i t := by
  have hb := tangentMap_coreBand hS hj.1 i t
  have e : tangentMap (𝓡 3) (𝓡 4) j v = tangentMap (𝓡 3) (𝓡 4) j (coreBand S i t) := by
    rw [h, hb, nodeBand, ← hjS]
  obtain ⟨x, w⟩ := v
  obtain rfl : x = (coreBand S i t).proj := hj.2.1.injective (congrArg Bundle.TotalSpace.proj e)
  exact Bundle.TotalSpace.ext rfl
    (heq_of_eq (hj.2.2.2.1 _ (eq_of_heq (Bundle.TotalSpace.mk.inj e).2)))

end HandleCalculus

end
