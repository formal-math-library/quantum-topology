import Canon.Published5.ManifoldScanning
import Canon.Published5.ManifoldStabilisation.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Tests of the scanning of long manifolds

* In the middle of the cube the loop of a long manifold `M` has `M` itself. At other points of the
  open cube `M` is moved along the bounded axes, by any vector, and on the boundary it has gone.
* The line `ℝ × {0}` of the plane gives the loop of the lines parallel to it.
* The scanning maps are injective, and in the line, where there is nothing to scan, an isomorphism.
-/

namespace Published5.ManifoldScanningSanity

open Bundle CategoryTheory CobordismProgram Set StabilisationSanity
open scoped Simplicial unitInterval

variable {X F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d k q : ℕ}

/-- In the middle of the cube the loop has the manifold itself, with its structure. -/
theorem scan_center (M : longManifolds F E d (k + q) k) :
    scanLong F E d k q M (fun _ => unitInterval.sigmoid 0) = M.1 := by
  refine (scanView_eq_translate M.1 (cubePoint q 0)).trans ?_
  rw [scanVector_cubePoint, map_zero]
  exact ManifoldSpace.ext (Set.ext fun x => by
    change x - 0 ∈ M.1.manifold.1 ↔ x ∈ M.1.manifold.1
    rw [sub_zero]) fun p _ _ => congrArg M.1.toFun (Subtype.ext (Prod.ext (sub_zero p.1) rfl))

/-- At the point `sigmoid (x i)` of the cube the manifold is moved by `x`: along the last axis by
the first coordinate of `x`, and so on, and not at all along the long axes. -/
theorem mem_scan (M : longManifolds F E d (k + q) k) (x : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin (k + q))) :
    y ∈ (scanLong F E d k q M fun i => unitInterval.sigmoid (x i)).manifold.1 ↔
      WithLp.toLp 2 (Fin.append (fun i => y (Fin.castAdd q i))
        fun j => y (Fin.natAdd k j) - x j.rev) ∈ M.1.manifold.1 := by
  change y ∈ (scanView M.1 (cubePoint q (WithLp.toLp 2 x))).manifold.1 ↔ _
  rw [scanView_eq_translate, scanVector_cubePoint]
  change y - scanAxes k q (WithLp.toLp 2 x) ∈ M.1.manifold.1 ↔ _
  congr! 1
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [scanAxes_castAdd]
  · simp [scanAxes_natAdd]

/-- The line `ℝ × {0}` of the plane gives the loop of the lines parallel to it. -/
theorem exists_scan_line : ∃ M : longManifolds (EuclideanSpace ℝ (Fin 1))
    (Trivial Unit (EuclideanSpace ℝ (Fin 1))) 1 2 1, ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      y ∈ (scanLong _ _ 1 1 1 M fun _ => unitInterval.sigmoid c).manifold.1 ↔ y 1 = c := by
  refine ⟨stabiliseLong _ _ 1 1 1 ⟨.flat 1, flat_mem_longManifolds_iff.2 le_rfl⟩, fun c y => ?_⟩
  refine (mem_scan (k := 1) (q := 1) _ (fun _ => c) y).trans (mem_stabilise_iff.trans ?_)
  exact (and_iff_right trivial).trans (sub_eq_zero (a := y 1))

/-- A long manifold can be recovered from its loop. -/
theorem scan_injective : Function.Injective (scanLong F E d k q) := fun M N h =>
  Subtype.ext ((scan_center M).symm.trans ((congrArg (· fun _ => unitInterval.sigmoid 0) h).trans
    (scan_center N)))

/-- The map of sequences sends the vertex of a long manifold `M` to the loop of its translates: at
the point `sigmoid (x i)` of the cube `M` is moved by `x` along the bounded axes. -/
theorem mem_longToClosed (M : longManifolds F E d (1 + q) 1) (x : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin (1 + q))) :
    letI γ : GenLoop (Fin q) (ManifoldSpace F E d (EuclideanSpace ℝ (Fin (1 + q)))) .empty :=
      TopCat.toSSetObj₀Equiv (((longToClosed F E d).app q).app (.op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv (X := .of (longManifolds F E d (1 + q) 1)).symm M))
    y ∈ (γ fun i => unitInterval.sigmoid (x i)).manifold.1 ↔
      WithLp.toLp 2 (Fin.append (fun i => y (Fin.castAdd q i))
        fun j => y (Fin.natAdd 1 j) - x j.rev) ∈ M.1.manifold.1 :=
  mem_scan M x y

/-- The map of sequences is injective on simplices. -/
theorem injective_longToClosed (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((longToClosed F E d).app q).app l) := fun _ _ h =>
  (TopCat.toSSetObjEquiv (TopCat.of (longManifolds F E d (1 + q) 1)) l).injective
    (ContinuousMap.ext fun t => scan_injective (DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv
      (loopStage (spectrumShift (manifoldSpectrum F E d) 1) q) l) h) t))

/-- In the line there is nothing to scan: there the map is an isomorphism. -/
theorem isIso_longToClosed_zero : IsIso ((longToClosed F E d).app 0) := by
  let e : longManifolds F E d 1 1 ≃ₜ loopStage (spectrumShift (manifoldSpectrum F E d) 1) 0 :=
    ((Homeomorph.setCongr longManifolds_self).trans (Homeomorph.Set.univ _)).trans
      (genLoopHomeoOfIsEmpty (Fin 0) ManifoldSpace.empty).symm
  have he : TopCat.ofHom (scanLong F E d 1 0) = (TopCat.isoOfHomeo e).hom := by
    refine ConcreteCategory.hom_ext _ _ fun M => GenLoop.ext _ _ fun t => ?_
    exact (congrArg _ (Subsingleton.elim _ _)).trans (scan_center M)
  change IsIso (TopCat.toSSet.map (TopCat.ofHom (scanLong F E d 1 0)))
  rw [he]
  infer_instance

end Published5.ManifoldScanningSanity
