/-
Disjoint unions of copies of the plane.
-/
import Canon.Lemmas.Links2.FactorizationHomology.SigmaManifold
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Published2.SurfaceFamily

/-!
# Disjoint unions of planes

The disks of factorization homology are the disjoint unions of finitely many copies of the plane.

## Main definition

* `Published2.DiskSurface.planes s n`: the disjoint union of `n` copies of the plane.
-/

universe u

open CategoryTheory FactorizationHomology FieldTheoryResults.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace Published2.DiskSurface

attribute [local instance] sigmaChartedSpace

variable {s : Bool} (n : ℕ)

instance paracompactSpace_copies (X : Type u) [TopologicalSpace X] [ParacompactSpace X] :
    ParacompactSpace (Σ _ : Fin n, X) :=
  (Homeomorph.paracompactSpace_iff
    { toEquiv := Equiv.sigmaEquivProd (Fin n) X
      continuous_toFun := continuous_sigma fun i => .prodMk_right i
      continuous_invFun := continuous_prod_of_discrete_left.2 fun i =>
        continuous_sigmaMk (σ := fun _ : Fin n => X) (i := i) }).2
    inferInstance

instance isManifold_copies (M : Surface.{u} s) : IsManifold M.corners ∞ (Σ _ : Fin n, M) :=
  isManifold_sigmaChartedSpace _ _

/-- The framing or the orientation of the disjoint union of `n` copies of a surface. -/
def copiesTangential : {s : Bool} → (M : Surface.{u} s) →
    TangentialDatum s M.corners (Σ _ : Fin n, M)
  | true, M => ⟨fun p => M.framing p.2,
      Manifold.isTangentFraming_sigma fun _ => M.isTangentFraming_framing⟩
  | false, M => .sigma fun _ => M.orientation

/-- The disjoint union of `n` copies of a framed or oriented surface. -/
def copies (M : Surface.{u} s) : Surface.{u} s where
  carrier := Σ _ : Fin n, M
  model := M.model
  corners := M.corners
  range_corners := M.range_corners
  tangential := copiesTangential n M

/-- The inclusion of the `i`-th copy, as a continuous map. -/
private def copyMap {n : ℕ} (i : Fin n) (M : Surface.{u} s) : C(M, copies n M) where
  toFun x := ⟨i, x⟩
  continuous_toFun := continuous_sigmaMk (σ := fun _ : Fin n => M)

private theorem isEmbedding_copyMap {n : ℕ} (i : Fin n) (M : Surface.{u} s) :
    Surface.IsEmbedding M (copies n M) (copyMap i M) :=
  ⟨sigma_mk_injective (β := fun _ : Fin n => M),
    isLocalDiffeomorph_sigmaMk (fun _ : Fin n => M) M.corners i⟩

private theorem mfderiv_copyMap {n : ℕ} (i : Fin n) (M : Surface.{u} s) (x : M) :
    mfderiv M.corners (copies n M).corners (copyMap i M) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (Manifold.hasMFDerivAt_sigmaMk (I := M.corners) (M := fun _ : Fin n => M) i x).mfderiv

/-- The inclusion of the `i`-th copy. -/
def inclusion {n : ℕ} (i : Fin n) : {s : Bool} → (M : Surface.{u} s) → (M ⟶ copies n M)
  | true, M => ⟨(copyMap i M, .const _ 1), isEmbedding_copyMap i M, fun p v => by
        rw [mfderiv_copyMap]
        exact (LinearEquiv.symm_apply_apply (M.framing p) v).symm, fun _ => rfl⟩
  | false, M => ⟨copyMap i M, isEmbedding_copyMap i M, fun p =>
      ⟨.refl ℝ (EuclideanSpace ℝ (Fin 2)), fun v => by rw [mfderiv_copyMap]; rfl,
        Manifold.Orientation.reindex_finCongr_map_refl (E := EuclideanSpace ℝ (Fin 2)) _ _⟩⟩

theorem isStrict_inclusion {n : ℕ} (i : Fin n) :
    {s : Bool} → (M : Surface.{u} s) → Surface.Hom.IsStrict (inclusion i M)
  | true, _ => fun _ => rfl
  | false, _ => trivial

/-- The image of the inclusion of the `i`-th copy is the `i`-th copy. -/
theorem range_inclusion {n : ℕ} (i : Fin n) : {s : Bool} → (M : Surface.{u} s) →
    Set.range (Surface.Hom.toContinuousMap (inclusion i M)) = {p : Σ _ : Fin n, M | p.1 = i}
  | true, _ => Set.range_sigmaMk i
  | false, _ => Set.range_sigmaMk i

theorem disjoint_inclusion {n : ℕ} (M : Surface.{u} s) : Pairwise fun i j : Fin n =>
    Disjoint (Set.range (Surface.Hom.toContinuousMap (inclusion i M)))
      (Set.range (Surface.Hom.toContinuousMap (inclusion j M))) := fun i j h => by
  beta_reduce
  rw [range_inclusion, range_inclusion]
  exact Set.disjoint_left.2 fun p hi hj => h ((show p.1 = i from hi).symm.trans hj)

/-- The disjoint union of `n` copies of the plane `ℝ²`, with its standard framing when `s` is `true`
and its standard orientation when `s` is `false`.  Every disjoint union of finitely many disks is
isomorphic to one of these surfaces.

See more: gjs-finiteness-skein-modules p.18 ; bzbj-integrating-quantum-groups p.16
Convention: the copies are numbered from `0` to `n - 1`; for `n = 0` the surface is empty. -/
def planes (s : Bool) (n : ℕ) : DiskSurface.{u} s false where
  obj := copies n (Surface.plane s)
  property := ⟨n, fun _ => ∅, fun i => inclusion i (Surface.plane s),
    fun _ => Finset.mem_singleton_self ∅, fun i => isStrict_inclusion i _,
    disjoint_inclusion (Surface.plane s), Set.eq_univ_of_forall fun p =>
      Set.mem_iUnion.2 ⟨p.1, (range_inclusion p.1 (Surface.plane s)).ge rfl⟩⟩

end Published2.DiskSurface
