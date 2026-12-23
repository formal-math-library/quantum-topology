/-
Tests for the ∞-category of discs as a full subcategory of the ∞-category of surfaces.
-/
import Canon.FactorizationHomology.SurfaceDisks.Sanity
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Published2.FactorizationHomology.DiskSurfaces

/-!
# Tests for the discs among surfaces

* A surface is an object exactly when it is a union of discs: the plane and the empty surface are,
  the torus is not, the half-plane is when discs may have a boundary.
* It is the part in the ∞-category of surfaces of the symmetric monoidal ∞-category of discs.
-/

namespace Published2.DiskSurfacesSanity

universe u

open CategoryTheory Simplicial Opposite _root_.FactorizationHomology InfinityCat
open Published2.FactorizationHomology

variable (s b : Bool)

/-- The discs among surfaces are the simplices of the symmetric monoidal ∞-category of discs that
lie in the ∞-category of surfaces. -/
theorem diskSurfaces_eq_preimage :
    diskSurfaces.{u} s b = (Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι :=
  rfl

variable {s b}

/-- A surface belongs to the subcategory exactly when it is a disjoint union of discs. -/
theorem vertex_mem_diskSurfaces_iff (M : Surface.{u} s) :
    Mfld2Op.vertex M ∈ (diskSurfaces.{u} s b).obj (op ⦋0⦌) ↔ Surface.IsDiskUnion b M := by
  rw [diskSurfaces_eq_preimage]
  exact pt_mem_disk2Op_iff M

/-- The subcategory is full: a simplex belongs to it when its vertices do. -/
theorem mem_diskSurfaces_iff {n : SimplexCategoryᵒᵖ}
    (x : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).obj n) :
    x ∈ (diskSurfaces.{u} s b).obj n ↔
      ∀ v : ⦋0⦌ ⟶ n.unop, (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).map v.op x ∈
        (diskSurfaces.{u} s b).obj (op ⦋0⦌) :=
  mem_disk2Op_iff_forall_vertex x.1

/-- The half-plane is a disc only when discs may have a boundary. -/
theorem vertex_halfPlane_mem_iff :
    Mfld2Op.vertex (Surface.disk.{u} s {1}) ∈ (diskSurfaces.{u} s b).obj (op ⦋0⦌) ↔ b = true := by
  rw [vertex_mem_diskSurfaces_iff]
  constructor
  · intro h
    cases b
    · exact (Surface.not_isDiskUnion_plain_halfPlane s h).elim
    · rfl
  · rintro rfl
    exact Surface.isDiskUnion_disk (by decide)

/-- The empty surface is a union of no discs. -/
theorem vertex_mem_of_isEmpty (M : Surface.{u} s) [IsEmpty M] :
    Mfld2Op.vertex M ∈ (diskSurfaces.{u} s b).obj (op ⦋0⦌) :=
  (vertex_mem_diskSurfaces_iff _).2 (Surface.isDiskUnion_of_isEmpty b M)

/-- The plane is a disc. -/
theorem vertex_plane_mem :
    Mfld2Op.vertex (Surface.plane.{u} s) ∈ (diskSurfaces.{u} s b).obj (op ⦋0⦌) :=
  (vertex_mem_diskSurfaces_iff _).2 (Surface.isDiskUnion_plane b)

/-- The torus is no union of discs. -/
theorem vertex_torus_notMem :
    Mfld2Op.vertex (Surface.torus s) ∉ (diskSurfaces s b).obj (op ⦋0⦌) := fun h =>
  Surface.not_isDiskUnion_torus b s ((vertex_mem_diskSurfaces_iff _).1 h)

end Published2.DiskSurfacesSanity
