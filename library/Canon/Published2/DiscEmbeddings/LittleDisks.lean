/-
The embeddings of planes that are given by configurations of little disks.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Configuration
import Canon.FactorizationHomology.DiskCells
import Canon.Lemmas.Links2.DiscEmbeddings.LittleDisk

/-!
# Little disks as embeddings of planes

The operations of the little 2-disks operad are configurations of little disks in the unit disk.
They are special embeddings of discs in a disc, and with the open disc seen as a plane they are
embeddings of planes in the plane.

## Main definition

* `Published2.DiscEmbeddings.ofLittleDisks c`: the embedding of planes given by the configuration
  `c` of little disks.
-/

open FactorizationHomology.Disk2Op Metric OpenPartialHomeomorph Operad

noncomputable section

namespace Published2.DiscEmbeddings

/-- The embedding of `k` planes in the plane that is given by a **configuration of little disks**:
the plane is seen as the open unit disk by the diffeomorphism `p ↦ p / √(1 + ‖p‖²)`, and the `i`-th
plane is embedded by the `i`-th little disk `z ↦ r z + b` of the configuration.

See more: bzbj-quantum-character-varieties p.11
See more: ayala-francis-primer p.11
Convention: in dimension two, and with the orientation of the planes in place of a framing; round little disks stand for the rectilinear embeddings of the source; of the many diffeomorphisms of the plane with the open disk the usual radial one is taken. -/
def ofLittleDisks {k : ℕ} (c : LittleDiskConfig (EuclideanSpace ℝ (Fin 2)) k) :
    PlanesEmbedding k 1 where
  index _ := 0
  map i p := univUnitBall.symm ((c.1 i).radius • univUnitBall p + (c.1 i).centre)
  smooth i := contDiff_littleDisk (c.1 i)
  injective i := injective_littleDisk (c.1 i)
  positive i := det_fderiv_littleDisk_pos (c.1 i)
  apart i i' h _ p q e := by
    have h1 := univUnitBall.symm.injOn (littleDisk_mem_ball (c.1 i) p)
      (littleDisk_mem_ball (c.1 i') q) e
    exact (c.2 h.ne).le_bot ⟨radius_smul_add_centre_mem _ (univUnitBall_mem_ball p),
      h1 ▸ radius_smul_add_centre_mem _ (univUnitBall_mem_ball q)⟩

end Published2.DiscEmbeddings
