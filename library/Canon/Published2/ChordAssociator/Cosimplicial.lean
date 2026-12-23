import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Canon.Lemmas.Links2.ChordAssociator.StrandBelow
import Canon.Lemmas.StrandChord.PullComp

/-!
# The cosimplicial module of chord diagrams on strands

The chord diagrams with `k` chords on `0, 1, 2, …` strands form a cosimplicial module.  Its
cofaces add a strand without chords in front of or behind the other strands, or double a strand;
its codegeneracies delete a strand.  The alternating sum of the cofaces is the differential of the
linearised pentagon relation of an associator.
-/

namespace Published2.ChordAssociator

open CategoryTheory StrandChord ChordAlgebra

/-- The cosimplicial module of chord diagrams with `k` chords on vertical strands.  In degree `n`
it is the module spanned by the diagrams with `k` chords on `n` strands, modulo the four-term
relations.  The strands are the intervals between the points `0, 1, …, n`.  A monotone map `φ` from
these points to the points `0, 1, …, m` acts on diagrams by cabling: the strand `i`, from the point
`i` to the point `i + 1`, is replaced by the strands between the points `φ i` and `φ (i + 1)`,
copies of it that lie next to each other, and each of its end points of chords goes to one of the
copies in all possible ways; the strands before the point `φ 0` and after the point `φ n` are new
and carry no chords.

See more: standard textbooks
Convention: the strands are numbered from `0`. -/
noncomputable def cosimplicialModule (R : Type*) [CommRing R] (k : ℕ) :
    CosimplicialObject (ModuleCat R) where
  obj Δ := ModuleCat.of R (degreePart R (Fin Δ.len) k)
  map φ := ModuleCat.ofHom <|
    (pull R (strandBelow φ.toOrderHom)).toLinearMap.restrict (pull_mem_degreePart R _ k)
  map_id Δ := by
    ext x
    exact (congrArg (fun f => pull R f (x : ChordAlgebra R (Fin Δ.len))) strandBelow_id).trans
      (DFunLike.congr_fun (pull_some R) _)
  map_comp φ ψ := by
    ext x
    exact (congrArg (fun f => pull R f (x : ChordAlgebra R (Fin _)))
      (funext (strandBelow_comp φ.toOrderHom ψ.toOrderHom))).trans (pull_pull R _ _ _).symm

end Published2.ChordAssociator
