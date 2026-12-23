import Canon.TangleGeneral.Generation.Proofs.BirthPath.EdgeTime
import Canon.TangleGeneral.Generation.Proofs.BirthPath.Member

/-!
# The paths of births commute with maps of vertices

The family of a path of births pulled back along a map of vertices is the family of the pulled
back turns, signs and times. The time along an edge of parameters is one half somewhere over every
simplex that meets both ends of the edge.

## Main results

* `TangleGeneral.Generation.BirthPath.Data.marked_spatial`, `Data.family_spatial`: naturality of
  the families.
* `TangleGeneral.Generation.BirthPath.exists_edgeTime_eq_half`: one half is taken.
-/

open CategoryTheory Opposite Simplicial Set HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation.BirthPath

variable {k l m : ℕ}

/-- **Over a simplex meeting both ends one half is taken.** -/
theorem exists_edgeTime_eq_half {L : SimplexCategory} {φ : L ⟶ ⦋1⦌} {i j : Fin (L.len + 1)}
    (hi : φ.toOrderHom i = 0) (hj : φ.toOrderHom j = 1) :
    ∃ s : ExtSimplex L.len, edgeTime L φ s.1 = 1 / 2 := by
  refine ⟨⟨(1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1, ?_⟩, ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    norm_num
  · rw [edgeTime, edgeWeight, map_add, map_smul, map_smul]
    have : ∀ a, ExtSimplex.pushforward φ.toOrderHom (Pi.single a 1) 1 =
        if φ.toOrderHom a = 1 then (1 : ℝ) else 0 := fun a ↦ by
      simp [ExtSimplex.pushforward, Pi.single_apply]
    simp only [Pi.add_apply, Pi.smul_apply, this, hi, hj, smul_eq_mul]
    simpa using Canon.smoothTransition_half

namespace Data

variable (D : Data k l) (D' : Data k m) (f : Fin (m + 1) → Fin (l + 1))

/-- **The marked members commute with maps of vertices.** -/
theorem marked_spatial {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (hI : D.member.curve.IsPlaced I) (hI' : D'.member.curve.IsPlaced fun i ↦ (I i).spatial f)
    (hB : ∀ s, D'.turns s = D.turns (ExtSimplex.map f s))
    (hT : ∀ s : ExtSimplex m, D'.time s.1 = D.time (ExtSimplex.map f s).1) :
    D'.marked hI' = (D.marked hI).spatial f := by
  have hdir : ∀ s : ExtSimplex m, D'.dir s.1 = D.dir (ExtSimplex.map f s).1 := fun s ↦
    funext fun i ↦ by rw [D'.dir_val, D.dir_val, hB]
  have hsign : D'.sign = D.sign := by
    rw [D'.sign_eq (ExtSimplex.vertex 0), hB, ← D.sign_eq]
  have hp : ∀ (τ : ℝ) (s : ExtSimplex m),
      D'.member.curve.path (τ, s.1) = (D.member.curve.spatial f).path (τ, s.1) := fun τ s ↦ by
    funext i
    cases i using Fin.lastCases with
    | cast i =>
      change D'.member.curve.path _ _ = D.member.curve.path (τ, ExtSimplex.pushforward f s.1) _
      rw [Member.curve_path_castSucc, Member.curve_path_castSucc]
      exact congrArg (τ * ·) (congrFun (hdir s) i)
    | last =>
      change D'.member.curve.path _ _ = D.member.curve.path (τ, ExtSimplex.pushforward f s.1) _
      rw [Member.curve_path_last, Member.curve_path_last]
      change D'.sign * CobordismLow.Sites.pairProfile (D'.time s.1) τ =
        D.sign * CobordismLow.Sites.pairProfile (D.time (ExtSimplex.pushforward f s.1)) τ
      rw [hsign, hT]
      rfl
  have hl : D'.member.curve.line = (D.member.curve.spatial f).line := funext fun q ↦ by
    change D'.member.lineAt q = D.member.lineAt (q.1, ExtSimplex.map f q.2.1, q.2.2)
    have ht : D'.member.turn (q.2.1, q.2.2) = D.member.turn (ExtSimplex.map f q.2.1, q.2.2) :=
      funext fun i ↦ congrArg (fun p : Turn 0 k × Bool ↦
        ((p.1.1 q.2.2 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i))) (hB q.2.1)
    simp only [Member.lineAt, slope_member, Member.along_val, ht, hsign, hT q.2.1]
    rw [show D'.member.dir q.2.1.1 = D.member.dir (ExtSimplex.map f q.2.1).1 from hdir q.2.1]
  refine MarkedSimplex.ext_mark ?_ fun q _ _ ↦ ?_
  · change D'.member.curve.tangle hI' = (D.member.curve.tangle hI).spatial f
    rw [Curve.tangle_spatial]
    exact Curve.tangle_congr _ hp hl hI' (hI.spatial _ f)
  · change D'.sign • Fin.snoc (α := fun _ ↦ ℝ) (D'.dir q.2.1) 0 =
      D.sign • Fin.snoc (α := fun _ ↦ ℝ) (D.dir (ExtSimplex.map f q.2).1) 0
    rw [hsign, hdir]

/-- **The families commute with maps of vertices.** -/
theorem family_spatial (hB : ∀ s, D'.turns s = D.turns (ExtSimplex.map f s))
    (hT : ∀ s : ExtSimplex m, D'.time s.1 = D.time (ExtSimplex.map f s).1) :
    D'.family = D.family.spatial f :=
  D.marked_spatial D' f D.isPlaced D'.isPlaced hB hT

end Data

end TangleGeneral.Generation.BirthPath
