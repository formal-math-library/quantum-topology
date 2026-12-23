import Canon.TopologicalFour.Tower.TransverseSphere

/-!
# Tests for transverse spheres

The core of a transverse sphere meets the core of its surface in exactly one point, the core of
the sphere meets no other surface of the body, and a grope without a body has no transverse
spheres.
-/

noncomputable section

namespace TopologicalFour.TransverseSphereSanity

open scoped Manifold ContDiff
open Set Metric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {n : ℕ} {G : CappedGrope M n} {j : Fin n} {i : G.Index j.castSucc}

/-- The core of the sphere meets the core of its surface only at the centre of the disc. -/
theorem eq_disc_zero (S : G.TransverseSphere j i) {s : S.carrier}
    {x : (G.piece j.castSucc i).carrier}
    (h : S.tube (s, 0) = (G.piece j.castSucc i).core x) : s = S.disc 0 := by
  have hx : (x, (0 : EuclideanSpace ℝ (Fin 2))) ∈ (G.piece j.castSucc i).blockDomain :=
    ⟨mem_univ _, by simp⟩
  have hb : S.tube (s, 0) ∈ G.body := mem_iUnion₂.2 ⟨j, i, (x, 0), hx, h.symm⟩
  obtain ⟨a, ha, hs⟩ := (S.preimage_body (s, 0) (by simp)).1 hb
  have he : (G.piece j.castSucc i).tube (S.dualDisc 0, a) = (G.piece j.castSucc i).tube (x, 0) :=
    (S.tube_eq a ha 0 (by simp)).symm.trans ((congrArg (fun t => S.tube (t, 0)) hs).trans h)
  have hd : (S.dualDisc 0, a) ∈ (G.piece j.castSucc i).blockDomain := ⟨mem_univ _, ha⟩
  have hp := G.injOn_tube j i hd hx he
  exact hs.symm.trans (congrArg S.disc (Prod.ext_iff.1 hp).2)

/-- The centre of the disc lies on the core of the surface. -/
theorem tube_disc_zero (S : G.TransverseSphere j i) :
    S.tube (S.disc 0, 0) = (G.piece j.castSucc i).core (S.dualDisc 0) :=
  S.tube_eq 0 (by simp) 0 (by simp)

/-- The block of the sphere misses the blocks of the body off its disc. -/
theorem notMem_block (S : G.TransverseSphere j i) (j' : Fin n) (i' : G.Index j'.castSucc)
    {p : S.carrier × EuclideanSpace ℝ (Fin 2)} (hp : p.2 ∈ closedBall 0 1)
    (hs : p.1 ∉ S.disc '' closedBall 0 1) : S.tube p ∉ (G.piece j'.castSucc i').block :=
  fun h => hs ((S.preimage_body p hp).1 (mem_iUnion₂.2 ⟨j', i', h⟩))

/-- Non-example: a capped grope of height zero has no surface with a transverse sphere. -/
theorem isEmpty_height_zero (G : CappedGrope M 0) :
    IsEmpty (Σ (j : Fin 0) (i : G.Index j.castSucc), G.TransverseSphere j i) :=
  ⟨fun x => x.1.elim0⟩

end TopologicalFour.TransverseSphereSanity

end
