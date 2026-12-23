import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Pleated surfaces and characters realizing an ideal triangulation

A pleated surface with given pleating locus sends the lifted edges to geodesics of hyperbolic
space and the lifted faces to ideal triangles. It is recorded by the ideal vertices of the faces,
which are points of the complex projective line.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups LinearAlgebra.Projectivization unitInterval
open Set

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The barycentre of the standard triangle. -/
def stdTriangleCentre : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3]

lemma stdTriangleCentre_mem : stdTriangleCentre ∈ stdTriangleInterior := by
  simp [stdTriangleCentre, stdTriangleInterior]
  norm_num

/-- The centre of a face, as a point of the punctured surface. -/
def faceCentre (f : Fin T.numFaces) : S.punctured :=
  ⟨T.face f stdTriangleCentre, T.notMem_marked f _ stdTriangleCentre_mem⟩

lemma stdTriangleSide_subset (k : Fin 3) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangleSide k) : z ∈ stdTriangle := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  fin_cases k <;>
    simp [stdTriangle, stdTriangleVertex, ha.le, hb.le] <;> linarith

/-- The point at parameter `t` of the segment from the barycentre to `z`. -/
def spoke (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • stdTriangleCentre + t • z

lemma spoke_mem {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    spoke z t ∈ stdTriangle ∧ (t ≠ 1 → spoke z t ∈ stdTriangleInterior) := by
  obtain ⟨h0, h1, h2⟩ := hz
  obtain ⟨ht0, ht1⟩ := ht
  have e0 : spoke z t 0 = (1 - t) * (1 / 3) + t * z 0 := by simp [spoke, stdTriangleCentre]
  have e1 : spoke z t 1 = (1 - t) * (1 / 3) + t * z 1 := by simp [spoke, stdTriangleCentre]
  have := mul_nonneg ht0 h0
  have := mul_nonneg ht0 h1
  have := mul_nonneg ht0 (sub_nonneg.2 h2)
  refine ⟨⟨?_, ?_, ?_⟩, fun hne => ?_⟩
  · rw [e0]; linarith
  · rw [e1]; linarith
  · rw [e0, e1]; linarith
  · have : t < 1 := lt_of_le_of_ne ht1 hne
    refine ⟨?_, ?_, ?_⟩
    · rw [e0]; linarith
    · rw [e1]; linarith
    · rw [e0, e1]; linarith

lemma spoke_mem_punctured (f : Fin T.numFaces) {k : Fin 3} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangleSide k) (t : I) : T.face f (spoke z t) ∈ S.punctured := by
  rcases eq_or_ne (t : ℝ) 1 with h | h
  · rw [h, show spoke z 1 = z by simp [spoke]]
    obtain ⟨s, hs, he⟩ := (T.face_side f k).mapsTo hz
    rw [← he]
    exact (T.edge (T.side f k)).notMem_marked s hs
  · exact T.notMem_marked f _ ((spoke_mem (stdTriangleSide_subset k hz) t.2).2 h)

/-- The straight path inside a face from its centre to a point of its side. -/
def spokePath (f : Fin T.numFaces) {k : Fin 3} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangleSide k) :
    Path (T.faceCentre f) ⟨T.face f z, by simpa [spoke] using T.spoke_mem_punctured f hz 1⟩ where
  toFun t := ⟨T.face f (spoke z t), T.spoke_mem_punctured f hz t⟩
  continuous_toFun := ((T.face_continuousOn f).comp_continuous
    (show Continuous fun t : I => spoke z t by unfold spoke; fun_prop)
    fun t => (spoke_mem (stdTriangleSide_subset k hz) t.2).1).subtype_mk _
  source' := Subtype.ext (by simp [spoke, faceCentre])
  target' := Subtype.ext (by simp [spoke])

/-- The path between the centres of two faces that crosses their common edge at one point,
straight in each face. -/
def crossing {f f' : Fin T.numFaces} {k k' : Fin 3} {z z' : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangleSide k) (hz' : z' ∈ stdTriangleSide k') (h : T.face f z = T.face f' z') :
    Path (T.faceCentre f) (T.faceCentre f') :=
  (T.spokePath f hz).trans ((T.spokePath f' hz').symm.cast (Subtype.ext h) rfl)

/-- A pleated surface with pleating locus `T`, equivariant under `ρ`, given by its ideal vertices:
for a lift of a face, that is a homotopy class `c` of paths from the base point to its centre,
`ξ f c k` is the image in `ℂP¹` of the vertex that begins the side `k`. The three vertices of each
face are distinct, `ρ` acts as the deck group does, and two lifted faces that meet along an edge
have the same two vertices on it.


-/
structure IsPleatedSurface {x₀ : S.punctured} (ρ : FundamentalGroup S.punctured x₀ →* SL(2, ℂ))
    (ξ : ∀ f, Path.Homotopic.Quotient x₀ (T.faceCentre f) → Fin 3 → ℙ ℂ (Fin 2 → ℂ)) : Prop where
  /-- Every lifted face has three distinct vertices. -/
  injective : ∀ f c, Function.Injective (ξ f c)
  /-- The vertices are equivariant. -/
  equivariant : ∀ f (g : FundamentalGroup S.punctured x₀)
    (c : Path.Homotopic.Quotient x₀ (T.faceCentre f)) (k : Fin 3),
      ξ f ((g⁻¹).toPath.trans c) k = ρ g • ξ f c k
  /-- Adjacent lifted faces share the vertices of their common edge. -/
  shared : ∀ (f f' : Fin T.numFaces) (k k' : Fin 3) (z z' : EuclideanSpace ℝ (Fin 2))
    (hz : z ∈ stdTriangleSide k) (hz' : z' ∈ stdTriangleSide k')
    (h : T.face f z = T.face f' z'), (f, k) ≠ (f', k') →
      ∀ c : Path.Homotopic.Quotient x₀ (T.faceCentre f),
        ξ f' (c.trans (.mk (T.crossing hz hz' h))) k' = ξ f c (k + 1) ∧
          ξ f' (c.trans (.mk (T.crossing hz hz' h))) (k' + 1) = ξ f c k

/-- The character `r` realizes the ideal triangulation `T`: some representation with character
`r` is the equivariance of a pleated surface with pleating locus `T`.


-/
def IsRealizedBy {x₀ : S.punctured}
    (r : CharacterVariety.characterVariety (FundamentalGroup S.punctured x₀)) : Prop :=
  ∃ (ρ : FundamentalGroup S.punctured x₀ →* SL(2, ℂ))
    (ξ : ∀ f, Path.Homotopic.Quotient x₀ (T.faceCentre f) → Fin 3 → ℙ ℂ (Fin 2 → ℂ)),
    CharacterVariety.character ρ = r.1 ∧ T.IsPleatedSurface ρ ξ

end Canon.IdealTriangulation

end
