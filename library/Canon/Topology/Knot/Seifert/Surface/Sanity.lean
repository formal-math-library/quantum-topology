/-
Tests for oriented Seifert surfaces in the 3-sphere.
-/
import Canon.Topology.Knot.Seifert.Surface
import Canon.Lemmas.Knot.EquatorialSurfaces
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


namespace SeifertSurface

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Module
open Hemisphere

noncomputable local instance : ChartedSpace (EuclideanHalfSpace 2) Hemi := hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold

local instance : CompactSpace Hemi := hemiCompactSpace

/-- The disc of the unknot as an oriented Seifert surface (Livingston). The knot is the great circle `z ↦ (re z, im z, 0, 0)` of `(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)`,
counterclockwise. The surface is the closed upper hemisphere `{x₂ ≥ 0}` of the equatorial
2-sphere `{x₃ = 0}`. It carries two stereographic charts on the half-plane, and its normal is the
constant field `e₃`. The oriented frame (position, normal, outward vector, velocity) has
determinant `-v₂ > 0`, where `v₂` is the height component of the outward vector. This is the
nondegenerate inhabitant: the carrier is nonempty and the link has one component.
-/
noncomputable def orientedUnknotHemisphere :
    OrientedSeifertSurface (ι := Unit) (fun _ => knot) (fun _ => isSmoothEmbedding_knot)
      (fun i j h => (h (Subsingleton.elim i j)).elim) where
  carrier := Hemi
  noClosedComponents := exists_boundary_mem_connectedComponent
  embed p := p.1
  embed_smooth := ⟨isImmersion_val, Topology.IsEmbedding.subtypeVal⟩
  normal _ := e 3
  normal_smooth := contMDiff_const
  normal_norm _ := by simp [e]
  normal_orth x := ⟨by simp [e, EuclideanSpace.inner_single_left, x.2.1], fun v => by
    have h := EuclideanSpace.inner_single_left (3 : Fin 4) (1 : ℝ)
      (show E4 from mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => (y.1 : E4)) x v)
    simp only [map_one, one_mul] at h
    exact h.trans (mfderiv_val_three x v)⟩
  boundary_eq := by
    rw [image_boundary_hemi]
    ext y; simp
  boundary_pos := by
    intro x hx i t hxt
    have hx1 : x.1.1 = WithLp.toLp 2 ![Real.cos t, Real.sin t, 0, 0] := by
      rw [← knot_exp]; exact congrArg Subtype.val hxt
    have hx2 : x.1.1 2 = 0 := by rw [hx1]; simp
    have hV2 := mfderiv_val_two_neg x hx2
    have hV3 := mfderiv_val_three x (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    set V : E4 := mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => (y.1 : E4)) x
      (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) with hVdef
    have hVeq : V = WithLp.toLp 2 ![V 0, V 1, V 2, 0] := E4_ext rfl rfl rfl hV3
    show 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![x.1.1, e 3, V, deriv (fun s : ℝ => (knot (Circle.exp s) : E4)) t]
    rw [hx1, deriv_knot_exp, hVeq, det_frame]
    nlinarith [Real.cos_sq_add_sin_sq t]

end SeifertSurface

namespace OrientedSeifertSurface

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Module
open SeifertSurface.Hemisphere

noncomputable local instance : ChartedSpace (EuclideanHalfSpace 2) Hemi := hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold

local instance : CompactSpace Hemi := hemiCompactSpace

/-- On the oriented disc of the unknot, the normal at the boundary point `(1, 0, 0, 0)` is `e₃`,
and the frame (position, normal, outward vector, velocity of the knot at `t = 0`) is positively
oriented: the sign that `boundary_pos` asks (point 5a, outward first).
-/
theorem exists_boundary_pos_unknot :
    ∃ x : SeifertSurface.orientedUnknotHemisphere.carrier,
      (SeifertSurface.orientedUnknotHemisphere.embed x : E4) = WithLp.toLp 2 ![1, 0, 0, 0] ∧
      SeifertSurface.orientedUnknotHemisphere.normal x = WithLp.toLp 2 ![0, 0, 0, 1] ∧
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![(SeifertSurface.orientedUnknotHemisphere.embed x : E4),
          SeifertSurface.orientedUnknotHemisphere.normal x,
          mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => (y.1 : E4)) x
            (Neg.neg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)),
          deriv (fun s : ℝ => (knot (Circle.exp s) : E4)) 0] := by
  have hb : ptOne ∈ (𝓡∂ 2).boundary Hemi := by
    rw [boundary_hemi]
    simp [ptOne, ofCoords]
  have hk : ptOne.1 = knot (Circle.exp 0) := by
    apply Subtype.ext
    rw [knot_exp]
    refine E4_ext ?_ ?_ ?_ ?_ <;> simp [ptOne, ofCoords]
  refine ⟨ptOne, rfl, ?_, SeifertSurface.orientedUnknotHemisphere.boundary_pos ptOne hb () 0 hk⟩
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [SeifertSurface.orientedUnknotHemisphere, e]

/-- The sign that `boundary_pos` asks, on every oriented Seifert surface of the counterclockwise
unknot `z ↦ (re z, im z, 0, 0)`: at a boundary point over `(1, 0, 0, 0)`, where the knot moves
along `e₁`, the normal `e₃` forces the outward vector down in `x₂`, and the normal `-e₃` forces
it up. So the upper disc `{x₂ ≥ 0}` bounds the unknot with the normal `e₃`, as on
`orientedUnknotHemisphere` (`exists_boundary_pos_unknot`), and the lower disc with `-e₃`.
it fails if the sign of `boundary_pos` is reversed or dropped: the upper disc
with the normal `-e₃` would then be an oriented Seifert surface of the unknot with its outward
vector going down.
-/
theorem outward_of_normal_unknot
    {hK : ∀ _ : Unit, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ knot}
    {hdisj : Pairwise fun _ _ : Unit => Disjoint (range knot) (range knot)}
    (S : OrientedSeifertSurface (ι := Unit) (fun _ => knot) hK hdisj) (x : S.carrier)
    (hx : x ∈ (𝓡∂ 2).boundary S.carrier)
    (h1 : (S.embed x : E4) = WithLp.toLp 2 ![1, 0, 0, 0]) :
    (S.normal x = e 3 → WithLp.ofLp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y => (S.embed y : E4)) x
        (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 2 < 0) ∧
      (S.normal x = -e 3 → 0 < WithLp.ofLp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4)
        (fun y => (S.embed y : E4)) x (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 2) := by
  have det_frame_neg : ∀ c s v0 v1 v2 v3 : ℝ,
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![WithLp.toLp 2 ![c, s, 0, 0], -e 3, WithLp.toLp 2 ![v0, v1, v2, v3],
          WithLp.toLp 2 ![-s, c, 0, 0]] = v2 * (c ^ 2 + s ^ 2) := by
    intro c s v0 v1 v2 v3
    rw [Basis.det_apply, Matrix.det_succ_column_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_column_zero, Basis.toMatrix_apply, e,
      Fin.succAbove, Matrix.submatrix]
    ring
  have hk : S.embed x = knot (Circle.exp 0) := by
    apply Subtype.ext
    rw [h1, knot_exp]
    refine E4_ext ?_ ?_ ?_ ?_ <;> simp
  have hpos := S.boundary_pos x hx () 0 hk
  set V : E4 := mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y => (S.embed y : E4)) x
    (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) with hVdef
  have hVeq : V = WithLp.toLp 2 ![V 0, V 1, V 2, V 3] := E4_ext rfl rfl rfl rfl
  have hpt : (S.embed x : E4) = WithLp.toLp 2 ![Real.cos 0, Real.sin 0, 0, 0] := by
    rw [h1]; simp
  rw [hpt, deriv_knot_exp, hVeq] at hpos
  constructor
  · intro hn
    rw [hn, det_frame, Real.cos_zero, Real.sin_zero] at hpos
    show V 2 < 0
    nlinarith
  · intro hn
    rw [hn, det_frame_neg, Real.cos_zero, Real.sin_zero] at hpos
    show 0 < V 2
    nlinarith

/-- The sign of `boundary_pos` at a nondegenerate object: the counterclockwise unknot
`z ↦ (re z, im z, 0, 0)`, with every constant written out, bounds an oriented Seifert surface
with a boundary point over `(1, 0, 0, 0)` where the normal is `e₃` and the outward vector goes
down in `x₂`. The witness is the upper disc `orientedUnknotHemisphere`. It fails if the sign of
`boundary_pos` is reversed: at that point the frame (position, `e₃`, outward vector, velocity
`e₁`) has determinant `-v₂`, where `v₂` is the height component of the outward vector, so a
reversed sign forces the outward vector up wherever the normal is `e₃`. A definition that drops
the sign passes this test but not `outward_of_normal_unknot`.
-/
theorem exists_outward_down_of_normal_unknot :
    ∃ (K : Unit → Circle → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (K i))
      (hdisj : Pairwise fun i j => Disjoint (range (K i)) (range (K j)))
      (S : OrientedSeifertSurface K hK hdisj) (x : S.carrier),
      (∀ z : Circle, (K () z : E4) = WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im, 0, 0]) ∧
      x ∈ (𝓡∂ 2).boundary S.carrier ∧
      (S.embed x : E4) = WithLp.toLp 2 ![1, 0, 0, 0] ∧
      S.normal x = WithLp.toLp 2 ![0, 0, 0, 1] ∧
      WithLp.ofLp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y => (S.embed y : E4)) x
        (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 2 < 0 := by
  have hb : ptOne ∈ (𝓡∂ 2).boundary Hemi := by
    rw [boundary_hemi]
    simp [ptOne, ofCoords]
  have h2 : ptOne.1.1 2 = 0 := by simp [ptOne, ofCoords]
  refine ⟨fun _ => knot, fun _ => isSmoothEmbedding_knot,
    fun i j h => (h (Subsingleton.elim i j)).elim, SeifertSurface.orientedUnknotHemisphere, ptOne,
    knot_apply, hb, rfl, ?_, mfderiv_val_two_neg ptOne h2⟩
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [SeifertSurface.orientedUnknotHemisphere, e]

/-- Oriented Seifert surfaces exist where the structure admits them, connected or not. First, the
unknot `z ↦ (re z, im z, 0, 0)`, with every constant explicit, bounds an oriented Seifert surface
with a boundary point over `(1, 0, 0, 0)` whose normal is `e₃` (the witness is the disc
`orientedUnknotHemisphere`). Second, the empty link bounds an oriented Seifert surface, the empty
one. The second conjunct fails if the structure asks for a connected (hence nonempty) surface.
-/
theorem nonempty_of_isEmpty :
    (∀ (K : Unit → Circle → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ z : Circle, (K () z : E4) = WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im, 0, 0]) →
      ∀ (hK : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (K i))
        (hdisj : Pairwise fun i j => Disjoint (range (K i)) (range (K j))),
        ∃ (S : OrientedSeifertSurface K hK hdisj) (x : S.carrier),
          (S.embed x : E4) = WithLp.toLp 2 ![1, 0, 0, 0] ∧
          x ∈ (𝓡∂ 2).boundary S.carrier ∧
          S.normal x = WithLp.toLp 2 ![0, 0, 0, 1]) ∧
    ∀ {ι : Type} [Fintype ι] {K : ι → Circle → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {hK : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (K a)}
      {hdisj : Pairwise fun a b => Disjoint (range (K a)) (range (K b))} [IsEmpty ι],
      Nonempty (OrientedSeifertSurface K hK hdisj) := by
  refine ⟨fun K hKz hK hdisj => ?_, ?_⟩
  · have hK0 : K = fun _ => knot := by
      funext u z
      cases u
      show K () z = knot z
      exact Subtype.ext ((hKz z).trans (knot_apply z).symm)
    subst hK0
    have hb : ptOne ∈ (𝓡∂ 2).boundary Hemi := by
      rw [boundary_hemi]
      simp [ptOne, ofCoords]
    refine ⟨SeifertSurface.orientedUnknotHemisphere, ptOne, rfl, hb, ?_⟩
    refine E4_ext ?_ ?_ ?_ ?_ <;> simp [SeifertSurface.orientedUnknotHemisphere, e]
  · intro ι _ K hK hdisj _
    exact ⟨letI : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
      { carrier := Empty
        noClosedComponents := fun x => x.elim
        embed := Empty.elim
        embed_smooth := ⟨⟨PUnit, inferInstance, inferInstance, fun x => x.elim⟩,
          Topology.IsEmbedding.of_subsingleton _⟩
        normal := Empty.elim
        normal_smooth := fun x => x.elim
        normal_norm := fun x => x.elim
        normal_orth := fun x => x.elim
        boundary_eq := by ext; simp
        boundary_pos := fun x => x.elim }⟩

/-- An oriented Seifert surface of the empty link is empty: a closed surface in the 3-sphere,
such as the equatorial 2-sphere, is none, for every component has a boundary point and the
boundary lies on the link. -/
theorem isEmpty_carrier_of_isEmpty {ι : Type} [Fintype ι] [IsEmpty ι] {K : ι → Circle → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {hK : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (K a)}
    {hdisj : Pairwise fun a b => Disjoint (range (K a)) (range (K b))}
    (S : OrientedSeifertSurface K hK hdisj) : IsEmpty S.carrier := by
  refine ⟨fun x => ?_⟩
  obtain ⟨y, -, hy⟩ := S.noClosedComponents x
  have h : S.embed y ∈ ⋃ i, range (K i) := S.boundary_eq ▸ mem_image_of_mem S.embed hy
  obtain ⟨i, -⟩ := mem_iUnion.1 h
  exact isEmptyElim i

end OrientedSeifertSurface

namespace OrientedSeifertSurface

open scoped Manifold ContDiff
open Set Metric

/-- A link with at least one component bounds no empty surface: an oriented Seifert surface of it
has a point, and over each point of each component a point of its own boundary. A definition
that only asked the boundary of the surface to lie on the link would make the empty surface a
Seifert surface of every link. -/
theorem nonempty_carrier {ι : Type} [Fintype ι] [Nonempty ι]
    {K : ι → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {hK : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (K a)}
    {hdisj : Pairwise fun a b => Disjoint (range (K a)) (range (K b))}
    (S : OrientedSeifertSurface K hK hdisj) : Nonempty S.carrier := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : K i 1 ∈ S.embed '' (𝓡∂ 2).boundary S.carrier :=
    S.boundary_eq ▸ mem_iUnion.2 ⟨i, mem_range_self 1⟩
  obtain ⟨x, -, -⟩ := h
  exact ⟨x⟩

/-- The counterclockwise unknot is no boundary of the empty surface. -/
theorem not_isEmpty_carrier_unknot
    {hdisj : Pairwise fun _ _ : Unit => Disjoint (range SeifertSurface.Hemisphere.knot)
      (range SeifertSurface.Hemisphere.knot)}
    (S : OrientedSeifertSurface (ι := Unit) (fun _ => SeifertSurface.Hemisphere.knot)
      (fun _ => SeifertSurface.Hemisphere.isSmoothEmbedding_knot) hdisj) :
    ¬ IsEmpty S.carrier :=
  not_isEmpty_iff.2 (nonempty_carrier S)

end OrientedSeifertSurface
