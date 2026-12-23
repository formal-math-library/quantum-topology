import Canon.Ptolemy.CollapseSigns
import Canon.Lemmas.Ptolemy.CollapseSignsPairing
import Canon.Lemmas.Ptolemy.LensSpace
import Canon.Lemmas.Ptolemy.Parametrisation
import Canon.Models.StatementNotions.BallCentreSigns

/-!
# Tests for the signs of a triangulated collapsed manifold

For an ordered gluing all of whose cone points are vertices these are the signs of the complement
of the vertices embedded in the manifold.  A compact manifold has exactly one tuple of them for
every gluing and homeomorphism, and the opposite orientation negates it; if it is connected the
signs determine the orientation.  All tetrahedra of the lens space `L(4, 1)` have one sign.  For the
closed ball as two tetrahedra with the collapsed sphere at the barycentre of one, where that one has
no lift into the interior, the other has the sign `-1` or `1` according as it is the tetrahedron `0`
or `1`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

universe u v

namespace Ptolemy.CollapseSignsSanity

open Canon.Models Canon.Models.DoubledTetrahedron

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) 1 M] {o : Manifold.Orientation (𝓡∂ 3) M} {τ : Type v}
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M} {ε : τ → ℤ}

/-- For an ordered gluing with every cone point at a vertex these are the signs of the complement
of the vertices in the manifold. -/
theorem hasSigns_complementMap_iff (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) :
    HasSigns o g (g.complementMap h hcone) ε ↔ g.IsOrdered ∧ HasCollapseSigns o g h ε :=
  hasSigns_complementMap_iff_hasCollapseSigns hcone

/-- A lift near one point determines the sign of its tetrahedron. -/
theorem eq_of_hasLocalSign [CompactSpace M] (hε : HasCollapseSigns o g h ε) {t : τ} {s : ℤ}
    {y : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → M} (hy : y ∈ openTetrahedron)
    (hb : f y ∉ (𝓡∂ 3).boundary M) (hev : ∀ᶠ z in 𝓝 y, LiftsAt g h t f z)
    (hs : o.HasLocalSign f y s) : ε t = s :=
  hasLocalSign_unique_of_lift hy hb hev (hε t y f hy hb hev) hs

/-- Every gluing and homeomorphism onto a compact collapsed manifold have exactly one tuple of
signs, wherever the cone points lie and whether or not the gluing is ordered. -/
theorem existsUnique_hasCollapseSigns [CompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M) :
    ∃! ε, HasCollapseSigns o g h ε :=
  existsUnique_hasCollapseSigns_of_compactSpace o g h

/-- The signs are `1` and `-1`. -/
theorem eq_one_or_neg_one [CompactSpace M] (hε : HasCollapseSigns o g h ε) (t : τ) :
    ε t = 1 ∨ ε t = -1 :=
  hε.eq_one_or_neg_one t

/-- The opposite orientation negates the signs. -/
theorem neg_orientation (hε : HasCollapseSigns o g h ε) : HasCollapseSigns (-o) g h (-ε) :=
  hε.neg_orientation

/-- With every cone point at a vertex paired faces of an ordered gluing get opposite induced
signs: with the boundary signs `(-1) ^ i` the tetrahedra form a cycle. -/
theorem partner_eq_neg (hord : g.IsOrdered)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)
    (hε : HasCollapseSigns o g h ε) (f : τ × Fin 4) :
    ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)) :=
  ((hasSigns_complementMap_iff hcone).2 ⟨hord, hε⟩).partner_eq_neg_complementMap hord f

/-- So of two tetrahedra glued by the identity along all their faces, as in the doubled
tetrahedron, exactly one is positively oriented, in whatever manifold and orientation. -/
theorem doubleGluing_opposite {h : doubleGluing.space ≃ₜ BoundaryCollapse M} {ε : Fin 2 → ℤ}
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' doubleGluing.idealVertices)
    (hε : HasCollapseSigns o doubleGluing h ε) : ε 1 = -ε 0 := by
  simpa [doubleGluing] using partner_eq_neg
    (fun f b c _ _ hbc => by simpa [doubleGluing] using hbc) hcone hε (0, 0)

section Connected

variable [CompactSpace M] [ConnectedSpace M]

/-- On a connected manifold the signs determine the orientation. -/
theorem orientation_eq {o' : Manifold.Orientation (𝓡∂ 3) M} (hε : HasCollapseSigns o g h ε)
    (hε' : HasCollapseSigns o' g h ε) : o = o' := by
  rcases o.eq_or_eq_neg o' with rfl | rfl
  · rfl
  · obtain ⟨x⟩ : Nonempty M := inferInstance
    obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (h.symm (Quot.mk _ x))
    have e := congrFun ((existsUnique_hasCollapseSigns (-o') g h).unique hε (neg_orientation hε')) t
    rcases eq_one_or_neg_one hε t with h1 | h1 <;> simp [h1] at e

variable [T2Space M]

/-- **An orientation of the complex is its tuple of signs.** For a connected manifold a tuple of
signs that makes the tetrahedra a cycle belongs to one of the two orientations, and conversely. -/
theorem hasCollapseSigns_or_neg_iff (o : Manifold.Orientation (𝓡∂ 3) M) (hord : g.IsOrdered)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (ε : τ → ℤ) :
    HasCollapseSigns o g h ε ∨ HasCollapseSigns (-o) g h ε ↔
      (∀ t, ε t = 1 ∨ ε t = -1) ∧ ∀ f : τ × Fin 4,
        ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)) := by
  constructor
  · rintro (hε | hε)
    · exact ⟨eq_one_or_neg_one hε, partner_eq_neg hord hcone hε⟩
    · exact ⟨eq_one_or_neg_one hε, partner_eq_neg hord hcone hε⟩
  · rintro ⟨h1, hf⟩
    obtain ⟨ε', hε', -⟩ := existsUnique_hasCollapseSigns o g h
    have h1' := eq_one_or_neg_one hε'
    have hf' := partner_eq_neg hord hcone hε'
    have hprod : ∀ f : τ × Fin 4, ε (g.partner f).1 * ε' (g.partner f).1 = ε f.1 * ε' f.1 := by
      intro f
      have := congrArg₂ (· * ·) (hf f) (hf' f)
      have hs : ∀ k : ℕ, ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := fun k => by
        rw [← mul_pow]; simp
      linear_combination this - ε (g.partner f).1 * ε' (g.partner f).1 * hs (g.partner f).2 +
        ε f.1 * ε' f.1 * hs f.2
    have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
    obtain ⟨x₀⟩ : Nonempty M := inferInstance
    have : CompactSpace g.space := h.symm.compactSpace
    have := g.finite_of_compactSpace
    have hconst : ∀ t t' : τ, ε t * ε' t = ε t' * ε' t' := fun t t' =>
      g.eq_of_crossing_invariant (ι := g.complementMap h hcone) (y₀ := x₀) hord
        (Topology.exists_nhds_loop_null (n := 3))
        (g.exists_map_complementMap_eq h hcone) (fun t _ => ε t * ε' t) (fun f _ => hprod f) t t'
        (.mk (PathConnectedSpace.somePath _ _)) (.mk (PathConnectedSpace.somePath _ _))
    obtain ⟨⟨t₀, -⟩, -⟩ := Quot.exists_rep (h.symm (Quot.mk _ x₀))
    have hs : ε t₀ * ε' t₀ = 1 ∨ ε t₀ * ε' t₀ = -1 := by
      rcases h1 t₀ with e | e <;> rcases h1' t₀ with e' | e' <;> simp [e, e']
    have key : ∀ t, ε t = ε t₀ * ε' t₀ * ε' t := fun t => by
      rw [← hconst t t₀]
      rcases h1' t with e | e <;> simp [e]
    rcases hs with hs | hs
    · left
      obtain rfl : ε = ε' := funext fun t => by rw [key t, hs, one_mul]
      exact hε'
    · right
      obtain rfl : ε = -ε' := funext fun t => by rw [key t, hs]; simp
      exact neg_orientation hε'

end Connected

/-- The four tetrahedra of the lens space `L(4, 1)`, glued in the order of their vertices, have all
the same sign, and it is `1` for one of the two orientations. -/
theorem lensSpace_signs :
    (∃ o : Manifold.Orientation (𝓡∂ 3) LensSpace.Space,
      HasCollapseSigns o LensSpace.gluing LensSpace.triangulation 1) ∧
    ∀ (o : Manifold.Orientation (𝓡∂ 3) LensSpace.Space) (ε : Fin 4 → ℤ),
      HasCollapseSigns o LensSpace.gluing LensSpace.triangulation ε → ε = 1 ∨ ε = -1 := by
  refine ⟨LensSpace.exists_hasCollapseSigns_one, fun o ε hε => ?_⟩
  have h := LensSpace.eq_of_hasCollapseSigns hε
  exact (eq_one_or_neg_one hε 0).imp (fun e => funext fun t => (h t).trans e)
    fun e => funext fun t => (h t).trans e

open Manifold (ClosedBall)

/-- With the collapsed sphere at the barycentre of tetrahedron `1` the tetrahedron `0` is
negative. -/
theorem south_zero {ε : Fin 2 → ℤ}
    (hε : HasCollapseSigns (ClosedBall.orientation 3) doubleGluing PtolemyBall.southHomeo ε) :
    ε 0 = -1 :=
  let ⟨_, hb, hev, hs⟩ := ballCentre_negative
  eq_of_hasLocalSign hε centreY_mem hb hev hs

/-- With the collapsed sphere at the barycentre of tetrahedron `0` the tetrahedron `1` is
positive. -/
theorem north_one {ε : Fin 2 → ℤ}
    (hε : HasCollapseSigns (ClosedBall.orientation 3) doubleGluing PtolemyBall.northHomeo ε) :
    ε 1 = 1 :=
  let ⟨_, hb, hev, hs⟩ := ballCentre_positive
  eq_of_hasLocalSign hε centreY_mem hb hev hs

/-- All signs `1` are refused: one tetrahedron of that ball is negative. -/
theorem not_hasCollapseSigns_one :
    ¬ HasCollapseSigns (ClosedBall.orientation 3) doubleGluing PtolemyBall.southHomeo 1 :=
  fun hε => absurd (south_zero hε) (by norm_num)

/-- For the opposite orientation of that ball the same tetrahedron is positive. -/
theorem south_zero_neg {ε : Fin 2 → ℤ}
    (hε : HasCollapseSigns (-ClosedBall.orientation 3) doubleGluing PtolemyBall.southHomeo ε) :
    ε 0 = 1 := by
  obtain ⟨f, hb, hev, hs⟩ := ballCentre_negative
  exact eq_of_hasLocalSign hε centreY_mem hb hev
    ((Manifold.LocalSignSanity.hasLocalSign_neg _ f _ _).2 hs)

/-- In that ball the barycentre of the tetrahedron `1` lifts only to the boundary, yet this
tetrahedron has a sign: there is exactly one tuple of signs, negative at the tetrahedron `0`, whose
barycentre has a lift of that sign. -/
theorem exists_stray_cone_point :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) 1 X) (_ : CompactSpace X) (o : Manifold.Orientation (𝓡∂ 3) X)
      (g : TetrahedralGluing (Fin 2)) (h : g.space ≃ₜ BoundaryCollapse X),
      (∀ f : EuclideanSpace ℝ (Fin 3) → X, LiftsAt g h 1 f (WithLp.toLp 2 fun _ => 1 / 4) →
        f (WithLp.toLp 2 fun _ => 1 / 4) ∈ (𝓡∂ 3).boundary X) ∧
      (∃ f : EuclideanSpace ℝ (Fin 3) → X,
        f (WithLp.toLp 2 fun _ => 1 / 4) ∉ (𝓡∂ 3).boundary X ∧
        (∀ᶠ z in 𝓝 (WithLp.toLp 2 fun _ => 1 / 4), LiftsAt g h 0 f z) ∧
        o.HasLocalSign f (WithLp.toLp 2 fun _ => 1 / 4) (-1)) ∧
      (∃! ε, HasCollapseSigns o g h ε) ∧ ∀ ε, HasCollapseSigns o g h ε → ε 0 = -1 := by
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 3, doubleGluing, PtolemyBall.southHomeo, ?_, ballCentre_negative,
    existsUnique_hasCollapseSigns _ _ _, fun ε hε => south_zero hε⟩
  rintro f ⟨hz, e⟩
  have hc : (⟨simplexPoint (WithLp.toLp 2 fun _ => 1 / 4), hz⟩ : stdSimplex ℝ (Fin 4)) =
      ⟨barycentre, barycentre_mem⟩ :=
    Subtype.ext (funext fun i => Fin.cases (by norm_num [simplexPoint, barycentre])
      (fun j => by norm_num [simplexPoint, barycentre]) i)
  rw [hc] at e
  exact BoundaryCollapse.preimage_conePoints.subset
    (show Quot.mk _ (f _) ∈ BoundaryCollapse.conePoints (ClosedBall 3) from
      e ▸ PtolemyBall.southHomeo_barycentre)

end Ptolemy.CollapseSignsSanity

end
