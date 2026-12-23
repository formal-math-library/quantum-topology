import Canon.Lemmas.Ptolemy.DecorationIndependence
import Canon.Lemmas.Ptolemy.DecorationUnipotent
import Canon.Lemmas.StatementNotions.Ptolemy.AvoidExcluded
import Canon.Lemmas.StatementNotions.Ptolemy.DeterminesOfCone
import Canon.Lemmas.StatementNotions.Ptolemy.ProjectiveCube
import Canon.Models.TruncatedDoubleAllCorners
import Canon.Ptolemy.Decoration.Sanity
import Canon.Ptolemy.Determines

/-!
# Tests for the representation determined by a Ptolemy point

When every cone point is a vertex a point determines exactly the representations of the generic
decorations in the manifold with its coordinates: then every point of the variety determines one,
it is boundary-unipotent and unique up to conjugation, and the coordinates have no zero. The
relation is unchanged by conjugation and follows changes of base point. On real projective space,
triangulated by eight tetrahedra, a point determines a representation with a value other than
`1`, and not the trivial one, and the zero assignment determines none. On the doubled truncated
tetrahedron four lines in general position determine the trivial representation, while one coset
at all vertices determines none. They determine it also when the same triangulation is turned by
the antipodal map, so that no cone point lies over a vertex; there too the zero assignment
determines none. The determined representations of a point are one conjugacy class of
boundary-unipotent representations when every cone point is a vertex, and wherever the cone points
lie the representation is fixed by the decoration.
-/

noncomputable section

namespace Ptolemy.DeterminesSanity

open Matrix Set
open scoped Manifold

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M} {x₀ x₁ : M} {n : ℕ}
  {c : τ → Index n → ℂ} {ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ}

/-- A conjugate of a determined representation is determined. -/
theorem determines_conj (hd : Determines g h x₀ c ρ) (a : SpecialLinearGroup (Fin n) ℂ) :
    Determines g h x₀ c ((MulAut.conj a).toMonoidHom.comp ρ) := by
  obtain ⟨z₀, γ, d, hgen, hco, hρ⟩ := hd
  have he : d.Equivalent (d.translate a) := ⟨a, fun p => rfl, fun _ _ _ => rfl⟩
  exact ⟨z₀, γ, d.translate a, he.isGeneric_iff.2 hgen, Sanity.hasCoordinates_of_equivalent he hco,
    fun p => congrArg (fun q => a * q * a⁻¹) (hρ p)⟩

/-- The relation follows a change of base point along any path. -/
theorem determines_changeBasePoint (hd : Determines g h x₀ c ρ) (δ : Path x₀ x₁) :
    Determines g h x₁ c
      (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom) := by
  obtain ⟨z₀, γ, d, hgen, hco, hρ⟩ := hd
  refine ⟨z₀, γ.trans δ, d, hgen, hco, fun p => ?_⟩
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  exact (congrArg ρ ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm_apply_apply _)).trans
    (hρ p)

section Compact

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- When every cone point is a vertex a point determines exactly the representations of the
generic decorations in the manifold with its coordinates. -/
theorem determines_iff (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) :
    Determines g h x₀ c ρ ↔
      ∃ d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n,
        d.IsGeneric ∧ d.HasCoordinates c ∧ d.rep = ρ :=
  determines_iff_exists_decoration g h hcone

/-- Then every point of the variety determines a representation. -/
theorem exists_determined (hord : g.IsOrdered)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (hc : c ∈ variety g n) :
    ∃ ρ, Determines g h x₀ c ρ := by
  obtain ⟨d, hgen, -, hco⟩ := g.exists_isUnipotentOn_hasCoordinates h hcone (y₀ := x₀) hord hc
  exact ⟨d.rep, (determines_iff hcone).2 ⟨d, hgen, hco, rfl⟩⟩

/-- It is boundary-unipotent. -/
theorem isUnipotentOn_of_determines
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)
    (hd : Determines g h x₀ c ρ) :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ := by
  obtain ⟨d, -, -, rfl⟩ := (determines_iff hcone).1 hd
  exact d.isUnipotentOn_boundary

/-- It is unique up to conjugation. -/
theorem conj_of_determines (hord : g.IsOrdered)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (hc : c ∈ variety g n)
    {ρ' : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ}
    (hd : Determines g h x₀ c ρ) (hd' : Determines g h x₀ c ρ') :
    ∃ a, ∀ p, ρ' p = a * ρ p * a⁻¹ := by
  obtain ⟨d, -, hco, rfl⟩ := (determines_iff hcone).1 hd
  obtain ⟨d', -, hco', rfl⟩ := (determines_iff hcone).1 hd'
  obtain ⟨a, ha, -⟩ := g.equivalent_of_hasCoordinates h hcone hord hc hco hco'
  exact ⟨a, ha⟩

/-- Only points of the variety determine a representation: the Ptolemy relations and the face
equations hold. -/
theorem mem_variety_of_determines (hord : g.IsOrdered)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)
    (hd : Determines g h x₀ c ρ) : c ∈ variety g n := by
  obtain ⟨d, hgen, hco, -⟩ := (determines_iff hcone).1 hd
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
  obtain ⟨c', hc', hco'⟩ := DecoratedRepresentation.exists_mem_variety hord hgen
  rwa [DecoratedRepresentation.eq_of_hasCoordinates hco hco']

/-- Coordinates with a zero determine nothing. -/
theorem ne_zero_of_determines (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)
    (hd : Determines g h x₀ c ρ) (t : τ) (p : Index n) : c t p ≠ 0 := by
  obtain ⟨d, hgen, hco, -⟩ := (determines_iff hcone).1 hd
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
  exact Sanity.coordinates_ne_zero d hgen hco t p
    ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)⟩

/-- So `ρ(c)` is one class: the determined representations of a point of the variety are the
conjugates of one boundary-unipotent representation, no more and no fewer. -/
theorem determined_eq_conjugacy_class (hord : g.IsOrdered)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (hc : c ∈ variety g n) :
    ∃ σ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ,
      FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) σ ∧
      ∀ σ', Determines g h x₀ c σ' ↔ ∃ a, ∀ p, σ' p = a * σ p * a⁻¹ := by
  obtain ⟨σ, hσ⟩ := exists_determined (x₀ := x₀) hord hcone hc
  refine ⟨σ, isUnipotentOn_of_determines hcone hσ,
    fun σ' => ⟨conj_of_determines hord hcone hc hσ, fun ⟨a, ha⟩ => ?_⟩⟩
  exact (MonoidHom.ext fun p => (ha p).symm : (MulAut.conj a).toMonoidHom.comp σ = σ') ▸
    determines_conj hσ a

variable [Finite τ]

omit [ConnectedSpace M] in
/-- The decoration fixes the representation: the loops that avoid the excluded points reach every
class of loops of the manifold. -/
theorem eq_of_agree (z₀ : ↥(g.excludedPoints h)ᶜ)
    (γ : Path (g.excludedMap h z₀) x₀)
    (d : DecoratedRepresentation g (ContinuousMap.id _) (g.inclExcluded h z₀) n)
    {σ σ' : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ}
    (hσ : ∀ p, σ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.map (g.excludedMap h) z₀ p)) =
        d.rep (FundamentalGroup.map (g.inclExcluded h) z₀ p))
    (hσ' : ∀ p, σ' (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.map (g.excludedMap h) z₀ p)) =
        d.rep (FundamentalGroup.map (g.inclExcluded h) z₀ p)) :
    σ = σ' := by
  refine MonoidHom.ext fun p => ?_
  obtain ⟨η, hη⟩ := g.exists_map_complementMap_excluded_eq h z₀ z₀
    (FundamentalGroup.toPath ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm p))
  have e : FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map (g.excludedMap h)
      z₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η))) = p :=
    (congrArg _ hη).trans ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).apply_symm_apply p)
  rw [← e, hσ, hσ']

end Compact

section Examples

open TruncatedDoubleFour (Manifold triangulation)

/-- The four lines determine the trivial representation. -/
theorem lines_determine :
    Determines triangulation.gluing triangulation.homeo Sanity.basePoint
      (fun _ p => Sanity.linesValue p) 1 :=
  (determines_iff Sanity.doubleCone).2
    ⟨_, Sanity.lines_isGeneric, Sanity.lines_hasCoordinates, rfl⟩

/-- One coset at all vertices has coordinates, one of them zero, and they determine no
representation. -/
theorem one_coset_determines_none :
    ((Sanity.constantDecoration fun _ => 1).HasCoordinates fun _ p =>
        (columnsMatrix (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) p.1 p.2.1).det) ∧
    ∀ ρ : FundamentalGroup Manifold Sanity.basePoint →* SpecialLinearGroup (Fin 2) ℂ,
      ¬ Determines triangulation.gluing triangulation.homeo Sanity.basePoint (fun _ p =>
        (columnsMatrix (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) p.1 p.2.1).det) ρ := by
  refine ⟨fun s ξ A hA p => ?_, fun ρ hd => ?_⟩
  · rw [Sanity.det_columnsMatrix_of_eq hA p.2.1]
    rfl
  · refine ne_zero_of_determines Sanity.doubleCone hd (0 : Fin 2) ⟨![1, 1, 0, 0], by decide⟩ ?_
    norm_num [Sanity.columnsMatrix_two, det_fin_two]

open scoped Canon.Models.DoubledTetrahedron in
open Canon.Models.DoubledTetrahedron in
/-- Also when no cone point is a vertex: turned by the antipodal map of the sphere, the doubled
tetrahedron has the four cone points on the equator off the vertices, and the four lines still
determine the trivial representation. -/
theorem lines_determine_off_vertices :
    ∃ (h : doubleGluing.space ≃ₜ BoundaryCollapse Manifold) (x₀ : Manifold),
      Disjoint (BoundaryCollapse.conePoints Manifold) (h '' doubleGluing.idealVertices) ∧
      Determines doubleGluing h x₀ (fun _ p => Sanity.linesValue p) 1 := by
  let a : doubleGluing.space ≃ₜ doubleGluing.space :=
    (kHomeoSphere.trans (Homeomorph.neg _)).trans kHomeoSphere.symm
  let e : doubleGluing.space → EuclideanSpace ℝ (Fin 4) := fun z => (kHomeoSphere z).1
  have hae : ∀ z, e (a z) = -e z := fun z =>
    congrArg Subtype.val (kHomeoSphere.apply_symm_apply _)
  have hv : ∀ v ∈ doubleGluing.idealVertices,
      e v 3 = 0 ∧ ∀ w ∈ doubleGluing.idealVertices, a v ≠ w := by
    rintro _ ⟨⟨t, k⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · show (toSphere ⟨t, ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩⟩).1 3 = 0
      fin_cases k <;> simp [toSphere, lift, minCoord]
    rintro _ ⟨⟨t', j⟩, rfl⟩ eq
    have e' : (toSphere ⟨t', ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩⟩).1 =
        -(toSphere ⟨t, ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩⟩).1 :=
      (congrArg e eq).symm.trans (hae _)
    have hp : ∀ (s : Fin 2) (i : Fin 4), 0 < ‖lift s (Pi.single i 1)‖⁻¹ := fun s i =>
      inv_pos.2 (norm_pos_iff.2 (lift_ne_zero s (single_mem_stdSimplex ℝ i)))
    have key : ∀ (r q : ℝ), 0 < r → 0 < q →
        r • lift t' (Pi.single j 1) ≠ -(q • lift t (Pi.single k 1)) := by
      intro r q hr hq e''
      have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) e''
      have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) e''
      have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) e''
      fin_cases j <;> fin_cases k <;> simp [lift] at e0 e1 e2 <;> linarith
    exact key _ _ (hp t' j) (hp t k) e'
  let h : doubleGluing.space ≃ₜ BoundaryCollapse Manifold := a.trans triangulation.homeo
  have hz : (doubleGluing.centre (0 : Fin 2)).1 ∉ doubleGluing.excludedPoints h := by
    rintro (hc | hc)
    · exact (doubleGluing.centre (0 : Fin 2)).2 hc
    · obtain ⟨v, hv', hve⟩ := triangulation.image_vertices.symm.subset hc
      have h3 := (hv v hv').1
      rw [triangulation.homeo.injective hve] at h3
      change (e (a _)) 3 = 0 at h3
      rw [hae] at h3
      change -(toSphere ⟨(0 : Fin 2), TetrahedralGluing.simplexCentre⟩).1 3 = 0 at h3
      rw [neg_eq_zero] at h3
      change ‖lift 0 (fun _ => 1 / 4)‖⁻¹ * (sgn 0 * minCoord fun _ => (1 : ℝ) / 4) = 0 at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact norm_ne_zero_iff.2 (lift_ne_zero (0 : Fin 2) TetrahedralGluing.simplexCentre.2)
          (inv_eq_zero.1 h4)
      · simp [sgn, minCoord] at h4
  let d : DecoratedRepresentation doubleGluing (ContinuousMap.id _)
      (⟨(doubleGluing.centre (0 : Fin 2)).1, fun hv => hz (Or.inl hv)⟩ :
        ↥(doubleGluing.idealVerticesᶜ)) 2 :=
    { rep := 1
      coset := fun _ _ i => Sanity.lines i
      coset_crossing := fun _ _ _ _ => rfl
      coset_equivariant := fun _ _ _ _ => by simp }
  refine ⟨h, _, Set.disjoint_left.2 fun p hp hp' => ?_, ⟨_, hz⟩, Path.refl _, d, ?_, ?_,
    fun _ => rfl⟩
  · obtain ⟨v, hv', rfl⟩ := hp'
    obtain ⟨w, hw, hwe⟩ := triangulation.image_vertices.symm.subset hp
    exact (hv v hv').2 w hw (triangulation.homeo.injective hwe).symm
  · have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := Manifold)
    intro s ξ A hA p hp
    exact Sanity.lines_isGeneric s (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _))
      A hA p hp
  · have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := Manifold)
    intro s ξ A hA p
    exact Sanity.lines_hasCoordinates s
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)) A hA p

open scoped Canon.Models.DoubledTetrahedron in
open Canon.Models.DoubledTetrahedron in
/-- The zero assignment determines no representation also where the manifold has cone points and
none of them is a vertex, as on the turned doubled tetrahedron. -/
theorem exists_zero_determines_none_off_vertices :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (τ : Type)
      (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M) (x₀ : M),
      (BoundaryCollapse.conePoints M).Nonempty ∧
      Disjoint (BoundaryCollapse.conePoints M) (h '' g.idealVertices) ∧
      ∀ ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin 2) ℂ,
        ¬ Determines g h x₀ (fun _ _ => 0) ρ := by
  obtain ⟨h, x₀, hd, -⟩ := lines_determine_off_vertices
  refine ⟨Manifold, inferInstance, inferInstance, _, _, h, x₀,
    ⟨_, triangulation.image_vertices.subset ⟨_, ⟨((0 : Fin 2), 0), rfl⟩, rfl⟩⟩, hd,
    fun ρ ⟨z₀, _, d, hgen, hco, _⟩ => ?_⟩
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := Manifold)
  obtain ⟨ξ, -⟩ := (triangulation.gluing.bijective_quotientMap_complementMap triangulation.homeo
    Sanity.doubleCone _ (doubleGluing.centre (0 : Fin 2))).2
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _))
  exact Sanity.coordinates_ne_zero d hgen hco (0 : Fin 2) ⟨![1, 1, 0, 0], by decide⟩ ⟨ξ⟩ rfl

open ProjectiveCube in
/-- On projective space the zero assignment, the coordinates of any decoration by one coset,
determines no representation. -/
theorem projective_zero_determines_none (x₀ : ProjectiveSpace)
    (ρ : FundamentalGroup ProjectiveSpace x₀ →* SpecialLinearGroup (Fin 2) ℂ) :
    ¬ Determines CubeDecoration.gluing ProjectiveCube.triangulation x₀
      (fun _ (_ : Index 2) => 0) ρ := fun hd =>
  ne_zero_of_determines (conePoints_subset _) hd (false, false, false)
    ⟨![1, 1, 0, 0], by decide⟩ rfl

open ProjectiveCube in
/-- On projective space the coordinates of the cube decoration determine a representation that
is not trivial, and do not determine the trivial one. -/
theorem projective_determines :
    ∃ (x₀ : ProjectiveSpace)
      (ρ : FundamentalGroup ProjectiveSpace x₀ →* SpecialLinearGroup (Fin 2) ℂ),
      Determines CubeDecoration.gluing ProjectiveCube.triangulation x₀ CubeDecoration.coordinates
          ρ ∧
      ρ ≠ 1 ∧
      ¬ Determines CubeDecoration.gluing ProjectiveCube.triangulation x₀
        CubeDecoration.coordinates 1 := by
  obtain ⟨d, hgen, hco, ⟨p, hp, -⟩, -⟩ := CubeDecoration.exists_decoration
  have hcone := conePoints_subset (ProjectiveCube.triangulation ''
    CubeDecoration.gluing.idealVertices)
  have hbij := CubeDecoration.gluing.bijective_quotientMap_complementMap _ hcone
  set ι := CubeDecoration.gluing.complementMap ProjectiveCube.triangulation hcone
  let d' := d.pushforward (Path.refl (ι CubeDecoration.base)) hbij
  have hd' : d'.IsGeneric ∧ d'.HasCoordinates CubeDecoration.coordinates :=
    ⟨DecoratedRepresentation.IsGeneric.pushforward _ hbij hgen,
      DecoratedRepresentation.HasCoordinates.pushforward _ hbij hco⟩
  have hne : d'.rep ≠ 1 := fun e => hp (by
    rw [← DecoratedRepresentation.pushforward_rep (Path.refl _) hbij d p]
    exact DFunLike.congr_fun e _)
  refine ⟨_, d'.rep, (determines_iff hcone).2 ⟨d', hd'.1, hd'.2, rfl⟩, hne, fun h1 => hne ?_⟩
  have hmem : CubeDecoration.coordinates ∈ variety CubeDecoration.gluing 2 := by
    obtain ⟨c, hc, hdc⟩ :=
      DecoratedRepresentation.exists_mem_variety CubeDecoration.gluing_isOrdered hd'.1
    rwa [DecoratedRepresentation.eq_of_hasCoordinates hd'.2 hdc]
  obtain ⟨a, ha⟩ := conj_of_determines CubeDecoration.gluing_isOrdered hcone hmem h1
    ((determines_iff hcone).2 ⟨d', hd'.1, hd'.2, rfl⟩)
  exact MonoidHom.ext fun q => by simp [ha q]

end Examples

end Ptolemy.DeterminesSanity

end
