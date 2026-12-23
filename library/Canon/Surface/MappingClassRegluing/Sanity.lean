import Canon.Lemmas.FiniteTypeFoundations.Regluing.TwoSided
import Canon.Lemmas.FurtherTheory.MappingClassRegluing.ClosedSurface
import Canon.Lemmas.FurtherTheory.MappingClassRegluing.Lens
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.CliffordRegluing
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.Surface.CliffordQuarterTurn
import Canon.Lemmas.Surface.MappingClassRegluingRepresentative
import Canon.Lemmas.Surface.MappingClassRegluingTorelli
import Canon.Lemmas.Surface.Marked.Closed
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TwoPointSwap
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Kirby.Surgery.Sanity
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Manifold3.OrientedRegluing.Sanity
import Canon.Surface.MappingClassGroup.Sanity
import Canon.Surface.MappingClassRegluing

/-!
# Tests for the regluing by a mapping class

The identity class, the underlying regluing by the extension of a representative, the uniqueness
of the extension, the independence of the representative with the orientation, the homology spheres
of Torelli classes, splittings of every genus, classes of the Clifford torus that keep and that
change the sphere, one of them the inverse of the other, the lens space `L(4, 1)`, closed surfaces
filling the Heegaard surface, a class that does not extend, and the absence of a regluing by the
identity of a manifold without pieces.
-/

noncomputable section

namespace Surface

open Set Topology
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {H₁ H₂ : Set M} {e : S → M} {φ : Mod o (∅ : Set S)}

/-- The identity class leaves the manifold as it is, whatever the orientation of the surface. -/
theorem isMappingClassRegluing_one [CompactSpace S] (g : ℕ) (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (he : IsEmbedding e) (hr : range e ⊆ H₁ ∩ H₂) :
    IsMappingClassRegluing o oM H₁ H₂ e 1 oM :=
  ⟨inferInstance, ⟨g, hH⟩, he, hr, 1, Homeomorph.refl _, rfl, fun _ _ h => h, fun _ _ => rfl,
    Manifold3.isOrientedRegluing_id hs⟩

/-- An example: the 2-sphere as the equator between two hemispheres of the 3-sphere, which split
it with genus zero, and its identity class. -/
theorem isMappingClassRegluing_one_equator
    (o₂ : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      range ι = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} ∧
        IsMappingClassRegluing o₂ o₃
          {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0}
          {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}
          ι 1 o₃ := by
  let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hv : ∀ x : EuclideanSpace ℝ (Fin 4), ⟪x, v⟫ = x 0 := fun x => by
    simp [v, EuclideanSpace.inner_single_right]
  have hH := Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4))
    (by simp) v (by simp [v])
  have hs := Manifold3.isTwoSidedSplitting_hemispheres (v := v) (by simp [v])
  simp only [hv] at hH hs
  let L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun x => WithLp.toLp 2 (Fin.cons 0 x.ofLp)
  have hL : Isometry L := Isometry.of_dist_eq fun x y => by
    simp [L, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  have hL0 : L 0 = 0 := PiLp.ext fun i => by refine Fin.cases ?_ ?_ i <;> simp [L]
  let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x =>
    ⟨L x, by
      rw [mem_sphere_zero_iff_norm, ← dist_zero_right, ← hL0, hL.dist_eq, dist_zero_right]
      exact norm_eq_of_mem_sphere x⟩
  have hι : Isometry ι := Isometry.of_dist_eq fun x y => hL.dist_eq x.1 y.1
  have hr : range ι = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} := by
    ext y
    refine ⟨fun ⟨x, hx⟩ => hx ▸ by simp [ι, L], fun hy => ?_⟩
    have e : L (WithLp.toLp 2 (Fin.tail (y : EuclideanSpace ℝ (Fin 4)).ofLp)) = y :=
      PiLp.ext fun i => by
        refine Fin.cases ?_ ?_ i
        · simpa [L] using hy.symm
        · intro j; simp [L, Fin.tail]
    refine ⟨⟨WithLp.toLp 2 (Fin.tail (y : EuclideanSpace ℝ (Fin 4)).ofLp), ?_⟩, Subtype.ext e⟩
    have hy1 := hL.dist_eq (WithLp.toLp 2 (Fin.tail (y : EuclideanSpace ℝ (Fin 4)).ofLp)) 0
    rw [e, hL0, dist_zero_right, dist_zero_right, norm_eq_of_mem_sphere] at hy1
    rw [mem_sphere_zero_iff_norm]
    exact hy1.symm
  refine ⟨ι, hr, isMappingClassRegluing_one 0 hH hs hι.isEmbedding ?_⟩
  rw [hr]
  exact fun x (hx : (x : EuclideanSpace ℝ (Fin 4)) 0 = 0) => ⟨hx.ge, hx.le⟩

/-- Without the orientation it is the regluing by an extension of a representative. -/
theorem IsMappingClassRegluing.exists_isRegluing
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) :
    ∃ (f : diffeoGroup o (∅ : Set S)) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)),
      QuotientGroup.mk f = φ ∧
        (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x)) ∧
        (∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y) ∧ Manifold3.IsRegluing H₁ H₂ ψ N := by
  obtain ⟨-, -, -, -, f, ψ, hf, he, hi, hr⟩ := h
  exact ⟨f, ψ, hf, he, hi, hr.isRegluing⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The extension of a representative by the identity is unique. -/
theorem extension_unique (f : diffeoGroup o (∅ : Set S))
    {ψ ψ' : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}
    (h : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x))
    (hi : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y)
    (h' : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ' y : M) = e ((f : S ≃ₜ S) x))
    (hi' : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ' y = y) : ψ = ψ' := by
  ext y
  by_cases hy : (y : M) ∈ range e
  · obtain ⟨x, hx⟩ := hy
    rw [h y x hx.symm, h' y x hx.symm]
  · rw [hi y hy, hi' y hy]

/-- The manifold of a class of the whole Heegaard surface is the same for all representatives. -/
theorem IsMappingClassRegluing.nonempty_homeomorph_of_whole {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {oN' : Manifold.Orientation (𝓡 3) N'} (he : range e = H₁ ∩ H₂)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : IsMappingClassRegluing o oM H₁ H₂ e φ oN') : Nonempty (N ≃ₜ N') := by
  have := h.1
  exact nonempty_homeomorph_of_range_eq he h h'

/-- The same for a surface that meets the rest of the Heegaard surface in its boundary only, as
the surface less a disc does. -/
theorem IsMappingClassRegluing.nonempty_homeomorph_of_frontier {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {oN' : Manifold.Orientation (𝓡 3) N'}
    (hfr : ∀ x : S, e x ∈ closure ((H₁ ∩ H₂) \ range e) → x ∈ I.boundary S)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : IsMappingClassRegluing o oM H₁ H₂ e φ oN') : Nonempty (N ≃ₜ N') := by
  have := h.1
  exact nonempty_homeomorph hfr h h'

/-- The oriented manifold does not depend on the representative: two manifolds of one class of a
surface meeting the rest of the Heegaard surface only in its boundary are connected and
homeomorphic by a map which is smooth and orientation preserving on a nonempty open set. -/
theorem IsMappingClassRegluing.exists_homeomorph_orientation {M N N' : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {oN' : Manifold.Orientation (𝓡 3) N'} {H₁ H₂ : Set M} {e : S → M}
    (hfr : ∀ x : S, e x ∈ closure ((H₁ ∩ H₂) \ range e) → x ∈ I.boundary S)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : IsMappingClassRegluing o oM H₁ H₂ e φ oN') :
    ConnectedSpace N ∧ ∃ (Φ : N ≃ₜ N') (U : Set N), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ y ∧ oN.PreservesAt oN' Φ y :=
  exists_homeomorph_preservesAt hfr h h'

/-- The same for the source's surface of genus `g` with one boundary circle, without further
hypothesis. -/
theorem IsMappingClassRegluing.exists_homeomorph_orientation_of_isOfType {S M N N' : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    [IsManifold (𝓡 3) ∞ N'] {o : Manifold.Orientation (𝓡∂ 2) S}
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {oN' : Manifold.Orientation (𝓡 3) N'} {H₁ H₂ : Set M} {e : S → M} {φ : Mod o (∅ : Set S)}
    {g : ℕ} (hS : IsOfType S g 1 0)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : IsMappingClassRegluing o oM H₁ H₂ e φ oN') :
    ConnectedSpace N ∧ ∃ (Φ : N ≃ₜ N') (U : Set N), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ y ∧ oN.PreservesAt oN' Φ y := by
  obtain ⟨-, ⟨g', hH⟩, he, hr, -⟩ := id h
  exact exists_homeomorph_preservesAt (mem_boundary_of_isOfType hS hH he hr) h h'

/-- The source's fact: the manifold of a Torelli class of a surface of genus `g` with one boundary
circle in the Heegaard surface of a simply connected manifold, as the 3-sphere, is an integral
homology sphere. -/
theorem IsMappingClassRegluing.isIntegralHomologySphere_of_mem_torelliGroup {S M N : Type}
    [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡∂ 2) S} {oM : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M} {e : S → M} {φ : Mod o (∅ : Set S)}
    {g : ℕ} (hS : IsOfType S g 1 0) (hφ : φ ∈ torelliGroup o)
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  obtain ⟨n₀, hpc, hone⟩ := forall_hom_eq_one_of_mem_torelliGroup hS hφ h
  have := h.t2Space_compactSpace.1
  have := h.t2Space_compactSpace.2
  refine Manifold3.isIntegralHomologySphere_of_abelianization (by simp) n₀
    ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact (DFunLike.congr_fun (hone _ Abelianization.of) a).trans
    (DFunLike.congr_fun (hone _ Abelianization.of) b).symm

/-- The splittings of the 3-sphere of every genus are examples: the closed surface of genus `g`
is their Heegaard surface, and its identity class gives the sphere with its orientation. -/
theorem exists_isMappingClassRegluing_standard (g : ℕ)
    (o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e : standard g → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardSplitting g H₁ H₂ ∧ range e = H₁ ∩ H₂ ∧
        IsMappingClassRegluing (standardOrientation g) o₃ H₁ H₂ e 1 o₃ := by
  obtain ⟨H₁, H₂, hH⟩ := Manifold3.exists_isHeegaardSplitting_sphere g
  obtain ⟨ι⟩ := hH.nonempty_homeomorph_inter_standard
  have : CompactSpace ↥(H₁ ∩ H₂) :=
    isCompact_iff_compactSpace.1 (hH.isCompact_fst.inter_right hH.isCompact_snd.isClosed)
  have : CompactSpace (standard g) := ι.compactSpace
  have hr : range (fun x => (ι.symm x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      H₁ ∩ H₂ := by
    rw [range_comp' Subtype.val ι.symm, ι.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  exact ⟨H₁, H₂, _, hH, hr, isMappingClassRegluing_one g hH
    (FiniteTypeFoundations.Regluing.isTwoSidedSplitting hH)
    (IsEmbedding.subtypeVal.comp ι.symm.isEmbedding) hr.subset⟩

/-- The surface is compact. -/
theorem IsMappingClassRegluing.compactSpace (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) :
    CompactSpace S :=
  h.1

/-- A manifold that is reglued is compact and connected, having a Heegaard splitting. -/
theorem IsMappingClassRegluing.compactSpace_connectedSpace
    (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) : CompactSpace M ∧ ConnectedSpace M := by
  obtain ⟨-, ⟨g, hg⟩, -⟩ := h
  exact ⟨hg.compactSpace, hg.connectedSpace⟩

/-- The surface sits in the Heegaard surface without self-crossings. -/
theorem IsMappingClassRegluing.injective (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) :
    Function.Injective e :=
  h.2.2.1.injective

/-- The surface lies in both pieces. -/
theorem IsMappingClassRegluing.mem_inter (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) (x : S) :
    e x ∈ H₁ ∩ H₂ :=
  h.2.2.2.1 ⟨x, rfl⟩

/-- With no pieces nothing is obtained. -/
theorem not_isMappingClassRegluing_empty [Nonempty N] :
    ¬ IsMappingClassRegluing o oM (∅ : Set M) ∅ e φ oN := by
  rintro ⟨-, -, -, -, _, _, -, -, -, -, -, j₁, j₂, -, -, hu, -⟩
  obtain ⟨y⟩ := (inferInstance : Nonempty N)
  have hy : y ∈ j₁ '' ∅ ∪ j₂ '' ∅ := hu ▸ mem_univ y
  simp at hy

/-- A splitting of the 3-sphere is never reglued to the Euclidean space by a mapping class. -/
theorem not_isMappingClassRegluing_euclideanSpace
    {o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {A B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (ι : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (φ : Mod o (∅ : Set S)) (oR : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsMappingClassRegluing o o₃ A B ι φ oR := by
  rintro ⟨-, -, -, -, _, χ, -, -, -, h⟩
  exact Manifold3.not_isOrientedRegluing_euclideanSpace χ oR h

/-- A closed surface sits in a Heegaard surface only as the whole of it, as the source's `Σ_g`
does in `∂H_g`; so it has the genus of the splitting. -/
theorem IsMappingClassRegluing.range_eq_of_closed [I.Boundaryless] [Nonempty S]
    (hE : Module.finrank ℝ E = 2) (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN) :
    range e = H₁ ∩ H₂ := by
  obtain ⟨hc, ⟨g, hH⟩, he, hr, -⟩ := h
  exact FurtherTheory.range_eq_of_isHeegaardSplitting hH
    (FurtherTheory.isPlanarAt_of_boundaryless I hE) he hr

/-- For a closed surface the oriented manifold does not depend on the representative, without
further hypothesis. -/
theorem IsMappingClassRegluing.exists_homeomorph_orientation_of_closed [I.Boundaryless]
    [Nonempty S] {M N N' : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {oN' : Manifold.Orientation (𝓡 3) N'} {H₁ H₂ : Set M} {e : S → M}
    (hE : Module.finrank ℝ E = 2) (h : IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : IsMappingClassRegluing o oM H₁ H₂ e φ oN') :
    ConnectedSpace N ∧ ∃ (Φ : N ≃ₜ N') (U : Set N), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ y ∧ oN.PreservesAt oN' Φ y :=
  h.exists_homeomorph_orientation (fun x hx => by simp [h.range_eq_of_closed hE] at hx) h'

/-- A closed surface of positive genus has no manifold along the equator of the 3-sphere: no
class of the torus reglues the two hemispheres, whatever the map of the torus to the sphere. -/
theorem not_isMappingClassRegluing_torus_equator
    {o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (ι : Circle × Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (φ : Mod o₂ (∅ : Set (Circle × Circle))) :
    ¬ IsMappingClassRegluing o₂ o₃
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0}
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}
      ι φ oN := by
  intro h
  have hr := h.range_eq_of_closed (by simp [Module.finrank_prod])
  let L : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) :=
    fun x => WithLp.toLp 2 (Fin.tail x.ofLp)
  have hL : ∀ y : ↥(range ι), L (y.1 : EuclideanSpace ℝ (Fin 4)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y => by
    have h0 : (y.1 : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
      le_antisymm (hr.subset y.2).2 (hr.subset y.2).1
    have h1 := norm_eq_of_mem_sphere y.1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ, h0] at h1
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simpa [L, Fin.tail] using h1
  have : CompactSpace ↥(range ι) :=
    isCompact_iff_compactSpace.1 (isCompact_range h.2.2.1.continuous)
  have hL' : Continuous L := (PiLp.continuous_toLp 2 _).comp
    ((continuous_pi fun i : Fin 3 => continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _))
  let E₂ : ↥(range ι) ≃ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Equiv.ofBijective (fun y => ⟨L (y.1 : EuclideanSpace ℝ (Fin 4)), hL y⟩)
      ⟨fun y y' e => Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (le_antisymm (hr.subset y.2).2 (hr.subset y.2).1).trans
            (le_antisymm (hr.subset y'.2).2 (hr.subset y'.2).1).symm
        · exact congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
            (v : EuclideanSpace ℝ (Fin 3)) j) e)),
      fun z => by
        let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
          ⟨WithLp.toLp 2 (Fin.cons 0 (z : EuclideanSpace ℝ (Fin 3)).ofLp), by
            have hz := norm_eq_of_mem_sphere z
            rw [EuclideanSpace.norm_eq] at hz
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
            simpa using hz⟩
        exact ⟨⟨x, hr.symm.subset ⟨by simp [x], by simp [x]⟩⟩,
          Subtype.ext (PiLp.ext fun j => by simp [L, x, Fin.tail])⟩⟩
  exact MarkedModel.not_nonempty_torus_homeomorph_sphere ⟨h.2.2.1.toHomeomorph.trans
    (Continuous.homeoOfEquivCompactToT2 (f := E₂)
      ((hL'.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))⟩

section Clifford

open Manifold3 WRT.Clifford

/-- Conjugation of both complex coordinates of `ℝ⁴`. -/
def coordConjugation : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    ![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ, LinearIsometryEquiv.refl ℝ ℝ,
      LinearIsometryEquiv.neg ℝ]

/-- Conjugation of both complex coordinates, on the 3-sphere. -/
def sphereConjugation : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  coordConjugation.toHomeomorph.subtype fun x => by simp

/-- Conjugation keeps the two closed solid tori. -/
theorem sphereConjugation_mem_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereConjugation x ∈ WRT.Clifford.lower ↔ x ∈ WRT.Clifford.lower) ∧ (sphereConjugation x ∈ WRT.Clifford.upper ↔ x ∈ WRT.Clifford.upper) := by
  simp [mem_lower_iff, mem_upper_iff, normSq₂, sphereConjugation, coordConjugation]

/-- On the Clifford torus conjugation inverts both circles. -/
theorem sphereConjugation_bicollar (z w : Circle) :
    sphereConjugation (bicollar ((z, w), 0)) = bicollar ((z⁻¹, w⁻¹), 0) := by
  ext i
  fin_cases i <;>
    simp [sphereConjugation, coordConjugation, bicollar, Complex.spherePair]

/-- Conjugation of both coordinates keeps every orientation of the sphere. -/
theorem preservesAt_sphereConjugation_symm
    (o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    o₃.PreservesAt o₃ sphereConjugation.symm x := by
  have hsymm : (coordConjugation.symm : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] _) = coordConjugation := by
    ext y i
    fin_cases i <;> simp [coordConjugation] <;> rfl
  have hdet : 0 < LinearMap.det (coordConjugation.symm.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    rw [hsymm, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, LinearMap.toMatrix_apply, coordConjugation,
      EuclideanSpace.basisFun_apply]
  have hp := (Manifold.preserves_sphereEquiv_iff 3 coordConjugation.symm).2 hdet
  rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o₃ with rfl | rfl
  · exact hp x
  · exact Manifold.Orientation.preservesAt_neg_neg_iff.2 (hp x)

/-- The torus is carried onto the common boundary of the two closed solid tori. -/
theorem range_bicollar_zero : range (fun x : Circle × Circle => bicollar (x, 0)) =
    (WRT.Clifford.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∩ (↑WRT.Clifford.lower)ᶜ := by
  rw [← compl_union, union_comm, ← image_bicollar_zero]
  ext y
  simp

/-- The Clifford torus is two-sided. -/
theorem isTwoSidedSplitting_clifford :
    IsTwoSidedSplitting (WRT.Clifford.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
      (↑WRT.Clifford.lower)ᶜ := by
  let ι : Circle × Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => bicollar (x, 0)
  have hb : IsOpenEmbedding bicollar :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap contMDiff_bicollar.continuous
      injective_bicollar isLocalDiffeomorph_bicollar.isLocalHomeomorph.isOpenMap
  have hι : IsEmbedding ι := hb.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let h := hι.toHomeomorph.trans (Homeomorph.setCongr range_bicollar_zero)
  refine ⟨WRT.Clifford.upper.2.isClosed_compl, WRT.Clifford.lower.2.isClosed_compl, ?_,
    (WRT.Clifford.upper.2.isClosed_compl.inter WRT.Clifford.lower.2.isClosed_compl).isCompact,
    fun p => bicollar (h.symm p.1, p.2),
    hb.comp (h.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding, fun x => ⟨?_, fun t => ?_⟩⟩
  · rw [← compl_inter, inter_comm, disjoint_lower_upper.inter_eq, compl_empty]
  · exact congrArg Subtype.val (h.apply_symm_apply x)
  · simp only [mem_compl_iff, SetLike.mem_coe, bicollar_mem_upper_iff, bicollar_mem_lower_iff,
      not_lt, and_self]

/-- An example of genus one with a class other than the identity: the Clifford torus of the
3-sphere and the class of `(z, w) ↦ (z⁻¹, w⁻¹)`, which is not the identity class.
Conjugation of both coordinates extends it over both solid tori, so the sphere is obtained. -/
theorem exists_isMappingClassRegluing_clifford_ne_one
    (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ φ : Mod o₂ (∅ : Set (Circle × Circle)), φ ≠ 1 ∧
      IsMappingClassRegluing o₂ o₃
        (WRT.Clifford.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ (↑WRT.Clifford.lower)ᶜ
        (fun x => bicollar (x, 0)) φ o₃ := by
  obtain ⟨g, hg, hgv⟩ := MappingClassGroupSanity.exists_mem_diffeoGroup_torus o₂
    (a := -1) (b := 0) (c := 0) (d := -1) (by norm_num)
  have hv : ∀ z w : Circle, g (z, w) = (z⁻¹, w⁻¹) := fun z w => by simp [hgv]
  have hne : (QuotientGroup.mk ⟨g, hg⟩ : Mod o₂ (∅ : Set (Circle × Circle))) ≠ 1 := fun h => by
    have h' := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 0)
      ((MappingClassGroupSanity.mk_eq_mk_torus_iff o₂ ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩ 1 ⟨g, hg⟩ 1
        (fun z w => by simp [hv]) (fun z w => by simp) _ _ rfl rfl).1 h)
    simp at h'
  have hR : ∀ x, (sphereConjugation x ∈ (WRT.Clifford.upper : Set _)ᶜ ∩ (↑WRT.Clifford.lower)ᶜ) ↔
      x ∈ (WRT.Clifford.upper : Set _)ᶜ ∩ (↑WRT.Clifford.lower)ᶜ := fun x => by
    simp [(sphereConjugation_mem_iff x).1, (sphereConjugation_mem_iff x).2]
  have hb : IsOpenEmbedding bicollar :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap contMDiff_bicollar.continuous
      injective_bicollar isLocalDiffeomorph_bicollar.isLocalHomeomorph.isOpenMap
  refine ⟨QuotientGroup.mk ⟨g, hg⟩, hne, inferInstance, ⟨1, WRT.Clifford.isHeegaardSplitting⟩,
    hb.isEmbedding.comp (isEmbedding_prodMkLeft 0), range_bicollar_zero.subset, ⟨g, hg⟩,
    sphereConjugation.subtype fun x => (hR x).symm, rfl, ?_, fun y hy => ?_, ?_⟩
  · rintro y ⟨z, w⟩ hy
    change sphereConjugation (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [hy, sphereConjugation_bicollar]
    simp [hv]
  · exact absurd (range_bicollar_zero.symm.subset y.2) hy
  · refine isOrientedRegluing_of_extends isTwoSidedSplitting_clifford sphereConjugation ?_
      (fun x _ => ?_) (fun x _ => preservesAt_sphereConjugation_symm o₃ x)
      (Homeomorph.isHomeomorph _) fun _ => rfl
    · ext x
      refine ⟨?_, fun hx => ⟨sphereConjugation.symm x, ?_, sphereConjugation.apply_symm_apply x⟩⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [(sphereConjugation_mem_iff y).1] using hy
      · have h := (sphereConjugation_mem_iff (sphereConjugation.symm x)).1
        rw [Homeomorph.apply_symm_apply] at h
        simpa [← h] using hx
    · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
      exact (ContMDiff.codRestrict_sphere (n := 3)
        ((coordConjugation.symm.contDiff (n := ∞)).contMDiff.comp (contMDiff_coe_sphere (n := 3)))
        fun x => (sphereConjugation.symm x).2).contMDiffAt

/-- A class of the Clifford torus that changes the manifold: regluing by the class of
`(z, w) ↦ (w⁻¹, z)` never gives a manifold homeomorphic to the sphere. -/
theorem exists_isMappingClassRegluing_changes_sphere
    (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ φ : Mod o₂ (∅ : Set (Circle × Circle)), ∀ (N : Type) [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oN : Manifold.Orientation (𝓡 3) N),
      IsMappingClassRegluing o₂ o₃
        (WRT.Clifford.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ (↑WRT.Clifford.lower)ᶜ
        (fun x => bicollar (x, 0)) φ oN →
        ¬ Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨g, hg, hgv⟩ := MappingClassGroupSanity.exists_mem_diffeoGroup_torus o₂
    (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num)
  refine ⟨QuotientGroup.mk ⟨g, hg⟩, fun N _ _ _ oN h ⟨e⟩ => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact IsMappingClassRegluing.not_simplyConnectedSpace_of_quarterTurn
    (f := ⟨g, hg⟩) (fun z w => by simp [hgv]) h
    (e.toHomotopyEquiv.simplyConnectedSpace)

/-- The identity class of the Clifford torus gives integral homology spheres only, as it gives
the sphere. -/
theorem isIntegralHomologySphere_of_isMappingClassRegluing_one
    {o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsMappingClassRegluing o₂ o₃
      (WRT.Clifford.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ (↑WRT.Clifford.lower)ᶜ
      (fun x => bicollar (x, 0)) 1 oN) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  have hs := isMappingClassRegluing_one (o := o₂) (oM := o₃) 1 WRT.Clifford.isHeegaardSplitting
    isTwoSidedSplitting_clifford h.2.2.1 h.2.2.2.1
  obtain ⟨e⟩ := hs.nonempty_homeomorph_of_whole range_bicollar_zero h
  exact isIntegralHomologySphere_sphere.of_homeomorph e (by simp)

/-- The torus is carried onto the common boundary of the two solid tori in the other order. -/
theorem range_bicollar_zero' : range (fun x : Circle × Circle => bicollar (x, 0)) =
    (WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∩ (↑WRT.Clifford.upper)ᶜ := by
  rw [range_bicollar_zero, inter_comm]

/-- The direction of the gluing: with the torus `|z₂| ≥ |z₁|` as the first piece, the class of
`(z, w) ↦ (z w, z⁻¹)` gives the sphere with its orientation. -/
theorem isMappingClassRegluing_clifford_sphere
    (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (f : diffeoGroup o₂ (∅ : Set (Circle × Circle)))
    (hf : ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (z * w, z⁻¹)) :
    IsMappingClassRegluing o₂ o₃ (WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
      (↑WRT.Clifford.upper)ᶜ (fun x => bicollar (x, 0)) (QuotientGroup.mk f) o₃ := by
  have hb : IsOpenEmbedding bicollar :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap contMDiff_bicollar.continuous
      injective_bicollar isLocalDiffeomorph_bicollar.isLocalHomeomorph.isOpenMap
  have he := hb.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let e' := he.toHomeomorph.trans (Homeomorph.setCongr range_bicollar_zero')
  let ψ := e'.symm.trans ((f : Circle × Circle ≃ₜ Circle × Circle).trans e')
  have hψ : ∀ y : ↥((WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∩
      (↑WRT.Clifford.upper)ᶜ), ∀ x : Circle × Circle,
      (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = bicollar (x, 0) →
      (ψ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        bicollar ((f : Circle × Circle ≃ₜ Circle × Circle) x, 0) := fun y x hy => by
    obtain rfl : y = e' x := Subtype.ext hy
    simp only [ψ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  have hH := WRT.Clifford.isHeegaardSplitting.symm
  refine ⟨inferInstance, ⟨1, hH⟩, he, range_bicollar_zero'.subset, f, ψ, rfl, hψ,
    fun y hy => absurd (range_bicollar_zero'.symm.subset y.2) hy, ?_⟩
  refine Manifold3.CliffordRegluing.isOrientedRegluing_sphere o₃
    (FiniteTypeFoundations.Regluing.isTwoSidedSplitting hH) ψ fun y z w hy => ?_
  rw [hψ y (z, w) hy, hf]

/-- The direction of the gluing: the inverse class never gives the sphere. -/
theorem not_isMappingClassRegluing_clifford_inverse
    (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o₃ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (f : diffeoGroup o₂ (∅ : Set (Circle × Circle)))
    (hf : ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (z * w, z⁻¹)) :
    ¬ IsMappingClassRegluing o₂ o₃ (WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
      (↑WRT.Clifford.upper)ᶜ (fun x => bicollar (x, 0)) (QuotientGroup.mk f⁻¹) o₃ := fun h => by
  obtain ⟨-, -, he, hr, f₀, ψ₀, hψ₀⟩ := isMappingClassRegluing_clifford_sphere o₂ o₃ f hf
  have hsc : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let e' := he.toHomeomorph.trans (Homeomorph.setCongr range_bicollar_zero')
  let ψ := e'.symm.trans ((f : Circle × Circle ≃ₜ Circle × Circle).symm.trans e')
  have hψ : ∀ y : ↥((WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∩
      (↑WRT.Clifford.upper)ᶜ), ∀ x : Circle × Circle,
      (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = bicollar (x, 0) →
      (ψ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        bicollar ((f : Circle × Circle ≃ₜ Circle × Circle).symm x, 0) := fun y x hy => by
    obtain rfl : y = e' x := Subtype.ext hy
    simp only [ψ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  have hN := IsMappingClassRegluing.isRegluing_extension
    (fun x hx => by simp [range_bicollar_zero'] at hx) h (ψ' := ψ) rfl hψ
    (fun y hy => absurd (range_bicollar_zero'.symm.subset y.2) hy)
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  refine Manifold3.CliffordRegluing.not_simplyConnectedSpace ⟨fun z => z⁻¹, continuous_inv⟩
    (fun y z w hy => ⟨w⁻¹, z * w, ?_, inv_inv w⟩) hN hsc
  rw [hψ y (z, w) hy]
  congr 3
  rw [Homeomorph.symm_apply_eq, hf]
  simp [mul_comm]

/-- The value `L(4, 1)`: the class of `(z, w) ↦ (z⁴ w, z⁻¹)` of the Clifford torus gives the
orbit space of the sphere by the fourth roots of unity, oriented by the sphere, which is the
oriented lens space `L(4, 1)`. -/
theorem isMappingClassRegluing_clifford_lens
    (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (f : diffeoGroup o₂ (∅ : Set (Circle × Circle)))
    (hf : ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (z ^ 4 * w, z⁻¹)) :
    IsMappingClassRegluing o₂ (Manifold.sphereOrientation 3)
        (WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
        (↑WRT.Clifford.upper)ᶜ (fun x => bicollar (x, 0)) (QuotientGroup.mk f)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
      IsOrientedLensSpace 4 1 (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have hb : IsOpenEmbedding bicollar :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap contMDiff_bicollar.continuous
      injective_bicollar isLocalDiffeomorph_bicollar.isLocalHomeomorph.isOpenMap
  have he := hb.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let e' := he.toHomeomorph.trans (Homeomorph.setCongr range_bicollar_zero')
  let ψ := e'.symm.trans ((f : Circle × Circle ≃ₜ Circle × Circle).trans e')
  have hψ : ∀ y : ↥((WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∩
      (↑WRT.Clifford.upper)ᶜ), ∀ x : Circle × Circle,
      (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = bicollar (x, 0) →
      (ψ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        bicollar ((f : Circle × Circle ≃ₜ Circle × Circle) x, 0) := fun y x hy => by
    obtain rfl : y = e' x := Subtype.ext hy
    simp only [ψ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  have hH := WRT.Clifford.isHeegaardSplitting.symm
  refine ⟨⟨inferInstance, ⟨1, hH⟩, he, range_bicollar_zero'.subset, f, ψ, rfl, hψ,
    fun y hy => absurd (range_bicollar_zero'.symm.subset y.2) hy, ?_⟩,
    FurtherTheory.CliffordLens.isOrientedLensSpace_quarter⟩
  refine FurtherTheory.CliffordLens.isOrientedRegluing_lens
    (FiniteTypeFoundations.Regluing.isTwoSidedSplitting hH) ψ fun y z w hy => ?_
  rw [hψ y (z, w) hy, hf]

/-- The orientation is that of the pieces: the same class does not give `L(4, 1)` with the
opposite orientation. -/
theorem not_isMappingClassRegluing_clifford_lens_neg
    (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (f : diffeoGroup o₂ (∅ : Set (Circle × Circle)))
    (hf : ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (z ^ 4 * w, z⁻¹)) :
    ¬ IsMappingClassRegluing o₂ (Manifold.sphereOrientation 3)
      (WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
      (↑WRT.Clifford.upper)ᶜ (fun x => bicollar (x, 0)) (QuotientGroup.mk f)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := fun h => by
  obtain ⟨-, Φ, U, -, ⟨y, hy⟩, hU⟩ :=
    (isMappingClassRegluing_clifford_lens o₂ f hf).1.exists_homeomorph_orientation
      (fun x hx => by simp [range_bicollar_zero'] at hx) h
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens Φ y
    ((hU y hy).1.mdifferentiableAt (by simp)) (hU y hy).2

/-- Such a class exists, so the Clifford torus gives a manifold that is `L(4, 1)`. -/
theorem exists_isMappingClassRegluing_lens
    (o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ φ : Mod o₂ (∅ : Set (Circle × Circle)),
      IsMappingClassRegluing o₂ (Manifold.sphereOrientation 3)
        (WRT.Clifford.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
        (↑WRT.Clifford.upper)ᶜ (fun x => bicollar (x, 0)) φ
        (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  obtain ⟨g, hg, hgv⟩ := MappingClassGroupSanity.exists_mem_diffeoGroup_torus o₂
    (a := 4) (b := 1) (c := -1) (d := 0) (by norm_num)
  exact ⟨_, (isMappingClassRegluing_clifford_lens o₂ ⟨g, hg⟩ fun z w => by simp [hgv]).1⟩

end Clifford

section Points

open Manifold3

attribute [local instance] TwoPointModel.chartedSpace TwoPointModel.isManifold

/-- The class is extended along the map and by the identity outside: the exchange of two points
of the surface has no such extension when one of the points is a limit of other points of the
surface, as these stay and it moves. -/
theorem not_isMappingClassRegluing_swap_of_mem_closure {e : Bool → M}
    (hc : e false ∈ closure ((H₁ ∩ H₂) \ range e)) :
    ¬ IsMappingClassRegluing TwoPointModel.orientation oM H₁ H₂ e
      (QuotientGroup.mk ⟨TwoPointModel.swap, TwoPointModel.swap_mem_diffeoGroup⟩) oN := by
  rintro ⟨-, -, hemb, hr, f, ψ, hf, he, hi, -⟩
  let y₀ : ↥(H₁ ∩ H₂) := ⟨e false, hr ⟨false, rfl⟩⟩
  have hy₀ : y₀ ∈ closure {y : ↥(H₁ ∩ H₂) | (y : M) ∉ range e} := by
    rw [closure_subtype]
    convert hc using 2
    ext x
    simp [and_assoc, and_comm, and_left_comm]
  have hfix : Set.EqOn ψ id (closure {y : ↥(H₁ ∩ H₂) | (y : M) ∉ range e}) :=
    Set.EqOn.closure (fun y hy => hi y hy) ψ.continuous continuous_id
  have h := he y₀ false rfl
  rw [hfix hy₀, TwoPointModel.eq_swap_of_mk_eq hf] at h
  exact absurd (hemb.injective h) Bool.noConfusion

end Points

end Surface

end
