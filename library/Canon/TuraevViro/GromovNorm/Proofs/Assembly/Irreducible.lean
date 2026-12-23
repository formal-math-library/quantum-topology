/-
The bound of the growth rate by the simplicial volume for irreducible manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.NormalSurfaces.TorusFamily.OrientableInterior
import Canon.Manifold3.GromovNorm.Proofs.Additivity.LowerBound
import Canon.Manifold3.GromovNorm.Proofs.Additivity.NormCover
import Canon.Manifold3.GromovNorm.Proofs.Additivity.RelativeVolume
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Pieces
import Canon.Manifold3.GromovNorm.Proofs.Proportionality
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Cut
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Norm

/-!
# Irreducible manifolds

An irreducible manifold bounded by tori splits along injective tori into Seifert fibred and
hyperbolic pieces. The Seifert fibred ones do not grow, the hyperbolic ones grow at most at a
multiple of their simplicial volume, and the simplicial volumes of the pieces add up to at most
that of the manifold.

## Main results

* `TuraevViro.Assembly.sum_simplicialVolume_pieces_le`: the norms of the pieces.
* `TuraevViro.Assembly.upperGrowthRate_le_of_isIrreducible`: the bound.
-/

noncomputable section

open Set Function Topology TopologicalSpace TopManifold
open scoped Manifold ContDiff ENNReal

namespace TuraevViro.Assembly

variable {M : Type} [TopologicalSpace M]

/-- A manifold with an orientation of its interior is orientable in each of its smooth
structures. -/
theorem isOrientableB_of_rOrientation [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) :
    Manifold.IsOrientableB (𝓡∂ 3) M := by
  have hint : (TopManifold.boundary 3 M)ᶜ = (𝓡∂ 3).interior M := by
    rw [boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
  let U : Opens M := ⟨(TopManifold.boundary 3 M)ᶜ, (isClosed_boundary_of_forall_exists_chart
    fun y => ⟨chartAt (EuclideanHalfSpace 3) y, mem_chart_source _ y⟩).isOpen_compl⟩
  refine NormalSurfaces.TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem (U := U)
    (fun z hz => (Set.ext_iff.1 hint z).2 hz) ?_
  have : BoundarylessManifold (𝓡∂ 3) U := ⟨fun z => by
    have hz : (z : M) ∈ (𝓡∂ 3).interior M := (Set.ext_iff.1 hint z).1 z.2
    obtain ⟨e, he⟩ :=
      (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) (z : M)).1 hz
    have : Nonempty U := ⟨z⟩
    exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ z).2
      ⟨(U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
        mem_univ _, he⟩⟩
  rw [Manifold.isOrientableB_iff_nonempty_rOrientation, finrank_euclideanSpace_fin]
  exact ⟨μ⟩

variable {S N : Set M} {k : ℕ}

/-- The simplicial volumes of the pieces of an irreducible manifold cut along injective tori add
up to at most its simplicial volume. -/
theorem sum_simplicialVolume_pieces_le (h : IsToralManifold M) [ConnectedSpace M]
    (hirr : Manifold3.IsIrreducible M) (eS : S ≃ₜ Fin k × (Circle × Circle)) (hk : S.Nonempty)
    (htor : ∀ y ∈ S, Manifold3.IsPi1Injective (connectedComponentIn S y) ∧
      Nonempty (↥(connectedComponentIn S y) ≃ₜ Circle × Circle))
    (hN : Manifold3.IsCutAlong S N)
    [Fintype {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}]
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    (ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥(P : Set M))ᶜ) :
    ∑ P, simplicialVolume (ν P) ≤ simplicialVolume μ := by
  have := h.compactSpace
  have := h.t2Space
  have := h.manifold.1
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace h.manifold
  let _ := cs
  have : IsManifold (𝓡∂ 3) ∞ M := hcs
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨y, hy⟩ := hk
  obtain ⟨hinj, ⟨eT⟩⟩ := htor y hy
  obtain ⟨E, _, p, hp, hsc, hlpc, hnorm⟩ := Manifold3.Additivity.exists_normCover
    (isOrientableB_of_rOrientation μ) hirr h.tori (fun z hz => (htor z hz).2) y
    (Manifold3.Additivity.infinite_fundamentalGroup_of_torus hinj eT
      ⟨y, mem_connectedComponentIn hy⟩)
  obtain ⟨c, hc, hc0, hcl, hNdef⟩ := hN
  have hsum := Manifold3.Additivity.tsum_smallBoundaryVolume_le_simplicialVolume hp hc
    hc0 hcl hNdef h.manifold h.tori rfl eS htor μ ν
  rw [← ENNReal.ofReal_le_ofReal_iff (simplicialVolume_nonneg μ),
    ENNReal.ofReal_sum_of_nonneg fun P _ => simplicialVolume_nonneg (ν P)]
  rw [tsum_fintype] at hsum
  exact (Finset.sum_le_sum fun P _ =>
    Manifold3.Additivity.ofReal_simplicialVolume_le (n := 2) (ν P)).trans hsum

/-- **The bound for irreducible manifolds.** -/
theorem upperGrowthRate_le_of_isIrreducible (hcut : CutTorusBound) (hcomp : ComponentsBound)
    (hsf : SeifertBound) {D : ℝ} (hhyp : HyperbolicBound D) (hdec : DecompositionExists)
    (h : IsToralManifold M) [ConnectedSpace M] (hirr : Manifold3.IsIrreducible M)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) (T : GluedTetrahedra M) :
    T.upperGrowthRate ≤ ((max D 0 * Hyperbolic.v3 * simplicialVolume μ : ℝ) : EReal) := by
  classical
  have := h.compactSpace
  have := h.t2Space
  set C : ℝ := max D 0 * Hyperbolic.v3 with hC
  have hC0 : 0 ≤ C := mul_nonneg (le_max_right _ _) Manifold3.GromovThurston.v3_pos.le
  obtain ⟨S, N, k, ⟨eS⟩, htor, hN, hpieces⟩ := hdec M h inferInstance hirr
  -- a bound for each piece
  have hpiece : ∀ (x : M), x ∈ N →
      ∀ ν : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ,
        ∀ T : GluedTetrahedra ↥(connectedComponentIn N x),
          T.upperGrowthRate ≤ ((C * simplicialVolume ν : ℝ) : EReal) := by
    intro x hx ν T
    have hP := h.cutPiece eS hN hx
    have := hP.compactSpace
    have : ConnectedSpace ↥(connectedComponentIn N x) :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
    rcases hpieces x hx with ⟨⟨F⟩⟩ | ⟨V, hV⟩
    · exact (hsf _ hP inferInstance F T).trans
        (EReal.coe_nonneg.2 (mul_nonneg hC0 (simplicialVolume_nonneg ν)))
    · refine (hhyp _ hP inferInstance V hV T).trans (EReal.coe_le_coe_iff.2 ?_)
      rw [hC, Manifold3.GromovThurston.toReal_volume_eq_v3_mul hP.manifold ν V hV, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg Manifold3.GromovThurston.v3_pos.le (simplicialVolume_nonneg ν))
  rcases S.eq_empty_or_nonempty with rfl | hne
  · -- nothing is cut: the manifold is its only piece
    obtain ⟨c, -, -, -, hNdef⟩ := hN
    obtain rfl : N = univ := by
      rw [hNdef, compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
      exact fun p => p.1.2.elim
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hPe : connectedComponentIn (univ : Set M) x = univ := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    let e : ↥(connectedComponentIn (univ : Set M) x) ≃ₜ M :=
      (Homeomorph.setCongr hPe).trans (Homeomorph.Set.univ M)
    have hP := h.of_homeomorph e.symm
    have hP1 : ConnectedSpace ↥(connectedComponentIn (univ : Set M) x) :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 (mem_univ x))
    have := hP.compactSpace
    rcases hpieces x (mem_univ x) with ⟨⟨F⟩⟩ | ⟨V, hV⟩
    · exact (upperGrowthRate_le_of_homeomorph e (hsf _ hP hP1 F) T).trans
        (EReal.coe_nonneg.2 (mul_nonneg hC0 (simplicialVolume_nonneg μ)))
    · refine (upperGrowthRate_le_of_homeomorph e (hhyp _ hP hP1 V hV) T).trans
        (EReal.coe_le_coe_iff.2 ?_)
      obtain ⟨ν⟩ := hP.oriented
      have := Manifold3.GromovThurston.connectedSpace_compl_boundary hP.manifold
      let ei : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ
          ↥(TopManifold.boundary 3 ↥(connectedComponentIn (univ : Set M) x))ᶜ :=
        e.symm.subtype fun y => by
          rw [mem_compl_iff, mem_compl_iff, ← preimage_boundary (n := 3) e.symm, mem_preimage]
      rw [hC, (((Manifold3.volume_eq_v3_mul_simplicialVolume_proved V ⟨ν⟩ hV).2 M h.manifold
        ⟨ei⟩).2.2 μ).2, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg Manifold3.GromovThurston.v3_pos.le (simplicialVolume_nonneg μ))
  obtain ⟨hfin, hor⟩ := Manifold3.GromovThurston.cutPieces_of_isCutAlong h.manifold h.tori eS hN
  let _ : Fintype {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x} := hfin.fintype
  let ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥(P : Set M))ᶜ :=
    fun P => ((hor P P.2).2.2.2 h.oriented).some
  let F : ConnectedComponents ↥N → {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x} :=
    Quotient.lift (fun x : ↥N => ⟨connectedComponentIn N x, x, x.2, rfl⟩) fun x y hxy =>
      Subtype.ext <| by
        dsimp only
        rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2]
        exact congrArg _ hxy
  have hF : Bijective F := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun x y hxy => Quotient.sound ?_
      have h' := congrArg Subtype.val hxy
      simp only [F, Quotient.lift_mk, connectedComponentIn_eq_image x.2,
        connectedComponentIn_eq_image y.2] at h'
      exact image_injective.2 Subtype.val_injective h'
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩
  refine (upperGrowthRate_le_finsum_pieces hcut hcomp h eS hN
    (fun a => C * simplicialVolume (ν (F a))) (fun x T => hpiece x x.2 _ T) T).trans
      (EReal.coe_le_coe_iff.2 ?_)
  rw [finsum_eq_of_bijective (f := fun a => C * simplicialVolume (ν (F a)))
    (g := fun P => C * simplicialVolume (ν P)) F hF fun _ => rfl, finsum_eq_sum_of_fintype,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_simplicialVolume_pieces_le h hirr eS hne htor hN μ ν) hC0

end TuraevViro.Assembly
