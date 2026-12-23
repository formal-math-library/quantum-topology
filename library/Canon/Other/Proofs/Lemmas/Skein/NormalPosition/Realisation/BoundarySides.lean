import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryBand
import Canon.Other.Proofs.Lemmas.Manifold.EdgeVelocity
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLift
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint

/-!
# Points of boundary sides in their half bands

The middle line of a half band on a boundary edge is one boundary edge of the surface without its
marked points, on a circle with a marked point, and its points are ordered along the boundary as
in any chart. A curve that leaves the middle line of a half band along the fibre is transverse to
the boundary, also after lifting to another surface.

## Main results

* `Canon.Skein.shadowVelocity_ne_zero_of_fibre`
* `Canon.IdealTriangulation.HalfBand.exists_boundaryOrder`
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A curve that runs along a fibre of an immersed half plane whose line lies in the boundary is
transverse to the boundary where it meets it. -/
theorem shadowVelocity_ne_zero_of_fibre {b : ℝ × ℝ → F} {s : ℝ}
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b {z | 0 ≤ z.2} (s, 0))
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b {z | 0 ≤ z.2} (s, 0)))
    (hbd : ∀ x, (𝓡∂ 2).IsBoundaryPoint (b (x, 0))) {g : ℝ → F} {t d : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : d ≠ 0) (hH : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ d * (u - t))
    (he : ∀ᶠ u in 𝓝[Icc 0 1] t, g u = b (s, d * (u - t))) :
    shadowVelocity g t 0 ≠ 0 := by
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.2}
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H (s, 0)
  have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H (s, 0) D := hb.hasMFDerivWithinAt
  -- along the line the velocity is tangent to the boundary
  have hline : D (1, 0) 0 = 0 := by
    have hℓ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ => (x, (0 : ℝ))) s
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)).hasMFDerivAt
    have hc := hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp (g := b)
      (f := fun x : ℝ => (x, (0 : ℝ))) s hD hℓ.hasMFDerivWithinAt
      fun x _ => show (0 : ℝ) ≤ 0 from le_rfl)
    have h0 := mfderiv_apply_zero_of_curve hc.mdifferentiableAt (hbd s)
    rw [hc.mfderiv] at h0
    exact h0
  -- the velocity is the image of the fibre
  have hℓ : HasDerivWithinAt (fun u : ℝ => (s, d * (u - t))) ((0 : ℝ), d) (Icc 0 1) t := by
    simpa using ((hasDerivWithinAt_const t _ s).prodMk
      (((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).sub_const t).const_mul d))
  have he0 : g t = b (s, d * (t - t)) := he.self_of_nhdsWithin ht
  have hD' : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H (s, d * (t - t)) D := by
    rwa [sub_self, mul_zero]
  have hc := HasMFDerivWithinAt.comp (g := b) (f := fun u : ℝ => (s, d * (u - t))) t
    hD' hℓ.hasFDerivWithinAt.hasMFDerivWithinAt fun u hu => hH u hu
  have hv : shadowVelocity g t = D (0, d) := by
    rw [shadowVelocity, (hc.congr_of_eventuallyEq he he0).mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
    exact congrArg D (one_smul ℝ _)
  rw [hv]
  intro h0
  have hz : D (((D (0, d)) 1) • ((1 : ℝ), (0 : ℝ)) - ((D (1, 0)) 1) • ((0 : ℝ), d)) = 0 := by
    rw [map_sub, map_smul, map_smul]
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hline, h0, PiLp.zero_apply] <;> ring
  have h := hinj (hz.trans (map_zero D).symm)
  have h₁ : D (1, 0) 1 = 0 := by simpa [hd] using congrArg Prod.snd h
  have : D (1, 0) = 0 := PiLp.ext (Fin.forall_fin_two.2 ⟨hline, h₁⟩)
  exact one_ne_zero (congrArg Prod.fst (hinj (this.trans (map_zero D).symm)))

end Skein

namespace IdealTriangulation

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S}

namespace HalfBand

variable {p : Fin T.numFaces × Fin 3} (B : T.HalfBand p)

/-- A half band meets no marked point. -/
lemma notMem_marked {z : ℝ × ℝ} (hz : 0 ≤ z.2) : B.toFun z ∈ S.punctured := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.2 from hz) with h | h
  · obtain ⟨s, t⟩ := z
    obtain rfl : (0 : ℝ) = t := h
    obtain ⟨u, hu, e⟩ := B.range_line.subset (mem_range_self s)
    exact fun hm => (T.edge _).notMem_marked u hu (e ▸ hm)
  · obtain ⟨w, hw, e⟩ := B.upper z h
    exact fun hm => T.notMem_marked p.1 w hw.1 (e ▸ hm)

/-- The point on the middle line, in the punctured surface. -/
def linePoint (s : ℝ) : S.punctured := ⟨B.toFun (s, 0), B.notMem_marked le_rfl⟩

/-- The middle line is continuous in the punctured surface. -/
lemma continuous_linePoint : Continuous B.linePoint :=
  (B.contMDiffOn.continuousOn.comp_continuous (by fun_prop)
    fun s => (le_refl (0 : ℝ) :)).subtype_mk _

/-- The middle line is one to one. -/
lemma linePoint_injective : Injective B.linePoint := fun s t e =>
  congrArg Prod.fst (B.injOn (show ((s, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :))
    (show ((t, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :)) (congrArg Subtype.val e))

/-- The middle line lies over the edge of its side. -/
lemma linePoint_mem (s : ℝ) : (B.linePoint s : S.carrier) ∈ (T.edge (T.side p.1 p.2)).inner :=
  B.range_line.subset (mem_range_self s)

variable (hp : (T.edge (T.side p.1 p.2)).IsBoundary)
include hp

/-- The middle line on a boundary edge lies in the boundary. -/
lemma isBoundaryPoint_linePoint (s : ℝ) : (𝓡∂ 2).IsBoundaryPoint (B.linePoint s) :=
  (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hp (B.linePoint_mem s))

/-- The middle line on a boundary edge is on one boundary edge. -/
lemma sameBoundaryEdge_linePoint (s t : ℝ) :
    SameBoundaryEdge (B.linePoint s) (B.linePoint t) :=
  (isPreconnected_univ.image _ B.continuous_linePoint.continuousOn).subset_connectedComponentIn
    (F := (𝓡∂ 2).boundary S.punctured) (mem_image_of_mem _ (mem_univ s))
    (image_subset_iff.2 fun x _ => B.isBoundaryPoint_linePoint hp x)
    (mem_image_of_mem _ (mem_univ t))

/-- The middle line on a boundary edge is on a circle with a marked point. -/
lemma hasMarkedCircle_linePoint (s : ℝ) : HasMarkedCircle (B.linePoint s) := by
  obtain ⟨m, hm, hlim⟩ := B.tendsto_left
  refine ⟨m, hm, ?_⟩
  set A : Set S.carrier := range fun x => B.toFun (x, 0)
  have hA : A ⊆ S.boundary := range_subset_iff.2 fun x => hp (B.linePoint_mem x)
  have hmA : m ∈ closure A := mem_closure_of_tendsto (hlim.comp (tendsto_id.prodMk
    (tendsto_principal.2 (Eventually.of_forall fun _ => le_refl (0 : ℝ)))))
    (Eventually.of_forall fun x => mem_range_self x)
  have hcl : IsClosed S.boundary := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hpc : IsPreconnected A :=
    isPreconnected_range (continuous_subtype_val.comp B.continuous_linePoint)
  exact (hpc.subset_closure (subset_insert m A) (insert_subset hmA subset_closure)
    ).subset_connectedComponentIn (mem_insert_of_mem _ (mem_range_self s))
    (insert_subset (closure_minimal hA hcl hmA) hA) (mem_insert _ _)

/-- Finitely many places on the middle line of a boundary edge get heights in the unit interval
that increase along the boundary. -/
theorem exists_boundaryOrder {ι : Type*} [Finite ι] (pos : ι → ℝ) (hpos : Injective pos) :
    ∃ h : ι → ℝ, Injective h ∧ (∀ i, h i ∈ Ioo (0 : ℝ) 1) ∧
      ∀ i j, S.BoundaryPrecedes (B.linePoint (pos i)).1 (B.linePoint (pos j)).1 → h i < h j := by
  obtain ⟨ψ, hψ, hs⟩ := exists_edgeChart_finite (o := S.puncturedOrientation)
    (B.isBoundaryPoint_linePoint hp 0) (finite_range fun i => B.linePoint (pos i))
    (forall_mem_range.2 fun i => B.sameBoundaryEdge_linePoint hp 0 (pos i))
  choose v hv using fun i => hψ.eq_edgePoint (B.isBoundaryPoint_linePoint hp (pos i))
    (hs (mem_insert_of_mem _ (mem_range_self i)))
  refine ⟨fun i => Real.sigmoid (-v i), fun i j e => hpos (B.linePoint_injective ?_),
    fun i => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, fun i j h => ?_⟩
  · rw [← hv i, ← hv j, neg_injective (Real.sigmoid_injective e)]
  · rw [← hv i, ← hv j] at h
    have := (hψ.boundaryPrecedes_iff (hv i ▸ B.hasMarkedCircle_linePoint hp (pos i))).1 h
    exact Real.sigmoid_strictMono (neg_lt_neg this)

end HalfBand

/-- Points of one boundary edge of the punctured surface are on one edge. -/
theorem eq_of_sameBoundaryEdge_of_mem {x y : S.punctured} (h : SameBoundaryEdge x y)
    {i j : Fin T.numEdges} (hx : (x : S.carrier) ∈ (T.edge i).inner)
    (hy : (y : S.carrier) ∈ (T.edge j).inner) : i = j := by
  have hxc := mem_connectedComponentIn h.mem_boundary
  obtain ⟨k, hk, -⟩ := T.exists_inner_subset_of_isPreconnected
    (Nonempty.image Subtype.val ⟨x, hxc⟩)
    (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
    (image_subset_iff.2 fun z hz => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) _ hz))
    (forall_mem_image.2 fun z _ => z.2)
  have key : ∀ {z : S.punctured}, z ∈ connectedComponentIn ((𝓡∂ 2).boundary S.punctured) x →
      ∀ {l}, (z : S.carrier) ∈ (T.edge l).inner → l = k := fun {z} hz {l} hl => by
    by_contra hne
    exact (T.edge_disjoint hne).notMem_of_mem_left hl (hk (mem_image_of_mem _ hz))
  exact (key hxc hx).trans (key h hy).symm

end IdealTriangulation

end Canon

end
