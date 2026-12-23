import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Lift
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sublevel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SplitData

/-!
# The decoration of a domain bounded by a level

A compact manifold mapped onto the sublevel of a function on a closed triple, its boundary onto a
level which the graph crosses at framed points, receives the part of the graph below the level,
with these points as free ends and the degrees of the colours on its meridians.

## Main results

* `Canon.ColouredTriple.exists_halfGraph`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {S : DecoratedSurface r}
  {g : X.manifold.carrier → ℝ} {e : S.surface.carrier → X.manifold.carrier}
  {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold (collarModel 2) ∞ W] [CompactSpace W] {j : W → X.manifold.carrier}
  {φ : S.surface.carrier → W}

/-- The part of the graph below a level, pulled back to a compact manifold mapped onto the
sublevel, ends at the crossings and gives its meridians the degrees of the colours. -/
theorem exists_halfGraph [Nonempty W] (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (he : ContMDiff (𝓡 2) (𝓡 3) ∞ e) (hinj : Injective e) (hrange : range e = g ⁻¹' {0})
    (himg : X.graph.image ∩ g ⁻¹' {0} = e '' S.points)
    (hcoupon : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, g (X.graph.coupon k q) ≠ 0)
    (hcross : ∀ i s, ∀ t ∈ X.graph.domain s, X.graph.curve s t = e (S.point i).proj →
      X.graph.strandColour s = S.colour i ∧
        differential (𝓡 3) 𝓘(ℝ, ℝ) g (e (S.point i).proj) (X.graph.velocity s t) ≠ (0 : ℝ) ∧
        ∃ a : ℝ, 0 < a ∧ ((X.graph.band s t).2 : E3) = a • differential (𝓡 2) (𝓡 3) e
          (S.point i).proj ((if S.sign i then (1 : ℝ) else -1) • (S.point i).2))
    (hX : X.IsCompatible) {oW : ManifoldOrientation (collarModel 2) W}
    (hj : ContMDiff (collarModel 2) (𝓡 3) ∞ j) (hjinj : Injective j)
    (hjbij : ∀ p, Bijective (differential (collarModel 2) (𝓡 3) j p))
    (hjo : IsOrientationPreserving oW X.manifold.orientation j)
    (hjr : range j = {x | g x ≤ 0}) (hφ : ContMDiff (𝓡 2) (collarModel 2) ∞ φ)
    (hjφ : ∀ y, j (φ y) = e y) (hbd : (collarModel 2).boundary W = range φ) :
    ∃ (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (collarModel 2) W) (E : Fin G.numEnds ≃ Fin S.numPoints),
      (∀ i b k, G.endpoint (i, b) = Sum.inr k →
        IsMarkedEnd G φ (S.point (E k)) (S.sign (E k)) (S.colour (E k)) i b ∧
          ∃ s, ∃ t ∈ X.graph.domain s, X.graph.curve s t = e (S.point (E k)).proj ∧
            (b = 0 ↔ differential (𝓡 3) 𝓘(ℝ, ℝ) g (e (S.point (E k)).proj)
              (X.graph.velocity s t) < (0 : ℝ))) ∧
      G.image ∩ (collarModel 2).boundary W = φ '' S.points ∧
      j '' G.image = X.graph.image ∩ {x | g x ≤ 0} ∧
      G.couponsAlong j = {q ∈ X.graph.couponsAlong id | range q.2 ⊆ {x | g x ≤ 0}} ∧
      G.strandsAlong (𝓡 3) j univ = X.graph.strandsAlong (𝓡 3) id {x | g x ≤ 0} ∧
      ∀ (k : C(↥G.imageᶜ, ↥X.graph.imageᶜ)), (∀ p, (k p : X.manifold.carrier) = j p.1) →
        ∀ (s : G.Strand) (γ : C(Circle, ↥G.imageᶜ)),
          IsMeridianLoop oW G.image (G.curve s) (G.domain s) γ →
            UnrolledWeightModule.weightDegree (X.omega (loopHomologyClass (k.comp γ)))
              (G.strandColour s) := by
  classical
  have hZ : (e '' S.points).Finite := (finite_range _).image e
  have hZeq : X.graph.image ∩ g ⁻¹' {0} = hZ.toFinset := by rw [hZ.coe_toFinset, himg]
  have hcr : ∀ s, ∀ t ∈ X.graph.domain s, g (X.graph.curve s t) = 0 →
      differential (𝓡 3) 𝓘(ℝ, ℝ) g (X.graph.curve s t) (X.graph.velocity s t) ≠ (0 : ℝ) := by
    intro s t ht h0
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := himg.subset ⟨.inl (mem_iUnion.2 ⟨s, t, ht, rfl⟩), h0⟩
    have h := (hcross i s t ht hi.symm).2.1
    rwa [← hi]
  obtain ⟨G, hGimg, hGc, hGcoup, hGstr, σ, hσ⟩ :=
    X.graph.exists_sublevel X.isClosed hg hZ.toFinset hZeq hcoupon hcr
  have hGr : G.image ⊆ range j := by rw [hjr, hGimg]; exact inter_subset_right
  have hint : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, range j ∈ 𝓝 (G.coupon k q) := fun k q hq => by
    rw [hjr]
    exact Filter.mem_of_superset
      ((isOpen_lt hg.continuous continuous_const).mem_nhds (hGc k q hq))
      fun x (hx : g x < 0) => le_of_lt hx
  have hcores : EmbeddedRibbonGraph.CoresLie G X.graph := fun s t ht => by
    obtain ⟨s', t', ht', -, hq⟩ := X.graph.mem_strandsAlong_id.1
      (hGstr.subset (G.mem_strandsAlong_id.2 ⟨s, t, ht, mem_univ _, rfl⟩))
    obtain ⟨hc, hq⟩ := Prod.mk.inj hq
    obtain ⟨hb, hv⟩ := Prod.mk.inj hq
    obtain ⟨a, ha, hav⟩ := hv.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    exact ⟨s', t', ht', congrArg (fun z : TangentBundle (𝓡 3) X.manifold.carrier => z.proj) hb.symm,
      hc.symm, a, ha, (one_smul ℝ _).symm.trans hav.symm⟩
  set L := G.lift hj hjinj hjbij hGr hint
  have hLimg : j '' L.image = X.graph.image ∩ {x | g x ≤ 0} :=
    (G.image_image_lift hj hjinj hjbij hGr hint).trans hGimg
  -- the crossing of a free end
  have hZmem : ∀ k, ∃ i, e (S.point i).proj = (σ k : X.manifold.carrier) := fun k => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hZ.mem_toFinset.1 (σ k).2
    exact ⟨i, hi⟩
  choose E hE using hZmem
  have hEinj : Injective E := fun k l h => σ.injective (Subtype.ext (by rw [← hE, h, hE]))
  have hEsurj : Surjective E := fun i => by
    refine ⟨σ.symm ⟨_, hZ.mem_toFinset.2 ⟨_, ⟨i, rfl⟩, rfl⟩⟩, ?_⟩
    have h := hE (σ.symm ⟨_, hZ.mem_toFinset.2 ⟨_, ⟨i, rfl⟩, rfl⟩⟩)
    rw [σ.apply_symm_apply] at h
    exact S.injective_point (hinj h)
  refine ⟨L, Equiv.ofBijective E ⟨hEinj, hEsurj⟩, fun i b k hk => ?_, ?_, hLimg,
    (G.couponsAlong_lift hj hjinj hjbij hGr hint).trans hGcoup,
    (G.strandsAlong_lift hj hjinj hjbij hGr hint).trans hGstr, fun k hk s γ hγ => ?_⟩
  · obtain ⟨hpos, hmatch⟩ := hσ i b k hk
    show IsMarkedEnd L φ (S.point (E k)) (S.sign (E k)) (S.colour (E k)) i b ∧
      ∃ s, ∃ t ∈ X.graph.domain s, X.graph.curve s t = e (S.point (E k)).proj ∧
        (b = 0 ↔ differential (𝓡 3) 𝓘(ℝ, ℝ) g (e (S.point (E k)).proj)
          (X.graph.velocity s t) < (0 : ℝ))
    set p := S.point (E k)
    have hp : e p.proj = (σ k : X.manifold.carrier) := hE k
    obtain ⟨s, t, ht, hst⟩ : ∃ s, ∃ t ∈ X.graph.domain s, X.graph.curve s t = e p.proj := by
      have hm : e p.proj ∈ X.graph.image ∩ g ⁻¹' {0} := himg.symm ▸ ⟨_, ⟨E k, rfl⟩, rfl⟩
      rcases hm.1 with h | h
      · obtain ⟨s, t, ht, hst⟩ := mem_iUnion.1 h
        exact ⟨s, t, ht, hst⟩
      · obtain ⟨c, q, hq, hcq⟩ := mem_iUnion.1 h
        exact absurd (congrArg g hcq |>.trans hm.2) (hcoupon c q hq)
    obtain ⟨hcol, hne, a, ha, hband⟩ := hcross (E k) s t ht hst
    obtain ⟨hcolG, hbandG, ⟨a', ha', hvel⟩, hb0⟩ := hmatch s t ht (hst.trans hp)
    have hback := G.tangentMap_band_lift hj hjinj hjbij hGr hint (Sum.inr i) (arcEnd_mem_Icc b)
    have hpr : j ((L.edge i ((b : ℕ) : ℝ)).proj) = e p.proj :=
      ((congrArg (fun z : TangentBundle (𝓡 3) X.manifold.carrier => z.proj) hback).trans
        hpos).trans hp.symm
    have hproj : (L.edge i ((b : ℕ) : ℝ)).proj = φ p.proj := hjinj (hpr.trans (hjφ _).symm)
    have hed : ∀ v, differential (collarModel 2) (𝓡 3) j (φ p.proj)
        (differential (𝓡 2) (collarModel 2) φ p.proj v) =
          differential (𝓡 2) (𝓡 3) e p.proj v := fun v => by
      have h := mfderiv_comp p.proj ((hj _).mdifferentiableAt (by simp))
        ((hφ p.proj).mdifferentiableAt (by simp))
      rw [show j ∘ φ = e from funext hjφ] at h
      exact (DFunLike.congr_fun h v).symm
    refine ⟨⟨hcolG.symm.trans hcol, hproj, ?_, a, ha, ?_⟩, s, t, ht, hst, by rwa [hst] at hb0⟩
    · rintro ⟨v, hv⟩
      have h1 : differential (collarModel 2) (𝓡 3) j (L.curve (Sum.inr i) ((b : ℕ) : ℝ))
          (L.velocity (Sum.inr i) ((b : ℕ) : ℝ)) = a' • (X.graph.velocity s t : E3) :=
        (G.differential_velocity_lift_strand hj hjinj hjbij hGr hint (Sum.inr i)
          (arcEnd_mem_Icc b)).trans hvel
      rw [← hv, show L.curve (Sum.inr i) ((b : ℕ) : ℝ) = φ p.proj from hproj, hed] at h1
      have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) g (e p.proj)
          (differential (𝓡 2) (𝓡 3) e p.proj v) = (0 : ℝ) := by
        have h := mfderiv_comp p.proj ((hg _).mdifferentiableAt (by simp))
          ((he p.proj).mdifferentiableAt (by simp))
        rw [show g ∘ e = fun _ => (0 : ℝ) from funext fun y => hrange.subset ⟨y, rfl⟩,
          mfderiv_const] at h
        exact (DFunLike.congr_fun h v).symm
      rw [h1, map_smul] at h0
      exact hne ((smul_eq_zero.1 h0).resolve_left ha'.ne')
    · refine (hjbij (φ p.proj)).1 ?_
      have h1 : (differential (collarModel 2) (𝓡 3) j (L.edge i ((b : ℕ) : ℝ)).proj
          (L.edge i ((b : ℕ) : ℝ)).2 : E3) = (X.graph.band s t).2 :=
        (congrArg (fun z : TangentBundle (𝓡 3) X.manifold.carrier => (z.2 : E3)) hback).trans
          (congrArg (fun z : TangentBundle (𝓡 3) X.manifold.carrier => (z.2 : E3)) hbandG.symm)
      rw [hproj] at h1
      exact (h1.trans hband).trans ((congrArg (a • ·) (hed _).symm).trans
        (map_smul (differential (collarModel 2) (𝓡 3) j (φ p.proj)) a _).symm)
  · rw [hbd]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨hp, y, rfl⟩
      obtain ⟨hm, -⟩ := hLimg.subset ⟨_, hp, rfl⟩
      obtain ⟨z, hz, hzy⟩ := himg.subset ⟨hm, show g (j (φ y)) = 0 by
        rw [hjφ]; exact hrange.subset ⟨y, rfl⟩⟩
      exact ⟨z, hz, congrArg φ (hinj (hzy.trans (hjφ y)))⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, z, rfl⟩
      obtain ⟨hm, h0⟩ := himg.superset ⟨z, hz, rfl⟩
      obtain ⟨p, hp, hpz⟩ := hLimg.superset ⟨hm, le_of_eq h0⟩
      exact hjinj (hpz.trans (hjφ z).symm) ▸ hp
  · obtain ⟨ψ, hloc, hψinj, hψo, hK, ⟨v, hv, hvc, hva⟩, hw⟩ := hγ
    have hloc' : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (j ∘ ψ) x := fun x => (hloc x).comp _ _
      (isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
        (((hloc x).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
        BoundarylessManifold.isInteriorPoint Filter.univ_mem hj.contMDiffOn (hjbij _))
    have hmem : ∀ p, j p ∈ X.graph.image ↔ p ∈ L.image := fun p => by
      refine ⟨fun h => ?_, fun h => (hLimg.subset ⟨p, h, rfl⟩).1⟩
      obtain ⟨q, hq, hqp⟩ := hLimg.superset ⟨h, hjr.subset ⟨p, rfl⟩⟩
      exact hjinj hqp ▸ hq
    have hmer : IsMeridianLoop X.manifold.orientation X.graph.image (G.curve s) (G.domain s)
        (k.comp γ) :=
      ⟨j ∘ ψ, hloc', hjinj.comp hψinj,
        IsOrientationPreserving.comp (fun p => hjo p) hψo
          (fun p => (hj p).mdifferentiableAt (by simp))
          (fun x => (hloc x).mdifferentiableAt (by simp)),
        fun x => (hmem _).trans (hK x),
        ⟨v, hv, hvc, fun z => ⟨(hva z).1, (congrArg j (hva z).2).trans
          (congrArg (fun q : TangentBundle (𝓡 3) X.manifold.carrier => q.proj)
            (G.tangentMap_band_lift hj hjinj hjbij hGr hint s (hva z).1))⟩⟩,
        fun w => (hk (γ w)).trans (congrArg j (hw w))⟩
    obtain ⟨s', hs', hmer'⟩ := hmer.exists_strand_of_coresLie hcores
    refine (congrArg (UnrolledWeightModule.weightDegree _) (hs'.trans ?_)).mp (hX s' _ hmer')
    rcases s with i | i <;> rfl

end Canon.ColouredTriple

end
