import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Wall
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Lift
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sublevel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SplitData
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# The decoration of a half of a decorated cobordism

A compact manifold mapped onto the sublevel of a function on a decorated cobordism, its boundary
onto a level which the graph crosses at framed points and onto a surface below it, receives the
part of the graph below the level, with the framed points of the two as free ends and the degrees
of the colours on its meridians.

## Main results

* `Canon.DecoratedCobordism.exists_halfGraph`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.DecoratedCobordism

private abbrev E2 := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {C : DecoratedCobordism S T}
  {A F : DecoratedSurface r} {g : C.Carrier → ℝ} {e : F.surface.carrier → C.Carrier}
  {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold (collarModel 2) ∞ W] [CompactSpace W] {j : W → C.Carrier}
  {φA : A.surface.carrier → W} {φ : F.surface.carrier → W}

omit [CompactSpace W] in
/-- A marked end of a graph that is carried to a point by an immersion is a marked end there, if
colour, framing and direction are carried. -/
private lemma isMarkedEnd_of_comp {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {face : X → W}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) W} {i : Fin G.numEdges} {b : Fin 2} {p : TangentBundle (𝓡 2) X}
    {s : Bool} {c : UnrolledWeightModule r}
    (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j) (hjinj : Injective j)
    (hjbij : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) j p))
    (hface : ContMDiff (𝓡 2) (collarModel 2) ∞ face) (hc : G.edgeColour i = c) {w v : E2}
    (hpr : j (G.edge i ((b : ℕ) : ℝ)).proj = j (face p.proj))
    (hv : differential (collarModel 2) (collarModel 2) j (G.curve (Sum.inr i) ((b : ℕ) : ℝ))
      (G.velocity (Sum.inr i) ((b : ℕ) : ℝ)) = v)
    (hvn : v ∉ range (differential (𝓡 2) (collarModel 2) (j ∘ face) p.proj))
    (hw : differential (collarModel 2) (collarModel 2) j (G.edge i ((b : ℕ) : ℝ)).proj
      (G.edge i ((b : ℕ) : ℝ)).2 = w) {a : ℝ} (ha : 0 < a)
    (hwa : w = a • differential (𝓡 2) (collarModel 2) (j ∘ face) p.proj
      ((if s then (1 : ℝ) else -1) • p.2)) :
    IsMarkedEnd G face p s c i b := by
  have hproj : (G.edge i ((b : ℕ) : ℝ)).proj = face p.proj := hjinj hpr
  have hd : ∀ u, differential (collarModel 2) (collarModel 2) j (face p.proj)
      (differential (𝓡 2) (collarModel 2) face p.proj u) =
        differential (𝓡 2) (collarModel 2) (j ∘ face) p.proj u := fun u =>
    (DFunLike.congr_fun (differential_comp ((hj _).mdifferentiableAt (by simp))
      ((hface p.proj).mdifferentiableAt (by simp))) u).symm
  refine ⟨hc, hproj, ?_, a, ha, ?_⟩
  · rintro ⟨u, hu⟩
    rw [← hu, show G.curve (Sum.inr i) ((b : ℕ) : ℝ) = face p.proj from hproj, hd] at hv
    exact hvn ⟨u, hv⟩
  · refine (hjbij (face p.proj)).1 ?_
    rw [hproj] at hw
    exact (hw.trans hwa).trans ((congrArg (a • ·) (hd _).symm).trans
      (map_smul (differential (collarModel 2) (collarModel 2) j (face p.proj)) a _).symm)

/-- The part of the graph below a level, pulled back to a compact manifold mapped onto the
sublevel, ends at the crossings and at the points of the surface below, and gives its meridians
the degrees of the colours. -/
theorem exists_halfGraph (hg : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ g)
    (he : ContMDiff (𝓡 2) (collarModel 2) ∞ e) (hinj : Injective e)
    (hrange : range e = g ⁻¹' {0}) (himg : C.graph.image ∩ g ⁻¹' {0} = e '' F.points)
    (hcoupon : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, g (C.graph.coupon k q) ≠ 0)
    (hcross : ∀ i s, ∀ t ∈ C.graph.domain s, C.graph.curve s t = e (F.point i).proj →
      C.graph.strandColour s = F.colour i ∧
        differential (collarModel 2) 𝓘(ℝ, ℝ) g (e (F.point i).proj) (C.graph.velocity s t) ≠
          (0 : ℝ) ∧
        ∃ a : ℝ, 0 < a ∧ ((C.graph.band s t).2 : E2) = a • differential (𝓡 2) (collarModel 2) e
          (F.point i).proj ((if F.sign i then (1 : ℝ) else -1) • (F.point i).2))
    {oW : ManifoldOrientation (collarModel 2) W}
    (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j) (hjinj : Injective j)
    (hjbij : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) j p))
    (hjo : IsOrientationPreserving oW C.bordism.orientation j) (hjr : range j = {x | g x ≤ 0})
    (hφ : ContMDiff (𝓡 2) (collarModel 2) ∞ φ) (hjφ : ∀ y, j (φ y) = e y)
    (hφA : ContMDiff (𝓡 2) (collarModel 2) ∞ φA) (hφAinj : Injective φA)
    (hφAd : ∀ x, Injective (differential (𝓡 2) (collarModel 2) (j ∘ φA) x))
    (hA : ∀ x, g (j (φA x)) < 0) (hbd : (collarModel 2).boundary W = range φA ∪ range φ)
    (hjbd : ∀ x, (collarModel 2).IsBoundaryPoint (j (φA x)))
    (hjbd' : ∀ p, (collarModel 2).IsBoundaryPoint (j p) → p ∈ range φA)
    (hold : ∀ i b k, C.graph.endpoint (i, b) = Sum.inr k →
      g (C.graph.edge i ((b : ℕ) : ℝ)).proj ≤ 0 →
      ∃ p, IsMarkedEnd C.graph (j ∘ φA) (A.point p) (A.sign p) (A.colour p) i b)
    (hAimg : ∀ x, j (φA x) ∈ C.graph.image ↔ x ∈ A.points)
    (hAend : ∀ p, ∃ i b k, C.graph.endpoint (i, b) = Sum.inr k ∧
      (C.graph.edge i ((b : ℕ) : ℝ)).proj = j (φA (A.point p).proj)) :
    ∃ (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (collarModel 2) W) (E : Fin G.numEnds ≃ Fin A.numPoints ⊕ Fin F.numPoints),
      (∀ i b k, G.endpoint (i, b) = Sum.inr k → Sum.elim
        (fun p => IsMarkedEnd G φA (A.point p) (A.sign p) (A.colour p) i b ∧
          ∀ i' c k', C.graph.endpoint (i', c) = Sum.inr k' →
            (C.graph.edge i' ((c : ℕ) : ℝ)).proj = j (φA (A.point p).proj) → b = c)
        (fun q => IsMarkedEnd G φ (F.point q) (F.sign q) (F.colour q) i b ∧
          ∃ s, ∃ t ∈ C.graph.domain s, C.graph.curve s t = e (F.point q).proj ∧
            (b = 0 ↔ differential (collarModel 2) 𝓘(ℝ, ℝ) g (e (F.point q).proj)
              (C.graph.velocity s t) < (0 : ℝ))) (E k)) ∧
      G.image ∩ (collarModel 2).boundary W = φA '' A.points ∪ φ '' F.points ∧
      j '' G.image = C.graph.image ∩ {x | g x ≤ 0} ∧
      G.couponsAlong j = {q ∈ C.graph.couponsAlong id | range q.2 ⊆ {x | g x ≤ 0}} ∧
      G.strandsAlong (collarModel 2) j univ =
        C.graph.strandsAlong (collarModel 2) id {x | g x ≤ 0} ∧
      ∀ (k : C(↥G.imageᶜ, C.Complement)), (∀ p, (k p : C.Carrier) = j p.1) →
        ∀ (s : G.Strand) (γ : C(Circle, ↥G.imageᶜ)),
          IsMeridianLoop oW G.image (G.curve s) (G.domain s) γ →
            UnrolledWeightModule.weightDegree
              (RelativeCohomologyOne.toHomologyHom C.omega (loopHomologyClass (k.comp γ)))
              (G.strandColour s) := by
  classical
  rcases isEmpty_or_nonempty W with hW | hW
  · let G := (ClosedEmbeddedRibbonGraph.empty (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (collarModel 2) W).1
    have : IsEmpty (Fin A.numPoints) := ⟨fun p => isEmptyElim (φA (A.point p).proj)⟩
    have : IsEmpty (Fin F.numPoints) := ⟨fun p => isEmptyElim (φ (F.point p).proj)⟩
    have : IsEmpty (Fin G.numEnds) := Fin.isEmpty
    have hno : ∀ x : C.Carrier, ¬ g x ≤ 0 := fun x hx => isEmptyElim (hjr.ge hx).choose
    refine ⟨G, Equiv.equivOfIsEmpty _ _, fun _ _ k _ => isEmptyElim k, ?_, ?_, ?_, ?_,
      fun _ _ _ γ _ => isEmptyElim (γ 1).1⟩
    · ext x; exact isEmptyElim x
    · ext x
      exact ⟨fun ⟨p, _⟩ => isEmptyElim p, fun h => absurd h.2 (hno x)⟩
    · ext q
      exact ⟨fun ⟨c, _⟩ => c.elim0, fun h => absurd (h.2 ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, rfl⟩)
        (hno _)⟩
    · ext q
      refine ⟨fun ⟨s, _⟩ => ?_, fun ⟨s, t, _, h, _⟩ => absurd h (hno _)⟩
      rcases s with i | i <;> exact i.elim0
  have hend : ∀ i b k, C.graph.endpoint (i, b) = Sum.inr k →
      g (C.graph.edge i ((b : ℕ) : ℝ)).proj ≠ 0 := fun i b k hk h0 => by
    obtain ⟨p, -, hp, -⟩ := hold i b k hk h0.le
    exact (hA _).ne ((congrArg g hp).symm.trans h0)
  have hwall : ∀ i b k, C.graph.endpoint (i, b) = Sum.inr k →
      g (C.graph.edge i ((b : ℕ) : ℝ)).proj < 0 →
      ∃ h : C.Carrier → ℝ,
        MDifferentiableAt (collarModel 2) 𝓘(ℝ) h (C.graph.curve (Sum.inr i) ((b : ℕ) : ℝ)) ∧
        IsLocalMin h (C.graph.curve (Sum.inr i) ((b : ℕ) : ℝ)) ∧
        differential (collarModel 2) 𝓘(ℝ) h (C.graph.curve (Sum.inr i) ((b : ℕ) : ℝ))
          (C.graph.velocity (Sum.inr i) ((b : ℕ) : ℝ)) ≠ (0 : ℝ) := fun i b k hk hlt => by
    obtain ⟨p, -, hp, hv, -⟩ := hold i b k hk hlt.le
    obtain ⟨h, h1, h2, h3⟩ := exists_isLocalMin_differential_ne_zero
      ((hj.comp hφA _).mdifferentiableAt (by simp)) (hφAd _) (hjbd _) hv
    have hp' : C.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) = (j ∘ φA) (A.point p).proj := hp
    refine ⟨h, ?_, ?_, ?_⟩ <;> rw [hp']
    exacts [h1, h2, h3]
  have hZ : (e '' F.points).Finite := (finite_range _).image e
  have hZeq : C.graph.image ∩ g ⁻¹' {0} = hZ.toFinset := by rw [hZ.coe_toFinset, himg]
  have hcr : ∀ s, ∀ t ∈ C.graph.domain s, g (C.graph.curve s t) = 0 →
      differential (collarModel 2) 𝓘(ℝ, ℝ) g (C.graph.curve s t) (C.graph.velocity s t) ≠
        (0 : ℝ) := by
    intro s t ht h0
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := himg.subset ⟨.inl (mem_iUnion.2 ⟨s, t, ht, rfl⟩), h0⟩
    have h := (hcross i s t ht hi.symm).2.1
    rwa [← hi]
  obtain ⟨G, hGimg, hGc, hGcoup, hGstr, σ, hσ⟩ :=
    C.graph.exists_sublevel_of_ends hg hend hwall hZ.toFinset hZeq hcoupon hcr
  have hGr : G.image ⊆ range j := by rw [hjr, hGimg]; exact inter_subset_right
  have hint : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, range j ∈ 𝓝 (G.coupon k q) := fun k q hq => by
    rw [hjr]
    exact Filter.mem_of_superset
      ((isOpen_lt hg.continuous continuous_const).mem_nhds (hGc k q hq))
      fun x (hx : g x < 0) => le_of_lt hx
  have hcores : EmbeddedRibbonGraph.CoresLie G C.graph := fun s t ht => by
    obtain ⟨s', t', ht', -, hq⟩ := C.graph.mem_strandsAlong_id.1
      (hGstr.subset (G.mem_strandsAlong_id.2 ⟨s, t, ht, mem_univ _, rfl⟩))
    obtain ⟨hc, hq⟩ := Prod.mk.inj hq
    obtain ⟨hb, hv⟩ := Prod.mk.inj hq
    obtain ⟨a, ha, hav⟩ := hv.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    exact ⟨s', t', ht',
      congrArg (fun z : TangentBundle (collarModel 2) C.Carrier => z.proj) hb.symm,
      hc.symm, a, ha, (one_smul ℝ _).symm.trans hav.symm⟩
  set L := G.lift hj hjinj hjbij hGr hint
  have hLimg : j '' L.image = C.graph.image ∩ {x | g x ≤ 0} :=
    (G.image_image_lift hj hjinj hjbij hGr hint).trans hGimg
  have hmem : ∀ p, j p ∈ C.graph.image ↔ p ∈ L.image := fun p => by
    refine ⟨fun h => ?_, fun h => (hLimg.subset ⟨p, h, rfl⟩).1⟩
    obtain ⟨q, hq, hqp⟩ := hLimg.superset ⟨h, hjr.subset ⟨p, rfl⟩⟩
    exact hjinj hqp ▸ hq
  -- the framed point at a free end
  have hZmem : ∀ k, ∃ x : Fin A.numPoints ⊕ Fin F.numPoints,
      Sum.elim (fun p => j (φA (A.point p).proj)) (fun q => e (F.point q).proj) x =
        (σ k : C.Carrier) := fun k => by
    rcases (σ k).2 with h | ⟨i, b, l, hl, hlt, hx⟩
    · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hZ.mem_toFinset.1 h
      exact ⟨Sum.inr q, hq⟩
    · obtain ⟨p, -, hp, -⟩ := hold i b l hl (hx ▸ hlt.le)
      exact ⟨Sum.inl p, hp.symm.trans hx⟩
  choose E hE using hZmem
  have hEinj : Injective E := fun k l h => σ.injective (Subtype.ext (by rw [← hE, h, hE]))
  have he0 : ∀ y, g (e y) = 0 := fun y => hrange.subset ⟨y, rfl⟩
  have hEsurj : Surjective E := fun x => by
    rcases x with p | q
    · obtain ⟨i, b, l, hl, hpt⟩ := hAend p
      refine ⟨σ.symm ⟨_, Or.inr ⟨i, b, l, hl, hpt ▸ hA _, hpt⟩⟩, ?_⟩
      have h := hE (σ.symm ⟨_, Or.inr ⟨i, b, l, hl, hpt ▸ hA _, hpt⟩⟩)
      rw [σ.apply_symm_apply] at h
      rcases hx : E _ with p' | q' <;> rw [hx] at h
      · exact congrArg Sum.inl (A.injective_point (hφAinj (hjinj h)))
      · exact absurd ((congrArg g h).symm.trans (he0 _)) (hA _).ne
    · refine ⟨σ.symm ⟨_, Or.inl (hZ.mem_toFinset.2 ⟨_, ⟨q, rfl⟩, rfl⟩)⟩, ?_⟩
      have h := hE (σ.symm ⟨_, Or.inl (hZ.mem_toFinset.2 ⟨_, ⟨q, rfl⟩, rfl⟩)⟩)
      rw [σ.apply_symm_apply] at h
      rcases hx : E _ with p' | q' <;> rw [hx] at h
      · exact absurd ((congrArg g h).trans (he0 _)) (hA _).ne
      · exact congrArg Sum.inr (F.injective_point (hinj h))
  refine ⟨L, Equiv.ofBijective E ⟨hEinj, hEsurj⟩, fun i b k hk => ?_, ?_, hLimg,
    (G.couponsAlong_lift hj hjinj hjbij hGr hint).trans hGcoup,
    (G.strandsAlong_lift hj hjinj hjbij hGr hint).trans hGstr, fun k hk s γ hγ => ?_⟩
  · obtain ⟨hpos, hmatch⟩ := hσ i b k hk
    have hback := G.tangentMap_band_lift hj hjinj hjbij hGr hint (Sum.inr i) (arcEnd_mem_Icc b)
    have hpr : j ((L.edge i ((b : ℕ) : ℝ)).proj) = (σ k : C.Carrier) :=
      (congrArg (fun z : TangentBundle (collarModel 2) C.Carrier => z.proj) hback).trans hpos
    have hband : (differential (collarModel 2) (collarModel 2) j (L.edge i ((b : ℕ) : ℝ)).proj
        (L.edge i ((b : ℕ) : ℝ)).2 : E2) = (G.edge i ((b : ℕ) : ℝ)).2 :=
      congrArg (fun z : TangentBundle (collarModel 2) C.Carrier => (z.2 : E2)) hback
    have hvel := G.differential_velocity_lift_strand hj hjinj hjbij hGr hint (Sum.inr i)
      (arcEnd_mem_Icc b)
    show Sum.elim _ _ (E k)
    rcases hEk : E k with p | q
    · have hp : j (φA (A.point p).proj) = (σ k : C.Carrier) := by simpa [hEk] using hE k
      obtain ⟨i', c, k', hk', hpt⟩ := hAend p
      obtain ⟨p', hcol', hp', hvn, a, ha, hband'⟩ := hold i' c k' hk' (hpt ▸ (hA _).le)
      obtain rfl : p' = p := A.injective_point (hφAinj (hjinj (hp'.symm.trans hpt)))
      obtain ⟨hcolG, hbandG, ⟨a', ha', hv⟩, -, hbc⟩ :=
        hmatch (Sum.inr i') ((c : ℕ) : ℝ) (arcEnd_mem_Icc c) (hpt.trans hp)
      refine ⟨isMarkedEnd_of_comp hj hjinj hjbij hφA (hcolG.symm.trans hcol') (hpr.trans hp.symm)
        (hvel.trans hv) ?_
        (hband.trans (congrArg (fun z : TangentBundle (collarModel 2) C.Carrier => (z.2 : E2))
          hbandG.symm)) ha hband', fun i'' c'' k'' hk'' hpt'' => ?_⟩
      · rintro ⟨u, hu⟩
        refine hvn ⟨a'⁻¹ • u, ?_⟩
        rw [map_smul]
        exact (congrArg (a'⁻¹ • ·) hu).trans (inv_smul_smul₀ ha'.ne' _)
      · have hcc := C.graph.injOn_edge (x₁ := (i', ((c : ℕ) : ℝ))) (x₂ := (i'', ((c'' : ℕ) : ℝ)))
          (arcEnd_mem_Icc c) (arcEnd_mem_Icc c'') (hpt.trans hpt''.symm)
        obtain ⟨-, hcc'⟩ := Prod.mk.inj hcc
        exact (hbc i' c k' hk' rfl rfl (hp ▸ hA _)).trans (Fin.ext (Nat.cast_injective hcc'))
    · have hp : e (F.point q).proj = (σ k : C.Carrier) := by simpa [hEk] using hE k
      obtain ⟨s, t, ht, hst⟩ : ∃ s, ∃ t ∈ C.graph.domain s,
          C.graph.curve s t = e (F.point q).proj := by
        have hm : e (F.point q).proj ∈ C.graph.image ∩ g ⁻¹' {0} :=
          himg.symm ▸ ⟨_, ⟨q, rfl⟩, rfl⟩
        rcases hm.1 with h | h
        · obtain ⟨s, t, ht, hst⟩ := mem_iUnion.1 h
          exact ⟨s, t, ht, hst⟩
        · obtain ⟨c, u, hu, hcu⟩ := mem_iUnion.1 h
          exact absurd ((congrArg g hcu).trans hm.2) (hcoupon c u hu)
      obtain ⟨hcol, hne, a, ha, hband'⟩ := hcross q s t ht hst
      obtain ⟨hcolG, hbandG, ⟨a', ha', hv⟩, hb0, -⟩ := hmatch s t ht (hst.trans hp)
      have hje : differential (𝓡 2) (collarModel 2) (j ∘ φ) (F.point q).proj =
          differential (𝓡 2) (collarModel 2) e (F.point q).proj := by
        rw [show j ∘ φ = e from funext hjφ]
      refine ⟨isMarkedEnd_of_comp hj hjinj hjbij hφ (hcolG.symm.trans hcol)
        (hpr.trans (hp.symm.trans (hjφ _).symm)) (hvel.trans hv) ?_
        (hband.trans (congrArg (fun z : TangentBundle (collarModel 2) C.Carrier => (z.2 : E2))
          hbandG.symm)) ha (by rw [hje]; exact hband'), s, t, ht, hst, ?_⟩
      · rintro ⟨u, hu⟩
        rw [hje] at hu
        have h0 : differential (collarModel 2) 𝓘(ℝ, ℝ) g (e (F.point q).proj)
            (differential (𝓡 2) (collarModel 2) e (F.point q).proj u) = (0 : ℝ) := by
          have h := differential_comp ((hg _).mdifferentiableAt (by simp))
            ((he (F.point q).proj).mdifferentiableAt (by simp))
          rw [show g ∘ e = fun _ => (0 : ℝ) from funext he0, differential, mfderiv_const] at h
          exact (DFunLike.congr_fun h u).symm
        rw [hu, map_smul] at h0
        exact hne ((smul_eq_zero.1 h0).resolve_left ha'.ne')
      · have := hb0 (hp ▸ he0 _)
        rwa [hst] at this
  · rw [hbd]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨hp, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
      · exact Or.inl ⟨x, (hAimg x).1 ((hmem _).2 hp), rfl⟩
      · obtain ⟨z, hz, hzy⟩ := himg.subset ⟨(hmem _).2 hp, show g (j (φ y)) = 0 by
          rw [hjφ]; exact he0 y⟩
        exact Or.inr ⟨z, hz, congrArg φ (hinj (hzy.trans (hjφ y)))⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨(hmem _).1 ((hAimg x).2 hx), Or.inl ⟨x, rfl⟩⟩
      · refine ⟨(hmem _).1 ?_, Or.inr ⟨z, rfl⟩⟩
        rw [hjφ]
        exact (himg.superset ⟨z, hz, rfl⟩).1
  · obtain ⟨ψ, hloc, hψinj, hψo, hK, ⟨v, hv, hvc, hva⟩, hw⟩ := hγ
    have hψint : ∀ x, (collarModel 2).IsInteriorPoint (ψ x) := fun x =>
      ((hloc x).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
    have hloc' : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (j ∘ ψ) x := fun x =>
      (hloc x).comp _ _ (isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image (hψint x)
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
          (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hψint x)
            (show ψ x ∈ (collarModel 2).boundary W from hbd ▸ Or.inl (hjbd' _ h)))
        Filter.univ_mem hj.contMDiffOn (hjbij _))
    have hmer : IsMeridianLoop C.bordism.orientation C.graph.image (G.curve s) (G.domain s)
        (k.comp γ) :=
      ⟨j ∘ ψ, hloc', hjinj.comp hψinj,
        IsOrientationPreserving.comp (fun p => hjo p) hψo
          (fun p => (hj p).mdifferentiableAt (by simp))
          (fun x => (hloc x).mdifferentiableAt (by simp)),
        fun x => (hmem _).trans (hK x),
        ⟨v, hv, hvc, fun z => ⟨(hva z).1, (congrArg j (hva z).2).trans
          (congrArg (fun q : TangentBundle (collarModel 2) C.Carrier => q.proj)
            (G.tangentMap_band_lift hj hjinj hjbij hGr hint s (hva z).1))⟩⟩,
        fun w => (hk (γ w)).trans (congrArg j (hw w))⟩
    obtain ⟨s', hs', hmer'⟩ := hmer.exists_strand_of_coresLie hcores
    refine (congrArg (UnrolledWeightModule.weightDegree _) (hs'.trans ?_)).mp
      (C.omega_meridian s' _ hmer')
    rcases s with i | i <;> rfl

end Canon.DecoratedCobordism

end
