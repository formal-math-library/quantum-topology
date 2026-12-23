import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.AlongComp
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Class
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Model
import Canon.Other.Proofs.Lemmas.Manifold.Relative.PathInterval

/-!
# Finger caps beside an identity cylinder

Planes of the first part of a disjoint union of surfaces are planes of the union; the finger graph
over them is that over the first part beside the vertical graph over the second, and a finger cap
beside an identity cylinder is a finger cap.

## Main results

* `Canon.DecoratedSurface.IsFingerPlanes.inl`;
* `Canon.DecoratedCobordism.IsFingerCap.disjointSum`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

variable {S : DecoratedSurface r} {B : DecoratedSurface r} {n : ℕ}
  {κ : Fin n → E2 → S.surface.carrier}

/-- Planes of the first part are planes of the union. -/
theorem IsFingerPlanes.inl (hκ : S.IsFingerPlanes κ) (B : DecoratedSurface r) :
    (S.disjointUnion B).IsFingerPlanes fun i ↦ Sum.inl ∘ κ i := by
  refine ⟨fun i y ↦ ?_, fun i ↦ Sum.inl_injective.comp (hκ.injective i), fun i ↦ ?_,
    fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
        (Sum.inl ∘ κ i : E2 → S.surface.carrier ⊕ B.surface.carrier) y :=
      IsLocalDiffeomorphAt.comp _ _ (hκ.isLocalDiffeomorph i y) (isLocalDiffeomorph_inl _)
    exact h
  · exact (S.surface.orientation.isOrientationPreserving_inl B.surface.orientation).comp
      (hκ.isOrientationPreserving i) mdifferentiableAt_inl
      fun y ↦ (hκ.isLocalDiffeomorph i y).mdifferentiableAt (by simp)
  · show Disjoint (range (Sum.inl ∘ κ i)) (range (Sum.inl ∘ κ j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff Sum.inl_injective).2 (hκ.pairwise_disjoint hij)
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ h
    exact (hκ.disjoint_points i).notMem_of_mem_left ⟨y, rfl⟩
      ((S.mem_range_sumPoint B (x := Sum.inl (κ i y))).1 h)
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
    change S.sumBasePoint B _ = _ at hk
    rw [sumBasePoint, comp_apply, Equiv.symm_apply_apply] at hk
    rcases k with k | k
    · exact (hκ.disjoint_basePoints i).notMem_of_mem_left ⟨y, rfl⟩ ⟨k, Sum.inl_injective hk⟩
    · exact Sum.inr_ne_inl hk

variable {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd E2 (EuclideanHalfSpace 1)) W]

/-- An edge that is the image of one under a map of tubes has the same data along any map as that
one along the composite. -/
private lemma edgeData_eq {X Y : DecoratedSurface r}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) X.Tube}
    {H : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) Y.Tube}
    {J : X.Tube → Y.Tube} (hJ : MDifferentiable (collarModel 2) (collarModel 2) J)
    {g : Y.Tube → W} (hg : MDifferentiable (collarModel 2) (collarModel 2) g)
    {e : Fin G.numEdges} {e' : Fin H.numEdges} (hcol : H.edgeColour e' = G.edgeColour e)
    (hband : ∀ t, H.edge e' t = tangentMap (collarModel 2) (collarModel 2) J (G.edge e t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((H.strandColour (Sum.inr e'),
      (⟨g (H.curve (Sum.inr e') t), differential (collarModel 2) (collarModel 2) g
        (H.curve (Sum.inr e') t) (H.band (Sum.inr e') t).2⟩ : TangentBundle (collarModel 2) W),
      ((fun c : ℝ ↦ c • differential (collarModel 2) (collarModel 2) g
        (H.curve (Sum.inr e') t) (H.velocity (Sum.inr e') t)) '' Ioi 0 :
          Set (E2 × E1))) : UnrolledWeightModule r × _ × _) =
      (G.strandColour (Sum.inr e),
        (⟨g (J (G.curve (Sum.inr e) t)), differential (collarModel 2) (collarModel 2) (g ∘ J)
          (G.curve (Sum.inr e) t) (G.band (Sum.inr e) t).2⟩ : TangentBundle (collarModel 2) W),
        (fun c : ℝ ↦ c • differential (collarModel 2) (collarModel 2) (g ∘ J)
          (G.curve (Sum.inr e) t) (G.velocity (Sum.inr e) t)) '' Ioi 0) := by
  have hc : H.curve (Sum.inr e') = J ∘ G.curve (Sum.inr e) :=
    funext fun u ↦ congrArg Bundle.TotalSpace.proj (hband u)
  have hv : (H.velocity (Sum.inr e') t : E2 × E1) =
      differential (collarModel 2) (collarModel 2) J (G.curve (Sum.inr e) t)
        (G.velocity (Sum.inr e) t) := by
    unfold EmbeddedRibbonGraph.velocity
    rw [hc]
    exact DFunLike.congr_fun (mfderiv_comp_mfderivWithin t (hJ _)
      (G.mdifferentiableWithinAt_curve (Sum.inr e) ht)
      (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt) (1 : ℝ)
  have hb : ((H.band (Sum.inr e') t).2 : E2 × E1) =
      differential (collarModel 2) (collarModel 2) J (G.curve (Sum.inr e) t)
        (G.band (Sum.inr e) t).2 :=
    congrArg (fun q : TangentBundle (collarModel 2) Y.Tube ↦ (q.2 : E2 × E1)) (hband t)
  rw [differential_comp (hg _) (hJ _), congrFun hc t]
  refine Prod.ext hcol (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    (image_congr fun c _ ↦ congrArg (c • ·) ?_))
  · exact congrArg (differential (collarModel 2) (collarModel 2) g _) hb
  · exact congrArg (differential (collarModel 2) (collarModel 2) g _) hv

/-- Into the first part of a union the differential is the same. -/
private lemma differential_inl_comp {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [TopologicalSpace M'] [ChartedSpace E2 M'] {f : E2 → M} {y : E2}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f y) :
    (differential (𝓡 2) (𝓡 2) (Sum.inl ∘ f : E2 → M ⊕ M') y : E2 →L[ℝ] E2) =
      differential (𝓡 2) (𝓡 2) f y := by
  rw [differential_comp (mdifferentiableAt_inl _) hf, differential_inl]
  rfl

variable (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r) (B)
include hκ

/-- The edges of the finger graph of the union are those of the two parts. -/
private lemma edge_inl (e : Fin S.numPoints ⊕ Fin n) (t : ℝ) :
    ((hκ.inl B).fingerGraph V).edge (finSumFinEquiv
        (Sum.map (fun i ↦ finSumFinEquiv (Sum.inl i)) id e)) t =
      tangentMap (collarModel 2) (collarModel 2) (S.tubeInl B)
        ((hκ.fingerGraph V).edge (finSumFinEquiv e) t) := by
  show fingerBand _ (finSumFinEquiv.symm _) t = tangentMap _ _ _
    (fingerBand κ (finSumFinEquiv.symm _) t)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases e with i | i
  · exact Bundle.TotalSpace.ext (S.strandBand_inl B i t).1
      (heq_of_eq ((S.strandBand_inl B i t).2.trans (S.differential_tubeInl B _ _).symm))
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq (Eq.trans ?_ (S.differential_tubeInl B _ _).symm))
    exact congrArg (fun L : E2 →L[ℝ] E2 ↦ (L (EuclideanSpace.single 0 1), (0 : E1)))
      (differential_inl_comp (M' := B.surface.carrier)
        ((hκ.isLocalDiffeomorph i _).mdifferentiableAt (by simp)))

private lemma edge_inr (b : Fin B.numPoints) (t : ℝ) :
    ((hκ.inl B).fingerGraph V).edge (finSumFinEquiv
        (Sum.inl (finSumFinEquiv (Sum.inr b)))) t =
      tangentMap (collarModel 2) (collarModel 2) (S.tubeInr B) (B.strandBand b t) := by
  show fingerBand _ (finSumFinEquiv.symm _) t = _
  rw [Equiv.symm_apply_apply]
  exact Bundle.TotalSpace.ext (S.strandBand_inr B b t).1
    (heq_of_eq ((S.strandBand_inr B b t).2.trans (S.differential_tubeInr B _ _).symm))

/-- What the finger graph of the union covers along a map is what the two parts cover. -/
theorem IsFingerPlanes.strandsAlong_inl {g : (S.disjointUnion B).Tube → W}
    (hg : MDifferentiable (collarModel 2) (collarModel 2) g) :
    ((hκ.inl B).fingerGraph V).strandsAlong (collarModel 2) g univ =
      (hκ.fingerGraph V).strandsAlong (collarModel 2) (g ∘ S.tubeInl B) univ ∪
        B.verticalGraph.strandsAlong (collarModel 2) (g ∘ S.tubeInr B) univ := by
  have hl : MDifferentiable (collarModel 2) (collarModel 2) (S.tubeInl B) := fun p ↦
    (mdifferentiableAt_inl p.1).prodMap mdifferentiableAt_id
  have hr : MDifferentiable (collarModel 2) (collarModel 2) (S.tubeInr B) := fun p ↦
    (mdifferentiableAt_inr p.1).prodMap mdifferentiableAt_id
  have el : ∀ e t, t ∈ Icc (0 : ℝ) 1 → _ := fun e t ↦
    edgeData_eq (G := hκ.fingerGraph V) (H := (hκ.inl B).fingerGraph V) hl hg
      (e := finSumFinEquiv e)
      (e' := finSumFinEquiv (Sum.map (fun i ↦ finSumFinEquiv (Sum.inl i)) id e))
      (by
        show Sum.elim _ _ (finSumFinEquiv.symm _) = Sum.elim _ _ (finSumFinEquiv.symm _)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rcases e with i | i
        · show Sum.elim S.colour B.colour (finSumFinEquiv.symm _) = S.colour i
          rw [Equiv.symm_apply_apply]
          rfl
        · rfl) (edge_inl B hκ V e) (t := t)
  have er : ∀ b t, t ∈ Icc (0 : ℝ) 1 → _ := fun b t ↦
    edgeData_eq (G := B.verticalGraph) (H := (hκ.inl B).fingerGraph V) hr hg (e := b)
      (e' := finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr b))))
      (by
        show Sum.elim _ _ (finSumFinEquiv.symm _) = B.colour b
        rw [Equiv.symm_apply_apply]
        show Sum.elim S.colour B.colour (finSumFinEquiv.symm _) = B.colour b
        rw [Equiv.symm_apply_apply]
        rfl) (edge_inr B hκ V b) (t := t)
  ext q
  constructor
  · rintro ⟨e | e, t, ht, -, rfl⟩
    · exact Fin.elim0 e
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective e
    rcases e with j | i
    · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rcases j with a | b
      exacts [Or.inl ⟨Sum.inr (finSumFinEquiv (Sum.inl a)), t, ht, trivial, el (Sum.inl a) t ht⟩,
        Or.inr ⟨Sum.inr b, t, ht, trivial, er b t ht⟩]
    · exact Or.inl ⟨Sum.inr (finSumFinEquiv (Sum.inr i)), t, ht, trivial, el (Sum.inr i) t ht⟩
  · rintro (⟨e | e, t, ht, -, rfl⟩ | ⟨e | b, t, ht, -, rfl⟩)
    · exact Fin.elim0 e
    · obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective e
      exact ⟨Sum.inr (finSumFinEquiv (Sum.map (fun i ↦ finSumFinEquiv (Sum.inl i)) id e)), t, ht,
        trivial, (el e t ht).symm⟩
    · exact Fin.elim0 e
    · exact ⟨Sum.inr (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr b)))), t, ht, trivial,
        (er b t ht).symm⟩

/-- The finger graph of the union covers the two parts. -/
theorem IsFingerPlanes.image_inl :
    ((hκ.inl B).fingerGraph V).image =
      S.tubeInl B '' (hκ.fingerGraph V).image ∪ S.tubeInr B '' B.verticalGraph.image := by
  rw [(hκ.inl B).image_fingerGraph, hκ.image_fingerGraph]
  ext ⟨x, t⟩
  constructor
  · rintro (⟨hx, -⟩ | h)
    · rcases x with x | x
      · exact Or.inl ⟨(x, t), Or.inl ⟨(S.mem_range_sumPoint B (x := Sum.inl x)).1 hx, trivial⟩,
          rfl⟩
      · exact Or.inr ⟨(x, t), B.mem_image_verticalGraph.2
          ((S.mem_range_sumPoint B (x := Sum.inr x)).1 hx), rfl⟩
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      exact Or.inl ⟨(κ i p.1, p.2), Or.inr (mem_iUnion.2 ⟨i, p, hp, rfl⟩), he⟩
  · rintro (⟨⟨y, u⟩, hy, he⟩ | ⟨⟨y, u⟩, hy, he⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    · rcases hy with ⟨hy, -⟩ | h
      · exact Or.inl ⟨(S.mem_range_sumPoint B (x := Sum.inl y)).2 hy, trivial⟩
      · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨i, p, hp, congrArg (S.tubeInl B) he⟩)
    · exact Or.inl ⟨(S.mem_range_sumPoint B (x := Sum.inr y)).2
        (B.mem_image_verticalGraph.1 hy), trivial⟩

end DecoratedSurface

namespace DecoratedCobordism

open DecoratedSurface

variable {S T : DecoratedSurface r} {n : ℕ} {κ : Fin n → E2 → S.surface.carrier}
  {V : UnrolledWeightModule r} {C : DecoratedCobordism T S}

variable {S' T' : DecoratedSurface r} (M : DecoratedCobordism T S) (N : DecoratedCobordism T' S')

/-- In the first part of a disjoint sum a path has its value in that part. -/
private lemma pathValue_complementInl {p q : M.Complement} (δ : Path p q)
    (hp : p ∈ Subtype.val ⁻¹' M.basePoints) (hq : q ∈ Subtype.val ⁻¹' M.basePoints) :
    RelativeCohomologyOne.pathValue (δ.map (M.complementInl N).continuous)
        (s := Subtype.val ⁻¹' M.sumBase N) ((M.inl_mem_sumBase N).2 hp)
        ((M.inl_mem_sumBase N).2 hq) (M.sumClass N) =
      RelativeCohomologyOne.pathValue δ hp hq M.omega :=
  (RelativeCohomologyOne.pathValue_map (M.complementInl N)
    (fun _ h ↦ (M.inl_mem_sumBase N).2 h) δ hp hq _).symm.trans
      (congrArg _ (M.map_complementInl_sumClass N))

/-- In the second part of a disjoint sum a path has its value in that part. -/
private lemma pathValue_complementInr {p q : N.Complement} (δ : Path p q)
    (hp : p ∈ Subtype.val ⁻¹' N.basePoints) (hq : q ∈ Subtype.val ⁻¹' N.basePoints) :
    RelativeCohomologyOne.pathValue (δ.map (M.complementInr N).continuous)
        (s := Subtype.val ⁻¹' M.sumBase N) ((M.inr_mem_sumBase N).2 hp)
        ((M.inr_mem_sumBase N).2 hq) (M.sumClass N) =
      RelativeCohomologyOne.pathValue δ hp hq N.omega :=
  (RelativeCohomologyOne.pathValue_map (M.complementInr N)
    (fun _ h ↦ (M.inr_mem_sumBase N).2 h) δ hp hq _).symm.trans
      (congrArg _ (M.map_complementInr_sumClass N))

/-- A finger cap beside an identity cylinder is a finger cap. -/
theorem IsFingerCap.disjointSum (hC : C.IsFingerCap κ V) (B : DecoratedSurface r) :
    (C.disjointSum B.identityCylinder).IsFingerCap (fun i ↦ Sum.inl ∘ κ i) V := by
  obtain ⟨hκ, ι, θ, hθ, hbij, himm, hor, htop, hbot, hbase, himg, hcou, hstr, hpath⟩ := hC
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hθb : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) θ p) := fun p ↦
    ⟨himm p, (LinearMap.injective_iff_surjective
      (f := (differential (collarModel 2) (collarModel 2) θ p).toLinearMap)).1 (himm p)⟩
  let h : S.Tube ≃ₜ C.Carrier := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective θ hbij) hθ.continuous
  let θD : S.Tube ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier :=
    ⟨h.toEquiv, hθ, contMDiff_symm_of_bijective_mfderiv h hθ hθb⟩
  have hθl : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ θ := θD.isLocalDiffeomorph
  have hid : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (id : B.Tube → B.Tube) :=
    (Diffeomorph.refl (collarModel 2) B.Tube ∞).isLocalDiffeomorph
  let θ' : (S.disjointUnion B).Tube → C.Carrier ⊕ B.Tube := Manifold.sumProdMap θ id
  have hθ' : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ θ' :=
    Manifold.isLocalDiffeomorph_sumProdMap hθl hid
  refine ⟨hκ.inl B, ι.sumCongr (Diffeomorph.refl _ _ _), θ', hθ'.contMDiff, ⟨?_, ?_⟩,
    fun p ↦ (Canon.bijective_differential (hθ' p) (by simp)).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x | x, t⟩ ⟨y | y, u⟩ e <;>
      simp only [θ', Manifold.sumProdMap, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hbij.1 (Sum.inl_injective e))
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective e)
      rfl
  · rintro (m | ⟨y, u⟩)
    · obtain ⟨⟨x, t⟩, rfl⟩ := hbij.2 m
      exact ⟨(Sum.inl x, t), rfl⟩
    · exact ⟨(Sum.inr y, u), rfl⟩
  · exact isOrientationPreserving_sumProdMap hor (isOrientationPreserving_id _) hθl hid
  · rintro (y | y)
    · exact congrArg Sum.inl (htop y)
    · exact congrArg Sum.inr (B.identityBordism_outFace y).symm
  · rintro (x | x)
    · exact congrArg Sum.inl (hbot x)
    · exact congrArg Sum.inr (B.identityBordism_inFace x).symm
  · show Sum.map ι id '' range (Sum.map T.basePoint B.basePoint ∘ finSumFinEquiv.symm) =
      range (Sum.map S.basePoint B.basePoint ∘ finSumFinEquiv.symm)
    rw [finSumFinEquiv.symm.surjective.range_comp, finSumFinEquiv.symm.surjective.range_comp]
    ext (x | x)
    · simp only [mem_image, mem_range, Sum.exists, Sum.map_inl, Sum.map_inr]
      simpa using Set.ext_iff.1 hbase x
    · simp
  · show (C.graph.disjointSum B.verticalGraph).image = _
    rw [EmbeddedRibbonGraph.image_disjointSum, himg]
    refine Eq.trans ?_ (congrArg (θ' '' ·) (hκ.image_inl B V).symm)
    ext q
    constructor
    · rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [⟨S.tubeInl B p, Or.inl ⟨p, hp, rfl⟩, rfl⟩, ⟨S.tubeInr B p, Or.inr ⟨p, hp, rfl⟩, rfl⟩]
    · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
      exacts [Or.inl ⟨_, ⟨p, hp, rfl⟩, rfl⟩, Or.inr ⟨p, hp, rfl⟩]
  · have : IsEmpty (Fin C.graph.numCoupons) :=
      range_eq_empty_iff.1 (hcou.trans (range_eq_empty _))
    show (C.graph.disjointSum B.verticalGraph).couponsAlong id = _
    rw [EmbeddedRibbonGraph.couponsAlong_disjointSum]
    exact (Set.union_empty_iff.2 ⟨range_eq_empty _, range_eq_empty _⟩).trans (range_eq_empty _).symm
  · show (C.graph.disjointSum B.verticalGraph).strandsAlong (collarModel 2) id univ = _
    rw [EmbeddedRibbonGraph.strandsAlong_disjointSum]
    refine Eq.trans ?_ (hκ.strandsAlong_inl B V (g := θ') (hθ'.mdifferentiable (by simp))).symm
    exact congrArg (· ∪ _) (EmbeddedRibbonGraph.strandsAlong_comp_congr
      (h := id) (g := (Sum.inl : C.Carrier → C.Carrier ⊕ B.Tube))
      (fun e t _ _ ↦ ⟨mdifferentiableAt_id, mdifferentiableAt_inl _⟩)
      (fun e t _ _ ↦ ⟨(hθ _).mdifferentiableAt (by simp), mdifferentiableAt_inl _⟩) hstr)
  · intro p q γ hp hq hγ
    obtain ⟨⟨x, t₀⟩ | ⟨y, t₀⟩, hpe⟩ : ∃ z : S.Tube ⊕ B.Tube, Sum.map θ id z = p.1 := by
      rcases hz : p.1 with m | m
      exacts [⟨Sum.inl (h.symm m), congrArg Sum.inl (h.apply_symm_apply m)⟩, ⟨Sum.inr m, rfl⟩]
    · -- the path runs in the first part
      have hin : ∀ t, ∃ m : C.Carrier, Sum.inl m = (γ t).1 := fun t ↦
        (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_isClopen
          ⟨isClosed_range_inl, isOpen_range_inl⟩
          ⟨_, ⟨0, rfl⟩, ⟨_, hpe.trans (congrArg Subtype.val γ.source).symm⟩⟩ ⟨t, rfl⟩
      choose m hm using hin
      have hmi : ∀ t, m t ∉ C.graph.image := fun t ht ↦ (γ t).2 (by
        rw [← hm t]
        exact (C.graph.image_disjointSum B.verticalGraph).superset (Or.inl ⟨_, ht, rfl⟩))
      have hmc : Continuous m := IsEmbedding.inl.continuous_iff.2
        (by rw [show Sum.inl ∘ m = fun t ↦ (γ t).1 from funext hm]; fun_prop)
      let δ : Path (⟨m 0, hmi 0⟩ : C.Complement) ⟨m 1, hmi 1⟩ :=
        ⟨⟨fun t ↦ ⟨m t, hmi t⟩, hmc.subtype_mk _⟩, rfl, rfl⟩
      obtain rfl : p = C.complementInl B.identityCylinder ⟨m 0, hmi 0⟩ :=
        γ.source.symm.trans (Subtype.ext (hm 0).symm)
      obtain rfl : q = C.complementInl B.identityCylinder ⟨m 1, hmi 1⟩ :=
        γ.target.symm.trans (Subtype.ext (hm 1).symm)
      have hδ : δ.map (C.complementInl B.identityCylinder).continuous = γ :=
        Path.ext (funext fun t ↦ Subtype.ext (hm t))
      rw [← hδ]
      refine (pathValue_complementInl C B.identityCylinder δ
        ((C.inl_mem_sumBase B.identityCylinder).1 hp)
        ((C.inl_mem_sumBase B.identityCylinder).1 hq)).trans ?_
      refine hpath _ _ δ _ _ fun t ↦ ?_
      obtain ⟨k, u, hk⟩ := hγ t
      obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
      rw [← hm] at hk
      change Sum.inl (m t) = θ' (S.sumBasePoint B _, u) at hk
      rw [sumBasePoint, comp_apply, Equiv.symm_apply_apply] at hk
      rcases k with k | k
      exacts [⟨k, u, Sum.inl_injective hk⟩, absurd hk Sum.inl_ne_inr]
    · -- the path runs in the cylinder over one base point
      have hin : ∀ t, ∃ m : B.Tube, Sum.inr m = (γ t).1 := fun t ↦
        (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_isClopen
          ⟨isClosed_range_inr, isOpen_range_inr⟩
          ⟨_, ⟨0, rfl⟩, ⟨_, hpe.trans (congrArg Subtype.val γ.source).symm⟩⟩ ⟨t, rfl⟩
      choose m hm using hin
      have hmi : ∀ t, m t ∉ B.verticalGraph.image := fun t ht ↦ (γ t).2 (by
        rw [← hm t]
        exact (C.graph.image_disjointSum B.verticalGraph).superset (Or.inr ⟨_, ht, rfl⟩))
      have hmc : Continuous m := IsEmbedding.inr.continuous_iff.2
        (by rw [show Sum.inr ∘ m = fun t ↦ (γ t).1 from funext hm]; fun_prop)
      let δ : Path (⟨m 0, hmi 0⟩ : B.identityCylinder.Complement) ⟨m 1, hmi 1⟩ :=
        ⟨⟨fun t ↦ ⟨m t, hmi t⟩, hmc.subtype_mk _⟩, rfl, rfl⟩
      obtain rfl : p = C.complementInr B.identityCylinder ⟨m 0, hmi 0⟩ :=
        γ.source.symm.trans (Subtype.ext (hm 0).symm)
      obtain rfl : q = C.complementInr B.identityCylinder ⟨m 1, hmi 1⟩ :=
        γ.target.symm.trans (Subtype.ext (hm 1).symm)
      have hδ : δ.map (C.complementInr B.identityCylinder).continuous = γ :=
        Path.ext (funext fun t ↦ Subtype.ext (hm t))
      rw [← hδ]
      refine (pathValue_complementInr C B.identityCylinder δ
        ((C.inr_mem_sumBase B.identityCylinder).1 hp)
        ((C.inr_mem_sumBase B.identityCylinder).1 hq)).trans ?_
      refine (RelativeCohomologyOne.pathValue_map _ B.mapsTo_tubeProjection δ _ _ _).trans ?_
      have hk : ∀ t, ∃ k, (m t).1 = B.basePoint k := fun t ↦ by
        obtain ⟨k, u, hk⟩ := hγ t
        obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
        rw [← hm] at hk
        change Sum.inr (m t) = θ' (S.sumBasePoint B _, u) at hk
        rw [sumBasePoint, comp_apply, Equiv.symm_apply_apply] at hk
        rcases k with k | k
        exacts [absurd hk Sum.inr_ne_inl, ⟨k, congrArg Prod.fst (Sum.inr_injective hk)⟩]
      have hconst : ∀ t, (m t).1 = (m 0).1 := fun t ↦ by
        obtain ⟨a, ha⟩ := hk t
        obtain ⟨b, hb⟩ := hk 0
        rw [ha, hb]
        refine congrArg B.basePoint (B.bijective_component.1 ?_)
        show ConnectedComponents.mk (B.basePoint a) = ConnectedComponents.mk (B.basePoint b)
        rw [← ha, ← hb, ConnectedComponents.coe_eq_coe']
        exact (isPreconnected_range (continuous_fst.comp hmc)).subset_connectedComponent
          ⟨0, rfl⟩ ⟨t, rfl⟩
      have key : ∀ {a b : B.Punctured} (η : Path a b) (ha : a ∈ B.baseSet) (hb : b ∈ B.baseSet),
          (∀ t, η t = a) → RelativeCohomologyOne.pathValue η ha hb B.omega = 0 := by
        intro a b η ha hb hη
        obtain rfl : b = a := η.target.symm.trans (hη 1)
        rw [show η = Path.refl b from Path.ext (funext hη)]
        exact RelativeCohomologyOne.pathValue_const _
      exact key _ _ _ fun t ↦ Subtype.ext (hconst t)

end DecoratedCobordism

end Canon

end
