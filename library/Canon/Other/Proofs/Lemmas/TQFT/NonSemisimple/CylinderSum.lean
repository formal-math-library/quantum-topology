import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Identity cylinders of disjoint unions

The product of a disjoint union with the interval is the disjoint union of the products, so the
identity cylinder of a disjoint union of decorated surfaces is the disjoint union of theirs.

## Main results

* `Canon.DecoratedSurface.strandsAlong_tubeSplit`;
* `Canon.DecoratedSurface.isDisjointUnion_identityCylinder`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S T : DecoratedSurface r)

/-- The tube of a disjoint union as the union of the tubes. -/
def tubeSplit :
    (S.disjointUnion T).Tube ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (S.Tube ⊕ T.Tube) :=
  (Manifold.isLocalDiffeomorph_sumProdMap
      (Diffeomorph.refl (collarModel 2) S.Tube ∞).isLocalDiffeomorph
      (Diffeomorph.refl (collarModel 2) T.Tube ∞).isLocalDiffeomorph).diffeomorphOfBijective
    ⟨fun ⟨x, s⟩ ⟨y, t⟩ h ↦ by
        rcases x with x | x <;> rcases y with y | y <;>
          simp [Manifold.sumProdMap] at h ⊢ <;> exact h,
      by
        rintro (⟨x, t⟩ | ⟨x, t⟩)
        exacts [⟨(Sum.inl x, t), rfl⟩, ⟨(Sum.inr x, t), rfl⟩]⟩

/-- The tube of the first part inside that of the union. -/
def tubeInl (p : S.Tube) : (S.disjointUnion T).Tube := (Sum.inl p.1, p.2)

/-- The tube of the second part inside that of the union. -/
def tubeInr (p : T.Tube) : (S.disjointUnion T).Tube := (Sum.inr p.1, p.2)

lemma differential_tubeInl (p : S.Tube)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (collarModel 2) (S.tubeInl T) p v = v := by
  have h :=
    ((mdifferentiableAt_inl (I := 𝓡 2) (M' := T.surface.carrier) p.1).hasMFDerivAt.prodMap
      (hasMFDerivAt_id (I := 𝓡∂ 1) p.2)).mfderiv
  refine (DFunLike.congr_fun h v).trans ?_
  refine Prod.ext ?_ (DFunLike.congr_fun (mfderiv_id (I := 𝓡∂ 1) (x := p.2)) v.2)
  exact DFunLike.congr_fun (differential_inl p.1) v.1

lemma differential_tubeInr (p : T.Tube)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (collarModel 2) (S.tubeInr T) p v = v := by
  have h :=
    ((mdifferentiableAt_inr (I := 𝓡 2) (M := S.surface.carrier) p.1).hasMFDerivAt.prodMap
      (hasMFDerivAt_id (I := 𝓡∂ 1) p.2)).mfderiv
  refine (DFunLike.congr_fun h v).trans ?_
  refine Prod.ext ?_ (DFunLike.congr_fun (mfderiv_id (I := 𝓡∂ 1) (x := p.2)) v.2)
  exact DFunLike.congr_fun (differential_inr p.1) v.1

lemma differential_tubeSplit_inl (p : S.Tube)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (collarModel 2) (S.tubeSplit T) (S.tubeInl T p) v = v := by
  have hJ : MDifferentiableAt (collarModel 2) (collarModel 2) (S.tubeInl T) p :=
    (mdifferentiableAt_inl p.1).prodMap mdifferentiableAt_id
  have h := mfderiv_comp p ((S.tubeSplit T).mdifferentiable (by simp) _) hJ
  rw [show S.tubeSplit T ∘ S.tubeInl T = Sum.inl from rfl] at h
  have e := (DFunLike.congr_fun h v).symm.trans (DFunLike.congr_fun (differential_inl p) v)
  exact (congrArg _ (S.differential_tubeInl T p v).symm).trans e

lemma differential_tubeSplit_inr (p : T.Tube)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (collarModel 2) (S.tubeSplit T) (S.tubeInr T p) v = v := by
  have hJ : MDifferentiableAt (collarModel 2) (collarModel 2) (S.tubeInr T) p :=
    (mdifferentiableAt_inr p.1).prodMap mdifferentiableAt_id
  have h := mfderiv_comp p ((S.tubeSplit T).mdifferentiable (by simp) _) hJ
  rw [show S.tubeSplit T ∘ S.tubeInr T = Sum.inr from rfl] at h
  have e := (DFunLike.congr_fun h v).symm.trans (DFunLike.congr_fun (differential_inr p) v)
  exact (congrArg _ (S.differential_tubeInr T p v).symm).trans e

lemma strandBand_inl (a : Fin S.numPoints) (t : ℝ) :
    ((S.disjointUnion T).strandBand (finSumFinEquiv (Sum.inl a)) t).proj =
        S.tubeInl T (S.strandBand a t).proj ∧
      ((S.disjointUnion T).strandBand (finSumFinEquiv (Sum.inl a)) t).2 = (S.strandBand a t).2 := by
  have hp : (S.disjointUnion T).point (finSumFinEquiv (Sum.inl a)) =
      ⟨Sum.inl (S.point a).proj, (S.point a).2⟩ := by
    show S.sumPoint T _ = _
    rw [sumPoint, Equiv.symm_apply_apply]
    rfl
  have hs : (S.disjointUnion T).sign (finSumFinEquiv (Sum.inl a)) = S.sign a := by
    show Sum.elim S.sign T.sign _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  exact ⟨Prod.ext (congrArg Bundle.TotalSpace.proj hp) (congrArg (segmentHeight · t) hs),
    Prod.ext (congrArg₂ (fun (s : Bool) (v : EuclideanSpace ℝ (Fin 2)) ↦
      (if s then (1 : ℝ) else -1) • v) hs (congrArg Bundle.TotalSpace.snd hp)) rfl⟩

lemma strandBand_inr (b : Fin T.numPoints) (t : ℝ) :
    ((S.disjointUnion T).strandBand (finSumFinEquiv (Sum.inr b)) t).proj =
        S.tubeInr T (T.strandBand b t).proj ∧
      ((S.disjointUnion T).strandBand (finSumFinEquiv (Sum.inr b)) t).2 = (T.strandBand b t).2 := by
  have hp : (S.disjointUnion T).point (finSumFinEquiv (Sum.inr b)) =
      ⟨Sum.inr (T.point b).proj, (T.point b).2⟩ := by
    show S.sumPoint T _ = _
    rw [sumPoint, Equiv.symm_apply_apply]
    rfl
  have hs : (S.disjointUnion T).sign (finSumFinEquiv (Sum.inr b)) = T.sign b := by
    show Sum.elim S.sign T.sign _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  exact ⟨Prod.ext (congrArg Bundle.TotalSpace.proj hp) (congrArg (segmentHeight · t) hs),
    Prod.ext (congrArg₂ (fun (s : Bool) (v : EuclideanSpace ℝ (Fin 2)) ↦
      (if s then (1 : ℝ) else -1) • v) hs (congrArg Bundle.TotalSpace.snd hp)) rfl⟩

open EmbeddedRibbonGraph in
/-- Strands that agree with their bands and colours along a map whose differential is that of
the model give the same data. -/
lemma strandData_eq {X X' : DecoratedSurface r} {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    (J : X'.Tube → X.Tube) (g : X.Tube → W) (k : X'.Tube → W)
    (hJ : MDifferentiable (collarModel 2) (collarModel 2) J)
    (hdJ : ∀ p v, (differential (collarModel 2) (collarModel 2) J p v : _ × _) = v)
    (hgd : ∀ p v, (differential (collarModel 2) (collarModel 2) g (J p) v : _ × _) = v)
    (hkd : ∀ p v, (differential (collarModel 2) (collarModel 2) k p v : _ × _) = v)
    (hgk : ∀ p, g (J p) = k p) {i : Fin X.numPoints} {a : Fin X'.numPoints}
    (hband : ∀ t, (X.strandBand i t).proj = J (X'.strandBand a t).proj ∧
      (X.strandBand i t).2 = (X'.strandBand a t).2)
    (hcol : X.colour i = X'.colour a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((X.verticalGraph.strandColour (Sum.inr i),
      (⟨g (X.verticalGraph.curve (Sum.inr i) t),
        differential (collarModel 2) (collarModel 2) g (X.verticalGraph.curve (Sum.inr i) t)
          (X.verticalGraph.band (Sum.inr i) t).2⟩ : TangentBundle (collarModel 2) W),
      ((fun c : ℝ ↦ c • differential (collarModel 2) (collarModel 2) g
        (X.verticalGraph.curve (Sum.inr i) t) (X.verticalGraph.velocity (Sum.inr i) t)) '' Ioi 0 :
          Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) :
        UnrolledWeightModule r × _ × _) =
      (X'.verticalGraph.strandColour (Sum.inr a),
        (⟨k (X'.verticalGraph.curve (Sum.inr a) t),
          differential (collarModel 2) (collarModel 2) k (X'.verticalGraph.curve (Sum.inr a) t)
            (X'.verticalGraph.band (Sum.inr a) t).2⟩ : TangentBundle (collarModel 2) W),
        (fun c : ℝ ↦ c • differential (collarModel 2) (collarModel 2) k
          (X'.verticalGraph.curve (Sum.inr a) t) (X'.verticalGraph.velocity (Sum.inr a) t)) ''
            Ioi 0) := by
  have hc : X.verticalGraph.curve (Sum.inr i) = J ∘ X'.verticalGraph.curve (Sum.inr a) :=
    funext fun u ↦ (hband u).1
  have hv : (X.verticalGraph.velocity (Sum.inr i) t :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        X'.verticalGraph.velocity (Sum.inr a) t := by
    unfold velocity
    rw [hc]
    refine (DFunLike.congr_fun (mfderiv_comp_mfderivWithin t (hJ _)
      (((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
        (TangentSpace (collarModel 2))).comp_contMDiffOn
          (X'.contMDiffOn_strandBand a) t ht).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt) (1 : ℝ)).trans (hdJ _ _)
  have e2 : ((X.verticalGraph.band (Sum.inr i) t).2 :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        (X'.verticalGraph.band (Sum.inr a) t).2 := (hband t).2
  rw [congrFun hc t]
  refine Prod.ext hcol (Prod.ext (Bundle.TotalSpace.ext (hgk _) (heq_of_eq
    (((hgd _ _).trans e2).trans (hkd _ _).symm))) (image_congr fun c _ ↦ congrArg (c • ·)
      (((hgd _ _).trans hv).trans (hkd _ _).symm)))

/-- The vertical arcs of a disjoint union, split, are those of the two parts. -/
theorem strandsAlong_tubeSplit :
    (S.disjointUnion T).verticalGraph.strandsAlong (collarModel 2) (S.tubeSplit T) univ =
      S.verticalGraph.strandsAlong (collarModel 2) (Sum.inl : S.Tube → S.Tube ⊕ T.Tube) univ ∪
        T.verticalGraph.strandsAlong (collarModel 2) (Sum.inr : T.Tube → S.Tube ⊕ T.Tube) univ := by
  have hl : MDifferentiable (collarModel 2) (collarModel 2) (S.tubeInl T) := fun p ↦
    (mdifferentiableAt_inl p.1).prodMap mdifferentiableAt_id
  have hr : MDifferentiable (collarModel 2) (collarModel 2) (S.tubeInr T) := fun p ↦
    (mdifferentiableAt_inr p.1).prodMap mdifferentiableAt_id
  have el : ∀ a t, t ∈ Icc (0 : ℝ) 1 → _ := fun a t ↦
    strandData_eq (X := S.disjointUnion T) (X' := S) (S.tubeInl T) (S.tubeSplit T)
      (Sum.inl : S.Tube → S.Tube ⊕ T.Tube) hl (S.differential_tubeInl T)
      (S.differential_tubeSplit_inl T) (fun p v ↦ DFunLike.congr_fun (differential_inl p) v)
      (fun _ ↦ rfl) (i := finSumFinEquiv (Sum.inl a)) (a := a) (S.strandBand_inl T a)
      (by simp [disjointUnion]) (t := t)
  have er : ∀ b t, t ∈ Icc (0 : ℝ) 1 → _ := fun b t ↦
    strandData_eq (X := S.disjointUnion T) (X' := T) (S.tubeInr T) (S.tubeSplit T)
      (Sum.inr : T.Tube → S.Tube ⊕ T.Tube) hr (S.differential_tubeInr T)
      (S.differential_tubeSplit_inr T) (fun p v ↦ DFunLike.congr_fun (differential_inr p) v)
      (fun _ ↦ rfl) (i := finSumFinEquiv (Sum.inr b)) (a := b) (S.strandBand_inr T b)
      (by simp [disjointUnion]) (t := t)
  ext q
  constructor
  · rintro ⟨e | i, t, ht, -, rfl⟩
    · exact Fin.elim0 e
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with a | b
    · exact Or.inl ⟨Sum.inr a, t, ht, mem_univ _, el a t ht⟩
    · exact Or.inr ⟨Sum.inr b, t, ht, mem_univ _, er b t ht⟩
  · rintro (⟨e | a, t, ht, -, rfl⟩ | ⟨e | b, t, ht, -, rfl⟩)
    · exact Fin.elim0 e
    · exact ⟨Sum.inr (finSumFinEquiv (Sum.inl a)), t, ht, mem_univ _, (el a t ht).symm⟩
    · exact Fin.elim0 e
    · exact ⟨Sum.inr (finSumFinEquiv (Sum.inr b)), t, ht, mem_univ _, (er b t ht).symm⟩

/-- The identity cylinder of a disjoint union is the disjoint union of the identity cylinders. -/
theorem isDisjointUnion_identityCylinder :
    DecoratedCobordism.IsDisjointUnion S.identityCylinder T.identityCylinder
      (S.disjointUnion T).identityCylinder := by
  refine ⟨rfl, S.tubeSplit T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOrientationPreserving_sumProdMap (isOrientationPreserving_id _)
      (isOrientationPreserving_id _)
      (Diffeomorph.refl (collarModel 2) S.Tube ∞).isLocalDiffeomorph
      (Diffeomorph.refl (collarModel 2) T.Tube ∞).isLocalDiffeomorph
  · rintro (x | x) <;> rfl
  · rintro (x | x) <;> rfl
  · ext q
    constructor
    · rintro ⟨⟨x | x, t⟩, hp, rfl⟩
      · exact Or.inl ⟨(x, t), S.mem_image_verticalGraph.2
          ((S.mem_range_sumPoint T (x := Sum.inl x)).1
            ((S.disjointUnion T).mem_image_verticalGraph.1 hp)), rfl⟩
      · exact Or.inr ⟨(x, t), T.mem_image_verticalGraph.2
          ((S.mem_range_sumPoint T (x := Sum.inr x)).1
            ((S.disjointUnion T).mem_image_verticalGraph.1 hp)), rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨S.tubeInl T p, (S.disjointUnion T).mem_image_verticalGraph.2
          ((S.mem_range_sumPoint T (x := Sum.inl p.1)).2 (S.mem_image_verticalGraph.1 hp)), rfl⟩
      · exact ⟨S.tubeInr T p, (S.disjointUnion T).mem_image_verticalGraph.2
          ((S.mem_range_sumPoint T (x := Sum.inr p.1)).2 (T.mem_image_verticalGraph.1 hp)), rfl⟩
  · simp [EmbeddedRibbonGraph.couponsAlong]; rfl
  · exact S.strandsAlong_tubeSplit T
  · refine ⟨⟨fun p : ↥S.verticalGraph.imageᶜ ↦ ⟨S.tubeInl T p.1, fun h ↦ p.2
      (S.mem_image_verticalGraph.2
      ((S.mem_range_sumPoint T (x := Sum.inl p.1.1)).1
        ((S.disjointUnion T).mem_image_verticalGraph.1 h)))⟩,
      ((continuous_inl.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩, ?_, fun _ ↦ rfl, ?_⟩
    · rintro p (⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩) <;>
        [refine Or.inl ⟨Sum.inl (S.basePoint i), ?_, ?_⟩;
          refine Or.inr ⟨Sum.inl (S.basePoint i), ?_, ?_⟩] <;>
        first
          | exact ⟨finSumFinEquiv (Sum.inl i),
              congrArg (Sum.map S.basePoint T.basePoint) (finSumFinEquiv.symm_apply_apply _)⟩
          | exact congrArg (S.tubeInl T) e
    · let ι : C(S.Punctured, (S.disjointUnion T).Punctured) :=
        ⟨fun x ↦ ⟨Sum.inl x.1, fun h ↦ x.2 ((S.mem_range_sumPoint T (x := Sum.inl x.1)).1 h)⟩,
          (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
      have hι : MapsTo ι S.baseSet (S.disjointUnion T).baseSet := fun x ⟨i, hi⟩ ↦
        ⟨finSumFinEquiv (Sum.inl i), (congrArg (Sum.map S.basePoint T.basePoint)
          (finSumFinEquiv.symm_apply_apply _)).trans (congrArg Sum.inl hi)⟩
      have key : RelativeCohomologyOne.map ι hι (S.disjointUnion T).omega = S.omega :=
        (RelativeCohomologyOne.map_map _ _ _ _ _).trans
          (RelativeCohomologyOne.map_inl_sum S.omega T.omega)
      refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans (Eq.trans ?_ (congrArg
        (RelativeCohomologyOne.map S.tubeProjection S.mapsTo_tubeProjection) key))
      exact (RelativeCohomologyOne.map_map S.tubeProjection S.mapsTo_tubeProjection ι hι _).symm
  · refine ⟨⟨fun p : ↥T.verticalGraph.imageᶜ ↦ ⟨S.tubeInr T p.1, fun h ↦ p.2
      (T.mem_image_verticalGraph.2
      ((S.mem_range_sumPoint T (x := Sum.inr p.1.1)).1
        ((S.disjointUnion T).mem_image_verticalGraph.1 h)))⟩,
      ((continuous_inr.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩, ?_, fun _ ↦ rfl, ?_⟩
    · rintro p (⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩) <;>
        [refine Or.inl ⟨Sum.inr (T.basePoint i), ?_, ?_⟩;
          refine Or.inr ⟨Sum.inr (T.basePoint i), ?_, ?_⟩] <;>
        first
          | exact ⟨finSumFinEquiv (Sum.inr i),
              congrArg (Sum.map S.basePoint T.basePoint) (finSumFinEquiv.symm_apply_apply _)⟩
          | exact congrArg (S.tubeInr T) e
    · let ι : C(T.Punctured, (S.disjointUnion T).Punctured) :=
        ⟨fun x ↦ ⟨Sum.inr x.1, fun h ↦ x.2 ((S.mem_range_sumPoint T (x := Sum.inr x.1)).1 h)⟩,
          (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩
      have hι : MapsTo ι T.baseSet (S.disjointUnion T).baseSet := fun x ⟨i, hi⟩ ↦
        ⟨finSumFinEquiv (Sum.inr i), (congrArg (Sum.map S.basePoint T.basePoint)
          (finSumFinEquiv.symm_apply_apply _)).trans (congrArg Sum.inr hi)⟩
      have key : RelativeCohomologyOne.map ι hι (S.disjointUnion T).omega = T.omega :=
        (RelativeCohomologyOne.map_map _ _ _ _ _).trans
          (RelativeCohomologyOne.map_inr_sum S.omega T.omega)
      refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans (Eq.trans ?_ (congrArg
        (RelativeCohomologyOne.map T.tubeProjection T.mapsTo_tubeProjection) key))
      exact (RelativeCohomologyOne.map_map T.tubeProjection T.mapsTo_tubeProjection ι hι _).symm

end Canon.DecoratedSurface

end
