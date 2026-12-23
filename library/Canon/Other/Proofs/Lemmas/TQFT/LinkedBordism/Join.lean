import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Assoc
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Sum
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction

/-!
# Bordisms from the empty surface side by side

Cylinders compose and add as diffeomorphisms do, so `join` commutes with gluing disjoint unions
behind and with the cylinders that exchange, reassociate and drop an empty surface.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.LinkedBordism

variable {S T U S' T' S'' : ExtendedSurface}

/-- A diffeomorphism out of an empty surface keeps the Lagrangians. -/
theorem preservesLagrangian_of_isEmpty (hS : IsEmpty S.surface.carrier)
    (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) :
    ExtendedSurface.PreservesLagrangian φ := fun v => by
  have : IsEmpty T.surface.carrier := φ.toEquiv.symm.isEmpty
  rw [Subsingleton.elim v 0, map_zero]
  exact iff_of_true (zero_mem _) (zero_mem _)

/-- Pointwise equal diffeomorphisms have equivalent cylinders. -/
theorem cylinder_congr {φ φ' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ}
    {hφ' : IsOrientationPreserving S.surface.orientation T.surface.orientation φ'}
    (h : ∀ x, φ x = φ' x) : (cylinder φ hφ).IsEquivalent (cylinder φ' hφ') := by
  obtain rfl : φ = φ' := Diffeomorph.ext h
  exact IsEquivalent.refl _

/-- The composite of two cylinders is the cylinder of the composite, where the second keeps the
Lagrangians. -/
theorem cylinder_comp_cylinder (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ)
    (ψ : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier)
    (hψ : IsOrientationPreserving T.surface.orientation U.surface.orientation ψ)
    (h : ExtendedSurface.PreservesLagrangian ψ) :
    ((cylinder φ hφ).comp (cylinder ψ hψ)).IsEquivalent
      (cylinder (φ.trans ψ) (hφ.trans_diffeomorph hψ)) :=
  ((cylinder φ hφ).comp_cylinder ψ hψ h).trans
    (isEquivalent_of_support_eq rfl (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
      (fun _ => .rfl) (fun _ => .rfl)
      ((congrArg (image _) (support_cylinder φ hφ)).trans
        ((image_empty _).trans (support_cylinder _ _).symm)))

/-- The disjoint union of two cylinders is the cylinder of the disjoint union. -/
theorem cylinder_sum_cylinder (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ)
    (ψ : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hψ : IsOrientationPreserving S'.surface.orientation T'.surface.orientation ψ)
    (h : IsOrientationPreserving (S.disjointUnion S').surface.orientation
      (T.disjointUnion T').surface.orientation (φ.sumCongr ψ)) :
    (cylinder (S := S.disjointUnion S') (T := T.disjointUnion T') (φ.sumCongr ψ) h).IsEquivalent
      ((cylinder φ hφ).sum (cylinder ψ hψ)) := by
  obtain ⟨Φ, hΦ, hin, hout⟩ := Bordism.cylinder_sum φ hφ ψ hψ h
  refine isEquivalent_of_support_eq (add_zero _).symm Φ hΦ hin hout ?_
  refine (congrArg (image _) (support_cylinder _ h)).trans ((image_empty _).trans ?_)
  refine Eq.trans ?_ (support_sum _ _).symm
  rw [support_cylinder, support_cylinder, image_empty, image_empty, union_empty]
  rfl

/-- Cylinders out of an empty surface with one target are equivalent. -/
theorem isEquivalent_cylinder_of_isEmpty (hS : IsEmpty S.surface.carrier)
    {φ φ' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ}
    {hφ' : IsOrientationPreserving S.surface.orientation T.surface.orientation φ'} :
    (cylinder φ hφ).IsEquivalent (cylinder φ' hφ') :=
  cylinder_congr fun x => isEmptyElim x

/-- `join` respects equivalence. -/
theorem IsEquivalent.join {x x' : LinkedBordism ExtendedSurface.empty S}
    {y y' : LinkedBordism ExtendedSurface.empty S'} (h : x.IsEquivalent x')
    (h' : y.IsEquivalent y') : (x.join y).IsEquivalent (x'.join y') :=
  (IsEquivalent.refl _).comp (h.sum h')

/-- Gluing a disjoint union behind a join glues the two parts. -/
theorem join_comp_sum (x : LinkedBordism ExtendedSurface.empty S)
    (y : LinkedBordism ExtendedSurface.empty S') (M : LinkedBordism S T)
    (N : LinkedBordism S' T') :
    ((x.join y).comp (M.sum N)).IsEquivalent ((x.comp M).join (y.comp N)) :=
  (comp_assoc _ _ _).trans ((IsEquivalent.refl _).comp (sum_comp_sum x M y N).symm)

/-- Exchanging the parts of a join. -/
theorem join_comp_sumComm (x : LinkedBordism ExtendedSurface.empty S)
    (y : LinkedBordism ExtendedSurface.empty S') :
    ((x.join y).comp (cylinder (S := S.disjointUnion S') (T := S'.disjointUnion S)
      (Diffeomorph.sumComm (𝓡 2) S.surface.carrier ∞ S'.surface.carrier)
      (isOrientationPreserving_sumComm _ _ (n := ∞)))).IsEquivalent (y.join x) :=
  (comp_assoc _ _ _).trans (((IsEquivalent.refl _).comp (sum_comp_cylinder_sumComm x y)).trans
    ((comp_assoc _ _ _).symm.trans
      (((cylinder_comp_cylinder _ _ _ _ (ExtendedSurface.preservesLagrangian_sumComm _ _)).trans
        (isEquivalent_cylinder_of_isEmpty (by infer_instance))).comp (IsEquivalent.refl _))))

/-- Dropping the empty part of a join. -/
theorem join_comp_sumEmpty (x : LinkedBordism ExtendedSurface.empty S) :
    ((x.join (cylinder (S := ExtendedSurface.empty) (T := ExtendedSurface.empty)
        (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
        (isOrientationPreserving_id _))).comp
      (cylinder (S := S.disjointUnion ExtendedSurface.empty) (T := S)
        (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
          (M' := ExtendedSurface.empty.surface.carrier) ∞)
        (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)))).IsEquivalent x :=
  (comp_assoc _ _ _).trans (((IsEquivalent.refl _).comp (sum_comp_cylinder_sumEmpty x)).trans
    ((comp_assoc _ _ _).symm.trans
      ((((cylinder_comp_cylinder _ _ _ _ (ExtendedSurface.preservesLagrangian_sumEmpty _)).trans
        (isEquivalent_cylinder_of_isEmpty (by infer_instance) (φ' := Diffeomorph.refl (𝓡 2) _ ∞)
          (hφ' := isOrientationPreserving_id _))).comp
        (IsEquivalent.refl x)).trans x.cylinder_refl_comp)))

/-- Reassociating a join. -/
theorem join_comp_sumAssoc (x : LinkedBordism ExtendedSurface.empty S)
    (y : LinkedBordism ExtendedSurface.empty S') (z : LinkedBordism ExtendedSurface.empty S'') :
    (((x.join y).join z).comp
      (cylinder (S := (S.disjointUnion S').disjointUnion S'')
        (T := S.disjointUnion (S'.disjointUnion S''))
        (Diffeomorph.sumAssoc (𝓡 2) S.surface.carrier ∞ S'.surface.carrier S''.surface.carrier)
        (isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp)))).IsEquivalent
      (x.join (y.join z)) := by
  let D := cylinder (S := ExtendedSurface.empty)
    (T := ExtendedSurface.empty.disjointUnion ExtendedSurface.empty) emptyDouble
    fun z => isEmptyElim z
  let I := cylinder (S := ExtendedSurface.empty) (T := ExtendedSurface.empty)
    (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞) (isOrientationPreserving_id _)
  -- both sides are a cylinder out of the empty surface followed by a threefold disjoint union
  have left : ((x.join y).join z).IsEquivalent
      ((D.comp (D.sum I)).comp ((x.sum y).sum z)) :=
    ((IsEquivalent.refl D).comp
        (((IsEquivalent.refl (x.join y)).sum z.cylinder_refl_comp.symm).trans
      (sum_comp_sum D (x.sum y) I z))).trans (comp_assoc _ _ _).symm
  have right : (x.join (y.join z)).IsEquivalent
      ((D.comp (I.sum D)).comp (x.sum (y.sum z))) :=
    ((IsEquivalent.refl D).comp
        ((x.cylinder_refl_comp.symm.sum (IsEquivalent.refl (y.join z))).trans
      (sum_comp_sum I x D (y.sum z)))).trans (comp_assoc _ _ _).symm
  let A := cylinder (S := (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).disjointUnion
      ExtendedSurface.empty)
    (T := ExtendedSurface.empty.disjointUnion
      (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty))
    (Diffeomorph.sumAssoc (𝓡 2) ExtendedSurface.empty.surface.carrier ∞
      ExtendedSurface.empty.surface.carrier ExtendedSurface.empty.surface.carrier)
    (isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp))
  have units : ((D.comp (D.sum I)).comp A).IsEquivalent (D.comp (I.sum D)) := by
    have e₁ := (IsEquivalent.refl D).comp (cylinder_sum_cylinder emptyDouble
      (fun z => isEmptyElim z) (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
      (isOrientationPreserving_id _) (fun z => isEmptyElim z)).symm
    have e₂ := (IsEquivalent.refl D).comp (cylinder_sum_cylinder
      (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
      (isOrientationPreserving_id _) emptyDouble (fun z => isEmptyElim z)
      (fun z => isEmptyElim z)).symm
    refine ((e₁.trans (cylinder_comp_cylinder _ _ _ _
        (preservesLagrangian_of_isEmpty (by infer_instance) _))).comp
      (IsEquivalent.refl A)).trans ?_
    refine (cylinder_comp_cylinder _ _ _ _
        (preservesLagrangian_of_isEmpty (by infer_instance) _)).trans ?_
    exact ((isEquivalent_cylinder_of_isEmpty (by infer_instance)).trans
      (cylinder_comp_cylinder _ _ _ _
          (preservesLagrangian_of_isEmpty (by infer_instance) _)).symm).trans e₂.symm
  exact (left.comp (IsEquivalent.refl _)).trans ((comp_assoc _ _ _).trans
    (((IsEquivalent.refl _).comp (sum_comp_cylinder_sumAssoc x y z)).trans
      ((comp_assoc _ _ _).symm.trans ((units.comp (IsEquivalent.refl _)).trans right.symm))))

/-- A fixed second part of a join is glued on behind the first. -/
theorem exists_join_eq_comp (y : LinkedBordism ExtendedSurface.empty S') :
    ∃ J : LinkedBordism S (S.disjointUnion S'), ∀ x : LinkedBordism ExtendedSurface.empty S,
      (x.join y).IsEquivalent (x.comp J) := by
  let I := cylinder (S := ExtendedSurface.empty) (T := ExtendedSurface.empty)
    (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞) (isOrientationPreserving_id _)
  let E : (S.disjointUnion ExtendedSurface.empty).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      S.surface.carrier := Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
        (M' := ExtendedSurface.empty.surface.carrier) ∞
  have hE : IsOrientationPreserving (S.disjointUnion ExtendedSurface.empty).surface.orientation
      S.surface.orientation E := isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)
  have hL : ExtendedSurface.PreservesLagrangian (S := S.disjointUnion ExtendedSurface.empty)
      (T := S) E := ExtendedSurface.preservesLagrangian_sumEmpty S
  let C := cylinder (S := S) (T := S.disjointUnion ExtendedSurface.empty) E.symm hE.symm_diffeomorph
  let Id := cylinder (S := S) (T := S) (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (isOrientationPreserving_id _)
  refine ⟨C.comp (Id.sum y), fun x => ?_⟩
  have hC : (x.join I).IsEquivalent (x.comp C) :=
    ((x.join I).comp_cylinder_refl.symm.trans ((IsEquivalent.refl _).comp
      (((cylinder_comp_cylinder E hE E.symm hE.symm_diffeomorph hL.symm).trans
        (cylinder_congr (φ' := Diffeomorph.refl (𝓡 2) _ ∞) (hφ' := isOrientationPreserving_id _)
          fun z => E.symm_apply_apply z)).symm))).trans
      ((comp_assoc _ _ _).symm.trans ((join_comp_sumEmpty x).comp (IsEquivalent.refl C)))
  exact ((x.comp_cylinder_refl.join y.cylinder_refl_comp).symm.trans
    (join_comp_sum x I Id y).symm).trans ((hC.comp (IsEquivalent.refl _)).trans (comp_assoc _ _ _))

/-- Out of two empty surfaces a cylinder does not see the order of a join. -/
theorem join_comp_cylinder_comm (x y : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty)
    (ψ : (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      T.surface.carrier)
    (hψ : IsOrientationPreserving
      (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.orientation
      T.surface.orientation ψ) :
    ((x.join y).comp (cylinder ψ hψ)).IsEquivalent ((y.join x).comp (cylinder ψ hψ)) :=
  (((IsEquivalent.refl (x.join y)).comp
    ((cylinder_comp_cylinder _ (isOrientationPreserving_sumComm _ _ (n := ∞)) ψ hψ
      (preservesLagrangian_of_isEmpty (by infer_instance) ψ)).trans
        (isEquivalent_cylinder_of_isEmpty (by infer_instance))).symm).trans
    (comp_assoc _ _ _).symm).trans ((join_comp_sumComm x y).comp (IsEquivalent.refl _))

/-- Closed bordisms glued along the empty surface lie side by side. -/
theorem comp_eq_join_comp (W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty)
    (ψ : (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ExtendedSurface.empty.surface.carrier)
    (hψ : IsOrientationPreserving
      (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.orientation
      ExtendedSurface.empty.surface.orientation ψ) :
    (W.comp V).IsEquivalent ((W.join V).comp (cylinder ψ hψ)) := by
  let I := cylinder (S := ExtendedSurface.empty) (T := ExtendedSurface.empty)
    (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞) (isOrientationPreserving_id _)
  let P : ExtendedSurface := ExtendedSurface.empty.disjointUnion ExtendedSurface.empty
  let s : P.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ ExtendedSurface.empty.surface.carrier :=
    Diffeomorph.sumEmpty (𝓡 2) ExtendedSurface.empty.surface.carrier
      (M' := ExtendedSurface.empty.surface.carrier) ∞
  have hs : IsOrientationPreserving P.surface.orientation
      ExtendedSurface.empty.surface.orientation s :=
    isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)
  refine IsEquivalent.trans ?_ (((IsEquivalent.refl (W.join V)).comp
    (isEquivalent_cylinder_of_isEmpty (S := P) (φ := s) (hφ := hs) (by infer_instance))))
  refine (((join_comp_sumEmpty W).symm.trans (join_comp_cylinder_comm W I s hs)).comp
    (IsEquivalent.refl V)).trans ?_
  refine ((comp_assoc _ _ _).trans
    ((IsEquivalent.refl _).comp (sum_comp_cylinder_sumEmpty V).symm)).trans ?_
  exact (comp_assoc _ _ _).symm.trans (((join_comp_sum I W V I).trans
    (V.cylinder_refl_comp.join W.comp_cylinder_refl)).comp (IsEquivalent.refl _) |>.trans
      (join_comp_cylinder_comm V W s hs))

end Canon.LinkedBordism

end
