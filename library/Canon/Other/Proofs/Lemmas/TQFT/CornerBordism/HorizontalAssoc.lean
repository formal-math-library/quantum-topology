import Canon.Other.Proofs.Lemmas.Manifold.Glue.Assoc
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.EquivalentVia
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Reparam

/-!
# Associativity of horizontal composition

The two ways of gluing three bordisms with corners side by side differ by the diffeomorphisms
that reassociate their bottoms and their tops.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

open Canon.Manifold

variable {d : ℕ} {X Y Z U : ClosedOrientedManifold d}

/-- The gluing data of the two orders of composing three bordisms. -/
theorem Bordism.assocData (W : Bordism X Y) (V : Bordism Y Z) (T : Bordism Z U) :
    CollarGluing.AssocData (W.gluing V) (V.gluing T) ((W.comp V).gluing T)
      (W.gluing (V.comp T)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, V.disjoint_collars⟩

/-- The diffeomorphism relative to the boundary between the two orders of composing three
bordisms: it is the identity on each of the three. As collars belong to the bordisms it involves
no choice; its class is `Bordism.associatorIso`. -/
def Bordism.Iso.assoc (W : Bordism X Y) (V : Bordism Y Z) (T : Bordism Z U) :
    Bordism.Iso ((W.comp V).comp T) (W.comp (V.comp T)) where
  toDiffeomorph := (W.assocData V T).diffeomorph
  isOrientationPreserving := (W.assocData V T).isOrientationPreserving_diffeomorph
    (a₁ := W.isOrientationPreserving_gluing₁ V) (a₂ := W.isOrientationReversing_gluing₂ V)
    (b₁ := V.isOrientationPreserving_gluing₁ T) (b₂ := V.isOrientationReversing_gluing₂ T)
    (d₁ := (W.comp V).isOrientationPreserving_gluing₁ T)
    (d₂ := (W.comp V).isOrientationReversing_gluing₂ T)
    (e₁ := W.isOrientationPreserving_gluing₁ (V.comp T))
    (e₂ := W.isOrientationReversing_gluing₂ (V.comp T))
  inCollar_eq _ := Eventually.of_forall fun _ ↦ rfl
  outCollar_eq _ := Eventually.of_forall fun _ ↦ rfl

namespace CornerBordism

variable {W W' : Bordism X Y} {V V' : Bordism Y Z} {T T' : Bordism Z U}
  (M : CornerBordism W W') (N : CornerBordism V V') (P : CornerBordism T T')

/-- The gluing data of the two orders of composing three bordisms with corners. -/
theorem hcompAssocData : CollarGluing.AssocData (M.hgluing N) (N.hgluing P)
    ((M.hcomp N).hgluing P) (M.hgluing (N.hcomp P)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, N.disjoint_sides⟩

/-- The diffeomorphism of the two iterated composites that keeps each of the three pieces. -/
def hcompAssocDiffeomorph : ((M.hcomp N).hcomp P).carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
    (M.hcomp (N.hcomp P)).carrier :=
  (hcompAssocData M N P).diffeomorph

/-- Horizontal composition is associative, up to the reassociation of bottoms and tops, by the
diffeomorphism that reassociates the three pieces. -/
theorem isEquivalentVia_hcomp_assoc :
    IsEquivalentVia (((M.hcomp N).hcomp P).postcomp (Bordism.Iso.assoc W' V' T'))
      ((M.hcomp (N.hcomp P)).precomp (Bordism.Iso.assoc W V T))
      (hcompAssocDiffeomorph M N P).continuous.connectedComponentsMap := by
  have h := hcompAssocData M N P
  refine ⟨h.diffeomorph, h.isOrientationPreserving_diffeomorph
      (a₁ := M.isOrientationPreserving_outSide) (a₂ := N.isOrientationReversing_inSide)
      (b₁ := N.isOrientationPreserving_outSide) (b₂ := P.isOrientationReversing_inSide)
      (d₁ := (M.hcomp N).isOrientationPreserving_outSide)
      (d₂ := P.isOrientationReversing_inSide)
      (e₁ := M.isOrientationPreserving_outSide)
      (e₂ := (N.hcomp P).isOrientationReversing_inSide),
    fun q ↦ ?_, fun q ↦ ?_, fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have hδ : 0 < min (min ((botFace M N).width / 8) ((botFace (M.hcomp N) P).width / 8))
        (min ((botFace N P).width / 8) ((botFace M (N.hcomp P)).width / 8)) :=
      lt_min (lt_min (by linarith [(botFace M N).width_pos])
          (by linarith [(botFace (M.hcomp N) P).width_pos]))
        (lt_min (by linarith [(botFace N P).width_pos])
          (by linarith [(botFace M (N.hcomp P)).width_pos]))
    filter_upwards [Bordism.eventually_halfLineCoord_lt q hδ] with p hp
    obtain ⟨b, s⟩ := p
    simp only [lt_min_iff] at hp
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
    show h.toRight ((botFace (M.hcomp N) P).collar (b, s)) =
      (botFace M (N.hcomp P)).collar ((Bordism.Iso.assoc W V T).toDiffeomorph b, s)
    rcases ((W.comp V).gluing T).exists_inl_or_inr b with ⟨b, rfl⟩ | ⟨t, rfl⟩
    · rcases (W.gluing V).exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨v, rfl⟩
      · refine (congrArg h.toRight ((botFace (M.hcomp N) P).collar_inl_of_le
          (a := (W.gluing V).inl w) h₂.le)).trans ?_
        refine (congrArg (fun x ↦ h.toRight (((M.hcomp N).hgluing P).inl x))
          ((botFace M N).collar_inl_of_le (a := w) h₁.le)).trans ?_
        exact ((botFace M (N.hcomp P)).collar_inl_of_le (a := w) h₄.le).symm
      · refine (congrArg h.toRight ((botFace (M.hcomp N) P).collar_inl_of_le
          (a := (W.gluing V).inr v) h₂.le)).trans ?_
        refine (congrArg (fun x ↦ h.toRight (((M.hcomp N).hgluing P).inl x))
          ((botFace M N).collar_inr_of_le (b := v) h₁.le)).trans ?_
        refine Eq.trans ?_ ((botFace M (N.hcomp P)).collar_inr_of_le
          (b := (V.gluing T).inl v) h₄.le).symm
        exact (congrArg (M.hgluing (N.hcomp P)).inr
          ((botFace N P).collar_inl_of_le (a := v) h₃.le)).symm
    · refine (congrArg h.toRight ((botFace (M.hcomp N) P).collar_inr_of_le (b := t) h₂.le)).trans ?_
      refine Eq.trans ?_ ((botFace M (N.hcomp P)).collar_inr_of_le
        (b := (V.gluing T).inr t) h₄.le).symm
      exact (congrArg (M.hgluing (N.hcomp P)).inr
        ((botFace N P).collar_inr_of_le (b := t) h₃.le)).symm
  · have hδ : 0 < min (min ((topFace M N).width / 8) ((topFace (M.hcomp N) P).width / 8))
        (min ((topFace N P).width / 8) ((topFace M (N.hcomp P)).width / 8)) :=
      lt_min (lt_min (by linarith [(topFace M N).width_pos])
          (by linarith [(topFace (M.hcomp N) P).width_pos]))
        (lt_min (by linarith [(topFace N P).width_pos])
          (by linarith [(topFace M (N.hcomp P)).width_pos]))
    filter_upwards [Bordism.eventually_halfLineCoord_lt q hδ] with p hp
    obtain ⟨b, s⟩ := p
    simp only [lt_min_iff] at hp
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
    show h.toRight ((topFace (M.hcomp N) P).collar
      ((Bordism.Iso.assoc W' V' T').toDiffeomorph.symm b, s)) =
        (topFace M (N.hcomp P)).collar (b, s)
    obtain ⟨b, rfl⟩ := (Bordism.Iso.assoc W' V' T').toDiffeomorph.surjective b
    refine (congrArg (fun x ↦ h.toRight ((topFace (M.hcomp N) P).collar (x, s)))
      ((Bordism.Iso.assoc W' V' T').toDiffeomorph.symm_apply_apply b)).trans ?_
    rcases ((W'.comp V').gluing T').exists_inl_or_inr b with ⟨b, rfl⟩ | ⟨t, rfl⟩
    · rcases (W'.gluing V').exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨v, rfl⟩
      · refine (congrArg h.toRight ((topFace (M.hcomp N) P).collar_inl_of_le
          (a := (W'.gluing V').inl w) h₂.le)).trans ?_
        refine (congrArg (fun x ↦ h.toRight (((M.hcomp N).hgluing P).inl x))
          ((topFace M N).collar_inl_of_le (a := w) h₁.le)).trans ?_
        exact ((topFace M (N.hcomp P)).collar_inl_of_le (a := w) h₄.le).symm
      · refine (congrArg h.toRight ((topFace (M.hcomp N) P).collar_inl_of_le
          (a := (W'.gluing V').inr v) h₂.le)).trans ?_
        refine (congrArg (fun x ↦ h.toRight (((M.hcomp N).hgluing P).inl x))
          ((topFace M N).collar_inr_of_le (b := v) h₁.le)).trans ?_
        refine Eq.trans ?_ ((topFace M (N.hcomp P)).collar_inr_of_le
          (b := (V'.gluing T').inl v) h₄.le).symm
        exact (congrArg (M.hgluing (N.hcomp P)).inr
          ((topFace N P).collar_inl_of_le (a := v) h₃.le)).symm
    · refine (congrArg h.toRight ((topFace (M.hcomp N) P).collar_inr_of_le (b := t) h₂.le)).trans ?_
      refine Eq.trans ?_ ((topFace M (N.hcomp P)).collar_inr_of_le
        (b := (V'.gluing T').inr t) h₄.le).symm
      exact (congrArg (M.hgluing (N.hcomp P)).inr
        ((topFace N P).collar_inr_of_le (b := t) h₃.le)).symm

/-- Horizontal composition is associative, up to the reassociation of bottoms and tops. -/
theorem hcomp_assoc :
    IsEquivalent (((M.hcomp N).hcomp P).postcomp (Bordism.Iso.assoc W' V' T'))
      ((M.hcomp (N.hcomp P)).precomp (Bordism.Iso.assoc W V T)) :=
  (isEquivalentVia_hcomp_assoc M N P).isEquivalent

end CornerBordism

end Canon
