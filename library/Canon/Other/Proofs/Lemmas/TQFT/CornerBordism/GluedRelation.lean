import Canon.Other.Proofs.Lemmas.Algebra.MaslovRestrict
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CompositeLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorRelationComp
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureVertical
import Canon.Other.Proofs.TQFT.CornerBordism.Horizontal

/-!
# Lagrangians of composites under horizontal composition

The relation of a horizontal composite carries glued classes to glued classes, and on glued
classes the Maslov index is the sum of the indices on the two pieces.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

namespace Bordism

variable {X Y Z : ClosedOrientedManifold 1} (W : Bordism X Y) (V : Bordism Y Z)

/-- The classes of a composite over a union of components that restrict to interior classes of the
two pieces. -/
def gluedDomain (s : Set (W.comp V).carrier) : Submodule ℝ (W.comp V).interiorCohomology :=
  (W.interiorCohomology.comap (RealFirstCohomology.map (W.compLeft V)) ⊓
    V.interiorCohomology.comap (RealFirstCohomology.map (W.compRight V))).comap
      (W.comp V).interiorCohomology.subtype ⊓ (W.comp V).supportedClasses s

/-- The restriction to the first piece. -/
def gluedFst (s : Set (W.comp V).carrier) : W.gluedDomain V s →ₗ[ℝ] W.interiorCohomology :=
  ((RealFirstCohomology.map (W.compLeft V)).comp
    ((W.comp V).interiorCohomology.subtype.comp (W.gluedDomain V s).subtype)).codRestrict _
      fun u ↦ u.2.1.1

/-- The restriction to the second piece. -/
def gluedSnd (s : Set (W.comp V).carrier) : W.gluedDomain V s →ₗ[ℝ] V.interiorCohomology :=
  ((RealFirstCohomology.map (W.compRight V)).comp
    ((W.comp V).interiorCohomology.subtype.comp (W.gluedDomain V s).subtype)).codRestrict _
      fun u ↦ u.2.1.2

variable {W V} {L : Submodule ℝ W.interiorCohomology} {L' : Submodule ℝ V.interiorCohomology}
  {s : Set (W.comp V).carrier}

theorem gluedClasses_inf_supportedClasses (hs : IsClopen s) :
    W.gluedClasses V L L' ⊓ (W.comp V).supportedClasses s =
      ((L ⊓ W.supportedClasses (W.compLeft V ⁻¹' s)).comap (W.gluedFst V s) ⊓
        (L' ⊓ V.supportedClasses (W.compRight V ⁻¹' s)).comap (W.gluedSnd V s)).map
          (W.gluedDomain V s).subtype := by
  have hP := isPart_interiorPart (W := W.comp V) hs
  ext u
  constructor
  · rintro ⟨hu, hsu⟩
    obtain ⟨⟨p, hp, ep⟩, q, hq, eq⟩ := mem_gluedClasses.1 hu
    have h₁ : RealFirstCohomology.map (W.compLeft V) u.1 ∈ W.interiorCohomology := ep ▸ p.2
    have h₂ : RealFirstCohomology.map (W.compRight V) u.1 ∈ V.interiorCohomology := eq ▸ q.2
    have hsu' : clopenPart hs u.1 = u.1 := by
      rw [SetLike.mem_coe, supportedClasses_eq_range hs, hP.mem_range] at hsu
      exact congrArg Subtype.val hsu
    refine ⟨⟨u, ⟨h₁, h₂⟩, hsu⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · exact (show gluedFst W V s ⟨u, ⟨h₁, h₂⟩, hsu⟩ = p from Subtype.ext ep.symm) ▸ hp
    · rw [SetLike.mem_coe, supportedClasses_eq_range (hs.preimage (W.compLeft V).continuous),
        (isPart_interiorPart _).mem_range]
      refine Subtype.ext ?_
      show clopenPart _ (RealFirstCohomology.map (W.compLeft V) u.1) =
        RealFirstCohomology.map (W.compLeft V) u.1
      rw [← map_clopenPart hs, hsu']
    · exact (show gluedSnd W V s ⟨u, ⟨h₁, h₂⟩, hsu⟩ = q from Subtype.ext eq.symm) ▸ hq
    · rw [SetLike.mem_coe, supportedClasses_eq_range (hs.preimage (W.compRight V).continuous),
        (isPart_interiorPart _).mem_range]
      refine Subtype.ext ?_
      show clopenPart _ (RealFirstCohomology.map (W.compRight V) u.1) =
        RealFirstCohomology.map (W.compRight V) u.1
      rw [← map_clopenPart hs, hsu']
  · rintro ⟨x, ⟨⟨hx, -⟩, hx', -⟩, rfl⟩
    exact ⟨mem_gluedClasses.2 ⟨⟨_, hx, rfl⟩, _, hx', rfl⟩, x.2.2⟩

/-- Interior classes supported over a union of components of the pieces lift to one supported
there. -/
theorem exists_gluedDomain (hs : IsClopen s) {p : W.interiorCohomology}
    {q : V.interiorCohomology} (hp : p ∈ W.supportedClasses (W.compLeft V ⁻¹' s))
    (hq : q ∈ V.supportedClasses (W.compRight V ⁻¹' s)) :
    ∃ u, W.gluedFst V s u = p ∧ W.gluedSnd V s u = q := by
  rw [supportedClasses_eq_range (hs.preimage (W.compLeft V).continuous),
    (isPart_interiorPart _).mem_range] at hp
  rw [supportedClasses_eq_range (hs.preimage (W.compRight V).continuous),
    (isPart_interiorPart _).mem_range] at hq
  obtain ⟨w, el, er⟩ := exists_glued_interior p q
  have el' : RealFirstCohomology.map (W.compLeft V) (clopenPart hs w.1) = p.1 := by
    rw [map_clopenPart, el]
    exact congrArg Subtype.val hp
  have er' : RealFirstCohomology.map (W.compRight V) (clopenPart hs w.1) = q.1 := by
    rw [map_clopenPart, er]
    exact congrArg Subtype.val hq
  have hsup : (W.comp V).interiorPart hs w ∈ (W.comp V).supportedClasses s := by
    rw [supportedClasses_eq_range hs]
    exact ⟨w, rfl⟩
  exact ⟨⟨(W.comp V).interiorPart hs w, ⟨show RealFirstCohomology.map (W.compLeft V) _ ∈ _ from
      el'.symm ▸ p.2, show RealFirstCohomology.map (W.compRight V) _ ∈ _ from er'.symm ▸
          q.2⟩, hsup⟩,
    Subtype.ext el', Subtype.ext er'⟩

/-- On glued classes the index is the sum of the indices on the two pieces. -/
theorem maslovIndex_gluedClasses (hs : IsClopen s) (A B C : Submodule ℝ W.interiorCohomology)
    (A' B' C' : Submodule ℝ V.interiorCohomology) :
    maslovIndex (V := (W.comp V).interiorCohomology) (W.comp V).interiorCupForm
        (W.gluedClasses V A A' ⊓ (W.comp V).supportedClasses s)
        (W.gluedClasses V B B' ⊓ (W.comp V).supportedClasses s)
        (W.gluedClasses V C C' ⊓ (W.comp V).supportedClasses s) =
      maslovIndex (V := W.interiorCohomology) W.interiorCupForm
          (A ⊓ W.supportedClasses (W.compLeft V ⁻¹' s))
          (B ⊓ W.supportedClasses (W.compLeft V ⁻¹' s))
          (C ⊓ W.supportedClasses (W.compLeft V ⁻¹' s)) +
        maslovIndex (V := V.interiorCohomology) V.interiorCupForm
          (A' ⊓ V.supportedClasses (W.compRight V ⁻¹' s))
          (B' ⊓ V.supportedClasses (W.compRight V ⁻¹' s))
          (C' ⊓ V.supportedClasses (W.compRight V ⁻¹' s)) := by
  rw [gluedClasses_inf_supportedClasses hs, gluedClasses_inf_supportedClasses hs,
    gluedClasses_inf_supportedClasses hs]
  exact maslovIndex_eq_add_of_lift (T := (W.comp V).interiorCohomology)
    (V := W.interiorCohomology) (W := V.interiorCohomology) _ _
    (fun _ _ ↦ interiorCupForm_comp W V rfl rfl rfl rfl)
    (fun _ hv _ hw ↦ exists_gluedDomain hs hv.2 hw.2)
    fun _ hv _ hw ↦ exists_gluedDomain hs hv.2 hw.2

end Bordism

namespace CornerBordism

variable {X Y Z : ClosedOrientedManifold 1} {W W' : Bordism X Y} {V V' : Bordism Y Z}

/-- The relation of a horizontal composite carries glued classes to glued classes. -/
theorem exists_mem_interiorRelation_of_hcomp (M : CornerBordism W W') (N : CornerBordism V V')
    {u : (W.comp V).interiorCohomology × (W'.comp V').interiorCohomology}
    (hu : u ∈ (M.hcomp N).interiorRelation)
    (h : (RealFirstCohomology.map (W.compLeft V) u.1.1 ∈ W.interiorCohomology ∧
        RealFirstCohomology.map (W.compRight V) u.1.1 ∈ V.interiorCohomology) ∨
      (RealFirstCohomology.map (W'.compLeft V') u.2.1 ∈ W'.interiorCohomology ∧
        RealFirstCohomology.map (W'.compRight V') u.2.1 ∈ V'.interiorCohomology)) :
    (∃ p ∈ M.interiorRelation, RealFirstCohomology.map (W.compLeft V) u.1.1 = p.1.1 ∧
        RealFirstCohomology.map (W'.compLeft V') u.2.1 = p.2.1) ∧
      ∃ q ∈ N.interiorRelation, RealFirstCohomology.map (W.compRight V) u.1.1 = q.1.1 ∧
        RealFirstCohomology.map (W'.compRight V') u.2.1 = q.2.1 := by
  obtain ⟨z, ⟨hz, hz'⟩, e₁, e₂⟩ := (M.hcomp N).mem_interiorRelation.1 hu
  replace hz : RealFirstCohomology.map (M.hcomp N).inSideInclusion z = 0 := hz
  replace hz' : RealFirstCohomology.map (M.hcomp N).outSideInclusion z = 0 := hz'
  let G := M.hgluing N
  let l : C(M.carrier, (M.hcomp N).carrier) := ⟨G.inl, G.continuous_inl⟩
  let r : C(N.carrier, (M.hcomp N).carrier) := ⟨G.inr, G.continuous_inr⟩
  have eb : l.comp M.botInclusion = (M.hcomp N).botInclusion.comp (W.compLeft V) :=
    ContinuousMap.ext fun w ↦ ((botFace M N).collar_zero_inl w).symm
  have eb' : r.comp N.botInclusion = (M.hcomp N).botInclusion.comp (W.compRight V) :=
    ContinuousMap.ext fun w ↦ ((botFace M N).collar_zero_inr w).symm
  have et : l.comp M.topInclusion = (M.hcomp N).topInclusion.comp (W'.compLeft V') :=
    ContinuousMap.ext fun w ↦ ((topFace M N).collar_zero_inl w).symm
  have et' : r.comp N.topInclusion = (M.hcomp N).topInclusion.comp (W'.compRight V') :=
    ContinuousMap.ext fun w ↦ ((topFace M N).collar_zero_inr w).symm
  have b₁ : RealFirstCohomology.map M.botInclusion (RealFirstCohomology.map l z) =
      RealFirstCohomology.map (W.compLeft V) u.1.1 := by
    rw [RealFirstCohomology.map_map, eb, ← e₁]
    exact (RealFirstCohomology.map_map _ _ z).symm
  have b₂ : RealFirstCohomology.map N.botInclusion (RealFirstCohomology.map r z) =
      RealFirstCohomology.map (W.compRight V) u.1.1 := by
    rw [RealFirstCohomology.map_map, eb', ← e₁]
    exact (RealFirstCohomology.map_map _ _ z).symm
  have t₁ : RealFirstCohomology.map M.topInclusion (RealFirstCohomology.map l z) =
      RealFirstCohomology.map (W'.compLeft V') u.2.1 := by
    rw [RealFirstCohomology.map_map, et, ← e₂]
    exact (RealFirstCohomology.map_map _ _ z).symm
  have t₂ : RealFirstCohomology.map N.topInclusion (RealFirstCohomology.map r z) =
      RealFirstCohomology.map (W'.compRight V') u.2.1 := by
    rw [RealFirstCohomology.map_map, et', ← e₂]
    exact (RealFirstCohomology.map_map _ _ z).symm
  have hmid : RealFirstCohomology.map M.outSideInclusion (RealFirstCohomology.map l z) = 0 := by
    refine RealFirstCohomology.eq_zero_of_map_slice ?_
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · rw [RealFirstCohomology.map_map, show M.outSideInclusion.comp
          ⟨fun y ↦ (y, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)),
            continuous_id.prodMk continuous_const⟩ =
          M.botInclusion.comp (W.boundaryInclusion.comp inrMap) from
          ContinuousMap.ext fun y ↦ (M.botCollar_outCollar_zero y).symm,
        ← RealFirstCohomology.map_map, b₁, ← RealFirstCohomology.map_map,
        Bordism.mem_interiorCohomology.1 h, map_zero]
    · let ρ : C(Y.carrier × Icc (0 : ℝ) 1, Y.carrier × Icc (0 : ℝ) 1) :=
        ⟨fun a ↦ (a.1, unitInterval.symm a.2),
          continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩
      let i₀ : C(Y.carrier, Y.carrier × Icc (0 : ℝ) 1) :=
        ⟨fun y ↦ (y, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩
      have e : RealFirstCohomology.map ρ
          (RealFirstCohomology.map M.outSideInclusion (RealFirstCohomology.map l z)) = 0 := by
        refine RealFirstCohomology.eq_zero_of_map_slice ?_
        show RealFirstCohomology.map i₀ _ = 0
        rw [RealFirstCohomology.map_map, RealFirstCohomology.map_map,
          show M.outSideInclusion.comp (ρ.comp i₀) =
            M.topInclusion.comp (W'.boundaryInclusion.comp inrMap) from
            ContinuousMap.ext fun y ↦ (congrArg (fun t ↦ M.outSide ((y, t), 0))
              (Subtype.ext (by simp [i₀]))).trans (M.topCollar_outCollar_zero y).symm,
          ← RealFirstCohomology.map_map, t₁, ← RealFirstCohomology.map_map,
          Bordism.mem_interiorCohomology.1 h, map_zero]
      have h₀ : RealFirstCohomology.map i₀ (RealFirstCohomology.map ρ (RealFirstCohomology.map ρ
          (RealFirstCohomology.map M.outSideInclusion (RealFirstCohomology.map l z)))) = 0 := by
        rw [e, map_zero, map_zero]
      refine (congrArg (RealFirstCohomology.map i₀) ?_).trans h₀
      exact (((RealFirstCohomology.map_map ρ ρ _).trans (congrArg
        (fun f ↦ RealFirstCohomology.map f _) (show ρ.comp ρ = ContinuousMap.id _ from
          ContinuousMap.ext fun a ↦ Prod.ext rfl (unitInterval.symm_symm a.2)))).trans
        (RealFirstCohomology.map_id_apply _)).symm
  have hM : RealFirstCohomology.map l z ∈ M.sideNullCohomology :=
    ⟨show RealFirstCohomology.map M.inSideInclusion (RealFirstCohomology.map l z) = 0 from
      (RealFirstCohomology.map_map _ _ z).trans
        ((congrArg (fun f ↦ RealFirstCohomology.map f z) (show l.comp M.inSideInclusion =
          (M.hcomp N).inSideInclusion from rfl)).trans hz), hmid⟩
  have hN : RealFirstCohomology.map r z ∈ N.sideNullCohomology := by
    refine ⟨?_, show RealFirstCohomology.map N.outSideInclusion (RealFirstCohomology.map r z) = 0
      from (RealFirstCohomology.map_map _ _ z).trans
        ((congrArg (fun f ↦ RealFirstCohomology.map f z) (show r.comp N.outSideInclusion =
          (M.hcomp N).outSideInclusion from rfl)).trans hz')⟩
    show RealFirstCohomology.map _ _ = 0
    rw [RealFirstCohomology.map_map, show r.comp N.inSideInclusion = l.comp M.outSideInclusion from
      ContinuousMap.ext fun a ↦ (G.inl_collar_zero a).symm, ← RealFirstCohomology.map_map, hmid]
  exact ⟨⟨(⟨_, M.map_botInclusion_mem hM⟩, ⟨_, M.map_topInclusion_mem hM⟩),
      M.mem_interiorRelation.2 ⟨_, hM, rfl, rfl⟩, b₁.symm, t₁.symm⟩,
    (⟨_, N.map_botInclusion_mem hN⟩, ⟨_, N.map_topInclusion_mem hN⟩),
      N.mem_interiorRelation.2 ⟨_, hN, rfl, rfl⟩, b₂.symm, t₂.symm⟩

end CornerBordism

/-- A Lagrangian inside an isotropic subspace is equal to it. -/
theorem IsLagrangian.eq_of_le {T : Type*} [AddCommGroup T] [Module ℝ T]
    {b : LinearMap.BilinForm ℝ T} {L L' : Submodule ℝ T} (h : IsLagrangian b L)
    (h' : IsLagrangian b L') (hle : L ≤ L') : L = L' :=
  le_antisymm hle (h'.ge.trans ((LinearMap.BilinForm.orthogonal_le hle).trans h.le))

namespace SignatureBordism

variable {X Y Z : ClosedOrientedManifold 1} {A A' : SignatureBordism X Y}
  {B B' : SignatureBordism Y Z} {M : CornerBordism A.bordism A'.bordism}
  {N : CornerBordism B.bordism B'.bordism}

/-- The image of glued classes under a horizontal composite consists of the glued images. -/
theorem relationImage_hcomp :
    relationImage (V := (A.bordism.comp B.bordism).interiorCohomology)
        (W := (A'.bordism.comp B'.bordism).interiorCohomology) (M.hcomp N).interiorRelation
        (A.bordism.gluedClasses B.bordism A.lagrangian B.lagrangian) =
      A'.bordism.gluedClasses B'.bordism
        (relationImage (V := A.bordism.interiorCohomology) (W := A'.bordism.interiorCohomology)
          M.interiorRelation A.lagrangian)
        (relationImage (V := B.bordism.interiorCohomology) (W := B'.bordism.interiorCohomology)
          N.interiorRelation B.lagrangian) := by
  refine IsLagrangian.eq_of_le (IsLagrangian.relationImage (Bordism.interiorCupForm_isAlt _)
    (Bordism.interiorCupForm_isAlt _) (Bordism.interiorCupForm_nondegenerate _)
    (Bordism.interiorCupForm_nondegenerate _)
    (M.hcomp N).isLagrangian_interiorRelation
    (Bordism.isLagrangian_gluedClasses A.isLagrangian B.isLagrangian))
    (Bordism.isLagrangian_gluedClasses
      (IsLagrangian.relationImage (Bordism.interiorCupForm_isAlt _)
        (Bordism.interiorCupForm_isAlt _) (Bordism.interiorCupForm_nondegenerate _)
        (Bordism.interiorCupForm_nondegenerate _) M.isLagrangian_interiorRelation A.isLagrangian)
      (IsLagrangian.relationImage (Bordism.interiorCupForm_isAlt _)
        (Bordism.interiorCupForm_isAlt _) (Bordism.interiorCupForm_nondegenerate _)
        (Bordism.interiorCupForm_nondegenerate _) N.isLagrangian_interiorRelation B.isLagrangian))
            fun v hv ↦ ?_
  obtain ⟨u, hu, huv⟩ := mem_relationImage.1 hv
  obtain ⟨⟨p, hp, ep⟩, q, hq, eq⟩ := Bordism.mem_gluedClasses.1 hu
  obtain ⟨⟨⟨p₁, p₂⟩, hpM, a₁, a₂⟩, ⟨q₁, q₂⟩, hqN, c₁, c₂⟩ :=
    CornerBordism.exists_mem_interiorRelation_of_hcomp M N huv (Or.inl ⟨ep ▸ p.2, eq ▸ q.2⟩)
  obtain rfl : p₁ = p := Subtype.ext (a₁.symm.trans ep.symm)
  obtain rfl : q₁ = q := Subtype.ext (c₁.symm.trans eq.symm)
  exact Bordism.mem_gluedClasses.2 ⟨⟨p₂, mem_relationImage.2 ⟨_, hp, hpM⟩, a₂.symm⟩,
    q₂, mem_relationImage.2 ⟨_, hq, hqN⟩, c₂.symm⟩

/-- The preimage of glued classes under a horizontal composite consists of the glued preimages. -/
theorem relationPreimage_hcomp :
    relationPreimage (V := (A.bordism.comp B.bordism).interiorCohomology)
        (W := (A'.bordism.comp B'.bordism).interiorCohomology) (M.hcomp N).interiorRelation
        (A'.bordism.gluedClasses B'.bordism A'.lagrangian B'.lagrangian) =
      A.bordism.gluedClasses B.bordism
        (relationPreimage (V := A.bordism.interiorCohomology) (W := A'.bordism.interiorCohomology)
          M.interiorRelation A'.lagrangian)
        (relationPreimage (V := B.bordism.interiorCohomology) (W := B'.bordism.interiorCohomology)
          N.interiorRelation B'.lagrangian) := by
  refine IsLagrangian.eq_of_le (IsLagrangian.relationPreimage (Bordism.interiorCupForm_isAlt _)
    (Bordism.interiorCupForm_isAlt _) (Bordism.interiorCupForm_nondegenerate _)
    (Bordism.interiorCupForm_nondegenerate _)
    (M.hcomp N).isLagrangian_interiorRelation
    (Bordism.isLagrangian_gluedClasses A'.isLagrangian B'.isLagrangian))
    (Bordism.isLagrangian_gluedClasses
      (IsLagrangian.relationPreimage (Bordism.interiorCupForm_isAlt _)
        (Bordism.interiorCupForm_isAlt _) (Bordism.interiorCupForm_nondegenerate _)
        (Bordism.interiorCupForm_nondegenerate _) M.isLagrangian_interiorRelation A'.isLagrangian)
      (IsLagrangian.relationPreimage (Bordism.interiorCupForm_isAlt _)
        (Bordism.interiorCupForm_isAlt _) (Bordism.interiorCupForm_nondegenerate _)
        (Bordism.interiorCupForm_nondegenerate _) N.isLagrangian_interiorRelation B'.isLagrangian))
            fun v hv ↦ ?_
  obtain ⟨u, hu, huv⟩ := mem_relationPreimage.1 hv
  obtain ⟨⟨p, hp, ep⟩, q, hq, eq⟩ := Bordism.mem_gluedClasses.1 hu
  obtain ⟨⟨⟨p₁, p₂⟩, hpM, a₁, a₂⟩, ⟨q₁, q₂⟩, hqN, c₁, c₂⟩ :=
    CornerBordism.exists_mem_interiorRelation_of_hcomp M N huv (Or.inr ⟨ep ▸ p.2, eq ▸ q.2⟩)
  obtain rfl : p₂ = p := Subtype.ext (a₂.symm.trans ep.symm)
  obtain rfl : q₂ = q := Subtype.ext (c₂.symm.trans eq.symm)
  exact Bordism.mem_gluedClasses.2 ⟨⟨p₁, mem_relationPreimage.2 ⟨_, hp, hpM⟩, a₁.symm⟩,
    q₁, mem_relationPreimage.2 ⟨_, hq, hqN⟩, c₁.symm⟩

end SignatureBordism

end Canon

end
