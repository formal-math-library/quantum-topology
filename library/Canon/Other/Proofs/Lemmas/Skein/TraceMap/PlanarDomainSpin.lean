import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraMap
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.PlaneSpin
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDiscTrace
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Traces at `A = 1` on planar domains

On a connected open set of the plane the framing sign in space times the negated traces is an
algebra map on the skein algebra at `A = 1`. It goes with the spin structure of the plane, and a
class `α` in `H¹(F; ℤ/2)` turns it into the map of the twisted spin structure.
-/

noncomputable section

open scoped Manifold ContDiff Real MatrixGroups
open Canon.Skein.FrameParity Canon.CharacterVariety

namespace Canon.CharacterVariety

variable {G : Type*} [Group G] (α : G →* ℤˣ)

/-- A representation multiplied by signs. -/
def signTwist_o (ρ : G →* SL(2, ℂ)) : G →* SL(2, ℂ) where
  toFun g := ⟨(((α g : ℤˣ) : ℤ) : ℂ) • (ρ g : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.det_smul, (ρ g).2]
    rcases Int.units_eq_one_or (α g) with h | h <;> simp [h]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext <| by
    show (((α (g * h) : ℤˣ) : ℤ) : ℂ) • (ρ (g * h) : Matrix (Fin 2) (Fin 2) ℂ) =
      (((α g : ℤˣ) : ℤ) : ℂ) • (ρ g : Matrix (Fin 2) (Fin 2) ℂ) *
        (((α h : ℤˣ) : ℤ) : ℂ) • (ρ h : Matrix (Fin 2) (Fin 2) ℂ)
    rw [map_mul, map_mul, Units.val_mul, Int.cast_mul, Matrix.SpecialLinearGroup.coe_mul,
      smul_mul_smul_comm]

lemma character_signTwist (ρ : G →* SL(2, ℂ)) (g : G) :
    character (signTwist_o α ρ) g = (((α g : ℤˣ) : ℤ) : ℂ) * character ρ g := by
  exact Matrix.trace_smul _ _

/-- A character multiplied by signs. -/
def signTwistPoint (χ : characterVariety G) : characterVariety G :=
  ⟨fun g => (((α g : ℤˣ) : ℤ) : ℂ) * χ.1 g, by
    obtain ⟨ρ, hρ⟩ := χ.2
    exact ⟨signTwist_o α ρ, funext fun g => by rw [character_signTwist, hρ]⟩⟩

/-- The functions on the character variety moved by multiplying characters with signs. -/
def signTwistAlgHom : coordinateRing G →ₐ[ℂ] coordinateRing G :=
  ((AlgHom.pi fun χ => Pi.evalAlgHom ℂ _ (signTwistPoint α χ)).comp
      (coordinateRing G).val).codRestrict _ fun f => by
    have h : coordinateRing G ≤ (coordinateRing G).comap
        (AlgHom.pi fun χ => Pi.evalAlgHom ℂ _ (signTwistPoint α χ)) :=
      Algebra.adjoin_le <| by
        rintro _ ⟨g, rfl⟩
        refine (Subalgebra.mem_comap _ _ _).2 ?_
        exact (coordinateRing G).smul_mem (Algebra.subset_adjoin ⟨g, rfl⟩)
          (((α g : ℤˣ) : ℤ) : ℂ)
    exact h f.2

lemma signTwistAlgHom_apply (f : coordinateRing G) (χ : characterVariety G) :
    (signTwistAlgHom α f).1 χ = f.1 (signTwistPoint α χ) := rfl

end Canon.CharacterVariety

namespace Canon.Skein.PlaneSpin

open Torus (planeManifoldOrientation)

variable {U : TopologicalSpace.Opens (ℝ × ℝ)}

/-- A thickened planar domain in the thickened plane. -/
def domainMap (p : U × openUnitInterval) : (ℝ × ℝ) × openUnitInterval := ((p.1 : ℝ × ℝ), p.2)

lemma contMDiff_domainMap :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (domainMap (U := U)) :=
  contMDiff_subtype_val.prodMap contMDiff_id

lemma isOrientationPreserving_domainMap :
    IsOrientationPreserving (thickeningOrientation (planeManifoldOrientation.restrict U))
      (thickeningOrientation planeManifoldOrientation) (domainMap (U := U)) := by
  have h₁ : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  have h₂ : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval) :=
    mdifferentiable_id
  show IsOrientationPreserving ((planeManifoldOrientation.restrict U).prod heightOrientation)
    (planeManifoldOrientation.prod heightOrientation)
    (Prod.map (Subtype.val : U → ℝ × ℝ) (id : openUnitInterval → openUnitInterval))
  exact IsOrientationPreserving.prodMap
    (ManifoldOrientation.isOrientationPreserving_restrict planeManifoldOrientation U)
    (isOrientationPreserving_id heightOrientation) h₁ h₂

/-- A thickened planar domain in space. -/
def domainSpaceMap : U × openUnitInterval → E3 := spaceMap ∘ domainMap

lemma contMDiff_domainSpaceMap :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ (domainSpaceMap (U := U)) :=
  contMDiff_spaceMap.comp contMDiff_domainMap

lemma domainSpaceMap_injective : Function.Injective (domainSpaceMap (U := U)) :=
  spaceMap_injective.comp (Subtype.val_injective.prodMap Function.injective_id)

lemma isOrientationPreserving_domainSpaceMap :
    IsOrientationPreserving (thickeningOrientation (planeManifoldOrientation.restrict U))
      (standardOrientation 3) (domainSpaceMap (U := U)) :=
  isOrientationPreserving_spaceMap.comp isOrientationPreserving_domainMap
    (contMDiff_spaceMap.mdifferentiable (by simp)) (contMDiff_domainMap.mdifferentiable (by simp))

/-- The framing sign in space of a link over a planar domain. -/
def domainSign (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (U × openUnitInterval)) : ℂ :=
  ((frameSign (L.map contMDiff_domainSpaceMap domainSpaceMap_injective
    isOrientationPreserving_domainSpaceMap.injective_mfderiv) : ℤ) : ℂ)

lemma domainSign_empty : domainSign (U := U) (FramedLink.emptyLink _ _) = 1 := by
  have h0 : linkTrace frameRep (liftLink ((FramedLink.emptyLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (U × openUnitInterval)).map contMDiff_domainSpaceMap domainSpaceMap_injective
        isOrientationPreserving_domainSpaceMap.injective_mfderiv)) = 1 :=
    Finset.prod_eq_one fun i _ => i.elim0
  rw [domainSign, frameSign, h0]
  simp

/-- A curve of a planar domain as a curve of the plane. -/
def planeCurve (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) :
    SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  toFun t := (γ t : ℝ × ℝ)
  contMDiff_toFun := contMDiff_subtype_val.comp γ.contMDiff_toFun
  periodic t := congrArg Subtype.val (γ.periodic t)
  injective_mod s t h := γ.injective_mod s t (Subtype.ext h)
  immersion t h := by
    have hd := mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ × ℝ)) (g := (Subtype.val : U → ℝ × ℝ))
      (f := γ.toFun) t
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (by simp)) (1 : ℝ)
    refine γ.immersion t ((ManifoldOrientation.isOrientationPreserving_restrict
      planeManifoldOrientation U).injective_mfderiv _ ?_)
    exact (hd.symm.trans h).trans (map_zero _).symm

lemma tangentMap_flatBand (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) (t : ℝ) :
    tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (domainMap (U := U))
      (γ.flatBand t) = (planeCurve γ).flatBand t := by
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  have hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) (γ t) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  show mfderiv _ _ (Prod.map Subtype.val id) (γ t, middleHeight) ((0 : ℝ × ℝ), (1 : ℝ)) = _
  rw [mfderiv_prodMap hv mdifferentiableAt_id, mfderiv_id]
  exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) (γ t))) rfl

lemma domainSign_flatLift (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) :
    domainSign γ.flatLift = 1 := by
  have h : γ.flatLift.map contMDiff_domainSpaceMap domainSpaceMap_injective
      isOrientationPreserving_domainSpaceMap.injective_mfderiv = spaceImage (planeCurve γ) := by
    show FramedLink.mk 1 _ _ = FramedLink.mk 1 _ _
    congr 1
    funext i t
    show tangentMap _ _ (spaceMap ∘ domainMap) (γ.flatBand t) =
      tangentMap _ _ spaceMap ((planeCurve γ).flatBand t)
    rw [tangentMap_comp_at _ (contMDiff_spaceMap.mdifferentiableAt (by simp))
      (contMDiff_domainMap.mdifferentiableAt (by simp)), tangentMap_flatBand]
  rw [domainSign, h, frameSign_spaceImage]
  simp

/-- The tangent vectors of a planar domain as those of the plane. -/
def pushTangent :
    C(NonzeroTangent 𝓘(ℝ, ℝ × ℝ) U, NonzeroTangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
  ⟨fun v => ⟨tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) v.1, fun h =>
      v.2 ((ManifoldOrientation.isOrientationPreserving_restrict planeManifoldOrientation U
        ).injective_mfderiv _ (h.trans (map_zero _).symm))⟩,
    Continuous.subtype_mk (((contMDiff_subtype_val (n := ∞)).continuous_tangentMap (by simp)).comp
      continuous_subtype_val) _⟩

lemma pushTangent_velocityLift (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) :
    pushTangent (U := U) ∘ γ.velocityLift = (planeCurve γ).velocityLift := by
  funext t
  refine Subtype.ext (congrArg (Bundle.TotalSpace.mk _) ?_)
  exact (mfderiv_comp_apply (g := (Subtype.val : U → ℝ × ℝ)) (f := γ.toFun) t
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (by simp)) (1 : ℝ)).symm

variable [PathConnectedSpace U] (v₀ : NonzeroTangent 𝓘(ℝ, ℝ × ℝ) U)

/-- The spin structure of a planar domain given by the directions in the plane. -/
def domainSpin : SpinStructure v₀ where
  finrank_le_two := by simp
  isSmoothlyOrientable := ⟨planeManifoldOrientation.restrict U⟩
  pathConnected := inferInstance
  sign := (Circle.parity ((direction.comp pushTangent) v₀)).comp
    (FundamentalGroup.map (direction.comp pushTangent) v₀)
  sign_fibre w hw g hg := PlaneDirection.parity_map_eq _ hg fun t => direction_neg (by
    have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) v₀.1.proj
        (v₀.fibreLoop w hw (t + 1 / 2)).1.2 =
        -mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) v₀.1.proj
          (v₀.fibreLoop w hw t).1.2 := by
      refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) v₀.1.proj)
        ?_).trans (map_neg _ _)
      show Real.cos _ • v₀.1.2 + Real.sin _ • w = -(Real.cos _ • v₀.1.2 + Real.sin _ • w)
      rw [(PlaneDirection.cos_sin_add_half t).1, (PlaneDirection.cos_sin_add_half t).2, neg_smul,
        neg_smul, neg_add]
    have key : ∀ p q : ℝ × ℝ, p = -q → (⟨p.1, p.2⟩ : ℂ) = -⟨q.1, q.2⟩ := fun p q e => by
      subst e; apply Complex.ext <;> simp
    exact key _ _ h)

/-- Every simple closed curve of a planar domain has sign `-1` at its velocities in the spin
structure of the plane. -/
theorem domainSpin_velocityLift {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U}
    {g : FundamentalGroup (NonzeroTangent 𝓘(ℝ, ℝ × ℝ) U) v₀}
    (hg : LoopRepresents γ.velocityLift g) : (domainSpin v₀).sign g = -1 := by
  have h := TwicePuncturedDisc.loopRepresents_map pushTangent (y₀ := pushTangent v₀) rfl hg
  rw [pushTangent_velocityLift] at h
  refine Eq.trans ?_ (parity_velocityLift (planeCurve γ) h)
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  show Circle.parity _ _ = Circle.parity _ _
  refine congrArg (Circle.parity (direction (pushTangent v₀))) ?_
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

variable (x : U)

/-- The algebra map at `A = 1` of a planar domain: every simple closed curve goes to its negated
trace function. -/
theorem exists_domainAlgHom :
    ∃ e : SkeinAlgebra (planeManifoldOrientation.restrict U) ℂ (1 : ℂˣ) →ₐ[ℂ]
        coordinateRing (FundamentalGroup U x),
      ∀ (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) U) (g : FundamentalGroup U x), LoopRepresents γ g →
        (e (γ.skein (planeManifoldOrientation.restrict U) ℂ 1)).1 = -traceFunction _ g := by
  obtain ⟨Φ, hΦ⟩ := SkeinAlgebra.exists_coordinateRingAlgHom x
    (planeManifoldOrientation.restrict U)
  let o := thickeningOrientation (planeManifoldOrientation.restrict U)
  let Φ' : SkeinModule o ℂ (-1) →ₗ[ℂ] coordinateRing (FundamentalGroup U x) := Φ.toLinearMap
  let f : SkeinAlgebra (planeManifoldOrientation.restrict U) ℂ (1 : ℂˣ) →ₗ[ℂ]
      coordinateRing (FundamentalGroup U x) :=
    SkeinModule.lift (o := o) (A := (1 : ℂˣ))
      (fun L => domainSign L • Φ' (SkeinModule.mk o ℂ (-1) L))
      (fun L L' h => by
        rw [SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ h), domainSign, domainSign,
          frameSign_of_isIsotopic (FramedLink.IsIsotopic.map (.rel _ _ h) _ _ _)])
      (fun L LA LB h => by
        obtain ⟨e₁, e₂⟩ := frameSign_kauffmanTriple (h.map_union contMDiff_domainSpaceMap
          domainSpaceMap_injective isOrientationPreserving_domainSpaceMap (C := ∅) (by simp)
          (L' := L.map contMDiff_domainSpaceMap domainSpaceMap_injective
            isOrientationPreserving_domainSpaceMap.injective_mfderiv)
          (LA' := LA.map contMDiff_domainSpaceMap domainSpaceMap_injective
            isOrientationPreserving_domainSpaceMap.injective_mfderiv)
          (LB' := LB.map contMDiff_domainSpaceMap domainSpaceMap_injective
            isOrientationPreserving_domainSpaceMap.injective_mfderiv)
          (by rw [FramedLink.support_map, Set.union_empty])
          (by rw [FramedLink.support_map, Set.union_empty])
          (by rw [FramedLink.support_map, Set.union_empty]))
        simp only [domainSign, e₁, e₂, SkeinModule.mk_kauffmanTriple h, map_add, map_smul]
        simp [smul_add])
      fun L L' h => by
        have e := frameSign_trivialCircle (h.map_union contMDiff_domainSpaceMap
          domainSpaceMap_injective isOrientationPreserving_domainSpaceMap (C := ∅) (by simp)
          (L' := L.map contMDiff_domainSpaceMap domainSpaceMap_injective
            isOrientationPreserving_domainSpaceMap.injective_mfderiv)
          (L₁' := L'.map contMDiff_domainSpaceMap domainSpaceMap_injective
            isOrientationPreserving_domainSpaceMap.injective_mfderiv)
          (by rw [FramedLink.support_map, Set.union_empty])
          (by rw [FramedLink.support_map, Set.union_empty]))
        simp only [domainSign, e, SkeinModule.mk_trivialCircleExtension h, map_smul]
        rw [smul_comm]
        simp
  have hf : ∀ L, f (SkeinAlgebra.mk _ ℂ 1 L) = domainSign L • Φ (SkeinAlgebra.mk _ ℂ (-1) L) :=
    fun L => SkeinModule.lift_mk ..
  refine ⟨AlgHom.ofLinearMap f ?_ fun a b => ?_, fun γ g hg => funext fun χ => ?_⟩
  · rw [SkeinAlgebra.one_eq_mk, hf, domainSign_empty, ← SkeinAlgebra.one_eq_mk, map_one, one_smul]
  · induction a using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [add_mul, ha, hb]
    | hmk r L =>
    induction b using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hmk s K =>
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, SkeinAlgebra.mk_mul_mk, hf]
      rw [domainSign, frameSign_map_stack, Int.cast_mul, ← SkeinAlgebra.mk_mul_mk, map_mul,
        mul_smul]
      simp only [domainSign, smul_smul]
      congr 1
      ring
  · show (f (SkeinAlgebra.mk _ ℂ 1 γ.flatLift)).1 χ = _
    rw [hf, domainSign_flatLift, one_smul]
    exact (hΦ γ.flatLift (fun _ => g) (fun _ => hg) χ).trans (Fin.prod_univ_one _)

end Canon.Skein.PlaneSpin

end
