import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Ends
import Canon.Other.Proofs.Manifold.Morse
import Canon.Other.Proofs.TQFT.Bordism
import Canon.Other.Proofs.TQFT.LabelledTensor

/-!
# The height on a cylinder of closed one-manifolds

The height has no critical point, its levels are copies of the base, and each component of the
base has one component of the cylinder over it.
-/

namespace Canon.MorseExample

noncomputable section

open Set Canon.TQFT Canon.Manifold
open scoped _root_.Manifold ContDiff

variable {X Y : ClosedOrientedManifold 1}

/-- The height of a point of the cylinder over `X`. -/
def cylinderHeight (X : ClosedOrientedManifold 1) (p : X.carrier × Icc (0 : ℝ) 1) : ℝ := p.2

theorem not_isCriticalPoint_cylinderHeight (p : X.carrier × Icc (0 : ℝ) 1) :
    ¬ IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (cylinderHeight X) p := fun h => by
  have hc := mfderiv_comp (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ, ℝ)) p
    ((contMDiff_subtypeVal_Icc (n := 1) p.2).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓡∂ 1) (x := p))
  rw [show (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ Prod.snd = cylinderHeight X from rfl, mfderiv_snd,
    h.2] at hc
  have h1 := mfderiv_subtypeVal_Icc_one p.2
  have h2 := DFunLike.congr_fun hc ((0 : TangentSpace (𝓡 1) p.1),
    (1 : TangentSpace (𝓡∂ 1) p.2))
  exact zero_ne_one (α := ℝ) (h2.trans h1)

theorem isMorseFunction_cylinderHeight :
    IsMorseFunction ((𝓡 1).prod (𝓡∂ 1)) (cylinderHeight X) :=
  ⟨contMDiff_subtypeVal_Icc.comp contMDiff_snd,
    fun p hp => absurd hp (not_isCriticalPoint_cylinderHeight p)⟩

theorem isAdaptedMorseFunction_cylinderHeight (φ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ) :
    IsAdaptedMorseFunction (collarModel 1) (cylinderHeight X) (Bordism.cylinder φ hφ).inBoundary
      (Bordism.cylinder φ hφ).outBoundary where
  isMorse := isMorseFunction_cylinderHeight
  mem_Icc p := p.2.2
  preimage_zero := by
    ext p
    refine ⟨fun h => ⟨p.1, (cylinderCollarBot_zero p.1).trans
      (Prod.ext rfl (Subtype.ext (Eq.symm h)))⟩, ?_⟩
    rintro ⟨x, rfl⟩
    show ((cylinderCollarBot X.carrier (x, 0)).2 : ℝ) = 0
    rw [cylinderCollarBot_zero]
  preimage_one := by
    ext p
    refine ⟨fun h => ⟨φ p.1, ?_⟩, ?_⟩
    · refine (congrArg (fun x => cylinderCollarTop X.carrier (x, 0))
        (φ.symm_apply_apply p.1)).trans ?_
      exact (cylinderCollarTop_zero p.1).trans (Prod.ext rfl (Subtype.ext (Eq.symm h)))
    · rintro ⟨y, rfl⟩
      show ((cylinderCollarTop X.carrier (φ.symm y, 0)).2 : ℝ) = 1
      rw [cylinderCollarTop_zero]
  boundary_eq := (Bordism.cylinder φ hφ).boundary_eq_union
  finite_criticalPoints :=
    finite_empty.subset fun p hp => (not_isCriticalPoint_cylinderHeight p hp).elim
  injOn_criticalPoints p hp := absurd hp (not_isCriticalPoint_cylinderHeight p)
  criticalValue_mem_Ioo hp := absurd hp (not_isCriticalPoint_cylinderHeight _)

/-- The level of the cylinder at the height `c` is a copy of the base. -/
def cylinderLevel (X : ClosedOrientedManifold 1) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    X.carrier ≃ₜ cylinderHeight X ⁻¹' {c} where
  toFun x := ⟨(x, ⟨c, hc⟩), rfl⟩
  invFun q := q.1.1
  left_inv _ := rfl
  right_inv := fun ⟨⟨x, t⟩, ht⟩ => Subtype.ext (Prod.ext rfl (Subtype.ext (Eq.symm ht)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The base at height `c` inside the whole slab. -/
def slabBase (X : ClosedOrientedManifold 1) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (x : X.carrier) :
    cylinderHeight X ⁻¹' Icc (0 : ℝ) 1 :=
  ⟨(x, ⟨c, hc⟩), hc⟩

/-- The components of the slab are those of the base, at either end. -/
theorem slab_components :
    ∃ e : ConnectedComponents X.carrier ≃
        ConnectedComponents (cylinderHeight X ⁻¹' Icc (0 : ℝ) 1),
      ∀ (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (x : X.carrier),
        e (ConnectedComponents.mk x) = ConnectedComponents.mk (slabBase X c hc x) := by
  have hb : ∀ c hc, Continuous (slabBase X c hc) := fun c hc =>
    (continuous_id.prodMk continuous_const).subtype_mk _
  have hp : Continuous fun q : cylinderHeight X ⁻¹' Icc (0 : ℝ) 1 => q.1.1 := by fun_prop
  have hI : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have key : ∀ (x : X.carrier) (s : Icc (0 : ℝ) 1) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1),
      (ConnectedComponents.mk ⟨(x, s), s.2⟩ :
        ConnectedComponents (cylinderHeight X ⁻¹' Icc (0 : ℝ) 1)) =
        ConnectedComponents.mk (slabBase X c hc x) := fun x s c hc => by
    let g : Icc (0 : ℝ) 1 → cylinderHeight X ⁻¹' Icc (0 : ℝ) 1 := fun r => ⟨(x, r), r.2⟩
    have hg : Continuous g := (continuous_const.prodMk continuous_id).subtype_mk _
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    exact (isPreconnected_range hg).subset_connectedComponent
      (mem_range_self (f := g) ⟨c, hc⟩) (mem_range_self (f := g) s)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨⟨(hb 0 h0).connectedComponentsMap, hp.connectedComponentsMap, fun a => ?_,
    fun b => ?_⟩, fun c hc x => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  · obtain ⟨⟨⟨x, s⟩, hs⟩, rfl⟩ := ConnectedComponents.surjective_coe b
    exact (key x s 0 h0).symm
  · exact key x ⟨0, h0⟩ c hc

end

end Canon.MorseExample
