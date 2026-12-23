import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.TwistExtension
import Canon.Other.Proofs.Lemmas.Skein.Derivation.TraceFunctions
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.OpenPieceTraces
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcComplement
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleCrossing

/-!
# The derivation of a twist along an image of a curve across a hole

For a diffeomorphism of the standard surface onto a surface, the derivation of the image of the
curve across a hole kills the traces of the standard generators that miss it and has the value of
a twist at the generator of the loop about that hole.

## Main results

* `SkeinAlgebra.exists_twist_derivation`.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety Canon.CharacterVariety.Tangent Canon.CharacterVariety.HandlebodyDensity
open Path.Homotopic.Quotient (mk)
open Canon.HandlebodyProfile

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A diffeomorphism keeps transversality of curves. -/
theorem SimpleClosedCurve.IsTransverse.image_diffeomorph {F' : Type*} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F']
    {γ η : SimpleClosedCurve (𝓡 2) F} (h : γ.IsTransverse η) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    let hi := fun z => (φ.mfderivToContinuousLinearEquiv (by simp) z).injective
    (γ.image φ.contMDiff φ.injective hi).IsTransverse (η.image φ.contMDiff φ.injective hi) := by
  intro hi s t hst
  have he : γ s = η t := φ.injective hst
  have hv : ∀ (c : SimpleClosedCurve (𝓡 2) F) u,
      (c.image φ.contMDiff φ.injective hi).velocity u =
        mfderiv (𝓡 2) (𝓡 2) φ (c u) (c.velocity u) := fun c u => by
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ c.toFun) u (1 : ℝ) = _
    rw [mfderiv_comp u (φ.contMDiff.mdifferentiableAt (by simp))
      (c.contMDiff_toFun.mdifferentiableAt (by simp))]
    rfl
  rw [hv γ, hv η, show η.toFun t = γ.toFun s from he.symm]
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) φ (γ.toFun s)
  change Submodule.span ℝ {D (γ.velocity s), D (η.velocity t)} = ⊤
  rw [← Set.image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image, h s t he,
    Submodule.map_top]
  exact LinearMap.range_eq_top.2 (φ.mfderivToContinuousLinearEquiv (by simp) _).surjective

namespace SkeinAlgebra

open StandardSurface

variable [T2Space F] {o : ManifoldOrientation (𝓡 2) F} {N : ℕ} {ζ : ℂˣ}

/-- For a diffeomorphism `φ` of the standard surface, the derivation of the image of the curve
across the `k`-th hole kills the traces of the subgroup of the other generators of the image
system and is a non-zero multiple of the twist's value at the remaining one. -/
theorem exists_twist_derivation (hN : 0 < N) (hζ : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N)
    (hζN : (ζ : ℂ) ^ N = 1)
    [Module.Free (DualNumber ℂ) (SkeinAlgebra o (DualNumber ℂ) (dualUnit ζ))] {x : F}
    {e : SkeinAlgebra o ℂ (1 : ℂˣ) ≃ₐ[ℂ] coordinateRing (FundamentalGroup F x)}
    (he : IsTraceHom x e.toAlgHom)
    {Ch : SkeinAlgebra o ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ} (hCh : IsChebyshevThreading N Ch)
    (hinj : Function.Injective Ch) (hrange : Ch.range = Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ))
    {g : ℕ} (k : Fin g) (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {y : F} (hb : φ (base g) = y)
    (c : Path x y) :
    let Ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm).toMonoidHom.comp
      (FundamentalGroup.mapOfEq ⟨φ, φ.continuous⟩ hb)
    let A := fun i : Fin g => Ψ ((loops g).standard g (i, 0))
    let B := fun i : Fin g => Ψ ((loops g).standard g (i, 1))
    ∃ (δ : Derivation ℂ (coordinateRing (FundamentalGroup F x))
        (coordinateRing (FundamentalGroup F x)))
      (D : SkeinAlgebra o ℂ ζ →+ SkeinAlgebra o ℂ ζ) (κ : ℂ), κ ≠ 0 ∧
      (∀ b a, D (Ch (e.symm b) * a) = Ch (e.symm (δ b)) * a + Ch (e.symm b) * D a) ∧
      (∀ a a', D (a * a') = D a * a' + a * D a') ∧
      (∀ w ∈ nonDualSubgroup A B k, δ (regularTraceFunction _ w) = 0) ∧
      δ (regularTraceFunction _ (B k)) = κ • (regularTraceFunction _ (B k * A k) -
        regularTraceFunction _ (B k * (A k)⁻¹)) := by
  intro Ψ A B
  subst hb
  have : PathConnectedSpace F := he.2.1
  let f : coordinateRing (FundamentalGroup F x) →ₐ[ℂ] SkeinAlgebra o ℂ ζ :=
    Ch.comp e.symm.toAlgHom
  have hfinj : Function.Injective f := hinj.comp e.symm.injective
  have hfrange : f.range = Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) := by
    rw [← hrange]
    exact SetLike.coe_injective (Function.Surjective.range_comp e.symm.surjective Ch)
  obtain ⟨γ, η, hγ, h0, ht, h1, -, c₀, la, lb, hla, hlb, -, hca, hcb⟩ := exists_handleCurves k.2
  let hi := fun z => (φ.mfderivToContinuousLinearEquiv (by simp) z).injective
  let γ' := γ.image φ.contMDiff φ.injective hi
  let η' := η.image φ.contMDiff φ.injective hi
  obtain ⟨δ, hδ⟩ := exists_traceDerivation (hζN := hζN) hfinj hfrange γ'
  let D := curveDerivation (o := o) finrank_euclideanSpace_fin hζN γ'
  have hmul : ∀ a a', D (a * a') = D a * a' + a * D a' := fun a a' =>
    IsFirstOrderExtension.derivation_mul _ _ a a'
  -- the value at the crossing
  let c' : Path x (φ (γ 0)) := c.trans (c₀.map φ.continuous)
  obtain ⟨κ, hκ, hval⟩ := hδ.exists_apply_of_transverse hfinj he hCh (fun _ => rfl) hN hζ
    (η := η') (congrArg φ h0) (ht.image_diffeomorph φ) (fun s t h => h1 s t (φ.injective h)) c'
    (la.map φ.continuous) (fun t => congrArg φ (hla t))
    (lb.map φ.continuous) (fun t => congrArg φ (hlb t))
  have hclass : ∀ ℓ : Path (γ 0) (γ 0),
      FundamentalGroup.fromPath (.mk ((c'.trans (ℓ.map φ.continuous)).trans c'.symm)) =
        Ψ (FundamentalGroup.fromPath (.mk ((c₀.trans ℓ).trans c₀.symm))) := by
    intro ℓ
    show _ = FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm
      (FundamentalGroup.mapOfEq _ _ _)
    rw [FundamentalGroup.mapOfEq_apply]
    show _ = FundamentalGroup.fromPath (.mk (c.symm.symm.trans
      ((((c₀.trans ℓ).trans c₀.symm).map φ.continuous).trans c.symm)))
    refine congrArg FundamentalGroup.fromPath ?_
    simp only [c', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.map_trans, Path.symm_symm, Path.map_symm,
      Path.trans_symm]
  replace hval : δ (regularTraceFunction _ (Ψ ((loops g).x k)⁻¹)) = κ •
      (regularTraceFunction _ (Ψ ((loops g).x k)⁻¹ * Ψ ((loops g).s k)) -
        regularTraceFunction _ (Ψ ((loops g).x k)⁻¹ * (Ψ ((loops g).s k))⁻¹)) := by
    rw [← hca, ← hcb, ← hclass, ← hclass]
    exact hval
  have hconj : ∀ u v : FundamentalGroup F x, regularTraceFunction _ (u * v * u⁻¹) =
      regularTraceFunction _ v := fun u v => by
    rw [regularTraceFunction_mul_comm, inv_mul_cancel_left]
  refine ⟨δ, D, -κ, neg_ne_zero.2 hκ, fun b a => ?_, hmul, fun w hw => ?_, ?_⟩
  · rw [hmul, show D (Ch (e.symm b)) = f (δ b) from hδ b]
    rfl
  · -- loops that miss the curve
    have hw' : w ∈ (arcComplementHom g true k.2).range.map Ψ := by
      refine (Subgroup.closure_le _).2 ?_ hw
      rintro _ (⟨l, rfl⟩ | ⟨l, hl, rfl⟩)
      · exact ⟨_, (standard_mem_range_arcComplement k.2 l).1, rfl⟩
      · exact ⟨_, (standard_mem_range_arcComplement k.2 l).2 fun h => hl (Fin.ext h), rfl⟩
    obtain ⟨_, ⟨w₀, rfl⟩, rfl⟩ := hw'
    have hclosed : IsClosed (arcCurve g true k.2).range :=
      ((arcCurve g true k.2).periodic.compact_of_continuous one_ne_zero
        (arcCurve g true k.2).contMDiff_toFun.continuous).isClosed
    let U : TopologicalSpace.Opens (Surface g) := ⟨_, hclosed.isOpen_compl⟩
    obtain ⟨d, hd, hdper, hdrep⟩ : ∃ d : ℝ → U, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ d ∧
        Function.Periodic d 1 ∧ LoopRepresents d w₀ :=
      Skein.exists_smooth_loopRepresents (M := U) (x₀ := ⟨base g, base_notMem_arcCurve k.2⟩) w₀
    let γc : C(ℝ, F) :=
      ⟨fun t => φ (d t : Surface g), φ.continuous.comp (continuous_subtype_val.comp hd.continuous)⟩
    have hrep : LoopRepresents γc (Ψ (arcComplementHom g true k.2 w₀)) :=
      (Skein.TwicePuncturedDisc.loopRepresents_map ⟨φ, φ.continuous⟩ rfl
        (Skein.TwicePuncturedDisc.loopRepresents_map ⟨Subtype.val, continuous_subtype_val⟩ rfl
          hdrep)).mulEquivOfPath c.symm
    let V : TopologicalSpace.Opens F := ⟨_, (γ'.periodic.compact_of_continuous one_ne_zero
      γ'.contMDiff_toFun.continuous).isClosed.isOpen_compl⟩
    have hU : ∀ t, γc t ∈ V := fun t => by
      rintro ⟨s, hs⟩
      exact (d t).2 (hγ.subset ⟨s, φ.injective hs⟩)
    have hsub := regularTraceFunction_mem_adjoin_simpleClosedCurve finrank_euclideanSpace_fin o x V
      γc (fun t => congrArg (fun z : U => φ (z : Surface g)) (hdper t)) hU hrep
    refine δ.eqOn_adjoin (D2 := 0) ?_ hsub
    rintro _ ⟨η₁, h, hη₁, hh, rfl⟩
    exact hδ.apply_of_disjoint hfinj he hCh (fun _ => rfl)
      (Set.disjoint_left.2 fun z hz hz' => hη₁ hz' hz) hh
  · set s := Ψ ((loops g).s k)
    set u := Ψ (prefixProd (loops g).x k)
    have hA : A k = u * s * u⁻¹ := by
      show Ψ (prefixProd (loops g).x k * (loops g).s k * (prefixProd (loops g).x k)⁻¹) = _
      rw [map_mul, map_mul, map_inv]
    have hB : B k = u * Ψ ((loops g).x k) * u⁻¹ := by
      show Ψ (prefixProd (loops g).x k * (loops g).x k * (prefixProd (loops g).x k)⁻¹) = _
      rw [map_mul, map_mul, map_inv]
    rw [map_inv, regularTraceFunction_inv] at hval
    rw [hA, hB, hconj, hval,
      show u * Ψ ((loops g).x k) * u⁻¹ * (u * s * u⁻¹) = u * (Ψ ((loops g).x k) * s) * u⁻¹ by group,
      show u * Ψ ((loops g).x k) * u⁻¹ * (u * s * u⁻¹)⁻¹ = u * (Ψ ((loops g).x k) * s⁻¹) * u⁻¹ by
        group, hconj, hconj]
    have e1 : regularTraceFunction _ ((Ψ ((loops g).x k))⁻¹ * s) =
        regularTraceFunction _ (Ψ ((loops g).x k) * s⁻¹) := by
      rw [← regularTraceFunction_inv, mul_inv_rev, inv_inv, regularTraceFunction_mul_comm]
    have e2 : regularTraceFunction _ ((Ψ ((loops g).x k))⁻¹ * s⁻¹) =
        regularTraceFunction _ (Ψ ((loops g).x k) * s) := by
      rw [← regularTraceFunction_inv, mul_inv_rev, inv_inv, inv_inv, regularTraceFunction_mul_comm]
    rw [e1, e2]
    module

end SkeinAlgebra

end Canon

end
