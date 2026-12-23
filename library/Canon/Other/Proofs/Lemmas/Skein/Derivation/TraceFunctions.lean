import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.PointDerivation
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SignTwist
import Canon.Other.Proofs.Lemmas.Skein.Derivation.CrossingBracket
import Canon.Other.Proofs.Lemmas.Skein.Curve.CrossingTorus
import Canon.Other.Proofs.Lemmas.Skein.ThreadedSkein

/-!
# The derivation of a threaded curve on trace functions

Where the Chebyshev–Frobenius map is an isomorphism onto the centre, the derivation of a threaded
curve comes from a derivation of the coordinate ring of the character variety. It kills the traces
of curves that miss the curve, and at a curve that crosses once it is a non-zero multiple of the
difference of the traces of the two resolutions.

## Main results

* `SkeinAlgebra.exists_traceDerivation`: the derivation of the coordinate ring;
* `SkeinAlgebra.IsTraceDerivation.apply_of_disjoint`: its value at a disjoint curve;
* `SkeinAlgebra.IsTraceDerivation.exists_apply_of_transverse`: its value at a crossing curve.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Polynomial

namespace Canon.SkeinAlgebra

open CharacterVariety

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {N : ℕ} {ζ : ℂˣ}
  (hζN : (ζ : ℂ) ^ N = 1) [Module.Free (DualNumber ℂ) (SkeinAlgebra o (DualNumber ℂ) (dualUnit ζ))]
  {x : F} (f : coordinateRing (FundamentalGroup F x) →ₐ[ℂ] SkeinAlgebra o ℂ ζ)

/-- A derivation of the coordinate ring that `f` carries to the derivation of the curve `γ`. -/
def IsTraceDerivation (γ : SimpleClosedCurve (𝓡 2) F)
    (δ : Derivation ℂ (coordinateRing (FundamentalGroup F x))
      (coordinateRing (FundamentalGroup F x))) : Prop :=
  ∀ b, curveDerivation finrank_euclideanSpace_fin hζN γ (f b) = f (δ b)

variable {hζN f}

/-- A central embedding onto the centre carries the derivation of every curve. -/
theorem exists_traceDerivation (hinj : Function.Injective f)
    (hrange : f.range = Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ))
    (γ : SimpleClosedCurve (𝓡 2) F) : ∃ δ, IsTraceDerivation hζN f γ δ := by
  set D := curveDerivation (o := o) finrank_euclideanSpace_fin hζN γ
  have hDmul : ∀ a b, D (a * b) = D a * b + a * D b := fun a b =>
    IsFirstOrderExtension.derivation_mul _ _ a b
  have hc : ∀ b (a : SkeinAlgebra o ℂ ζ), Commute (f b) a := fun b a =>
    (Subalgebra.mem_center_iff.1 (hrange ▸ f.mem_range_self b) a).symm
  have hD : ∀ b, D (f b) ∈ f.range := fun b => by
    rw [hrange, Subalgebra.mem_center_iff]
    exact fun a => (IsFirstOrderExtension.commute_derivation _ _ (hc b) a).symm.eq
  choose δ hδ' using hD
  have hδ : ∀ b, f (δ b) = D (f b) := hδ'
  refine ⟨Derivation.mk'
    { toFun := δ
      map_add' := fun a b => hinj (by
        rw [map_add, hδ, hδ, hδ, map_add, map_add])
      map_smul' := fun r a => hinj (by
        rw [RingHom.id_apply, map_smul, hδ, hδ, map_smul, curveDerivation_smul]) }
    fun a b => hinj (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      rw [map_add, map_mul, map_mul, hδ, hδ, hδ, map_mul, hDmul, (hc b (D (f a))).eq,
        add_comm (f a * D (f b))]), fun b => (hδ b).symm⟩

namespace IsTraceDerivation

variable {γ : SimpleClosedCurve (𝓡 2) F}
  {δ : Derivation ℂ (coordinateRing (FundamentalGroup F x))
    (coordinateRing (FundamentalGroup F x))}
  {e : SkeinAlgebra o ℂ (1 : ℂˣ) ≃ₐ[ℂ] coordinateRing (FundamentalGroup F x)}
  {Ch : SkeinAlgebra o ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ}

/-- The derivation kills the trace of a loop that misses the curve. -/
theorem apply_of_disjoint (h : IsTraceDerivation hζN f γ δ) (hinj : Function.Injective f)
    (he : IsTraceHom x e.toAlgHom) (hCh : IsChebyshevThreading N Ch)
    (hf : ∀ b, f b = Ch (e.symm b)) {η : SimpleClosedCurve (𝓡 2) F}
    (hd : Disjoint γ.range η.range) {a : FundamentalGroup F x} (ha : LoopRepresents η a) :
    δ (regularTraceFunction _ a) = 0 := by
  obtain ⟨s, hs, es⟩ := exists_sign_skein he η ha
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hzero : curveDerivation finrank_euclideanSpace_fin hζN γ
      (aeval (η.skein o ℂ ζ) (Chebyshev.C ℂ (N : ℤ))) = 0 := by
    rw [← reduction_aeval_chebyshev]
    refine IsFirstOrderExtension.derivation_map_eq_zero _ _ ?_
    have hcomm := commute_mk_flatLift o (DualNumber ℂ) (dualUnit ζ) hd
    refine Polynomial.induction_on' (motive := fun p => Commute (aeval (γ.skein o _ (dualUnit ζ)) p)
      (aeval (η.skein o (DualNumber ℂ) (dualUnit ζ)) (Chebyshev.C (DualNumber ℂ) (N : ℤ)))) _
      (fun p q hp hq => by rw [map_add]; exact hp.add_left hq) fun n r => ?_
    rw [aeval_monomial]
    refine (Algebra.commute_algebraMap_left r _).mul_left (Commute.pow_left ?_ n)
    exact Polynomial.induction_on' (motive := fun q => Commute (γ.skein o _ (dualUnit ζ))
      (aeval (η.skein o (DualNumber ℂ) (dualUnit ζ)) q)) _
      (fun p q hp hq => by rw [map_add]; exact hp.add_right hq) fun m s => by
        rw [aeval_monomial]
        exact (Algebra.commute_algebraMap_right s _).mul_right (hcomm.pow_right m)
  refine hinj (smul_right_injective _ hs0 ?_)
  show s • f _ = s • f 0
  rw [map_zero, smul_zero, ← h, ← curveDerivation_smul, ← map_smul,
    show s • regularTraceFunction _ a = e (η.skein o ℂ 1) from es.symm, hf, e.symm_apply_apply,
    hCh η]
  exact hzero

/-- At a loop that crosses the curve once transversely the derivation gives a non-zero multiple
of the difference of the traces of the two resolutions. -/
theorem exists_apply_of_transverse (h : IsTraceDerivation hζN f γ δ) (hinj : Function.Injective f)
    (he : IsTraceHom x e.toAlgHom) (hCh : IsChebyshevThreading N Ch)
    (hf : ∀ b, f b = Ch (e.symm b)) (hN : 0 < N) (hζ : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N)
    {η : SimpleClosedCurve (𝓡 2) F} (h0 : γ 0 = η 0) (ht : γ.IsTransverse η)
    (h1 : ∀ s t, γ s = η t → ∃ m : ℤ, s = m) (c : Path x (γ 0))
    (la : Path (γ 0) (γ 0)) (hla : ∀ t : I, la t = γ t)
    (lb : Path (γ 0) (γ 0)) (hlb : ∀ t : I, lb t = η t) :
    let a := FundamentalGroup.fromPath (.mk ((c.trans la).trans c.symm))
    let b := FundamentalGroup.fromPath (.mk ((c.trans lb).trans c.symm))
    ∃ κ : ℂ, κ ≠ 0 ∧ δ (regularTraceFunction _ b) =
      κ • (regularTraceFunction _ (b * a) - regularTraceFunction _ (b * a⁻¹)) := by
  intro a b
  obtain ⟨Φ, hΦ, hΦinj, ho, hx₁, hx₂⟩ :=
    Skein.Torus.exists_embedding_of_transverse o h0 ht h1
  let φ : C(Skein.Torus.punctured, F) := ⟨Φ, hΦ.continuous⟩
  have hφ : φ Skein.Torus.crossingPoint = γ 0 := hx₁ 0
  let hom := (FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm).toMonoidHom.comp
    (FundamentalGroup.mapOfEq φ hφ)
  have hh : ∀ (d : ℝ → Skein.Torus.punctured) g, LoopRepresents d g →
      LoopRepresents (Φ ∘ d) (hom g) := fun d g hg =>
    (Skein.TwicePuncturedDisc.loopRepresents_map φ hφ hg).mulEquivOfPath c.symm
  obtain ⟨κ, hκ, key⟩ := exists_curveDerivation_trace_eq finrank_euclideanSpace_fin hN hζ hζN he
    hCh hΦ hΦinj ho (γ := γ) (by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← Set.range_comp]
      exact congrArg Set.range (funext hx₁)) hom hh
  -- the classes at the crossing
  have hclass : ∀ (ℓ : Path Skein.Torus.crossingPoint Skein.Torus.crossingPoint)
      (m : Path (γ 0) (γ 0)), (∀ t, Φ (ℓ t) = m t) →
      hom (FundamentalGroup.fromPath (.mk ℓ)) =
        FundamentalGroup.fromPath (.mk ((c.trans m).trans c.symm)) := by
    intro ℓ m hm
    show FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm
      (FundamentalGroup.mapOfEq φ hφ (FundamentalGroup.fromPath (.mk ℓ))) = _
    rw [FundamentalGroup.mapOfEq_apply]
    show FundamentalGroup.fromPath (.mk (c.symm.symm.trans
      (((ℓ.map φ.continuous).cast hφ.symm hφ.symm).trans c.symm))) = _
    refine congrArg FundamentalGroup.fromPath ?_
    rw [show (ℓ.map φ.continuous).cast hφ.symm hφ.symm = m from Path.ext (funext hm), Path.symm_symm]
    exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_assoc _ _ _).symm
  have ha : hom Skein.Torus.longitudeClass = a := hclass _ la fun t => (hx₁ t).trans (hla t).symm
  have hb : hom Skein.Torus.meridianClass = b ∨ hom Skein.Torus.meridianClass = b⁻¹ := by
    rcases hx₂ with hp | hp
    · exact Or.inl (hclass _ lb fun t => (hp t).trans (hlb t).symm)
    · refine Or.inr ?_
      rw [Skein.Torus.meridianClass, hclass _ lb.symm fun t => (hp t).trans (by
        show η (-(t : ℝ)) = lb (unitInterval.symm t)
        rw [hlb, unitInterval.coe_symm_eq]
        exact (η.periodic (-(t : ℝ))).symm.trans (congrArg η (by ring)))]
      · show _ = FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk ((c.trans lb).trans c.symm)).symm)
        refine congrArg FundamentalGroup.fromPath ?_
        rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.trans_symm, Path.symm_symm]
        simp [Path.Homotopic.Quotient.trans_assoc]
  rw [ha] at key
  rw [← hf, ← hf, h, ← map_smul f] at key
  have key' := hinj key
  open Tangent in
  rcases hb with hb | hb <;> rw [hb] at key'
  · refine ⟨κ, hκ, key'.trans ?_⟩
    rw [← regularTraceFunction_inv (b⁻¹ * a), mul_inv_rev, inv_inv,
      regularTraceFunction_mul_comm a⁻¹ b]
  · refine ⟨-κ, neg_ne_zero.2 hκ, ?_⟩
    rw [regularTraceFunction_inv, inv_inv] at key'
    rw [key', ← regularTraceFunction_inv (b⁻¹ * a), mul_inv_rev, inv_inv,
      regularTraceFunction_mul_comm a⁻¹ b]
    module

end IsTraceDerivation

end Canon.SkeinAlgebra

end
