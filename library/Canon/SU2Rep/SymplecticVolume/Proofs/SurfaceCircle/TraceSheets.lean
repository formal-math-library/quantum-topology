/-
The trace identity at `A = -1` on the two sheets over a surface.
-/
import Canon.CyclicExpansion.Proofs.Existence.WindingLift
import Canon.Lemmas.Topology.CircleClass
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.TQFT.Circle
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.SheetTransport
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The trace identity on the two sheets

At `A = -1` a representation of the fundamental group gives the linear functional on the skein
module whose value on a link is the product of the negated traces. If a link in `X × S¹` is a
combination of lifts of curve systems, so is the product of its traces, and on the two sheets over
an irreducible representation of `π₁(X)` a lift winding `b` times has the traces of the curves
with the signs `1` and `(-1) ^ b`.

## Main results

* `ConjectureProofs.SymplecticVolume.prod_neg_trace_eq_sum`: the identity of a representation.
* `ConjectureProofs.SymplecticVolume.sheetIntegral_prod_neg_trace`: the sheet integral.
-/

open Matrix MeasureTheory
open scoped Manifold ContDiff LaurentPolynomial MatrixGroups Real

noncomputable section

namespace ConjectureProofs.SymplecticVolume

open SU2Rep

/-- The inclusion of `SU(2)` in `SL(2, ℂ)`. -/
def suToSL : specialUnitaryGroup (Fin 2) ℂ →* SL(2, ℂ) where
  toFun A := ⟨A.1, (mem_specialUnitaryGroup_iff.1 A.2).2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The trace on `SU(2)` is real: the trace of the inverse, the conjugate transpose, is the
same. -/
theorem slTrace_suToSL (A : specialUnitaryGroup (Fin 2) ℂ) :
    Canon.Skein.slTrace (suToSL A) = ((A.1.trace).re : ℂ) := by
  have h1 : (A⁻¹).1.trace = (starRingEnd ℂ) A.1.trace := by
    show (star A.1).trace = _
    rw [star_eq_conjTranspose, trace_conjTranspose]
    rfl
  have h2 : (A⁻¹).1.trace = A.1.trace := by
    have h := Canon.Skein.slTrace_inv (suToSL A)
    rw [← map_inv] at h
    exact h
  exact (Complex.conj_eq_iff_re.1 (h1.symm.trans h2)).symm

/-- The trace function as the trace in `SL(2, ℂ)`. -/
theorem slTrace_suToSL_apply {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (γ : Γ) :
    Canon.Skein.slTrace (suToSL (ρ γ)) = ((RepSpace.trace γ (RepSpace.mk ρ) : ℝ) : ℂ) :=
  slTrace_suToSL _

/-- The trace of the inverse of an element is the same. -/
theorem slTrace_suToSL_inv {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (γ : Γ) :
    Canon.Skein.slTrace (suToSL (ρ γ⁻¹)) = Canon.Skein.slTrace (suToSL (ρ γ)) := by
  rw [map_inv, map_inv, Canon.Skein.slTrace_inv]

/-! ### The fundamental group of the product with the circle -/

variable {X : Type} [TopologicalSpace X]

/-- The homomorphism induced by the inclusion of the fibre `x ↦ (x, 1)`. -/
def sliceHom (x₀ : X) : FundamentalGroup X x₀ →* FundamentalGroup (X × Circle) (x₀, 1) :=
  FundamentalGroup.map (FundamentalGroup.sliceLeft (1 : Circle)) x₀

/-- The fundamental group of `X × S¹` is that of `X` times the integers. -/
def circleProdEquiv (x₀ : X) :
    FundamentalGroup (X × Circle) (x₀, 1) ≃* FundamentalGroup X x₀ × Multiplicative ℤ :=
  (FundamentalGroup.prodMulEquiv x₀ 1).trans
    ((MulEquiv.refl _).prodCongr (Circle.fundamentalGroupEquiv 1))

/-- The first component is induced by the projection. -/
theorem circleProdEquiv_fst (x₀ : X) (γ : FundamentalGroup (X × Circle) (x₀, 1)) :
    (circleProdEquiv x₀ γ).1 = FundamentalGroup.map ContinuousMap.fst (x₀, (1 : Circle)) γ := rfl

/-- The fibre goes to the first factor. -/
theorem circleProdEquiv_comp_slice (x₀ : X) :
    (circleProdEquiv x₀).toMonoidHom.comp (sliceHom x₀) =
      MonoidHom.inl (FundamentalGroup X x₀) (Multiplicative ℤ) := by
  refine MonoidHom.ext fun α => ?_
  show (MulEquiv.refl _).prodCongr (Circle.fundamentalGroupEquiv 1)
    (FundamentalGroup.prodMulEquiv x₀ 1
      (FundamentalGroup.map (FundamentalGroup.sliceLeft (1 : Circle)) x₀ α)) = (α, 1)
  rw [FundamentalGroup.prodMulEquiv_map_inl]
  exact Prod.ext rfl (map_one (Circle.fundamentalGroupEquiv 1).toMonoidHom)

/-- An element represented by a closed curve has, as its winding, the growth of the angle over a
period. -/
theorem circleProdEquiv_snd {x₀ : X} {c : ℝ → X × Circle}
    {γ : FundamentalGroup (X × Circle) (x₀, 1)} (h : Canon.LoopRepresents c γ) {θ : ℝ → ℝ}
    (hθ : Continuous θ) {b : ℤ} (hb : θ 1 = θ 0 + b)
    (hc : ∀ t, (c t).2 = Circle.exp (2 * π * θ t)) :
    (circleProdEquiv x₀ γ).2 = Multiplicative.ofAdd b := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  set ℓ' : Path (c 0).2 (c 0).2 := ℓ.map continuous_snd with hℓ'
  set p' : Path (1 : Circle) (c 0).2 := p.map continuous_snd with hp'
  show Circle.fundamentalGroupEquiv 1 (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (((p.trans ℓ).trans p.symm).map continuous_snd))) = _
  have e : ((p.trans ℓ).trans p.symm).map continuous_snd = (p'.trans ℓ').trans p'.symm := by
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  rw [e]
  have hq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p'.trans ℓ').trans p'.symm)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p'.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ')) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
    simp only [FundamentalGroup.fromPath, FundamentalGroup.toPath,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [hq, Circle.fundamentalGroupEquiv_mulEquivOfPath,
    Circle.fundamentalGroupEquiv_apply_eq_iff ℓ' ⟨fun t => 2 * π * θ t, by fun_prop⟩
      (fun t => by
        show Circle.exp (2 * π * θ t) = (ℓ t).2
        rw [hℓ, hc]) b]
  show 2 * π * θ (1 : unitInterval) = 2 * π * θ (0 : unitInterval) + b * (2 * π)
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, hb]
  ring

/-- A continuous map carries represented elements to represented elements. -/
theorem loopRepresents_map {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) {x₀ : X} {c : ℝ → X}
    {γ : FundamentalGroup X x₀} (h : Canon.LoopRepresents c γ) :
    Canon.LoopRepresents (fun t => f (c t)) (FundamentalGroup.map f x₀ γ) := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  refine ⟨ℓ.map f.continuous, p.map f.continuous, fun t => congrArg f (hℓ t), ?_⟩
  rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans]
  rfl

/-! ### The identity -/

variable [T2Space X] [PathConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

open Canon Canon.Skein

/-- **The identity of a representation.** If a link is a combination at `A = -1` of other links,
so is, for every representation, the product of the negated traces. -/
theorem prod_neg_trace_eq_sum (o : ManifoldOrientation (𝓡 2) X) {x₀ : X}
    {L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} {m : ℕ} {a : Fin m → ℂ}
    {L' : Fin m → Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (hspan : Canon.SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ (-1) L =
      ∑ k, a k • Canon.SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ (-1) (L' k))
    (γ : Fin L.numComponents → FundamentalGroup (X × Circle) (x₀, 1))
    (hγ : ∀ i, LoopRepresents (L.curve i) (γ i) ∨ LoopRepresents (L.curve i) (γ i)⁻¹)
    (ρ : FundamentalGroup (X × Circle) (x₀, 1) →* specialUnitaryGroup (Fin 2) ℂ) :
    ((∏ i, -RepSpace.trace (γ i) (RepSpace.mk ρ) : ℝ) : ℂ) =
      ∑ k, a k * linkTrace (suToSL.comp ρ) (L' k) := by
  have key := congrArg (traceForm (suToSL.comp ρ) (o.prod TQFT.circleOrientation)) hspan
  rw [map_sum, traceForm_mk] at key
  simp only [map_smul, traceForm_mk, smul_eq_mul] at key
  rw [← key, linkTrace, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.ofReal_neg, ← slTrace_suToSL_apply]
  rcases hγ i with h | h
  · rw [← trace_eq_loopTrace (ρ := suToSL.comp ρ) (c := curveMap L i) h]
    rfl
  · rw [← trace_eq_loopTrace (ρ := suToSL.comp ρ) (c := curveMap L i) h]
    exact congrArg Neg.neg (slTrace_suToSL_inv ρ (γ i)).symm

/-- The classes over an irreducible class: the representation of the product which is `σ` on the
surface and sends the circle to the sign `ε`. -/
def sheetRep (x₀ : X) (ε : ℤˣ)
    (σ : FundamentalGroup X x₀ →* specialUnitaryGroup (Fin 2) ℂ) :
    FundamentalGroup (X × Circle) (x₀, 1) →* specialUnitaryGroup (Fin 2) ℂ :=
  (centralExtension ε σ).comp (circleProdEquiv x₀).toMonoidHom

omit [T2Space X] [PathConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] in
/-- The sum over the classes above an irreducible class has two terms. -/
theorem finsum_isRestriction_slice {x₀ : X}
    {σ : FundamentalGroup X x₀ →* specialUnitaryGroup (Fin 2) ℂ} (hσ : IsIrreducible σ)
    (F : RepSpace (FundamentalGroup (X × Circle) (x₀, 1)) → ℝ) :
    ∑ᶠ (y : RepSpace (FundamentalGroup (X × Circle) (x₀, 1)))
        (_ : RepSpace.IsRestriction
          (sliceHom x₀) y (RepSpace.mk σ)),
      F y = F (RepSpace.mk (sheetRep x₀ 1 σ)) + F (RepSpace.mk (sheetRep x₀ (-1) σ)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_repSpaceHomeomorph (circleProdEquiv x₀)
  have h := RepSpace.finsum_isRestriction_inl_eq_centralLift (x := RepSpace.mk σ) ⟨σ, rfl, hσ⟩
    (fun y => F (Ψ y))
  simp only [RepSpace.centralLift_mk, hΨ] at h
  refine Eq.trans ?_ h
  rw [← finsum_comp_equiv Ψ.toEquiv]
  refine finsum_congr fun y => ?_
  obtain ⟨ρ, rfl⟩ : ∃ ρ, RepSpace.mk ρ = y := Quotient.exists_rep y
  refine finsum_congr_Prop (propext ?_) fun _ => rfl
  show RepSpace.IsRestriction _ (Ψ (RepSpace.mk ρ)) _ ↔ _
  rw [hΨ]
  constructor
  · rintro ⟨ρ', h1, h2⟩
    refine ⟨ρ, rfl, Eq.trans ?_ h2⟩
    rw [← circleProdEquiv_comp_slice, ← MonoidHom.comp_assoc]
    obtain ⟨k, hk⟩ := Quotient.exact h1.symm
    exact Quotient.sound ⟨k, by rw [← hk]; rfl⟩
  · rintro ⟨ρ', h1, h2⟩
    refine ⟨ρ'.comp (circleProdEquiv x₀).toMonoidHom, (mk_comp_mulEquiv_inj _).2 h1, ?_⟩
    rw [MonoidHom.comp_assoc, circleProdEquiv_comp_slice]
    exact h2

/-- The trace of the central extension. -/
theorem slTrace_centralExtension {Γ : Type*} [Group Γ] (ε : ℤˣ)
    (σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (p : Γ × Multiplicative ℤ) :
    slTrace (suToSL (centralExtension ε σ p)) =
      ((ε ^ Multiplicative.toAdd p.2 : ℤˣ) : ℤ) * slTrace (suToSL (σ p.1)) := by
  rw [show p = (p.1, p.2) from rfl, centralExtension_apply]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [centralSign_one]
  · show (((σ p.1) * centralSign (-1) ^ Multiplicative.toAdd p.2).1).trace = _
    have hsq : centralSign (-1) * centralSign (-1) = 1 := Subtype.ext (by
      show (centralSign (-1)).1 * (centralSign (-1)).1 = _
      rw [coe_centralSign]; simp)
    rcases Int.even_or_odd (Multiplicative.toAdd p.2) with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [hn, ← two_mul, _root_.zpow_mul, zpow_two, hsq, _root_.one_zpow, mul_one, _root_.zpow_mul,
        show (-1 : ℤˣ) ^ (2 : ℤ) = 1 from by decide, _root_.one_zpow]
      simp [slTrace, suToSL]
      rfl
    · rw [hn, _root_.zpow_add_one, _root_.zpow_mul, zpow_two, hsq, _root_.one_zpow,
        one_mul, _root_.zpow_add_one, _root_.zpow_mul,
        show (-1 : ℤˣ) ^ (2 : ℤ) = 1 from by decide, _root_.one_zpow, one_mul]
      show ((σ p.1).1 * (centralSign (-1)).1).trace = _
      rw [coe_centralSign]
      simp [slTrace, suToSL]
      rfl

omit [T2Space X] in
/-- The value of a lift on a sheet: the traces of the curves, with the signs of the windings. -/
theorem linkTrace_sheetRep {x₀ : X} {C : CurveSystem X} {b : Fin C.numCurves → ℤ}
    {L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} (hL : C.IsLift b L)
    (η : Fin C.numCurves → FundamentalGroup X x₀)
    (hη : ∀ i, LoopRepresents (C.curve i) (η i) ∨ LoopRepresents (C.curve i) (η i)⁻¹)
    (ε : ℤˣ) (σ : FundamentalGroup X x₀ →* specialUnitaryGroup (Fin 2) ℂ) :
    linkTrace (suToSL.comp (sheetRep x₀ ε σ)) L =
      ((((ε : ℤ) : ℂ) ^ (∑ i, b i)) * (-1) ^ C.numCurves) *
        ((∏ i, RepSpace.trace (η i) (RepSpace.mk σ) : ℝ) : ℂ) := by
  obtain ⟨hn, θ, hθ, hθb, hband⟩ := hL
  have hcurve : ∀ i t, L.curve (Fin.cast hn.symm i) t =
      (C.curve i t, Circle.exp (2 * π * θ i t)) := fun i t =>
    congrArg Bundle.TotalSpace.proj (hband i t)
  have hone : ∀ i, loopTrace (suToSL.comp (sheetRep x₀ ε σ)) (curveMap L (Fin.cast hn.symm i)) =
      ((ε : ℤ) : ℂ) ^ b i * ((RepSpace.trace (η i) (RepSpace.mk σ) : ℝ) : ℂ) := by
    intro i
    obtain ⟨γ, hγ⟩ := exists_loopRepresents (curveMap L (Fin.cast hn.symm i))
      (isCircuit_curveMap L _).periodic (x₀, (1 : Circle))
    rw [← trace_eq_loopTrace hγ]
    show slTrace (suToSL (centralExtension ε σ (circleProdEquiv x₀ γ))) = _
    have hsnd := circleProdEquiv_snd hγ (hθ i).continuous
      (b := b i) (by simpa using hθb i 0) fun t => congrArg Prod.snd (hcurve i t)
    rw [slTrace_centralExtension, hsnd, circleProdEquiv_fst, toAdd_ofAdd]
    congr 1
    · rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · rcases Int.even_or_odd (b i) with he | he
        · simp [he.neg_one_zpow]
        · simp [he.neg_one_zpow]
    · let cX : C(ℝ, X) := ⟨C.curve i, (C.curve i).contMDiff_toFun.continuous⟩
      have h1 : LoopRepresents cX
          (FundamentalGroup.map ContinuousMap.fst (x₀, (1 : Circle)) γ) := by
        have h := loopRepresents_map (ContinuousMap.fst : C(X × Circle, X)) hγ
        rwa [show (fun t => ContinuousMap.fst (curveMap L (Fin.cast hn.symm i) t)) = cX from
          funext fun t => congrArg Prod.fst (hcurve i t)] at h
      have e1 := trace_eq_loopTrace (ρ := suToSL.comp σ) (c := cX) h1
      rw [← slTrace_suToSL_apply]
      refine e1.trans ?_
      rcases hη i with h | h
      · exact (trace_eq_loopTrace (ρ := suToSL.comp σ) (c := cX) h).symm
      · exact (trace_eq_loopTrace (ρ := suToSL.comp σ) (c := cX) h).symm.trans
          (slTrace_suToSL_inv σ (η i))
  rw [linkTrace, ← Fintype.prod_equiv (finCongr hn.symm)
    (fun i => -loopTrace (suToSL.comp (sheetRep x₀ ε σ)) (curveMap L (Fin.cast hn.symm i))) _
    fun i => rfl]
  simp only [hone]
  have hε : ((ε : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero ε)
  rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.card_univ, Fintype.card_fin,
    Complex.ofReal_prod]
  have hsum : ∀ t : Finset (Fin C.numCurves),
      ((ε : ℤ) : ℂ) ^ (∑ i ∈ t, b i) = ∏ i ∈ t, ((ε : ℤ) : ℂ) ^ b i := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hε, ih]
  rw [hsum]
  ring

/-- **The trace identity on the two sheets.** -/
theorem sheetIntegral_prod_neg_trace (o : ManifoldOrientation (𝓡 2) X) (g : ℕ) {x₀ : X}
    [MeasurableSpace (RepSpace (FundamentalGroup X x₀))]
    [BorelSpace (RepSpace (FundamentalGroup X x₀))]
    {L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} {m : ℕ} {a : Fin m → ℤ[T;T⁻¹]}
    {C : Fin m → CurveSystem X} {b : ∀ k, Fin (C k).numCurves → ℤ}
    {L' : Fin m → Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (hlift : ∀ k, (C k).IsLift (b k) (L' k))
    (hspan : Canon.SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ (-1) L =
      ∑ k, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1) (a k) •
        Canon.SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ (-1) (L' k))
    (γ : Fin L.numComponents → FundamentalGroup (X × Circle) (x₀, 1))
    (hγ : ∀ i, LoopRepresents (L.curve i) (γ i) ∨ LoopRepresents (L.curve i) (γ i)⁻¹)
    (η : ∀ k, Fin (C k).numCurves → FundamentalGroup X x₀)
    (hη : ∀ k c, LoopRepresents ((C k).curve c) (η k c) ∨
      LoopRepresents ((C k).curve c) (η k c)⁻¹)
    (hint : ∀ k, Integrable (fun x => ∏ c, RepSpace.trace (η k c) x)
      (liouvilleMeasure g (FundamentalGroup X x₀))) :
    ((RepSpace.sheetIntegral g (sliceHom x₀)
        (fun y => ∏ i, -RepSpace.trace (γ i) y) : ℝ) : ℂ) =
      ∑ k, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1) (a k) *
        (1 + (-1) ^ (∑ c, b k c)) * (-1) ^ (C k).numCurves *
          ((∫ x, ∏ c, RepSpace.trace (η k c) x ∂liouvilleMeasure g (FundamentalGroup X x₀) : ℝ)
            : ℂ) := by
  unfold RepSpace.sheetIntegral RepSpace.sheetIntegral.ofMeasure
  rw [← integral_complex_ofReal]
  simp only [← integral_complex_ofReal, ← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => ((hint k).ofReal).const_mul _]
  refine integral_congr_ae ?_
  filter_upwards [ae_liouvilleMeasure_mem_irreducibleLocus g (FundamentalGroup X x₀)] with x hx
  obtain ⟨σ, rfl, hσ⟩ := hx
  rw [finsum_isRestriction_slice hσ, Complex.ofReal_add,
    prod_neg_trace_eq_sum o hspan γ hγ, prod_neg_trace_eq_sum o hspan γ hγ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [linkTrace_sheetRep (hlift k) (η k) (hη k), linkTrace_sheetRep (hlift k) (η k) (hη k)]
  simp only [Units.val_one, Int.cast_one, _root_.one_zpow, Units.val_neg, Int.cast_neg]
  ring

end ConjectureProofs.SymplecticVolume

end
