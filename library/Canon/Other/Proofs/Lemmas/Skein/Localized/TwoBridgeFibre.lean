import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.HalfRelation
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Knot
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.Tube.Meridian
import Canon.Other.Proofs.Lemmas.Skein.LocalizedClassicalFibre

/-!
# The localised skein module of a two-bridge knot at `t = -1`

The meridian of a smooth tube about a knot is, as a free loop and up to direction, that of any
tube about it whose meridian some homomorphism to `ℤ` sends to one. A two-bridge knot `b(p, m)`
has two generators of its group with the trace of a meridian, and so its localised skein module
is spanned modulo `1 + t` by `(p + 1) / 2` elements, and by them if it is finitely generated.

## Main results

* `Canon.Knot.exists_loopTrace_meridianCurve_eq`
* `Canon.Knot.exists_twoBridgeGenerators`
* `Canon.Knot.exists_span_twoBridge`
* `Canon.Knot.span_copies_eq_top_twoBridge`
-/

noncomputable section

open Set Filter Topology IsLocalRing
open scoped Manifold ContDiff MatrixGroups Polynomial
open Canon.Skein Canon.CharacterVariety

set_option maxSynthPendingDepth 3

namespace Canon

open UnorientedVirtualTangleDiagram

/-- The closed curves that represent one element represent one element at every other base point
of its path component. -/
theorem LoopRepresents.exists_changeBasePoint {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (q : Path x₀ x₁) (g : FundamentalGroup X x₁) :
    ∃ g₀ : FundamentalGroup X x₀, ∀ γ : ℝ → X, LoopRepresents γ g → LoopRepresents γ g₀ := by
  obtain ⟨P, hP⟩ := Path.Homotopic.Quotient.mk_surjective g
  refine ⟨FundamentalGroup.fromPath (.mk ((q.trans P).trans q.symm)), ?_⟩
  rintro γ ⟨ℓ, p, hℓ, hg⟩
  refine ⟨ℓ, q.trans p, hℓ, congrArg FundamentalGroup.fromPath ?_⟩
  have h : Path.Homotopic.Quotient.mk P = Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm) :=
    hP.trans hg
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    h, Path.Homotopic.Quotient.trans_assoc]

namespace Knot

variable (K : Knot)

/-- For a tube about the knot whose meridian some homomorphism to `ℤ` sends to one, the meridian
of every smooth tube has the traces of that meridian. -/
theorem exists_loopTrace_meridianCurve_eq [PathConnectedSpace K.sphereComplement]
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hK : tubeCore τ = K.1.sphereImage)
    (deg : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* Multiplicative ℤ)
    (hdeg : deg hτ.meridianClass = Multiplicative.ofAdd 1) :
    ∃ (x₀ : K.sphereComplement) (e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃*
        FundamentalGroup K.sphereComplement x₀) (ι : C(↥(tubeCore τ)ᶜ, K.sphereComplement))
      (hι : ι (hτ.torusToCompl (1, 1)) = x₀),
      (∀ x, (ι x : SphereThree) = x) ∧ (∀ g, e g = FundamentalGroup.mapOfEq ι hι g) ∧
      ∀ {R : Type} [CommRing R] (ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, R))
        (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
        loopTrace ρ hf.meridianCurve = slTrace (ρ (e hτ.meridianClass)) := by
  let φ : ↥(tubeCore τ)ᶜ ≃ₜ K.sphereComplement :=
    Homeomorph.setCongr (show (tubeCore τ)ᶜ = (K.1.sphereImage)ᶜ by rw [hK])
  let g : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →*
      FundamentalGroup K.sphereComplement (φ (hτ.torusToCompl (1, 1))) :=
    FundamentalGroup.map ⟨φ, φ.continuous⟩ (hτ.torusToCompl (1, 1))
  let e := MulEquiv.ofBijective g (show Function.Bijective g from
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv φ.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _)
  refine ⟨_, e, ⟨φ, φ.continuous⟩, rfl, fun _ => rfl, fun x => ?_, fun {R} _ ρ f hf => ?_⟩
  · show g x = _
    rw [FundamentalGroup.mapOfEq_apply]
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  obtain ⟨F, hF, hτF⟩ := id hτ
  have hmem : ∀ w : ℂ, w ≠ 0 → F (1, w) ∈ K.sphereComplement := fun w hw h => by
    have h' : F (1, w) ∈ tubeCore τ := hK.symm ▸ h
    obtain ⟨z, hz⟩ := h'
    rw [Function.comp_apply, hτF] at hz
    exact hw (congrArg Prod.snd (hF.injective hz)).symm
  -- a circle about the knot inside the smooth tube that misses one of its meridian discs
  obtain ⟨z₁, hz₁⟩ : F (1, 0) ∈ range fun z => f (z, 0) := by
    rw [hf.2.2.2]
    exact hK ▸ ⟨(1 : Circle), (hτF (SolidTorus.core 1)).trans rfl⟩
  have hU : f '' {p : Circle × ℂ | p.1 ≠ -z₁} ∈ 𝓝 (F (1, 0)) := by
    rw [← hz₁]
    refine (hf.1.isOpenMap _ ?_).mem_nhds ⟨(z₁, 0), fun h => Circle.coe_ne_zero z₁ ?_, rfl⟩
    · exact isOpen_ne_fun continuous_fst continuous_const
    · have h2 : (z₁ : ℂ) = -(z₁ : ℂ) := congrArg Subtype.val h
      linear_combination h2 / 2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hF.continuous.comp (by fun_prop : Continuous fun w : ℂ => ((1 : Circle), w))).continuousAt
      |>.tendsto.eventually_mem hU)
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hσ : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpos : ∀ s, 0 < (1 - σ s) * (r / 2) + σ s := fun s => by
    have := hσ s
    rcases eq_or_lt_of_le this.1 with h | h <;> nlinarith
  let H : C(ℝ × ℝ, K.sphereComplement) :=
    ⟨fun x => ⟨F (1, (((1 - σ x.1) * (r / 2) + σ x.1 : ℝ) : ℂ) *
        (Circle.exp (2 * Real.pi * x.2) : ℂ)),
      hmem _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos x.1).ne') (Circle.coe_ne_zero _))⟩,
      (hF.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hH : ∀ s t, H (s, t + 1) = H (s, t) := fun s t => by
    refine Subtype.ext ?_
    show F _ = F _
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  let c : ℝ → C(ℝ, K.sphereComplement) := fun s => H.comp ⟨fun t => (s, t), by fun_prop⟩
  obtain ⟨k, hk⟩ := hf.exists_loopValue_eq_zpow (x₀ := φ (hτ.torusToCompl (1, 1))) (c := c 0)
    (fun t => hH 0 t) (z₀ := -z₁) fun t => by
      obtain ⟨q, hq, hqe⟩ := hball (y := ((r / 2 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ))
        (by rw [dist_zero_right, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith), mul_one]; linarith)
      refine ⟨q, hqe.trans ?_, hq⟩
      show _ = F _
      simp [σ]
  have hrep : LoopRepresents (c 1) (e hτ.meridianClass) := by
    set γ := (⟨φ, φ.continuous⟩ : C(↥(tubeCore τ)ᶜ, K.sphereComplement)).comp hτ.meridianLoop
    rw [show ⇑(c 1) = fun t : ℝ => γ (Circle.exp (2 * Real.pi * t)) from funext fun t => by
      refine Subtype.ext ?_
      show F _ = τ (SolidTorus.boundaryMap (1, _))
      rw [hτF]
      simp [σ, SolidTorus.boundaryMap]]
    exact LoopRepresents.of_curveClass γ
  have hτ' : IsLoopInvariant fun u : Multiplicative ℤ => u.toAdd.natAbs :=
    ⟨fun u v => by rw [mul_comm], fun u => by simp⟩
  have hhom := fun {G V : Type} [Group G]
      (ρ : FundamentalGroup K.sphereComplement (φ (hτ.torusToCompl (1, 1))) →* G) {τ' : G → V}
      (h : IsLoopInvariant τ') =>
    (h.value_eq_loopValue (ρ := ρ) hrep).trans ((h.loopValue_eq_of_homotopy H hH
      (c := c 0) (c' := c 1) (fun _ => rfl) (fun _ => rfl)).symm.trans (hk ρ h))
  have h1 := hhom (deg.comp e.symm.toMonoidHom) hτ'
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, hdeg] at h1
  simp only [toAdd_ofAdd, Int.natAbs_one, toAdd_zpow, smul_eq_mul, Int.natAbs_mul] at h1
  have h2 := hhom ρ isLoopInvariant_slTrace
  refine Eq.trans ?_ h2.symm
  rw [loopTrace]
  rcases Int.natAbs_eq_iff.1 (mul_eq_one.1 h1.symm).1 with rfl | rfl
  · rw [Nat.cast_one, zpow_one]
  · rw [Nat.cast_one, zpow_neg_one, slTrace_inv]

/-- A two-bridge knot has two generators of its group with the trace of a meridian, the trace of
whose product satisfies an equation of degree `(p + 1) / 2` with a leading coefficient that is
not zero in the character ring. -/
theorem exists_twoBridgeGenerators [PathConnectedSpace K.sphereComplement] {p : ℕ} {m : ℤ}
    (hp : 1 < p) (hodd : Odd p) (h : K.1.IsTwoBridgeOfType p m) :
    ∃ (x₀ : K.sphereComplement) (a b : FundamentalGroup K.sphereComplement x₀),
      Subgroup.closure {a, b} = ⊤ ∧
      (∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
        loopTrace (universalRepresentation (FundamentalGroup K.sphereComplement x₀))
          hf.meridianCurve = (traceElement (FundamentalGroup K.sphereComplement x₀) a).1) ∧
      traceElement _ b = traceElement _ a ∧
      ∃ P : ℂ[X][X], P.natDegree ≤ (p + 1) / 2 ∧ P.coeff ((p + 1) / 2) ≠ 0 ∧
        Polynomial.eval₂ (Polynomial.aeval (traceElement _ a)).toRingHom
          (traceElement _ (a * b)) P = 0 := by
  obtain ⟨l, hrep, hpair⟩ := h
  have hd : (continuedFractionPair l).2.natAbs = p := by
    rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings := by
    show 0 < (rationalTangleAux true l).numCrossings
    rw [numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
    intro h0
    have := (natAbs_continuedFractionPair_le_one l h0).2
    omega
  obtain ⟨D, x, hD, hiso, τ, hτ, -, -, hcore, e₁, hμ⟩ :=
    UnorientedDiagram.exists_tube_arcGen K.2 hrep hc
  obtain ⟨a, b, hrel, hconj, huniq, hexists⟩ :=
    LinkDiagram.exists_pair_of_denominatorClosure hD x hiso
  have hgen := closure_pair_eq_top hrel huniq hexists
  have hg : D.IsWirtingerLabelling fun _ => Multiplicative.ofAdd (1 : ℤ) :=
    ⟨fun _ => rfl, fun _ => rfl, fun c => by split_ifs <;> simp⟩
  obtain ⟨x₀, e₂, -, -, -, -, hmer⟩ := K.exists_loopTrace_meridianCurve_eq hτ hcore
    ((hg.hom fun _ => 1).comp e₁.toMonoidHom) (by
      obtain ⟨c, hc⟩ := isConj_iff.1 hμ
      have hv := congrArg (hg.hom fun _ => 1) hc
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at hv
      exact hv.trans (hg.hom_arcGen _ x))
  set e := e₁.symm.trans e₂
  set ρ := universalRepresentation (FundamentalGroup K.sphereComplement x₀)
  have htr : ∀ z ∈ ({a, b} : Set D.WirtingerGroup),
      (ρ (e z)).1.trace = (ρ (e₂ hτ.meridianClass)).1.trace := by
    intro z hz
    obtain ⟨d, hd'⟩ := isConj_iff.1 hμ
    have hx : (ρ (e (D.arcGen x))).1.trace = (ρ (e₂ hτ.meridianClass)).1.trace := by
      rw [← hd', map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, trace_conj_sl]
      simp [e]
    rcases hconj z hz with h | h <;> obtain ⟨c, hc⟩ := isConj_iff.1 h
    · rw [← hx, ← hc, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, trace_conj_sl]
    · have := congrArg (fun g => (ρ (e g)).1.trace) hc
      simp only [map_mul, map_inv, trace_conj_sl, trace_inv_sl] at this
      exact this.trans hx
  have hrel' : TwoBridgeRelation l (e a, e b) := by
    have h := map_pairEnds e.toMonoidHom true l (a, b)
    exact (congrFun h 3).symm.trans
      ((congrArg e.toMonoidHom hrel).trans ((map_inv _ _).trans (congrArg (·⁻¹) (congrFun h 0))))
  have hb : traceElement _ (e b) = traceElement _ (e a) :=
    Subtype.ext ((htr b (.inr rfl)).trans (htr a (.inl rfl)).symm)
  obtain ⟨P, hP, hPc, hPzero⟩ := exists_halfRelation_characterRing (hd ▸ hodd) hrel' hb
  rw [hd] at hP hPc
  refine ⟨x₀, e a, e b, ?_, fun f hf => (hmer _ f hf).trans (htr a (.inl rfl)).symm, hb,
    P, hP, hPc, hPzero⟩
  have hmap := MonoidHom.map_closure e.toMonoidHom ({a, b} : Set D.WirtingerGroup)
  rw [hgen, Subgroup.map_top_of_surjective _ e.surjective, Set.image_pair] at hmap
  exact hmap.symm

-- The quotient of the tensor product makes instance unification slow.
set_option maxHeartbeats 800000 in
/-- The localised skein module of a two-bridge knot `b(p, m)` is spanned modulo `1 + t` by
`(p + 1) / 2` elements, and by them if it is finitely generated. -/
theorem exists_span_twoBridge {p : ℕ} {m : ℤ} (hp : 1 < p) (hodd : Odd p)
    (h : K.1.IsTwoBridgeOfType p m) :
    ∃ u : Fin ((p + 1) / 2) → K.LocalizedSkeinModule,
      Submodule.span LocalizedMeridianRing (range u) ⊔ maximalIdeal LocalizedMeridianRing • ⊤ = ⊤ ∧
      (Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule →
        Submodule.span LocalizedMeridianRing (range u) = ⊤) := by
  have : PathConnectedSpace K.sphereComplement := K.1.pathConnectedSpace_compl_sphereImage
  obtain ⟨x₀, a, b, hgen, ha, hb, P, hP, hPc, hPab⟩ := K.exists_twoBridgeGenerators hp hodd h
  exact K.exists_span_eq_top hgen ha hb hP hPc hPab

-- The quotient of the tensor product makes instance unification slow.
set_option maxHeartbeats 800000 in
/-- If the classes of links of `k` components in the free class of one element span a finitely
generated localised skein module of a two-bridge knot `b(p, m)`, those with `k < (p + 1) / 2`
span it. -/
theorem span_copies_eq_top_twoBridge [Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule]
    {p : ℕ} {m : ℤ} (hp : 1 < p) (hodd : Odd p) (h : K.1.IsTwoBridgeOfType p m)
    {x₁ : K.sphereComplement} {g : FundamentalGroup K.sphereComplement x₁}
    (Y : ℕ → FramedLink (𝓡 3) K.sphereComplement)
    (hY : ∀ k, (Y k).numComponents = k ∧ ∀ i, LoopRepresents ((Y k).curve i) g)
    (hspan : Submodule.span LocalizedMeridianRing (range fun k => K.localizedClass (Y k)) = ⊤) :
    Submodule.span LocalizedMeridianRing
      (range fun k : Fin ((p + 1) / 2) => K.localizedClass (Y k)) = ⊤ := by
  have : PathConnectedSpace K.sphereComplement := K.1.pathConnectedSpace_compl_sphereImage
  obtain ⟨x₀, a, b, hgen, ha, hb, P, hP, hPc, hPab⟩ := K.exists_twoBridgeGenerators hp hodd h
  obtain ⟨g₀, hg₀⟩ := LoopRepresents.exists_changeBasePoint
    (PathConnectedSpace.somePath x₀ x₁) g
  exact K.span_copies_eq_top hgen ha hb hP hPc hPab Y
    (fun k => ⟨(hY k).1, fun i => hg₀ _ ((hY k).2 i)⟩) hspan

end Knot

end Canon

end
