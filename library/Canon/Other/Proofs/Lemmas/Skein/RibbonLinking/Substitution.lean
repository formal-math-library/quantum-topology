import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.SelfLinking
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.DrawingCrossings
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution

/-!
# Self-linking under substitution

A substitution changes neither the curves of the flow nor their multiplicities when the degrees
are pulled back along it: balance, self-linking and the exponent of a diagram are kept.

## Main statements

* `Canon.Skein.RibbonLinking.isBalanced_substitute`
* `Canon.Skein.RibbonLinking.selfLinking_substitute`
* `Canon.Skein.RibbonLinking.sliceExponent_mapColours`
-/

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle

universe u u' v v'

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (f : κ → κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f id)) (t.map (Prod.map f id)))
  (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V) (deg : κ' → ℤ)

/-- The weight at a place of a substituted label. -/
lemma outWeight_mapColours (l : CouponLabel κ Coupon) (p : l.Port) :
    outWeight deg (l.mapColours f g) (l.portEquiv f (g l.box) p) = outWeight (deg ∘ f) l p := by
  rw [outWeight, outWeight, CouponLabel.arrives_portEquiv, CouponLabel.portEnd_portEquiv]
  rfl

/-- Substitution keeps balance. -/
theorem isBalanced_substitute :
    IsBalanced (T.substitute f g).1 deg ↔ IsBalanced T.1 (deg ∘ f) := by
  refine forall_congr' fun (c : Fin T.1.numCoupons) => Eq.congr_left ?_
  show ∑ q, outWeight deg ((T.1.label c).mapColours f g) q = _
  exact ((((T.1.label c).portEquiv f (g (T.1.label c).box)).sum_comp _).symm).trans
    (Finset.sum_congr rfl fun p _ => outWeight_mapColours f g deg (T.1.label c) p)

/-- The flow of a substituted graph is that of the graph. -/
lemma flowChain_substitute :
    (ownPlacement (T.substitute f g).1).flowChain deg =
      (ownPlacement T.1).flowChain (deg ∘ f) := by
  let e : FlowPiece T.1 ≃ FlowPiece (T.substitute f g).1 := (Equiv.refl _).sumCongr
    (Equiv.sigmaCongrRight fun c => (T.1.label c).portEquiv f (g (T.1.label c).box))
  simp only [Placement.flowChain, family]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl ?_
  rintro ((i | i) | ⟨c, p⟩) -
  · rfl
  · rfl
  · refine congrArg₂ Finsupp.single (funext fun s => ?_) (outWeight_mapColours f g deg _ p)
    show T.1.coupon c (spoke (((T.1.label c).mapColours f g).portPoint
      ((T.1.label c).portEquiv f (g (T.1.label c).box) p)) (flat s)) = _
    rw [CouponLabel.portPoint_portEquiv]
    rfl

/-- Substitution keeps the self-linking. -/
theorem selfLinking_substitute (hbal : IsBalanced T.1 (deg ∘ f)) :
    selfLinking deg (T.substitute f g).1 = selfLinking (deg ∘ f) T.1 := by
  obtain ⟨N, hN, hpos⟩ := (constFamily (T := T.1)).exists_positiveField T.2
  let Ψ : ℝ → V → V := fun ε x => x + ε • N 0 x
  have hderiv : ∀ x, deriv (fun η => Ψ η x) 0 = N 0 x := fun x =>
    ((((hasDerivAt_id (0 : ℝ)).smul_const (N 0 x)).const_add x).congr_deriv (one_smul ℝ _)).deriv
  have hsm : ContDiff ℝ 1 (Function.uncurry Ψ) := contDiff_snd.add
    (contDiff_fst.smul ((hN.of_le (by simp)).comp (contDiff_const.prodMk contDiff_snd)))
  have h0 : ∀ x, Ψ 0 x = x := fun x => by simp [Ψ]
  have hP := hpos 0 (left_mem_Icc.2 zero_le_one)
  have hΨ : (ownPlacement T.1).IsPushOff Ψ := ⟨hsm, h0, by simp only [hderiv]; exact hP⟩
  have hΨ' : (ownPlacement (T.substitute f g).1).IsPushOff Ψ :=
    ⟨hsm, h0, ⟨hΨ.positive.core, hΨ.positive.square⟩⟩
  obtain ⟨ε, e₁, e₂⟩ := ((selfLinking_spec deg (T := (T.substitute f g).1)
    (T.substitute f g).2 ((isBalanced_substitute f g T deg).2 hbal) hΨ').and
    (selfLinking_spec (deg ∘ f) T.2 hbal hΨ)).exists
  rw [← e₁, ← e₂, Placement.pushedPairing, Placement.pushedPairing, flowChain_substitute]

/-- The exponent of a slice under substitution. -/
theorem sliceExponent_mapColours (x : SlicedTangle.Slice κ Coupon) :
    sliceExponent deg (x.mapColours f g) = sliceExponent (deg ∘ f) x := by
  obtain ⟨l, gen, r⟩ := x
  cases gen <;> rfl

end Canon.Skein.RibbonLinking

end
