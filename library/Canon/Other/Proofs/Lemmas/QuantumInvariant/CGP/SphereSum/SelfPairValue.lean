import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Presentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BundleHom
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CouponSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.FusionConstant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfModified
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumBase
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumCut
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfValue

/-!
# The value across a self-sum along the sphere of a pair

A window reading of the self-sum has the two balls in one column of a surgery presentation; the
column encircled once gives the value of the sum, and cut in the middle the value of the triple
with the two coupons, which is then a multiple of the trace of their composite.

## Main results

* `Canon.ColouredTriple.IsSelfSum.value_pair`
-/

noncomputable section

open CategoryTheory Set Function Metric
open scoped Real Manifold ContDiff RealInnerProductSpace

namespace Canon.ColouredTriple

open CircleSurgery Skein Skein.RibbonTangle UnrolledWeightModule ModifiedTraceConstruction

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {a : ℂ}

/-- **A self-sum along the sphere of a pair.** If `Y` shows `f` and `g` in the two balls and
`X` is its self-sum along the row of `V_a` and its dual, the value of `Y` is `η λ` times the
trace of `f ≫ g` times that of `X`. -/
theorem IsSelfSum.value_pair (ha : a ∈ typicalParameters r) {X Y : ColouredTriple r}
    {ψ₁ ψ₂ : E3 → Y.manifold.carrier} {e : Y.manifold.carrier → X.manifold.carrier}
    {x : Fin [(highestWeightModule r a, false), (highestWeightModule r a, true)].length → ℝ}
    {f : CouponColour (UnrolledWeightModule r)
      [(highestWeightModule r a, false), (highestWeightModule r a, true)] []}
    {g : CouponColour (UnrolledWeightModule r) []
      [(highestWeightModule r a, false), (highestWeightModule r a, true)]}
    (h : X.IsSelfSum Y ψ₁ ψ₂ e [(highestWeightModule r a, false), (highestWeightModule r a, true)]
        x)
    (h₁ : (RibbonPicture.ofGraph Y.graph).restrict (ψ₁ '' closedBall 0 4) =
      (couponPicture ⟨_, [], f⟩).map ψ₁)
    (h₂ : (RibbonPicture.ofGraph Y.graph).restrict (ψ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], _, g⟩).map ψ₂)
    {v w : ℂ} (hv : X.IsExtendedCGPInvariant v) (hw : Y.IsExtendedCGPInvariant w)
    (hS0 : rightIdealGeneratedBy (idealGenerator r) (endsObject id
      [(highestWeightModule r a, false), (highestWeightModule r a, true)])) :
    w = cgpEta r * cgpLambda r * typicalTrace r _ hS0 (f ≫ g) * v := by
  have hproj : Projective (highestWeightModule r a) := projective_of_iso_typical ha (Iso.refl _)
  set l : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
    ⟨[(highestWeightModule r a, false), (highestWeightModule r a, true)], [], f⟩
  obtain ⟨d, hd, hn, hcol, c, hc, hdir⟩ := exists_mem_couponPicture l (.inl ⟨0, by simp [l]⟩)
    (R := 4) ⟨by norm_num, le_rfl⟩
  obtain ⟨G, hG, θ, G', hG', θ', hs, hX', hY', -, hωX, hωY, hU, hvX, hwY, χ, μ, hχ, hχi, hχd, hax,
    hμ, hμS⟩ := h.exists_modified hv.2.1.1 hw.2.1.1 (h.exists_strand_off h₁
      (fun q hq => by obtain ⟨_, _, _, _, _, _, rfl⟩ := hq; rfl)
      (fun k hk q => by obtain rfl := mem_singleton_iff.1 hk; exact norm_radialCoupon_lt q.2)
      ⟨d, hd, by rw [hcol]; exact hproj, hn, by
        rw [hdir, inner_smul_right, real_inner_self_eq_norm_sq, hn]
        exact mul_ne_zero hc (by norm_num)⟩)
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hclass, hk₁, hk₂⟩ :=
    hs.exists_pieceCharts (fun X hc _ => X.exists_surgery_isReadBy hc) hw.1 hY' hωY
  obtain ⟨A, L', U, hap, hn, τ', ψ', σ', G₀, g₀, hU', hLc, ⟨hτ', hg', hp', hn'⟩,
    ⟨hR, hGP, hgI⟩, ⟨hcoreX, hpole⟩, -, hwin, E, F, hF, rfl, hE, -, hσU, hA, hfr⟩ :=
    hs.exists_windowReading hg hτ hk₁ hk₂ hcore hclass hχ hχi hχd hax hμ hμS
  have hL' : L'.toLink.image ⊆ windowMap '' {v ∈ range boxShell | 3 < ‖v‖} := fun z hz => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    exact ⟨_, (hLc i s).2, (hLc i s).1.symm⟩
  have hLbox : L'.toLink.image ⊆ range boxSpace := fun z hz => by
    obtain ⟨_, ⟨⟨y, rfl⟩, -⟩, rfl⟩ := hL' hz
    exact ⟨y, (windowMap_boxShell y).symm⟩
  have hS := disjoint_window_sphere (φ₁ := ψ₁) (e := e) hg' hF hU'.1 hU'.2.1 hL'
    (fun k s => (hσU k s).2) fun v hv => by
      have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 (by linarith)
      rw [(hE v (by linarith) (by linarith [seven_lt_exp_two_pi])
        fun hm => (hk₁ v hv4).1 (mem_image_of_mem _ hm)).2, (hk₁ v hv4).2]
  obtain ⟨P₀, hP₀, -⟩ := hs.row
  obtain ⟨φ, hφ, hφ', hφx⟩ := exists_columnPlaces hP₀.strictMono
  have hwin' : ∀ v ∈ range boxShell, ‖v‖ ≤ 3 → _ := fun v hv h3 => (hwin v hv h3).2
  obtain ⟨B, G₁, ΩL, W, k, μU, γ, -, hmem, hgerm, hG₁, hrow, hΩL, hdisj, hW, -, -, hγ, -, hval⟩ :=
    hs.exists_columnFunctional ⟨_, List.mem_cons_self, hproj⟩ hφ hφ' hφx hU' hLbox hτ' hg' hR
      hGP hgI hcoreX hpole hwin' hS
  obtain ⟨P, hP, hPX⟩ := exists_isDrawing_id_of_windowReading (X := ⟨X.manifold, G', hG', θ'⟩)
      (e := e) (φ₁ := ψ₁) hφ hφ' hg' hR hGP hwin' hmem hgerm hG₁ hrow
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective (θ' (loopHomologyClass γ))
  have hα' : ∀ n : ℤ, α ≠ n := fun n hn =>
    notMem_integralDegrees.1 (hγ.symm ▸ hgI _ : θ' (loopHomologyClass γ) ∉ integralDegrees) n
      (by rw [← hα, hn])
  have hv' := eq_encircled_of_columnFunctional (X := ⟨X.manifold, G', hG', θ'⟩) hP hPX hval
    (fun c _ => rfl) hα.symm hα' (hvX v hv)
  have hw' := hwY w hw
  have h₁' : (RibbonPicture.ofGraph G).restrict (ψ₁ '' closedBall 0 4) =
      (couponPicture ⟨_, [], f⟩).map ψ₁ := (hU _ subset_union_left).trans h₁
  have h₂' : (RibbonPicture.ofGraph G).restrict (ψ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], _, g⟩).map ψ₂ := (hU _ subset_union_right).trans h₂
  have ht : ∃ e ∈ [(highestWeightModule r a, false), (highestWeightModule r a, true)],
      Projective e.1 := ⟨_, List.mem_cons_self, hproj⟩
  obtain ⟨hd₁, hc₁, hexit₁, -⟩ := couponPicture_conditions ht
    (⟨_, [], f⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r))) fun e he => by
      obtain ⟨j, rfl⟩ := List.get_of_mem he
      exact ⟨.inl j, rfl⟩
  obtain ⟨hd₂, hc₂, hexit₂, -⟩ := couponPicture_conditions ht
    (⟨[], _, g⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r))) fun e he => by
      obtain ⟨j, rfl⟩ := List.get_of_mem he
      exact ⟨.inr j, rfl⟩
  obtain ⟨T, hT, hin, hout⟩ :=
    hs.exists_unitGraph hw.1 hY' hd₁ hd₂ hc₁ hc₂ hexit₁ hexit₂ h₁' h₂'
  obtain ⟨d₁, d₂, G₄, hoff, hdraw, hlow, hhigh, hw4, hcal⟩ :=
    hs.exists_cutValue ht h₁' h₂' hd₁ hd₂ hc₁ hc₂ hφ hφ' hφx hg hτ hk₁ hk₂ hcore hn hU' hLc hfr
      hg' hR hGP hgI hcoreX hwin' hF rfl hE (fun k s => hσU k s) hA hmem hgerm hG₁ hrow hΩL hdisj
      hT hin hout hS0
  have hN : w = (deltaPlus r ^ (L'.join U hap).sigmaPos *
      deltaMinus r ^ (L'.join U hap).sigmaNeg)⁻¹ *
      W ((d₁.eval id fun _ _ g => g) ≫ d₂.eval id fun _ _ g => g) := by
    rw [hw4 w hw', SpatialFramedLink.normalizedValue, hp', hn', div_eq_inv_mul]
    exact congrArg _ ((hW G₄ (d₁.comp d₂) hoff hdraw hlow hhigh).trans
      (congrArg W (SlicedTangle.eval_comp _ _ _ _)))
  refine hs.eq_typicalTrace_mul_of_calibrated ha hw.1 hY' h₁' h₂' hS0 (fun T _ => hcal T) hα' W ?_
    hN
  refine hv'.trans (congrArg _ (congrArg W ?_))
  refine Finsupp.sum_congr fun V _ => congrArg _ ?_
  rfl
end Canon.ColouredTriple

end
