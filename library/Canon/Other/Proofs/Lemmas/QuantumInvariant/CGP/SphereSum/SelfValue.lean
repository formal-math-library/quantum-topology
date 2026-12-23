import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BundleHom
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.DoubledValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.FusionConstant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfUnitGraph

/-!
# The constant of a self-sum

Let the two drawings that cut the column of a self-sum evaluate to `f₁` and `f₂`, and let their
trace be the value of the sphere with the two coupons of the balls. Then the constant between the
invariants of the piece and of the self-sum is `η λ` times the constant of the sums.

## Main results

* `Canon.ColouredTriple.IsSelfSum.eq_typicalTrace_mul_of_calibrated`
-/

noncomputable section

open CategoryTheory Set Function Metric
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open Skein SlicedTangle UnrolledWeightModule ModifiedTraceConstruction

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {a : ℂ}

private lemma smul_comp_smul {A B C : UnrolledWeightModule r} (k₁ k₂ : ℂ) (p : A ⟶ B) (q : B ⟶ C) :
    (k₁ • p) ≫ (k₂ • q) = (k₁ * k₂) • (p ≫ q) := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- **The constant of a self-sum across a pair.** When a linear form gives the invariant of a
self-sum at the encircled pair and that of the piece at `f₁ ≫ f₂`, and the graphs in space carried
onto the sphere with the two coupons have the trace of `f₁ ≫ f₂` as value, the invariant of the
piece is `η λ` times the trace of the coupons times that of the self-sum. -/
theorem IsSelfSum.eq_typicalTrace_mul_of_calibrated (ha : a ∈ typicalParameters r)
    {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
    {e : Y.manifold.carrier → X.manifold.carrier}
    {x : Fin [(highestWeightModule r a, false), (highestWeightModule r a, true)].length → ℝ}
    {f : CouponColour (UnrolledWeightModule r)
      [(highestWeightModule r a, false), (highestWeightModule r a, true)] []}
    {g : CouponColour (UnrolledWeightModule r) []
      [(highestWeightModule r a, false), (highestWeightModule r a, true)]}
    (h : X.IsSelfSum Y φ₁ φ₂ e
      [(highestWeightModule r a, false), (highestWeightModule r a, true)] x)
    (hc : ConnectedSpace Y.manifold.carrier) (hY : Y.IsCompatible)
    (h₁ : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) =
      (couponPicture ⟨_, [], f⟩).map φ₁)
    (h₂ : (RibbonPicture.ofGraph Y.graph).restrict (φ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], _, g⟩).map φ₂)
    (hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id
      [(highestWeightModule r a, false), (highestWeightModule r a, true)]))
    {f₁ : endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ⟶
      endsObject id ([] : List (TangleEnd (UnrolledWeightModule r)))}
    {f₂ : endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))) ⟶
      endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)]}
    (hcal : ∀ (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree), T.numEnds = 0 →
      (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
          ((couponPicture ⟨_, [], f⟩).restrict (ball 0 4)).map toSphereThree →
      (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
          ((couponPicture ⟨[], _, g⟩).restrict (ball 0 4)).map turnChart →
      ∀ (D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree),
        IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D →
        ∀ S : SpaceRibbonGraph r,
          (RibbonPicture.ofGraph S.1).map (D ∘ toSphereThree) = RibbonPicture.ofGraph T →
            S.value = typicalTrace r _ hS (f₁ ≫ f₂))
    {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (W : (endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ⟶
      endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)]) →ₗ[ℂ] ℂ)
    {N v w : ℂ}
    (hv : v = N * W ((kirbyColour r α).sum fun U z => z •
      (encircling true [(highestWeightModule r a, false), (highestWeightModule r a, true)] U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
          (fun _ _ g => g)))
    (hw : w = N * W (f₁ ≫ f₂)) :
    w = cgpEta r * cgpLambda r * typicalTrace r _ hS (f ≫ g) * v := by
  have ht : ∃ e ∈ [(highestWeightModule r a, false), (highestWeightModule r a, true)],
      Projective e.1 := ⟨_, List.mem_cons_self, projective_of_iso_typical ha (Iso.refl _)⟩
  obtain ⟨hd₁, hc₁, hexit₁, -⟩ := couponPicture_conditions ht
    (⟨_, [], f⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r))) fun e he => by
      obtain ⟨j, rfl⟩ := List.get_of_mem he
      exact ⟨.inl j, rfl⟩
  obtain ⟨hd₂, hc₂, hexit₂, -⟩ := couponPicture_conditions ht
    (⟨[], _, g⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r))) fun e he => by
      obtain ⟨j, rfl⟩ := List.get_of_mem he
      exact ⟨.inr j, rfl⟩
  obtain ⟨T, hT, hin, hout⟩ := h.exists_unitGraph hc hY hd₁ hd₂ hc₁ hc₂ hexit₁ hexit₂ h₁ h₂
  obtain ⟨D, S, hD, hmap, hval⟩ :=
    exists_value_eq_typicalTrace_couponPicture ht hS hT hin hout
  obtain ⟨k₁, hk₁⟩ := exists_eq_smul_eval_cap_flip f₁
  obtain ⟨k₂, hk₂⟩ := exists_eq_smul_eval_cup_flip f₂
  have he : ∀ {p q}, f₁ = k₁ • p → f₂ = k₂ • q → f₁ ≫ f₂ = (k₁ * k₂) • (p ≫ q) :=
    fun hp hq => by
    rw [hp, hq]
    exact smul_comp_smul k₁ k₂ _ _
  have htr : typicalTrace r _ hS (f ≫ g) = k₁ * k₂ * modifiedDim r a :=
    hval.symm.trans ((hcal T hT hin hout D hD S hmap).trans
      ((congrArg (typicalTrace r _ hS) (he hk₁ hk₂)).trans
      (((typicalTrace r _ hS).map_smul _ _).trans
        (congrArg ((k₁ * k₂) * ·) (typicalTrace_cap_comp_cup_flip ha hS)))))
  rw [htr]
  exact eq_mul_of_encircled_pair ha hα W hk₁ hk₂ hv hw

end Canon.ColouredTriple

end
