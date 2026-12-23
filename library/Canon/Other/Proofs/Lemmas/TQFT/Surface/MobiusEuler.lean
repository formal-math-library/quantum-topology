import Canon.Other.Proofs.Lemmas.TQFT.Surface.EulerChar
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedGeneration

/-!
# The Euler characteristic of the Möbius band

The Möbius band shrinks onto its core, a circle, so its Euler characteristic is zero.

## Main results

* `nonempty_homotopyEquiv_circle`, `hasEulerChar_mobius`;
* `connectedSpace_mobius`.
-/

open Set Function Topology
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace Canon.TQFT

/-- The Möbius band is homotopy equivalent to the circle. -/
theorem nonempty_homotopyEquiv_circle :
    Nonempty (ContinuousMap.HomotopyEquiv circleHalfTurn.Space Circle) := by
  set ν := circleHalfTurn
  let half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hturn : ∀ (z : Circle) (t : Icc (0 : ℝ) 1),
      ν.turn (z, t) = (Circle.exp π * z, Manifold.intervalFlip t) := fun _ _ ↦ rfl
  have hflip : ∀ (z : Circle) (t : Icc (0 : ℝ) 1),
      ν.fold (Circle.exp π * z, Manifold.intervalFlip t) = ν.fold (z, t) := fun z t ↦
    (hturn z t).symm ▸ ν.fold_turn (z, t)
  have hhalf : Manifold.intervalFlip half = half := Subtype.ext (by
    rw [Manifold.coe_intervalFlip_apply]; show (1 : ℝ) - 1 / 2 = 1 / 2; norm_num)
  let f : C(ν.Space, Circle) :=
    ⟨Quotient.lift (fun a : Circle × Icc (0 : ℝ) 1 ↦ a.1 * a.1) (by
      rintro ⟨z, t⟩ b (rfl | rfl)
      · rfl
      · show z * z = Circle.exp π * z * (Circle.exp π * z)
        rw [mul_mul_mul_comm, exp_pi_mul_self, one_mul]),
    Continuous.quotient_lift
      (f := fun a : Circle × Icc (0 : ℝ) 1 ↦ a.1 * a.1) (by fun_prop) _⟩
  have hf : ∀ (z : Circle) (t : Icc (0 : ℝ) 1), f (ν.fold (z, t)) = z * z := fun _ _ ↦ rfl
  have hk : Continuous fun z : Circle ↦ ν.fold (z, half) :=
    ν.continuous_fold.comp (continuous_id.prodMk continuous_const)
  have : CompactSpace ↥(range fun z : Circle ↦ ν.fold (z, half)) :=
    isCompact_iff_compactSpace.1 (isCompact_range hk)
  let e : ↥(range fun z : Circle ↦ ν.fold (z, half)) ≃ Circle :=
    Equiv.ofBijective (fun p ↦ f p.1) ⟨by
      rintro ⟨_, z, rfl⟩ ⟨_, w, rfl⟩ h
      refine Subtype.ext ?_
      have h' : (z : ℂ) * z = w * w := congrArg Subtype.val h
      rcases mul_self_eq_mul_self_iff.1 h' with e | e
      · exact congrArg (fun u : Circle ↦ ν.fold (u, half)) (Subtype.ext e)
      · show ν.fold (z, half) = ν.fold (w, half)
        rw [← hflip w half, hhalf]
        refine congrArg (fun u : Circle ↦ ν.fold (u, half)) (Subtype.ext ?_)
        rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, e, neg_one_mul],
      fun w ↦ by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective w
        refine ⟨⟨_, Circle.exp (t / 2), rfl⟩, ?_⟩
        show f (ν.fold (Circle.exp (t / 2), half)) = _
        rw [hf, ← Circle.exp_add, add_halves]⟩
  have hec : Continuous e := f.continuous.comp continuous_subtype_val
  let g : C(Circle, ν.Space) :=
    ⟨fun w ↦ (e.symm w).1, continuous_subtype_val.comp hec.continuous_symm_of_equiv_compact_to_t2⟩
  have hgf : ∀ z t, g (f (ν.fold (z, t))) = ν.fold (z, half) := fun z t ↦ by
    show (e.symm (f (ν.fold (z, t)))).1 = _
    rw [hf, show z * z = e ⟨_, z, rfl⟩ from (hf z half).symm, e.symm_apply_apply]
  -- shrinking onto the core
  let shrink : I → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun s t ↦
    ⟨(1 - (s : ℝ)) * t + s / 2, by nlinarith [s.2.1, s.2.2, t.2.1], by
      nlinarith [s.2.1, s.2.2, t.2.2]⟩
  let H : I × ν.Space → ν.Space := fun q ↦
    Quotient.lift (fun a : Circle × Icc (0 : ℝ) 1 ↦ ν.fold (a.1, shrink q.1 a.2)) (by
      rintro ⟨z, t⟩ b (rfl | rfl)
      · rfl
      · rw [hturn]
        refine (Eq.trans ?_ (hflip z (shrink q.1 t))).symm
        refine congrArg ν.fold (Prod.ext rfl (Subtype.ext ?_))
        rw [Manifold.coe_intervalFlip_apply]
        show (1 - (q.1 : ℝ)) * ((Manifold.intervalFlip t : Icc (0 : ℝ) 1) : ℝ) + q.1 / 2 = _
        rw [Manifold.coe_intervalFlip_apply]
        ring) q.2
  have hHfold : ∀ s z t, H (s, ν.fold (z, t)) = ν.fold (z, shrink s t) := fun _ _ _ ↦ rfl
  have hHc : Continuous H := by
    have hq : IsOpenQuotientMap (Prod.map (id : I → I) ν.fold) :=
      IsOpenQuotientMap.id.prodMap ⟨ν.surjective_fold, ν.continuous_fold, ν.isOpenMap_fold⟩
    refine hq.continuous_comp_iff.1 ?_
    show Continuous fun q : I × (Circle × Icc (0 : ℝ) 1) ↦ ν.fold (q.2.1, shrink q.1 q.2.2)
    refine ν.continuous_fold.comp (Continuous.prodMk (by fun_prop) ?_)
    exact Continuous.subtype_mk (by fun_prop) _
  refine ⟨⟨f, g, ⟨ContinuousMap.Homotopy.symm ⟨⟨H, hHc⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩,
    ⟨ContinuousMap.Homotopy.cast (.refl (ContinuousMap.id Circle))
      (ContinuousMap.ext fun w ↦ (e.apply_symm_apply w).symm) rfl⟩⟩⟩
  · obtain ⟨⟨z, t⟩, rfl⟩ := ν.surjective_fold p
    show H (0, ν.fold (z, t)) = _
    rw [hHfold]
    exact congrArg ν.fold (Prod.ext rfl (Subtype.ext (by simp [shrink])))
  · obtain ⟨⟨z, t⟩, rfl⟩ := ν.surjective_fold p
    show H (1, ν.fold (z, t)) = g (f (ν.fold (z, t)))
    rw [hHfold, hgf]
    exact congrArg ν.fold (Prod.ext rfl (Subtype.ext (by simp [shrink, half])))

/-- The Möbius band has Euler characteristic zero. -/
theorem hasEulerChar_mobius : HasEulerChar circleHalfTurn.Space 0 := by
  obtain ⟨h⟩ := nonempty_homotopyEquiv_circle
  exact hasEulerChar_circle.of_homotopyEquiv h.symm

/-- The Möbius band is connected. -/
theorem connectedSpace_mobius : ConnectedSpace circleHalfTurn.Space :=
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  circleHalfTurn.surjective_fold.connectedSpace circleHalfTurn.continuous_fold

end Canon.TQFT
