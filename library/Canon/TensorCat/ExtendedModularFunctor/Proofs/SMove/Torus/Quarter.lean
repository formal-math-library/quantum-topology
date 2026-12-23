/-
The quarter turn of the glued surface of an S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Torus.Coordinates

/-!
# The quarter turn

In a torus chart the quarter turn of the square exchanges the two middle lines and is the
identity near the round hole, so it is a morphism of weight zero which exchanges the glued circle
and the segment curve.

## Main results

* `BordismPresentation.ModularFunctor.exists_quarter`.
-/

open Set Function Metric Topology
open scoped Manifold
open BordismB BordismB.ParametrizedSurface Manifold.FlatTorus

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem exists_abs_sub_le_half (t : ℝ) : ∃ t' : ℝ, |t'| ≤ 1 / 2 ∧ ∃ n : ℤ, t - t' = n :=
  ⟨t - round t, abs_sub_round t, round t, by ring⟩

/-- The quarter turn of a point on the border of the square. -/
theorem quarterTorus_border {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (h : |a| = 1 / 2 ∨ |b| = 1 / 2) : quarterTorus (torusPoint ⟨a, b⟩) = torusPoint ⟨b, -a⟩ := by
  rw [quarterTorus_torusPoint (y := ⟨a, b⟩) ha hb, quarterPlane,
    smoothTurn_of_ge]
  · congr 1
    apply Complex.ext <;> simp
  · rcases h with h | h
    · linarith [Complex.abs_re_le_norm (⟨a, b⟩ : ℂ),
        show |(⟨a, b⟩ : ℂ).re| = 1 / 2 from h]
    · linarith [Complex.abs_im_le_norm (⟨a, b⟩ : ℂ),
        show |(⟨a, b⟩ : ℂ).im| = 1 / 2 from h]

/-- The quarter turn exchanges the two middle lines. -/
theorem image_quarterTorus_lines :
    quarterTorus '' range (fun y : ℝ => proj (pt (1 / 2) y)) =
        range (fun x : ℝ => proj (pt x (1 / 2))) ∧
      quarterTorus '' range (fun x : ℝ => proj (pt x (1 / 2))) =
        range fun y : ℝ => proj (pt (1 / 2) y) := by
  have h1 : ∀ y : ℝ, quarterTorus (torusPoint ⟨1 / 2, y⟩) = torusPoint ⟨y, 1 / 2⟩ := fun y => by
    obtain ⟨y', hy', n, hn⟩ := exists_abs_sub_le_half y
    rw [(torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, n, hn⟩ : torusPoint ⟨1 / 2, y'⟩ = _).symm,
      quarterTorus_border (by norm_num) hy' (Or.inl (by norm_num))]
    exact torusPoint_eq_iff.2 ⟨⟨n, by simp; linarith⟩, 1, by simp; norm_num⟩
  have h2 : ∀ x : ℝ, quarterTorus (torusPoint ⟨x, 1 / 2⟩) = torusPoint ⟨1 / 2, -x⟩ := fun x => by
    obtain ⟨x', hx', n, hn⟩ := exists_abs_sub_le_half x
    rw [(torusPoint_eq_iff.2 ⟨⟨n, hn⟩, 0, by simp⟩ : torusPoint ⟨x', 1 / 2⟩ = _).symm,
      quarterTorus_border hx' (by norm_num) (Or.inr (by norm_num))]
    exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, -n, by simp; linarith⟩
  constructor <;> ext q <;> constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, (h1 y).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, h1 x⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨-x, (h2 x).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨-y, rfl⟩, (h2 (-y)).trans (by rw [neg_neg]; rfl)⟩

/-- The quarter turn is the identity on the round disc. -/
theorem quarterTorus_disc {w : ℂ} (hw : ‖w‖ ≤ 1) :
    quarterTorus (torusPoint (-(1 / 10 : ℝ) • w)) = torusPoint (-(1 / 10 : ℝ) • w) := by
  set y : ℂ := -(1 / 10 : ℝ) • w with hy
  have hn : ‖y‖ ≤ 1 / 10 := by
    rw [hy, norm_smul, Real.norm_eq_abs, show |-(1 / 10 : ℝ)| = 1 / 10 by norm_num]
    linarith [norm_nonneg w]
  rw [quarterTorus_torusPoint (by linarith [Complex.abs_re_le_norm y])
    (by linarith [Complex.abs_im_le_norm y]), quarterPlane,
    smoothTurn_of_le _ (by linarith)]
  congr 1
  rw [show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) by push_cast; rfl,
    Complex.exp_pi_div_two_mul_I, ← mul_assoc, mul_comm (Complex.I) y, mul_assoc,
    Complex.I_mul_I, mul_neg, mul_one, neg_neg]

/-- **The quarter turn.**  It is a morphism of weight zero whose representative exchanges the two
curves. -/
theorem exists_quarter {S T : ParametrizedSurface} {P : StandardSphere S 3}
    {G : Gluing S (P.order 1) (P.order 2) T} {ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2}
    (h : IsTorusChart P G ι) :
    ∃ (g : Morphism T T) (k : T.surface.carrier ≃ₜ T.surface.carrier),
      IsQuarter ι g ∧ g.perm = Equiv.refl _ ∧ g.IsRepresentedBy k ∧
        (∀ x, ι (k x) = quarterTorus (ι x)) ∧ IsDiscHomeo (Equiv.refl _) k ∧
        k '' seamCurve P G = segmentCurve P G ∧ k '' segmentCurve P G = seamCurve P G ∧
        (k.trans k) '' seamCurve P G = seamCurve P G := by
  let k : T.surface.carrier ≃ₜ T.surface.carrier := (ι.trans quarterHomeo).trans ι.symm
  have hk : ∀ x, ι (k x) = quarterTorus (ι x) := fun x =>
    (ι.apply_symm_apply _).trans (quarterHomeo_apply _)
  have hdisc : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, k (T.disc i z) = T.disc i z := fun i z hz =>
    ι.injective (by rw [hk, h.apply_disc i z hz, quarterTorus_disc (mem_closedBall_zero_iff.1 hz)])
  have := connectedSpace_of_homeomorph ι
  obtain ⟨j, -, -⟩ := exists_keep_eq P G
  have hpres : T.surface.orientation.HomeomorphPreserves T.surface.orientation k :=
    homeomorphPreserves_of_preservesOrientationAt
      ((T.continuousOn_disc j).continuousAt (closedBall_mem_nhds _ one_pos))
      (T.preserves_disc j 0 (mem_ball_self one_pos))
      ((T.preserves_disc j 0 (mem_ball_self one_pos)).congr
        (Filter.eventually_of_mem (closedBall_mem_nhds (0 : ℂ) one_pos) fun w hw =>
          (hdisc j w hw).symm))
  have hd : IsDiscHomeo (Equiv.refl _) k := ⟨hpres, hdisc⟩
  have himage : ∀ A, ι '' (k '' A) = quarterTorus '' (ι '' A) := fun A => by
    rw [image_image, image_image]
    simp only [hk]
  have hab : k '' seamCurve P G = segmentCurve P G := ι.injective.image_injective (by
    rw [himage, h.image_seamCurve, image_quarterTorus_lines.1, h.image_segmentCurve])
  have hba : k '' segmentCurve P G = seamCurve P G := ι.injective.image_injective (by
    rw [himage, h.image_segmentCurve, image_quarterTorus_lines.2, h.image_seamCurve])
  exact ⟨⟨Equiv.refl _, Quot.mk _ ⟨k, hd⟩, 0⟩, k, ⟨rfl, k, ⟨hd, rfl⟩, hk⟩, rfl, ⟨hd, rfl⟩, hk,
    hd, hab, hba, by rw [show ⇑(k.trans k) = k ∘ k from rfl, image_comp, hab, hba]⟩

end BordismPresentation.ModularFunctor

end
