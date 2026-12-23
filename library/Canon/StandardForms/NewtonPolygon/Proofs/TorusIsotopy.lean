/-
Simple closed curves of the same primitive class on the torus are ambient isotopic.
-/
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Torus.Automorphism
import Canon.StandardForms.NewtonPolygon.Proofs.EnclosingCurve

/-!
# Simple closed curves of slope `p / q` on the torus are isotopic to the straight one

A simple closed curve of the torus of class `(1, 0)` lifts to a Jordan curve `J` of the punctured
plane that lies strictly inside its first dilate.  Enclosing `J`, together with a disc about the
origin that grows by half a period, by a Jordan curve inside the first dilate of `J` and inside a
fixed large disc gives a curve of the same kind, isotopic to `J` by an isotopy supported where the
covering of the torus is injective.  After finitely many steps the curve lies in an annulus of
ratio below `e ^ (2 π)`, and there it is isotopic to a round circle.  A linear automorphism of
the torus carries the general primitive class to `(1, 0)`.

## Main results

* `StandardForms.NewtonPolygon.exists_isotopy_circleCurve`.
* `StandardForms.NewtonPolygon.exists_isotopy_slopeLine`.
-/

open Set Metric Jordan Topology

noncomputable section

namespace StandardForms.NewtonPolygon

/-- Sets joined by an isotopy of a compact Hausdorff space are joined by one the other way. -/
theorem exists_isotopy_symm {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {h : unitInterval → X ≃ₜ X} (hc : Continuous fun p : unitInterval × X => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl X) {C C' : Set X} (h1 : h 1 '' C = C') :
    ∃ g : unitInterval → X ≃ₜ X, Continuous (fun p : unitInterval × X => g p.1 p.2) ∧
      g 0 = Homeomorph.refl X ∧ g 1 '' C' = C := by
  let e : unitInterval × X ≃ unitInterval × X :=
    { toFun := fun p => (p.1, h p.1 p.2)
      invFun := fun p => (p.1, (h p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have he : Continuous e := continuous_fst.prodMk hc
  refine ⟨fun t => (h t).symm,
    continuous_snd.comp (he.continuous_symm_of_equiv_compact_to_t2), ?_, ?_⟩
  · simp only [h0, Homeomorph.refl_symm]
  · rw [← h1, image_image]
    simp

/-- Isotopies of sets can be composed. -/
theorem exists_isotopy_trans {X : Type*} [TopologicalSpace X]
    {h g : unitInterval → X ≃ₜ X} (hc : Continuous fun p : unitInterval × X => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl X) (gc : Continuous fun p : unitInterval × X => g p.1 p.2)
    (g0 : g 0 = Homeomorph.refl X) {C C' C'' : Set X} (h1 : h 1 '' C = C')
    (g1 : g 1 '' C' = C'') :
    ∃ k : unitInterval → X ≃ₜ X, Continuous (fun p : unitInterval × X => k p.1 p.2) ∧
      k 0 = Homeomorph.refl X ∧ k 1 '' C = C'' := by
  refine ⟨fun t => (h t).trans (g t), gc.comp (continuous_fst.prodMk hc), ?_, ?_⟩
  · simp only [h0, g0]
    rfl
  · show (fun x => g 1 (h 1 x)) '' C = C''
    rw [← image_image (g 1) (h 1), h1, g1]

/-- A continuous function of period `2π` on the line descends to the circle. -/
theorem exists_descend {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    (hper : ∀ t, f (t + 2 * Real.pi) = f t) :
    ∃ g : C(Circle, X), ∀ t, g (Circle.exp t) = f t := by
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective
  have hg : ∀ t, f (Complex.arg (Circle.exp t : ℂ)) = f t := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm]
    exact Function.Periodic.int_mul hper m t
  refine ⟨⟨fun z => f (Complex.arg (z : ℂ)), hq.continuous_iff.2 ?_⟩, hg⟩
  rwa [show (fun z : Circle => f (Complex.arg (z : ℂ))) ∘ Circle.exp = f from funext hg]

section Cover

/-- The covering of the torus by the punctured plane is open. -/
theorem isOpen_image_torusCover {W : Set ℂ} (hW : IsOpen W) (hW0 : W ⊆ {0}ᶜ) :
    IsOpen (torusCover '' W) := by
  let P : ℝ × Circle → Circle × Circle := fun x => (x.2, Circle.exp x.1)
  have hP : IsOpenMap P := (Homeomorph.prodComm Circle Circle).isOpenMap.comp
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap (IsOpenMap.id (X := Circle)))
  let Ψ : ℝ × Circle → ℂ := fun x => (Real.exp x.1 : ℂ) * x.2
  have hΨ : Continuous Ψ := by fun_prop
  have himg : torusCover '' W = P '' (Ψ ⁻¹' W) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(Real.log ‖z‖, dir z), ?_, rfl⟩
      show (Real.exp (Real.log ‖z‖) : ℂ) * dir z ∈ W
      rwa [← eq_exp_log_mul_dir (hW0 hz)]
    · rintro _ ⟨⟨t, ζ⟩, hx, rfl⟩
      exact ⟨_, hx, torusCover_exp_mul t ζ⟩
  rw [himg]
  exact hP _ (hW.preimage hΨ)

/-- A compact subset of the punctured plane on which the covering of the torus is injective has an
open neighbourhood with that property. -/
theorem exists_isOpen_injOn_torusCover {R : Set ℂ} (hR : IsCompact R) (hR0 : R ⊆ {0}ᶜ)
    (hinj : InjOn torusCover R) :
    ∃ E : Set ℂ, IsOpen E ∧ R ⊆ E ∧ E ⊆ {0}ᶜ ∧ InjOn torusCover E := by
  obtain ⟨E, hE, hRE, hEi⟩ := hinj.exists_isOpen_superset hR
    (fun x hx => continuousOn_torusCover.continuousAt (isOpen_compl_singleton.mem_nhds (hR0 hx)))
    (fun x hx => by
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (hR0 hx)
      refine ⟨(fun z : ℂ => ‖z‖) ⁻¹' Ioo (‖x‖ / 2) (2 * ‖x‖),
        (isOpen_Ioo.preimage continuous_norm).mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
      intro z hz z' hz' he
      have hz0 : 0 < ‖z‖ := (half_pos hx0).trans hz.1
      have hz0' : 0 < ‖z'‖ := (half_pos hx0).trans hz'.1
      obtain ⟨n, rfl⟩ := exists_dilate_eq_of_torusCover_eq (norm_pos_iff.1 hz0)
        (norm_pos_iff.1 hz0') he
      rw [mem_preimage, norm_dilate] at hz'
      obtain ⟨hz1, hz2⟩ := hz
      obtain ⟨hz'1, hz'2⟩ := hz'
      have h4 : Real.exp (2 * Real.pi * n) < 4 := by nlinarith
      have h4' : 1 / 4 < Real.exp (2 * Real.pi * n) := by
        nlinarith [Real.exp_pos (2 * Real.pi * n)]
      rcases lt_trichotomy n 0 with h | h | h
      · exfalso
        have hn : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        have h1 : Real.exp (2 * Real.pi * n) * (1 - 2 * Real.pi * n) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * Real.pi * n)))
            (Real.exp_pos (2 * Real.pi * n)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          linarith
        have h7 : (7 : ℝ) ≤ 1 - 2 * Real.pi * n := by nlinarith [Real.pi_gt_three]
        nlinarith [mul_le_mul_of_nonneg_left h7 (Real.exp_pos (2 * Real.pi * n)).le]
      · rw [h, dilate_zero]
      · exfalso
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
        nlinarith [Real.add_one_le_exp (2 * Real.pi * n), Real.pi_gt_three])
  exact ⟨E ∩ {0}ᶜ, hE.inter isOpen_compl_singleton, subset_inter hRE hR0, inter_subset_right,
    hEi.mono inter_subset_left⟩

/-- The covering carries nested Jordan curves around the origin to isotopic curves if it is
injective on the closed region between them. -/
theorem exists_isotopy_image_torusCover {J₀ J₁ : Set ℂ} (hJ₀ : IsJordanCurve J₀)
    (hJ₁ : IsJordanCurve J₁) (h01 : J₀ ⊆ inside J₁) (h0 : (0 : ℂ) ∈ inside J₀)
    (hinj : InjOn torusCover (cell J₁ \ inside J₀)) :
    ∃ h : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun p : unitInterval × (Circle × Circle) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl _ ∧ h 1 '' (torusCover '' J₁) = torusCover '' J₀ := by
  have hR : IsCompact (cell J₁ \ inside J₀) := hJ₁.isCompact_cell.diff hJ₀.isOpen_inside
  have hR0 : cell J₁ \ inside J₀ ⊆ {0}ᶜ := by
    rintro z ⟨-, hz⟩ rfl
    exact hz h0
  obtain ⟨E, hE, hRE, hE0, hEi⟩ := exists_isOpen_injOn_torusCover hR hR0 hinj
  obtain ⟨K, hK, hK0, hK1, A, hA, hAE, hsupp⟩ :=
    isotopicIn_of_subset_inside hJ₀ hJ₁ h01 hE hRE
  have hU : IsOpen (torusCover '' E) := isOpen_image_torusCover hE hE0
  let k : Circle × Circle → ℂ := Function.invFunOn torusCover E
  have hkU : MapsTo k (torusCover '' E) E := fun x hx => Function.invFunOn_mem hx
  have hjk : ∀ x ∈ torusCover '' E, torusCover (k x) = x := fun x hx => Function.invFunOn_eq hx
  have hkj : ∀ z ∈ E, k (torusCover z) = z := fun z hz => hEi.leftInvOn_invFunOn hz
  have hk : ContinuousOn k (torusCover '' E) := by
    rw [_root_.continuousOn_iff']
    intro t ht
    refine ⟨torusCover '' (E ∩ t),
      isOpen_image_torusCover (hE.inter ht) (inter_subset_left.trans hE0), ?_⟩
    ext x
    constructor
    · rintro ⟨hxt, hx⟩
      exact ⟨⟨k x, ⟨hkU hx, hxt⟩, hjk x hx⟩, hx⟩
    · rintro ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, hx⟩
      exact ⟨show k (torusCover z) ∈ t by rwa [hkj z hz], hx⟩
  obtain ⟨h, hhc, hh0, hh⟩ := exists_isotopy_conjugate hU (continuousOn_torusCover.mono hE0) hk
    (mapsTo_image _ _) hkU hkj hjk hK hK0 hA hAE hsupp
  have hJ₁E : J₁ ⊆ E := fun z hz => hRE ⟨Or.inr hz, fun hzi =>
    disjoint_left.1 (disjoint_inside J₁) (hJ₁.subset_inside_of_isOpen hJ₀.isOpen_inside
      ((inside_subset_cell J₀).trans (hJ₁.cell_subset_of_subset_inside hJ₀ h01)) hzi) hz⟩
  exact ⟨h, hhc, hh0, by rw [hh 1 J₁ hJ₁E, hK1]⟩

end Cover

section Chain

variable {J : Set ℂ}

/-- The inside of a Jordan curve that lies within its first dilate lies within all further
dilates. -/
theorem inside_subset_dilate_image (hnest : cell J ⊆ inside (dilate 1 '' J)) (m : ℕ) :
    inside J ⊆ dilate m '' inside J := by
  induction m with
  | zero =>
    intro z hz
    exact ⟨z, hz, dilate_zero z⟩
  | succ m ih =>
    intro z hz
    obtain ⟨w, hw, rfl⟩ := ih hz
    obtain ⟨v, hv, rfl⟩ := inside_dilate_image 1 J ▸ hnest (inside_subset_cell J hw)
    exact ⟨v, hv, by push_cast; rw [dilate_add]⟩

/-- The covering of the torus is injective on the region between a Jordan curve around the origin
and its first dilate, the inner curve included. -/
theorem injOn_torusCover_fundamental (h0 : (0 : ℂ) ∈ inside J)
    (hnest : cell J ⊆ inside (dilate 1 '' J)) :
    InjOn torusCover (inside (dilate 1 '' J) \ inside J) := by
  have key : ∀ z ∈ inside (dilate 1 '' J) \ inside J, ∀ m : ℕ,
      dilate ((m : ℤ) + 1) z ∉ inside (dilate 1 '' J) := by
    intro z hz m hmem
    rw [inside_dilate_image] at hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    obtain ⟨v, hv, rfl⟩ := inside_subset_dilate_image hnest m hw
    have : dilate ((m : ℤ) + 1) v = dilate ((m : ℤ) + 1) z := by
      rw [← hwz, ← dilate_add, add_comm]
    exact hz.2 (dilate_injective _ this ▸ hv)
  intro z hz z' hz' he
  have hne : ∀ w ∈ inside (dilate 1 '' J) \ inside J, w ≠ 0 := fun w hw h => hw.2 (h ▸ h0)
  obtain ⟨n, rfl⟩ := exists_dilate_eq_of_torusCover_eq (hne z hz) (hne z' hz') he
  rcases lt_trichotomy n 0 with h | h | h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = (m : ℤ) + 1 := ⟨(-n - 1).toNat, by omega⟩
    refine absurd hz.1 ?_
    have := key _ hz' m
    rwa [← hm, ← dilate_add, neg_add_cancel, dilate_zero] at this
  · rw [h, dilate_zero]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    exact absurd hz'.1 (hm ▸ key z hz m)

/-- A round disc dilated. -/
theorem dilate_image_closedBall (s : ℝ) :
    dilate 1 '' closedBall (0 : ℂ) s = closedBall 0 (Real.exp (2 * Real.pi) * s) := by
  have hpos := Real.exp_pos (2 * Real.pi)
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff, norm_dilate, Int.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hpos.le
  · intro hz
    refine ⟨dilate (-1) z, ?_, by rw [← dilate_add, show (1 : ℤ) + -1 = 0 from rfl, dilate_zero]⟩
    rw [mem_closedBall_zero_iff, norm_dilate, Int.cast_neg, Int.cast_one, mul_neg_one,
      Real.exp_neg, inv_mul_le_iff₀ hpos]
    exact mem_closedBall_zero_iff.1 hz

/-- **A Jordan curve inside its first dilate is isotopic on the torus to a round circle.** -/
theorem exists_isotopy_sphere_image_torusCover (hJ : IsJordanCurve J) {s R : ℝ} (hs : 0 < s)
    (hball : closedBall (0 : ℂ) s ⊆ inside J) (hR : cell J ⊆ ball 0 R)
    (hnest : cell J ⊆ inside (dilate 1 '' J)) :
    ∃ r > 0, ∃ h : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun p : unitInterval × (Circle × Circle) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl _ ∧ h 1 '' (torusCover '' J) = torusCover '' sphere 0 r := by
  have hepos := Real.exp_pos (2 * Real.pi)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R ≤ s * Real.exp (2 * Real.pi) * Real.exp (Real.pi * N) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (R / (s * Real.exp (2 * Real.pi)))
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ (mul_pos hs hepos)] at hN
    have h1 : (N : ℝ) ≤ Real.exp (Real.pi * N) := by
      nlinarith [Real.add_one_le_exp (Real.pi * N), Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) N]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos hs hepos).le]
  induction N generalizing J s with
  | zero =>
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hN
    have hin : inside (sphere (0 : ℂ) s) = ball 0 s := inside_sphere hs
    have h0 : (0 : ℂ) ∈ inside (sphere (0 : ℂ) s) := hin ▸ mem_ball_self hs
    have hcell : cell (sphere (0 : ℂ) s) = closedBall 0 s := by
      rw [cell, hin, ball_union_sphere]
    have hd : inside (dilate 1 '' sphere (0 : ℂ) s) = ball 0 (Real.exp (2 * Real.pi) * s) := by
      have hsph : dilate 1 '' sphere (0 : ℂ) s = sphere 0 (Real.exp (2 * Real.pi) * s) := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [mem_sphere_zero_iff_norm, norm_dilate, Int.cast_one, mul_one,
            mem_sphere_zero_iff_norm.1 hw]
        · intro hz
          refine ⟨dilate (-1) z, ?_,
            by rw [← dilate_add, show (1 : ℤ) + -1 = 0 from rfl, dilate_zero]⟩
          rw [mem_sphere_zero_iff_norm, norm_dilate, Int.cast_neg, Int.cast_one, mul_neg_one,
            mem_sphere_zero_iff_norm.1 hz, Real.exp_neg, inv_mul_cancel_left₀ hepos.ne']
      rw [hsph, inside_sphere (mul_pos hepos hs)]
    have hsN : cell (sphere (0 : ℂ) s) ⊆ inside (dilate 1 '' sphere (0 : ℂ) s) := by
      rw [hcell, hd]
      exact closedBall_subset_ball (lt_mul_of_one_lt_left hs one_lt_exp_two_pi)
    refine ⟨s, hs, exists_isotopy_image_torusCover (isJordanCurve_sphere hs) hJ
      (sphere_subset_closedBall.trans hball) h0
      ((injOn_torusCover_fundamental h0 hsN).mono (sdiff_subset_sdiff_left ?_))⟩
    rw [hd]
    exact hR.trans (ball_subset_ball (by linarith))
  | succ N ih =>
    by_cases hlast : R ≤ s * Real.exp (2 * Real.pi)
    · exact ih hJ hs hball hR hnest (le_trans hlast (le_mul_of_one_le_right (mul_pos hs hepos).le
        (Real.one_le_exp (by positivity))))
    set s' := s * Real.exp Real.pi with hs'def
    have hs' : 0 < s' := mul_pos hs (Real.exp_pos _)
    have hs'e : s' < Real.exp (2 * Real.pi) * s := by
      rw [hs'def, mul_comm]
      exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith [Real.pi_pos])) hs
    have h0 : (0 : ℂ) ∈ inside J := hball (mem_closedBall_self hs.le)
    have hKc : IsConnected (cell J ∪ closedBall 0 s') := by
      refine IsConnected.union ⟨0, Or.inl h0, mem_closedBall_self hs'.le⟩ ?_
        ((convex_closedBall _ _).isConnected (nonempty_closedBall.2 hs'.le))
      rw [hJ.cell_eq_closure]
      exact hJ.isConnected_inside.closure
    have hKJ : cell J ∪ closedBall 0 s' ⊆ inside (dilate 1 '' J) := by
      refine union_subset hnest ?_
      rw [inside_dilate_image]
      refine ((closedBall_subset_closedBall hs'e.le).trans_eq
        (dilate_image_closedBall s).symm).trans (image_mono hball)
    have hKR : cell J ∪ closedBall 0 s' ⊆ ball 0 R :=
      union_subset hR (closedBall_subset_ball (by linarith [mul_comm s (Real.exp (2 * Real.pi))]))
    obtain ⟨J', hJ', hKJ', hJ'sub⟩ := exists_isJordanCurve_enclosing_inter_ball
      (hJ.isCompact_cell.union (isCompact_closedBall _ _)) hKc (isJordanCurve_dilate_image hJ 1)
      hKJ hKR
    have hcellJ : cell J ⊆ inside J' := subset_union_left.trans hKJ'
    have hnest' : cell J' ⊆ inside (dilate 1 '' J') := by
      refine (hJ'sub.trans inter_subset_left).trans ?_
      rw [inside_dilate_image, inside_dilate_image]
      exact image_mono ((inside_subset_cell J).trans hcellJ)
    obtain ⟨h, hc, hh0, hh1⟩ :=
      exists_isotopy_image_torusCover hJ hJ' ((subset_cell J).trans hcellJ)
      h0 ((injOn_torusCover_fundamental h0 hnest).mono
        (sdiff_subset_sdiff_left (hJ'sub.trans inter_subset_left)))
    obtain ⟨g, hgc, hg0, hg1⟩ := exists_isotopy_symm hc hh0 hh1
    obtain ⟨r, hr, k, hkc, hk0, hk1⟩ := ih hJ' hs' (subset_union_right.trans hKJ')
      (hJ'sub.trans inter_subset_right) hnest' (hN.trans_eq (by
        rw [hs'def, mul_right_comm s (Real.exp Real.pi), mul_assoc (s * _), ← Real.exp_add]
        push_cast
        ring_nf))
    exact ⟨r, hr, exists_isotopy_trans hgc hg0 hkc hk0 hg1 hk1⟩

end Chain

/-- **A simple closed curve of class `(1, 0)` is isotopic to the straight one.** -/
theorem exists_isotopy_circleCurve (γ : C(Circle, Circle × Circle)) (hinj : Function.Injective γ)
    (hdeg : Circle.degree (ContinuousMap.fst.comp γ) = 1) (φ : C(Circle, ℝ))
    (hφ : ∀ ζ, (γ ζ).2 = Circle.exp (φ ζ)) :
    ∃ h : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun p : unitInterval × (Circle × Circle) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl _ ∧ h 1 '' range γ = {x | x.2 = 1} := by
  let c : Circle → ℂ := fun ζ => (Real.exp (φ ζ) : ℂ) * ((γ ζ).1 : ℂ)
  have hc : Continuous c := by fun_prop
  have hcγ : ∀ ζ, torusCover (c ζ) = γ ζ := fun ζ => by
    rw [torusCover_exp_mul]
    exact Prod.ext rfl (hφ ζ).symm
  have hcinj : Function.Injective c := fun ζ ζ' h => hinj (by rw [← hcγ, ← hcγ, h])
  have hc0 : ∀ ζ, c ζ ≠ 0 := fun ζ =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)
  have hJ : IsJordanCurve (range c) := ⟨c, hc, hcinj, rfl⟩
  have h0 : (0 : ℂ) ∈ inside (range c) := by
    have h0c : (0 : ℂ) ∉ range c := by
      rintro ⟨ζ, hζ⟩
      exact hc0 ζ hζ
    refine (mem_inside_or_mem_outside h0c).resolve_right fun h => ?_
    have hnull : (ContinuousMap.fst.comp γ).Nullhomotopic :=
      (nullhomotopic_of_zero_mem_outside γ.continuous hc hcγ h).comp_right _
    rw [Circle.degree_eq_zero_iff_nullhomotopic.2 hnull] at hdeg
    exact zero_ne_one hdeg
  have hdisj : Disjoint (range c) (dilate 1 '' range c) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, rfl⟩ ⟨_, ⟨ζ', rfl⟩, h⟩
    obtain rfl : ζ' = ζ := hinj (by rw [← hcγ, ← hcγ, ← h, torusCover_dilate 1 (hc0 ζ')])
    have h4 := congrArg norm h
    rw [norm_dilate, Int.cast_one, mul_one] at h4
    nlinarith [norm_pos_iff.2 (hc0 ζ'), one_lt_exp_two_pi]
  have hnest : cell (range c) ⊆ inside (dilate 1 '' range c) := by
    rw [dilate_one_eq] at hdisj ⊢
    exact subset_inside_dilation hJ h0 one_lt_exp_two_pi hdisj
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside 0 h0
  obtain ⟨R, hR⟩ := hJ.isCompact_cell.isBounded.subset_ball 0
  obtain ⟨r, hr, h, hhc, hh0, hh1⟩ := exists_isotopy_sphere_image_torusCover hJ (half_pos hε)
    ((closedBall_subset_ball (half_lt_self hε)).trans hεsub) hR hnest
  obtain ⟨k, hkc, hk0, hk1⟩ := exists_isotopy_rotation (Circle.exp (Real.log r))⁻¹
  refine exists_isotopy_trans hhc hh0 hkc hk0 (C' := {x | x.2 = Circle.exp (Real.log r)}) ?_
    ((hk1 _).trans (by simp))
  rw [← funext hcγ, range_comp' (g := torusCover) (f := c), hh1]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    show Circle.exp (Real.log ‖z‖) = _
    rw [mem_sphere_zero_iff_norm.1 hz]
  · intro hx
    refine ⟨(r : ℂ) * x.1, by rw [mem_sphere_zero_iff_norm, norm_ofReal_mul_circle hr.le], ?_⟩
    conv_lhs => rw [← Real.exp_log hr]
    rw [torusCover_exp_mul]
    exact Prod.ext rfl (mem_ofPred_eq ▸ hx).symm

/-- **A simple closed curve of slope `p / q` on the torus is isotopic to the straight one.**  The
curve is given by lifts `a`, `b` of its coordinates that grow by `q` and `p` turns over a
period. -/
theorem exists_isotopy_slopeLine {p q : ℤ} (hpq : IsCoprime p q) {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (haper : ∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi))
    (hbper : ∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi))
    (hinj : ∀ s t, ((Circle.exp (a s), Circle.exp (b s)) : Circle × Circle) =
      (Circle.exp (a t), Circle.exp (b t)) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ h : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun z : unitInterval × (Circle × Circle) => h z.1 z.2) ∧
      h 0 = Homeomorph.refl _ ∧
      h 1 '' range (fun t => (Circle.exp (a t), Circle.exp (b t))) =
        range fun z : Circle => (z ^ q, z ^ p) := by
  obtain ⟨v, u, huv⟩ := hpq
  have hexp : ∀ (x : ℝ) (n : ℤ), Circle.exp (x + n * (2 * Real.pi)) = Circle.exp x := fun x n =>
    by rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  obtain ⟨γ, hγ⟩ := exists_descend
    (show Continuous fun t => ((Circle.exp (a t), Circle.exp (b t)) : Circle × Circle) by fun_prop)
    (fun t => by simp only [haper, hbper, hexp])
  have hrange : range (fun t => (Circle.exp (a t), Circle.exp (b t))) = range γ := by
    rw [← funext hγ]
    exact Circle.exp_surjective.range_comp γ
  have hγinj : Function.Injective γ := by
    intro x y h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective x
    obtain ⟨t, rfl⟩ := Circle.exp_surjective y
    obtain ⟨k, hk⟩ := hinj s t (by rw [← hγ, ← hγ, h])
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  have hdet : u * q - v * -p = 1 := by linarith
  let A : (Circle × Circle) ≃ₜ (Circle × Circle) := (Torus.linDiffeomorph hdet).toHomeomorph
  have hA : ∀ x, A x = Torus.linMap u v (-p) q x := fun _ => rfl
  have hAexp : ∀ x y : ℝ, A (Circle.exp x, Circle.exp y) =
      (Circle.exp (u * x + v * y), Circle.exp (-p * x + q * y)) := fun x y => by
    rw [hA]
    simp only [Torus.linMap, ← Circle.exp_intCast_mul, ← Circle.exp_add,
      Int.cast_neg, neg_mul]
  obtain ⟨φ, hφ⟩ := exists_descend
    (show Continuous fun t => -(p : ℝ) * a t + q * b t by fun_prop)
    (fun t => by simp only [haper, hbper]; ring)
  let γA : C(Circle, Circle × Circle) := ⟨fun z => A (γ z), A.continuous.comp γ.continuous⟩
  have hsnd : ∀ ζ, (γA ζ).2 = Circle.exp (φ ζ) := fun ζ => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
    show (A (γ (Circle.exp t))).2 = _
    rw [hγ, hAexp, hφ]
  have huv' : (u : ℝ) * q + v * p = 1 := by
    exact_mod_cast (by linarith : u * q + v * p = 1)
  have hdeg : Circle.degree (ContinuousMap.fst.comp γA) = 1 := by
    refine Circle.degree_eq_of_lift (F := fun t => u * a t + v * b t) (by fun_prop)
      (fun t => ?_) (t := 0) ?_
    · show Circle.exp (u * a t + v * b t) = (A (γ (Circle.exp t))).1
      rw [hγ, hAexp]
    · simp only [haper, hbper, Int.cast_one]
      linear_combination (2 * Real.pi) * huv'
  obtain ⟨h, hhc, hh0, hh1⟩ := exists_isotopy_circleCurve γA (A.injective.comp hγinj) hdeg φ hsnd
  refine ⟨fun t => A.trans ((h t).trans A.symm), ?_, ?_, ?_⟩
  · exact A.symm.continuous.comp
      (hhc.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)))
  · ext1 x
    simp [hh0]
  · show (fun x => A.symm (h 1 (A x))) '' _ = _
    rw [hrange, ← range_comp]
    show range (A.symm ∘ h 1 ∘ γA) = _
    rw [range_comp, range_comp, hh1]
    ext x
    simp only [Homeomorph.image_symm, mem_preimage, mem_ofPred_eq, hA, Torus.linMap]
    constructor
    · intro hx
      refine ⟨x.1 ^ u * x.2 ^ v, ?_⟩
      have h2 : x = Torus.linMap q (-v) (-(-p)) u (Torus.linMap u v (-p) q x) :=
        (Torus.linMap_inverse_left hdet x).symm
      conv_rhs => rw [h2]
      simp only [Torus.linMap, hx, one_zpow, mul_one, neg_neg]
    · rintro ⟨z, rfl⟩
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, show q * -p + p * q = 0 by ring, zpow_zero]

end StandardForms.NewtonPolygon
