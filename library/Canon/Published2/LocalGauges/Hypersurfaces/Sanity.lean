/-
Tests for the flat structure dual to co-oriented hypersurfaces.
-/
import Canon.Published2.LocalGauges.Hypersurfaces
import Canon.Published2.LocalGauges.Transport.Sanity

/-!
# Tests for flat structures dual to hypersurfaces

* A path that crosses one hypersurface has the holonomy of this hypersurface or its inverse, and a
  path that meets none has a trivial holonomy.
* A point on the circle: the holonomy of the circle is any given element of the group, so that there
  is a flat section only for the neutral element.
-/

namespace Published2.LocalGauges.Hypersurfaces.Tests

open Set Topology unitInterval

variable {X T : Type*} [TopologicalSpace X] {G : Type*} [Group G] (g : T → G) {U : T → Set X}
  {f : T → X → ℝ} (isOpen : ∀ t, IsOpen (U t)) (continuousOn : ∀ t, ContinuousOn (f t) (U t))
  (isClosed : IsClosed (⋃ t, U t ∩ f t ⁻¹' {0}))
  (disjoint : ∀ t t', ∀ x ∈ U t ∩ U t', f t' x = 0 → t = t') {x y : X} (γ : Path x y)

include γ in
theorem mem_ends {S : Set X} (h : ∀ s, γ s ∈ S) : x ∈ S ∧ y ∈ S :=
  ⟨γ.source ▸ h 0, γ.target ▸ h 1⟩

/-- Value: a path near a hypersurface that crosses it in the given direction has its holonomy. -/
theorem transport_of_crossing {t : T} (h : ∀ s, γ s ∈ U t) (hx : f t x < 0) (hy : 0 < f t y) :
    (ofHypersurfaces g isOpen continuousOn isClosed disjoint).transport.toFun γ = g t := by
  rw [Transport.Tests.transport_eq_of_forall_mem _ (some t) γ (mem_ends γ h).1 (mem_ends γ h).2 h]
  simp [ofHypersurfaces, hx.not_gt, hy]

/-- Value: in the other direction it has the inverse holonomy. -/
theorem transport_of_crossing_back {t : T} (h : ∀ s, γ s ∈ U t) (hx : 0 < f t x) (hy : f t y < 0) :
    (ofHypersurfaces g isOpen continuousOn isClosed disjoint).transport.toFun γ = (g t)⁻¹ := by
  rw [Transport.Tests.transport_eq_of_forall_mem _ (some t) γ (mem_ends γ h).1 (mem_ends γ h).2 h]
  simp [ofHypersurfaces, hy.not_gt, hx]

/-- Value: a path that meets none of the hypersurfaces has a trivial holonomy. -/
theorem transport_of_disjoint (h : ∀ s t, γ s ∈ U t → f t (γ s) ≠ 0) :
    (ofHypersurfaces g isOpen continuousOn isClosed disjoint).transport.toFun γ = 1 := by
  have h' : ∀ s, γ s ∈ (⋃ t, U t ∩ f t ⁻¹' {0})ᶜ := fun s hs => by
    obtain ⟨t, ht, h0⟩ := mem_iUnion.1 hs
    exact h s t ht h0
  rw [Transport.Tests.transport_eq_of_forall_mem _ none γ (mem_ends γ h').1 (mem_ends γ h').2 h']
  simp [ofHypersurfaces]

/-- Value: for the origin of the line, crossed upwards with the holonomy `1` in `ℤ`, the function
that is `1` on the positive numbers and `0` on the others is a flat section. -/
theorem isFlatSection_line :
    (ofHypersurfaces (fun _ : Unit => Multiplicative.ofAdd (1 : ℤ)) (U := fun _ => (univ : Set ℝ))
      (f := fun _ => id) (fun _ => isOpen_univ) (fun _ => continuousOn_id)
      (by simp) fun _ _ _ _ _ => rfl).IsFlatSection
        fun x => if 0 < x then Multiplicative.ofAdd 1 else 1 := by
  rintro (_ | _)
  · have h : ∀ x : ((⋃ _ : Unit, univ ∩ id ⁻¹' {0})ᶜ : Set ℝ), (x : ℝ) ≠ 0 := fun x h =>
      x.2 (mem_iUnion.2 ⟨(), trivial, h⟩)
    exact (isLocallyConstant_ite_pos continuous_subtype_val h _ 1).mul (IsLocallyConstant.const 1⁻¹)
  · refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr (IsLocallyConstant.const 1)
    exact mul_inv_cancel _

/-- The loop that runs once around the circle, from `-1` on. -/
noncomputable def loop : Path (Circle.exp Real.pi) (Circle.exp Real.pi) where
  toFun s := Circle.exp (2 * Real.pi * s - Real.pi)
  source' := by simpa [two_mul, sub_eq_add_neg] using (Circle.periodic_exp (-Real.pi)).symm
  target' := by congr 1; simp; ring

theorem im_loop_pos (s : I) (h : 0 < (loop s : ℂ).re) :
    0 < (s : ℝ) - 1 / 2 ↔ 0 < (loop s : ℂ).im := by
  have hc : (loop s : ℂ).re = Real.cos (2 * Real.pi * s - Real.pi) ∧
      (loop s : ℂ).im = Real.sin (2 * Real.pi * s - Real.pi) := by
    change (Circle.exp (2 * Real.pi * s - Real.pi) : ℂ).re = _ ∧
      (Circle.exp (2 * Real.pi * s - Real.pi) : ℂ).im = _
    rw [Circle.coe_exp]
    exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  have hπ := Real.pi_pos
  have h1 := s.2.2
  have h0 := s.2.1
  rw [hc.2]
  rw [hc.1] at h
  constructor
  · intro hs
    refine Real.sin_pos_of_pos_of_lt_pi (by nlinarith) ?_
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith
    · rw [h1, show 2 * Real.pi * 1 - Real.pi = Real.pi by ring, Real.cos_pi] at h
      norm_num at h
  · intro hs
    by_contra hs'
    exact hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))

theorem isClosed_point : IsClosed (⋃ _ : Unit, {z : Circle | 0 < (z : ℂ).re} ∩
    (fun z : Circle => (z : ℂ).im) ⁻¹' {0}) := by
  have h : (⋃ _ : Unit, {z : Circle | 0 < (z : ℂ).re} ∩ (fun z : Circle => (z : ℂ).im) ⁻¹' {0}) =
      {1} := by
    ext z
    simp only [iUnion_const, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨h, h0⟩ => Circle.ext (Complex.ext ?_ (by simpa using h0)), ?_⟩
    · have h1 := Complex.sq_norm_sub_sq_re (z : ℂ)
      rw [h0, Circle.norm_coe] at h1
      simp only [Circle.coe_one, Complex.one_re]
      nlinarith
    · rintro rfl
      simp
  rw [h]
  exact isClosed_singleton

/-- Value: for a point on the circle the loop around the circle has the holonomy of the point. -/
theorem transport_loop (c : G) :
    (ofHypersurfaces (fun _ : Unit => c) (U := fun _ => {z : Circle | 0 < (z : ℂ).re})
      (f := fun _ z => (z : ℂ).im) (fun _ => isOpen_lt continuous_const (by fun_prop))
      (fun _ => by fun_prop) isClosed_point fun _ _ _ _ _ => rfl).transport.toFun loop = c := by
  rw [Transport.Tests.transport_eq (s := fun s => if 0 < (s : ℝ) - 1 / 2 then c else 1)]
  · norm_num
  rintro (_ | _)
  · refine (isLocallyConstant_ite_pos (by fun_prop) (fun s h => s.2 ?_) c 1).mul
      (IsLocallyConstant.const 1⁻¹)
    have e : (s : ℝ) = 1 / 2 := sub_eq_zero.1 h
    have e' : loop s = 1 := by
      change Circle.exp (2 * Real.pi * s - Real.pi) = 1
      rw [e, show 2 * Real.pi * (1 / 2) - Real.pi = 0 by ring, Circle.exp_zero]
    exact mem_iUnion.2 ⟨(), by simp [e'], by simp [e']⟩
  · refine (congrArg IsLocallyConstant (funext fun s => ?_)).mpr (IsLocallyConstant.const (1 : G))
    change (if 0 < ((s : I) : ℝ) - 1 / 2 then c else 1) *
      (if 0 < (loop (s : I) : ℂ).im then c else 1)⁻¹ = 1
    rw [if_congr (im_loop_pos s s.2) rfl rfl, mul_inv_cancel]

/-- Failure: unless the holonomy of the point is trivial, there is no flat section on the circle. -/
theorem not_isFlatSection {c : G} (hc : c ≠ 1) (s : Circle → G) :
    ¬ (ofHypersurfaces (fun _ : Unit => c) (U := fun _ => {z : Circle | 0 < (z : ℂ).re})
      (f := fun _ z => (z : ℂ).im) (fun _ => isOpen_lt continuous_const (by fun_prop))
      (fun _ => by fun_prop) isClosed_point fun _ _ _ _ _ => rfl).IsFlatSection s := fun h =>
  hc ((transport_loop c).symm.trans
    ((Transport.Tests.transport_eq_of_isFlatSection h loop).trans (inv_mul_cancel _)))

end Published2.LocalGauges.Hypersurfaces.Tests
