/-
Functions of a circle that are one off an arc.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Loops
import Canon.Lemmas.Topology.LogChange

/-!
# Turning supported on an arc

A function without zeros on a circle that is one off an arc turns round the circle as it does
along the arc, up to the sign of the direction of the arc.

## Main results

* `Canon.MarkedSphere.IsLoopParam.exists_sign_logChange_of_eq_one`: turning along the arc.
* `Canon.MarkedSphere.IsLoopParam.exists_sign_logChange_moved`: the change of turning under a
  move of the second coordinate over an arc.
-/

noncomputable section

open Set Topology Function Complex
open scoped Real

namespace Canon.MarkedSphere.IsLoopParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {γ : ℝ → E}

/-- **Turning along an arc.**  A function without zeros on a circle that is one off an arc and at
its ends turns round the circle as along the arc, up to a sign of the arc alone. -/
theorem exists_sign_logChange_of_eq_one (hγ : IsLoopParam γ S) {e : unitInterval → E}
    (he : Continuous e) (hinj : Injective e) (heS : ∀ t, e t ∈ S) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ g : E → ℂ, ContinuousOn g S → (∀ y ∈ S, g y ≠ 0) →
      (∀ y ∈ S, y ∉ range e → g y = 1) → g (e 0) = 1 → g (e 1) = 1 →
      logChange (fun s : unitInterval ↦ g (γ s)) = ε * logChange (g ∘ e) := by
  obtain ⟨s₀, hs₀, hs₀e⟩ := hγ.image.ge (heS 0)
  obtain ⟨u, hu, -, hue⟩ := hγ.exists_lift (v := fun t : ℝ ↦ e (projIcc 0 1 zero_le_one t))
    (he.comp continuous_projIcc) (fun t ↦ heS _) (z₀ := (0 : ℝ)) (s₀ := s₀)
    (by rw [hγ.loopCover_eq hs₀, hs₀e, projIcc_left]; rfl)
  set v : unitInterval → ℝ := fun t ↦ u t
  have hv : Continuous v := hu.comp continuous_subtype_val
  have hve : ∀ t, loopCover γ (v t) = e t := fun t ↦ by rw [hue, projIcc_of_mem _ t.2]
  refine ⟨if v 0 ≤ v 1 then 1 else -1, by split_ifs <;> simp, fun g hg h0 h1 he0 he1 ↦ ?_⟩
  -- a logarithm on the line
  have hcont : Continuous fun x ↦ g (loopCover γ x) :=
    hg.comp_continuous hγ.continuous_loopCover hγ.loopCover_mem
  have hne : ∀ x, g (loopCover γ x) ≠ 0 := fun x ↦ h0 _ (hγ.loopCover_mem x)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x ↦ (⟨g (loopCover γ x), hne x⟩ : {z : ℂ // z ≠ 0}), hcont.subtype_mk _⟩ 0
    (Complex.log (g (loopCover γ 0))) (Subtype.ext (Complex.exp_log (hne 0)))
  have hLexp : ∀ x, Complex.exp (L x) = g (loopCover γ x) := fun x ↦
    congrArg Subtype.val (congrFun hL x)
  have hloop : logChange (fun s : unitInterval ↦ g (γ s)) = L 1 - L 0 := by
    rw [logChange_eq (ℓ := fun s : unitInterval ↦ L s) (L.continuous.comp continuous_subtype_val)
      fun s ↦ by rw [hLexp, hγ.loopCover_eq s.2]]
    simp
  have harc : logChange (g ∘ e) = L (v 1) - L (v 0) := by
    rw [logChange_eq (ℓ := fun t : unitInterval ↦ L (v t)) (L.continuous.comp hv)
      fun t ↦ by rw [hLexp, hve, comp_apply]]
  have hturn : ∀ a : ℝ, L (a + 1) - L a = L 1 - L 0 := fun a ↦ by
    have hint : ∀ y : ℝ, ∃ n : ℤ, L (y + 1) - L y = n * (2 * π * I) := fun y ↦ by
      have : loopCover γ (y + 1) = loopCover γ y := by simpa using loopCover_add_int γ y 1
      rw [← exp_eq_one_iff, exp_sub, hLexp, hLexp, this, div_self (hne y)]
    simpa using eq_of_continuous_of_forall_exists_int_mul
      ((L.continuous.comp (continuous_add_const (1 : ℝ))).sub L.continuous) hint a 0
  -- the interval over the arc
  set a := min (v 0) (v 1)
  set b := max (v 0) (v 1)
  have hmid : ∀ x ∈ Icc a b, ∃ t, v t = x := fun x hx ↦ mem_range.1 <| by
    rcases le_total (v 0) (v 1) with h | h
    · exact intermediate_value_univ 0 1 hv ⟨(min_eq_left h).ge.trans hx.1,
        hx.2.trans (max_eq_right h).le⟩
    · exact intermediate_value_univ 1 0 hv ⟨(min_eq_right h).ge.trans hx.1,
        hx.2.trans (max_eq_left h).le⟩
  have hab : a ≤ b := min_le_max
  have hba : b < a + 1 := by
    by_contra hcon
    obtain ⟨t, ht⟩ := hmid a (left_mem_Icc.2 hab)
    obtain ⟨t', ht'⟩ := hmid (a + 1) ⟨by linarith, le_of_not_gt hcon⟩
    have heq : t' = t := hinj <| by
      rw [← hve, ← hve, ht, ht']
      simpa using loopCover_add_int γ a 1
    rw [heq, ht] at ht'
    linarith
  have hbound : ∀ t, v t ∈ Icc a b := fun t ↦ by
    have hvinj : Injective v := fun x y h ↦ hinj (by rw [← hve, ← hve, h])
    rcases hv.strictMono_of_inj hvinj with hm | hm
    · exact ⟨(min_le_left _ _).trans (hm.monotone t.2.1), (hm.monotone t.2.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (hm.antitone t.2.2), (hm.antitone t.2.1).trans (le_max_left _ _)⟩
  have hone : ∀ x ∈ Icc b (a + 1), g (loopCover γ x) = 1 := by
    intro x hx
    by_cases hmem : loopCover γ x ∈ range e
    · obtain ⟨t, ht⟩ := hmem
      obtain ⟨k, hk⟩ := hγ.loopCover_eq_iff.1 ((hve t).trans ht)
      -- the point is an end of the arc
      have hend : ∀ t', v t' = a ∨ v t' = b → g (e t') = 1 := by
        intro t' ht'
        have : v t' = v 0 ∨ v t' = v 1 := by
          rcases le_total (v 0) (v 1) with h | h
          · simpa [a, b, min_eq_left h, max_eq_right h] using ht'
          · simpa [a, b, min_eq_right h, max_eq_left h, or_comm] using ht'
        have hz : t' = 0 ∨ t' = 1 := this.imp
          (fun h ↦ hinj (by rw [← hve, ← hve, h])) (fun h ↦ hinj (by rw [← hve, ← hve, h]))
        rcases hz with rfl | rfl <;> assumption
      have hrange : v t ∈ Icc a b := hbound t
      rw [← ht]
      refine hend t ?_
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
        left
        linarith [hrange.1, hx.2]
      · right
        push_cast at hk
        linarith [hrange.2, hx.1]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        linarith [hrange.2, hx.1, hrange.1, hx.2, hba]
    · exact h1 _ (hγ.loopCover_mem x) hmem
  have hconst : L (a + 1) = L b := by
    have hint : ∀ s : unitInterval, ∃ n : ℤ,
        L (b + s * (a + 1 - b)) = n * (2 * π * I) := fun s ↦ by
      rw [← exp_eq_one_iff, hLexp]
      exact hone _ ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
    have hc : Continuous fun s : unitInterval ↦ L (b + s * (a + 1 - b)) :=
      L.continuous.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
    have h := eq_of_continuous_of_forall_exists_int_mul hc hint 1 0
    rwa [Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, add_zero, add_sub_cancel] at h
  rw [hloop, harc, ← hturn a, hconst]
  split_ifs with h
  · simp [a, b, min_eq_left h, max_eq_right h]
  · simp [a, b, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]

/-- **A move of the second coordinate over an arc.**  If a curve in a product over a circle is
moved in the second coordinate over an arc alone, a function without zeros there turns along it as
before plus, up to the sign of the arc, its turning on the moved points in the first fibre. -/
theorem exists_sign_logChange_moved {F : Type*} [TopologicalSpace F] (hγ : IsLoopParam γ S)
    {e : unitInterval → E} (he : Continuous e) (hinj : Injective e) (heS : ∀ t, e t ∈ S) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (ψ : E × F → ℂ) (D : Set F) (p : F) (r : E → F),
      ContinuousOn ψ (S ×ˢ D) → (∀ z ∈ S ×ˢ D, ψ z ≠ 0) → p ∈ D → ContinuousOn r S →
      MapsTo r S D → (∀ y ∈ S, y ∉ range e → r y = p) → r (e 0) = p → r (e 1) = p →
      logChange (fun s : unitInterval ↦ ψ (γ s, r (γ s))) =
        logChange (fun s : unitInterval ↦ ψ (γ s, p)) +
          ε * logChange (fun t ↦ ψ (e 0, r (e t))) := by
  obtain ⟨ε, hε, h⟩ := exists_sign_logChange_of_eq_one hγ he hinj heS
  refine ⟨ε, hε, fun ψ D p r hψ h0 hp hr hrD hoff hr0 hr1 ↦ ?_⟩
  have hmem : ∀ s : unitInterval, γ s ∈ S := fun s ↦ hγ.image ▸ mem_image_of_mem γ s.2
  have hγc : Continuous fun s : unitInterval ↦ γ s :=
    hγ.pl.1.comp_continuous continuous_subtype_val fun s ↦ s.2
  have hnum : ContinuousOn (fun y ↦ ψ (y, r y)) S :=
    hψ.comp (continuousOn_id.prodMk hr) fun y hy ↦ ⟨hy, hrD hy⟩
  have hden : ContinuousOn (fun y ↦ ψ (y, p)) S :=
    hψ.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, hp⟩
  have hn0 : ∀ y ∈ S, ψ (y, r y) ≠ 0 := fun y hy ↦ h0 _ ⟨hy, hrD hy⟩
  have hd0 : ∀ y ∈ S, ψ (y, p) ≠ 0 := fun y hy ↦ h0 _ ⟨hy, hp⟩
  set g : E → ℂ := fun y ↦ ψ (y, r y) / ψ (y, p)
  have hg : ContinuousOn g S := hnum.div hden hd0
  have hg0 : ∀ y ∈ S, g y ≠ 0 := fun y hy ↦ div_ne_zero (hn0 y hy) (hd0 y hy)
  have hone : ∀ y ∈ S, r y = p → g y = 1 := fun y hy he' ↦ by
    show ψ (y, r y) / ψ (y, p) = 1
    rw [he', div_self (hd0 y hy)]
  have hsplit : ∀ u : unitInterval → E, Continuous u → (∀ t, u t ∈ S) →
      logChange (fun t ↦ ψ (u t, r (u t))) =
        logChange (g ∘ u) + logChange (fun t ↦ ψ (u t, p)) := fun u hu huS ↦ by
    refine (congrArg logChange (funext fun t ↦ (div_mul_cancel₀ _ (hd0 _ (huS t))).symm)).trans
      (logChange_mul (γ := g ∘ u) (γ' := fun t ↦ ψ (u t, p)) (hg.comp_continuous hu huS)
        (fun t ↦ hg0 _ (huS t)) (hden.comp_continuous hu huS) fun t ↦ hd0 _ (huS t))
  have hG : Continuous fun q : unitInterval × unitInterval ↦ ψ (e q.1, r (e q.2)) :=
    hψ.comp_continuous ((he.comp continuous_fst).prodMk
      (hr.comp_continuous (he.comp continuous_snd) fun _ ↦ heS _))
      fun q ↦ ⟨heS _, hrD (heS _)⟩
  have hdiag := logChange_diag hG fun q ↦ h0 _ ⟨heS _, hrD (heS _)⟩
  simp only [hr1] at hdiag
  have harc : logChange (g ∘ e) = logChange (fun t ↦ ψ (e 0, r (e t))) := by
    linear_combination hdiag - hsplit e he heS
  rw [hsplit (fun s ↦ γ s) hγc hmem, add_comm (logChange fun s : unitInterval ↦ ψ (γ s, p))]
  congr 1
  exact (h g hg hg0 (fun y hy hy' ↦ hone y hy (hoff y hy hy')) (hone _ (heS 0) hr0)
    (hone _ (heS 1) hr1)).trans (by rw [harc])

end Canon.MarkedSphere.IsLoopParam
