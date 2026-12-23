/-
Signs of crossings in a chart and sides of a curve along a line.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Band
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.SignChanges
import Canon.Trisection.Proofs.Loose.Basic

/-!
# Charts for the boxes

In a connected chart the sign of a frame is the sign of the determinant of its coordinates, up to
one sign of the chart.  Along a function with simple zeros the sign changes at every zero.

## Main results

* `HandleCalculus.exists_chartSign`: the sign of a chart.
* `HandleCalculus.velocity_eq_of_chart`: a velocity in coordinates.
* `HandleCalculus.pos_iff_even_card`: the sign from the parity of the zeros before.
-/

open Set Function Module Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {κ : ℝ × ℝ → F}

/-- In a connected chart a frame is positive according to the determinant of its coordinates. -/
theorem exists_chartSign (o : ManifoldOrientation (𝓡 2) F) {s : Set (ℝ × ℝ)}
    (hs : IsPreconnected s) (hne : s.Nonempty)
    (hsm : ∀ q ∈ s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ q)
    (hb : ∀ q ∈ s, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q)) :
    ∃ χ : ℤˣ, ∀ q ∈ s, ∀ v w : ℝ × ℝ,
      (IsPositivePair o (κ q) (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q v)
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q w) ↔ 0 < ((χ : ℤ) : ℝ) * Link.planeCross v w) := by
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  obtain ⟨q₀, hq₀⟩ := hne
  let ρ := ManifoldOrientation.ofVectorSpace (pushOrientation
    (LinearEquiv.ofBijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q₀).toLinearMap (hb q₀ hq₀)).symm
    (o.orient (κ q₀)))
  have hρ : ∀ q ∈ s, PreservesOrientationAt ρ o κ q := fun q hq =>
    PreservesOrientationAt.of_isPreconnected hs (fun y hy => (hsm y hy).of_le (by simp)) hb hq₀
      (show PreservesOrientationAt ρ o κ q₀ from (preservesOrientation_push
        (LinearEquiv.ofBijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q₀).toLinearMap
          (hb q₀ hq₀)).symm (o.orient (κ q₀))).symm fun v => LinearEquiv.symm_apply_apply _ v) hq
  let B := (Basis.finTwoProd ℝ).reindex (finCongr h2.symm)
  have hdet : ∀ v w : ℝ × ℝ, B.det (![v, w] ∘ Fin.cast h2) = Link.planeCross v w := fun v w => by
    rw [Basis.det_reindex]
    simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Function.comp_def,
      Link.planeCross, mul_comm]
  have htr : ∀ q ∈ s, ∀ v w : ℝ × ℝ,
      (IsPositivePair o (κ q) (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q v)
          (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q w) ↔
        IsPositiveFrame (ρ.orient q₀) (![v, w] ∘ Fin.cast h2)) := fun q hq v w => by
    obtain ⟨e, he⟩ := hρ q hq
    rw [show ρ.orient q₀ = ρ.orient q from rfl, he, IsPositivePair]
    refine iff_of_eq (congrArg₂ _ rfl (funext fun r => ?_))
    simp only [frameMap, comp_apply]
    rw [show Fin.cast h2 (Fin.cast e r) = Fin.cast finrank_euclideanSpace_fin r from Fin.ext rfl]
    generalize Fin.cast finrank_euclideanSpace_fin r = u
    fin_cases u <;> rfl
  rcases B.orientation_eq_or_eq_neg (ρ.orient q₀) with ho | ho
  · refine ⟨1, fun q hq v w => ?_⟩
    rw [htr q hq, ho, Basis.isPositiveFrame_orientation, hdet]
    simp
  · refine ⟨-1, fun q hq v w => ?_⟩
    rw [htr q hq, ho]
    unfold Basis.orientation
    rw [isPositiveFrame_neg_rayOfNeZero, hdet]
    simp

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a curve in coordinates of a chart. -/
theorem velocity_eq_of_chart {γ : SimpleClosedCurve (𝓡 2) F} {t : ℝ} {ξ η : ℝ → ℝ}
    (h : ∀ᶠ u in 𝓝 t, κ (ξ u, η u) = γ u) (hξ : DifferentiableAt ℝ ξ t)
    (hη : DifferentiableAt ℝ η t) (hκ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ (ξ t, η t)) :
    γ.velocity t =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (ξ t, η t) (deriv ξ t, deriv η t) := by
  have hd : HasFDerivAt (fun u => (ξ u, η u))
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv ξ t, deriv η t)) t :=
    (hξ.hasDerivAt.prodMk hη.hasDerivAt).hasFDerivAt
  have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) t (g := κ) (f := fun u => (ξ u, η u))
    (hκ.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at hc
  have he : γ.toFun =ᶠ[𝓝 t] κ ∘ fun u => (ξ u, η u) := h.mono fun u hu => hu.symm
  refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
    (he.mfderiv_eq.trans hc) : γ.velocity t = _).trans ?_
  exact congrArg (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (ξ t, η t)) (one_smul ℝ _)

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- The sign of a function with simple zeros is read off from the parity of the zeros before. -/
theorem pos_iff_even_card {f : ℝ → ℝ} {l r : ℝ} (T : Finset ℝ)
    (hT : ∀ t, t ∈ T ↔ t ∈ Icc l r ∧ f t = 0) (hc : ContinuousOn f (Icc l r)) (hl : f l ≠ 0)
    (hd : ∀ t ∈ T, deriv f t ≠ 0) {x : ℝ} (hx : x ∈ Icc l r) :
    (f x ≠ 0 → (0 < f x ↔ (0 < f l ↔ Even (T.filter (· < x)).card))) ∧
      (f x = 0 → (0 < deriv f x ↔ ¬(0 < f l ↔ Even (T.filter (· < x)).card))) := by
  classical
  have regular : ∀ y ∈ Icc l r, f y ≠ 0 →
      (0 < f y ↔ (0 < f l ↔ Even (T.filter (· < y)).card)) := by
    intro y hy hy0
    have hsum := two_mul_sum_signOf_deriv (g := f) (T.filter (· < y)) hy.1
      (hc.mono (Icc_subset_Icc le_rfl hy.2))
      (fun t => by
        rw [Finset.mem_filter, hT]
        exact ⟨fun ⟨⟨ht, h0⟩, hlt⟩ => ⟨⟨ht.1, hlt.le⟩, h0⟩, fun ⟨ht, h0⟩ =>
          ⟨⟨⟨ht.1, ht.2.trans hy.2⟩, h0⟩, ht.2.lt_of_ne fun he => hy0 (he ▸ h0)⟩⟩)
      hl hy0 fun t ht => hd t (Finset.mem_filter.1 ht).1
    have hpar : ∀ S : Finset ℝ,
        (Even (∑ t ∈ S, signOf (deriv f t)) ↔ Even (S.card : ℤ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        push_cast
        have : ¬Even (signOf (deriv f a)) := by unfold signOf; split_ifs <;> decide
        simp [Int.even_add, ih, this]
    have hp := hpar (T.filter (· < y))
    rw [Int.even_coe_nat] at hp
    rw [← hp]
    by_cases h1 : 0 < f y <;> by_cases h2 : 0 < f l <;> simp only [signOf, h1, h2, if_true,
      if_false] at hsum ⊢
    · exact iff_of_true trivial (iff_of_true trivial ⟨0, by omega⟩)
    · refine iff_of_true trivial (iff_of_false not_false ?_)
      rintro ⟨m, hm⟩
      omega
    · refine iff_of_false not_false fun h => ?_
      obtain ⟨m, hm⟩ := h.1 trivial
      omega
    · refine iff_of_false not_false fun h => ?_
      exact h.2 ⟨0, by omega⟩
  refine ⟨fun h => regular x hx h, fun h0 => ?_⟩
  have hmem : x ∈ T := (hT x).2 ⟨hx, h0⟩
  have hlx : l < x := hx.1.lt_of_ne fun h => hl (h ▸ h0)
  obtain ⟨a, hax, hla, hno⟩ : ∃ a, a < x ∧ l ≤ a ∧ ∀ t ∈ T, t < x → t ≤ a := by
    by_cases hne : (T.filter (· < x)).Nonempty
    · obtain ⟨m, hm, hmax⟩ := (T.filter (· < x)).exists_max_image id hne
      obtain ⟨hmT, hmx⟩ := Finset.mem_filter.1 hm
      exact ⟨m, hmx, ((hT m).1 hmT).1.1, fun t ht htx => hmax t (Finset.mem_filter.2 ⟨ht, htx⟩)⟩
    · exact ⟨l, hlx, le_rfl, fun t ht htx => absurd ⟨t, Finset.mem_filter.2 ⟨ht, htx⟩⟩ hne⟩
  obtain ⟨v, hv, hv0, hvs⟩ := exists_sides_left hax h0 (hd x hmem)
  have hvI : v ∈ Icc l r := ⟨hla.trans hv.1.le, hv.2.le.trans hx.2⟩
  have heq : T.filter (· < v) = T.filter (· < x) := Finset.filter_congr fun t ht =>
    ⟨fun h => h.trans hv.2, fun h => (hno t ht h).trans_lt hv.1⟩
  rw [← heq, ← regular v hvI hv0, hvs, not_not]

end HandleCalculus

end
