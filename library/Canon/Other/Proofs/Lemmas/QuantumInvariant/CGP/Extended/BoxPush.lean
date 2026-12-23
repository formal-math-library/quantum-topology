import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.QuantumInvariant.CGP.Extension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing closed sets out of the box of a modification

A closed set that misses a closed set meeting the box in the vertical axis only is pushed out of
the box radially from the axis, by an isotopy that rests near the second set. In a manifold the
same holds in the image of the box under a chart.

## Main results

* `Canon.ColouredTriple.exists_ambientIsotopy_off_modificationBox`
* `Canon.ColouredTriple.exists_isotopy_off_modificationBox`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The box of a modification is compact. -/
lemma isCompact_modificationBox : IsCompact modificationBox := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [modificationBox, ofPred_and]
    exact (isClosed_Icc.preimage (by fun_prop)).inter
      ((isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Icc.preimage (by fun_prop)))
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 5)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := hx
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith

/-- A solution of `w' = a w` with `0 ≤ a ≤ M` moves away from zero. -/
private lemma moves_away {w a : ℝ → ℝ} {M : ℝ} (hw : ∀ u, HasDerivAt w (a u * w u) u)
    (ha : ∀ u, 0 ≤ a u ∧ a u ≤ M) {u v : ℝ} (huv : u ≤ v) :
    (0 ≤ w u → w u ≤ w v) ∧ (w u ≤ 0 → w v ≤ w u) := by
  have key : ∀ {g : ℝ → ℝ}, (∀ t, HasDerivAt g (a t * g t) t) → 0 ≤ g u → g u ≤ g v := by
    intro g hg h0
    have hc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
    have hpos : ∀ t, 0 ≤ g t := by
      intro t
      by_contra hn
      push Not at hn
      obtain ⟨t₀, -, ht₀⟩ := intermediate_value_uIcc (a := u) (b := t) hc.continuousOn
        (show (0 : ℝ) ∈ uIcc (g u) (g t) from ⟨min_le_of_right_le hn.le, le_max_of_le_left h0⟩)
      have := eq_zero_of_abs_deriv_le_mul hg (M := M)
        (fun t => by rw [abs_mul, abs_of_nonneg (ha t).1]; gcongr; exact (ha t).2) ht₀ t
      exact hn.ne this
    exact monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv.symm ▸ mul_nonneg (ha t).1 (hpos t)) huv
  refine ⟨key hw, fun h => ?_⟩
  have := key (g := fun t => -w t) (fun t => ((hw t).neg).congr_deriv (by ring))
    (neg_nonneg.2 h)
  linarith

/-- A closed set off a closed set that meets the box in the axis only is pushed out of the box by
an isotopy of compact support off the latter. -/
theorem exists_ambientIsotopy_off_modificationBox {F K : Set E3} (hF : IsClosed F)
    (hK : IsClosed K) (hFK : Disjoint F K)
    (haxis : ∀ z ∈ Icc (0 : ℝ) 2, !₂[1, 0, z] ∈ F)
    (hbox : ∀ x ∈ F ∩ modificationBox, x 0 = 1 ∧ x 1 = 0) :
    ∃ (H : AmbientIsotopy) (C : Set E3), IsCompact C ∧ Disjoint C F ∧
      (∀ t x, x ∉ C → H.toFun t x = x) ∧ Disjoint (H.toFun 1 '' K) modificationBox := by
  let ρ : E3 → ℝ := fun x => (x 0 - 1) ^ 2 + x 1 ^ 2
  have hρ : Continuous ρ := by fun_prop
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K ∩ modificationBox, c ≤ ρ x := by
    rcases (K ∩ modificationBox).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x, hx, hmin⟩ :=
      (isCompact_modificationBox.inter_left hK).exists_isMinOn h hρ.continuousOn
    refine ⟨ρ x, lt_of_le_of_ne (by positivity) fun h0 => ?_, fun y hy => hmin hy⟩
    have h' : (x 0 - 1) ^ 2 = 0 ∧ x 1 ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0.symm
    have e : x = !₂[1, 0, x 2] := by
      ext k
      fin_cases k
      · simpa [sub_eq_zero] using h'.1
      · simpa using h'.2
      · simp
    exact disjoint_left.1 hFK (e ▸ haxis _ hx.2.2.2) hx.1
  let P := modificationBox ∩ {x | c ≤ ρ x}
  have hP : IsCompact P :=
    isCompact_modificationBox.inter_right (isClosed_le continuous_const hρ)
  have hPF : P ⊆ Fᶜ := fun x hx hxF => by
    obtain ⟨h0, h1⟩ := hbox x ⟨hxF, hx.1⟩
    have : c ≤ ρ x := hx.2
    simp only [ρ, h0, h1] at this
    norm_num at this
    linarith
  obtain ⟨C, hC, hPC, hCF⟩ := exists_compact_between hP hF.isOpen_compl hPF
  obtain ⟨ν, hν1, hν0, hνI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hP.isClosed hPC
  have hνs : ContDiff ℝ ∞ ν := contMDiff_iff_contDiff.1 ν.contMDiff
  let T : ℝ := 6 / c
  have hT : 0 < T := div_pos (by norm_num) hc
  let w : E3 → E3 := fun x =>
    (x 0 - 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + x 1 • EuclideanSpace.single 1 1
  let V : E3 → E3 := fun x => (T * ν x) • w x
  have hVs : ContDiff ℝ ∞ V := (contDiff_const.mul hνs).smul (by fun_prop)
  have hV0 : ∀ x ∉ C, V x = 0 := fun x hx => by simp [V, hν0 x hx]
  have hVc : HasCompactSupport V := HasCompactSupport.intro hC hV0
  obtain ⟨H, hH, -⟩ := AmbientIsotopy.exists_flowsAlong hVs hVc
  refine ⟨H, C, hC, disjoint_left.2 fun x hx => hCF hx,
    fun t x hx => hH.toFun_eq_self hVs hVc (hV0 x hx) t, disjoint_left.2 ?_⟩
  rintro _ ⟨x, hxK, rfl⟩ hmem
  let γ : ℝ → E3 := fun u => H.toFun u x
  let a : ℝ → ℝ := fun u => T * ν (γ u)
  have ha : ∀ u, 0 ≤ a u ∧ a u ≤ T := fun u =>
    ⟨mul_nonneg hT.le (hνI _).1, mul_le_of_le_one_right hT.le (hνI _).2⟩
  have hco : ∀ (k : Fin 3) u, HasDerivAt (fun v => γ v k) (a u * w (γ u) k) u := fun k u =>
    HasDerivAt.congr_deriv (f := fun v => γ v k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u (hH x u))
      (by simp [V, a, γ, smul_eq_mul])
  have d0 : ∀ u, HasDerivAt (fun v => γ v 0 - 1) (a u * (γ u 0 - 1)) u := fun u =>
    ((hco 0 u).sub_const 1).congr_deriv (by simp [w])
  have d1 : ∀ u, HasDerivAt (fun v => γ v 1) (a u * γ u 1) u := fun u =>
    (hco 1 u).congr_deriv (by simp [w])
  have d2 : ∀ u v, γ u 2 = γ v 2 := by
    refine is_const_of_deriv_eq_zero (f := fun u => γ u 2) (fun u => (hco 2 u).differentiableAt)
      fun u => ?_
    rw [(hco 2 u).deriv]
    simp [w]
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ modificationBox := by
    intro u hu
    obtain ⟨⟨p, p'⟩, ⟨q, q'⟩, hz⟩ := (hmem : γ 1 ∈ modificationBox)
    have m0 := moves_away d0 ha hu.2
    have m1 := moves_away d1 ha hu.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, d2 1 u ▸ hz⟩
    · rcases le_total 0 (γ u 0 - 1) with h | h <;> [skip; have := m0.2 h] <;> linarith
    · rcases le_total 0 (γ u 0 - 1) with h | h <;> [have := m0.1 h; skip] <;> linarith
    · rcases le_total 0 (γ u 1) with h | h <;> [skip; have := m1.2 h] <;> linarith
    · rcases le_total 0 (γ u 1) with h | h <;> [have := m1.1 h; skip] <;> linarith
  have hγ0 : γ 0 = x := H.map_zero x
  have hρd : ∀ u, HasDerivAt (fun v => ρ (γ v)) (2 * a u * ρ (γ u)) u := fun u =>
    (((d0 u).pow 2).add ((d1 u).pow 2)).congr_deriv (by simp [ρ]; ring)
  have hρm : Monotone fun v => ρ (γ v) := monotone_of_deriv_nonneg
    (fun u => (hρd u).differentiableAt) fun u => (hρd u).deriv.symm ▸
      mul_nonneg (mul_nonneg zero_le_two (ha u).1) (by positivity)
  have hgrow : ∀ u ∈ interior (Icc (0 : ℝ) 1), 12 ≤ deriv (fun v => ρ (γ v)) u := fun u hu => by
    have hu' := interior_subset hu
    have hc' : c ≤ ρ (γ u) :=
      (hcK x ⟨hxK, hγ0 ▸ hin 0 (left_mem_Icc.2 zero_le_one)⟩).trans
        ((congrArg ρ hγ0).symm.le.trans (hρm hu'.1))
    have hν : ν (γ u) = 1 := hν1.self_of_nhdsSet _ ⟨hin u hu', hc'⟩
    rw [(hρd u).deriv]
    have : T * c = 6 := div_mul_cancel₀ _ hc.ne'
    simp only [a, hν, mul_one]
    nlinarith
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) 1)
    (fun u _ => (hρd u).continuousAt.continuousWithinAt)
    (fun u _ => (hρd u).differentiableAt.differentiableWithinAt) hgrow 0
    (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) zero_le_one
  obtain ⟨⟨p, p'⟩, ⟨q, q'⟩, -⟩ := (hmem : γ 1 ∈ modificationBox)
  have h0 : (0 : ℝ) ≤ ρ (γ 0) := by positivity
  have h1 : ρ (γ 1) ≤ 5 := by simp only [ρ]; nlinarith
  linarith

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- In a manifold a closed set off a closed set `F` that meets the image of the box in that of the
axis only is pushed out of the image of the box by an isotopy resting near `F`. -/
theorem exists_isotopy_off_modificationBox (o : ManifoldOrientation (𝓡 3) M) {φ : E3 → M}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ) {F K : Set M}
    (hF : IsClosed F) (hK : IsClosed K) (hFK : Disjoint F K)
    (haxis : ∀ z ∈ Icc (0 : ℝ) 2, φ !₂[1, 0, z] ∈ F)
    (hbox : ∀ x ∈ modificationBox, φ x ∈ F → x 0 = 1 ∧ x 1 = 0) :
    ∃ S : ℝ → (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M), Continuous (fun p : ℝ × M => S p.1 p.2) ∧
      (∀ x, S 0 x = x) ∧ IsOrientationPreserving o o (S 1) ∧
      (∃ U, IsOpen U ∧ F ⊆ U ∧ ∀ t, ∀ x ∈ U, S t x = x) ∧
      Disjoint (S 1 '' K) (φ '' modificationBox) := by
  have hφs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun x => (hφ x).contMDiffAt
  obtain ⟨H, C, hC, hCF, hHC, hout⟩ := exists_ambientIsotopy_off_modificationBox
    (hF.preimage hφs.continuous) (hK.preimage hφs.continuous) (hFK.preimage φ) haxis
    fun x hx => hbox x hx.2 hx.1
  have hd : ∀ s p, Bijective (mfderiv (𝓡 3) (𝓡 3) (H.toFun s) p) := fun s p =>
    bijective_differential (E := E3) (F := E3)
      (Diffeomorph.isLocalDiffeomorph
        (⟨⟨H.toFun s, H.invFun s, H.left_inv s, H.right_inv s⟩,
          (H.smooth_at s).contMDiff, (H.smooth_inv_at s).contMDiff⟩ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) p)
      (by simp)
  obtain ⟨S, hS, hSin, hSid, hSout⟩ := exists_diffeomorph_extend (F := M) (P := ℝ)
    (.of_continuous_injective_isOpenMap hφs.continuous hinj
      (IsLocalDiffeomorph.isOpenMap fun x => hφ x)) hφs
    (fun p => bijective_differential (E := E3) (F := E3) (hφ p) (by simp))
    (g := H.toFun) (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contMDiff_iff_contDiff.2 H.smooth)
    (fun s => ⟨fun a b h => by simpa [H.left_inv] using congrArg (H.invFun s) h,
      fun y => ⟨_, H.right_inv s y⟩⟩) hd hC hHC
  have h0 : ∀ x, S 0 x = x := hSid 0 (funext H.map_zero)
  refine ⟨S, hS.continuous, h0, fun x => ?_, ⟨(φ '' C)ᶜ,
    (hC.image hφs.continuous).isClosed.isOpen_compl, fun x hx => ?_, fun t x hx => hSout t x hx⟩,
    disjoint_left.2 ?_⟩
  · have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
    refine preservesOrientation_family (f := fun p : ℝ × M => S p.1 p.2)
      (fun t => (hS.of_le (by simp)).contMDiffAt)
      (fun t => ((S t).mfderivToContinuousLinearEquiv (by simp) x).bijective) _ o ?_
    rw [show (fun z => S 0 z) = id from funext h0, h0]
    exact isOrientationPreserving_id o x
  · rintro ⟨p, hp, rfl⟩
    exact disjoint_left.1 hCF hp hx
  · rintro _ ⟨y, hy, rfl⟩ ⟨q, hq, e⟩
    by_cases h : y ∈ range φ
    · obtain ⟨p, rfl⟩ := h
      rw [hSin] at e
      exact disjoint_left.1 hout ⟨p, hy, (hinj e).symm⟩ hq
    · rw [hSout 1 y fun hy' => h (image_subset_range _ _ hy')] at e
      exact h ⟨q, e⟩

end Canon.ColouredTriple

end
