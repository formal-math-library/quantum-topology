import Canon.Lemmas.FurtherNotions.IdealDegree.CountOfDegreeOne
import Canon.Manifold3.GromovNorm.Proofs.Proportionality
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.SimplexBound
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.Smeared

/-!
# The volume of a representation is at most the volume of the manifold

A bounded function of quadruples of points at infinity that the group of a hyperbolic manifold of
finite volume preserves and whose alternating sums over quintuples vanish has a bounded sum over
ideal tetrahedra glued by the group.

## Main results

* `KashaevVolumeConjecture.RepresentationVolume.v3_mul_abs_sum_le`
* `KashaevVolumeConjecture.RepresentationVolume.abs_blochWignerHom_sum_le`
-/

noncomputable section

open Finset Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure MeasureTheory
  FurtherNotions.IdealDegree SingularSubdivision CuspChains FiniteTypeFoundations
  Hyperbolic.CompleteStructure.IsCuspCoordinates
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.RepresentationVolume

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- Values on relative cycles are integral multiples of the value on one with signed count one. -/
theorem exists_multiple (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (W : SChain X 3 →ₗ[ℤ] Filter.Germ (ae (volume : Measure UpperHalfSpace)) ℤ × ℝ) :
    letI := cuspAction hΓ
    (∀ e : SChain X 3, (∀ τ ∈ e.support, Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      W e = 0) →
    (∀ c : SChain X 4, W (sbdry X 3 c) = 0) →
    ∀ z₁ z : SChain X 3,
      (∀ τ ∈ (sbdry X 2 z₁).support, Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      (∀ τ ∈ (sbdry X 2 z).support, Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      (W z₁).1 = ((fun _ => 1 : UpperHalfSpace → ℤ) : Filter.Germ _ _) →
      ∃ N : ℤ, (W z).1 = ((fun _ => N : UpperHalfSpace → ℤ) : Filter.Germ _ _) ∧
        (W z).2 = N * (W z₁).2 := by
  let _ := cuspAction hΓ
  intro hWe hWb z₁ z hz₁ hz h1
  obtain ⟨n, n', key⟩ := h.exists_zsmul_value_eq hΓ W hWe hWb z z₁ hz hz₁
  let G := Filter.Germ.coeAddHom (M := ℤ) (ae (volume : Measure UpperHalfSpace))
  obtain ⟨f, hf⟩ : ∃ f : UpperHalfSpace → ℤ, G f = (W z).1 := Quotient.exists_rep (W z).1
  have h1' : (W z₁).1 = G fun _ => 1 := h1
  have hn' : n' ≠ 0 := by
    rintro rfl
    have h0 := congrArg Prod.fst (key 0 1 (by simp))
    rw [zero_smul, one_smul, h1'] at h0
    obtain ⟨p, hp⟩ := (Filter.Germ.coe_eq.1 h0).exists
    exact zero_ne_one hp
  have h2 := key n' n (mul_comm _ _)
  have h3 := congrArg Prod.fst h2
  rw [Prod.smul_fst, Prod.smul_fst, h1', ← hf, ← map_zsmul, ← map_zsmul] at h3
  have h4 := Filter.Germ.coe_eq.1 h3
  obtain ⟨p₀, hp₀⟩ := h4.exists
  have hp₀' : n' * f p₀ = n := by simpa using hp₀
  refine ⟨f p₀, ?_, ?_⟩
  · rw [← hf]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [h4] with p hp
    have hp' : n' * f p = n := by simpa using hp
    exact mul_left_cancel₀ hn' (hp'.trans hp₀'.symm)
  · have h5 := congrArg Prod.snd h2
    rw [Prod.smul_snd, Prod.smul_snd, zsmul_eq_mul, zsmul_eq_mul, ← hp₀', Int.cast_mul,
      mul_assoc] at h5
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hn') h5

/-- **The sum of a bounded cocycle over glued ideal tetrahedra is bounded** by its bound times the
volume of the manifold over the volume of the regular ideal simplex, for every covering of a point.
-/
theorem v3_mul_abs_sum_le (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume ≠ ⊤) {V : (Fin 4 → OnePoint ℂ) → ℝ} {M : ℝ} (hM : ∀ x, |V x| ≤ M)
    {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → UpperHalfSpace} {c : ℤ}
    (hc : ∀ᵐ p : UpperHalfSpace, ∑ t, ε t * signedCount S (infinityVector ∘ x t) p = c) :
    letI := infinityAction hΓ
    (∀ (γ : S.Γ) (x : Fin 4 → OnePoint ℂ), V (fun i => γ • x i) = V x) →
    (∀ x : OnePoint ℂ, V (fun _ => x) = 0) →
    (∀ x : Fin 5 → OnePoint ℂ, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • V (x ∘ i.succAbove) = 0) →
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    v3 * |∑ t, ε t • V (x t)| ≤ |(c : ℝ)| * (M * S.volume.toReal) := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  classical
  intro hsym hsym₀ hsum hglue
  obtain ⟨θ, hθ, hθ₀⟩ := h.exists_centreMap hΓ
  obtain ⟨W, hWσ, hWe, hWb, hW⟩ := h.exists_tupleValue_of_centreMap hΓ
    (fun x => (countGerm S (infinityVector ∘ x), V x)) hθ hθ₀
    (fun γ x => Prod.ext (congrArg Filter.Germ.ofFun (signedCount_infinityVector_smul hΓ γ x))
      (hsym γ x))
    (fun x => Prod.ext (congrArg Filter.Germ.ofFun (funext fun p =>
      signedCount_infinityVector_of_not_injective (x := fun _ => x)
        (fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)) p)) (hsym₀ x))
    (fun x => Prod.ext (by
      rw [Prod.fst_sum]
      exact sum_countGerm_eq_zero (x := infinityVector ∘ x) fun i =>
        infinityVector_mem_causal (x i)) (by
      rw [Prod.snd_sum]
      exact hsum x))
  obtain ⟨n₁, ε₁, pair₁, x₁, y₁, hpair₁, hsign₁, hglue₁, hc₁⟩ :=
    exists_glued_signedCount_eq_one hΓ h
  obtain ⟨z₁, hz₁, hW₁⟩ := hW ε₁ pair₁ hpair₁ hsign₁ x₁ y₁ hglue₁
  obtain ⟨z₀, hz₀, hW₀⟩ := hW ε pair hpair hsign x y hglue
  have hfst₁ : (W z₁).1 = ((fun _ => 1 : UpperHalfSpace → ℤ) : Filter.Germ _ _) := by
    rw [hW₁, Prod.fst_sum]
    exact (sum_smul_countGerm ε₁ fun t => infinityVector ∘ x₁ t).trans (Filter.Germ.coe_eq.2 hc₁)
  have mult := fun z hz => exists_multiple hΓ h W hWe hWb z₁ z hz₁ hz hfst₁
  set d := (W z₁).2
  have hd : ∑ t, ε t • V (x t) = c * d := by
    obtain ⟨N, hN, hNd⟩ := mult z₀ hz₀
    rw [hW₀, Prod.fst_sum] at hN
    have hN' := Filter.Germ.coe_eq.1
      ((sum_smul_countGerm ε fun t => infinityVector ∘ x t).symm.trans hN)
    obtain ⟨p, hp, hp'⟩ := (hN'.and hc).exists
    rw [hW₀, Prod.snd_sum] at hNd
    rw [show c = N from hp'.symm.trans hp]
    exact hNd
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => ∞)
  have key : ∀ η : ℝ, 0 < η → η < v3 → (v3 - η) * |d| ≤ M * S.volume.toReal := by
    intro η hη hη'
    obtain ⟨U, hU, hUne, hUd⟩ := h.exists_isOpen_disjoint_ends hΓ
    obtain ⟨T, w, hbal, hnorm, hfreq⟩ := exists_isBalanced S hΓ hvol (h.isCompact_compl_ends hΓ)
      (hUne.mono (interior_maximal (Set.disjoint_right.1 hUd.symm) hU)) hη hη'
    obtain ⟨j, r, n, hw, hrel⟩ := exists_integral_weights T w
    have hbal' : ∀ i, IsBalanced S ((h.ballSystem hΓ).ends (projMap S))ᶜ T (n i) :=
      fun i e a ha => hrel _ (filter_subset _ _) (hbal e a ha) i
    have hWs : ∀ v : Fin 4 → UpperHalfSpace, W (straightChain S v) =
        (countGerm S (infinityVector ∘ θ ∘ v), V (θ ∘ v)) := fun v => by
      have e : (fun i => θ (Manifold3.Straighten.straightSimplex v (stdSimplex.vertex i))) =
          θ ∘ v := funext fun i => congrArg θ (Manifold3.Straighten.straightPoint_vertex v i)
      refine (hWσ _).trans ?_
      rw [e]
    have hmult := fun i => mult _ (IsBalanced.range_subset_ends hΓ h (hbal' i))
    simp only [map_sum, map_smul, hWs, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] at hmult
    choose N hN hNd using hmult
    have hcount : ∀ᵐ q : UpperHalfSpace, ∀ i,
        ∑ v ∈ T, n i v * signedCount S (infinityVector ∘ θ ∘ v) q = N i := ae_all_iff.2 fun i => by
      let G := Filter.Germ.coeAddHom (M := ℤ) (ae (volume : Measure UpperHalfSpace))
      have e : G (∑ v ∈ T, n i v • signedCount S (infinityVector ∘ θ ∘ v)) = G fun _ => N i := by
        rw [map_sum]
        simp only [map_zsmul]
        exact hN i
      filter_upwards [Filter.Germ.coe_eq.1 e] with q hq
      rw [← hq, Finset.sum_apply]
      rfl
    have hmove := ae_all_iff.2 fun i => IsBalanced.ae_sum_signedCount_eq hΓ h hθ hθ₀ (hbal' i)
    obtain ⟨q, ⟨hqK, hq⟩, hq₁, hq₂⟩ := (hfreq.and_eventually (hcount.and hmove)).exists
    have hsplit : ∀ f : (Fin 4 → UpperHalfSpace) → ℝ,
        ∑ v ∈ T, w v * f v = ∑ i, r i * ∑ v ∈ T, n i v * f v := fun f => by
      rw [sum_congr rfl fun v hv => by rw [hw v hv, sum_mul], sum_comm]
      exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => mul_assoc _ _ _
    have hN₁ : ∑ i, r i * N i = -1 := by
      rw [← hq, hsplit]
      refine sum_congr rfl fun i _ => ?_
      rw [← hq₁ i, hq₂ i hqK]
      push_cast
      rfl
    have hV : ∑ v ∈ T, w v * V (θ ∘ v) = -d := by
      rw [hsplit, ← neg_one_mul, ← hN₁, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← hNd i]
      simp only [zsmul_eq_mul]
    rw [← le_div_iff₀' (sub_pos.2 hη'), ← abs_neg, ← hV, mul_div_assoc]
    calc |∑ v ∈ T, w v * V (θ ∘ v)| ≤ ∑ v ∈ T, |w v| * M :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
      _ ≤ M * (S.volume.toReal / (v3 - η)) := by
          rw [← sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hnorm hM₀
  have hle : v3 * |d| ≤ M * S.volume.toReal := by
    have hv := Manifold3.GromovThurston.v3_pos
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hη : 0 < min (v3 / 2) (ε / (|d| + 1)) := lt_min (half_pos hv) (by positivity)
    have h1 := key _ hη ((min_le_left _ _).trans_lt (half_lt_self hv))
    have h2 : min (v3 / 2) (ε / (|d| + 1)) * |d| ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg d)).trans (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg d])
    rw [sub_mul] at h1
    linarith
  rw [hd, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- **The volume of a representation is at most the volume of the manifold.** Let a map of the
points at infinity carry the group of an oriented hyperbolic manifold of finite volume to fractional
linear maps.  The signed volume of the images of ideal tetrahedra that are glued by the group and
cover almost every point `c` times is at most `|c|` times the volume of the manifold. -/
theorem abs_blochWignerHom_sum_le (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume ≠ ⊤) {φ : OnePoint ℂ → OnePoint ℂ}
    {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → UpperHalfSpace} {c : ℤ}
    (hc : ∀ᵐ p : UpperHalfSpace, ∑ t, ε t * signedCount S (infinityVector ∘ x t) p = c) :
    letI := infinityAction hΓ
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, φ (γ • w) = moebiusAtInfinity A (φ w)) →
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    |blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t))| ≤ |(c : ℝ)| * S.volume.toReal := by
  let _ := infinityAction hΓ
  intro hφ hglue
  have key := v3_mul_abs_sum_le hΓ h hvol
    (V := fun x => blochWignerHom (PreBloch.tupleSymbol (φ ∘ x)))
    (fun x => abs_blochWignerHom_tupleSymbol_le _) hpair hsign hc (fun γ x => by
      obtain ⟨A, hA⟩ := hφ γ
      exact congrArg blochWignerHom ((congrArg PreBloch.tupleSymbol
        (funext fun i => hA (x i))).trans (PreBloch.tupleSymbol_moebius A (φ ∘ x))))
    (fun x => by
      rw [PreBloch.tupleSymbol_of_not_injective fun h =>
        absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide), map_zero])
    (fun x => by
      have h1 := congrArg blochWignerHom (PreBloch.sum_tupleSymbol_eq_zero (φ ∘ x))
      simp only [map_sum, map_zsmul, map_zero] at h1
      exact h1) hglue
  have hv := Manifold3.GromovThurston.v3_pos
  simp only [map_sum, map_zsmul]
  rw [mul_left_comm] at key
  exact le_of_mul_le_mul_left key hv

end KashaevVolumeConjecture.RepresentationVolume
