/-
Blanchet's decomposition of the quantum SU(2) invariant over spin structures: proof.
-/
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Bridge.Proofs.SpinModular.FrameClasses.ParityEquiv
import Canon.Bridge.Proofs.SpinModular.SU2.SpinStructures
import Canon.Bridge.Proofs.WRT.WittenValueUnique
import Canon.WRT.SpinRefinement.Statements

/-!
# The quantum `SU(2)` invariant as a sum over spin structures: proof

The spin values of a presentation are the normalised brackets of its solutions of the linking
equations, those of the other parities vanish, and their sum is the invariant.

## Main results

* `WRT.kirbyMelvin_spin_decomposition_proved`
-/

open scoped Manifold ContDiff
open Metric Module Canon _root_.SpinModular

namespace WRT

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [ConnectedSpace M] in
/-- The invariant is unchanged by homeomorphisms that preserve orientation. -/
theorem IsKirbyMelvinValue.eq_of_homeomorphPreserves {r : ℕ} {M' : Type} [TopologicalSpace M']
    [T2Space M'] [CompactSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (f : M ≃ₜ M') (hf : o.HomeomorphPreserves o' f) {z z' : ℂ}
    (hz : IsKirbyMelvinValue r M o z) (hz' : IsKirbyMelvinValue r M' o' z') : z = z' := by
  obtain ⟨s, hs, rfl⟩ := IsKirbyMelvinValue.exists_isValue
    (M := ({ carrier := M, orientation := o } : BordismB.ClosedOrientedManifold 3)) hz
  obtain ⟨s', hs', rfl⟩ := IsKirbyMelvinValue.exists_isValue
    (M := ({ carrier := M', orientation := o' } : BordismB.ClosedOrientedManifold 3)) hz'
  obtain ⟨a, ha, hroot⟩ := exists_wittenRoot_eq_neg (Nat.le_of_succ_le hz.1)
  rw [hroot] at hs hs'
  rw [hs.eq_of_areOrientedHomeomorphic (Or.inr ⟨Nat.le_of_succ_le hz.1, ha⟩) hs'
      ⟨f, (o.homeomorphPreserves_toOther_iff o' f).2 hf⟩,
    Canon.bettiNumber_congr ℚ f.toHomotopyEquiv 1]

/-- Spin values of structures that correspond under an orientation-preserving diffeomorphism
agree. -/
theorem IsKirbyMelvinSpinValue.eq_of_isPullback {k : ℕ} (hk : k % 4 = 2) {M' : Type}
    [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {p₀ : Manifold.OrientedFrameBundle o}
    {p₀' : Manifold.OrientedFrameBundle o'} {σ : Manifold.SpinStructureB o p₀}
    {σ' : Manifold.SpinStructureB o' p₀'} {z z' : ℂ} (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M')
    (hΦ : o.Preserves o' Φ)
    (hσ : Manifold.GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) σ Φ σ')
    (hz : IsKirbyMelvinSpinValue (k + 2) σ z) (hz' : IsKirbyMelvinSpinValue (k + 2) σ' z') :
    z = z' := by
  classical
  have := Sl2Level.hasScalarEnd_rep (k := k)
  have := Sl2Level.isModularCategory_level k
  let _ := Fintype.ofFinite (SimpleClass (Sl2Level k))
  obtain ⟨w, hw, rfl⟩ := hz.exists_isClassGradedValue
  obtain ⟨w', hw', rfl⟩ := hz'.exists_isClassGradedValue
  have hΦ' : IsOrientationPreserving o.toOther o'.toOther Φ :=
    (o.preserves_toOther_iff o' Φ).2 hΦ
  rw [_root_.SpinModular.pullbackClass_of_isPullback Φ hΦ' hσ] at hw
  rw [Canon.SpinModular.IsClassGradedValue.eq_pullback (Sl2Level.isDegree_parity k)
    (Sl2Level.exists_isBraidingClass_parity hk) levelNorm_sq_eq_sphericalDim
    (SpinModular.ofMul_add_self (by simp)) Φ hΦ'
    (SpinModular.apply_planeTurn (c := (-1 : ℤˣ)) σ') hw hw']

/-- A spin structure has one spin value. -/
theorem IsKirbyMelvinSpinValue.unique {k : ℕ} (hk : k % 4 = 2)
    {p₀ : Manifold.OrientedFrameBundle o} {σ : Manifold.SpinStructureB o p₀} {z z' : ℂ}
    (hz : IsKirbyMelvinSpinValue (k + 2) σ z) (hz' : IsKirbyMelvinSpinValue (k + 2) σ z') :
    z = z' := by
  classical
  have := Sl2Level.hasScalarEnd_rep (k := k)
  have := Sl2Level.isModularCategory_level k
  let _ := Fintype.ofFinite (SimpleClass (Sl2Level k))
  obtain ⟨w, hw, rfl⟩ := hz.exists_isClassGradedValue
  obtain ⟨w', hw', rfl⟩ := hz'.exists_isClassGradedValue
  rw [hw.unique (Sl2Level.isDegree_parity k) (Sl2Level.exists_isBraidingClass_parity hk)
    levelNorm_sq_eq_sphericalDim (SpinModular.ofMul_add_self (by simp))
    (SpinModular.apply_planeTurn (c := (-1 : ℤˣ)) σ) hw']

/-- The invariant is the sum of the spin values. -/
theorem isKirbyMelvinValue_iff_eq_finsum {k : ℕ} (hk : k % 4 = 2)
    {p₀ : Manifold.OrientedFrameBundle o} (τ : Manifold.SpinStructureB o p₀ → ℂ)
    (hτ : ∀ σ, IsKirbyMelvinSpinValue (k + 2) σ (τ σ)) (z : ℂ) :
    IsKirbyMelvinValue (k + 2) M o z ↔ z = ∑ᶠ σ, τ σ := by
  classical
  obtain ⟨m, L, T, g, -, -, -, hex, -⟩ := exists_isSurgeryExterior_isFramedClosure o
  obtain ⟨e, he⟩ := exists_equiv_parities hex p₀
  obtain ⟨P, q, f, hP⟩ := exists_isFramedDiagramOfSphere L
  obtain ⟨F, hF, hsum⟩ := exists_diagramValue_eq_sum_parityColouredValue (k := k) hP
  obtain ⟨hlk, ⟨h, hh⟩, hsm, hor⟩ := id hex
  have hval : IsKirbyMelvinValue (k + 2) M o (IsKirbyMelvinValue.diagramValue (k + 2) P q f) :=
    ⟨by omega, P, q, f, ⟨m, L, hP, inferInstance, T, hlk, h, g, hh, hsm, hor⟩, rfl⟩
  set N := ((levelNorm (k + 2) : ℝ) : ℂ) ^ (-(m : ℤ)) *
    levelPhase (k + 2) ^ (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature)
  have hτe : ∀ σ, τ σ = N * F (e σ).1 := fun σ =>
    (hτ σ).unique hk ⟨m, L, T, g, (e σ).1, F (e σ).1, hex, he σ, hF _, rfl⟩
  have hmain : IsKirbyMelvinValue.diagramValue (k + 2) P q f = ∑ᶠ σ, τ σ := by
    rw [hsum, finsum_congr hτe, finsum_comp_equiv e (f := fun d => N * F d.1),
      finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_subtype
        (Finset.univ.filter fun d : Fin m → ℤˣ => ∀ i,
          ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
            (-1 : ℤˣ) ^ L.toLink.linkingMatrix L.framing i i)
        (fun d => by simp) fun d => N * F d]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd => ?_).symm
    exact normalised_parityColouredValue_eq_zero hk (hF d) (by simpa using hd)
  exact ⟨fun hz => (hz.unique hval).trans hmain, fun hz => hz ▸ hmain ▸ hval⟩

/-- Blanchet's decomposition of the quantum `SU(2)` invariant over spin structures.

Route: that the invariant itself is unchanged by homeomorphisms is the theorem of Reshetikhin and
Turaev, from Kirby's theorem (`WRT.IsValue.eq_of_areOrientedHomeomorphic`). Every manifold is a
surgery on a framed link (`SpinModular.exists_isSurgeryExterior_isFramedClosure`), whose
characteristic sublinks are the spin structures (`SpinModular.characteristicSublinks`). The
invariant is that of the ribbon category of the level, in which the weight `r - 2` is a fermion; the
value of a spin structure is `D` times a graded value there, so is independent of the presentation
by the invariance of the Kirby coloured value beside loops
(`Canon.RibbonValue.kirbyValue_eq_of_gluings`), where the source uses the moves of Kirby on
characteristic sublinks; the brackets of the other parities vanish
(`Canon.SpinModular.gradedValue_eq_zero`). -/
theorem kirbyMelvin_spin_decomposition_proved (r : ℕ) (hr : 0 < r) (hr4 : 4 ∣ r) :
    ‖levelPhase r‖ = 1 ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o),
      (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Kirby.IsSurgeryExterior L T M o g →
          (∀ σ : Manifold.SpinStructureB o p₀, ∃! C : Finset (Fin m),
            (∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
              L.toLink.linkingMatrix L.framing i i [ZMOD 2]) ∧
            ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
              (if i ∈ C then -1 else 1)) ∧
          ∀ C : Finset (Fin m),
            (∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
              L.toLink.linkingMatrix L.framing i i [ZMOD 2]) →
              ∃! σ : Manifold.SpinStructureB o p₀,
                ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
                  (if i ∈ C then -1 else 1)) ∧
      (∃ z, IsKirbyMelvinValue r M o z) ∧
      (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
        (o' : Manifold.Orientation (𝓡 3) M') (f : M ≃ₜ M') (z z' : ℂ),
        o.HomeomorphPreserves o' f → IsKirbyMelvinValue r M o z →
          IsKirbyMelvinValue r M' o' z' → z = z') ∧
      (∀ σ : Manifold.SpinStructureB o p₀, ∃ z, IsKirbyMelvinSpinValue r σ z) ∧
      (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
        (o' : Manifold.Orientation (𝓡 3) M') (p₀' : Manifold.OrientedFrameBundle o')
        (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (σ : Manifold.SpinStructureB o p₀)
        (σ' : Manifold.SpinStructureB o' p₀') (z z' : ℂ),
        o.Preserves o' Φ →
          Manifold.GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) σ Φ σ' →
            IsKirbyMelvinSpinValue r σ z → IsKirbyMelvinSpinValue r σ' z' → z = z') ∧
      Finite (Manifold.SpinStructureB o p₀) ∧
      ∀ τ : Manifold.SpinStructureB o p₀ → ℂ,
        (∀ σ, IsKirbyMelvinSpinValue r σ (τ σ)) →
          ∀ z : ℂ, IsKirbyMelvinValue r M o z ↔ z = ∑ᶠ σ, τ σ := by
  classical
  obtain ⟨k, rfl, hk⟩ : ∃ k, r = k + 2 ∧ k % 4 = 2 := ⟨r - 2, by omega, by omega⟩
  refine ⟨norm_levelPhase (by omega), fun M _ _ _ _ _ _ o p₀ =>
    ⟨fun m L T g hex => SpinModular.characteristicSublinks hex,
    (IsKirbyMelvinValue.existsUnique finrank_euclideanSpace_fin (by omega) o).exists,
    fun M' _ _ _ _ _ _ o' f z z' hf hz hz' => hz.eq_of_homeomorphPreserves f hf hz',
    fun σ => ?_, fun M' _ _ _ _ _ _ o' p₀' Φ σ σ' z z' hΦ hσ hz hz' =>
      hz.eq_of_isPullback hk Φ hΦ hσ hz', ?_, isKirbyMelvinValue_iff_eq_finsum hk⟩⟩
  all_goals obtain ⟨m, L, T, g, -, -, -, hex, -⟩ := exists_isSurgeryExterior_isFramedClosure o
  all_goals obtain ⟨e, he⟩ := exists_equiv_parities hex p₀
  · obtain ⟨F, hF⟩ := exists_isParityColouredValue (k + 2) (wittenRoot (k + 2)) L (e σ).1
    exact ⟨_, m, L, T, g, (e σ).1, F, hex, he σ, hF, rfl⟩
  · exact Finite.of_equiv _ e.symm

end WRT
