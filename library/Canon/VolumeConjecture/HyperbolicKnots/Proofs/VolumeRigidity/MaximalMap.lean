import Canon.Manifold3.GromovNorm.Proofs.Smearing.CutVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.RegularShape
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.SmearedCocycle

/-!
# Representations of nearly maximal volume

A representation of the group of a hyperbolic manifold of finite volume gives a map of hyperbolic
space to the points at infinity.  If the volumes of a sequence of representations tend to that of
the manifold, these maps carry the translates of a large regular simplex, on average and in the
limit, to ideal simplices of almost maximal volume.

## Main definitions

* `KashaevVolumeConjecture.VolumeRigidity.IsMaximalFamily`: sequences of maps with this property.

## Main results

* `KashaevVolumeConjecture.VolumeRigidity.oddAverage_tupleSymbol`
* `KashaevVolumeConjecture.VolumeRigidity.exists_isMaximalFamily`
-/

noncomputable section

open Filter Hyperbolic Matrix FiniteTypeFoundations Topology
open Canon.IdealTetrahedron (idealForm)
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume congrMatrix)
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.VolumeRigidity

section Average

open MeasureTheory Measure Manifold3.GromovThurston Canon Canon.UpperHalfSpace3

attribute [local instance] borelSpecialLinear

variable {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
  {D : Set Canon.UpperHalfSpace3} {s : Canon.UpperHalfSpace3 → Canon.UpperHalfSpace3}

/-- **The average of an ideal simplex.** Moving the vertices of a simplex to points at infinity, in
a way that commutes with the group, does not change the average of the signed volume. -/
theorem oddAverage_tupleSymbol (hD : IsSmearDomain Γ D) (hs : IsSnap Γ s)
    {θ : Canon.UpperHalfSpace3 → OnePoint ℂ}
    (hθ : ∀ a : SL(2, ℂ), toIsometryEquiv a ∈ Γ → ∀ p, θ (a • p) = moebiusAtInfinity a (θ p))
    (x : Fin 4 → Canon.UpperHalfSpace3) :
    oddAverage D (fun v => -blochWignerHom (PreBloch.tupleSymbol (θ ∘ s ∘ v))) x =
      2 * (haar : Measure SL(2, ℂ)).real (orbitWindow D) *
        straightVolume fun l => lorentzPoint (x l) := by
  -- the form of a point, and that of the point at infinity to which it is moved
  let F : Bool × Canon.UpperHalfSpace3 → Fin 4 → ℝ := fun q =>
    if q.1 then idealForm (coordVec (θ q.2)) else lorentzPoint q.2
  have hF : ∀ q, IsConeForm (F q) := fun q => by
    simp only [F]
    split_ifs
    · exact IdealTetrahedron.isConeForm_idealForm (coordVec_ne_zero _)
    · exact (lorentzPoint_mem q.2).1
  let G : (Fin 4 → Bool × Canon.UpperHalfSpace3) → ℝ := fun u => straightVolume fun l => F (u l)
  have hG : ∀ u, |G u| ≤ Hyperbolic.v3 := fun u => abs_straightVolume_le_v3 fun l => hF _
  have hGΓ : ∀ γ ∈ Γ, ∀ u, G (fun l => ((u l).1, γ (u l).2)) = G u := fun γ hγ u => by
    obtain ⟨a, ha⟩ := hD.lift ⟨γ, hγ⟩
    obtain rfl : toIsometryEquiv a = γ := ha
    have h : ∀ q : Bool × UpperHalfSpace3, ∃ c : ℝ, 0 < c ∧
        congrMatrix a *ᵥ F q = c • F (q.1, toIsometryEquiv a q.2) := fun q => by
      rcases q with ⟨b, p⟩
      cases b
      · exact ⟨1, one_pos, ((one_smul ℝ _).trans (lorentzPoint_smul a p)).symm⟩
      · obtain ⟨r, hr, h⟩ := exists_mulVec_coordVec a (θ p)
        refine ⟨Complex.normSq r, Complex.normSq_pos.2 hr, ?_⟩
        simp only [F, if_true, toIsometryEquiv_apply, hθ a hγ]
        rw [IdealTetrahedron.congrMatrix_mulVec_idealForm, h, IdealTetrahedron.idealForm_smul]
    choose c hc e using fun l => h (u l)
    exact (straightVolume_smul hc).symm.trans ((congrArg straightVolume (funext fun l =>
      (e l).symm)).trans (straightVolume_congr a _))
  have hcocycle : ∀ u : Fin 5 → Bool × Canon.UpperHalfSpace3,
      ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * G (u ∘ i.succAbove) = 0 := fun u =>
    sum_straightVolume_succAbove (w := fun l => F (u l)) fun l => hF _
  let P : (Fin 3 → Canon.UpperHalfSpace3) → ℝ := fun a =>
    prismSum G (fun q => (true, q.2)) fun j => (false, a j)
  have hP : IsConfigObservable Γ fun v => P (s ∘ v) := by
    refine isConfigObservable_snap hs (C := Hyperbolic.v3 + Hyperbolic.v3 + Hyperbolic.v3)
      (fun v => ?_) fun γ hγ v => ?_
    · exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hG _) (hG _)))
        (hG _))
    · have h : ∀ u₀ u₁ u₂ u₃ : Bool × UpperHalfSpace3, G ![(u₀.1, γ u₀.2), (u₁.1, γ u₁.2),
          (u₂.1, γ u₂.2), (u₃.1, γ u₃.2)] = G ![u₀, u₁, u₂, u₃] := fun u₀ u₁ u₂ u₃ => by
        refine Eq.trans ?_ (hGΓ γ hγ ![u₀, u₁, u₂, u₃])
        exact congrArg G (funext fun l => by fin_cases l <;> rfl)
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (h (false, _) (true, _) (true, _) (true, _))
        (h (false, _) (false, _) (true, _) (true, _)))
          (h (false, _) (false, _) (false, _) (true, _))
  have hsnap : ∀ b : Bool, IsConfigObservable Γ fun v => G fun l : Fin 4 => (b, (s ∘ v) l) :=
    fun b => isConfigObservable_snap hs (f := fun v => G fun l => (b, v l)) (fun v => hG _)
      fun γ hγ v => hGΓ γ hγ fun l => (b, v l)
  have key := (hsnap true).oddAverage_sub (hsnap false) hD x
  rw [show (fun v => G (fun l => (true, (s ∘ v) l)) - G fun l => (false, (s ∘ v) l)) =
      fun v => ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * P (s ∘ v ∘ i.succAbove) from funext fun v =>
        sub_eq_sum_prismSum G hcocycle (fun q => (true, q.2)) fun l => (false, (s ∘ v) l),
    oddAverage_sum _ _ (fun i _ => hP.comp_face i) hD,
    Finset.sum_eq_zero fun i _ => by rw [oddAverage_comp_face hP hD, mul_zero]] at key
  have hcut := oddAverage_cutVolume_comp hD MeasurableSet.univ (fun _ _ _ => by simp) hs.measurable
    hs.equivariant x
  rw [Set.inter_univ] at hcut
  rw [← hcut]
  refine Eq.trans ?_ ((sub_eq_zero.1 key.symm).trans ?_)
  · exact congrArg (oddAverage D · x) (funext fun v => (straightVolume_coordVec _).symm)
  · exact congrArg (oddAverage D · x) (funext fun v => (setIntegral_univ).symm)

/-- Measurable maps of hyperbolic space to the points at infinity that carry large simplices, on
average over their translates, in the limit to ideal simplices of almost maximal volume. -/
structure IsMaximalFamily (μ : Measure SL(2, ℂ)) (ψ : ℕ → Canon.UpperHalfSpace3 → OnePoint ℂ) :
    Prop where
  measurableSet : ∀ (n : ℕ) {k : ℕ} (P : (Fin k → OnePoint ℂ) → Prop),
    MeasurableSet {v : Fin k → Canon.UpperHalfSpace3 | P (ψ n ∘ v)}
  eventually_integral_le : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x : Fin 4 → Canon.UpperHalfSpace3,
    ∫ g, (v3 - Complex.blochWigner (simplexShape fun j => ψ n (g • x j))) ∂μ ≤
      2 * μ.real Set.univ * (v3 - straightVolume fun l => lorentzPoint (x l)) + δ

end Average

section Maximal

open MeasureTheory Measure Manifold3.GromovThurston Canon Canon.UpperHalfSpace3
  Hyperbolic.CompleteStructure SingularSubdivision CuspChains
  Hyperbolic.CompleteStructure.IsCuspCoordinates
open Hyperbolic.UpperHalfSpace (toOther)

attribute [local instance] borelSpecialLinear

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Representations whose volumes tend to that of the manifold** carry almost all translates of a
large regular simplex to ideal simplices that are nearly regular. -/
theorem exists_isMaximalFamily (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume ≠ ⊤) {φ : ℕ → OnePoint ℂ → OnePoint ℂ}
    {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace}
    (hx : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) ≠ 0)
    (hlim : Tendsto (fun n => blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ n ∘ x t))) atTop
      (𝓝 (blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t))))) :
    letI := infinityAction hΓ
    (∀ n (γ : S.Γ), ∃ A : SL(2, ℂ), ∀ w, φ n (γ • w) = moebiusAtInfinity A (φ n w)) →
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    ∃ (D : Set UpperHalfSpace3) (θ : UpperHalfSpace3 → OnePoint ℂ),
      IsSmearDomain (otherGroup S.Γ) D ∧
      (∀ A : SL(2, ℂ), toIsometryEquiv A ∈ otherGroup S.Γ → ∀ p,
        θ (A • p) = moebiusAtInfinity A (θ p)) ∧
      IsMaximalFamily (haar.restrict (orbitWindow D)) fun n => φ n ∘ θ := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  intro hφ hglue
  obtain ⟨D, hD, -⟩ := exists_isSmearDomain S hΓ hvol
  obtain ⟨s, hs⟩ := exists_snap S.isUniformizingGroup
  obtain ⟨θ, hθ, hθ₀⟩ := h.exists_centreMap hΓ
  set U := blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) with hU
  let R : (OnePoint ℂ → OnePoint ℂ) → ℝ := fun f =>
    blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (f ∘ x t))
  let v : (OnePoint ℂ → OnePoint ℂ) → (Fin 4 → OnePoint ℂ) → ℝ := fun f x =>
    blochWignerHom (PreBloch.tupleSymbol (f ∘ x))
  have hsym : ∀ {f : OnePoint ℂ → OnePoint ℂ},
      (∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, f (γ • w) = moebiusAtInfinity A (f w)) →
        ∀ (γ : S.Γ) x, v f (fun i => γ • x i) = v f x := fun {f} hf γ x => by
    obtain ⟨A, hA⟩ := hf γ
    exact congrArg blochWignerHom ((congrArg PreBloch.tupleSymbol (funext fun i => hA (x i))).trans
      (PreBloch.tupleSymbol_moebius A (f ∘ x)))
  have hconst : ∀ f (x : OnePoint ℂ), v f (fun _ => x) = 0 := fun f x => by
    simp only [v]
    rw [PreBloch.tupleSymbol_of_not_injective fun h =>
      absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide), map_zero]
  have hsum : ∀ f (x : Fin 5 → OnePoint ℂ),
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • v f (x ∘ i.succAbove) = 0 := fun f x => by
    have h1 := congrArg blochWignerHom (PreBloch.sum_tupleSymbol_eq_zero (f ∘ x))
    simp only [_root_.map_sum, map_zsmul, map_zero] at h1
    exact h1
  let θ' : UpperHalfSpace3 → OnePoint ℂ := fun p => θ (toOther.symm p)
  have hθ₁ : ∀ δ ∈ otherGroup S.Γ, ∃ γ : S.Γ, isometryGroupEquiv γ.1 = δ ∧
      ∀ p, θ' (δ p) = γ • θ' p := fun δ hδ => by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hδ
    refine ⟨⟨γ, hγ⟩, rfl, fun p => (congrArg θ ?_).trans (hθ ⟨γ, hγ⟩ (toOther.symm p))⟩
    obtain ⟨q, rfl⟩ := toOther.surjective p
    show toOther.symm (isometryGroupEquiv γ (toOther q)) = γ (toOther.symm (toOther q))
    rw [isometryGroupEquiv_apply, toOther.symm_apply_apply, toOther.symm_apply_apply]
  have hobs : ∀ {f : OnePoint ℂ → OnePoint ℂ},
      (∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, f (γ • w) = moebiusAtInfinity A (f w)) →
        IsConfigObservable (otherGroup S.Γ) fun u : Fin 4 → UpperHalfSpace3 =>
          -v f (θ' ∘ s ∘ u) := fun {f} hf => by
    refine isConfigObservable_snap hs (f := fun u => -v f (θ' ∘ u)) (C := v3) (fun u => ?_)
      fun δ hδ u => ?_
    · rw [abs_neg]
      exact RepresentationVolume.abs_blochWignerHom_tupleSymbol_le _
    · obtain ⟨γ, -, hγ⟩ := hθ₁ δ hδ
      exact congrArg (-·) ((congrArg (v f) (funext fun j => hγ (u j))).trans (hsym hf γ _))
  have hid : ∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, id (γ • w) = moebiusAtInfinity A (id w) :=
    fun γ => ⟨_, fun _ => rfl⟩
  have hθ₂ : ∀ A : SL(2, ℂ), toIsometryEquiv A ∈ otherGroup S.Γ → ∀ p,
      θ' (A • p) = moebiusAtInfinity A (θ' p) := fun A hA p => by
    obtain ⟨γ, e, hγ⟩ := hθ₁ _ hA
    exact (hγ p).trans (SiteCells.moebiusAtInfinity_eq_of_moebius_eq (isometryGroupEquiv.injective
      ((congrArg _ (moebius_lift _ _)).trans (e.trans (isometryGroupEquiv_moebius A).symm))) _)
  -- the odd average of the images is that of the simplices, times the ratio of the volumes
  have hodd : ∀ f : OnePoint ℂ → OnePoint ℂ,
      (∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, f (γ • w) = moebiusAtInfinity A (f w)) →
      ∀ x : Fin 4 → UpperHalfSpace3, U * oddAverage D (fun u => -v f (θ' ∘ s ∘ u)) x =
        R f * (2 * (haar : Measure SL(2, ℂ)).real (orbitWindow D) *
          straightVolume fun l => lorentzPoint (x l)) := fun f hf x' => by
    obtain ⟨W, hWσ, hWe, hWb, hW⟩ := h.exists_tupleValue_of_centreMap hΓ
      (fun x => (v id x, v f x)) hθ hθ₀ (fun γ x => Prod.ext (hsym hid γ x) (hsym hf γ x))
      (fun x => Prod.ext (hconst id x) (hconst f x)) (fun x => Prod.ext
        (by rw [Prod.fst_sum]; exact hsum id x) (by rw [Prod.snd_sum]; exact hsum f x))
    obtain ⟨z₀, hz₀, hW₀⟩ := hW ε pair hpair hsign x y hglue
    have hfst : (W z₀).1 = U := by
      rw [hW₀, Prod.fst_sum, hU]
      simp only [_root_.map_sum, map_zsmul]
      rfl
    have hsnd : (W z₀).2 = R f := by
      rw [hW₀, Prod.snd_sum]
      simp only [R, _root_.map_sum, map_zsmul]
      rfl
    let L : ℝ × ℝ →ₗ[ℤ] ℝ := (LinearMap.mulLeft ℝ (R f) ∘ₗ LinearMap.fst ℝ ℝ ℝ -
      LinearMap.mulLeft ℝ U ∘ₗ LinearMap.snd ℝ ℝ ℝ).restrictScalars ℤ
    have hL : ∀ p, L p = R f * p.1 - U * p.2 := fun _ => rfl
    have hW' : ∀ z, (∀ τ ∈ (sbdry X 2 z).support,
        Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) → (L ∘ₗ W) z = 0 := fun z hz => by
      obtain ⟨n, n', key⟩ := h.exists_zsmul_value_eq hΓ W hWe hWb z z₀ hz hz₀
      have hn' : n' ≠ 0 := by
        rintro rfl
        have h0 := congrArg Prod.fst (key 0 1 (by simp))
        rw [zero_smul, one_smul, hfst] at h0
        exact hx h0.symm
      have h1 := congrArg L (key n' n (mul_comm _ _))
      rw [map_zsmul, map_zsmul, hL (W z₀), hfst, hsnd, mul_comm, sub_self, smul_zero] at h1
      exact (smul_eq_zero.1 h1).resolve_left hn'
    have h1 := oddAverage_otherChain_eq_zero hΓ h hD hs hW' x'
    have e : ∀ u : Fin 4 → UpperHalfSpace3, (L ∘ₗ W) (otherChain S (s ∘ u)) =
        ∑ i : Bool, (if i then U else -R f) * -v (if i then f else id) (θ' ∘ s ∘ u) := fun u => by
      have e' : (fun i => θ (Manifold3.Straighten.straightSimplex
          (fun l => toOther.symm ((s ∘ u) l)) (stdSimplex.vertex i))) = θ' ∘ s ∘ u :=
        funext fun i => congrArg θ (Manifold3.Straighten.straightPoint_vertex _ i)
      rw [LinearMap.comp_apply, hL, show W (otherChain S (s ∘ u)) = _ from hWσ _, e']
      simp
      ring
    rw [funext e, oddAverage_sum _ _ (fun i _ => by cases i <;> [exact hobs hid; exact hobs hf]) hD,
      Fintype.sum_bool] at h1
    have h2 : U * oddAverage D (fun u => -v f (θ' ∘ s ∘ u)) x' + -R f * oddAverage D
      (fun u => -blochWignerHom (PreBloch.tupleSymbol (θ' ∘ s ∘ u))) x' = 0 := h1
    rw [oddAverage_tupleSymbol hD hs hθ₂ x'] at h2
    linear_combination h2
  refine ⟨D, θ' ∘ s, hD, fun A hA p => ?_, fun n k P => ?_, fun δ hδ => ?_⟩
  · exact (congrArg θ' (hs.equivariant _ hA p)).trans (hθ₂ A hA _)
  · exact hs.measurableSet_setOf fun u => P (φ n ∘ θ' ∘ u)
  set M := (haar : Measure SL(2, ℂ)).real (orbitWindow D)
  have hM : 0 ≤ M := measureReal_nonneg
  have h0 : Tendsto (fun n => 2 * M * v3 * |1 - R (φ n) / U|) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.div_const U)).abs.const_mul
      (2 * M * v3)
    rwa [div_self hx, sub_self, abs_zero, mul_zero] at h1
  filter_upwards [h0.eventually_lt_const hδ] with n hn x'
  have hW := hD.haar_orbitWindow_ne_top
  have hi := (hobs (hφ n)).integrableOn hD x'
  have h1 := hodd (φ n) (hφ n) x'
  have h2 : |windowIntegral D (fun u => -v (φ n) (θ' ∘ s ∘ u)) (mirror x')| ≤ v3 * M := by
    rw [windowIntegral, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const hW.lt_top fun g _ => ?_
    rw [norm_neg]
    exact RepresentationVolume.abs_blochWignerHom_tupleSymbol_le _
  have h3 : ∫ g in orbitWindow D, (v3 - Complex.blochWigner (simplexShape fun j =>
      (φ n ∘ θ' ∘ s) (g • x' j))) ∂haar = v3 * M -
        windowIntegral D (fun u => -v (φ n) (θ' ∘ s ∘ u)) x' := by
    have hc : IntegrableOn (fun _ : SL(2, ℂ) => v3) (orbitWindow D) haar := integrableOn_const hW
    have e := integral_sub hc hi
    rw [setIntegral_const, smul_eq_mul, mul_comm] at e
    exact (integral_congr_ae (.of_forall fun g =>
      congrArg (v3 - ·) (blochWigner_simplexShape _))).trans e
  have h4 := abs_straightVolume_le_v3 (w := fun l => lorentzPoint (x' l))
    fun l => (lorentzPoint_mem _).1
  rw [h3, measureReal_restrict_apply_univ]
  rw [oddAverage] at h1
  set V := straightVolume fun l => lorentzPoint (x' l)
  have h5 : windowIntegral D (fun u => -v (φ n) (θ' ∘ s ∘ u)) x' =
      windowIntegral D (fun u => -v (φ n) (θ' ∘ s ∘ u)) (mirror x') +
        R (φ n) / U * (2 * M * V) := by
    rw [div_mul_eq_mul_div, ← h1, mul_div_cancel_left₀ _ hx]
    ring
  have h6 : (1 - R (φ n) / U) * V ≤ |1 - R (φ n) / U| * v3 :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)))
  nlinarith [neg_abs_le (windowIntegral D (fun u => -v (φ n) (θ' ∘ s ∘ u)) (mirror x')),
    mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_two hM)]

end Maximal

end KashaevVolumeConjecture.VolumeRigidity
