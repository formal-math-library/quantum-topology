/-
The senses of rotation of the charts off a pants decomposition of an oriented surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.PantsCharts
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Convex

/-!
# Signs of the ends of pants charts

On an oriented surface a band and the charts on its two sides agree on orientations, so at each
end of a chart the sense of rotation, the side of the band and the kind of the end determine one
another: up to one sign for each chart and one for each band.

## Main results

* `NormalSurfaces.Conjugacy.exists_pantsSigns`: the signs.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff Real

namespace NormalSurfaces.Conjugacy

open Canon

section Linear

variable {E E' E'' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup E''] [Module ℝ E''] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [FiniteDimensional ℝ E''] {A : E →ₗ[ℝ] E'} {B : E' →ₗ[ℝ] E''}
  {o : Orientation ℝ E (Fin (finrank ℝ E))} {o' : Orientation ℝ E' (Fin (finrank ℝ E'))}
  {o'' : Orientation ℝ E'' (Fin (finrank ℝ E''))}

omit [FiniteDimensional ℝ E''] in
/-- A composite preserves orientations when both maps do or neither does. -/
theorem preservesOrientation_comp_iff (hA : Bijective A) (hB : Bijective B) :
    PreservesOrientation (B ∘ₗ A) o o'' ↔
      (PreservesOrientation A o o' ↔ PreservesOrientation B o' o'') := by
  rcases preservesOrientation_or_neg hA o o' with h | h
  · exact ⟨fun hBA => iff_of_true h (h.of_comp_right hBA), fun hiff => h.comp (hiff.1 h)⟩
  · have hn : ¬ PreservesOrientation A o o' := fun h' => h'.not_neg h
    rcases preservesOrientation_or_neg hB (-o') o'' with g | g
    · exact iff_of_true (h.comp g)
        (iff_of_false hn fun h' => g.not_neg (preservesOrientation_neg_iff.2 h'))
    · exact iff_of_false (fun hc => hc.not_neg (h.comp g))
        fun hiff => hn (hiff.2 (preservesOrientation_neg_iff.1 g))

/-- A linear map into the plane, against the orientations that `re` and `im` match. -/
theorem preservesOrientation_plane_iff (L : ℝ × ℝ →L[ℝ] ℂ) :
    PreservesOrientation L.toLinearMap (finBasis ℝ (ℝ × ℝ)).orientation
        (pushOrientation Complex.equivRealProdCLM.symm.toLinearEquiv
          (finBasis ℝ (ℝ × ℝ)).orientation) ↔
      0 < (L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re := by
  set e := Complex.equivRealProdCLM.toLinearEquiv.toLinearMap
  have he : PreservesOrientation e _ (finBasis ℝ (ℝ × ℝ)).orientation :=
    (preservesOrientation_push Complex.equivRealProdCLM.symm.toLinearEquiv _).symm (B := e)
      fun y => Complex.equivRealProdCLM.symm_apply_apply y
  have hdet : LinearMap.det (e ∘ₗ L.toLinearMap) =
      (L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re := by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, e]
    ring
  rw [← hdet, ← preservesOrientation_self_iff_det_pos _ (finBasis ℝ (ℝ × ℝ)).orientation]
  exact ⟨fun h => h.comp he, fun h => he.of_comp_left h⟩

end Linear

/-- On a preconnected set a map with bijective differentials preserves orientations at all points
or at none. -/
theorem preservesOrientationAt_iff_of_isPreconnected {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {f : M → N}
    {s : Set M} (hs : IsPreconnected s) (hf : ∀ y ∈ s, ContMDiffAt I J 1 f y)
    (hb : ∀ y ∈ s, Bijective (differential I J f y)) {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    PreservesOrientationAt o o' f x ↔ PreservesOrientationAt o o' f y :=
  ⟨fun h => h.of_isPreconnected hs hf hb hx hy, fun h => h.of_isPreconnected hs hf hb hy hx⟩

/-- The kind of an end: `1` at `-1` and at `1`, `-1` at infinity. -/
def endKind : Fin 3 → ℤ := ![1, 1, -1]

/-- The circles about the ends with growing radius turn negatively, against the kind. -/
theorem exists_slitEnd_fderiv (l : Fin 3) {ρ : ℝ → ℝ} {d σ : ℝ} (hρ : HasDerivAt ρ d 1)
    (hd : 0 < d) (hr : 0 < ρ 1) (hσ : σ = 1 ∨ σ = -1) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun q : ℝ × ℝ => Complex.slitEnd l (ρ q.2) (σ * q.1)) L (0, 1) ∧
      (0 < (L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re ↔
        (endKind l : ℝ) * σ = -1) ∧
      Bijective L := by
  set f := fun q : ℝ × ℝ => Complex.slitEnd l (ρ q.2) (σ * q.1)
  have hexp : ∀ c : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((2 * π * (σ * t + c) : ℝ) * Complex.I))
      (Complex.exp ((2 * π * c : ℝ) * Complex.I) * ((2 * π * σ : ℝ) * Complex.I)) 0 := fun c => by
    have h := (((((hasDerivAt_id (0 : ℝ)).const_mul σ).add_const c).const_mul (2 * π)).ofReal_comp
      |>.mul_const Complex.I).cexp
    simpa using h
  have hρd : DifferentiableAt ℝ ρ 1 := hρ.differentiableAt
  have hdiff : DifferentiableAt ℝ f (0, 1) := by
    have hρ' : DifferentiableAt ℝ (fun q : ℝ × ℝ => ρ q.2) (0, 1) :=
      hρd.comp ((0, 1) : ℝ × ℝ) differentiableAt_snd
    have hρi : DifferentiableAt ℝ (fun q : ℝ × ℝ => (ρ q.2)⁻¹) (0, 1) := hρ'.inv hr.ne'
    have hc : DifferentiableAt ℝ Complex.ofRealCLM (ρ 1) := Complex.ofRealCLM.differentiableAt
    rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
      simp only [f, Complex.slitEnd, Matrix.cons_val] <;> fun_prop
  refine ⟨fderiv ℝ f (0, 1), hdiff.hasFDerivAt, ?_, ?_⟩
  all_goals
    set L := fderiv ℝ f (0, 1)
    have ht : HasDerivAt (fun t : ℝ => f (t, 1)) (L (1, 0)) 0 :=
      hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (f := fun t : ℝ => (t, (1 : ℝ)))
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (1 : ℝ)))
    have hs : HasDerivAt (fun s : ℝ => f (0, s)) (L (0, 1)) 1 :=
      hdiff.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
        (f := fun t : ℝ => ((0 : ℝ), t))
        ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (1 : ℝ)))
    have hval : (L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re =
        -((endKind l : ℝ) * σ) * (2 * π * d * ![ρ 1, ρ 1, (ρ 1)⁻¹ * ((ρ 1) ^ 2)⁻¹] l) := by
      rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
      · have ht' : HasDerivAt (fun t : ℝ => f (t, 1)) _ 0 :=
          ((hexp 0).const_mul (ρ 1 : ℂ)).const_add (-1 : ℂ) |>.congr_of_eventuallyEq
            (.of_forall fun t => by simp [f, Complex.slitEnd])
        have hs' : HasDerivAt (fun s : ℝ => f (0, s)) ((d : ℂ)) 1 :=
          hρ.ofReal_comp.const_add (-1 : ℂ) |>.congr_of_eventuallyEq
            (.of_forall fun s => by simp [f, Complex.slitEnd])
        rw [ht.unique ht', hs.unique hs']
        simp [endKind]
        ring
      · have ht' : HasDerivAt (fun t : ℝ => f (t, 1)) _ 0 :=
          ((hexp 0).const_mul (ρ 1 : ℂ)).const_sub (1 : ℂ) |>.congr_of_eventuallyEq
            (.of_forall fun t => by simp [f, Complex.slitEnd])
        have hs' : HasDerivAt (fun s : ℝ => f (0, s)) (-(d : ℂ)) 1 :=
          hρ.ofReal_comp.const_sub (1 : ℂ) |>.congr_of_eventuallyEq
            (.of_forall fun s => by simp [f, Complex.slitEnd])
        rw [ht.unique ht', hs.unique hs']
        simp [endKind]
        ring
      · have hI : Complex.exp ((2 * π * (1 / 4) : ℝ) * Complex.I) = Complex.I := by
          rw [show ((2 * π * (1 / 4) : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; ring,
            Complex.exp_pi_div_two_mul_I]
        have ht' : HasDerivAt (fun t : ℝ => f (t, 1)) _ 0 :=
          ((hexp (1 / 4)).const_mul (((ρ 1)⁻¹ : ℝ) : ℂ)).congr_of_eventuallyEq
            (.of_forall fun t => by simp [f, Complex.slitEnd])
        have hs' : HasDerivAt (fun s : ℝ => f (0, s))
            (((-d / ρ 1 ^ 2 : ℝ) : ℂ) * Complex.I) 1 := by
          refine ((hρ.inv hr.ne').ofReal_comp.mul_const Complex.I).congr_of_eventuallyEq
            (.of_forall fun s => ?_)
          have h4 : (2 : ℂ) * π * 4⁻¹ = π / 2 := by ring
          simp [f, Complex.slitEnd, h4, Complex.exp_pi_div_two_mul_I]
        rw [ht.unique ht', hs.unique hs', hI]
        simp [endKind, -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_inv]
        field_simp
    have hpos : 0 < 2 * π * d * ![ρ 1, ρ 1, (ρ 1)⁻¹ * ((ρ 1) ^ 2)⁻¹] l := by
      have : 0 < ![ρ 1, ρ 1, (ρ 1)⁻¹ * ((ρ 1) ^ 2)⁻¹] l := by fin_cases l <;> simp <;> positivity
      positivity
    have hk : (endKind l : ℝ) * σ = 1 ∨ (endKind l : ℝ) * σ = -1 := by
      fin_cases l <;> rcases hσ with rfl | rfl <;> simp [endKind]
  · rw [hval]
    rcases hk with h | h <;> rw [h] <;> constructor <;> intro <;> linarith
  · have hne : (L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re ≠ 0 := by
      rw [hval]
      rcases hk with h | h <;> rw [h] <;> exact mul_ne_zero (by norm_num) hpos.ne'
    have hinj : Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
      have hL : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [hL] at hv
      have hre := congrArg Complex.re hv
      have him := congrArg Complex.im hv
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.zero_re, Complex.zero_im] at hre him
      refine Prod.ext ((mul_eq_zero.1 (?_ : v.1 * _ = 0)).resolve_right hne)
        ((mul_eq_zero.1 (?_ : v.2 * _ = 0)).resolve_right hne)
      · linear_combination (L (0, 1)).im * hre - (L (0, 1)).re * him
      · linear_combination (L (1, 0)).re * him - (L (1, 0)).im * hre
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F}

/-- The integer of a side: `1` for the upper one. -/
def bandSign (s : Bool) : ℤ := bif s then 1 else -1

/-- The integer of a sense of rotation. -/
def endTurn (x : ℝ) : ℤ := if x = 1 then 1 else -1

theorem endTurn_cast {x : ℝ} (h : x = 1 ∨ x = -1) : (endTurn x : ℝ) = x := by
  rcases h with rfl | rfl <;> norm_num [endTurn]

/-- At one point of an end, the chart and the band on its side are alike on orientations exactly
when the kind, the sense of rotation and the side say so. -/
theorem preservesOrientationAt_end_iff (o : ManifoldOrientation (𝓡 2) F)
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i)) (c : PantsChart P b) (l : Fin 3) :
    (PreservesOrientationAt
        (.ofVectorSpace (pushOrientation Complex.equivRealProdCLM.symm.toLinearEquiv
          (finBasis ℝ (ℝ × ℝ)).orientation)) o c.toFun
        (Complex.slitEnd l (c.width * ((√(1 + (1 : ℝ) ^ 2))⁻¹ * 1)) (c.turn l * 0)) ↔
      (endKind l : ℝ) * c.turn l = -1) ↔
    (PreservesOrientationAt (.ofVectorSpace (finBasis ℝ (ℝ × ℝ)).orientation) o (b (c.side l).1)
        (0, bif (c.side l).2 then 1 else -1) ↔
      (bif (c.side l).2 then (1 : ℝ) else -1) = 1) := by
  classical
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  set oR := (finBasis ℝ (ℝ × ℝ)).orientation
  set oC := pushOrientation Complex.equivRealProdCLM.symm.toLinearEquiv oR
  let O : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := .ofVectorSpace oR
  let OC : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ := .ofVectorSpace oC
  set i := (c.side l).1
  set z₀ := Complex.slitEnd l (c.width * ((√(1 + (1 : ℝ) ^ 2))⁻¹ * 1)) (c.turn l * 0)
  have hz₀ : z₀ ∈ ({-1, 1}ᶜ : Set ℂ) := c.end_mem one_pos _ l
  have hne : ∀ {z : ℂ}, z ∈ ({-1, 1}ᶜ : Set ℂ) → z ≠ -1 ∧ z ≠ 1 := fun {z} hz =>
    ⟨fun h => hz (.inl h), fun h => hz (.inr h)⟩
  set σb : ℝ := bif (c.side l).2 then 1 else -1
  have hσb : σb = 1 ∨ σb = -1 := by cases h : (c.side l).2 <;> simp [σb, h]
  obtain ⟨L, hL, hLsign, hLbij⟩ := exists_slitEnd_fderiv l
    (ρ := fun s => c.width * ((√(1 + s ^ 2))⁻¹ * s))
    ((hasDerivAt_discHeight 1).const_mul c.width)
    (mul_pos c.width_pos (by positivity)) (c.radius_mem one_pos).1 (c.turn_eq l)
  set R : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (σb • ContinuousLinearMap.snd ℝ ℝ ℝ) with hRdef
  have hR : ∀ q : ℝ × ℝ, R q = (q.1, σb * q.2) := fun q => rfl
  have hRbij : Bijective R := by
    refine Involutive.bijective fun q => ?_
    rcases hσb with h | h <;> simp [hR, h]
  have hRdet : PreservesOrientation R.toLinearMap oR oR ↔ σb = 1 := by
    rw [preservesOrientation_self_iff_det_pos, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    rcases hσb with h | h <;> norm_num [LinearMap.toMatrix_apply, hR, h]
  -- the two readings of the band near the point
  have hev : (fun q : ℝ × ℝ => c.toFun (Complex.slitEnd l
      (c.width * ((√(1 + q.2 ^ 2))⁻¹ * q.2)) (c.turn l * q.1))) =ᶠ[𝓝 ((0 : ℝ), (1 : ℝ))]
      fun q => b i (R q) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < ((0 : ℝ), (1 : ℝ)).2 by simp)] with q hq
    rw [c.apply_end l _ q.2 hq, hR, ← mul_assoc,
      show c.turn l * c.turn l = 1 by rcases c.turn_eq l with h | h <;> simp [h], one_mul]
  have hψ := (c.isLocalDiffeomorphAt z₀ (hne hz₀).1 (hne hz₀).2).mdifferentiableAt (by simp)
  have hbd := (hb i).contMDiff.mdifferentiableAt (by simp) (x := R (0, 1))
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => b i (R q)) ((0 : ℝ), (1 : ℝ)) =
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b i) (R (0, 1))).comp R := by
    rw [show (fun q : ℝ × ℝ => b i (R q)) = b i ∘ R from rfl,
      mfderiv_comp ((0 : ℝ), (1 : ℝ)) hbd R.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      R.fderiv]
    rfl
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => c.toFun (Complex.slitEnd l
      (c.width * ((√(1 + q.2 ^ 2))⁻¹ * q.2)) (c.turn l * q.1))) ((0 : ℝ), (1 : ℝ)) =
      (differential 𝓘(ℝ, ℂ) (𝓡 2) c.toFun z₀).comp L :=
    (mfderiv_comp (g := c.toFun) ((0 : ℝ), (1 : ℝ)) hψ
      (hasMFDerivAt_iff_hasFDerivAt.2 hL).mdifferentiableAt).trans
      (congrArg _ (hasMFDerivAt_iff_hasFDerivAt.2 hL).mfderiv)
  rw [hev.mfderiv_eq, h1] at h2
  have hpt : c.toFun z₀ = b i (0, σb) := by
    simpa [z₀, hR] using hev.self_of_nhds
  show (PreservesOrientationAt OC o c.toFun z₀ ↔ (endKind l : ℝ) * c.turn l = -1) ↔
      (PreservesOrientationAt O o (b i) (0, σb) ↔ σb = 1)
  have e1 := preservesOrientation_comp_iff (A := L.toLinearMap)
    (B := (differential 𝓘(ℝ, ℂ) (𝓡 2) c.toFun z₀).toLinearMap) (o := oR) (o' := oC)
    (o'' := o.orient (c.toFun z₀)) hLbij
    (bijective_differential (c.isLocalDiffeomorphAt z₀ (hne hz₀).1 (hne hz₀).2) (by simp))
  have hR01 : R (0, 1) = (0, σb) := by simp [hR]
  have e2 := preservesOrientation_comp_iff (A := R.toLinearMap)
    (B := (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b i) (R (0, 1))).toLinearMap) (o := oR) (o' := oR)
    (o'' := o.orient (b i (R (0, 1)))) hRbij ((hb i).bijective_mfderiv _)
  rw [preservesOrientation_plane_iff, hLsign] at e1
  rw [hRdet] at e2
  have hsame : ((differential 𝓘(ℝ, ℂ) (𝓡 2) c.toFun z₀).toLinearMap ∘ₗ L.toLinearMap) =
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b i) (R (0, 1))).toLinearMap ∘ₗ R.toLinearMap :=
    (congrArg ContinuousLinearMap.toLinearMap h2).symm
  rw [hsame, hpt, ← hR01] at e1
  have hA : PreservesOrientationAt OC o c.toFun z₀ ↔
      PreservesOrientation (differential 𝓘(ℝ, ℂ) (𝓡 2) c.toFun z₀).toLinearMap oC
        (o.orient (b i (R (0, 1)))) := by
    rw [PreservesOrientationAt, hpt, hR01]
    rfl
  have hB : PreservesOrientationAt O o (b i) (0, σb) ↔
      PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b i) (R (0, 1))).toLinearMap oR
        (o.orient (b i (R (0, 1)))) := by rw [hR01]; rfl
  rw [hA, hB, iff_comm (a := PreservesOrientation _ oC _),
    iff_comm (a := PreservesOrientation _ oR _), ← e1, ← e2]

/-- **The signs of the ends.** One sign for each band and one for each chart fit at every end. -/
theorem exists_pantsSigns (o : ManifoldOrientation (𝓡 2) F)
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i)) {m : ℕ} (C : Fin m → PantsChart P b) :
    ∃ (β : Fin P.numComponents → ℤ) (η : Fin m → ℤ),
      (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ j, η j = 1 ∨ η j = -1) ∧
      ∀ j l, η j * endKind l * endTurn ((C j).turn l) =
        -(β ((C j).side l).1 * bandSign ((C j).side l).2) := by
  classical
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  set oR := (finBasis ℝ (ℝ × ℝ)).orientation
  set oC := pushOrientation Complex.equivRealProdCLM.symm.toLinearEquiv oR
  let O : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := .ofVectorSpace oR
  let OC : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ := .ofVectorSpace oC
  refine ⟨fun i => if PreservesOrientationAt O o (b i) 0 then 1 else -1,
    fun j => if PreservesOrientationAt OC o (C j).toFun 0 then 1 else -1,
    fun i => by dsimp only; split_ifs <;> simp, fun j => by dsimp only; split_ifs <;> simp,
    fun j l => ?_⟩
  set c := C j
  set i := (c.side l).1
  set z₀ := Complex.slitEnd l (c.width * ((√(1 + (1 : ℝ) ^ 2))⁻¹ * 1)) (c.turn l * 0)
  have hz₀ : z₀ ∈ ({-1, 1}ᶜ : Set ℂ) := c.end_mem one_pos _ l
  have hne : ∀ {z : ℂ}, z ∈ ({-1, 1}ᶜ : Set ℂ) → z ≠ -1 ∧ z ≠ 1 := fun {z} hz =>
    ⟨fun h => hz (.inl h), fun h => hz (.inr h)⟩
  have hchart : PreservesOrientationAt OC o c.toFun 0 ↔ PreservesOrientationAt OC o c.toFun z₀ :=
    preservesOrientationAt_iff_of_isPreconnected
      ((((Set.finite_singleton (1 : ℂ)).insert (-1)).countable.isPathConnected_compl_of_one_lt_rank
        (by simp [Complex.rank_real_complex])).isConnected.isPreconnected)
      (fun z hz => ((c.isLocalDiffeomorphAt z (hne hz).1 (hne hz).2).contMDiffAt).of_le (by simp))
      (fun z hz =>
        bijective_differential (c.isLocalDiffeomorphAt z (hne hz).1 (hne hz).2) (by simp))
      (by simp) hz₀
  set σb : ℝ := bif (c.side l).2 then 1 else -1
  have hband : PreservesOrientationAt O o (b i) 0 ↔ PreservesOrientationAt O o (b i) (0, σb) :=
    preservesOrientationAt_iff_of_isPreconnected isPreconnected_univ
      (fun q _ => ((hb i).contMDiff q).of_le (by simp))
      (fun q _ => (hb i).bijective_mfderiv q) (mem_univ _) (mem_univ _)
  have hkey := preservesOrientationAt_end_iff o hb c l
  rw [← hchart, ← hband] at hkey
  have hκ : (endKind l : ℝ) * c.turn l = (endKind l * endTurn (c.turn l) : ℤ) := by
    rw [Int.cast_mul, endTurn_cast (c.turn_eq l)]
  have hκ' : endKind l * endTurn (c.turn l) = 1 ∨ endKind l * endTurn (c.turn l) = -1 := by
    have hE : endKind l = 1 ∨ endKind l = -1 := by fin_cases l <;> simp [endKind]
    have hT : endTurn (c.turn l) = 1 ∨ endTurn (c.turn l) = -1 := by
      unfold endTurn; split_ifs <;> simp
    rcases hE with h | h <;> rcases hT with h' | h' <;> simp [h, h']
  rw [hκ] at hkey
  rw [mul_assoc]
  show (if PreservesOrientationAt OC o c.toFun 0 then (1 : ℤ) else -1) * _ =
    -((if PreservesOrientationAt O o (b i) 0 then (1 : ℤ) else -1) * _)
  by_cases hη : PreservesOrientationAt OC o c.toFun 0 <;>
    by_cases hβ : PreservesOrientationAt O o (b i) 0 <;>
      cases hs : (c.side l).2 <;> rcases hκ' with hk | hk <;> revert hkey <;>
        norm_num [σb, hs, hη, hβ, bandSign, c, hk]

end NormalSurfaces.Conjugacy
