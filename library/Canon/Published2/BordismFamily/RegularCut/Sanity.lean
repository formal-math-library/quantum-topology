import Canon.Geometry.Manifold.Bordism.HigherEmbedded
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.SmoothCurve
import Canon.Lemmas.Links2.BordismFamily.LinearFamily
import Canon.Published2.BordismFamily.RegularCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for regular cuts

The circle in the plane can be cut at all heights but those of its lowest and its highest point.
The diagonal of the plane can be cut in each direction, but not in both at one of its points.  A
family of moving points can be cut at no time that the points take.  The intervals of a simplex of
the space of embedded bordisms are regular cuts.  For a single bordism, cut at one time in each
direction, the notion is that of Lurie's model (`Bordism.IsCutRegular`).
-/

namespace Published2.BordismFamily.RegularCutTests

open HigherBord

open scoped ContDiff Manifold

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The circle of radius `1/8` about the point `(0, 1/2)` of the plane can be cut at all heights but
those of its lowest and its highest point: a set `A` of heights is a regular cut exactly when it
contains neither `3/8` nor `5/8`. -/
theorem isRegularCut_circle_iff (A : Set ℝ) :
    IsRegularCut circleSet Set.univ (fun _ _ => A) ↔ 3 / 8 ∉ A ∧ 5 / 8 ∉ A := by
  have crit (h : ℝ) (hh : (h - 1 / 2) ^ 2 = 1 / 64)
      (H : IsRegularCut circleSet Set.univ fun _ _ => A) : h ∉ A := fun hA => by
    let x : Total 1 1 0 := (fun _ => 0, fun _ => h, ExtSimplex.vertex 0)
    have hx : x ∈ circleSet := by
      change (0 : ℝ) ^ 2 + (h - 1 / 2) ^ 2 = 1 / 64
      rw [hh]
      norm_num
    obtain ⟨v, hv, hv'⟩ := H x hx (fun _ => hA) fun _ => 1
    rw [mem_verticalSpace_circleSet hx] at hv
    have h1 : v.2 0 = 1 := hv' ⟨0, trivial⟩
    have h2 : (0 : ℝ) * v.1 0 + (h - 1 / 2) * v.2 0 = 0 := hv
    rw [h1] at h2
    nlinarith
  refine ⟨fun H => ⟨crit _ (by norm_num) H, crit _ (by norm_num) H⟩, ?_⟩
  rintro ⟨h3, h5⟩ x hx hA t
  have hA' : x.2.1 0 ∈ A := hA ⟨0, trivial⟩
  have hx' : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
  have h0 : x.1 0 ≠ 0 := fun h0 => by
    have h : (x.2.1 0 - 3 / 8) * (x.2.1 0 - 5 / 8) = 0 := by
      rw [h0] at hx'
      nlinarith
    rcases mul_eq_zero.1 h with h | h
    · exact h3 (by rwa [sub_eq_zero.1 h] at hA')
    · exact h5 (by rwa [sub_eq_zero.1 h] at hA')
  refine ⟨(fun _ => -((x.2.1 0 - 1 / 2) * t ⟨0, trivial⟩) / x.1 0, fun _ => t ⟨0, trivial⟩), ?_,
    fun i => congrArg t (Subtype.ext (Subsingleton.elim _ _))⟩
  rw [mem_verticalSpace_circleSet hx]
  change x.1 0 * (-((x.2.1 0 - 1 / 2) * t ⟨0, trivial⟩) / x.1 0) +
    (x.2.1 0 - 1 / 2) * t ⟨0, trivial⟩ = 0
  field_simp
  ring

/-- Every cut of the diagonal of the plane in one of the two directions is regular. -/
theorem isRegularCut_diagonal_singleton (i : Fin 2)
    (J : ({i} : Set (Fin 2)) → ExtSimplex 0 → Set ℝ) :
    IsRegularCut {y : Total 0 2 0 | y.2.1 0 = y.2.1 1} {i} J := fun _ hx _ t =>
  ⟨(0, fun _ => t ⟨i, rfl⟩), (mem_verticalSpace_diagonal hx _).2 rfl,
    fun j => congrArg t (Subtype.ext j.2.symm)⟩

/-- The diagonal of the plane can be cut at the times `c 0` and `c 1` in both directions at once
exactly when the point with these coordinates is not on it: a curve has no submersion to the
plane. -/
theorem isRegularCut_diagonal_iff (c : Fin 2 → ℝ) :
    IsRegularCut {y : Total 0 2 0 | y.2.1 0 = y.2.1 1} Set.univ (fun i _ => {c i}) ↔
      c 0 ≠ c 1 := by
  refine ⟨fun H hc => ?_, fun hc x hx hJ =>
    absurd ((hJ ⟨0, trivial⟩).symm.trans (hx.trans (hJ ⟨1, trivial⟩))) hc⟩
  obtain ⟨v, hv, hvt⟩ := H (0, c, ExtSimplex.vertex 0) hc (fun _ => rfl) fun i => ![1, 0] i
  have h := (hvt ⟨0, trivial⟩).symm.trans
    (((mem_verticalSpace_diagonal (x := (0, c, ExtSimplex.vertex 0)) hc v).1 hv).trans
      (hvt ⟨1, trivial⟩))
  simp at h

/-- A family of points of the line that moves with the parameter, `t = s_0`, has no regular cut at
the times that the point takes, although the family is a curve that projects diffeomorphically to
the line. -/
theorem isRegularCut_movingPoint_iff (A : Set ℝ) :
    IsRegularCut {y : Total 0 1 1 | y.2.1 0 = y.2.2.1 0} Set.univ (fun _ _ => A) ↔ A = ∅ := by
  refine ⟨fun H => Set.eq_empty_of_forall_notMem fun a ha => ?_, ?_⟩
  · obtain ⟨v, hv, hvt⟩ := H (0, fun _ => a, ⟨![a, 1 - a], by simp⟩) rfl (fun _ => ha) fun _ => 1
    have h := (mem_verticalSpace_linear
      { toFun := fun e => e.2.1 0 - e.2.2 0
        map_add' := fun _ _ => add_sub_add_comm _ _ _ _
        map_smul' := fun _ _ => (mul_sub _ _ _).symm }
      (fun _ => sub_eq_zero.symm) (u := (0, 1)) (sub_zero 1)
      (x := (0, fun _ => a, ⟨![a, 1 - a], by simp⟩)) rfl v).1 hv
    exact one_ne_zero ((hvt ⟨0, trivial⟩).symm.trans (sub_eq_zero.1 h))
  · rintro rfl x - hJ
    exact (hJ ⟨0, trivial⟩).elim

/-- The intervals of a simplex of the space of embedded bordisms are regular cuts, in any set `S` of
directions: condition (3) of Calaque and Scheimbauer implies the condition on critical values. -/
theorem isRegularCut_intervals (σ : PBordSimplex r n d k l) (S : Set (Fin d))
    (j : ∀ i : S, Fin (k i + 1)) :
    IsRegularCut σ.M S fun i s => Set.Icc ((σ.I i).a (j i) s) ((σ.I i).b (j i) s) := by
  classical
  intro x hx hJ t
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, Submodule.zero_mem _, fun i => i.2.elim⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Set.exists_min_image S id S.toFinite hS
  obtain ⟨hxM, c, F, -, hF, -, hsurj⟩ :=
    σ.cut_submersive i₀ (j ⟨i₀, hi₀⟩) x hx (hJ ⟨i₀, hi₀⟩).1 (hJ ⟨i₀, hi₀⟩).2
  obtain ⟨e, he, hp⟩ := hsurj (fun q => if h : q.1 ∈ S then t ⟨q.1, h⟩ else 0, 0)
    ⟨trivial, Submodule.zero_mem _⟩
  refine ⟨(e.1, e.2.1), ?_, fun i => ?_⟩
  · have h : ((e.1, e.2.1, 0) : Ambient r d l) = e :=
      Prod.ext rfl (Prod.ext rfl (congrArg Prod.snd hp).symm)
    change ((e.1, e.2.1, 0) : Ambient r d l) ∈ tangentSpace _ _
    rw [h, tangentSpace_eq_ker hF hxM]
    exact he
  · exact (congrFun (congrArg Prod.fst hp) ⟨i.1, hmin i i.2⟩).trans (dif_pos i.2)

/-- A regular cut of a family stays regular when the family is pulled back along a map of extended
simplices, in particular for each member over a vertex. -/
theorem isRegularCut_spatial (σ : PBordSimplex r n d k l) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    {S : Set (Fin d)} {J : S → ExtSimplex l → Set ℝ} (H : IsRegularCut σ.M S J) :
    IsRegularCut (σ.spatial f).M S fun i s => J i (ExtSimplex.map f s) := fun x hx hJ t => by
  obtain ⟨v, hv, hvt⟩ := H (Total.map f x) hx hJ t
  exact ⟨v, (σ.verticalSpace_spatial f x hx).symm ▸ hv, hvt⟩

/-- For a single bordism the vertical tangent vectors at a point are the tangent vectors of the
bordism, the velocities of the smooth curves in it. -/
theorem mem_verticalSpace_iff_mem_tangentPlane (σ : PBordSimplex r n d k 0) {x : Total r d 0}
    (hx : x ∈ σ.M) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace σ.M x ↔ v ∈ Manifold.tangentPlane 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ))
      {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} (x.1, x.2.1) := by
  have hs (s : ExtSimplex 0) : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  constructor
  · intro hv
    obtain ⟨hxM, c, F, -, hF, -, -⟩ := σ.submersion x hx
    obtain ⟨ε, hε, p, hp, hpM, hp0, hpv⟩ := (mem_tangentSpace_iff_exists_smooth_curve hF hxM _).1 hv
    let ρ : ℝ → ℝ := fun t => ε / 2 * Real.sin (2 / ε * t)
    have hρ : ContDiff ℝ ∞ ρ := contDiff_const.mul (contDiff_const.mul contDiff_id).sin
    have hρε (t : ℝ) : ρ t ∈ Set.Ioo (-ε) ε := by
      have h1 := Real.neg_one_le_sin (2 / ε * t)
      have h2 := Real.sin_le_one (2 / ε * t)
      constructor <;> simp only [ρ] <;> nlinarith
    have hρ0 : ρ 0 = 0 := by simp [ρ]
    have hρ' : HasDerivAt ρ 1 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 / ε)).sin.const_mul (ε / 2)
      simpa [hε.ne'] using h
    let L : Ambient r d 0 →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    refine Submodule.subset_span ⟨fun t => L (p (ρ t)), ?_, ?_, fun t => ?_, ?_⟩
    · exact (L.contDiff.comp (hp.comp_contDiff hρ hρε)).contMDiff
    · change L (p (ρ 0)) = _
      rw [hρ0, hp0]
      rfl
    · obtain ⟨y, hy, hyp⟩ := hpM (ρ t) (hρε t)
      change ((p (ρ t)).1, (p (ρ t)).2.1, ExtSimplex.vertex 0) ∈ σ.M
      rw [← hyp, ← hs y.2.2]
      exact hy
    · have hp' : HasDerivAt p (v.1, v.2, (0 : Fin 1 → ℝ)) (ρ 0) := by
        rw [hρ0]
        exact ((hp.contDiffAt (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)).differentiableAt
          (by simp)).hasDerivAt.congr_deriv hpv
      have h := (L.hasFDerivAt.comp_hasDerivAt 0 (hp'.scomp 0 hρ')).hasFDerivAt.hasMFDerivAt.mfderiv
      rw [show (fun t => L (p (ρ t))) = L ∘ p ∘ ρ from rfl, h]
      exact (one_smul ℝ _).trans (congrArg L (one_smul ℝ _))
  · intro hv
    refine Submodule.span_le (p := verticalSpace σ.M x) |>.2 ?_ hv
    rintro _ ⟨γ, hγ, h0, hM, rfl⟩
    have hγ' : HasDerivAt γ (fderiv ℝ γ 0 1) 0 :=
      ((hγ.contDiff.differentiable (by simp)) 0).hasFDerivAt.hasDerivAt
    let J : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] Ambient r d 0 :=
      (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)
    have h := (J.hasFDerivAt.comp_hasDerivAt 0 hγ').add_const (0, 0, (ExtSimplex.vertex 0).1)
    have hJ (y : (Fin r → ℝ) × (Fin d → ℝ)) : J y + (0, 0, (ExtSimplex.vertex 0).1) =
        Total.toAmbient (y.1, y.2, ExtSimplex.vertex 0) :=
      Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))
    rw [mfderiv_eq_fderiv]
    refine mem_tangentSpace_of_hasDerivAt h ?_ (Filter.Eventually.of_forall fun t => ?_)
    · refine (hJ (γ 0)).trans ?_
      rw [h0, ← hs x.2.2]
    · exact ⟨_, hM t, (hJ (γ t)).symm⟩

/-- For a single bordism and one time in each direction of `S`, the cut is regular exactly when, at
the points of the bordism with these times, the projection to `ℝ^S` is submersive in the sense of
`Bordism.IsSubmersiveAt`. -/
theorem isRegularCut_singleton_iff (σ : PBordSimplex r n d k 0) (S : Set (Fin d)) (c : Fin d → ℝ) :
    IsRegularCut σ.M S (fun i _ => {c i}) ↔
      ∀ y ∈ {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M},
        (∀ i ∈ S, y.2 i = c i) →
          Bordism.IsSubmersiveAt {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} S y := by
  classical
  constructor
  · intro H y hy hc t
    obtain ⟨v, hv, hvt⟩ := H _ hy (fun i => hc i i.2) fun i => t i
    exact ⟨v, (mem_verticalSpace_iff_mem_tangentPlane σ hy v).1 hv, fun i hi => hvt ⟨i, hi⟩⟩
  · intro H x hx hc t
    have hx' : (x.1, x.2.1, ExtSimplex.vertex 0) ∈ σ.M := by
      rwa [← Subsingleton.elim x.2.2 (ExtSimplex.vertex 0)]
    obtain ⟨v, hv, hvt⟩ := H (x.1, x.2.1) hx' (fun i hi => hc ⟨i, hi⟩)
      fun i => if h : i ∈ S then t ⟨i, h⟩ else 0
    exact ⟨v, (mem_verticalSpace_iff_mem_tangentPlane σ hx v).2 hv,
      fun i => (hvt i i.2).trans (dif_pos i.2)⟩

/-- A single bordism can be cut at one time `c i` in each direction, in the sense of Lurie's model,
exactly when for each set of directions these times are a regular cut. -/
theorem forall_isRegularCut_iff_isCutRegular (σ : PBordSimplex r n d k 0) (c : Fin d → ℝ) :
    (∀ S : Set (Fin d), IsRegularCut σ.M S fun i _ => {c i}) ↔
      Bordism.IsCutRegular {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} c :=
  forall_congr' fun S => isRegularCut_singleton_iff σ S c

end Published2.BordismFamily.RegularCutTests
