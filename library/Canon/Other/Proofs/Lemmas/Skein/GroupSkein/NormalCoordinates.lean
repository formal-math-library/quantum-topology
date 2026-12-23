import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralFamily
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coordinates in the normal plane of a framed curve

Three vector fields along a map that are independent at every point express any other field along
it with continuous coefficients; a field is nowhere tangent to a curve as soon as its two
coefficients off the velocity do not vanish together. Combinations of smooth fields along a map
with smooth coefficients are smooth.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector whose coefficients off the first of three independent vectors do not both vanish is
independent of the first one. -/
lemma linearIndependent_pair_combination {v w u : E} (h : LinearIndependent ℝ ![v, w, u])
    {a b c : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0) :
    LinearIndependent ℝ ![v, a • v + b • w + c • u] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h3 := Fintype.linearIndependent_iff.1 h ![x + y * a, y * b, y * c] (by
    rw [Fin.sum_univ_three, ← hxy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    module)
  have e0 : x + y * a = 0 := by simpa using h3 0
  have e1 : y * b = 0 := by simpa using h3 1
  have e2 : y * c = 0 := by simpa using h3 2
  have hy : y = 0 := by
    rcases hbc with hb | hc
    · exact (mul_eq_zero.1 e1).resolve_right hb
    · exact (mul_eq_zero.1 e2).resolve_right hc
  subst hy
  exact ⟨by simpa using e0, rfl⟩

/-- In dimension three the coefficients in three independent vectors are quotients of
determinants. -/
lemma exists_eq_combination (B : Basis (Fin 3) ℝ E) {v w u : E}
    (h : LinearIndependent ℝ ![v, w, u]) (f : E) :
    B.det ![v, w, u] ≠ 0 ∧ ∃ a : ℝ, f = a • v + (B.det ![v, f, u] / B.det ![v, w, u]) • w +
      (B.det ![v, w, f] / B.det ![v, w, u]) • u := by
  have : FiniteDimensional ℝ E := Module.Basis.finiteDimensional_of_finite B
  have hsp := h.span_eq_top_of_card_eq_finrank (finrank_eq_card_basis B).symm
  have hD : B.det ![v, w, u] ≠ 0 := ((B.is_basis_iff_det).1 ⟨h, hsp⟩).ne_zero
  have hf : f ∈ Submodule.span ℝ (range ![v, w, u]) := hsp ▸ Submodule.mem_top
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have e1 : B.det ![v, g 0 • v + g 1 • w + g 2 • u, u] = g 1 * B.det ![v, w, u] := by
    simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, map_add, map_smul,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  have e2 : B.det ![v, w, g 0 • v + g 1 • w + g 2 • u] = g 2 * B.det ![v, w, u] := by
    simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, map_add, map_smul,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  refine ⟨hD, g 0, ?_⟩
  rw [e1, e2, mul_div_assoc, mul_div_assoc, div_self hD, mul_one, mul_one]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A tangent vector, read as an element of the model space. -/
abbrev modelVec {y : M} (v : TangentSpace I y) : E := v

omit [IsManifold I ∞ M] in
/-- The chart derivative at equal points. -/
lemma mfderiv_extChartAt_congr {x y z : M} (h : y = z) (v : E) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v = mfderiv I 𝓘(ℝ, E) (extChartAt I x) z v := by
  subst h
  rfl

section Combination

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A combination with smooth coefficients of two smooth fields along one map is smooth. -/
lemma contMDiff_combination {X Y : P → TangentBundle I M}
    (hX : ContMDiff 𝓘(ℝ, P) I.tangent ∞ X) (hY : ContMDiff 𝓘(ℝ, P) I.tangent ∞ Y)
    (hproj : ∀ p, (Y p).proj = (X p).proj) {a b : P → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) :
    ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun p =>
      (⟨(X p).proj, (a p • (modelVec (I := I) (X p).2) + b p • (modelVec (I := I) (Y p).2) : E)⟩ :
        TangentBundle I M) := by
  intro p
  set x := (X p).proj
  have hs : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hcX := contDiffAt_tangentCoord (hX p) hs
  have hcY := contDiffAt_tangentCoord (hY p) (by rw [hproj]; exact hs : (Y p).proj ∈ _)
  have hev : ∀ᶠ q in 𝓝 p, (X q).proj ∈ (extChartAt I x).source :=
    (contMDiffAt_proj_comp (hX p)).continuousAt.eventually_mem
      ((isOpen_extChartAt_source x).mem_nhds hs)
  let F : P → E × E := fun q => ((tangentCoord I x (X q)).1,
    a q • (tangentCoord I x (X q)).2 + b q • (tangentCoord I x (Y q)).2)
  have h2 : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞ F
      {q | (X q).proj ∈ (extChartAt I x).source} p :=
    ((hcX.fst.prodMk ((ha.contDiffAt.smul hcX.snd).add
      (hb.contDiffAt.smul hcY.snd))).contDiffWithinAt).contMDiffWithinAt
  have h3 := ((contMDiffOn_tangentPoint (I := I) x) (F p)
    ⟨(extChartAt I x).map_source hs, trivial⟩).comp p h2
      fun q hq => ⟨(extChartAt I x).map_source hq, trivial⟩
  have he : ∀ q : P, (X q).proj ∈ (extChartAt I x).source →
      (⟨(X q).proj, (a q • (modelVec (I := I) (X q).2) + b q • (modelVec (I := I) (Y q).2) : E)⟩ :
        TangentBundle I M) =
        tangentPoint I x (F q) := fun q hq => by
    conv_lhs => rw [← tangentPoint_tangentCoord (p :=
      (⟨(X q).proj, (a q • (modelVec (I := I) (X q).2) + b q • (modelVec (I := I) (Y q).2) : E)⟩ :
        TangentBundle I M)) hq]
    congr 1
    refine Prod.ext rfl ?_
    refine ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) (X q).proj).map_add _ _).trans
      (congrArg₂ (· + ·) ?_ ?_)
    · exact (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (X q).proj).map_smul _ _
    · exact ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) (X q).proj).map_smul _ _).trans
        (congrArg (b q • ·) (mfderiv_extChartAt_congr (hproj q) _).symm)
  exact (h3.congr (fun q hq => he q hq) (he p hs)).contMDiffAt hev

end Combination

/-- Along a curve, any field has continuous periodic coefficients in the velocity and two further
fields that make a frame with it. -/
theorem exists_coefficients (hE : finrank ℝ E = 3) {w u f : ℝ → TangentBundle I M}
    (hw : ContMDiff 𝓘(ℝ) I.tangent ∞ w) (hu : ContMDiff 𝓘(ℝ) I.tangent ∞ u)
    (hf : ContMDiff 𝓘(ℝ) I.tangent ∞ f) (hwp : Periodic w 1) (hup : Periodic u 1)
    (hfp : Periodic f 1) (hu' : ∀ t, (u t).proj = (w t).proj)
    (hf' : ∀ t, (f t).proj = (w t).proj)
    (hind : ∀ t, LinearIndependent ℝ (M := E)
      ![curveVelocity I (fun s => (w s).proj) t, (modelVec (I := I) (w t).2),
        (modelVec (I := I) (u t).2)]) :
    ∃ β γ : ℝ → ℝ, Continuous β ∧ Continuous γ ∧ Periodic β 1 ∧ Periodic γ 1 ∧
      ∀ t, ∃ a : ℝ, (modelVec (I := I) (f t).2) = a • modelVec (I := I)
        (curveVelocity I (fun s => (w s).proj) t) +
        β t • (modelVec (I := I) (w t).2) + γ t • (modelVec (I := I) (u t).2) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  let B : Basis (Fin 3) ℝ E := finBasisOfFinrankEq ℝ E hE
  set c : ℝ → M := fun s => (w s).proj
  have hc : ContMDiff 𝓘(ℝ) I ∞ c :=
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp hw
  have hcp : Periodic c 1 := fun t => congrArg TotalSpace.proj (hwp t)
  let v : ℝ → E := fun t => curveVelocity I c t
  let D : E → E → E → ℝ := fun a b d => B.det ![a, b, d]
  have hDcont : Continuous fun z : E × E × E => D z.1 z.2.1 z.2.2 := by
    simp only [D, Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i k => ?_)
    simp only [Basis.toMatrix_apply]
    refine ((B.coord i).continuous_of_finiteDimensional).comp (f := fun z : E × E × E =>
      ![z.1, z.2.1, z.2.2] k) ?_
    fin_cases k <;> simp <;> fun_prop
  have hDat : ∀ {g₁ g₂ g₃ : ℝ → E} {a : ℝ}, ContinuousAt g₁ a → ContinuousAt g₂ a →
      ContinuousAt g₃ a → ContinuousAt (fun t => D (g₁ t) (g₂ t) (g₃ t)) a :=
    fun {g₁ g₂ g₃ a} h₁ h₂ h₃ =>
      hDcont.continuousAt.comp (f := fun t => (g₁ t, g₂ t, g₃ t)) (h₁.prodMk (h₂.prodMk h₃))
  have hDeq : ∀ a b d, D a b d = B.det ![a, b, d] := fun _ _ _ => rfl
  clear_value D
  let β : ℝ → ℝ := fun t => D (v t) (modelVec (I := I) (f t).2) (modelVec (I := I) (u t).2) / D
    (v t) (modelVec (I := I) (w t).2) (modelVec (I := I) (u t).2)
  let γ : ℝ → ℝ := fun t => D (v t) (modelVec (I := I) (w t).2) (modelVec (I := I) (f t).2) / D
    (v t) (modelVec (I := I) (w t).2) (modelVec (I := I) (u t).2)
  -- the quotients may be computed in a chart
  have hchart : ∀ a : ℝ, ∀ᶠ t in 𝓝 a, ∀ X Y : E,
      D (v t) X Y / D (v t) (modelVec (I := I) (w t).2) (modelVec (I := I) (u t).2) =
        D (deriv (extChartAt I (c a) ∘ c) t) (mfderiv I 𝓘(ℝ, E) (extChartAt I (c a)) (c t) X)
            (mfderiv I 𝓘(ℝ, E) (extChartAt I (c a)) (c t) Y) /
          D (deriv (extChartAt I (c a) ∘ c) t) (tangentCoord I (c a) (w t)).2
            (tangentCoord I (c a) (u t)).2 := fun a => by
    filter_upwards [hc.continuous.continuousAt.eventually_mem
      ((isOpen_extChartAt_source (I := I) (c a)).mem_nhds (mem_extChartAt_source (c a)))]
      with t ht X Y
    let A : E →ₗ[ℝ] E := (mfderiv I 𝓘(ℝ, E) (extChartAt I (c a)) (c t)).toLinearMap
    have hA : ∀ x y z : E, D (A x) (A y) (A z) = LinearMap.det A * D x y z := fun x y z => by
      rw [hDeq, hDeq, ← Basis.det_comp]
      congr 1
      funext i
      fin_cases i <;> rfl
    have hdet : LinearMap.det A ≠ 0 := by
      intro h0
      exact (LinearMap.isUnit_iff_ker_eq_bot A).2
        (LinearMap.ker_eq_bot.2 (injective_mfderiv_extChartAt ht)) |>.map LinearMap.det
        |>.ne_zero h0
    have hv : A (v t) = deriv (extChartAt I (c a) ∘ c) t :=
      mfderiv_extChartAt_curveVelocity ((hc t).mdifferentiableAt (by simp)) ht
    have hwt : A (modelVec (I := I) (w t).2) = (tangentCoord I (c a) (w t)).2 := rfl
    have hut : A (modelVec (I := I) (u t).2) = (tangentCoord I (c a) (u t)).2 :=
      (mfderiv_extChartAt_congr (hu' t) _).symm
    rw [← hv, ← hwt, ← hut]
    show _ = D (A (v t)) (A X) (A Y) / _
    rw [hA, hA, mul_div_mul_left _ _ hdet]
  have hcoord : ∀ {g : ℝ → TangentBundle I M}, ContMDiff 𝓘(ℝ) I.tangent ∞ g →
      (∀ t, (g t).proj = c t) → ∀ a,
        ContinuousAt (fun t => (tangentCoord I (c a) (g t)).2) a := fun {g} hg hgc a =>
    (contDiffAt_tangentCoord (hg a)
      (by rw [hgc]; exact mem_extChartAt_source (c a) : (g a).proj ∈ _)).snd.continuousAt
  have hvel : ∀ a, ContinuousAt (deriv (extChartAt I (c a) ∘ c)) a := fun a => by
    have hd : ContDiffAt ℝ ∞ (extChartAt I (c a) ∘ c) a := contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt).comp a (hc a))
    rw [show deriv (extChartAt I (c a) ∘ c) = fun s => fderiv ℝ (extChartAt I (c a) ∘ c) s 1 from
      funext fun s => fderiv_apply_one_eq_deriv.symm]
    exact ((hd.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
  have hquot : ∀ {X Y : ℝ → TangentBundle I M}, ContMDiff 𝓘(ℝ) I.tangent ∞ X →
      (∀ t, (X t).proj = c t) → ContMDiff 𝓘(ℝ) I.tangent ∞ Y → (∀ t, (Y t).proj = c t) →
      Continuous fun t => D (v t) (modelVec (I := I) (X t).2) (modelVec (I := I) (Y t).2) / D (v t)
        (modelVec (I := I) (w t).2) (modelVec (I := I) (u t).2) := by
    intro X Y hX hXc hY hYc
    refine continuous_iff_continuousAt.2 fun a => ?_
    have hne : D (deriv (extChartAt I (c a) ∘ c) a) (tangentCoord I (c a) (w a)).2
        (tangentCoord I (c a) (u a)).2 ≠ 0 := by
      rw [hDeq]
      refine (exists_eq_combination B ?_ 0).1
      have hs := mem_extChartAt_source (I := I) (c a)
      let A : E →ₗ[ℝ] E := (mfderiv I 𝓘(ℝ, E) (extChartAt I (c a)) (c a)).toLinearMap
      have h := (hind a).map' A (LinearMap.ker_eq_bot.2 (injective_mfderiv_extChartAt hs))
      rw [show (![deriv (extChartAt I (c a) ∘ c) a, (tangentCoord I (c a) (w a)).2,
          (tangentCoord I (c a) (u a)).2] : Fin 3 → E) =
        A ∘ ![curveVelocity I c a, modelVec (I := I) (w a).2, modelVec (I := I) (u a).2] from
          funext fun i => ?_]
      · exact h
      fin_cases i
      · exact (mfderiv_extChartAt_curveVelocity ((hc a).mdifferentiableAt (by simp)) hs).symm
      · rfl
      · exact mfderiv_extChartAt_congr (hu' a) _
    refine ContinuousAt.congr (f := fun t =>
      D (deriv (extChartAt I (c a) ∘ c) t) (tangentCoord I (c a) (X t)).2
          (tangentCoord I (c a) (Y t)).2 /
        D (deriv (extChartAt I (c a) ∘ c) t) (tangentCoord I (c a) (w t)).2
          (tangentCoord I (c a) (u t)).2) ?_ ((hchart a).mono fun t ht =>
      ((ht (modelVec (I := I) (X t).2) (modelVec (I := I) (Y t).2)).trans ?_).symm)
    · exact (hDat (hvel a) (hcoord hX hXc a) (hcoord hY hYc a)).div
        (hDat (hvel a) (hcoord hw (fun _ => rfl) a) (hcoord hu hu' a)) hne
    · rw [← mfderiv_extChartAt_congr (hXc t), ← mfderiv_extChartAt_congr (hYc t)]
      rfl
  have hvp : ∀ t, v (t + 1) = v t := fun t => by
    have h := curveVelocity_add_intCast (I := I) hc hcp t 1
    rw [Int.cast_one] at h
    exact h
  have hmv : ∀ {g : ℝ → TangentBundle I M}, Periodic g 1 → ∀ t,
      modelVec (I := I) (g (t + 1)).2 = modelVec (I := I) (g t).2 := fun {g} hg t =>
    congrArg (fun p : TangentBundle I M => modelVec (I := I) p.2) (hg t)
  refine ⟨β, γ, hquot hf hf' hu hu', hquot hw (fun _ => rfl) hf hf', fun t => ?_, fun t => ?_,
    fun t => ?_⟩
  · simp only [β, hvp t, hmv hwp t, hmv hup t, hmv hfp t]
  · simp only [γ, hvp t, hmv hwp t, hmv hup t, hmv hfp t]
  · simp only [β, γ, hDeq]
    exact (exists_eq_combination B (hind t) _).2

end Canon.Skein
