import Canon.Other.Proofs.Lemmas.Manifold.Graph.TransverseDisc
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Crossing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Cycles
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.DiscGraph
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# Loops of the surface as meridians of the model graph

On the standard surface without the crossings the loop across a hole through the right leg and
the loop round a hole are, in the complement of the model graph in the sphere, meridians of the
arc of that leg and of the circle at that hole, and a meridian of a crossing is one of the leg
through the point, all with signs given by the directions.

## Main definitions

* `Canon.JohnsonModel.legLoop`, `Canon.JohnsonModel.holeLoop`: the loops across and round a hole.

## Main results

* `Canon.JohnsonModel.exists_meridian_legLoop`, `Canon.JohnsonModel.exists_meridian_holeLoop`,
  `Canon.JohnsonModel.exists_meridian_point`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

universe u v

open HandlebodyProfile (Surface)
open RegularFunction (incl contMDiff_incl isEmbedding_incl)
open StandardSurface (Space holeAbscissa arcCurve exists_holeCircle)

variable (l : Layout)

lemma notMem_crossPoint {a : Surface l.genus} (ha : 2 ≤ incl a 0) : a ∉ range (crossPoint l) := by
  rintro ⟨j, rfl⟩
  have h : incl (crossPoint l j) = turn.symm (crossPlace l j) := by
    rw [← turn_incl_crossPoint, ContinuousLinearEquiv.symm_apply_apply]
  rw [h, turn_symm_apply] at ha
  simp [crossPlace] at ha
  norm_num at ha

lemma two_le_arcCurve (i : Fin l.genus) (t : ℝ) :
    2 ≤ incl ((arcCurve l.genus false i.2).toFun t) 0 := by
  rw [(StandardSurface.arcCurve_coord (s := false) i.2 ⟨t, rfl⟩).1]
  linarith [Layout.three_le_holeAbscissa i]

lemma two_le_holeCircle (i : Fin l.genus) (t : ℝ) :
    2 ≤ incl ((exists_holeCircle i.2).choose.toFun t) 0 := by
  erw [(exists_holeCircle i.2).choose_spec.2 t]
  simp
  linarith [Real.neg_one_le_cos (2 * π * t), (Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)]

lemma exists_legLoop (i : Fin l.genus) : ∃ γ : C(Circle, ↥(range (crossPoint l))ᶜ),
    ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : Surface l.genus) =
      (arcCurve l.genus false i.2).toFun t :=
  exists_circleLoop (arcCurve l.genus false i.2).contMDiff_toFun.continuous
    (arcCurve l.genus false i.2).periodic fun t => notMem_crossPoint l (two_le_arcCurve l i t)

lemma exists_holeLoop (i : Fin l.genus) : ∃ γ : C(Circle, ↥(range (crossPoint l))ᶜ),
    ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : Surface l.genus) =
      (exists_holeCircle i.2).choose.toFun t :=
  exists_circleLoop (exists_holeCircle i.2).choose.contMDiff_toFun.continuous
    (exists_holeCircle i.2).choose.periodic fun t =>
      notMem_crossPoint l (two_le_holeCircle l i t)

/-- The curve across a hole on the side of the right leg, as a loop off the crossings. -/
def legLoop (i : Fin l.genus) : C(Circle, ↥(range (crossPoint l))ᶜ) :=
  (exists_legLoop l i).choose

/-- The circle round a hole in the plane of the holes, as a loop off the crossings. -/
def holeLoop (i : Fin l.genus) : C(Circle, ↥(range (crossPoint l))ᶜ) :=
  (exists_holeLoop l i).choose

lemma legLoop_exp (i : Fin l.genus) (t : ℝ) :
    (legLoop l i (Circle.exp (2 * π * t)) : Surface l.genus) =
      (arcCurve l.genus false i.2).toFun t :=
  (exists_legLoop l i).choose_spec t

lemma incl_holeLoop_exp (i : Fin l.genus) (t : ℝ) :
    incl (holeLoop l i (Circle.exp (2 * π * t)) : Surface l.genus) =
      !₂[3 * ((i : ℝ) + 1) + cos (2 * π * t), sin (2 * π * t), 0] := by
  rw [holeLoop, (exists_holeLoop l i).choose_spec t]
  exact (exists_holeCircle i.2).choose_spec.2 t

lemma turn_incl_holeLoop_exp (i : Fin l.genus) (t : ℝ) :
    turn (incl (holeLoop l i (Circle.exp (2 * π * t)) : Surface l.genus)) =
      !₂[-sin (2 * π * t), holeAbscissa i + cos (2 * π * t), 0] := by
  rw [incl_holeLoop_exp, turn_apply]
  ext n
  fin_cases n <;> simp [holeAbscissa]

variable {l} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon)

/-- The loop across a hole through its right leg is, in the complement of the graph, the reverse
of the meridian of the leg read upwards. -/
theorem exists_meridian_legLoop (i : Fin l.genus)
    (e : C(↥(range (crossPoint l))ᶜ, ↥(toSphereThree '' (graph C B).1.image)ᶜ))
    (he : ∀ y, (e y : SphereThree) = param l.genus y) :
    ∃ μ : C(Circle, ↥(toSphereThree '' (graph C B).1.image)ᶜ),
      IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
        (fun t => toSphereThree ((graph C B).1.curve
          (.inr (Fintype.equivFin (Arc l) (legArc i true false))) t))
        ((graph C B).1.domain (.inr (Fintype.equivFin (Arc l) (legArc i true false)))) μ ∧
      loopHomologyClass (e.comp (legLoop l i)) =
        (if (arcEnd C (legArc i true false)).2 = decide (i.1 = l.pair) then (-1 : ℤ) else 1) •
          loopHomologyClass μ := by
  obtain ⟨σ, hσ, hσc, hσz⟩ := exists_axisTime C B (k := i) (s := false) ⟨i.2, nofun⟩
  simp only [Bool.not_false, beq_true] at hσ hσz
  -- the loop in the chart
  have hloop : ∀ t : ℝ, (e (legLoop l i (Circle.exp (2 * π * t))) : SphereThree) = toSphereThree
      (discChart l.genus i false !₂[1 / 2 * cos (2 * π * t), -(1 / 2 * sin (2 * π * t)), 0]) := by
    intro t
    have hd := turn_incl_discBand (g := l.genus) i.2 false (-t) 0
    have hb : discBand l.genus i false (-t, 0) = (arcCurve l.genus false i.2).toFun t := by
      simp [discBand, arcCurve]
    rw [hb] at hd
    rw [he, legLoop_exp, param, hd]
    simp [mul_neg]
  -- a chart with the axis along the strand
  have key : ∀ (b : Bool) (ν : C(Circle, ↥(toSphereThree '' (graph C B).1.image)ᶜ)),
      (if b then StrictMono σ else StrictAnti σ) →
      (∀ t : ℝ, (ν (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree
        (discChart l.genus i false
        !₂[1 / 2 * cos (2 * π * t), (if b then 1 else -1) * (1 / 2 * sin (2 * π * t)), 0])) →
      IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
        (fun t => toSphereThree ((graph C B).1.curve
          (.inr (Fintype.equivFin (Arc l) (legArc i true false))) t))
        ((graph C B).1.domain (.inr (Fintype.equivFin (Arc l) (legArc i true false)))) ν := by
    intro b ν hb hν
    set ε : ℝ := if b then 1 else -1 with hε
    have hε0 : ε ≠ 0 := by cases b <;> norm_num [hε]
    let A : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[p 0 / 2, ε * (p 1 / 2), ε * p 2]
        invFun := fun p => !₂[2 * p 0, 2 * (p 1 / ε), p 2 / ε]
        left_inv := fun p => by ext n; fin_cases n <;> simp <;> field_simp
        right_inv := fun p => by ext n; fin_cases n <;> simp <;> field_simp
        map_add' := fun p q => by ext n; fin_cases n <;> simp <;> ring
        map_smul' := fun c p => by ext n; fin_cases n <;> simp <;> ring }
    have hA : ∀ p, A p = !₂[p 0 / 2, ε * (p 1 / 2), ε * p 2] := fun p => rfl
    have hAor : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) A := by
      intro x
      show PreservesOrientation (mfderiv (𝓡 3) (𝓡 3) A x).toLinearMap (euclideanOrientation 3)
        (euclideanOrientation 3)
      rw [mfderiv_eq_fderiv, A.fderiv]
      refine (preservesOrientation_self_iff_det_pos (E := Space)
        (A : Space →L[ℝ] Space).toLinearMap _).2 ?_
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      cases b <;> simp [LinearMap.toMatrix_apply, hA, hε]
    have hloc := isLocalDiffeomorphAt_discChart (g := l.genus) i.2 false
    let χ : Space → Space := discChart l.genus i false ∘ A
    have hχl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := fun x =>
      (A.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := Space) (hloc _)
    refine ⟨toSphereThree ∘ χ,
      fun x => (hχl x).comp (K := 𝓡 3) (P := SphereThree)
        (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _),
      toSphereThree_injective.comp ((discChart_injective i.2 false).comp A.injective),
      IsOrientationPreserving.comp preservesOrientationAt_toSphereThree
        (IsOrientationPreserving.comp (isOrientationPreserving_discChart i.2 false) hAor
          (fun y => (hloc y).mdifferentiableAt (by simp))
          fun y => (A.toDiffeomorph.isLocalDiffeomorph y).mdifferentiableAt (by simp))
        (fun y => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).mdifferentiableAt (by simp))
        fun y => (hχl y).mdifferentiableAt (by simp),
      fun x => ?_, ⟨fun z => σ (ε * z), ?_, hσc.comp (by fun_prop), fun z => ?_⟩, fun w => ?_⟩
    · rw [comp_apply, toSphereThree_injective.mem_set_image]
      refine (discChart_mem_graph_iff C B (s := false) ⟨i.2, by simp⟩ _).trans ?_
      simp [hA, hε0]
    · cases b
      · simp only [hε, if_false, Bool.false_eq_true] at hb ⊢
        exact fun x y hxy => hb (by linarith)
      · simp only [hε, if_true] at hb ⊢
        exact fun x y hxy => hb (by linarith)
    · refine ⟨(hσz _).1, ?_⟩
      show toSphereThree (discChart _ _ _ (A _)) = _
      rw [show A !₂[0, 0, z] = !₂[0, 0, ε * z] by ext n; fin_cases n <;> simp [hA], (hσz _).2]
    · obtain ⟨a, rfl⟩ := Circle.exp_surjective w
      rw [show Circle.exp a = Circle.exp (2 * π * (a / (2 * π))) by
        rw [mul_div_cancel₀ _ two_pi_pos.ne'], hν]
      refine congrArg (fun p => toSphereThree (discChart l.genus i false p)) ?_
      rw [hA, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ext n
      fin_cases n <;> simp [hε] <;> ring
  set ν := e.comp (legLoop l i)
  split_ifs at hσ ⊢ with hd
  · let ι : C(Circle, Circle) := ⟨fun w => w⁻¹, continuous_inv⟩
    refine ⟨ν.comp ι, key true _ hσ fun t => ?_, by
      rw [loopHomologyClass_inv, neg_one_zsmul, neg_neg]⟩
    show (e (legLoop l i ((Circle.exp (2 * π * t))⁻¹)) : SphereThree) = _
    rw [← Circle.exp_neg, ← mul_neg, hloop]
    simp [mul_neg]
  · exact ⟨ν, key false _ hσ fun t => (hloop t).trans (by simp), (one_zsmul _).symm⟩

/-- The graph meets the closed disc in a hole in the crossing of the circle there only. -/
lemma ring_of_mem_hole {i : Fin l.genus} {p : Space} (hz : p 2 = 0)
    (hd : p 0 ^ 2 + (p 1 - holeAbscissa i) ^ 2 ≤ 1) (hp : p ∈ (graph C B).1.image) :
    ∃ t, p = ring l i t ∧ sin (-(2 * π * t)) = -(1 / 4) ∧ cos (-(2 * π * t)) < 0 := by
  have hdep := Layout.depth_pos
  have hlt := fun b => Layout.lowerTop_mem b
  have hh : |p 1 - holeAbscissa i| ≤ 1 := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (p 0)]) zero_le_one
  obtain ⟨hh1, hh2⟩ := abs_le.1 hh
  have h3 := Layout.three_le_holeAbscissa i
  rcases hp with hp | hp
  · obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases s with j | k
    · have hj := abs_le.1 (ring_one_mem l j t)
      change |ring l j t 1 - holeAbscissa i| ≤ 1 at hh
      change ring l j t 2 = 0 at hz
      change ring l j t 0 ^ 2 + _ ≤ 1 at hd
      obtain rfl : i = j := by
        rcases lt_trichotomy i.1 j.1 with h | h | h
        · linarith [Layout.holeAbscissa_add_three_le h, (abs_le.1 hh).1, (abs_le.1 hh).2, hj.1]
        · exact Fin.ext h
        · linarith [Layout.holeAbscissa_add_three_le h, (abs_le.1 hh).1, (abs_le.1 hh).2, hj.2]
      have hs : sin (-(2 * π * t)) = -(1 / 4) := by
        simp [ring] at hz
        simp
        linarith
      refine ⟨t, rfl, hs, not_le.1 fun hc => ?_⟩
      have hc2 : 15 / 16 ≤ cos (-(2 * π * t)) := by
        nlinarith [sin_sq_add_cos_sq (-(2 * π * t)), cos_le_one (-(2 * π * t))]
      have hm := four_le_centre l
      have hspread : 0 ≤ spread l (cos (-(2 * π * t))) := by
        rw [spread, smoothTransition.one_of_one_le (by linarith)]
        have : 1 / (4 * (l.centre - 1 / 2)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have : 0 ≤ cos (-(2 * π * t)) / (4 * (l.centre - 1 / 2)) :=
          div_nonneg hc (by linarith)
        linarith
      have hX : l.centre - 1 / 2 ≤ ring l i t 0 := by
        simp only [ring, PiLp.toLp_apply, Matrix.cons_val_zero]
        nlinarith
      nlinarith [sq_nonneg (ring l i t 1 - holeAbscissa i)]
    · have hk : (graph C B).1.curve (.inr k) t = arcCore C (arcOf C B k) t := rfl
      rw [hk] at hz hd hh1 hh2 ⊢
      have ht' : ∃ t' ∈ Icc (0 : ℝ) 1, arcCore C (arcOf C B k) t = arcPath l (arcOf C B k) t' :=
        ⟨_, arcCore_mem C _ ht, rfl⟩
      obtain ⟨t', ht', e⟩ := ht'
      rw [e] at hz hd hh1 hh2
      have hspot : ∀ {j : Fin l.genus} {m : Bool} {X h : ℝ},
          arcPath l (arcOf C B k) t' = place l m X h → l.IsSpot j m X h → False := by
        intro j m X h he hX
        rw [he] at hz hd
        rw [place_two] at hz
        cases m
        · have := hX.inDisc.2 i i.2
          simp [place] at hd
          linarith
        · exact hdep.ne' hz
      rcases harc : arcOf C B k with ⟨⟨j, hj⟩, m⟩ | ⟨s, m⟩ | j <;> exfalso
      · obtain ⟨X, h, he, hX⟩ := arcPath_loop hj m ht'
        exact hspot (harc ▸ he) hX
      · obtain ⟨he, hX⟩ := arcPath_rise (l := l) s m ht'
        exact hspot (j := ⟨l.pair, l.pair_lt⟩) (harc ▸ he) hX
      · obtain ⟨X, h, z, he, hX⟩ := arcPath_point j ht'
        rw [harc, he] at hz hh1 hh2
        simp at hz hh1 hh2
        obtain ⟨htop, -⟩ := hX
        linarith [(Layout.pointTop_mem (l := l) j.2).2]
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exfalso
    have hu := fun b => l.upperBottom_mem b
    have hv := fun b => l.upperTop_mem b
    have hgap : holeAbscissa i ≤ holeAbscissa l.pair ∨
        holeAbscissa l.pair + 3 ≤ holeAbscissa i := by
      rcases lt_trichotomy i.1 l.pair with h | h | h
      · left; linarith [Layout.holeAbscissa_add_three_le h]
      · rw [h]; left; rfl
      · exact .inr (Layout.holeAbscissa_add_three_le h)
    change |couponSquare l c q 1 - holeAbscissa i| ≤ 1 at hh
    change couponSquare l c q 2 = 0 at hz
    obtain ⟨hh1, hh2⟩ := abs_le.1 hh
    rcases couponSquare_mem (l := l) c hq with ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩ |
      ⟨-, ⟨a, b⟩, z⟩ | ⟨-, ⟨a, b⟩, z⟩
    · linarith [(hlt false).2]
    · linarith
    · rcases hgap with g | g <;> linarith [(hu false).1, (hv false).2]
    · linarith

lemma exists_ringTime (i : Fin l.genus) : ∃ t₀ : ℝ, ring l i t₀ 2 = 0 ∧
    cos (-(2 * π * t₀)) < 0 ∧
    ring l i t₀ 0 ^ 2 + (ring l i t₀ 1 - holeAbscissa i) ^ 2 ≤ (84 / 100) ^ 2 ∧
    ∀ p : Space, p 2 = 0 → p 0 ^ 2 + (p 1 - holeAbscissa i) ^ 2 ≤ 1 →
      p ∈ (graph C B).1.image → p = ring l i t₀ := by
  refine ⟨(π - arcsin (1 / 4)) / (2 * π), ?_⟩
  set t₀ := (π - arcsin (1 / 4)) / (2 * π) with ht₀
  set θ : ℝ := -(2 * π * t₀) with hθ
  have hθ' : θ = arcsin (1 / 4) - π := by rw [hθ, ht₀]; field_simp; ring
  have hsin : sin θ = -(1 / 4) := by
    rw [hθ', sin_sub_pi, sin_arcsin (by norm_num) (by norm_num)]
  have hcos : cos θ < 0 := by
    rw [hθ', cos_sub_pi, cos_arcsin, neg_lt_zero]
    exact Real.sqrt_pos.2 (by norm_num)
  have hz₀ : ring l i t₀ 2 = 0 := by simp [ring, ← hθ, hsin]
  have hm := four_le_centre l
  have hX1 : ring l i t₀ 0 ≤ 1 / 8 := by
    refine (ring_cases l i t₀ (by rw [hz₀]; norm_num)).resolve_right fun h => ?_
    have hs : spread l (cos θ) ≤ 0 := by
      rw [spread, smoothTransition.zero_of_nonpos (by
        nlinarith [sin_sq_add_cos_sq θ, neg_one_le_cos θ])]
      have : 1 / (4 * (l.centre - 1 / 2)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have : cos θ / (4 * (l.centre - 1 / 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hcos.le (by linarith)
      linarith
    simp only [ring, PiLp.toLp_apply, Matrix.cons_val_zero, ← hθ] at h
    nlinarith
  have hX0 := (ring_zero_mem l i t₀).1
  have hY : |ring l i t₀ 1 - holeAbscissa i| ≤ 821 / 1000 := by
    have := abs_le.1 (ring_one_mem l i t₀)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hq : ring l i t₀ 0 ^ 2 + (ring l i t₀ 1 - holeAbscissa i) ^ 2 ≤ (84 / 100) ^ 2 := by
    nlinarith [sq_abs (ring l i t₀ 1 - holeAbscissa i),
      abs_nonneg (ring l i t₀ 1 - holeAbscissa i)]
  refine ⟨hz₀, hcos, hq, fun p hz hd hp => ?_⟩
  obtain ⟨t, rfl, hs, hc⟩ := ring_of_mem_hole C B hz hd hp
  have hcc : cos (-(2 * π * t)) = cos θ := by
    nlinarith [sin_sq_add_cos_sq (-(2 * π * t)), sin_sq_add_cos_sq θ]
  unfold ring
  rw [hs, hcc, ← hθ, hsin]

/-- Circles shrinking from the unit circle to a small one round a point well inside the disc stay
in the disc and miss the point. -/
lemma shrinkingCircle {a b u S K : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : a ^ 2 + b ^ 2 ≤ (84 / 100) ^ 2) (hsc : S ^ 2 + K ^ 2 = 1) :
    (u * a - (1 - u + u / 10) * S) ^ 2 + (u * b + (1 - u + u / 10) * K) ^ 2 ≤ 1 ∧
      ¬(u * a - (1 - u + u / 10) * S = a ∧ u * b + (1 - u + u / 10) * K = b) := by
  obtain ⟨hu0, hu1⟩ := hu
  set c := 1 - u + u / 10 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  refine ⟨?_, fun ⟨h0, h1⟩ => ?_⟩
  · have hdot : -a * S + b * K ≤ 84 / 100 := (le_abs_self _).trans <|
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (a * K + b * S)]) (by norm_num)
    have e : (u * a - c * S) ^ 2 + (u * b + c * K) ^ 2 =
        u ^ 2 * (a ^ 2 + b ^ 2) + 2 * (u * c) * (-a * S + b * K) + c ^ 2 * (S ^ 2 + K ^ 2) := by
      ring
    rw [e, hsc]
    have h2 : (u * (84 / 100) + c) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (by rw [hc]; linarith)
    linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg u),
      mul_le_mul_of_nonneg_left hdot (by positivity : (0 : ℝ) ≤ 2 * (u * c))]
  · have e0 : c * S = -((1 - u) * a) := by linarith
    have e1 : c * K = (1 - u) * b := by linarith
    have : c ^ 2 = (1 - u) ^ 2 * (a ^ 2 + b ^ 2) := by
      calc c ^ 2 = (c * S) ^ 2 + (c * K) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, hsc, mul_one]
        _ = _ := by rw [e0, e1]; ring
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (1 - u))]

lemma deriv_ring_two (i : Fin l.genus) (t : ℝ) :
    deriv (ring l i) t 2 = -(8 * π) * cos (-(2 * π * t)) := by
  have h1 : HasDerivAt (fun t : ℝ => -(2 * π * t)) (-(2 * π)) t :=
    (((hasDerivAt_id t).const_mul (2 * π)).neg).congr_deriv (by simp)
  have hd : HasDerivAt (fun t : ℝ => ring l i t 2) (-(8 * π) * cos (-(2 * π * t))) t := by
    have h2 := ((h1.sin.const_mul 4).const_add 1).congr_deriv
      (show 4 * (cos (-(2 * π * t)) * -(2 * π)) = -(8 * π) * cos (-(2 * π * t)) by ring)
    simpa [ring] using h2
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_ring l i).differentiable (by simp) t).hasDerivAt).unique hd :)

/-- The circle round a hole is a meridian of the circle of the graph at that hole. -/
theorem exists_meridian_holeLoop (i : Fin l.genus)
    (e : C(↥(range (crossPoint l))ᶜ, ↥(toSphereThree '' (graph C B).1.image)ᶜ))
    (he : ∀ y, (e y : SphereThree) = param l.genus y) :
    ∃ μ : C(Circle, ↥(toSphereThree '' (graph C B).1.image)ᶜ),
      IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
        (fun t => toSphereThree ((graph C B).1.curve (.inl i) t))
        ((graph C B).1.domain (.inl i)) μ ∧
      loopHomologyClass (e.comp (holeLoop l i)) = loopHomologyClass μ := by
  obtain ⟨t₀, hz₀, hcos, hq, honly⟩ := exists_ringTime C B i
  set p₀ := ring l i t₀ with hp₀
  let V : Space := !₂[0, 1 / 10, 0]
  let W : Space := !₂[-1 / 10, 0, 0]
  let H : ℝ × ℝ → Space := fun q => p₀ + (q.1 • V + q.2 • W)
  have hH : ContDiff ℝ ∞ H := by fun_prop
  have hHf : fderiv ℝ H 0 = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight V +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight W :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight V +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight W).hasFDerivAt.const_add p₀).fderiv
  have hHc : ∀ q, H q = !₂[p₀ 0 - q.2 / 10, p₀ 1 + q.1 / 10, 0] := fun q => by
    ext n
    fin_cases n <;> simp [H, V, W, hz₀] <;> ring
  let F : ℝ → ℝ → Space := fun u t => !₂[u * p₀ 0 - (1 - u + u / 10) * sin (2 * π * t),
    holeAbscissa i + (u * (p₀ 1 - holeAbscissa i) + (1 - u + u / 10) * cos (2 * π * t)), 0]
  have hfree : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      toSphereThree (F u t) ∈ (toSphereThree '' (graph C B).1.image)ᶜ := fun u hu t hm => by
    rw [toSphereThree_injective.mem_set_image] at hm
    obtain ⟨h1, h2⟩ := shrinkingCircle hu hq (sin_sq_add_cos_sq (2 * π * t))
    have h := honly _ (by simp [F]) (by simpa [F] using h1) hm
    refine h2 ⟨?_, ?_⟩
    · simpa [F] using congrArg (fun q : Space => q 0) h
    · have e1 := congrArg (fun q : Space => q 1) h
      simp [F] at e1
      linarith
  have hF1 : ∀ t, F 1 t = H (cos (2 * π * t), sin (2 * π * t)) := fun t => by
    rw [hHc]
    ext n
    fin_cases n <;> simp [F] <;> ring
  obtain ⟨γ, hγ⟩ := exists_circleLoop (S := (toSphereThree '' (graph C B).1.image)ᶜ)
    (f := fun t => toSphereThree (H (cos (2 * π * t), sin (2 * π * t))))
    (continuous_toSphereThree.comp (hH.continuous.comp (by fun_prop)))
    (fun t => by simp [mul_add]) fun t => hF1 t ▸ hfree 1 ⟨zero_le_one, le_rfl⟩ t
  have hdet : 0 < LinearMap.det
      ((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).smulRight
          (deriv ((graph C B).1.curve (.inl i)) t₀) +
        ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (1, 0)) +
          (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).smulRight
            (fderiv ℝ H 0 (0, 1)))).toLinearMap := by
    rw [show fderiv ℝ H 0 (1, 0) = V by simp [hHf], show fderiv ℝ H 0 (0, 1) = W by simp [hHf],
      show deriv ((graph C B).1.curve (.inl i)) t₀ = deriv (ring l i) t₀ from rfl,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, V, W, deriv_ring_two]
    rw [cos_neg] at hcos
    nlinarith [mul_neg_of_pos_of_neg Real.pi_pos hcos]
  obtain ⟨μ, hμ, hγμ⟩ := (graph C B).1.exists_meridian_of_disc (graph C B).2
    (e := .inl i) (t₀ := t₀) (mem_univ _) (fun h => by
      obtain ⟨c, q, hq, hc⟩ := mem_iUnion.1 h
      exact ring_notMem_coupon i t₀ c ⟨q, hq, hc⟩)
    hH (show H 0 = ring l i t₀ by simp [H, hp₀]) hdet (fun q hq' hm => by
      have h := honly (H q) (by simp [hHc]) (by
        have : (p₀ 0 - q.2 / 10) ^ 2 + (p₀ 1 - holeAbscissa i + q.1 / 10) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (p₀ 0 + q.2), sq_nonneg (p₀ 1 - holeAbscissa i - q.1),
            sq_nonneg (p₀ 0 - q.2), sq_nonneg (p₀ 1 - holeAbscissa i + q.1)]
        simpa [hHc, add_sub_right_comm] using this) hm
      rw [hHc] at h
      have e0 := congrArg (fun q : Space => q 0) h
      have e1 := congrArg (fun q : Space => q 1) h
      simp at e0 e1
      exact Prod.ext (by simpa using e1) (by simpa using e0))
    (γ := γ) fun w => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective w
      rw [show Circle.exp x = Circle.exp (2 * π * (x / (2 * π))) by
        rw [mul_div_cancel₀ _ two_pi_pos.ne'], hγ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  refine ⟨μ, hμ, Eq.trans ?_ hγμ⟩
  refine loopHomologyClass_eq_of_periodic (H := fun u t => toSphereThree (F u t))
    (continuous_toSphereThree.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun n => by
      fin_cases n <;> simp <;> fun_prop)))
    (fun u t => by simp [F, mul_add]) hfree (fun t => ?_) fun t => ?_
  · show (e (holeLoop l i _) : SphereThree) = _
    rw [he, param, turn_incl_holeLoop_exp]
    congr 1
    ext n
    fin_cases n <;> simp [F]
  · rw [hγ, hF1]

/-- A meridian of a crossing on the surface is, in the complement of the graph, a meridian of the
leg through the point if that is read upwards and the reverse of one if it is read downwards. -/
theorem exists_meridian_point (j : Fin l.points)
    (e : C(↥(range (crossPoint l))ᶜ, ↥(toSphereThree '' (graph C B).1.image)ᶜ))
    (he : ∀ y, (e y : SphereThree) = param l.genus y)
    {ν : C(Circle, ↥(range (crossPoint l))ᶜ)}
    (hν : IsPointMeridian (surface l.genus) (range (crossPoint l)) (crossPoint l j) ν) :
    ∃ μ : C(Circle, ↥(toSphereThree '' (graph C B).1.image)ᶜ),
      IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
        (fun t => toSphereThree ((graph C B).1.curve
          (.inr (Fintype.equivFin (Arc l) (.inr (.inr j)))) t))
        ((graph C B).1.domain (.inr (Fintype.equivFin (Arc l) (.inr (.inr j))))) μ ∧
      loopHomologyClass (e.comp ν) = dirSign C (.inr (.inr j)) • loopHomologyClass μ := by
  obtain ⟨φ, hloc, -, hor, hP, hφ0, hw⟩ := hν
  set x : Arc l := .inr (.inr j) with hx
  -- the time of the crossing
  obtain ⟨t', ht', hplace, a, b, ha, hb, hd⟩ := exists_crossTime (l := l) j
  set d := (arcEnd C x).2 with hddef
  set t₀ : ℝ := bif d then t' else 1 - t' with ht₀
  set k := Fintype.equivFin (Arc l) x
  have hk : arcOf C B k = x := Equiv.symm_apply_apply _ _
  have hcurve : (graph C B).1.curve (.inr k) = arcCore C x :=
    congrArg (arcCore C) hk
  have hval : (graph C B).1.curve (.inr k) t₀ = crossPlace l j := by
    rw [hcurve, ← hplace, ht₀]
    unfold arcCore
    rw [← hddef]
    cases d <;> simp [x]
  set ε : ℝ := if d then 1 else -1 with hε
  set v := deriv ((graph C B).1.curve (.inr k)) t₀
  have hv : ε • v = !₂[0, a, b] := by
    show ε • deriv _ t₀ = _
    rw [hcurve, deriv_arcCore, ← hddef, ht₀, hε]
    cases d <;> simp [x, hd]
  -- the disc in space
  have hφc : ContMDiff (𝓡 2) (𝓡 2) ∞ φ := fun y => (hloc y).contMDiffAt
  let G : EuclideanSpace ℝ (Fin 2) → Space := fun y => turn (incl (φ y))
  have hG : ContDiff ℝ ∞ G := turn.contDiff.comp
    (contMDiff_iff_contDiff.1 (contMDiff_incl.comp hφc))
  let P : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!₂[0, ε] : EuclideanSpace ℝ (Fin 2))
  have hPv : ∀ q, P q = !₂[q.1, ε * q.2] := fun q => by
    ext n
    fin_cases n <;> simp [P, mul_comm]
  have hε2 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hGP : ∀ q, fderiv ℝ (G ∘ P) 0 q = fderiv ℝ G 0 (P q) := fun q => by
    rw [fderiv_comp _ (hG.differentiable (by simp) _) P.differentiableAt, P.fderiv, map_zero]
    rfl
  have hdet : 0 < LinearMap.det
      ((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).smulRight v +
        ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).smulRight (fderiv ℝ (G ∘ P) 0 (1, 0)) +
          (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).smulRight
            (fderiv ℝ (G ∘ P) 0 (0, 1)))).toLinearMap := by
    have he₀ : fderiv ℝ (G ∘ P) 0 (1, 0) = fderiv ℝ G 0 (EuclideanSpace.single 0 1) := by
      rw [hGP, hPv]
      congr 1
      ext n
      fin_cases n <;> simp
    have he₁ : fderiv ℝ (G ∘ P) 0 (0, 1) = ε • fderiv ℝ G 0 (EuclideanSpace.single 1 1) := by
      rw [hGP, hPv, ← map_smul]
      congr 1
      ext n
      fin_cases n <;> simp
    let L : Space →L[ℝ] Space := (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).smulRight (ε • v) +
        ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).smulRight
            (fderiv ℝ G 0 (EuclideanSpace.single 0 1)) +
          (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).smulRight
            (fderiv ℝ G 0 (EuclideanSpace.single 1 1)))
    suffices h : 0 < LinearMap.det L.toLinearMap by
      refine lt_of_lt_of_eq h ?_
      rw [he₀, he₁, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three, Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, L]
      ring
    let J : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] Space :=
      { toFun := fun q => !₂[q.1 0, q.1 1, q.2]
        map_add' := fun q q' => by ext n; fin_cases n <;> simp
        map_smul' := fun c q => by ext n; fin_cases n <;> simp }
    rw [← preservesOrientation_self_iff_det_pos _ (euclideanOrientation 3)]
    have hT : PreservesOrientation
        (differential (𝓡 3) (𝓡 3) toSphereThree (turn (incl (φ 0)))).toLinearMap
        (euclideanOrientation 3) ((ManifoldOrientation.sphere 3).orient (param l.genus (φ 0))) :=
      preservesOrientationAt_toSphereThree (turn (incl (φ 0)))
    refine (Skein.preservesOrientation_plane_line one_pos J fun y t => by simp [J]).of_comp_right
      (hT.of_comp_left ?_)
    have hout := outward l.genus (φ 0)
      (differential (𝓡 3) (𝓡 3) toSphereThree (turn (incl (φ 0))) (ε • v)) (by
        rw [hφ0, turn_incl_crossPoint, differential_level_crossPlace, hv]
        have := Real.sqrt_pos.2 HandlebodyProfile.edge_pos
        simp
        positivity)
    convert ((hor 0).prodMap (preservesOrientation_id realOrientation)).comp hout using 1
    refine LinearMap.ext fun q => ?_
    show differential (𝓡 3) (𝓡 3) toSphereThree (turn (incl (φ 0))) (L (J q)) =
      differential (𝓡 2) (𝓡 3) (param l.genus) (φ 0) (differential (𝓡 2) (𝓡 2) φ 0 q.1) +
        q.2 • differential (𝓡 3) (𝓡 3) toSphereThree (turn (incl (φ 0))) (ε • v)
    have hch : differential (𝓡 2) (𝓡 3) (param l.genus) (φ 0)
        (differential (𝓡 2) (𝓡 2) φ 0 q.1) =
        differential (𝓡 3) (𝓡 3) toSphereThree (turn (incl (φ 0))) (fderiv ℝ G 0 q.1) := by
      have h₁ := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2))
        ((contMDiff_param l.genus).mdifferentiableAt (by simp)) (hφc.mdifferentiableAt (by simp))
      have h₂ := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2))
        (contMDiff_toSphereThree.mdifferentiableAt (x := G 0) (by simp))
        (hG.contMDiff.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h₂
      exact (DFunLike.congr_fun (h₁.symm.trans h₂) q.1 :)
    rw [hch, ← map_smul, ← map_add]
    congr 1
    have hq : q.1 = q.1 0 • EuclideanSpace.single 0 1 + q.1 1 • EuclideanSpace.single 1 1 := by
      ext n
      fin_cases n <;> simp
    conv_rhs => rw [hq, map_add, map_smul, map_smul]
    simp [L, J]
    abel
    rfl
  -- the disc meets the graph in its centre only
  have honly : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 ≤ 1 → G (P q) ∈ (graph C B).1.image → q = 0 := by
    intro q _ hm
    have h : param l.genus (φ (P q)) ∈ param l.genus '' range (crossPoint l) := by
      rw [← image_inter_level C B]
      exact ⟨⟨_, hm, rfl⟩, range_param l.genus ▸ mem_range_self _⟩
    have h0 := (hP _).1 ((injective_param l.genus).mem_set_image.1 h)
    rw [hPv] at h0
    have e0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h0
    have e1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h0
    simp at e0 e1
    refine Prod.ext e0 (e1.resolve_left fun h => ?_)
    simp [h] at hε2
  obtain ⟨ι, hι⟩ : ∃ ι : C(Circle, Circle), (∀ w, ((ι w : Circle) : ℂ).re = (w : ℂ).re ∧
      ((ι w : Circle) : ℂ).im = ε * (w : ℂ).im) ∧
      loopHomologyClass ((e.comp ν).comp ι) = dirSign C x • loopHomologyClass (e.comp ν) := by
    cases hd' : d
    · refine ⟨⟨fun w => w⁻¹, continuous_inv⟩, fun w => ?_, ?_⟩
      · simp [hε, hd']
      · rw [loopHomologyClass_inv, dirSign, ← hddef, hd']
        simp
    · refine ⟨ContinuousMap.id _, fun w => ?_, ?_⟩
      · simp [hε, hd']
      · rw [ContinuousMap.comp_id, dirSign, ← hddef, hd']
        simp
  have htime : t₀ ∈ Icc (0 : ℝ) 1 := by
    cases hd' : d <;> simp [ht₀, hd'] <;> constructor <;> linarith [ht'.1, ht'.2]
  have hoff : (graph C B).1.curve (.inr k) t₀ ∉ (graph C B).1.couponImage := fun h => by
    obtain ⟨c, q, hq, hc⟩ := mem_iUnion.1 h
    refine coupon_level_ne_zero C B c hq ?_
    rw [hc, hval, ← param_crossPoint]
    exact (range_param l.genus ▸ mem_range_self (crossPoint l j) :
      param l.genus (crossPoint l j) ∈ level l.genus ⁻¹' {0})
  have hcentre : G (P 0) = (graph C B).1.curve (.inr k) t₀ := by
    rw [hval, map_zero]
    show turn (incl (φ 0)) = _
    rw [hφ0, turn_incl_crossPoint]
  have hloop : ∀ w : Circle, (((e.comp ν).comp ι) w : SphereThree) =
      toSphereThree (G (P ((w : ℂ).re, (w : ℂ).im))) := fun w => by
    show (e (ν (ι w)) : SphereThree) = _
    refine (he _).trans ((congrArg (param l.genus) (hw (ι w))).trans ?_)
    rw [hPv, (hι.1 w).1, (hι.1 w).2]
    rfl
  obtain ⟨μ, hμ, hνμ⟩ := (graph C B).1.exists_meridian_of_disc (graph C B).2
    (e := .inr k) (t₀ := t₀) htime hoff (hG.comp P.contDiff) hcentre hdet honly hloop
  refine ⟨μ, hμ, ?_⟩
  rw [← hνμ, hι.2, smul_smul]
  cases hd' : d <;> simp [dirSign, x, ← hddef, hd']

end Canon.JohnsonModel

end
