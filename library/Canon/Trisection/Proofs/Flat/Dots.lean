/-
Pushed meridians and curves seen from above are the dotted link with the blackboard framing.
-/
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceLink
import Canon.Trisection.Proofs.Evaluation.PlumbedLink
import Canon.Trisection.Proofs.Flat.DotPush

/-!
# Pushed meridians as circles of dots

Curves seen from above, framed towards the negative side of the surface, and bands about the
meridians of the dotted handles pushed to the positive side make the plumbed link with the circles
of the dots, with its blackboard framing.

## Main results

* `HandleCalculus.Flat.isIsotopicVia_dottedFramedLink`: the isotopy.
-/

open Set Function Filter Real
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A vertical framing is deformed to one whose shadow crosses the shadow of the curve. -/
theorem areFramingsHomotopic_of_vertical {γ v v' : ℝ → E3} (hv : IsFraming γ v)
    (hv' : IsFraming γ v') (h0 : ∀ t, v t 0 = 0 ∧ v t 1 = 0)
    (hc : ∀ t, deriv γ t 0 * v' t 1 - deriv γ t 1 * v' t 0 ≠ 0) :
    AreFramingsHomotopic γ v v' :=
  areFramingsHomotopic_of_segment hv hv' fun s _ t c he => by
    have e0 := congrArg (fun x : E3 => x 0) he
    have e1 := congrArg (fun x : E3 => x 1) he
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h0 t).1, (h0 t).2, mul_zero,
      zero_add] at e0 e1
    have hs : s = 0 := (mul_eq_zero.1 (show s * (deriv γ t 0 * v' t 1 - deriv γ t 1 * v' t 0) = 0 by
      linear_combination deriv γ t 0 * e1 - deriv γ t 1 * e0)).resolve_right (hc t)
    exact hv.ne_smul_deriv t c (by simpa [hs] using he)

variable {n : ℕ} {w : BraidWord (n + 1)}

/-- On what is seen from above a framing down the function is deformed to the blackboard one. -/
theorem areFramingsHomotopic_blackboard {M : Canon.Link} (himm : ∀ j t, deriv (M.shadow j) t ≠ 0)
    (hvis : ∀ j t, IsVisible w (M.curve j t)) (j : Fin M.numComponents) {V : ℝ → E3}
    (hv : IsFraming (M.curve j) V)
    (hV : ∀ t, fderiv ℝ (surfaceFun w) (M.curve j t) (V t) < 0) :
    AreFramingsHomotopic (M.curve j) V (blackboardField (M.curve j)) := by
  set up : ℝ → E3 := fun _ => EuclideanSpace.single 2 1
  have hkill : ∀ t, fderiv ℝ (surfaceFun w) (M.curve j t) (deriv (M.curve j) t) = 0 := fun t =>
    (((contDiff_surfaceFun w).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((M.smooth j).differentiable (by simp) t).hasDerivAt).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => (hvis j s).1))
  have hup : IsFraming (M.curve j) up := ⟨contDiff_const, fun _ => rfl, fun t c e => by
    have := (hvis j t).fderiv_up_neg
    rw [show EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = _ from e, map_smul, hkill,
      smul_zero] at this
    exact lt_irrefl 0 this⟩
  refine (areFramingsHomotopic_of_segment hv hup fun s hs t c e => ?_).trans
    (areFramingsHomotopic_of_vertical hup ((M.blackboard himm).isFraming j)
      (fun t => ⟨by simp [up], by simp [up]⟩) fun t => ?_)
  · have h := congrArg (fderiv ℝ (surfaceFun w) (M.curve j t)) e
    rw [map_add, map_smul, map_smul, map_smul, hkill, smul_zero] at h
    simp only [smul_eq_mul] at h
    have h1 := (hvis j t).fderiv_up_neg
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0] at h
      linarith [hV t]
    · nlinarith [mul_neg_of_pos_of_neg h0 h1,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) (hV t).le]
  · have h := (Link.isShadowImmersed himm j).sq_pos t
    show deriv (M.curve j) t 0 * blackboardField (M.curve j) t 1 -
      deriv (M.curve j) t 1 * blackboardField (M.curve j) t 0 ≠ 0
    simp only [blackboardField]
    simp
    nlinarith

/-- Curves of the surface are apart from the cores pushed off it. -/
theorem isApart_surfaceLink (C : (surfaceFunction w).LevelCollar) {m : ℕ}
    {b : Fin m → SignedBand (surfaceFunction w).ZeroSet}
    (hb : Pairwise (Disjoint on fun i => range (b i).band)) {K : SpatialFramedLink}
    (hK : ∀ i t, surfaceFun w (K.curve i t) = 0) :
    K.IsApart (surfaceLink C.layerCollar b hb) := fun i j s t e => by
  have h := (C.pos_iff ((b j).core t) 1).2 one_pos
  rw [show C.toFun ((b j).core t, 1) = K.curve i s from
    ((LayerCollar.levelCore_apply C.layerCollar (b j) 1 t).symm.trans e.symm)] at h
  exact h.ne' (hK i s)

variable {p q : ℕ} {σ : Fin (p + q) → Fin (codeWord w).length}

/-- **Pushed meridians and curves seen from above, framed down the function, are the dotted link
with its blackboard framing.** -/
theorem isIsotopicVia_dottedFramedLink (hσ : Injective σ) (C : (surfaceFunction w).LevelCollar)
    {b : Fin q → SignedBand (surfaceFunction w).ZeroSet}
    (hb : Pairwise (Disjoint on fun i => range (b i).band)) (g : Fin q → CircleReparam)
    (hcore : ∀ i t, (b i).core t =
      (handledSphere w).meridian (σ (dottedHandle i)) (1 / 2 - (g i).toFun t))
    {M : Canon.Link} (h : IsPlumbed (charts w σ hσ) M)
    (hvis : ∀ j t, IsVisible w (M.curve j t))
    {K : SpatialFramedLink} (e : Fin M.numComponents ≃ Fin K.numComponents)
    (hK : ∀ j t, K.curve (e j) t = M.curve j t)
    (hV : ∀ j t, fderiv ℝ (surfaceFun w) (M.curve j t) (K.framing (e j) t) < 0)
    (hKF : K.IsApart (surfaceLink C.layerCollar b hb))
    (hd : Injective (dottedHandle : Fin q → Fin (p + q))) :
    (K.join (surfaceLink C.layerCollar b hb) hKF).IsIsotopicVia
      (h.dottedFramedLink dottedHandle hd)
      (finSumFinEquiv.symm.trans ((e.symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv)) := by
  choose sgn hsgn hev using fun i : Fin q => exists_push (C := C) (hcore i)
  obtain ⟨ε, hev', hε, hε'⟩ :=
    ((eventually_all.2 hev).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num))).exists
  set c := C.layerCollar
  set k : Fin q → Fin (codeWord w).length := fun i => σ (dottedHandle i)
  have hk : Injective k := hσ.comp hd
  -- the three stages in one family
  set lev : ℝ → ℝ := fun u => (1 - smoothTransition (3 * u)) + smoothTransition (3 * u) * ε
  set seg : ℝ → ℝ := fun u => smoothTransition (3 * u - 1)
  set stage : ℝ → ℝ := fun u => smoothTransition (3 * u - 2)
  set Hd : Fin q → ℝ → ℝ → E3 := fun i u t => (1 - seg u) • c.levelCore (b i) (lev u) t +
    seg u • handlePoint w (k i) (dotLoop ε (stage u) ((g i).toFun t)) with hHd
  set Wd : Fin q → ℝ → ℝ → E3 := fun i u t => (1 - seg u) • c.across (b i) (lev u) t +
    (seg u * sgn i) • fderiv ℝ (handlePoint w (k i)) (dotLoop ε (stage u) ((g i).toFun t))
      (frameDir (stage u)) with hWd
  have hlev : ∀ u, 0 < lev u := fun u => by
    have h1 := smoothTransition.le_one (3 * u)
    rcases (smoothTransition.nonneg (3 * u)).eq_or_lt with h0 | h0
    · simp only [lev, ← h0]; norm_num
    · simp only [lev]; linarith [mul_pos h0 hε]
  have hframe0 : frameDir 0 = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    simp [frameDir, smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
  have hcases : ∀ u, (seg u = 0 ∧ stage u = 0) ∨ (seg u ≠ 0 ∧ lev u = ε ∧ stage u = 0) ∨
      (seg u = 1 ∧ lev u = ε) := fun u => by
    rcases le_or_gt (3 * u - 1) 0 with h1 | h1
    · exact .inl ⟨smoothTransition.zero_of_nonpos h1,
        smoothTransition.zero_of_nonpos (by linarith)⟩
    have hl : lev u = ε := by
      simp only [lev, smoothTransition.one_of_one_le (show 1 ≤ 3 * u by linarith)]; ring
    rcases le_or_gt (3 * u - 2) 0 with h2 | h2
    · exact .inr (.inl ⟨(smoothTransition.pos_of_pos h1).ne', hl,
        smoothTransition.zero_of_nonpos h2⟩)
    · exact .inr (.inr ⟨smoothTransition.one_of_one_le (by linarith), hl⟩)
  have hmid : ∀ i u, lev u = ε → stage u = 0 →
      Hd i u = pushCurve (k i) C (b i) (g i) ε (seg u) ∧
      Wd i u = pushField (k i) C (b i) (g i) (sgn i) ε (seg u) := fun i u h1 h2 => by
    simp only [hHd, hWd, h1, h2, hframe0]
    exact ⟨rfl, rfl⟩
  have hfirst : ∀ i u, seg u = 0 →
      Hd i u = c.levelCore (b i) (lev u) ∧ Wd i u = c.across (b i) (lev u) := fun i u h1 => by
    simp [hHd, hWd, h1]
  have hlast : ∀ i u, seg u = 1 →
      Hd i u = (fun t => handlePoint w (k i) (dotLoop ε (stage u) ((g i).toFun t))) ∧
      Wd i u = fun t => sgn i • fderiv ℝ (handlePoint w (k i))
        (dotLoop ε (stage u) ((g i).toFun t)) (frameDir (stage u)) := fun i u h1 => by
    simp [hHd, hWd, h1]
  have hseg : ∀ u, seg u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hpos : ∀ i u t, seg u = 0 → 0 < surfaceFun w (Hd i u t) := fun i u t h1 => by
    rw [(hfirst i u h1).1, LayerCollar.levelCore_apply]
    exact (C.pos_iff _ _).2 (hlev u)
  have hli : ∀ i u t, LinearIndependent ℝ ![deriv (Hd i u) t, Wd i u t] := fun i u t => by
    rcases hcases u with ⟨h1, -⟩ | ⟨-, h2, h3⟩ | ⟨h1, -⟩
    · rw [(hfirst i u h1).1, (hfirst i u h1).2]
      exact (LinearIndependent.pair_iff' (c.deriv_thickBand_ne_zero (b i) (lev u) t)).2
        fun r hr => (isFraming_across c (b i) (lev u)).ne_smul_deriv t r hr.symm
    · rw [(hmid i u h2 h3).1, (hmid i u h2 h3).2]
      exact ((hev' i _ (hseg u)).1 t).2.2
    · rw [(hlast i u h1).1, (hlast i u h1).2]
      set F := fun s => handlePoint w (k i) (dotLoop ε (stage u) s)
      have hF : HasDerivAt F (deriv F ((g i).toFun t)) ((g i).toFun t) :=
        (((contDiff_handlePoint w (k i)).comp (contDiff_dotLoop (a := fun _ : ℝ => ε)
          (b := fun _ => stage u) contDiff_const contDiff_const contDiff_id)).differentiable
            (by simp) _).hasDerivAt
      have hcomp : deriv (fun s => F ((g i).toFun s)) t =
          deriv (g i).toFun t • deriv F ((g i).toFun t) :=
        (hF.scomp t ((g i).differentiable t).hasDerivAt).deriv
      rw [hcomp]
      refine LinearIndependent.pair_iff.2 fun a a' he => ?_
      rw [smul_smul, smul_smul] at he
      obtain ⟨ha, ha'⟩ := LinearIndependent.pair_iff.1
        (linearIndependent_handlePoint_dotLoop w hε hε'.le (k i) (stage u) ((g i).toFun t)) _ _ he
      refine ⟨(mul_eq_zero.1 ha).resolve_right ((g i).deriv_pos t).ne',
        (mul_eq_zero.1 ha').resolve_right ?_⟩
      rcases hsgn i with h | h <;> rw [h] <;> norm_num
  have hwin : ∀ i u t, seg u ≠ 0 → Hd i u t ∈ handleWindow w (k i) := fun i u t h0 => by
    rcases hcases u with ⟨h1, -⟩ | ⟨-, h2, h3⟩ | ⟨h1, -⟩
    · exact absurd h1 h0
    · rw [(hmid i u h2 h3).1]
      exact ((hev' i _ (hseg u)).1 t).2.1
    · rw [(hlast i u h1).1]
      obtain ⟨hX, hW, hH, -⟩ := dotLoop_bounds hε hε'.le (stage u) ((g i).toFun t)
      exact handlePoint_mem_handleWindow w (k i) ⟨by linarith, by linarith⟩
  have hsep : ∀ i j u s t, M.curve j s ≠ Hd i u t := fun i j u s t he => by
    have hv := hvis j s
    rw [he] at hv
    rcases hcases u with ⟨h1, -⟩ | ⟨-, h2, h3⟩ | ⟨h1, -⟩
    · exact (hpos i u t h1).ne' hv.1
    · rw [(hmid i u h2 h3).1] at hv
      exact ((hev' i _ (hseg u)).1 t).1.ne' hv.1
    · rw [(hlast i u h1).1] at hv
      exact not_isVisible_dotLoop w hε hε'.le (k i) _ _ hv
  have hinj : ∀ i j u s t, Hd i u s = Hd j u t → i = j ∧ ∃ m : ℤ, t = s + m := by
    intro i j u s t he
    obtain rfl : i = j := by
      by_contra hij
      by_cases h0 : seg u = 0
      · rw [(hfirst i u h0).1, (hfirst j u h0).1] at he
        exact c.levelCore_ne (b i) _ (Or.inr ((hb hij).mono (range_subset_iff.2 fun x =>
          mem_range_self (x, (0 : ℝ))) (range_subset_iff.2 fun x =>
            mem_range_self (x, (0 : ℝ))))) s t he
      · exact disjoint_left.1 (disjoint_handleWindow w (k i) (hk.ne hij)) (hwin i u s h0)
          (he ▸ hwin j u t h0)
    refine ⟨rfl, ?_⟩
    rcases hcases u with ⟨h1, -⟩ | ⟨-, h2, h3⟩ | ⟨h1, -⟩
    · rw [(hfirst i u h1).1] at he
      exact c.exists_int_of_levelCore_eq (b i) _ he
    · rw [(hmid i u h2 h3).1] at he
      exact (hev' i _ (hseg u)).2 s t he
    · rw [(hlast i u h1).1] at he
      have hbox : ∀ x, dotLoop ε (stage u) x ∈ {q : ℝ × ℝ × ℝ | |q.1| ≤ 4 ∧ |q.2.1| ≤ 4} :=
        fun x => by
          obtain ⟨hX, hW, -⟩ := dotLoop_bounds hε hε'.le (stage u) x
          exact ⟨by linarith, by linarith⟩
      have e' := congrArg (handleCoords w (k i)) he
      rw [(handleCoords_handlePoint w _ (hbox _)).2,
        (handleCoords_handlePoint w _ (hbox _)).2] at e'
      obtain ⟨m, hm⟩ := dotLoop_eq_imp hε.le e'
      refine ⟨m, (g i).strictMono.injective ?_⟩
      rw [hm, (g i).map_add_int]
  -- all components
  let H : Fin (K.numComponents + q) → ℝ → ℝ → E3 := Fin.append (fun j _ => K.curve j) Hd
  let W : Fin (K.numComponents + q) → ℝ → ℝ → E3 := Fin.append (fun j _ => K.framing j) Wd
  have hp : ∀ i u, Periodic (H i u) 1 := fun x u => by
    induction x using Fin.addCases with
    | left j => simpa [H] using K.periodic j
    | right i =>
      simp only [H, Fin.append_right]
      intro t
      simp only [hHd, (c.periodic_levelCore (b i) (lev u)) t, (g i).map_add_one,
        periodic_dotLoop ε (stage u) ((g i).toFun t)]
  have hder : ∀ i u t, deriv (H i u) t ≠ 0 := fun x u t => by
    induction x using Fin.addCases with
    | left j => simpa [H] using K.deriv_ne_zero j t
    | right i => simpa [H] using (hli i u t).ne_zero 0
  have heq : ∀ u i j s t, H i u s = H j u t → i = j ∧ ∃ m : ℤ, t = s + m := by
    intro u x y s t he
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [H, Fin.append_left, Fin.append_right] at he
    · exact ⟨congrArg _ (K.eq_imp _ _ s t he).1, (K.eq_imp _ _ s t he).2⟩
    · rename_i j i
      refine (hsep i (e.symm j) u s t ?_).elim
      rw [← hK, e.apply_symm_apply, he]
    · rename_i i j
      refine (hsep i (e.symm j) u t s ?_).elim
      rw [← hK, e.apply_symm_apply, he]
    · exact ⟨congrArg _ (hinj _ _ u s t he).1, (hinj _ _ u s t he).2⟩
  have hfr : ∀ i u, IsFraming (H i u) (W i u) := fun x u => by
    induction x using Fin.addCases with
    | left j => simpa [H, W] using K.isFraming j
    | right i =>
      simp only [H, W, Fin.append_right]
      refine ⟨?_, fun t => ?_, fun t r hr => ?_⟩
      · have hac : ContDiff ℝ ∞ fun t => c.across (b i) (lev u) t :=
          (isFraming_across c (b i) (lev u)).smooth
        exact (hac.const_smul (1 - seg u)).add
          (((((contDiff_handlePoint w (k i)).fderiv_right le_rfl).comp
            (contDiff_dotLoop (a := fun _ => ε) (b := fun _ => stage u) contDiff_const
              contDiff_const (g i).smooth)).clm_apply
                (contDiff_const (c := frameDir (stage u)))).const_smul (seg u * sgn i))
      · simp only [hWd, (isFraming_across c (b i) (lev u)).periodic t, (g i).map_add_one,
          periodic_dotLoop ε (stage u) ((g i).toFun t)]
      · obtain ⟨-, h1⟩ := LinearIndependent.pair_iff.1 (hli i u t) (-r) 1 (by
          rw [hr, one_smul, neg_smul, neg_add_cancel])
        exact one_ne_zero h1
  have hsT : ∀ a : ℝ, ContDiff ℝ ∞ fun u : ℝ × ℝ => smoothTransition (3 * u.1 - a) := fun a =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hsl : ContDiff ℝ ∞ fun u : ℝ × ℝ => lev u.1 := by
    have h0 := hsT 0
    simp only [sub_zero] at h0
    exact (contDiff_const.sub h0).add (h0.mul contDiff_const)
  let L : SpatialFramedLink :=
    { numComponents := K.numComponents + q
      curve := fun i => H i 1
      smooth := fun x => by
        induction x using Fin.addCases with
        | left j => simpa [H] using K.smooth j
        | right i =>
          simp only [H, Fin.append_right]
          show ContDiff ℝ ∞ fun t => (1 - seg 1) • c.levelCore (b i) (lev 1) t +
            seg 1 • handlePoint w (k i) (dotLoop ε (stage 1) ((g i).toFun t))
          exact (((c.contDiff_levelCore (b i)).comp
            ((contDiff_const (c := lev 1)).prodMk contDiff_id)).const_smul (1 - seg 1)).add
            (((contDiff_handlePoint w (k i)).comp (contDiff_dotLoop (a := fun _ => ε)
              (b := fun _ => stage 1) contDiff_const contDiff_const (g i).smooth)).const_smul
                (seg 1))
      periodic := fun i => hp i 1
      deriv_ne_zero := fun i => hder i 1
      eq_imp := heq 1
      framing := fun i => W i 1
      isFraming := fun i => hfr i 1 }
  have hzero : seg 0 = 0 ∧ lev 0 = 1 := by
    simp [seg, lev, smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
  have hone : seg 1 = 1 ∧ stage 1 = 1 := by
    constructor <;> exact smoothTransition.one_of_one_le (by norm_num)
  have hfam : (K.join (surfaceLink c b hb) hKF).IsIsotopicVia L (Equiv.refl _) := by
    refine SpatialFramedLink.isIsotopicVia_of_family (F := K.join (surfaceLink c b hb) hKF)
      (G := L) (Equiv.refl _) (H := H) (W := W)
      (Fin.addCases (m := K.numComponents) (n := q) (fun j => ?_) fun i => ?_)
      (Fin.addCases (m := K.numComponents) (n := q) (fun j => ?_) fun i => ?_) hp hder heq hfr
      (Fin.addCases (m := K.numComponents) (n := q) (fun j => ?_) fun i => ?_)
      (Fin.addCases (m := K.numComponents) (n := q) (fun j => ?_) fun i => ?_)
      (fun _ => rfl) fun _ => rfl
    · simp only [H, Fin.append_left]
      show ContDiff ℝ ∞ fun x : ℝ × ℝ => K.curve j x.2
      exact (K.smooth j).comp contDiff_snd
    · simp only [H, Fin.append_right]
      show ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - seg x.1) • c.levelCore (b i) (lev x.1) x.2 +
        seg x.1 • handlePoint w (k i) (dotLoop ε (stage x.1) ((g i).toFun x.2))
      exact ((contDiff_const.sub (hsT 1)).smul ((c.contDiff_levelCore (b i)).comp
        (hsl.prodMk contDiff_snd))).add ((hsT 1).smul ((contDiff_handlePoint w (k i)).comp
          (contDiff_dotLoop contDiff_const (hsT 2) ((g i).smooth.comp contDiff_snd))))
    · simp only [W, Fin.append_left]
      show ContDiff ℝ ∞ fun x : ℝ × ℝ => K.framing j x.2
      exact (K.isFraming j).smooth.comp contDiff_snd
    · simp only [W, Fin.append_right]
      have e : ∀ z t, c.across (b i) z t =
          fderiv ℝ (c.thickBand (b i) 0) ((t, 0), z) ((0, 1), 0) := fun z t => by
        simp only [LayerCollar.across, c.fderiv_thickBand_apply]
        rw [add_zero, zero_add]
      simp only [hWd, e]
      show ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        (1 - seg x.1) • fderiv ℝ (c.thickBand (b i) 0) ((x.2, 0), lev x.1) ((0, 1), 0) +
        (seg x.1 * sgn i) • fderiv ℝ (handlePoint w (k i))
          (dotLoop ε (stage x.1) ((g i).toFun x.2)) (frameDir (stage x.1))
      exact ((contDiff_const.sub (hsT 1)).smul ((((c.contDiff_thickBand (b i) 0).fderiv_right
        le_rfl).comp ((contDiff_snd.prodMk contDiff_const).prodMk hsl)).clm_apply
          contDiff_const)).add (((hsT 1).mul contDiff_const).smul
        ((((contDiff_handlePoint w (k i)).fderiv_right le_rfl).comp (contDiff_dotLoop
          contDiff_const (hsT 2) ((g i).smooth.comp contDiff_snd))).clm_apply
            (contDiff_frameDir (hsT 2))))
    · simp only [H, Fin.append_left]
      exact (Fin.append_left K.curve (surfaceLink c b hb).curve j).symm
    · simp only [H, Fin.append_right]
      rw [(hfirst i 0 hzero.1).1, hzero.2]
      exact (Fin.append_right K.curve (surfaceLink c b hb).curve i).symm
    · simp only [W, Fin.append_left]
      exact (Fin.append_left K.framing (surfaceLink c b hb).framing j).symm
    · simp only [W, Fin.append_right]
      rw [(hfirst i 0 hzero.1).2, hzero.2]
      exact (Fin.append_right K.framing (surfaceLink c b hb).framing i).symm
  suffices hfinal : L.IsIsotopicVia (h.dottedFramedLink dottedHandle hd)
      (finSumFinEquiv.symm.trans ((e.symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv)) from
    hfam.trans hfinal
  set E := finSumFinEquiv.symm.trans ((e.symm.sumCongr (Equiv.refl (Fin q))).trans finSumFinEquiv)
  have hEl : ∀ j, E (Fin.castAdd q j) = Fin.castAdd q (e.symm j) := fun j => by simp [E]
  have hEr : ∀ i, E (Fin.natAdd K.numComponents i) = Fin.natAdd M.numComponents i := fun i => by
    simp [E]
  set G := h.dottedFramedLink dottedHandle hd
  have hcL : ∀ j, G.curve (E (Fin.castAdd q j)) = M.curve (e.symm j) := fun j => by
    rw [hEl]
    exact h.dottedLink_curve_castAdd dottedHandle hd (e.symm j)
  have hcR : ∀ i, G.curve (E (Fin.natAdd K.numComponents i)) =
      (charts w σ hσ).dot 0 (dottedHandle i) := fun i => by
    rw [hEr]
    exact h.dottedLink_curve_natAdd dottedHandle hd i
  set hs : Fin (K.numComponents + q) → CircleReparam := Fin.append (fun _ => .id) g with hhs
  suffices hparts : (∀ x t, H x 1 t = G.curve (E x) ((hs x).toFun t)) ∧
      ∀ x, AreFramingsHomotopic (fun t => G.curve (E x) ((hs x).toFun t)) (W x 1)
        (fun t => blackboardField (G.curve (E x)) ((hs x).toFun t)) by
    refine ⟨.refl, hs, hparts.1, fun x => ?_⟩
    simp only [AmbientIsotopy.refl, fderiv_fun_id, ContinuousLinearMap.id_apply]
    exact hparts.2 x
  refine ⟨fun x t => ?_, fun x => ?_⟩
  · induction x using Fin.addCases with
    | left j =>
      rw [hcL, ← hK]
      simp [H, hhs, CircleReparam.id]
    | right i =>
      rw [hcR]
      simp [H, hhs, (hlast i 1 hone.1).1, hone.2, k, handlePoint_dotLoop_one w (ε := ε) hσ]
  induction x using Fin.addCases with
  | left j =>
    have hc : M.curve (e.symm j) = K.curve j := funext fun t => by
      rw [← hK, e.apply_symm_apply]
    have key := areFramingsHomotopic_blackboard (w := w) h.immersed hvis (e.symm j)
      (V := K.framing j) (hc ▸ K.isFraming j) fun t => by
        have := hV (e.symm j) t
        rwa [e.apply_symm_apply] at this
    rw [hcL]
    simpa [W, hhs, CircleReparam.id, hc] using key
  | right i =>
    set δ := (charts w σ hσ).dot 0 (dottedHandle i) with hδ
    set γ := fun t => δ ((g i).toFun t) with hγ
    have hcurve : Hd i 1 = γ := by
      rw [(hlast i 1 hone.1).1, hone.2]
      exact funext fun t => handlePoint_dotLoop_one w hσ (dottedHandle i) _
    have hfield : Wd i 1 =
        fun _ => (sgn i * handleScale) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      rw [(hlast i 1 hone.1).2, hone.2]
      refine funext fun t => ?_
      rw [show frameDir 1 = (0, 0, 1) by
        simp [frameDir, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)],
        fderiv_handlePoint_up, smul_smul, mul_one]
    have hfrγ : IsFraming γ (Wd i 1) := by
      have := hfr (Fin.natAdd K.numComponents i) 1
      simpa [H, W, hcurve] using this
    have himm : ∀ t, deriv (fun s => (δ s 0, δ s 1)) t ≠ 0 := fun t => by
      have := h.immersed_dottedLink dottedHandle hd (Fin.natAdd M.numComponents i) t
      unfold Link.shadow at this
      rw [h.dottedLink_curve_natAdd] at this
      exact this
    have hbb : IsFraming δ (blackboardField δ) := by
      have := (h.dottedFramedLink dottedHandle hd).isFraming (Fin.natAdd M.numComponents i)
      simpa [IsPlumbed.dottedFramedLink, Link.blackboard, h.dottedLink_curve_natAdd] using this
    have hsm : ContDiff ℝ ∞ δ := by
      have := (h.dottedLink dottedHandle hd).smooth (Fin.natAdd M.numComponents i)
      simpa [h.dottedLink_curve_natAdd, hδ] using this
    have hbbg : IsFraming γ (fun t => blackboardField δ ((g i).toFun t)) :=
      hbb.comp (g i).smooth (fun t => ⟨1, by simp [(g i).map_add_one]⟩) hsm
    have hd' : ∀ t, deriv γ t = deriv (g i).toFun t • deriv δ ((g i).toFun t) := fun t =>
      ((hsm.differentiable (by simp) _).hasDerivAt.scomp t
        ((g i).differentiable t).hasDerivAt).deriv
    have key := areFramingsHomotopic_of_vertical hfrγ hbbg
      (fun t => by rw [hfield]; simp) fun t => by
        have hl : ∀ l : Fin 3, HasDerivAt (fun s => δ s l) (deriv δ ((g i).toFun t) l)
            ((g i).toFun t) := fun l => (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt
          _ (hsm.differentiable (by simp) _).hasDerivAt
        have h2 := himm ((g i).toFun t)
        rw [((hl 0).prodMk (hl 1)).deriv] at h2
        rw [hd']
        simp only [PiLp.smul_apply, smul_eq_mul, blackboardField]
        simp
        intro h0
        have h3 : deriv δ ((g i).toFun t) 0 ^ 2 + deriv δ ((g i).toFun t) 1 ^ 2 = 0 := by
          refine (mul_eq_zero.1 (?_ : deriv (g i).toFun t * _ = 0)).resolve_left
            ((g i).deriv_pos t).ne'
          linear_combination h0
        have e0 : deriv δ ((g i).toFun t) 0 = 0 := by nlinarith
        have e1 : deriv δ ((g i).toFun t) 1 = 0 := by nlinarith
        exact h2 (by rw [e0, e1]; rfl)
    rw [hcR]
    simpa [W, hhs, hγ, hδ] using key

end HandleCalculus.Flat

end
