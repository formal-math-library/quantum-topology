/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Braid.LawrenceCover
import Canon.BraidRep.Homological.PlatDisc.Sanity
import Canon.Lemmas.Braid.Homological.Conf.TwistLiftValue

/-!
# Tests for Lawrence's covering spaces

* The two coordinates are logarithms of the products of differences (`exp_log_zero`,
  `exp_log_one`), the projection is a covering map (`isCoveringMap_proj`), and the group `ℤ²` acts
  simply transitively on its fibres (`existsUnique_deck`).
* For two points this is the covering space of the Lawrence–Krammer representation
  (`exists_homeo_lkCover`), and for `2 n` real punctures and `n` points it is Bigelow's, with the
  same lifts (`cover_marked`, `lift_marked`).
* The lifts form an action (`lift_mul`) and do not depend on the point that they fix
  (`lift_eq_lift`).
* Above the middle of two neighbouring punctures the half twist is one turn of the first logarithm
  (`lift_halfTwist_middle`); above two points that it exchanges, it is two turns of the first and
  one of the second (`lift_halfTwist_exchange`).
-/

namespace Published3.LawrenceCoverSanity

open Set Metric Function Braid UnorderedConfigurationSpace
open Braid.PlatDiscSanity (below pairHomeo funs_pairHomeo)

open LawrenceCover

variable {P : Finset (ball (0 : ℂ) 1)} {k : ℕ}

/-- The first logarithm is one of the product of the differences with the punctures. -/
theorem exp_log_zero (x : LawrenceCover P k) (w : Config.Tuples P k)
    (hw : LogCover.proj x = mk w) :
    Complex.exp (LogCover.log x 0) = ∏ i, ∏ p ∈ P, (Config.point w i - (p : ℂ)) := by
  rw [LogCover.exp_log, hw]
  rfl

/-- The second logarithm is one of the product of the squared differences of the points. -/
theorem exp_log_one (x : LawrenceCover P k) (w : Config.Tuples P k)
    (hw : LogCover.proj x = mk w) :
    Complex.exp (LogCover.log x 1) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (Config.point w i - Config.point w j) ^ 2 := by
  rw [LogCover.exp_log, hw]
  rfl

/-- The projection to the space of tuples is a covering map onto it. -/
theorem isCoveringMap_proj :
    IsCoveringMap (LogCover.proj : LawrenceCover P k → Config.Space P k) ∧
      Surjective (LogCover.proj : LawrenceCover P k → Config.Space P k) :=
  ⟨LogCover.isCoveringMap_proj Config.continuous_funs Config.funs_ne_zero,
    LogCover.proj_surjective Config.funs_ne_zero⟩

/-- Two points above the same tuple differ by exactly one covering transformation. -/
theorem existsUnique_deck {x y : LawrenceCover P k} (h : LogCover.proj x = LogCover.proj y) :
    ∃! a : Fin 2 → ℤ, LogCover.deck a x = y := by
  obtain ⟨a, ha⟩ := LogCover.exists_deck_eq h
  refine ⟨a, ha, fun b hb => ?_⟩
  have h0 : LogCover.deck (b - a) (LogCover.deck a x) = LogCover.deck a x := by
    rw [← LogCover.deck_add, sub_add_cancel, hb, ha]
  exact sub_eq_zero.1 (LogCover.eq_zero_of_deck_eq h0)

/-- **Two points.**  The covering space is that of the Lawrence–Krammer representation, with the
same covering transformations. -/
theorem exists_homeo_lkCover (P : Finset (ball (0 : ℂ) 1)) :
    ∃ e : LKCover P ≃ₜ LawrenceCover P 2,
      (∀ x, LogCover.proj (e x) = pairHomeo P (LKCover.proj P x)) ∧
        ∀ (a b : ℤ) x, e (LKCover.deck P (Multiplicative.ofAdd (a, b)) x) =
          LogCover.deck ![a, b] (e x) := by
  refine ⟨{ toFun := fun x => ⟨(pairHomeo P x.1.1, ![x.1.2.1, x.1.2.2]), fun i => ?_⟩
            invFun := fun y => ⟨((pairHomeo P).symm (LogCover.proj y), LogCover.log y 0,
                LogCover.log y 1), ?_, ?_⟩
            left_inv := fun x => ?_
            right_inv := fun y => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => rfl, fun a b x => ?_⟩
  · fin_cases i
    · exact x.2.1.trans (funs_pairHomeo P _).1.symm
    · exact x.2.2.trans (funs_pairHomeo P _).2.symm
  · rw [← (funs_pairHomeo P _).1, Homeomorph.apply_symm_apply]; exact LogCover.exp_log y 0
  · rw [← (funs_pairHomeo P _).2, Homeomorph.apply_symm_apply]; exact LogCover.exp_log y 1
  · exact Subtype.ext (Prod.ext ((pairHomeo P).symm_apply_apply _) rfl)
  · exact LogCover.ext ((pairHomeo P).apply_symm_apply _) fun i => by fin_cases i <;> rfl
  · refine LogCover.continuous_of_components ((pairHomeo P).continuous.comp (continuous_fst.comp
        continuous_subtype_val)) fun i => ?_
    fin_cases i
    · exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  · exact Continuous.subtype_mk (((pairHomeo P).symm.continuous.comp
        LogCover.continuous_proj).prodMk ((LogCover.continuous_log 0).prodMk
            (LogCover.continuous_log 1))) _
  · exact LogCover.ext rfl fun i => by fin_cases i <;> rfl

/-- **Bigelow's case.**  For `2 n` punctures on the real axis and `n` points this is the covering
space in Bigelow's definition of the Jones polynomial. -/
theorem cover_marked {n : ℕ} (D : PlatDisc n) : LawrenceCover D.marked n = D.Cover :=
  rfl

/-- In that case the lifts are those of Bigelow's definition. -/
theorem lift_marked {n : ℕ} (D : PlatDisc n) (c : D.BaseLift) (h : discHomeoGroup D.marked)
    (x : D.Cover) :
    lift (P := D.marked) (k := n) ⟨c.1, D.baseTuple, D.norm_bdry, c.2⟩ h x = D.lift c h x :=
  (congrFun (IsLift.eq (c := ⟨c.1, D.baseTuple, D.norm_bdry, c.2⟩) (D.isLift_liftFun c h)) x).symm

/-! ### The lifts -/

/-- There are tuples of boundary points, so there are points that fix the lifts. -/
theorem nonempty_basePoint : Nonempty (BasePoint P k) := by
  have hb : ∀ i : Fin k, ‖below (standardCoord k i)‖ = 1 := (PlatDiscSanity.standard k).norm_bdry
  let w : Config.Tuples P k :=
    ⟨fun i => ⟨⟨below (standardCoord k i), mem_closedBall_zero_iff.2 (hb i).le⟩, fun h => by
        obtain ⟨p, -, hp⟩ := h
        have := mem_ball_zero_iff.1 p.2
        rw [show (p : ℂ) = below (standardCoord k i) from hp, hb i] at this
        exact lt_irrefl _ this⟩,
      fun i j h => (PlatDisc.strictMono_standardCoord k).injective
        (congrArg (fun z : UnmarkedPoint P => (z.1 : ℂ).re) h)⟩
  obtain ⟨x, hx⟩ := LogCover.proj_surjective (g := Config.funs (P := P) (n := k))
    Config.funs_ne_zero (mk w)
  exact ⟨⟨x, w, hb, hx⟩⟩

variable (c : BasePoint P k)

/-- The lift lies above the action on tuples, commutes with the covering transformations and fixes
the chosen point. -/
theorem lift_spec (h : discHomeoGroup P) :
    (∀ x, LogCover.proj (lift c h x) = Config.mapFun h (LogCover.proj x)) ∧
      (∀ a x, lift c h (LogCover.deck a x) = LogCover.deck a (lift c h x)) ∧
        lift c h c.1 = c.1 :=
  (isLift_liftFun c h).2

/-- These properties determine the lift. -/
theorem eq_lift (h : discHomeoGroup P) (F : C(LawrenceCover P k, LawrenceCover P k))
    (h1 : ∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x))
    (h2 : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)) (h3 : F c.1 = c.1)
    (x : LawrenceCover P k) : F x = lift c h x :=
  congrFun (IsLift.eq ⟨F.continuous, h1, h2, h3⟩) x

/-- Along an isotopy that fixes the boundary circle and ends at a homeomorphism permuting the
punctures, the differences of a boundary point and the moving punctures make no turn in total. -/
theorem sum_logChange_boundary (h : discHomeoGroup P)
    {A : C(unitInterval × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (h0 : ∀ z, A (0, z) = z) (h1 : ∀ z, A (1, z) = h.1 z)
    (hinj : ∀ s, Injective fun z => A (s, z))
    (hfix : ∀ s (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → A (s, z) = z)
    (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    ∑ p ∈ P, Complex.logChange (fun s => (A (s, z) : ℂ) -
      Config.markedImage (fun z => (A (s, z) : ℂ)) p) = 0 := by
  have hz0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  let m : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun p => ⟨(p : ℂ), ball_subset_closedBall p.2⟩
  have hlt : ∀ s p, ‖(A (s, m p) : ℂ)‖ < 1 :=
    fun s p => (mem_closedBall_zero_iff.1 (A _).2).lt_of_ne fun e => by
      have hp := mem_ball_zero_iff.1 p.2
      have h2 : A (s, m p) = m p := hinj s (hfix s _ e)
      rw [h2] at e
      exact hp.ne e
  have hslit : ∀ s p, 1 - (A (s, m p) : ℂ) / z ∈ Complex.slitPlane := fun s p => by
    rw [sub_eq_add_neg]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_div, hz, div_one]
    exact hlt s p
  have key : ∀ p ∈ P, Complex.logChange (fun s => (A (s, z) : ℂ) -
      Config.markedImage (fun z => (A (s, z) : ℂ)) p) =
      Complex.log (1 - (h.1 (m p) : ℂ) / z) - Complex.log (1 - (p : ℂ) / z) := fun p _ => by
    have hc : Continuous fun s : unitInterval => 1 - (A (s, m p) : ℂ) / z := by fun_prop
    have e : (fun s => (A (s, z) : ℂ) - Config.markedImage (fun z => (A (s, z) : ℂ)) p) =
        fun s => (z : ℂ) * (1 - (A (s, m p) : ℂ) / z) := by
      funext s
      rw [hfix s z hz, mul_sub, mul_one, mul_div_cancel₀ _ hz0]
      rfl
    rw [e, Complex.logChange_const_mul hz0 hc fun s => Complex.slitPlane_ne_zero (hslit s p),
      Complex.logChange_of_mem_slitPlane hc fun s => hslit s p, h0, h1]
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib,
    Config.sum_image_marked h fun w => Complex.log (1 - w / z), sub_self]

/-- **The base point does not matter.**  The lift fixes every point above a tuple of boundary
points. -/
theorem lift_boundary (h : discHomeoGroup P) (c' : BasePoint P k) : lift c h c'.1 = c'.1 := by
  obtain ⟨A, hA0, hA1, hAhomeo, hAfix⟩ :=
    Homeomorph.exists_isotopy_of_forall_norm_eq_one h.1 h.2.1
  have hJc : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => (A (q.1, q.2) : ℂ) :=
    continuous_subtype_val.comp A.continuous
  have hinj : ∀ s, Injective fun z => (A (s, z) : ℂ) := fun s =>
    Subtype.val_injective.comp (hAhomeo s).injective
  have hb : ∀ x : BasePoint P k, Complex.logChange (fun s => Config.movedProd
      (fun z => (A (s, z) : ℂ)) (LogCover.proj x.1)) = 0 ∧
      Complex.logChange (fun s => Config.movedSep
        (fun z => (A (s, z) : ℂ)) (LogCover.proj x.1)) = 0 := by
    rintro ⟨x, w, hw, hx⟩
    rw [hx]
    refine ⟨?_, Config.logChange_movedSep_of_boundary
      (fun s z hz => congrArg Subtype.val (hAfix s z hz)) w hw⟩
    rw [Config.logChange_movedProd (J := fun s z => (A (s, z) : ℂ)) hJc hinj]
    exact Finset.sum_eq_zero fun i _ => sum_logChange_boundary h hA0 hA1
      (fun s => (hAhomeo s).injective) hAfix (w.1 i).1 (hw i)
  have hl := isLift_liftFun c h
  obtain ⟨e0, e1⟩ := Config.log_lift_of_family (J := fun s z => (A (s, z) : ℂ)) hJc hinj
    (fun z => congrArg Subtype.val (hA0 z)) (fun z => congrArg Subtype.val (hA1 z))
    hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 c'.1
  rw [(hb c').1, (hb c).1, sub_zero, add_zero] at e0
  rw [(hb c').2, (hb c).2, sub_zero, add_zero] at e1
  obtain ⟨w, hw, hx⟩ := c'.2
  refine LogCover.ext ((hl.2.1 _).trans ?_) fun i => ?_
  · rw [hx]
    exact Config.mapFun_of_norm_eq_one h w hw
  · fin_cases i
    exacts [e0, e1]

/-- The lifts do not depend on the point that they fix. -/
theorem lift_eq_lift (h : discHomeoGroup P) (c' : BasePoint P k) : lift c h = lift c' h :=
  Homeomorph.ext fun x => congrFun (IsLift.eq (c := c') ⟨(lift c h).continuous, (lift_spec c h).1,
    (lift_spec c h).2.1, lift_boundary c h c'⟩) x

/-- Lifting is a homomorphism of groups, so the group of homeomorphisms acts on the covering space
from the left. -/
theorem lift_mul (h g : discHomeoGroup P) (x : LawrenceCover P k) :
    lift c (h * g) x = lift c h (lift c g x) :=
  liftFun_mul c h g x

/-- **The half twist.**  A point above the middle between the punctures number `i` and `i + 1` is
moved by the lift of their half twist by one turn of the first logarithm. -/
theorem lift_halfTwist_middle {m : ℕ} (i : Fin (m - 1)) (c : BasePoint (standardPunctures m) 1)
    (x : LawrenceCover (standardPunctures m) 1) (w : Config.Tuples (standardPunctures m) 1)
    (hx : LogCover.proj x = mk w) (hw : Config.point w 0 = (standardMid m i : ℂ)) :
    lift c (halfTwist m i) x = LogCover.deck ![1, 0] x := by
  obtain ⟨w₀, hw₀, hc⟩ := c.2
  have hl := isLift_liftFun c (halfTwist m i)
  refine Config.twistLift_eq_deck_of_middle i hl.1 hl.2.1 hl.2.2.1 hw₀ hc hl.2.2.2 hx ?_
  rw [twistCoord, show ((w.1 0).1 : ℂ) = (standardMid m i : ℂ) from hw, sub_self, zero_mul]

/-- **An exchange.**  Two points opposite to each other about the middle between the punctures
number `i` and `i + 1`, closer to it than the punctures, are exchanged by the half twist: each of
them makes a full turn in total about the two punctures, and they turn half around each other. -/
theorem lift_halfTwist_exchange {m : ℕ} (i : Fin (m - 1)) (c : BasePoint (standardPunctures m) 2)
    (x : LawrenceCover (standardPunctures m) 2) (w : Config.Tuples (standardPunctures m) 2)
    (hx : LogCover.proj x = mk w)
    (hw : Config.point w 0 + Config.point w 1 = 2 * (standardMid m i : ℂ))
    (hr : ‖Config.point w 0 - (standardMid m i : ℂ)‖ < 1 / ((m : ℝ) + 1)) :
    lift c (halfTwist m i) x = LogCover.deck ![2, 1] x := by
  obtain ⟨w₀, hw₀, hc⟩ := c.2
  have hl := isLift_liftFun c (halfTwist m i)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm' : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast hm.ne'
  let z : Fin 2 → closedBall (0 : ℂ) 1 := fun j => (w.1 j).1
  let u : ℂ := twistCoord m i (z 0)
  have hu0 : ‖u‖ < 1 := by
    show ‖(Config.point w 0 - (standardMid m i : ℂ)) * ((m : ℂ) + 1)‖ < 1
    rw [norm_mul, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    rwa [lt_div_iff₀ hm] at hr
  have hu1 : twistCoord m i (z 1) = -u := by
    show (Config.point w 1 - (standardMid m i : ℂ)) * ((m : ℂ) + 1) =
      -((Config.point w 0 - (standardMid m i : ℂ)) * ((m : ℂ) + 1))
    linear_combination ((m : ℂ) + 1) * hw
  have hturn : ∀ s, Config.turn s u = u * Complex.exp (((s : ℝ) * Real.pi : ℝ) * Complex.I) ∧
      Config.turn s (-u) = -u * Complex.exp (((s : ℝ) * Real.pi : ℝ) * Complex.I) := fun s =>
    ⟨Config.turn_of_norm_le_one s hu0.le,
      Config.turn_of_norm_le_one s (by rw [norm_neg]; exact hu0.le)⟩
  have h01 : (halfTwist m i).1 (z 0) = z 1 := Subtype.ext (twistCoord_injective m i (by
    rw [← Config.twistPath_one i, Config.twistCoord_twistPath, (hturn 1).1, hu1]
    simp))
  have h10 : (halfTwist m i).1 (z 1) = z 0 := Subtype.ext (twistCoord_injective m i (by
    rw [← Config.twistPath_one i, Config.twistCoord_twistPath, hu1, (hturn 1).2]
    simp [u]))
  obtain ⟨e0, e1⟩ := Config.log_lift_of_family (Config.continuous_twistPath i)
    (Config.twistPath_injective i) (Config.twistPath_zero i) (Config.twistPath_one i)
    hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 x
  have hbase : Complex.logChange
      (fun s => Config.movedProd (Config.twistPath m i s) (LogCover.proj c.1)) = 0 := by
    rw [hc, Config.logChange_movedProd (Config.continuous_twistPath i)
      (Config.twistPath_injective i)]
    exact Finset.sum_eq_zero fun j _ => Config.logChange_twistPath_prod_of_norm_eq_one i _ (hw₀ j)
  have hbase' : Complex.logChange
      (fun s => Config.movedSep (Config.twistPath m i s) (LogCover.proj c.1)) = 0 := by
    rw [hc]
    exact Config.logChange_movedSep_of_boundary (Config.twistPath_of_norm_eq_one i) w₀ hw₀
  have hsep : Complex.logChange
      (fun s => Config.twistPath m i s (z 0) - Config.twistPath m i s (z 1)) =
        Real.pi * Complex.I := by
    have hne : u ≠ 0 := fun h0 => by
      have h2 : z 0 = z 1 := Subtype.ext (twistCoord_injective m i (by
        rw [hu1, h0, neg_zero]
        exact h0))
      exact absurd (w.2 (Subtype.ext h2)) (by decide)
    have hA : 2 * u / ((m : ℂ) + 1) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hne) hm'
    have hE : Continuous fun s : unitInterval =>
        Complex.exp (((s : ℝ) * Real.pi : ℝ) * Complex.I) := by fun_prop
    have e : (fun s => Config.twistPath m i s (z 0) - Config.twistPath m i s (z 1)) =
        fun s : unitInterval =>
        2 * u / ((m : ℂ) + 1) * Complex.exp (((s : ℝ) * Real.pi : ℝ) * Complex.I) := by
      funext s
      have e' := Config.twistCoord_twistPath m i s (z 0)
      have e'' := Config.twistCoord_twistPath m i s (z 1)
      rw [hu1, (hturn s).2, twistCoord] at e''
      rw [(hturn s).1, twistCoord] at e'
      field_simp
      linear_combination e' - e''
    rw [e, Complex.logChange_const_mul hA hE fun s => Complex.exp_ne_zero _,
      Complex.logChange_exp (f := fun s : unitInterval => ((s : ℝ) * Real.pi : ℝ) * Complex.I)
        (by fun_prop)]
    simp
  have hz1 : ‖twistCoord m i (z 1)‖ < 1 := by rw [hu1, norm_neg]; exact hu0
  rw [hbase, sub_zero, hx, Config.logChange_movedProd (Config.continuous_twistPath i)
    (Config.twistPath_injective i), Fin.sum_univ_two,
    Config.logChange_twistPath_prod_of_norm_lt_one i _ hu0,
    Config.logChange_twistPath_prod_of_norm_lt_one i _ hz1, h01, h10] at e0
  rw [hbase', sub_zero, hx, Config.logChange_movedSep (Config.continuous_twistPath i)
    (Config.twistPath_injective i), Fin.sum_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide, Finset.sum_singleton, Finset.sum_empty, add_zero,
    hsep] at e1
  refine LogCover.ext ?_ fun j => ?_
  · rw [LogCover.proj_deck, (lift_spec c _).1, hx]
    refine mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, funext fun j => Subtype.ext ?_⟩
    fin_cases j
    · exact h10.symm
    · exact h01.symm
  · rw [LogCover.log_deck]
    fin_cases j
    · refine e0.trans ?_
      simp
      ring
    · refine e1.trans ?_
      simp
      ring

end Published3.LawrenceCoverSanity
