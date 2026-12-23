/-
Tubes around the strands of a fundamental shadow link.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.TubeCoordinates

/-!
# Tubes around the link

The discs across the middle third of an edge make a solid cylinder, and the cylinders of following
strands fit after a rotation by no or half a turn, so those along a component make a solid torus.

## Main definitions

* `FundamentalShadowLink.tubePoint`, `FundamentalShadowLink.tubeSet`.

## Main results

* `FundamentalShadowLink.exists_tubeMap`: the solid torus along a component.
-/

noncomputable section

open Set Topology Equiv Metric
open scoped unitInterval

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The point of the blocks at the place `s` along a strand and `z` across it. -/
def tubeRep (d : Dart g) (s : I) (z : TubeDisc) : Fin g × Block × Bool :=
  (d.1, permBlock d.2.1 (tubeBlock s z), decide (z.1.im < 0))

/-- Its image in the space of the link. -/
def tubePoint (d : Dart g) (s : I) (z : TubeDisc) : D.Space :=
  Quot.mk D.Glued (tubeRep d s z)

theorem permBlock_mul (a b : Perm (Fin 4)) (q : Block) :
    permBlock (a * b) q = permBlock a (permBlock b q) :=
  rfl

/-- On the real axis the layers agree. -/
theorem exists_eq_zero_of_im_eq_zero (π : Perm (Fin 4)) (s : I) {z : TubeDisc}
    (hz : z.1.im = 0) : ∃ i, (permBlock π (tubeBlock s z)).1 i = 0 := by
  rcases (discA_mul_discC_eq_zero_iff z).2 hz with e | e
  · exact ⟨π 2, by rw [permBlock_apply]; exact (tubeBlock_eq_zero_iff s z).1.2 e⟩
  · exact ⟨π 3, by rw [permBlock_apply]; exact (tubeBlock_eq_zero_iff s z).2.2 e⟩

theorem continuous_tubePoint (d : Dart g) :
    Continuous fun x : I × TubeDisc => D.tubePoint d x.1 x.2 := by
  have hb : ∀ b : Bool, Continuous fun x : I × TubeDisc =>
      Quot.mk D.Glued (d.1, permBlock d.2.1 (tubeBlock x.1 x.2), b) := fun b =>
    continuous_quot_mk.comp (continuous_const.prodMk (Continuous.prodMk
      (Continuous.subtype_mk (continuous_pi fun n => (continuous_apply (d.2.1.symm n)).comp
        (continuous_subtype_val.comp continuous_tubeBlock)) _) continuous_const))
  have hc := continuous_if_le (f' := fun x : I × TubeDisc =>
      Quot.mk D.Glued (d.1, permBlock d.2.1 (tubeBlock x.1 x.2), false))
    (g' := fun x => Quot.mk D.Glued (d.1, permBlock d.2.1 (tubeBlock x.1 x.2), true))
    (continuous_const (y := (0 : ℝ)))
    (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))
    (hb false).continuousOn (hb true).continuousOn fun x hx =>
      D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, Or.inr (exists_eq_zero_of_im_eq_zero _ x.1 hx.symm)⟩)
  refine hc.congr fun x => ?_
  show _ = Quot.mk D.Glued (tubeRep d x.1 x.2)
  by_cases h : 0 ≤ x.2.1.im
  · simp [tubeRep, h, not_lt.2 h]
  · simp [tubeRep, h, not_le.1 h]

/-- Running backwards along a strand. -/
theorem tubeRep_back (d : Dart g) (s : I) (z : TubeDisc) :
    tubeRep d.back (σ s) (reflectDisc z) = tubeRep d s z := by
  refine Prod.ext rfl (Prod.ext ?_ (by simp [tubeRep, reflectDisc]))
  show permBlock (d.2.1 * (swap 0 1 * swap 2 3)) _ = permBlock d.2.1 _
  rw [tubeBlock_symm, tubeBlock_reflectDisc, ← permBlock_mul, ← permBlock_mul,
    show d.2.1 * (swap 0 1 * swap 2 3) * swap 0 1 * swap 2 3 = d.2.1 from by
      rw [mul_assoc, mul_assoc, show (swap 0 1 * swap 2 3 : Perm (Fin 4)) * (swap 0 1 * swap 2 3) = 1
        by decide, mul_one]]

/-- The point across the end of a strand is the start of the next, turned by half a turn after
an even gluing. -/
theorem sameBlockPoint_next (d : Dart g) (z : TubeDisc) :
    SameBlockPoint (D.acrossTriangle (tubeRep d 1 z) (d.2.1 1))
      (tubeRep (D.nextDart d) 0
        (if Perm.sign (D.gluing (d.1, d.2.1 1)) = 1 then negDisc z else z)) := by
  have h1 : tubeBlock 1 z = permBlock (swap 0 1) (tubeBlock 0 z) := by
    rw [← tubeBlock_symm, unitInterval.symm_zero]
  refine ⟨rfl, ?_, ?_⟩
  · show permBlock (D.gluing (d.1, d.2.1 1)) (permBlock d.2.1 (tubeBlock 1 z)) =
      permBlock (D.nextDart d).2.1 _
    rw [h1, ← permBlock_mul, ← permBlock_mul]
    simp only [nextDart]
    split_ifs
    · rw [tubeBlock_negDisc, ← permBlock_mul]
      simp [mul_assoc]
    · rw [mul_one, mul_assoc]
  · by_cases hz : z.1.im = 0
    · obtain ⟨i, hi⟩ := exists_eq_zero_of_im_eq_zero d.2.1 1 hz
      refine Or.inr ⟨D.gluing (d.1, d.2.1 1) i, ?_⟩
      exact (permBlock_apply _ _ i).trans hi
    · left
      show D.flipLayer (d.1, d.2.1 1) (decide (z.1.im < 0)) = decide _
      unfold flipLayer
      split_ifs
      · rcases lt_or_gt_of_ne hz with h | h <;> simp [negDisc, h, not_lt.2 h.le]
      · rfl

/-- The two cylinders at a seam agree. -/
theorem tubePoint_one (d : Dart g) (z : TubeDisc) : D.tubePoint d 1 z =
    D.tubePoint (D.nextDart d) 0
      (if Perm.sign (D.gluing (d.1, d.2.1 1)) = 1 then negDisc z else z) := by
  refine D.mk_eq_mk_iff.2 (Or.inr ⟨d.2.1 1, ?_, D.sameBlockPoint_next d z⟩)
  show (permBlock _ _).1 _ = _
  rw [permBlock_apply, show tubeBlock 1 z = permBlock (swap 0 1) (tubeBlock 0 z) by
    rw [← tubeBlock_symm, unitInterval.symm_zero]]
  show (tubeBlock 0 z).1 _ = _
  simp only [swap_apply_def, Equiv.symm_swap]
  show (tubeBlock 0 z).1 0 = _
  by_cases hz : z.1 = 0
  · rw [tubeBlock_of_eq_zero _ hz]
    simp [edgeBase]
  · obtain ⟨e, hm⟩ := tubeBlock_eq_blowUp 0 hz
    rw [e, blowUp_eq_two_thirds_iff hm]
    simp [octTube]

/-- Equal points in one block lie on the same strand. -/
theorem eq_of_sameBlockPoint {d d' : Dart g} {s s' : I} {z z' : TubeDisc}
    (h : SameBlockPoint (tubeRep d s z) (tubeRep d' s' z')) :
    (d' = d ∧ s' = s ∧ z' = z) ∨ d' = d.back ∧ s' = σ s := by
  obtain ⟨hv, hq, hb⟩ := h
  have hbig : ∀ n, d.2.1 n = d'.2.1 0 ∨ d.2.1 n = d'.2.1 1 ↔ n = 0 ∨ n = 1 := fun n => by
    rw [← tubeBlock_small s z n, ← permBlock_apply d.2.1 (tubeBlock s z) n,
      show permBlock d.2.1 (tubeBlock s z) = permBlock d'.2.1 (tubeBlock s' z') from hq]
    show _ ↔ 1 / 5 ≤ (tubeBlock s' z').1 (d'.2.1.symm (d.2.1 n))
    rw [tubeBlock_small, symm_apply_eq, symm_apply_eq]
  rcases Dart.eq_or_eq_back (d := d') (d' := d) hv ((hbig 0).2 (Or.inl rfl))
    ((hbig 1).2 (Or.inr rfl)) with rfl | rfl
  · have e : tubeBlock s z = tubeBlock s' z' := Subtype.ext (funext fun n => by
      rw [← permBlock_apply d.2.1 (tubeBlock s z) n, ← permBlock_apply d.2.1 (tubeBlock s' z') n]
      exact congrArg (fun q : Block => q.1 (d.2.1 n)) hq)
    obtain ⟨es, ea, ec⟩ := tubeBlock_inj e
    refine Or.inl ⟨rfl, es.symm, Subtype.ext (Complex.ext ?_ ?_)⟩
    · simp only [discA, discC] at ea ec
      linarith
    · have hn : ‖z'.1‖ = ‖z.1‖ := by simp only [discA, discC] at ea ec; linarith
      have hre : z'.1.re = z.1.re := by simp only [discA, discC] at ea ec; linarith
      have h2 := Complex.sq_norm z.1
      have h2' := Complex.sq_norm z'.1
      rw [Complex.normSq_apply] at h2 h2'
      rw [hn, hre] at h2'
      rcases mul_self_eq_mul_self_iff.1 (show z'.1.im * z'.1.im = z.1.im * z.1.im by linarith)
        with h | h
      · exact h
      rcases hb with hb | ⟨k, hk⟩
      · rcases lt_trichotomy z.1.im 0 with hl | hl | hl
        · simp [tubeRep, h, hl, not_lt.2 (neg_pos.2 hl).le] at hb
        · rw [h, hl, neg_zero]
        · simp [tubeRep, h, hl, not_lt.2 hl.le] at hb
      · obtain ⟨n, rfl⟩ := d.2.1.surjective k
        have hk' : (permBlock d.2.1 (tubeBlock s z)).1 (d.2.1 n) = 0 := hk
        rw [permBlock_apply] at hk'
        have hn01 : ¬(n = 0 ∨ n = 1) := fun hn' => by
          have := (tubeBlock_small s z n).2 hn'
          linarith
        have hi : z.1.im = 0 := (discA_mul_discC_eq_zero_iff z).1 (by
          obtain rfl | rfl : n = 2 ∨ n = 3 := by clear hk hk'; revert hn01; revert n; decide
          exacts [Or.inl ((tubeBlock_eq_zero_iff s z).1.1 hk'),
            Or.inr ((tubeBlock_eq_zero_iff s z).2.1 hk')])
        rw [h, hi, neg_zero]
  · refine Or.inr ⟨(Dart.back_back d').symm, ?_⟩
    rw [← tubeRep_back d' s' z'] at hq
    have e : tubeBlock s z = tubeBlock (σ s') (reflectDisc z') := Subtype.ext (funext fun n => by
      rw [← permBlock_apply d'.back.2.1 (tubeBlock s z) n,
        ← permBlock_apply d'.back.2.1 (tubeBlock (σ s') (reflectDisc z')) n]
      exact congrArg (fun q : Block => q.1 (d'.back.2.1 n)) hq)
    rw [(tubeBlock_inj e).1, unitInterval.symm_symm]

/-- Two points of the cylinders are equal only on the same or on following strands. -/
theorem tubePoint_eq_cases {d d' : Dart g} {s s' : I} {z z' : TubeDisc}
    (h : D.tubePoint d s z = D.tubePoint d' s' z') :
    (d' = d ∧ s' = s ∧ z' = z) ∨ d' = d.back ∨
      ∃ e, (e = d ∧ s = 1 ∨ e = d.back ∧ s = 0) ∧
        (d' = D.nextDart e ∧ s' = 0 ∨ d' = (D.nextDart e).back ∧ s' = 1) := by
  rcases D.mk_eq_mk_iff.1 h with h | ⟨i, hi, h⟩
  · exact (eq_of_sameBlockPoint h).imp_right fun h => Or.inl h.1
  obtain ⟨n, rfl⟩ := d.2.1.surjective i
  rw [show (tubeRep d s z).2.1.1 (d.2.1 n) = (tubeBlock s z).1 n from permBlock_apply _ _ _] at hi
  obtain ⟨e, w, hes, hrep, hen⟩ : ∃ (e : Dart g) (w : TubeDisc),
      (e = d ∧ s = 1 ∨ e = d.back ∧ s = 0) ∧ tubeRep d s z = tubeRep e 1 w ∧
        e.2.1 1 = d.2.1 n := by
    rcases (tubeBlock_small s z n).1 (by linarith) with rfl | rfl
    · have hs : s = 0 := eq_zero_of_tubeBlock_eq_two_thirds s z hi
      refine ⟨d.back, reflectDisc z, Or.inr ⟨rfl, hs⟩, ?_, d.back_apply.2⟩
      rw [hs, ← tubeRep_back d 0 z, unitInterval.symm_zero]
    · have hs : σ s = 0 := eq_zero_of_tubeBlock_eq_two_thirds (σ s) z (by
        rw [tubeBlock_symm]
        simpa [permBlock, Equiv.symm_swap, swap_apply_def] using hi)
      have hs1 : s = 1 := by rw [← unitInterval.symm_symm s, hs, unitInterval.symm_zero]
      exact ⟨d, z, Or.inl ⟨rfl, hs1⟩, by rw [hs1], rfl⟩
  refine Or.inr (Or.inr ⟨e, hes, ?_⟩)
  have h' := (D.sameBlockPoint_next e w).symm.trans (hen ▸ hrep ▸ h)
  rcases eq_of_sameBlockPoint h' with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, by rw [h2, unitInterval.symm_zero]⟩

/-- Cylinders that meet belong to one component. -/
theorem strandCycle_eq_of_tubePoint_eq {d d' : Dart g} {s s' : I} {z z' : TubeDisc}
    (h : D.tubePoint d s z = D.tubePoint d' s' z') : D.strandCycle d = D.strandCycle d' := by
  have hnext : ∀ e : Dart g, D.strandCycle (D.nextDart e) = D.strandCycle e := fun e =>
    (zpow_one D.dartPerm ▸ D.strandCycle_zpow 1 e :)
  rcases D.tubePoint_eq_cases h with ⟨e, -⟩ | e | ⟨e, he, he'⟩
  · rw [e]
  · rw [e, D.strandCycle_back]
  · rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases he' with ⟨e, -⟩ | ⟨e, -⟩ <;>
      simp [e, hnext, D.strandCycle_back]

/-- The centres of the discs are the link. -/
theorem tubePoint_of_eq_zero (d : Dart g) (s : I) {z : TubeDisc} (hz : z.1 = 0) :
    D.tubePoint d s z = (D.strandPoint d s : D.Space) := by
  show Quot.mk D.Glued _ = Quot.mk D.Glued _
  rw [tubeRep, tubeBlock_of_eq_zero s hz, hz]
  simp

/-- The cylinders of radius less than `r` along one component. -/
def tubeSet (d : Dart g) (r : ℝ) : Set D.Space :=
  {y | ∃ (e : Dart g) (s : I) (z : TubeDisc),
    D.strandCycle e = D.strandCycle d ∧ ‖z.1‖ < r ∧ D.tubePoint e s z = y}

/-- The rotation of the disc by a number of half turns. -/
def rotDisc (θ : ℝ) (z : TubeDisc) : TubeDisc :=
  ⟨z.1 * Circle.exp (Real.pi * θ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact mem_closedBall_zero_iff.1 z.2⟩

theorem continuous_rotDisc : Continuous fun x : ℝ × TubeDisc => rotDisc x.1 x.2 :=
  Continuous.subtype_mk (by fun_prop) _

theorem rotDisc_congr (z : TubeDisc) (θ : ℝ) {k l : ℤ} (h : (k : ZMod 2) = l) :
    rotDisc (θ + k) z = rotDisc (θ + l) z := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨a, ha⟩ := h
  obtain rfl : l = k + 2 * a := by push_cast at ha; omega
  refine Subtype.ext (congrArg (fun u : Circle => z.1 * (u : ℂ)) (Circle.exp_eq_exp.2 ⟨-a, ?_⟩))
  push_cast
  ring

theorem rotDisc_add_one (z : TubeDisc) (θ : ℝ) : rotDisc (θ + 1) z = negDisc (rotDisc θ z) := by
  refine Subtype.ext ?_
  show z.1 * ((Circle.exp (Real.pi * (θ + 1))) : ℂ) = -(z.1 * (Circle.exp (Real.pi * θ) : ℂ))
  rw [show Real.pi * (θ + 1) = Real.pi * θ + Real.pi by ring, Circle.exp_add, Circle.coe_mul,
    Circle.coe_exp Real.pi, Complex.exp_pi_mul_I]
  ring

theorem norm_rotDisc (θ : ℝ) (z : TubeDisc) : ‖(rotDisc θ z).1‖ = ‖z.1‖ := by
  show ‖z.1 * (Circle.exp (Real.pi * θ) : ℂ)‖ = ‖z.1‖
  rw [norm_mul, Circle.norm_coe, mul_one]

theorem rotDisc_neg_rotDisc (θ : ℝ) (z : TubeDisc) : rotDisc θ (rotDisc (-θ) z) = z := by
  refine Subtype.ext ?_
  show z.1 * (Circle.exp (Real.pi * -θ) : ℂ) * (Circle.exp (Real.pi * θ) : ℂ) = z.1
  rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  simp

/-- **The cylinders along a component make a solid torus.** -/
theorem exists_tubeMap (d₀ : Dart g) : ∃ G : Circle × TubeDisc → D.Space,
    Continuous G ∧ Function.Injective G ∧
      ∀ r : ℝ, G '' {x | ‖x.2.1‖ < r} = D.tubeSet d₀ r := by
  set n := MulAction.period D.dartPerm d₀
  have hn0 : 0 < n := MulAction.period_pos_of_orderOf_pos (orderOf_pos _) _
  have hper : ∀ j : ℤ, (D.dartPerm ^ j) d₀ = d₀ ↔ (n : ℤ) ∣ j := fun j =>
    MulAction.zpow_smul_eq_iff_period_dvd (g := D.dartPerm) (a := d₀)
  let P : ℤ → Dart g × ZMod 2 := fun m => (D.turnPerm ^ m) (d₀, 0)
  have hP1 : ∀ m, (P m).1 = (D.dartPerm ^ m) d₀ := fun m => D.turnPerm_zpow_fst m _
  set τ : ZMod 2 := (P n).2
  have hP : ∀ m, P (m + n) = ((P m).1, (P m).2 + τ) := fun m => by
    show (D.turnPerm ^ (m + n)) (d₀, 0) = _
    rw [zpow_add, Perm.mul_apply, show (D.turnPerm ^ (n : ℤ)) (d₀, 0) = (d₀, τ) from
      Prod.ext ((D.turnPerm_zpow_fst _ _).trans ((hper _).2 dvd_rfl)) rfl]
    exact D.turnPerm_zpow_add m d₀ τ
  let θ : ℤ → ℝ → ℝ := fun m x => -(m + x) * (τ.val : ℤ) / n + ((P m).2.val : ℤ)
  let f : ℤ → TubeDisc × ℝ → D.Space := fun m y => D.tubePoint (P m).1
    (projIcc 0 1 zero_le_one y.2) (rotDisc (θ m y.2) y.1)
  have hseam : ∀ m z, f m (z, 1) = f (m + 1) (z, 0) := fun m z => by
    have hstep : P (m + 1) = D.turnPerm (P m) := by
      show (D.turnPerm ^ (m + 1)) (d₀, 0) = _
      rw [add_comm, zpow_add, Perm.mul_apply, zpow_one]
    simp only [f, θ, projIcc_left, projIcc_right, hstep]
    rw [show (⟨1, _⟩ : I) = 1 from rfl, show (⟨0, _⟩ : I) = 0 from rfl, D.tubePoint_one]
    refine congrArg (D.tubePoint (D.nextDart (P m).1) 0) ?_
    split_ifs with hs
    · rw [← rotDisc_add_one, add_assoc]
      push_cast
      rw [add_zero]
      exact_mod_cast rotDisc_congr z (-((m : ℝ) + 1) * (τ.val : ℤ) / n)
        (k := (P m).2.val + 1) (l := (D.turnPerm (P m)).2.val) (by simp [turnPerm, hs])
    · push_cast
      rw [add_zero]
      exact_mod_cast rotDisc_congr z (-((m : ℝ) + 1) * (τ.val : ℤ) / n)
        (k := (P m).2.val) (l := (D.turnPerm (P m)).2.val) (by simp [turnPerm, hs])
  let F : TubeDisc × ℝ → D.Space := fun y => f ⌊y.2⌋ (y.1, Int.fract y.2)
  have hF : Continuous F := continuous_floor_glue (fun m => ((D.continuous_tubePoint (P m).1).comp
    (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_snd).prodMk (continuous_rotDisc.comp
      ((show Continuous fun y : TubeDisc × ℝ => θ m y.2 by fun_prop).prodMk
        continuous_fst)))).continuousOn) hseam
  have hperF : ∀ z t, F (z, t + n) = F (z, t) := fun z t => by
    simp only [F, f, θ, show (t + n : ℝ) = t + ((n : ℤ) : ℝ) by push_cast; rfl,
      Int.floor_add_intCast, Int.fract_add_intCast, hP]
    refine congrArg (D.tubePoint (P ⌊t⌋).1 _) ?_
    rw [show -(((⌊t⌋ + n : ℤ) : ℝ) + Int.fract t) * (τ.val : ℤ) / n +
      (((P ⌊t⌋).2 + τ).val : ℤ) = -((⌊t⌋ : ℝ) + Int.fract t) * (τ.val : ℤ) / n +
      ((((P ⌊t⌋).2 + τ).val - τ.val : ℤ) : ℝ) by
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
        push_cast; field_simp; ring]
    exact rotDisc_congr z _ (by simp)
  have hperk : ∀ (k : ℤ) z t, F (z, t + k * n) = F (z, t) := fun k z t => by
    have hp : Function.Periodic (fun t => F (z, t)) (n : ℝ) := hperF z
    exact hp.int_mul k t
  have hlast : ∀ t : ℝ, projIcc (0 : ℝ) 1 zero_le_one (Int.fract t) ≠ 1 := fun t e => by
    have := congrArg Subtype.val e
    rw [projIcc_of_mem _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩] at this
    exact (Int.fract_lt_one t).ne this
  have hback : ∀ m m' : ℤ, (P m).1 ≠ (P m').1.back := fun m m' e => by
    rw [hP1, hP1] at e
    refine D.zpow_ne_back (m - m') ((D.dartPerm ^ m') d₀) ?_
    rwa [← Perm.mul_apply, ← zpow_add, sub_add_cancel]
  have hinj : ∀ {z z' t t'}, F (z, t) = F (z', t') → ∃ k : ℤ, t' - t = k * n ∧ z' = z := by
    have key : ∀ {z z' t t'}, F (z, t) = F (z', t') → ∃ k : ℤ, t' - t = k * n := by
      intro z z' t t' h
      rcases D.tubePoint_eq_cases h with ⟨hd, hs, -⟩ | hd | ⟨e, he, he'⟩
      · obtain ⟨k, hk⟩ : (n : ℤ) ∣ ⌊t'⌋ - ⌊t⌋ := by
          rw [← hper, sub_eq_neg_add, zpow_add, Perm.mul_apply, ← hP1, hd, hP1, ← Perm.mul_apply,
            ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
        have hfr := congrArg Subtype.val hs
        rw [projIcc_of_mem _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
          projIcc_of_mem _ ⟨Int.fract_nonneg t', (Int.fract_lt_one t').le⟩] at hfr
        have hk' : (⌊t'⌋ : ℝ) - ⌊t⌋ = (n : ℝ) * k := by exact_mod_cast hk
        exact ⟨k, by linarith [Int.floor_add_fract t, Int.floor_add_fract t']⟩
      · exact absurd hd (hback _ _)
      · rcases he with ⟨-, h1⟩ | ⟨rfl, -⟩
        · exact absurd h1 (hlast t)
        rcases he' with ⟨hd, -⟩ | ⟨-, h1⟩
        · have : D.nextDart (P ⌊t⌋).1.back = (P (⌊t⌋ - 1)).1.back := by
            rw [hP1, hP1, D.nextDart_zpow_back, D.nextDart_zpow_back, neg_sub, sub_eq_add_neg,
              zpow_add, Perm.mul_apply, zpow_one]
            rfl
          exact absurd (hd.trans this) (hback _ _)
        · exact absurd h1 (hlast t')
    intro z z' t t' h
    obtain ⟨k, hk⟩ := key h
    refine ⟨k, hk, ?_⟩
    rw [show t' = t + k * n by linarith, hperk] at h
    rcases D.tubePoint_eq_cases h with ⟨-, -, hz⟩ | hd | ⟨e, he, he'⟩
    · have := congrArg Subtype.val hz
      exact Subtype.ext (mul_right_cancel₀ (Circle.coe_ne_zero _) this)
    · exact absurd hd (hback _ _)
    · rcases he with ⟨-, h1⟩ | ⟨rfl, -⟩
      · exact absurd h1 (hlast t)
      rcases he' with ⟨hd, -⟩ | ⟨-, h1⟩
      · have : D.nextDart (P ⌊t⌋).1.back = (P (⌊t⌋ - 1)).1.back := by
          rw [hP1, hP1, D.nextDart_zpow_back, D.nextDart_zpow_back, neg_sub, sub_eq_add_neg,
            zpow_add, Perm.mul_apply, zpow_one]
          rfl
        exact absurd (hd.trans this) (hback _ _)
      · exact absurd h1 (hlast t)
  have : Fact ((0 : ℝ) < n) := ⟨Nat.cast_pos.2 hn0⟩
  let h : AddCircle (n : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle (Nat.cast_ne_zero.2 hn0.ne')
  let G₀ : TubeDisc × AddCircle (n : ℝ) → D.Space := fun x =>
    (show Function.Periodic (fun t => F (x.1, t)) (n : ℝ) from hperF x.1).lift x.2
  have hG₀ : Continuous G₀ :=
    (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
      |>.continuous_iff.2 hF
  refine ⟨fun x => G₀ (x.2, h.symm x.1), hG₀.comp (by fun_prop), ?_, fun r => ?_⟩
  · rintro ⟨u, z⟩ ⟨u', z'⟩ he
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (h.symm u)
    obtain ⟨t', ht'⟩ := QuotientAddGroup.mk_surjective (h.symm u')
    simp only [← ht, ← ht'] at he
    obtain ⟨k, hk, hz⟩ := hinj (show F (z, t) = F (z', t') from he)
    refine Prod.ext (h.symm.injective ?_) hz.symm
    rw [← ht, ← ht']
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩)
    simp only [zsmul_eq_mul, Int.cast_neg]
    linarith
  ext y
  constructor
  · rintro ⟨⟨u, z⟩, hz, rfl⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (h.symm u)
    refine ⟨(P ⌊t⌋).1, projIcc 0 1 zero_le_one (Int.fract t),
      rotDisc (θ ⌊t⌋ (Int.fract t)) z, ?_, ?_, by simp only [← ht]; rfl⟩
    · rw [hP1, D.strandCycle_zpow]
    · exact (norm_rotDisc _ _).trans_lt hz
  rintro ⟨e, s, z, he, hz, rfl⟩
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem : D.strandPoint e half ∈ D.strandCycle d₀ :=
    he ▸ (show D.strandPoint e half ∈ D.strandCycle e from ⟨0, half, rfl⟩)
  obtain ⟨m, s', hm⟩ := hmem
  obtain ⟨m, s, z, hz, hy⟩ : ∃ (m : ℤ) (s₁ : I) (z₁ : TubeDisc), ‖z₁.1‖ < r ∧
      D.tubePoint (P m).1 s₁ z₁ = D.tubePoint e s z := by
    rcases D.strandPoint_eq_cases hm.symm with ⟨e', -⟩ | e' | ⟨e', h1, -⟩
    · exact ⟨m, s, z, hz, by rw [hP1, e']⟩
    · refine ⟨m, σ s, reflectDisc z, by simpa [reflectDisc] using hz, ?_⟩
      rw [hP1, e']
      exact congrArg (Quot.mk D.Glued) (tubeRep_back e s z)
    · rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> have := congrArg Subtype.val h1 <;> norm_num at this
  rw [← hy]
  have hval : ∀ t : ℝ, G₀ (z, (t : AddCircle (n : ℝ))) = F (z, t) := fun t => rfl
  rcases s.2.2.eq_or_lt with hs | hs
  · let w := rotDisc (-θ (m + 1) 0)
      (if Perm.sign (D.gluing ((P m).1.1, (P m).1.2.1 1)) = 1 then negDisc z else z)
    refine ⟨(h (((m + 1 : ℤ) : ℝ) : AddCircle (n : ℝ)), w), ?_, ?_⟩
    · show ‖w.1‖ < r
      rw [norm_rotDisc]
      split_ifs <;> simpa [negDisc] using hz
    · simp only [Homeomorph.symm_apply_apply]
      show f ⌊((m + 1 : ℤ) : ℝ)⌋ (w, Int.fract _) = _
      simp only [Int.floor_intCast, Int.fract_intCast, f, projIcc_left]
      rw [show s = 1 from Subtype.ext hs, D.tubePoint_one]
      have hd : (P (m + 1)).1 = D.nextDart (P m).1 := by
        rw [hP1, hP1, add_comm, zpow_add, Perm.mul_apply, zpow_one]
        rfl
      rw [hd]
      exact congrArg (D.tubePoint (D.nextDart (P m).1) 0) (rotDisc_neg_rotDisc _ _)
  · let w := rotDisc (-θ m s.1) z
    refine ⟨(h (((m : ℝ) + s.1 : ℝ) : AddCircle (n : ℝ)), w), ?_, ?_⟩
    · exact (norm_rotDisc _ _).trans_lt hz
    · simp only [Homeomorph.symm_apply_apply]
      show f ⌊(m : ℝ) + s.1⌋ (w, Int.fract _) = _
      rw [Int.floor_intCast_add, Int.fract_intCast_add,
        Int.floor_eq_zero_iff.2 ⟨s.2.1, hs⟩, Int.fract_eq_self.2 ⟨s.2.1, hs⟩, add_zero]
      simp only [f, projIcc_val]
      exact congrArg (D.tubePoint (P m).1 s) (rotDisc_neg_rotDisc _ _)

end FundamentalShadowLink

end
