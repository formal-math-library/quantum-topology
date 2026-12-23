import Canon.Topology.Knot.Tangle.Basic

open Function Set Real
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable def FramedTangle.morseBeadOnWire : FramedTangle TangleSkeleton.beadOnWire where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ _ z := !₂[1 + (z : ℂ).re / 2, (z : ℂ).im / 2, 1 / 2 + (z : ℂ).re / 4]
  arc _ s := !₂[1, 0, s]
  circ_contDiff _ := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
  arc_contDiff _ := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
  circ_deriv_ne_zero _ t h := by
    have hc : ContDiff ℝ ∞ fun t => !₂[1 + cos t / 2, sin t / 2, 1 / 2 + cos t / 4] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have d0 := (PiLp.hasFDerivAt_apply 2 _ (0 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    have d1 := (PiLp.hasFDerivAt_apply 2 _ (1 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    rw [h, map_zero] at d0 d1
    have e0 := (((hasDerivAt_cos t).div_const 2).const_add 1).unique d0
    have e1 := ((hasDerivAt_sin t).div_const 2).unique d1
    nlinarith [sin_sq_add_cos_sq t]
  arc_deriv_ne_zero _ s _ h := by
    have hc : ContDiff ℝ ∞ fun s : ℝ => !₂[(1 : ℝ), 0, s] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    have d := (PiLp.hasFDerivAt_apply 2 _ (2 : Fin 3)).comp_hasDerivAt s
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) s).hasDerivAt
    rw [h, map_zero] at d
    exact one_ne_zero ((hasDerivAt_id s).unique d)
  injective := by
    rintro (⟨i, z⟩ | ⟨j, s, hs⟩) (⟨i', z'⟩ | ⟨j', s', hs'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
      have h0 := congrArg (· 0) h <;> have h1 := congrArg (· 1) h <;>
      have h2 := congrArg (· 2) h <;>
      simp only [Fin.isValue, one_div, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_right_inj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj', add_eq_left,
        div_eq_zero_iff, or_false, left_eq_add] at h0 h1 h2
    · obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
      rw [Circle.ext (Complex.ext h0 h1)]
    · exact absurd (Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith)) z.coe_ne_zero
    · exact absurd (Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith)) z'.coe_ne_zero
    · obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) j j'
      subst h2; rfl
  topX _ := 1
  bottomX _ := 1
  topX_strictMono a b h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  bottomX_strictMono a b h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  topX_mem _ := ⟨one_pos, one_lt_two⟩
  bottomX_mem _ := ⟨one_pos, one_lt_two⟩
  arc_end j b := by cases b <;> rfl
  circ_mem _ z := by
    have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe z))
    have hi := abs_le.1 ((Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe z))
    simp only [tangleBoxInterior, mem_setOf_eq, mem_Ioo, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hr.1, hr.2, hi.1, hi.2]
  arc_mem _ s hs := by
    simp only [tangleBoxInterior, mem_setOf_eq, mem_Ioo, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨⟨one_pos, one_lt_two⟩, ⟨neg_one_lt_zero, one_pos⟩, hs⟩
  circFrame _ z := !₂[(z : ℂ).re, (z : ℂ).im, 0]
  arcFrame _ _ := !₂[0, 1, 0]
  circFrame_contDiff _ := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
  arcFrame_contDiff _ := contDiff_const
  circFrame_ne _ t c h := by
    have hc : ContDiff ℝ ∞ fun t => !₂[1 + cos t / 2, sin t / 2, 1 / 2 + cos t / 4] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have d0 := (PiLp.hasFDerivAt_apply 2 _ (0 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    have d1 := (PiLp.hasFDerivAt_apply 2 _ (1 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    have e0 := (((hasDerivAt_cos t).div_const 2).const_add 1).unique d0
    have e1 := ((hasDerivAt_sin t).div_const 2).unique d1
    have h0 : cos t =
        c * deriv (fun t => !₂[1 + cos t / 2, sin t / 2, 1 / 2 + cos t / 4]) t 0 := by
      simpa only [Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul] using
        congrArg (· 0) h
    have h1 : sin t =
        c * deriv (fun t => !₂[1 + cos t / 2, sin t / 2, 1 / 2 + cos t / 4]) t 1 := by
      simpa only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
        smul_eq_mul] using congrArg (· 1) h
    rw [PiLp.proj_apply] at e0 e1; rw [← e0] at h0; rw [← e1] at h1
    have h2 : cos t * cos t + sin t * sin t = 0 := by linear_combination cos t * h0 + sin t * h1
    nlinarith [sin_sq_add_cos_sq t]
  arcFrame_ne _ s _ c h := by
    have hc : ContDiff ℝ ∞ fun s : ℝ => !₂[(1 : ℝ), 0, s] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    have d := (PiLp.hasFDerivAt_apply 2 _ (2 : Fin 3)).comp_hasDerivAt s
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) s).hasDerivAt
    have d2 : deriv (fun s : ℝ => !₂[(1 : ℝ), 0, s]) s 2 = 1 :=
      ((hasDerivAt_id s).unique d).symm
    have h2 : (0 : ℝ) = c * deriv (fun s : ℝ => !₂[(1 : ℝ), 0, s]) s 2 := by
      simpa only [Fin.isValue, zero_eq_mul, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] using
        congrArg (· 2) h
    have h1 : (1 : ℝ) = c * deriv (fun s : ℝ => !₂[(1 : ℝ), 0, s]) s 1 := by
      simpa only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
        smul_eq_mul] using congrArg (· 1) h
    rw [d2, mul_one] at h2; rw [← h2, zero_mul] at h1; exact one_ne_zero h1
  arcFrame_end _ _ := rfl
