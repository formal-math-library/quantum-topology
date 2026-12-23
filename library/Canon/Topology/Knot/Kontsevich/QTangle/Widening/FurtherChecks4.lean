import Canon.Topology.Knot.Kontsevich.QTangle

open scoped ContDiff

namespace QTangleFurtherChecks4

open Set Function Filter Topology Real

variable {X : TangleSkeleton}

/-- A circle function of a reparametrisation commutes with every integer multiple of `2π`.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem circ_add_int (σ : X.Reparam) (i : Fin X.circles) (t : ℝ) (n : ℤ) :
    σ.circ i (t + n * (2 * π)) = σ.circ i t + n * (2 * π) := by
  have hp : Periodic (fun t => σ.circ i t - t) (2 * π) := fun t => by
    show σ.circ i (t + 2 * π) - (t + 2 * π) = σ.circ i t - t
    rw [σ.circ_add]; ring
  have h : σ.circ i (t + n * (2 * π)) - (t + n * (2 * π)) = σ.circ i t - t := hp.int_mul n t
  linarith

/-- On a circle, `exp ∘ circ` does not see the choice of the angle.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem exp_circ_arg_exp (σ : X.Reparam) (i : Fin X.circles) (θ : ℝ) :
    Circle.exp (σ.circ i (Complex.arg (Circle.exp θ))) = Circle.exp (σ.circ i θ) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  rw [hm, circ_add_int]
  exact Circle.exp_eq_exp.2 ⟨m, rfl⟩

/-- A reparametrisation keeps `[0, 1]` on each arc.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem arc_mem (σ : X.Reparam) (j : Fin X.arcs) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    σ.arc j s ∈ Icc (0 : ℝ) 1 :=
  ⟨σ.arc_zero j ▸ (σ.arc_strictMono j).monotone hs.1,
    σ.arc_one j ▸ (σ.arc_strictMono j).monotone hs.2⟩

/-- A reparametrisation on a point of a circle.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem toFun_inl (σ : X.Reparam) (i : Fin X.circles) (z : Circle) :
    σ.toFun (.inl (i, z)) = .inl (i, Circle.exp (σ.circ i (Complex.arg z))) :=
  rfl

/-- A reparametrisation on a point of an arc.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem toFun_inr (σ : X.Reparam) (j : Fin X.arcs) (s : unitInterval) :
    σ.toFun (.inr (j, s)) = .inr (j, ⟨σ.arc j s, arc_mem σ j s.2⟩) := by
  show Sum.inr (j, projIcc 0 1 zero_le_one (σ.arc j s)) = _
  rw [projIcc_of_mem _ (arc_mem σ j s.2)]

/-- The identity reparametrisation.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem exists_reparam_id (X : TangleSkeleton) : ∃ ρ : X.Reparam, ∀ p, ρ.toFun p = p := by
  let ρ : X.Reparam :=
    { circ := fun _ => id
      arc := fun _ => id
      circ_continuous := fun _ => continuous_id
      circ_strictMono := fun _ => strictMono_id
      circ_add := fun _ _ => rfl
      arc_continuous := fun _ => continuous_id
      arc_strictMono := fun _ => strictMono_id
      arc_zero := fun _ => rfl
      arc_one := fun _ => rfl }
  refine ⟨ρ, ?_⟩
  rintro (⟨i, z⟩ | ⟨j, s⟩)
  · show Sum.inl (i, Circle.exp (Complex.arg z)) = _
    rw [Circle.exp_arg]
  · rw [toFun_inr]
    rfl

/-- Two reparametrisations compose to a reparametrisation.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem exists_reparam_comp (σ τ : X.Reparam) :
    ∃ ρ : X.Reparam, ∀ p, ρ.toFun p = τ.toFun (σ.toFun p) := by
  let ρ : X.Reparam :=
    { circ := fun i => τ.circ i ∘ σ.circ i
      arc := fun j => τ.arc j ∘ σ.arc j
      circ_continuous := fun i => (τ.circ_continuous i).comp (σ.circ_continuous i)
      circ_strictMono := fun i => (τ.circ_strictMono i).comp (σ.circ_strictMono i)
      circ_add := fun i t => by simp only [comp_apply, σ.circ_add, τ.circ_add]
      arc_continuous := fun j => (τ.arc_continuous j).comp (σ.arc_continuous j)
      arc_strictMono := fun j => (τ.arc_strictMono j).comp (σ.arc_strictMono j)
      arc_zero := fun j => by simp only [comp_apply, σ.arc_zero, τ.arc_zero]
      arc_one := fun j => by simp only [comp_apply, σ.arc_one, τ.arc_one] }
  refine ⟨ρ, ?_⟩
  rintro (⟨i, z⟩ | ⟨j, s⟩)
  · rw [toFun_inl, toFun_inl, toFun_inl, exp_circ_arg_exp]
    rfl
  · rw [toFun_inr, toFun_inr, toFun_inr]
    rfl

/-- A circle function of a reparametrisation is onto.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem circ_surjective (σ : X.Reparam) (i : Fin X.circles) : Surjective (σ.circ i) := by
  have hp : Periodic (fun t => σ.circ i t - t) (2 * π) := fun t => by
    show σ.circ i (t + 2 * π) - (t + 2 * π) = σ.circ i t - t
    rw [σ.circ_add]; ring
  have hc : Continuous fun t => σ.circ i t - t := (σ.circ_continuous i).sub continuous_id
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (hp.isBounded_of_continuous (by positivity) hc)
  have hb : ∀ t, |σ.circ i t - t| ≤ C := fun t => hC _ ⟨t, rfl⟩
  refine (σ.circ_continuous i).surjective ?_ ?_
  · refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-C) tendsto_id)
    have := (abs_le.1 (hb t)).1
    simp only [id_eq]
    linarith
  · refine tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_right _ C tendsto_id)
    have := (abs_le.1 (hb t)).2
    simp only [id_eq]
    linarith

/-- `x - clamp(x)` is monotone, `clamp(x) = max 0 (min 1 x)`.
Ours: a lemma on real numbers, not printed.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem sub_clamp_le {x y : ℝ} (h : x ≤ y) :
    x - max 0 (min 1 x) ≤ y - max 0 (min 1 y) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- An arc function of a reparametrisation, continued by translations outside `[0, 1]`, is an
increasing bijection of `ℝ` that agrees with it on `[0, 1]`.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem exists_arc_extension (σ : X.Reparam) (j : Fin X.arcs) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMono F ∧ Surjective F ∧
      ∀ s ∈ Icc (0 : ℝ) 1, F s = σ.arc j s := by
  set c : ℝ → ℝ := fun x => max 0 (min 1 x) with hc
  have hcm : Monotone c := fun x y h => max_le_max le_rfl (min_le_min le_rfl h)
  have hcI : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcs : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs => by
    simp only [hc, min_eq_right hs.2, max_eq_right hs.1]
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  refine ⟨fun x => σ.arc j (c x) + (x - c x),
    ((σ.arc_continuous j).comp hcc).add (continuous_id.sub hcc), ?_, ?_, ?_⟩
  · intro x y hxy
    have h2 : x - c x ≤ y - c y := sub_clamp_le hxy.le
    rcases (hcm hxy.le).lt_or_eq with h | h
    · have h1 := σ.arc_strictMono j h
      show σ.arc j (c x) + (x - c x) < σ.arc j (c y) + (y - c y)
      linarith
    · show σ.arc j (c x) + (x - c x) < σ.arc j (c y) + (y - c y)
      rw [h]
      linarith
  · have hb : ∀ x, |σ.arc j (c x) + (x - c x) - x| ≤ 1 := fun x => by
      have h1 := arc_mem σ j (hcI x)
      have h2 := hcI x
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine Continuous.surjective (((σ.arc_continuous j).comp hcc).add (continuous_id.sub hcc))
      ?_ ?_
    · refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-1) tendsto_id)
      have := (abs_le.1 (hb t)).1
      simp only [id_eq]
      linarith
    · refine tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_right _ 1 tendsto_id)
      have := (abs_le.1 (hb t)).2
      simp only [id_eq]
      linarith
  · intro s hs
    show σ.arc j (c s) + (s - c s) = σ.arc j s
    rw [hcs s hs, sub_self, add_zero]

/-- A reparametrisation has an inverse reparametrisation.
Ours: a lemma on `TangleSkeleton.Reparam`, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem exists_reparam_inv (σ : X.Reparam) :
    ∃ ρ : X.Reparam, ∀ p, ρ.toFun (σ.toFun p) = p ∧ σ.toFun (ρ.toFun p) = p := by
  choose F hFc hFm hFs hFe using exists_arc_extension σ
  let e : Fin X.circles → ℝ ≃o ℝ := fun i =>
    StrictMono.orderIsoOfSurjective (σ.circ i) (σ.circ_strictMono i) (circ_surjective σ i)
  let e' : Fin X.arcs → ℝ ≃o ℝ := fun j =>
    StrictMono.orderIsoOfSurjective (F j) (hFm j) (hFs j)
  have he : ∀ i x, e i x = σ.circ i x := fun _ _ => rfl
  have he' : ∀ j x, e' j x = F j x := fun _ _ => rfl
  have hF0 : ∀ j, (e' j).symm 0 = 0 := fun j => by
    rw [OrderIso.symm_apply_eq, he', hFe j 0 ⟨le_rfl, zero_le_one⟩, σ.arc_zero]
  have hF1 : ∀ j, (e' j).symm 1 = 1 := fun j => by
    rw [OrderIso.symm_apply_eq, he', hFe j 1 ⟨zero_le_one, le_rfl⟩, σ.arc_one]
  let ρ : X.Reparam :=
    { circ := fun i => (e i).symm, arc := fun j => (e' j).symm,
      circ_continuous := fun i => (e i).symm.continuous,
      circ_strictMono := fun i => (e i).symm.strictMono,
      circ_add := fun i t => by
        rw [OrderIso.symm_apply_eq, he, σ.circ_add, ← he, OrderIso.apply_symm_apply],
      arc_continuous := fun j => (e' j).symm.continuous,
      arc_strictMono := fun j => (e' j).symm.strictMono,
      arc_zero := hF0, arc_one := hF1 }
  have hρI : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (e' j).symm s ∈ Icc (0 : ℝ) 1 := fun j s hs =>
    ⟨hF0 j ▸ (e' j).symm.monotone hs.1, hF1 j ▸ (e' j).symm.monotone hs.2⟩
  refine ⟨ρ, ?_⟩
  rintro (⟨i, z⟩ | ⟨j, s⟩)
  · constructor
    · rw [toFun_inl, toFun_inl, exp_circ_arg_exp]
      show Sum.inl (i, Circle.exp ((e i).symm (e i (Complex.arg z)))) = _
      rw [OrderIso.symm_apply_apply, Circle.exp_arg]
    · rw [toFun_inl, toFun_inl, exp_circ_arg_exp]
      show Sum.inl (i, Circle.exp (e i ((e i).symm (Complex.arg z)))) = _
      rw [OrderIso.apply_symm_apply, Circle.exp_arg]
  · constructor
    · rw [toFun_inr, toFun_inr]
      have h : (e' j).symm (σ.arc j s) = s := by
        rw [OrderIso.symm_apply_eq, he', hFe j s s.2]
      congr 2
      exact Subtype.ext h
    · rw [toFun_inr, toFun_inr]
      have h : σ.arc j ((e' j).symm s) = s := by
        rw [← hFe j _ (hρI j s s.2), ← he', OrderIso.apply_symm_apply]
      congr 2
      exact Subtype.ext h

/-- The horizontal maps of `TangleDiagram.Equivalent` have inverses of the same kind:
continuous, with each `g(·, t)` strictly increasing and onto.
Ours: a lemma on the printed notion, not printed itself.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem exists_inverse_family (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hm : ∀ t, StrictMono fun x => f (x, t)) (hs : ∀ t, Surjective fun x => f (x, t)) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ (∀ t, StrictMono fun y => g (y, t)) ∧
      (∀ t, Surjective fun y => g (y, t)) ∧ ∀ x t, g (f (x, t), t) = x := by
  let g : ℝ × ℝ → ℝ := fun p => surjInv (hs p.2) p.1
  have hfg : ∀ p : ℝ × ℝ, f (g p, p.2) = p.1 := fun p => surjInv_eq (hs p.2) p.1
  have hgf : ∀ x t, g (f (x, t), t) = x := fun x t =>
    (hm t).injective (hfg (f (x, t), t))
  refine ⟨g, ?_, fun t y y' hy => ?_, fun t x => ⟨f (x, t), hgf x t⟩, hgf⟩
  · refine continuous_iff_continuousAt.2 fun p₀ => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h0 : f (a, p₀.2) < p₀.1 := by
        rw [← hfg p₀]; exact hm p₀.2 ha
      have hO : IsOpen {p : ℝ × ℝ | f (a, p.2) < p.1} :=
        isOpen_lt (hf.comp (continuous_const.prodMk continuous_snd)) continuous_fst
      filter_upwards [hO.mem_nhds h0] with p hp
      have hp' : f (a, p.2) < f (g p, p.2) := by rw [hfg p]; exact hp
      exact (hm p.2).lt_iff_lt.1 hp'
    · have h0 : p₀.1 < f (a, p₀.2) := by
        rw [← hfg p₀]; exact hm p₀.2 ha
      have hO : IsOpen {p : ℝ × ℝ | p.1 < f (a, p.2)} :=
        isOpen_lt continuous_fst (hf.comp (continuous_const.prodMk continuous_snd))
      filter_upwards [hO.mem_nhds h0] with p hp
      have hp' : f (g p, p.2) < f (a, p.2) := by rw [hfg p]; exact hp
      exact (hm p.2).lt_iff_lt.1 hp'
  · have h1 := hfg (y, t)
    have h2 := hfg (y', t)
    simp only at h1 h2
    refine (hm t).lt_iff_lt.1 ?_
    simp only
    rw [h1, h2]
    exact hy

/-- The maps `(x, t) ↦ (f (x, t), t)` of `TangleDiagram.Equivalent` have inverses of the same
kind: smooth, with positive `x`-derivative and onto on each line.
Ours: a lemma on the printed notion, not printed itself.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
theorem exists_smooth_inverse_family (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x t, 0 < deriv (fun x => f (x, t)) x) (hs : ∀ t, Surjective fun x => f (x, t)) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y t, 0 < deriv (fun y => g (y, t)) y) ∧
      (∀ t, Surjective fun y => g (y, t)) ∧ ∀ x t, g (f (x, t), t) = x := by
  have hm : ∀ t, StrictMono fun x => f (x, t) := fun t => strictMono_of_deriv_pos (hd · t)
  obtain ⟨g, hg, -, hgs, hgf⟩ := exists_inverse_family f hf.continuous hm hs
  have hfg : ∀ y t, f (g (y, t), t) = y := fun y t => by
    obtain ⟨x, rfl⟩ := hs t y
    exact congrArg (fun x => f (x, t)) (hgf x t)
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (f p, p.2)
      invFun := fun p => (g p, p.2)
      left_inv := fun p => Prod.ext (hgf p.1 p.2) rfl
      right_inv := fun p => Prod.ext (hfg p.1 p.2) rfl
      continuous_toFun := hf.continuous.prodMk continuous_snd
      continuous_invFun := hg.prodMk continuous_snd }
  have hx : ∀ x t, deriv (fun x => f (x, t)) x = fderiv ℝ f (x, t) (1, 0) := fun x t =>
    ((hf.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
  have hF : ∀ p : ℝ × ℝ, HasFDerivAt e
      ((fderiv ℝ f p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p =>
    (hf.differentiable (by simp) p).hasFDerivAt.prodMk hasFDerivAt_snd
  have hker : ∀ p : ℝ × ℝ, LinearMap.ker
      ((fderiv ℝ f p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = ⊥ := by
    intro p
    refine LinearMap.ker_eq_bot'.2 ?_
    rintro ⟨u, v⟩ h
    obtain ⟨h1, rfl⟩ : fderiv ℝ f p (u, v) = 0 ∧ v = 0 := by
      simpa using h
    have h2 : u * fderiv ℝ f p (1, 0) = 0 := by
      rw [← smul_eq_mul, ← map_smul]
      simpa using h1
    rcases mul_eq_zero.1 h2 with rfl | h3
    · rfl
    · exact absurd ((hx p.1 p.2).trans h3) (hd p.1 p.2).ne'
  let L : ℝ × ℝ → ((ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) := fun p => (LinearEquiv.ofInjectiveEndo _
    (LinearMap.ker_eq_bot.1 (hker p))).toContinuousLinearEquiv
  have he : ContDiff ℝ ∞ e.symm := e.contDiff_symm (f₀' := L)
    (fun p => (hF p).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl))
    (hf.prodMk contDiff_snd)
  have hg' : ContDiff ℝ ∞ g := he.fst
  refine ⟨g, hg', fun y t => ?_, hgs, hgf⟩
  have hy : DifferentiableAt ℝ (fun y => g (y, t)) y :=
    ((hg'.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) y
  have hx' : DifferentiableAt ℝ (fun x => f (x, t)) (g (y, t)) :=
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _
  have h := (hx'.hasDerivAt.comp y hy.hasDerivAt).unique
    (((funext fun y => hfg y t) : ((fun x => f (x, t)) ∘ fun y => g (y, t)) = id) ▸ hasDerivAt_id y)
  exact (pos_iff_pos_of_mul_pos (h ▸ one_pos)).1 (hd _ _)

end QTangleFurtherChecks4

/-- Equivalence of tangle diagrams is an equivalence relation: reflexive (the identity map and
reparametrisation), symmetric (inverse reparametrisation, inverse horizontal map, `b⁻¹`) and
transitive (composites, `b' b`); two representatives of one diagram are equivalent.
Ours: a lemma on the printed notion; the source uses it without statement.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-tangle-diagram-2. -/
theorem TangleDiagram.equivalent_equivalence (X : TangleSkeleton) :
    Equivalence (TangleDiagram.Equivalent (X := X)) := by
  obtain ⟨R, hR⟩ : ∃ R : {T : Tangle X // T.IsInGeneralPosition} →
      {T : Tangle X // T.IsInGeneralPosition} → Prop, ∀ T T', R T T' ↔
      ∃ (σ : X.Reparam) (f : ℝ × ℝ → ℝ) (b : ℝ), 0 < b ∧ T'.1.height = b * T.1.height ∧
        ContDiff ℝ ∞ f ∧ (∀ x t, 0 < deriv (fun x => f (x, t)) x) ∧
        (∀ t, Function.Surjective fun x => f (x, t)) ∧
        ∀ p q, T'.1.projection (σ.toFun p) = (f (T.1.projection p), b * (T.1.projection p).2) ∧
          (T'.1.PassesOver (σ.toFun p) (σ.toFun q) ↔ T.1.PassesOver p q) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hE : ∀ D D', TangleDiagram.Equivalent D D' ↔
      ∃ T T', TangleDiagram.mk T = D ∧ TangleDiagram.mk T' = D' ∧ R T T' := by
    intro D D'
    simp only [hR]
    constructor
    · rintro ⟨T, T', σ, f, b, h1, h2, h⟩
      exact ⟨T, T', h1, h2, σ, f, b, h⟩
    · rintro ⟨T, T', h1, h2, σ, f, b, h⟩
      exact ⟨T, T', σ, f, b, h1, h2, h⟩
  have hsame : ∀ T T' : {T : Tangle X // T.IsInGeneralPosition}, T.1.SameDiagram T'.1 →
      R T T' := by
    rintro T T' ⟨hh, σ, hp, hc⟩
    refine (hR T T').2 ⟨σ, Prod.fst, 1, one_pos, by rw [hh, one_mul], contDiff_fst,
      fun x _ => by simp, fun _ => Function.surjective_id, fun p q => ⟨?_, hc p q⟩⟩
    rw [one_mul]
    exact congrFun hp p
  have hrefl : ∀ T, R T T := by
    intro T
    obtain ⟨ρ, hρ⟩ := QTangleFurtherChecks4.exists_reparam_id X
    exact hsame T T ⟨rfl, ρ, funext fun p => by rw [Function.comp_apply, hρ],
      fun p q => by rw [hρ, hρ]⟩
  have hsymm : ∀ T T', R T T' → R T' T := by
    intro T T' h
    obtain ⟨σ, f, b, hb, hh, hf, hm, hs, hpq⟩ := (hR T T').1 h
    obtain ⟨ρ, hρ⟩ := QTangleFurtherChecks4.exists_reparam_inv σ
    obtain ⟨g, hg, hgm, hgs, hgf⟩ := QTangleFurtherChecks4.exists_smooth_inverse_family f hf hm hs
    refine (hR T' T).2 ⟨ρ, fun p => g (p.1, p.2 / b), b⁻¹, inv_pos.2 hb, ?_,
      hg.comp (contDiff_fst.prodMk (contDiff_snd.div_const b)), fun y t => hgm y (t / b),
      fun t => hgs (t / b), fun p q => ⟨?_, ?_⟩⟩
    · rw [hh, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
    · have e := (hpq (ρ.toFun p) q).1
      rw [(hρ p).2] at e
      rw [e]
      simp only
      rw [mul_div_cancel_left₀ _ hb.ne', hgf, inv_mul_cancel_left₀ hb.ne']
    · have e := (hpq (ρ.toFun p) (ρ.toFun q)).2
      rw [(hρ p).2, (hρ q).2] at e
      exact e.symm
  have htrans : ∀ T₁ T₂ T₃, R T₁ T₂ → R T₂ T₃ → R T₁ T₃ := by
    intro T₁ T₂ T₃ h h'
    obtain ⟨σ, f, b, hb, hh, hf, hm, hs, hpq⟩ := (hR T₁ T₂).1 h
    obtain ⟨σ', f', b', hb', hh', hf', hm', hs', hpq'⟩ := (hR T₂ T₃).1 h'
    obtain ⟨ρ, hρ⟩ := QTangleFurtherChecks4.exists_reparam_comp σ σ'
    refine (hR T₁ T₃).2 ⟨ρ, fun p => f' (f p, b * p.2), b' * b, mul_pos hb' hb, ?_,
      hf'.comp (hf.prodMk (contDiff_const.mul contDiff_snd)),
      fun x t => ?_, fun t => (hs' (b * t)).comp (hs t),
      fun p q => ⟨?_, ?_⟩⟩
    · rw [hh', hh, mul_assoc]
    · have h1 : DifferentiableAt ℝ (fun x => f (x, t)) x :=
        ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
      have h2 : DifferentiableAt ℝ (fun y => f' (y, b * t)) (f (x, t)) :=
        ((hf'.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _
      show 0 < deriv ((fun y => f' (y, b * t)) ∘ fun x => f (x, t)) x
      rw [deriv_comp x h2 h1]
      exact mul_pos (hm' _ _) (hm x t)
    · rw [hρ, (hpq' (σ.toFun p) q).1, (hpq p q).1, mul_assoc]
    · rw [hρ, hρ, (hpq' (σ.toFun p) (σ.toFun q)).2, (hpq p q).2]
  have hmk : ∀ T T' : {T : Tangle X // T.IsInGeneralPosition},
      TangleDiagram.mk T = TangleDiagram.mk T' → R T T' := by
    intro T T' e
    have e' := Quot.eqvGen_exact e
    clear e
    induction e' with
    | rel _ _ h => exact hsame _ _ h
    | refl T => exact hrefl T
    | symm _ _ _ ih => exact hsymm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact htrans _ _ _ ih ih'
  refine ⟨fun D => ?_, fun {D D'} h => ?_, fun {D D' D''} h h' => ?_⟩
  · obtain ⟨T, hT⟩ := Quot.exists_rep D
    exact (hE D D).2 ⟨T, T, hT, hT, hrefl T⟩
  · obtain ⟨T, T', h1, h2, hr⟩ := (hE D D').1 h
    exact (hE D' D).2 ⟨T', T, h2, h1, hsymm T T' hr⟩
  · obtain ⟨T₁, T₂, h1, h2, hr⟩ := (hE D D').1 h
    obtain ⟨T₂', T₃, h2', h3, hr'⟩ := (hE D' D'').1 h'
    exact (hE D D'').2 ⟨T₁, T₃, h1, h3,
      htrans _ _ _ hr (htrans _ _ _ (hmk T₂ T₂' (h2.trans h2'.symm)) hr')⟩
