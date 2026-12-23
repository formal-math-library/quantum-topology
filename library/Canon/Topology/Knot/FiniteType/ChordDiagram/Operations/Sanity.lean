import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations

/-!
# Tests for components and operations on the skeleton of a tangle
-/

noncomputable section

/-! ### Parallel copies of the components -/

namespace ComplementaryLemmas

open unitInterval TangleSkeleton

/-- Two skeletons with the same numbers and, up to these equalities, the same ends are equal. -/
theorem skeleton_ext {X Y : TangleSkeleton} (hc : X.circles = Y.circles) (ha : X.arcs = Y.arcs)
    (ht : X.top = Y.top) (hb : X.bottom = Y.bottom)
    (h : ∀ s, Prod.map (Fin.cast ha) id (X.ends.symm s) =
      Y.ends.symm (Sum.map (Fin.cast ht) (Fin.cast hb) s)) : X = Y := by
  obtain ⟨c, a, t, b, e⟩ := X
  obtain ⟨c', a', t', b', e'⟩ := Y
  dsimp only at hc ha ht hb
  subst hc ha ht hb
  rw [show e = e' from Equiv.symm_bijective.injective (Equiv.ext fun s => by simpa using h s)]

/-- With one copy of every component the skeleton stays as it is. -/
theorem cabledSkeleton_one (X : TangleSkeleton) : cabledSkeleton X 1 = X := by
  have hv : ∀ {n : ℕ} (x : Σ _ : Fin n, Fin 1), (finSigmaFinEquiv x : ℕ) = x.1 := fun x => by
    rw [finSigmaFinEquiv_apply]
    simp
  have hk : ∀ {n : ℕ} (c : Fin (∑ _ : Fin n, 1)) (h : ∑ _ : Fin n, 1 = n),
      Fin.cast h c = (finSigmaFinEquiv.symm c).1 := fun c h => Fin.ext <| by
    conv_lhs => rw [← finSigmaFinEquiv.apply_symm_apply c]
    exact hv _
  refine skeleton_ext (by simp [cabledSkeleton]) (by simp [cabledSkeleton])
    (by simp [cabledSkeleton]) (by simp [cabledSkeleton]) ?_
  rintro (s | s)
  · refine Prod.ext (Fin.ext ((hv _).trans ?_)) ?_
    · exact congrArg (fun a => ((X.ends.symm (.inl a)).1 : ℕ)) (hk s _).symm
    · exact congrArg (fun a => (X.ends.symm (.inl a)).2) (hk s _).symm
  · refine Prod.ext (Fin.ext ((hv _).trans ?_)) ?_
    · exact congrArg (fun a => ((X.ends.symm (.inr a)).1 : ℕ)) (hk s _).symm
    · exact congrArg (fun a => (X.ends.symm (.inr a)).2) (hk s _).symm

/-- Parallel copies of vertical strands are vertical strands. -/
theorem cabledSkeleton_strands {n : ℕ} (m : (strands n).Component → ℕ) :
    cabledSkeleton (strands n) m = strands (∑ j, m (.inr j)) :=
  skeleton_ext rfl rfl rfl rfl fun s => by
    rcases s with s | s <;> exact Prod.ext (finSigmaFinEquiv.apply_symm_apply s) rfl

/-- The numbers of the copies of `x` and `y` compare as those of `x` and `y` do. -/
theorem cabledNumber_lt {n : ℕ} {m : Fin n → ℕ} {x y : Σ i, Fin (m i)} (h : x.1 < y.1) :
    finSigmaFinEquiv x < finSigmaFinEquiv y := by
  let f : ℕ → ℕ := fun i => if hi : i < n then m ⟨i, hi⟩ else 0
  have hf : ∀ z : Σ i, Fin (m i),
      (finSigmaFinEquiv z : ℕ) = ∑ i ∈ Finset.range z.1, f i + z.2 := fun z => by
    rw [finSigmaFinEquiv_apply, Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < n := i.2.trans z.1.2
    simp only [f, hi, ↓reduceDIte]
    rfl
  have h1 : f x.1 = m x.1 := dif_pos x.1.2
  have h2 : ∑ i ∈ Finset.range (x.1 + 1), f i ≤ ∑ i ∈ Finset.range y.1, f i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  rw [Finset.sum_range_succ, h1] at h2
  have h3 := x.2.2
  rw [Fin.lt_def, hf, hf]
  omega

/-- The boundary points of parallel copies keep the order of `X`: those on the top line lie over the
points of `X` on that line, in the order of the line, and each is an end of an arc that lies over
the arc of `X` ending there. So the ends of the copies of one arc are neighbours. -/
theorem exists_monotone_cabledSkeleton (X : TangleSkeleton) (m : X.Component → ℕ) :
    ∃ (f : Fin (cabledSkeleton X m).top → Fin X.top)
      (g : Fin (cabledSkeleton X m).arcs → Fin X.arcs), Monotone f ∧
        ∀ c, X.ends.symm (.inl (f c)) =
          Prod.map g id ((cabledSkeleton X m).ends.symm (.inl c)) := by
  refine ⟨fun c => (finSigmaFinEquiv.symm c).1, fun j => (finSigmaFinEquiv.symm j).1,
    fun c c' h => not_lt.1 fun h' => ?_, fun c => ?_⟩
  · have h1 := cabledNumber_lt h'
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    exact absurd h (not_le.2 h1)
  · obtain ⟨l, hl⟩ : ∃ l : Σ j, Fin (m (.inr j)),
        l.1 = (X.ends.symm (.inl (finSigmaFinEquiv.symm c).1)).1 ∧
          (cabledSkeleton X m).ends.symm (.inl c) =
            (finSigmaFinEquiv l, (X.ends.symm (.inl (finSigmaFinEquiv.symm c).1)).2) :=
      ⟨⟨_, _⟩, rfl, rfl⟩
    rw [hl.2]
    exact Prod.ext (hl.1.symm.trans (congrArg Sigma.fst (finSigmaFinEquiv.symm_apply_apply l)).symm)
      rfl

/-- Every point of parallel copies lies over one point of `X`, on one of the copies of the component
of that point. -/
theorem cabledPoint_bijective (X : TangleSkeleton) (m : X.Component → ℕ) :
    Function.Bijective fun x : Σ p : X.Point, Fin (m (X.component p)) =>
      cabledPoint X m x.1 x.2 := by
  constructor
  · rintro ⟨⟨i, z⟩ | ⟨j, t⟩, k⟩ ⟨⟨i', z'⟩ | ⟨j', t'⟩, k'⟩ h
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj h)
      cases finSigmaFinEquiv.injective h1
      rfl
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (Sum.inr.inj h)
      cases finSigmaFinEquiv.injective h1
      rfl
  · rintro (⟨c, z⟩ | ⟨c, t⟩)
    · obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      exact ⟨⟨.inl (i, z), k⟩, rfl⟩
    · obtain ⟨⟨j, k⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      exact ⟨⟨.inr (j, t), k⟩, rfl⟩

/-- The only component of a skeleton, taken out, is the whole skeleton, whichever way it runs. -/
theorem componentSkeleton_eq_self (X : TangleSkeleton) [Subsingleton X.Component]
    (C : X.Component) : X.componentSkeleton C = X := by
  rw [componentSkeleton, show Pi.single C 1 = (1 : X.Component → ℕ) from funext fun D => by
    rw [Subsingleton.elim D C, Pi.single_eq_same, Pi.one_apply]]
  exact cabledSkeleton_one X

/-- One of `n` vertical strands, taken out, is one vertical strand. -/
theorem componentSkeleton_strands {n : ℕ} (i : Fin n) :
    (strands n).componentSkeleton (.inr i) = strands 1 := by
  rw [componentSkeleton, cabledSkeleton_strands]
  congr 1
  simp [Pi.single_apply]

/-- The points of the component `C` are those of the skeleton of `C` alone. -/
theorem componentPoint_bijective (X : TangleSkeleton) (C : X.Component) :
    Function.Bijective (X.componentPoint C) := by
  obtain ⟨hi, hs⟩ := cabledPoint_bijective X (Pi.single C 1)
  refine ⟨fun p q h => Subtype.ext (Sigma.ext_iff.1 (@hi ⟨p, _⟩ ⟨q, _⟩ h)).1, fun q => ?_⟩
  obtain ⟨⟨p, k⟩, rfl⟩ := hs q
  have hp : X.component p = C := by
    by_contra h
    exact (Fin.cast (Pi.single_eq_of_ne (M := fun _ => ℕ) h 1) k).elim0
  refine ⟨⟨p, hp⟩, congrArg (cabledPoint X _ p) (Fin.ext ?_)⟩
  have := k.2.trans_eq (by rw [hp, Pi.single_eq_same])
  show 0 = (k : ℕ)
  omega

/-- Of `n` vertical strands one is doubled: the result is `n + 1` vertical strands, each of which
runs straight down. -/
theorem double_strands {n : ℕ} (i : Fin n) : (strands n).double (.inr i) = strands (n + 1) := by
  rw [double, cabledSkeleton_strands]
  congr 1
  simp [Pi.single_apply, Finset.sum_add_distrib]

/-- The strands of `strands n` stay in place when the strand `i` is doubled: those to its right move
on by one, and so does the second copy. -/
theorem doubleSection_strands {n : ℕ} (i j : Fin n) (b : Bool) (t : I) :
    ∃ k, (strands n).doubleSection (.inr i) b (.inr (j, t)) = .inr (k, t) ∧
      (k : ℕ) = j + if i < j ∨ b ∧ i = j then 1 else 0 := by
  have h : (∑ x : Fin j, if Fin.castLE j.2.le x = i then 1 else 0) = if i < j then 1 else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩] <;> simp [Fin.ext_iff]
    · refine Finset.sum_eq_zero fun x _ => if_neg fun hx => h ?_
      rw [← hx]
      exact x.2
  have hc : (strands n).component (.inr (j, t)) = .inr i ↔ i = j :=
    Sum.inr_injective.eq_iff.trans eq_comm
  refine ⟨_, rfl, ?_⟩
  rw [finSigmaFinEquiv_apply]
  simp only [Pi.add_apply, Pi.one_apply, Finset.sum_add_distrib, Pi.single_apply, Sum.inr.injEq, hc,
    Fin.sum_const, smul_eq_mul, mul_one]
  erw [h]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h.not_gt, h.ne']

end ComplementaryLemmas

namespace ChordOperationsSanity

open Set unitInterval Real TangleSkeleton ComplementaryLemmas

theorem reversePoint_arc (X : TangleSkeleton) (j : Fin X.arcs) (t : I) :
    X.reversePoint (.inr j) (.inr (j, t)) = .inr (j, σ t) := by
  simp [reversePoint]

theorem reversePoint_circle (X : TangleSkeleton) (i : Fin X.circles) (z : Circle) :
    X.reversePoint (.inl i) (.inl (i, z)) = .inl (i, z⁻¹) := by
  simp [reversePoint]

theorem reverse_ends (X : TangleSkeleton) (j : Fin X.arcs) (b : Bool) :
    (X.reverse (.inr j)).ends (j, b) = X.ends (j, !b) := by
  show X.ends (j, if (.inr j : X.Component) = .inr j then !b else b) = _
  simp

/-- The skeleton with a component doubled has one component more. -/
theorem double_components (X : TangleSkeleton) (C : X.Component) :
    (X.double C).circles + (X.double C).arcs = X.circles + X.arcs + 1 := by
  have h : ∑ D : X.Component, (1 + Pi.single C 1 : X.Component → ℕ) D = X.circles + X.arcs + 1 := by
    simp [Finset.sum_add_distrib]
  rwa [Fintype.sum_sum_type] at h

abbrev capSkeleton : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 2
  bottom := 0
  ends := (Equiv.uniqueProd Bool (Fin 1)).trans
    (finTwoEquiv.symm.trans (Equiv.sumEmpty (Fin 2) (Fin 0)).symm)

theorem componentSkeleton_cap : (capSkeleton.componentSkeleton (.inr 0)).top = 2 ∧
    (capSkeleton.componentSkeleton (.inr 0)).bottom = 0 := by
  decide

/-- The arc `cap`, with both ends on the top line, doubled: the first copy runs from the first point
to the last, the second copy lies inside it. -/
theorem _root_.ComplementaryLemmas.double_cap : let Y := capSkeleton.double (.inr 0)
    Y.ends (⟨0, by decide⟩, false) = .inl ⟨0, by decide⟩ ∧
      Y.ends (⟨1, by decide⟩, false) = .inl ⟨1, by decide⟩ ∧
      Y.ends (⟨1, by decide⟩, true) = .inl ⟨2, by decide⟩ ∧
      Y.ends (⟨0, by decide⟩, true) = .inl ⟨3, by decide⟩ := by
  decide

/-- The two copies of `C` are different, the rest of the skeleton is there once. -/
theorem doubleSection_eq_iff (X : TangleSkeleton) (C : X.Component) (p : X.Point) :
    X.doubleSection C true p = X.doubleSection C false p ↔ X.component p ≠ C := by
  have h := (cabledPoint_bijective X (1 + Pi.single C 1)).1
  constructor
  · intro he hp
    have h1 := congrArg (fun x => (x.2 : ℕ)) (@h ⟨p, _⟩ ⟨p, _⟩ he)
    simp [hp] at h1
  · intro hp
    exact congrArg (cabledPoint X _ p) (Fin.ext (by simp [hp]))

theorem connectedSumPoint_cut (X Y : TangleSkeleton) (C : Fin X.circles) (C' : Fin Y.circles)
    (z₀ z₀' : Circle) : X.connectedSumPoint Y C C' z₀ z₀' (.inl (.inl (C, z₀))) =
      ((X.eraseCircle C).disjUnionEquiv Y).symm (.inr (.inl (C', z₀'))) := by
  simp [connectedSumPoint, toIcoMod_apply_left]

theorem connectedSumPoint_other (X Y : TangleSkeleton) (C : Fin X.circles) (C' : Fin Y.circles)
    (z₀ z₀' : Circle) : X.connectedSumPoint Y C C' z₀ z₀' (.inr (.inl (C', z₀'))) =
      ((X.eraseCircle C).disjUnionEquiv Y).symm (.inr (.inl (C', z₀' * Circle.exp π))) := by
  simp [connectedSumPoint, toIcoMod_apply_left]

lemma circleExp_pi_div_two_ne_one : Circle.exp (π / 2) ≠ 1 := by
  rw [Ne, Circle.exp_eq_one]
  rintro ⟨m, hm⟩
  have : ((4 * m - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
  rcases mul_eq_zero.1 this with h | h
  · have := Int.cast_eq_zero.1 h; omega
  · exact pi_ne_zero h

lemma circleExp_pi_ne_one : Circle.exp π ≠ 1 := by
  rw [Ne, Circle.exp_eq_one]
  rintro ⟨m, hm⟩
  have : ((2 * m - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
  rcases mul_eq_zero.1 this with h | h
  · have := Int.cast_eq_zero.1 h; omega
  · exact pi_ne_zero h

lemma connectedSumPoint_angle (X Y : TangleSkeleton) (C : Fin X.circles) (C' : Fin Y.circles)
    (z₀ z₀' : Circle) (t : ℝ) (h0 : 0 ≤ t) (hπ : t ≤ π) :
    X.connectedSumPoint Y C C' z₀ z₀' (.inl (.inl (C, z₀ * Circle.exp t))) =
      ((X.eraseCircle C).disjUnionEquiv Y).symm (.inr (.inl (C', z₀' * Circle.exp (t / 2)))) := by
  have ha : Complex.arg (Complex.exp (t * Complex.I)) = t := by
    rw [← Circle.coe_exp]; exact Circle.arg_exp (by linarith [pi_pos]) hπ
  simp [connectedSumPoint, ha, (toIcoMod_eq_self two_pi_pos).2 ⟨h0, by linarith [pi_pos]⟩]

theorem connectedSumPointAlong_inl (X Y : TangleSkeleton) (C : Fin X.circles)
    (C' : Fin Y.circles) (z₀ z₀' : Circle) :
    X.connectedSumPointAlong Y C z₀ (.inl (C', z₀')) = X.connectedSumPoint Y C C' z₀ z₀' :=
  rfl

theorem connectedSumArcPoint_cut (X Y : TangleSkeleton) (C : Fin X.circles) (C' : Fin Y.arcs)
    (z₀ : Circle) (t₀ : I) : X.connectedSumArcPoint Y C C' z₀ t₀ (.inl (.inl (C, z₀))) =
      ((X.eraseCircle C).disjUnionEquiv Y).symm (.inr (.inr (C', ⟨(t₀ : ℝ) / 2,
        ⟨by linarith [t₀.2.1], by linarith [t₀.2.2]⟩⟩))) := by
  simp only [connectedSumArcPoint, dite_true, div_self', Circle.coe_one, Complex.arg_one,
    toIcoMod_apply_left, zero_div, add_zero]

theorem connectedSumArcPoint_angle (X Y : TangleSkeleton) (C : Fin X.circles) (C' : Fin Y.arcs)
    (z₀ : Circle) (t₀ : I) :
    X.connectedSumArcPoint Y C C' z₀ t₀ (.inl (.inl (C, z₀ * Circle.exp (π / 2)))) =
      ((X.eraseCircle C).disjUnionEquiv Y).symm (.inr (.inr (C', ⟨(t₀ : ℝ) / 2 + 1 / 8,
        ⟨by linarith [t₀.2.1], by linarith [t₀.2.2]⟩⟩))) := by
  have hπ := pi_pos
  have ha : Complex.arg ((z₀ * Circle.exp (π / 2) / z₀ : Circle) : ℂ) = π / 2 := by
    rw [mul_div_cancel_left]; exact Circle.arg_exp (by linarith) (by linarith)
  have hm : toIcoMod two_pi_pos 0 (Complex.arg ((z₀ * Circle.exp (π / 2) / z₀ : Circle) : ℂ)) =
      π / 2 := by
    rw [ha]; exact (toIcoMod_eq_self two_pi_pos).2 ⟨by linarith, by linarith⟩
  have h8 : π / 2 / (4 * π) = 1 / 8 := by field_simp; ring
  simp only [connectedSumArcPoint, dite_true, hm, h8]

theorem connectedSumArcPoint_ends (X Y : TangleSkeleton) (C : Fin X.circles) (C' : Fin Y.arcs)
    (z₀ : Circle) (t₀ : I) (ht : (t₀ : ℝ) < 1) :
    X.connectedSumArcPoint Y C C' z₀ t₀ (.inr (.inr (C', 0))) =
        ((X.eraseCircle C).disjUnionEquiv Y).symm (.inr (.inr (C', 0))) ∧
      X.connectedSumArcPoint Y C C' z₀ t₀ (.inr (.inr (C', 1))) =
        ((X.eraseCircle C).disjUnionEquiv Y).symm (.inr (.inr (C', 1))) := by
  have h0 : (0 : I) ≤ t₀ := t₀.2.1
  have h1 : ¬ (1 : I) ≤ t₀ := fun h => absurd (show (1 : ℝ) ≤ t₀ from h) (not_le.2 ht)
  refine ⟨?_, ?_⟩
  · simp only [connectedSumArcPoint, if_true, if_pos h0]
    congr 4; ext; simp only [Set.Icc.coe_zero, zero_div]
  · simp only [connectedSumArcPoint, if_true, if_neg h1]
    congr 4; ext; simp only [Set.Icc.coe_one]; norm_num

theorem strands_ends {n : ℕ} (j : Fin n) :
    (strands n).ends (j, false) = .inl j ∧ (strands n).ends (j, true) = .inr j :=
  ⟨rfl, rfl⟩

theorem stackPoint_upper {n : ℕ} (j : Fin n) (t : I) :
    Sum.elim (fun _ => (0 : ℝ)) (fun q => (q.2 : ℝ))
      (stackPoint false (.inr (j, t) : (strands n).Point)) = t / 2 := by
  simp [stackPoint]

theorem stackPoint_lower {n : ℕ} (j : Fin n) (t : I) :
    Sum.elim (fun _ => (0 : ℝ)) (fun q => (q.2 : ℝ))
      (stackPoint true (.inr (j, t) : (strands n).Point)) = (1 + t) / 2 := by
  simp [stackPoint]

/-- The skeleton `strands 1` is the skeleton of one straight vertical line run downward, the
skeleton of the tangle `Tangle.signedStrands [-1]`. -/
theorem strands_one_eq_signedStrands : strands 1 = TangleSkeleton.signedStrands [-1] := by
  show TangleSkeleton.mk 0 1 1 1 _ = TangleSkeleton.mk 0 1 1 1 _
  refine congrArg (TangleSkeleton.mk 0 1 1 1) (Equiv.ext ?_)
  rintro ⟨k, b⟩
  fin_cases k
  cases b <;> rfl

/-- The skeleton `strands 2` is the skeleton of two straight vertical lines run downward, the
skeleton of the tangle `Tangle.signedStrands [-1, -1]`. -/
theorem strands_two_eq_signedStrands : strands 2 = TangleSkeleton.signedStrands [-1, -1] := by
  show TangleSkeleton.mk 0 2 2 2 _ = TangleSkeleton.mk 0 2 2 2 _
  refine congrArg (TangleSkeleton.mk 0 2 2 2) (Equiv.ext ?_)
  rintro ⟨k, b⟩
  fin_cases k <;> cases b <;> rfl

/-- The skeleton `strands 1` is not the skeleton of a vertical line run upward. -/
theorem strands_one_ne_signedStrands : strands 1 ≠ TangleSkeleton.signedStrands [1] := by
  intro h
  have h1 : ∀ j : Fin (strands 1).arcs, ((strands 1).ends (j, false)).isLeft = true :=
    fun _ => rfl
  rw [h] at h1
  exact absurd (h1 ⟨0, Nat.one_pos⟩) (by decide)

/-- Reversing the strand of `strands 1` gives the skeleton of a vertical line run upward. -/
theorem strands_one_reverse :
    (strands 1).reverse (.inr ⟨0, Nat.one_pos⟩) = TangleSkeleton.signedStrands [1] := by
  show TangleSkeleton.mk 0 1 1 1 _ = TangleSkeleton.mk 0 1 1 1 _
  refine congrArg (TangleSkeleton.mk 0 1 1 1) (Equiv.ext ?_)
  rintro ⟨k, b⟩
  fin_cases k
  cases b <;> rfl

/-- A tangle on the skeleton `strands 2`: the two straight vertical lines at `x = 1` and
`x = 2`, each run downward from the height `1` to the height `0`. -/
theorem exists_tangle_strands_two :
    ∃ T : Tangle (strands 2), ∀ (j : Fin (strands 2).arcs) (t : ℝ),
      T.arc j t = !₂[(j : ℝ) + 1, 0, 1 - t] := by
  rw [strands_two_eq_signedStrands]
  refine ⟨Tangle.signedStrands [-1, -1] 1 one_pos, fun j t => ?_⟩
  have hj : ([-1, -1] : List ℤˣ).get j ≠ 1 := by
    fin_cases j <;> decide
  show !₂[((j : ℕ) : ℝ) + 1, 0,
    if ([-1, -1] : List ℤˣ).get j = 1 then 1 * t else 1 * (1 - t)] = _
  rw [if_neg hj, one_mul]

/-- The skeleton of no strands has no points. -/
theorem isEmpty_strands_zero_point : IsEmpty (strands 0).Point :=
  ⟨fun p => p.elim (fun q => q.1.elim0) fun q => q.1.elim0⟩

/-- The skeleton `strands n` has `n` components, all of them arcs. -/
theorem card_strands_component (n : ℕ) : Fintype.card (strands n).Component = n := by
  simp [strands]

/-! ### The component of a point -/

/-- A point of the `i`-th circle lies on the circle component `i`. -/
theorem component_circle (X : TangleSkeleton) (i : Fin X.circles) (z : Circle) :
    X.component (.inl (i, z)) = .inl i :=
  rfl

/-- A point of the `j`-th arc lies on the arc component `j`. -/
theorem component_arc (X : TangleSkeleton) (j : Fin X.arcs) (t : I) :
    X.component (.inr (j, t)) = .inr j :=
  rfl

/-- Every component has a point. -/
theorem surjective_component (X : TangleSkeleton) : Function.Surjective X.component := by
  rintro (i | j)
  · exact ⟨.inl (i, 1), rfl⟩
  · exact ⟨.inr (j, 0), rfl⟩

/-- Two points of the skeleton lie on the same component exactly when a path in the skeleton
joins them. -/
theorem component_eq_iff_joined (X : TangleSkeleton) (p q : X.Point) :
    X.component p = X.component q ↔ Joined p q := by
  constructor
  · intro h
    rcases p with ⟨i, z⟩ | ⟨j, s⟩ <;> rcases q with ⟨i', w⟩ | ⟨j', t⟩
    · obtain rfl : i = i' := Sum.inl.inj h
      exact (PathConnectedSpace.joined z w).map (f := fun u => (Sum.inl (i, u) : X.Point))
        (by fun_prop)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · obtain rfl : j = j' := Sum.inr.inj h
      have hst : Joined s t :=
        (joinedIn_iff_joined s.2 t.2).1 ((convex_Icc (0 : ℝ) 1).isPathConnected
          ⟨0, by simp⟩ |>.joinedIn _ s.2 _ t.2)
      exact hst.map (f := fun u => (Sum.inr (j, u) : X.Point)) (by fun_prop)
  · rintro ⟨γ⟩
    have hc : Continuous (X.component ∘ γ) :=
      (Continuous.sumMap continuous_fst continuous_fst).comp γ.continuous
    have := PreconnectedSpace.constant (Y := X.Component) inferInstance hc (x := 0) (y := 1)
    simpa using this

end ChordOperationsSanity
