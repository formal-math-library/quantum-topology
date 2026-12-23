/-
Tests of `TangleB.IsReparam`: renumbering the components, moving the base point of a closed
curve, and every orientation-preserving change of parameters give reparametrisations, with a
strand run at two different speeds as an example; a strand and the same strand run backwards are
not reparametrisations of each other, although their images agree; the relation is an equivalence
and keeps the box, the image and the words of signs; two tangles are reparametrisations of each
other exactly when their boxes and their images with the directions of travel agree, and tangles
with the same image are so after some components are run backwards.
-/
import Canon.Tangle.Reparam
import Canon.Tangle.EndWord
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.Reparam

namespace TangleB.ReparamSanity

open Set
open scoped ContDiff

variable {a c : ℕ}

/-! ### Reparametrisations -/

/-- Every tangle is a reparametrisation of itself. -/
theorem isReparam_refl (T : TangleB a c) : T.IsReparam T :=
  IsReparam.refl T

/-- Renumbering the arcs and the closed curves gives a reparametrisation; only the values of the
arcs on `[0, 1]` matter. -/
theorem isReparam_relabel (T T' : TangleB a c) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c))
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc (σ i) t = T.arc i t)
    (hcirc : ∀ j t, T'.circle (τ j) t = T.circle j t) : T.IsReparam T' :=
  ⟨σ, τ, fun _ t => t, fun _ t => t, IsReparamVia.of_forall hw hh
    (fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t ht => harc i t ht⟩)
    (fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun t => hcirc j t⟩)⟩

/-- Two vertical strands run downwards, at `x = 1` and `x = 2`, listed in either order: the two
tangles are reparametrisations of each other. -/
theorem exists_isReparam_swap :
    ∃ T T' : TangleB 2 0, T.width = 3 ∧ T'.width = 3 ∧ T.height = 1 ∧ T'.height = 1 ∧
      (∀ t, T.arc 0 t = ((1 : ℝ), (0 : ℝ), 1 - t)) ∧ (∀ t, T.arc 1 t = ((2 : ℝ), (0 : ℝ), 1 - t)) ∧
      (∀ t, T'.arc 0 t = ((2 : ℝ), (0 : ℝ), 1 - t)) ∧
      (∀ t, T'.arc 1 t = ((1 : ℝ), (0 : ℝ), 1 - t)) ∧ T.IsReparam T' := by
  have hp : Function.Injective ![(1 : ℝ), 2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hp' : Function.Injective ![(2 : ℝ), 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hpw : ∀ i, ![(1 : ℝ), 2] i ∈ Ioo (0 : ℝ) 3 := by
    intro i
    fin_cases i <;> constructor <;> norm_num
  have hpw' : ∀ i, ![(2 : ℝ), 1] i ∈ Ioo (0 : ℝ) 3 := by
    intro i
    fin_cases i <;> constructor <;> norm_num
  refine ⟨signedStrands 3 1 (by norm_num) one_pos ![(1 : ℝ), 2] ![true, true] hp hpw,
    signedStrands 3 1 (by norm_num) one_pos ![(2 : ℝ), 1] ![true, true] hp' hpw', rfl, rfl, rfl,
    rfl, fun t => by simp [signedStrands, Curve.strand],
    fun t => by simp [signedStrands, Curve.strand], fun t => by simp [signedStrands, Curve.strand],
    fun t => by simp [signedStrands, Curve.strand], ?_⟩
  refine isReparam_relabel _ _ (Equiv.swap 0 1) (Equiv.refl _) rfl rfl (fun i t _ => ?_)
    (fun j => j.elim0)
  fin_cases i <;> simp [signedStrands]

/-- Moving the base points of the closed curves gives a reparametrisation. -/
theorem isReparam_of_shift (T T' : TangleB a c) (s : Fin c → ℝ) (hw : T.width = T'.width)
    (hh : T.height = T'.height) (harc : ∀ i t, T'.arc i t = T.arc i t)
    (hcirc : ∀ j t, T'.circle j t = T.circle j (t + s j)) : T.IsReparam T' :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun j t => t + s j, IsReparamVia.of_forall hw hh
    (fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => harc i t⟩)
    (fun j => ⟨⟨contDiff_id.add contDiff_const, fun t => by simp,
      fun y => ⟨y - s j, by simp⟩⟩, fun t => by ring, fun t => hcirc j t⟩)⟩

/-- Every orientation-preserving change of parameters of a tangle yields a tangle that is a
reparametrisation of it: renumber the components, compose each arc with a smooth map of the line
that fixes `0` and `1` and has positive derivative on `[0, 1]`, and compose each closed curve
with a smooth map of the line that has positive derivative and commutes with `t ↦ t + 1`. -/
theorem exists_isReparam_comp (T : TangleB a c) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c))
    (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφ' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (φ i) t) (hφ0 : ∀ i, φ i 0 = 0)
    (hφ1 : ∀ i, φ i 1 = 1) (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψ' : ∀ j t, 0 < deriv (ψ j) t)
    (hψ1 : ∀ j t, ψ j (t + 1) = ψ j t + 1) :
    ∃ T' : TangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc (σ i) t = T.arc i (φ i t)) ∧
      (∀ j t, T'.circle (τ j) t = T.circle j (ψ j t)) ∧ T.IsReparam T' := by
  have hg : ∀ i, ∃ g : ℝ → ℝ, IsIncrDiffeo g ∧ EqOn g (φ i) (Icc 0 1) := fun i =>
    IsIncrDiffeo.exists_extension zero_le_one isOpen_univ (subset_univ _) (hφ i).contDiffOn
      (hφ' i)
  choose g hg hgφ using hg
  have hsurj : ∀ j, Function.Surjective (ψ j) := by
    intro j y
    have hn : ∀ n : ℕ, ψ j n = ψ j 0 + n ∧ ψ j (-(n : ℝ)) = ψ j 0 - n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine ⟨by rw [Nat.cast_succ, hψ1, ih.1]; ring, ?_⟩
        have h := hψ1 j (-((n + 1 : ℕ) : ℝ))
        have e : -((n + 1 : ℕ) : ℝ) + 1 = -(n : ℝ) := by push_cast; ring
        rw [e, ih.2] at h
        push_cast at h ⊢
        linarith
    obtain ⟨n, hn1⟩ := exists_nat_ge (|y - ψ j 0|)
    have hle : ψ j (-(n : ℝ)) ≤ y := by
      rw [(hn n).2]
      linarith [neg_abs_le (y - ψ j 0)]
    have hge : y ≤ ψ j n := by
      rw [(hn n).1]
      linarith [le_abs_self (y - ψ j 0)]
    have hab : -(n : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hab (hψ j).continuous.continuousOn ⟨hle, hge⟩
    exact ⟨t, ht⟩
  have hT : T.IsReparamOf T.width T.height
      (fun k t => T.arc (σ.symm k) (φ (σ.symm k) t))
      (fun l t => T.circle (τ.symm l) (ψ (τ.symm l) t)) :=
    ⟨σ, τ, g, ψ, rfl, rfl,
      fun i => ⟨hg i, by rw [hgφ i (left_mem_Icc.2 zero_le_one), hφ0],
        by rw [hgφ i (right_mem_Icc.2 zero_le_one), hφ1], fun t ht => by simp [hgφ i ht]⟩,
      fun j => ⟨⟨hψ j, hψ' j, hsurj j⟩, hψ1 j, fun t => by simp⟩⟩
  have harc : ∀ k, ContDiff ℝ ∞ fun t => T.arc (σ.symm k) (φ (σ.symm k) t) :=
    fun k => (T.arc_contDiff _).comp (hφ _)
  exact ⟨mkOfReparam T.width T.height _ _ harc ⟨T, hT⟩, rfl, rfl,
    fun i t => by simp [mkOfReparam], fun j t => by simp [mkOfReparam],
    isReparam_mkOfReparam harc ⟨T, hT⟩ hT⟩

/-- The vertical strand at `x = 1` run downwards at constant speed, and the same strand run
downwards with the parameter `(t + t ^ 2) / 2`, are reparametrisations of each other. -/
theorem exists_isReparam_strand :
    ∃ T T' : TangleB 1 0, T.width = 2 ∧ T'.width = 2 ∧ T.height = 1 ∧ T'.height = 1 ∧
      (∀ t, T.arc 0 t = ((1 : ℝ), (0 : ℝ), 1 - t)) ∧
      (∀ t, T'.arc 0 t = ((1 : ℝ), (0 : ℝ), 1 - (t + t ^ 2) / 2)) ∧ T.IsReparam T' := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t + t ^ 2) / 2) ((1 + 2 * t) / 2) t := by
    intro t
    have h := ((hasDerivAt_id t).add (hasDerivAt_pow 2 t)).div_const 2
    simpa using h
  obtain ⟨T', hw, hh, harc, -, hT'⟩ := exists_isReparam_comp
    (segment 2 1 1 true one_pos one_pos one_lt_two) (Equiv.refl _) (Equiv.refl _)
    (fun _ t => (t + t ^ 2) / 2) (fun j => j.elim0)
    (fun _ => (contDiff_id.add (contDiff_id.pow 2)).div_const 2)
    (fun _ t ht => by rw [(hd t).deriv]; linarith [ht.1]) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  refine ⟨_, T', rfl, hw, rfl, hh, fun t => by simp [segment, Curve.strand], fun t => ?_, hT'⟩
  have h := harc 0 t
  simp only [Equiv.refl_apply] at h
  rw [h]
  simp [segment, Curve.strand]

/-- The unit circle about `(2, 0, 2)` and the same circle started a quarter of a turn later are
reparametrisations of each other. -/
theorem exists_isReparam_circle_shift :
    ∃ T T' : TangleB 0 1, T.width = 4 ∧ T'.width = 4 ∧ T.height = 4 ∧ T'.height = 4 ∧
      (∀ t, T.circle 0 t =
        (2 + Real.cos (2 * Real.pi * t), (0 : ℝ), 2 + Real.sin (2 * Real.pi * t))) ∧
      (∀ t, T'.circle 0 t =
        (2 - Real.sin (2 * Real.pi * t), (0 : ℝ), 2 + Real.cos (2 * Real.pi * t))) ∧
      T.IsReparam T' := by
  obtain ⟨T', hw, hh, -, hcirc, hT'⟩ := exists_isReparam_comp
    (roundCircle 4 4 2 2 1 one_pos one_lt_two (by norm_num) one_lt_two (by norm_num))
    (Equiv.refl _) (Equiv.refl _) (fun i => i.elim0) (fun _ t => t + 1 / 4) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun _ => contDiff_id.add contDiff_const) (fun _ t => by simp) (fun _ t => by ring)
  refine ⟨_, T', rfl, hw, rfl, hh, fun t => by simp [roundCircle, Curve.circle], fun t => ?_, hT'⟩
  have h := hcirc 0 t
  have e : 2 * Real.pi * (t + 1 / 4) = 2 * Real.pi * t + Real.pi / 2 := by ring
  simp only [Equiv.refl_apply, roundCircle, Curve.circle, e, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two] at h
  rw [h]
  simp [sub_eq_add_neg]

/-! ### Tangles that are not reparametrisations of each other -/

/-- Running every arc backwards never gives a reparametrisation, when there is an arc. -/
theorem not_isReparam_reverse (T T' : TangleB (a + 1) c) (h : ∀ i t, T'.arc i t = T.arc i (1 - t)) :
    ¬ T.IsReparam T' := by
  rintro ⟨σ, τ, φ, ψ, hvia⟩
  have h1 := hvia.arc_eq 0 (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [hvia.arc_zero, h, sub_zero] at h1
  have h2 := T.arc_injective _ _ 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ h1
  exact one_ne_zero h2.2

/-- The vertical strand at `x = 1` run downwards and the same strand run upwards have the same
image, but they are not reparametrisations of each other. -/
theorem exists_not_isReparam_reverse :
    ∃ T T' : TangleB 1 0, T.width = 2 ∧ T'.width = 2 ∧ T.height = 1 ∧ T'.height = 1 ∧
      (∀ t, T.arc 0 t = ((1 : ℝ), (0 : ℝ), 1 - t)) ∧ (∀ t, T'.arc 0 t = ((1 : ℝ), (0 : ℝ), t)) ∧
      T.carrier = T'.carrier ∧ ¬ T.IsReparam T' := by
  have harc : ∀ (i : Fin 1) t, (segment 2 1 1 false one_pos one_pos one_lt_two).arc i t =
      (segment 2 1 1 true one_pos one_pos one_lt_two).arc i (1 - t) := fun i t => by
    simp [segment, Curve.strand]
  refine ⟨segment 2 1 1 true one_pos one_pos one_lt_two,
    segment 2 1 1 false one_pos one_pos one_lt_two, rfl, rfl, rfl, rfl,
    fun t => by simp [segment, Curve.strand], fun t => by simp [segment, Curve.strand], ?_,
    not_isReparam_reverse _ _ harc⟩
  have hrange : ∀ i : Fin 1, (segment 2 1 1 false one_pos one_pos one_lt_two).arc i '' Icc 0 1 =
      (segment 2 1 1 true one_pos one_pos one_lt_two).arc i '' Icc 0 1 := by
    intro i
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [harc i t]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [harc i (1 - t)]; simp⟩
  simp only [carrier, hrange, iUnion_of_empty]

/-! ### Properties -/

/-- Being reparametrisations of each other is an equivalence relation. -/
theorem isReparam_equivalence : Equivalence (IsReparam (a := a) (c := c)) :=
  TangleB.isReparam_equivalence

/-- A reparametrisation lies in the same box. -/
theorem box_eq_of_isReparam (T T' : TangleB a c) (h : T.IsReparam T') :
    T.width = T'.width ∧ T.height = T'.height :=
  ⟨h.width_eq, h.height_eq⟩

/-- A reparametrisation has the same image. -/
theorem carrier_eq_of_isReparam (T T' : TangleB a c) (h : T.IsReparam T') :
    T.carrier = T'.carrier :=
  h.carrier_eq

/-- A reparametrisation has the same words of signs: the changes of parameter keep the
directions of the arcs. -/
theorem words_eq_of_isReparam (T T' : TangleB a c) (h : T.IsReparam T') :
    T.topWord = T'.topWord ∧ T.botWord = T'.botWord :=
  ⟨h.topWord_eq, h.botWord_eq⟩

/-! ### Oriented and unoriented tangles -/

/-- Two tangles are reparametrisations of each other exactly when they lie in the same box and
have the same image with directions: the same set of pairs of a point of the tangle and a positive
multiple of the velocity there. So the relation identifies exactly the parametrised tangles that
are the same oriented tangle. -/
theorem isReparam_iff_oriented_image_eq (T T' : TangleB a c) :
    T.IsReparam T' ↔ T.width = T'.width ∧ T.height = T'.height ∧
      ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ k : ℝ, 0 < k ∧ q = (T.arc i t, k • deriv (T.arc i) t)} ∪
          {q | ∃ j, ∃ t : ℝ, ∃ k : ℝ, 0 < k ∧ q = (T.circle j t, k • deriv (T.circle j) t)} :
        Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ k : ℝ, 0 < k ∧ q = (T'.arc i t, k • deriv (T'.arc i) t)} ∪
        {q | ∃ j, ∃ t : ℝ, ∃ k : ℝ, 0 < k ∧ q = (T'.circle j t, k • deriv (T'.circle j) t)} :=
  TangleB.isReparam_iff_orientedCarrier_eq

/-- Two tangles in one box have the same image exactly when the second is a reparametrisation of
the first with some of its arcs and closed curves run backwards: an unoriented tangle is an
oriented tangle up to reversing components. -/
theorem carrier_eq_iff_exists_isReparam (T T' : TangleB a c) (hw : T.width = T'.width)
    (hh : T.height = T'.height) :
    T.carrier = T'.carrier ↔ ∃ (s : Fin a → Bool) (r : Fin c → Bool) (T'' : TangleB a c),
      (∀ i t, T''.arc i t = T.arc i (if s i then 1 - t else t)) ∧
      (∀ j t, T''.circle j t = T.circle j (if r j then -t else t)) ∧ T''.IsReparam T' := by
  constructor
  · intro h
    obtain ⟨s, r, hsr⟩ := exists_isReparam_reverse_of_carrier_eq hw hh h
    exact ⟨s, r, T.reverse s r, fun _ _ => rfl, fun _ _ => rfl, hsr⟩
  · rintro ⟨s, r, T'', harc, hcirc, h⟩
    have e : T''.carrier = (T.reverse s r).carrier := by
      have h1 : T''.arc = (T.reverse s r).arc := funext fun i => funext fun t => harc i t
      have h2 : T''.circle = (T.reverse s r).circle := funext fun j => funext fun t => hcirc j t
      simp only [carrier, h1, h2]
    rw [← h.carrier_eq, e, carrier_reverse]

end TangleB.ReparamSanity
