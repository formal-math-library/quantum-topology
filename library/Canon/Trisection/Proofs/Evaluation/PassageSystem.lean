/-
The weighted value of a link from a complete system of passages at its double points.
-/
import Canon.Trisection.Proofs.Evaluation.LinkPassages
import Canon.Trisection.Proofs.Evaluation.PlumbedLink
import Canon.Bridge.Proofs.Hennings.TurnedLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedTransport
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence

/-!
# Complete systems of passages

A system of passages of a link with immersed shadow names, for finitely many crossings, an upper
and a lower parameter in given windows of one period of each component, such that the shadows
meet nowhere else and cross transversally there.  Then the link is in general position, and after
a rotation about the vertical axis its height is too.  So its weighted value with the blackboard
framing is the bead value of the lists of the passages.

## Main definitions

* `HandleCalculus.HasPassageSystem`: the passages are all the double points.
* `HandleCalculus.rotatedLink`: a link rotated about the vertical axis.

## Main results

* `HandleCalculus.weightedValue_eq_of_isIsotopicVia`: invariance of the weighted value.
* `HandleCalculus.HasPassageSystem.weightedValue_eq_gaussValue`: the value of such a link.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open Function (comp_def uncurry)
open scoped TensorProduct ContDiff Real

namespace HandleCalculus

open Canon

universe u v w

section Isotopy

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- Framed links isotopic with the numbers of their components have one weighted value. -/
theorem weightedValue_eq_of_isIsotopicVia {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e) {ι : Type*}
    [Fintype ι] (col : ι → C) (w : Fin G.numComponents → ι → k) :
    RibbonValue.weightedValue k F col (w ∘ e) = RibbonValue.weightedValue k G col w := by
  obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
  rw [RibbonValue.weightedValue_eq_sum_eval F hd col (w ∘ e),
    RibbonValue.weightedValue_eq_sum_eval G (hd.colourStrands_of_isIsotopicVia h) col w]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)) _ _ fun f => congrArg₂ (· * ·) ?_ ?_
  · exact Fintype.prod_equiv e _ _ fun i => by simp
  · rw [SlicedTangle.eval_colourStrands]
    have hf : (fun i => (col ∘ (e.arrowCongr (Equiv.refl ι)) f) (e i)) = col ∘ f :=
      funext fun i => congrArg (fun j => col (f j)) (e.symm_apply_apply i)
    rw [hf]

end Isotopy

/-- The passages `pass` of the crossings `C`, `true` above, are all the double points of the link,
each once in the windows `(r i, r i + 1]`, with the signs `ε`. -/
structure HasPassageSystem (L : Canon.Link) {C : Type*}
    (pass : C × Bool → Fin L.numComponents × ℝ) (r : Fin L.numComponents → ℝ) (ε : C → Bool) :
    Prop where
  injective : Function.Injective pass
  mem_window : ∀ x, (pass x).2 ∈ Ioc (r (pass x).1) (r (pass x).1 + 1)
  meet : ∀ c, L.shadow (pass (c, true)).1 (pass (c, true)).2 =
    L.shadow (pass (c, false)).1 (pass (c, false)).2
  under_lt_over : ∀ c, L.curve (pass (c, false)).1 (pass (c, false)).2 2 <
    L.curve (pass (c, true)).1 (pass (c, true)).2 2
  planeCross_ne : ∀ c, Canon.Link.planeCross
    (deriv (L.shadow (pass (c, true)).1) (pass (c, true)).2)
    (deriv (L.shadow (pass (c, false)).1) (pass (c, false)).2) ≠ 0
  sign_eq : ∀ c, ε c = decide (0 < Canon.Link.planeCross
    (deriv (L.shadow (pass (c, true)).1) (pass (c, true)).2)
    (deriv (L.shadow (pass (c, false)).1) (pass (c, false)).2))
  complete : ∀ i j s t, L.shadow i s = L.shadow j t →
    (i = j ∧ ∃ z : ℤ, t = s + z) ∨ ∃ c o, (pass (c, o)).1 = i ∧ (pass (c, !o)).1 = j ∧
      (∃ z : ℤ, s = (pass (c, o)).2 + z) ∧ ∃ z : ℤ, t = (pass (c, !o)).2 + z

/-- The link rotated by `α` about the vertical axis. -/
abbrev rotatedLink (L : Canon.Link) (α : ℝ) : Canon.Link where
  numComponents := L.numComponents
  curve i t := Knot.turnRot α 0 (L.curve i t)
  smooth i := (Knot.turnRot α 0).contDiff.comp (L.smooth i)
  periodic i := (L.periodic i).comp _
  deriv_ne_zero i t := by
    rw [show (fun s => Knot.turnRot α 0 (L.curve i s)) = Knot.turnRot α 0 ∘ L.curve i from rfl,
      ((Knot.turnRot α 0).hasFDerivAt.comp_hasDerivAt t
        ((L.smooth i).differentiable (by simp) t).hasDerivAt).deriv]
    exact fun h => L.deriv_ne_zero i t ((Knot.turnRot α 0).map_eq_zero_iff.1 h)
  eq_imp i j s t h := L.eq_imp i j s t ((Knot.turnRot α 0).injective h)

variable {L : Canon.Link}

/-- The shadow of the rotated link is the rotated shadow. -/
theorem shadow_rotatedLink (α : ℝ) (i : Fin L.numComponents) (t : ℝ) :
    (rotatedLink L α).shadow i t = (Real.cos α * (L.shadow i t).1 - Real.sin α * (L.shadow i t).2,
      Real.sin α * (L.shadow i t).1 + Real.cos α * (L.shadow i t).2) := by
  show (Knot.turnRot α 0 (L.curve i t) 0, Knot.turnRot α 0 (L.curve i t) 1) = _
  simp [Knot.turnRot_apply, Link.shadow]

/-- The height of the rotated link is that of the link. -/
theorem curve_rotatedLink_two (α : ℝ) (i : Fin L.numComponents) (t : ℝ) :
    (rotatedLink L α).curve i t 2 = L.curve i t 2 := by
  show Knot.turnRot α 0 (L.curve i t) 2 = _
  simp [Knot.turnRot_apply]

/-- The velocities of the rotated shadow. -/
theorem deriv_shadow_rotatedLink (α : ℝ) (i : Fin L.numComponents) (t : ℝ) :
    deriv ((rotatedLink L α).shadow i) t =
      (Real.cos α * (deriv (L.shadow i) t).1 - Real.sin α * (deriv (L.shadow i) t).2,
        Real.sin α * (deriv (L.shadow i) t).1 + Real.cos α * (deriv (L.shadow i) t).2) := by
  have h0 := L.hasDerivAt_abscissa i t
  have h1 := L.hasDerivAt_ordinate i t
  rw [Link.deriv_shadow_eq L i t, show (rotatedLink L α).shadow i = _ from
    funext (shadow_rotatedLink α i)]
  exact (((h0.const_mul (Real.cos α)).fun_sub (h1.const_mul (Real.sin α))).prodMk
    ((h0.const_mul (Real.sin α)).fun_add (h1.const_mul (Real.cos α)))).deriv

/-- Rotation keeps the shadow immersed. -/
theorem immersed_rotatedLink (α : ℝ) (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (i : Fin L.numComponents) (t : ℝ) : deriv ((rotatedLink L α).shadow i) t ≠ 0 := by
  rw [deriv_shadow_rotatedLink, Ne, Prod.mk_eq_zero]
  rintro ⟨h0, h1⟩
  refine himm i t (Prod.ext ?_ ?_)
  · show (deriv (L.shadow i) t).1 = 0
    linear_combination Real.cos α * h0 + Real.sin α * h1 -
      (deriv (L.shadow i) t).1 * Real.sin_sq_add_cos_sq α
  · show (deriv (L.shadow i) t).2 = 0
    linear_combination Real.cos α * h1 - Real.sin α * h0 -
      (deriv (L.shadow i) t).2 * Real.sin_sq_add_cos_sq α

/-- Rotation is an isotopy of the blackboard framings. -/
theorem isIsotopicVia_rotatedLink (α : ℝ) (himm : ∀ i t, deriv (L.shadow i) t ≠ 0) :
    (L.blackboard himm).IsIsotopicVia ((rotatedLink L α).blackboard (immersed_rotatedLink α himm))
      (Equiv.refl _) := by
  refine isIsotopicVia_blackboard_of_family
    (H := fun u i t => (rotatedLink L (2 * u * α)).curve i t)
    (U := 1 / 2) (fun i => ?_) ⟨by norm_num, by norm_num⟩ (fun u _ => (rotatedLink L _).periodic)
    (fun u _ => (rotatedLink L _).deriv_ne_zero) (fun u _ => (rotatedLink L _).eq_imp)
    (fun u _ => immersed_rotatedLink _ himm) _ _ _ _ _ (Equiv.refl _) (fun i => funext fun t => ?_)
    fun i => funext fun t => ?_
  · have hc : ∀ l : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => L.curve i p.2 l := fun l =>
      (contDiff_euclidean.1 (L.smooth i) l).comp contDiff_snd
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.1 * α :=
      (contDiff_const.mul contDiff_fst).mul contDiff_const
    refine contDiff_euclidean.2 fun l => ?_
    show ContDiff ℝ ∞ fun p : ℝ × ℝ => Knot.turnRot (2 * p.1 * α) 0 (L.curve i p.2) l
    fin_cases l <;> simp [Knot.turnRot_apply]
    · exact (ha.cos.mul (hc 0)).sub (ha.sin.mul (hc 1))
    · exact (ha.sin.mul (hc 0)).add (ha.cos.mul (hc 1))
    · exact hc 2
  · show L.curve i t = Knot.turnRot (2 * 0 * α) 0 (L.curve i t)
    ext l
    fin_cases l <;> simp [Knot.turnRot_apply]
  · show Knot.turnRot α 0 (L.curve i t) = Knot.turnRot (2 * (1 / 2) * α) 0 (L.curve i t)
    rw [show (2 : ℝ) * (1 / 2) * α = α by ring]

namespace HasPassageSystem

variable {C : Type*} {pass : C × Bool → Fin L.numComponents × ℝ}
  {r : Fin L.numComponents → ℝ} {ε : C → Bool}

/-- Congruent parameters in one window of a period are equal. -/
theorem eq_of_mem_window {a : ℝ} {s t : ℝ} (hs : s ∈ Ioc a (a + 1)) (ht : t ∈ Ioc a (a + 1))
    (h : ∃ z : ℤ, t = s + z) : t = s := by
  obtain ⟨z, rfl⟩ := h
  have h1 : ((-1 : ℤ) : ℝ) < z := by push_cast; linarith [ht.1, hs.2]
  have h2 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hs.1]
  rw [Int.cast_lt] at h1 h2
  obtain rfl : z = 0 := by omega
  simp

/-- A parameter congruent to two passages determines the passage. -/
theorem eq_of_congr (h : HasPassageSystem L pass r ε) {x y : C × Bool}
    (h1 : (pass x).1 = (pass y).1) (h2 : ∃ z : ℤ, (pass y).2 = (pass x).2 + z) : y = x :=
  h.injective (Prod.ext h1.symm
    (eq_of_mem_window (h.mem_window x) (by rw [h1]; exact h.mem_window y) h2))

/-- The double points in a window are the passages there. -/
theorem isDoublePoint_iff (h : HasPassageSystem L pass r ε) {i : Fin L.numComponents} {t : ℝ}
    (ht : t ∈ Ioc (r i) (r i + 1)) : L.IsDoublePoint (i, t) ↔ ∃ x, pass x = (i, t) := by
  constructor
  · rintro ⟨q, -, hne, hq⟩
    rcases h.complete i q.1 t q.2 hq.symm with ⟨hi, z, hz⟩ | ⟨c, o, hi, -, ⟨z, hz⟩, -⟩
    · refine (hne ⟨hi.symm, -z, ?_⟩).elim
      show t = q.2 + ((-z : ℤ) : ℝ)
      push_cast
      linarith
    · exact ⟨(c, o), Prod.ext hi (eq_of_mem_window (hi ▸ h.mem_window (c, o)) ht ⟨z, hz⟩).symm⟩
  · rintro ⟨⟨c, o⟩, hx⟩
    refine ⟨((pass (c, !o)).1, Int.fract (pass (c, !o)).2),
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
    · rintro ⟨hi, z, hz⟩
      have he : (c, !o) = (c, o) := h.eq_of_congr (x := (c, o)) (y := (c, !o))
        ((congrArg Prod.fst hx).trans hi.symm) ⟨⌊(pass (c, !o)).2⌋ - z, by
          have := Int.fract_add_floor (pass (c, !o)).2
          have hxt : (pass (c, o)).2 = t := congrArg Prod.snd hx
          simp only at hz
          push_cast
          linarith⟩
      cases o <;> simp at he
    · show L.shadow (pass (c, !o)).1 (Int.fract (pass (c, !o)).2) = L.shadow i t
      rw [show L.shadow i t = L.shadow (pass (c, o)).1 (pass (c, o)).2 by rw [hx], Int.fract,
        sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]
      cases o
      exacts [h.meet c, (h.meet c).symm]

/-- The double points are countable. -/
theorem countable_isDoublePoint [Countable C] (h : HasPassageSystem L pass r ε)
    (i : Fin L.numComponents) : {t | L.IsDoublePoint (i, t)}.Countable := by
  refine (countable_range fun p : (C × Bool) × ℤ => (pass p.1).2 + p.2).mono fun t ht => ?_
  set z : ℤ := ⌈t - r i - 1⌉
  have hw : t - z ∈ Ioc (r i) (r i + 1) :=
    ⟨by linarith [Int.ceil_lt_add_one (t - r i - 1)], by linarith [Int.le_ceil (t - r i - 1)]⟩
  have hd : L.IsDoublePoint (i, t - z) := by
    rw [sub_eq_add_neg, ← Int.cast_neg, L.isDoublePoint_iff_of_eq_add_int]
    exact ht
  obtain ⟨x, hx⟩ := (h.isDoublePoint_iff hw).1 hd
  exact ⟨(x, z), by show (pass x).2 + z = t; rw [hx]; ring⟩

/-- A link with immersed shadow and such passages is in general position. -/
theorem isGeneric (h : HasPassageSystem L pass r ε) (himm : ∀ i t, deriv (L.shadow i) t ≠ 0) :
    L.IsGeneric := by
  have key : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      (p.1 = q.1 ∧ ∃ z : ℤ, q.2 = p.2 + z) → p = q := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hs ht ⟨hij, z, hz⟩
    dsimp at *
    have h1 : ((-1 : ℤ) : ℝ) < z := by push_cast; linarith [ht.1, hs.2]
    have h2 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hs.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : z = 0 := by omega
    simp [hij, hz]
  refine ⟨himm, fun p q q' hp hq hq' hpq hpq' => ?_, fun p q hp hq hne hpq => ?_⟩
  · rcases h.complete _ _ _ _ hpq with hc | ⟨c, o, hp1, hq1, ⟨z, hz⟩, ⟨w, hw⟩⟩
    · exact .inl (key p q hp hq hc)
    rcases h.complete _ _ _ _ hpq' with hc | ⟨c', o', hp1', hq1', ⟨z', hz'⟩, ⟨w', hw'⟩⟩
    · exact .inr (.inl (key p q' hp hq' hc))
    have he : (c', o') = (c, o) := h.eq_of_congr (hp1.trans hp1'.symm)
      ⟨z - z', by push_cast; linarith⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    refine .inr (.inr (key q q' hq hq' ⟨hq1.symm.trans hq1', w' - w, ?_⟩))
    push_cast
    linarith
  · rcases h.complete _ _ _ _ hpq with hc | ⟨c, o, hp1, hq1, ⟨z, hz⟩, ⟨w, hw⟩⟩
    · exact absurd (key p q hp hq hc) hne
    rw [hz, hw, ← hp1, ← hq1, L.deriv_shadow_add_int, L.deriv_shadow_add_int]
    cases o
    · intro h0
      refine h.planeCross_ne c ?_
      rw [Link.planeCross] at h0 ⊢
      simp only [Bool.not_false] at h0
      linarith
    · exact h.planeCross_ne c

/-- The passages of the rotated link. -/
theorem rotated (h : HasPassageSystem L pass r ε) (α : ℝ) :
    HasPassageSystem (rotatedLink L α) pass r ε := by
  have hsh : ∀ i j s t, (rotatedLink L α).shadow i s = (rotatedLink L α).shadow j t ↔
      L.shadow i s = L.shadow j t := fun i j s t => by
    rw [shadow_rotatedLink, shadow_rotatedLink]
    refine ⟨fun he => ?_, fun he => by rw [he]⟩
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 he
    refine Prod.ext ?_ ?_
    · linear_combination Real.cos α * h0 + Real.sin α * h1 -
        ((L.shadow i s).1 - (L.shadow j t).1) * Real.sin_sq_add_cos_sq α
    · linear_combination Real.cos α * h1 - Real.sin α * h0 -
        ((L.shadow i s).2 - (L.shadow j t).2) * Real.sin_sq_add_cos_sq α
  have hcr : ∀ i j s t, Link.planeCross (deriv ((rotatedLink L α).shadow i) s)
      (deriv ((rotatedLink L α).shadow j) t) =
        Link.planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) := fun i j s t => by
    rw [deriv_shadow_rotatedLink, deriv_shadow_rotatedLink, Link.planeCross, Link.planeCross]
    linear_combination ((deriv (L.shadow i) s).1 * (deriv (L.shadow j) t).2 -
      (deriv (L.shadow i) s).2 * (deriv (L.shadow j) t).1) * Real.sin_sq_add_cos_sq α
  refine ⟨h.injective, h.mem_window, fun c => (hsh _ _ _ _).2 (h.meet c), fun c => ?_, fun c => ?_,
    fun c => ?_, fun i j s t he => h.complete i j s t ((hsh _ _ _ _).1 he)⟩
  · rw [curve_rotatedLink_two, curve_rotatedLink_two]
    exact h.under_lt_over c
  · rw [hcr]
    exact h.planeCross_ne c
  · rw [hcr]
    exact h.sign_eq c

/-- For some angle the height of the rotated link is in general position. -/
theorem exists_isHeightGeneric [Countable C] (h : HasPassageSystem L pass r ε)
    (himm : ∀ i t, deriv (L.shadow i) t ≠ 0) : ∃ α, (rotatedLink L α).IsHeightGeneric := by
  have hd : ∀ i (l : Fin 3) t, HasDerivAt (fun s => L.curve i s l)
      (deriv (fun s => L.curve i s l) t) t := fun i l t =>
    ((L.contDiff_coord i l).differentiable (by simp) t).hasDerivAt
  have hd2 : ∀ i (l : Fin 3) t, HasDerivAt (deriv fun s => L.curve i s l)
      (deriv (deriv fun s => L.curve i s l) t) t := fun i l t =>
    ((contDiff_infty_iff_deriv.mp (L.contDiff_coord i l)).2.differentiable (by simp) t).hasDerivAt
  obtain ⟨α, -, hα⟩ := Real.exists_angle_regular (fun i => deriv fun s => L.curve i s 0)
    (fun i => deriv fun s => L.curve i s 1) (fun i => deriv (deriv fun s => L.curve i s 0))
    (fun i => deriv (deriv fun s => L.curve i s 1)) (fun i => hd2 i 0) (fun i => hd2 i 1)
    (fun i t => by
      by_contra! hc
      refine himm i t ?_
      rw [Link.deriv_shadow_eq]
      exact Prod.mk_eq_zero.2 hc)
    (fun i => {t | L.IsDoublePoint (i, t)}) fun i => h.countable_isDoublePoint i
  have hord : ∀ i, deriv ((rotatedLink L α).ordinate i) = fun t =>
      Real.sin α * deriv (fun s => L.curve i s 0) t +
        Real.cos α * deriv (fun s => L.curve i s 1) t := fun i => funext fun t => by
    rw [show (rotatedLink L α).ordinate i = fun s =>
      Real.sin α * L.curve i s 0 + Real.cos α * L.curve i s 1 from funext fun s =>
        congrArg Prod.snd (shadow_rotatedLink (L := L) α i s)]
    exact (((hd i 0 t).const_mul _).fun_add ((hd i 1 t).const_mul _)).deriv
  refine ⟨α, (h.rotated α).isGeneric (immersed_rotatedLink α himm), fun i t h0 => ?_,
    fun i t h0 => ?_⟩
  · rw [hord] at h0 ⊢
    rw [(((hd2 i 0 t).const_mul _).fun_add ((hd2 i 1 t).const_mul _)).deriv]
    exact (hα i t h0).1
  · rw [hord] at h0
    intro hdp
    refine (hα i t h0).2 ?_
    obtain ⟨q, hq, hne, heq⟩ := hdp
    refine ⟨q, hq, hne, ?_⟩
    rw [shadow_rotatedLink, shadow_rotatedLink] at heq
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 heq
    refine Prod.ext ?_ ?_
    · linear_combination Real.cos α * e0 + Real.sin α * e1 -
        ((L.shadow q.1 q.2).1 - (L.shadow i t).1) * Real.sin_sq_add_cos_sq α
    · linear_combination Real.cos α * e1 - Real.sin α * e0 -
        ((L.shadow q.1 q.2).2 - (L.shadow i t).2) * Real.sin_sq_add_cos_sq α

/-- The weighted value of a link with a complete system of passages is the bead value of their
lists along the components. -/
theorem weightedValue_eq_gaussValue {k : Type u} [Field k] {A : Type v} [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} {v₀ : A} (hv : Hopf.IsRibbonElement k R v₀)
    (hθ : letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
      TensorCat.IsRibbon (Hopf.FDRep.ribbonCategory hv).1.2)
    (hb : Canon.balancedElement hv.toOther = 1)
    (hS : ∀ x : A, HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x)
    [Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k A))]
    {J : Type*} [Fintype J] (ρ : J → A × A) (hρ : ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 = R)
    [Fintype C] [DecidableEq C] (h : HasPassageSystem L pass r ε)
    (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (l : Fin L.numComponents → List (C × Bool))
    (hsort : ∀ i, (l i).Pairwise fun x y => (pass x).2 < (pass y).2)
    (hl : ∀ i x, x ∈ l i ↔ (pass x).1 = i)
    {ι : Type*} [Fintype ι] (col : ι → Hopf.FDRep k A) (w : Fin L.numComponents → ι → k) :
    (letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory _ hθ
    RibbonValue.weightedValue k (L.blackboard himm) col w) =
      gaussValue ρ ε l fun i =>
        ∑ a, w i a • (LinearMap.trace k (col a).V ∘ₗ (col a).ρ.toLinearMap) := by
  obtain ⟨α, hα⟩ := h.exists_isHeightGeneric himm
  let : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
  let := TensorCat.toOtherRibbonCategory _ hθ
  refine Eq.trans ?_ (weightedValue_eq_gaussValue_passages hv hθ hb hS ρ hρ hα pass
    (h.rotated α).injective r (h.rotated α).mem_window
    (fun i t ht => (h.rotated α).isDoublePoint_iff ht) (h.rotated α).meet
    (h.rotated α).under_lt_over l hsort hl ε (h.rotated α).sign_eq col w)
  exact weightedValue_eq_of_isIsotopicVia (isIsotopicVia_rotatedLink α himm) col w

end HasPassageSystem

end HandleCalculus

end
