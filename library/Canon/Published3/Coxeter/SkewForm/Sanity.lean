import Canon.Lemmas.GarsideBaxter.DualArtin.SkewForm
import Canon.Published3.Coxeter.EulerForm.Sanity
import Canon.Published3.Coxeter.SkewForm

/-!
# Tests for the skew-symmetric form of a Coxeter element

* Properties: the form is skew-symmetric, and moving the first letter `s` of the word to its end
  changes the form by the reflection `s`.
* Values: at two simple roots, and at the positive roots that the inverse of the Coxeter element
  makes negative.
* Link: the form agrees with the one that is defined by recursion over the word.
* Type `A₂`, for both orders of the simple reflections.
-/

namespace Published3.Coxeter.SkewFormSanity

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {l : List B}

/-- Property. The form is skew-symmetric. -/
theorem skewForm_flip (l : List B) (x y : B → ℝ) : skewForm M l y x = -skewForm M l x y := by
  simp [skewForm]

/-- The values at two simple roots are the entries of a difference of triangular matrices. -/
theorem skewForm_single (l : List B) (s t : B) : skewForm M l (Pi.single s 1) (Pi.single t 1) =
    eulerMatrix M l s t - eulerMatrix M l t s := by
  simp [skewForm, eulerForm]

/-- Value. If the simple reflection `s` comes before `t`, the value at their simple roots is
`-⟨e_s, e_t⟩`. -/
theorem skewForm_single_of_lt {s t : B} (h : l.idxOf s < l.idxOf t) :
    skewForm M l (Pi.single s 1) (Pi.single t 1) = -M.geometricCartanMatrix s t := by
  have hst : s ≠ t := by rintro rfl; exact h.false
  simp [skewForm_single, eulerMatrix, hst, hst.symm, h, h.not_gt, M.geometricCartanMatrix_comm t s]

omit [Fintype B] in
/-- The row of a word at a simple root. -/
theorem rowForm_single {r : List B} (hr : r.Nodup) (s t : B) :
    GarsideBaxter.rowForm M r s (Pi.single t 1) =
      if t ∈ r then M.geometricCartanMatrix s t else 0 := by
  induction r with
  | nil => simp
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hr
    rw [GarsideBaxter.rowForm_cons, ih hr]
    by_cases hat : a = t
    · subst hat
      simp [ha]
    · simp [hat, Ne.symm hat]

/-- Link. For an order of all the simple reflections the form is the one that is defined by
recursion over the word. -/
theorem skewForm_eq (hl : l.Nodup) (hl' : ∀ s, s ∈ l) :
    skewForm M l = GarsideBaxter.skewForm M l := by
  have key (s t : B) : ∀ l : List B, l.Nodup → s ∈ l → t ∈ l →
      GarsideBaxter.skewForm M l (Pi.single s 1) (Pi.single t 1) =
        (if l.idxOf t < l.idxOf s then M.geometricCartanMatrix s t else 0) -
          if l.idxOf s < l.idxOf t then M.geometricCartanMatrix s t else 0 := by
    intro l hl hs ht
    induction l with
    | nil => simp at hs
    | cons a r ih =>
      obtain ⟨ha, hr⟩ := List.nodup_cons.mp hl
      have h0 (y : B → ℝ) : GarsideBaxter.skewForm M r (Pi.single a 1) y = 0 := by
        rw [GarsideBaxter.skewForm_congr M (x' := 0) (y' := y) (fun b hb => ?_) fun _ _ => rfl,
          map_zero, LinearMap.zero_apply]
        exact Pi.single_eq_of_ne (fun h : b = a => ha (h ▸ hb)) 1
      rw [GarsideBaxter.skewForm_cons, rowForm_single M hr, rowForm_single M hr]
      by_cases has : a = s <;> by_cases hat : a = t
      · subst has hat
        simp [h0]
      · subst has
        have ht' : t ∈ r := (List.mem_cons.mp ht).resolve_left (Ne.symm hat)
        simp [h0, hat, ht', List.idxOf_cons_ne r hat]
      · subst hat
        have hs' : s ∈ r := (List.mem_cons.mp hs).resolve_left (Ne.symm has)
        simp [GarsideBaxter.skewForm_flip M r (Pi.single a 1), h0, has, hs',
          List.idxOf_cons_ne r has, M.geometricCartanMatrix_comm a s]
      · have hs' : s ∈ r := (List.mem_cons.mp hs).resolve_left (Ne.symm has)
        have ht' : t ∈ r := (List.mem_cons.mp ht).resolve_left (Ne.symm hat)
        simp [ih hr hs' ht', has, hat, List.idxOf_cons_ne r has, List.idxOf_cons_ne r hat]
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ B) fun s t => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_apply, key s t l hl (hl' s) (hl' t), skewForm_single]
  by_cases hst : s = t
  · simp [hst]
  · simp [eulerMatrix, hst, Ne.symm hst, M.geometricCartanMatrix_comm t s]

/-- Property. Moving the first letter `s` of the word to its end changes the form by `s`. -/
theorem skewForm_rotate {s : B} {r : List B} (hl : (s :: r).Nodup) (hl' : ∀ t, t ∈ s :: r)
    (x y : B → ℝ) :
    skewForm M (r ++ [s]) (M.titsRepresentation (M.simple s) x)
      (M.titsRepresentation (M.simple s) y) = skewForm M (s :: r) x y := by
  have h (z : B → ℝ) : GarsideBaxter.IsSupported (s :: r) z := fun b hb => (hb (hl' b)).elim
  have hp : (r ++ [s]).Perm (s :: r) := List.perm_append_singleton s r
  rw [skewForm_eq M hl hl', skewForm_eq M (hp.nodup_iff.mpr hl) fun t => hp.mem_iff.mpr (hl' t)]
  exact GarsideBaxter.skewForm_rotate M hl (h x) (h y)

/-- Value. At the roots `β_s = s₁ ⋯ s_(i-1) e_(s_i)` the form has the coordinates of these roots as
values. -/
theorem skewForm_projectiveRoot (hl : l.Nodup) (hl' : ∀ s, s ∈ l) (s t : B) :
    skewForm M l (projectiveRoot M l s) (projectiveRoot M l t) =
      projectiveRoot M l t s - projectiveRoot M l s t :=
  congrArg₂ (· - ·) (EulerFormSanity.eulerForm_projectiveRoot M hl hl' _ s)
    (EulerFormSanity.eulerForm_projectiveRoot M hl hl' _ t)

/-- In type `A₂` the form is `± 1` on the two simple roots, with a sign that depends on their
order. -/
theorem skewForm_A₂ (x y : Fin 2 → ℝ) :
    skewForm (CoxeterMatrix.A 2) [0, 1] x y = x 0 * y 1 - x 1 * y 0 ∧
      skewForm (CoxeterMatrix.A 2) [1, 0] x y = x 1 * y 0 - x 0 * y 1 := by
  constructor <;> simp [skewForm, eulerForm, EulerFormSanity.eulerMatrix_A₂, Matrix.toBilin'_apply,
    Fin.sum_univ_two] <;> ring

end Published3.Coxeter.SkewFormSanity
