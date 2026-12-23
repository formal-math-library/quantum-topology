import Mathlib.Algebra.Module.Bimodule

namespace BimoduleAgreement

/-- The left action given by `Module A T` has the laws of a left `A`-module: `(aa')t = a(a't)`,
`1t = t`, `a(t + t') = at + at'` and `(a + a')t = at + a't`.
See more: Peter Webb, A Course in Finite Group Representation Theory, p. 59 (pdf p. 66); these are
the usual laws.
Catalogue: rt-def-bimodule. -/
theorem left_module_agreement {A T : Type*} [Ring A] [AddCommGroup T] [Module A T]
    (a a' : A) (t t' : T) :
    (a * a') • t = a • (a' • t) ∧ (1 : A) • t = t ∧ a • (t + t') = a • t + a • t' ∧
      (a + a') • t = a • t + a' • t :=
  ⟨mul_smul a a' t, one_smul A t, smul_add a t t', add_smul a a' t⟩

/-- Conversely, every left action of a ring `A` on an abelian group `T` with the laws of a left
module (`(aa')t = a(a't)`, `1t = t`, `a(t + t') = at + at'`, `(a + a')t = at + a't`) is the
scalar action of a `Module A T`: Mathlib's class is not narrower than the printed notion.
See more: Peter Webb, A Course in Finite Group Representation Theory, p. 59 (pdf p. 66).
Catalogue: rt-def-bimodule. -/
theorem exists_module_of_left_laws {A T : Type*} [Ring A] [AddCommGroup T] (act : A → T → T)
    (h_mul : ∀ (a a' : A) (t : T), act (a * a') t = act a (act a' t))
    (h_one : ∀ t : T, act 1 t = t)
    (h_add : ∀ (a : A) (t t' : T), act a (t + t') = act a t + act a t')
    (h_add' : ∀ (a a' : A) (t : T), act (a + a') t = act a t + act a' t) :
    ∃ M : Module A T, ∀ (a : A) (t : T), (letI := M; a • t) = act a t := by
  refine ⟨
    { smul := act
      mul_smul := h_mul
      one_smul := h_one
      smul_add := h_add
      add_smul := h_add'
      smul_zero := fun a => by
        change act a 0 = 0
        have h := h_add a 0 0
        rw [add_zero] at h
        simpa using h
      zero_smul := fun t => by
        change act 0 t = 0
        have h := h_add' 0 0 t
        rw [add_zero] at h
        simpa using h }, fun _ _ => rfl⟩

/-- A `Module Bᵐᵒᵖ T` is a right `B`-module, the right action being `t b = MulOpposite.op b • t`:
`(tb)b' = t(bb')`, `t1 = t`, `(t + t')b = tb + t'b` and `t(b + b') = tb + tb'`. The first law
is where the opposite ring is needed: `op (b * b') = op b' * op b`.
See more: Peter Webb, A Course in Finite Group Representation Theory, p. 59 (pdf p. 66).
Catalogue: rt-def-bimodule. -/
theorem right_module_agreement {B T : Type*} [Ring B] [AddCommGroup T] [Module Bᵐᵒᵖ T]
    (b b' : B) (t t' : T) :
    MulOpposite.op b' • (MulOpposite.op b • t) = MulOpposite.op (b * b') • t ∧
      MulOpposite.op (1 : B) • t = t ∧
      MulOpposite.op b • (t + t') = MulOpposite.op b • t + MulOpposite.op b • t' ∧
      MulOpposite.op (b + b') • t = MulOpposite.op b • t + MulOpposite.op b' • t := by
  refine ⟨?_, ?_, smul_add _ t t', ?_⟩
  · rw [smul_smul, MulOpposite.op_mul]
  · rw [MulOpposite.op_one, one_smul]
  · rw [MulOpposite.op_add, add_smul]

/-- Conversely, every right action of a ring `B` on an abelian group `T` with the laws of a right
module (`(tb)b' = t(bb')`, `t1 = t`, `(t + t')b = tb + t'b`, `t(b + b') = tb + tb'`) is
`t b = MulOpposite.op b • t` for a `Module Bᵐᵒᵖ T`: the encoding of the right module by the
opposite ring is not narrower than the printed notion.
See more: Peter Webb, A Course in Finite Group Representation Theory, p. 59 (pdf p. 66).
Catalogue: rt-def-bimodule. -/
theorem exists_module_op_of_right_laws {B T : Type*} [Ring B] [AddCommGroup T]
    (act : T → B → T)
    (h_mul : ∀ (t : T) (b b' : B), act (act t b) b' = act t (b * b'))
    (h_one : ∀ t : T, act t 1 = t)
    (h_add : ∀ (t t' : T) (b : B), act (t + t') b = act t b + act t' b)
    (h_add' : ∀ (t : T) (b b' : B), act t (b + b') = act t b + act t b') :
    ∃ M : Module Bᵐᵒᵖ T, ∀ (b : B) (t : T), (letI := M; MulOpposite.op b • t) = act t b := by
  refine ⟨
    { smul := fun x t => act t x.unop
      mul_smul := fun x y t => by
        change act t (x * y).unop = act (act t y.unop) x.unop
        rw [MulOpposite.unop_mul, h_mul]
      one_smul := fun t => by
        change act t (1 : Bᵐᵒᵖ).unop = t
        rw [MulOpposite.unop_one, h_one]
      smul_add := fun x t t' => h_add t t' x.unop
      add_smul := fun x y t => by
        change act t (x + y).unop = act t x.unop + act t y.unop
        rw [MulOpposite.unop_add, h_add']
      smul_zero := fun x => by
        change act 0 x.unop = 0
        have h := h_add 0 0 x.unop
        rw [add_zero] at h
        simpa using h
      zero_smul := fun t => by
        change act t (0 : Bᵐᵒᵖ).unop = 0
        have h := h_add' t 0 0
        rw [add_zero] at h
        rw [MulOpposite.unop_zero]
        simpa using h }, fun _ _ => rfl⟩

/-- The notion as printed in the source: a left action `at` and a right action `tb` of rings `A`
and `B` on an abelian group `T`, each with the module laws, that commute, `(at)b = a(tb)`, give
Mathlib's bimodule: there are `Module A T` and `Module Bᵐᵒᵖ T` giving the two actions,
with `SMulCommClass A Bᵐᵒᵖ T`.
See more: Peter Webb, A Course in Finite Group Representation Theory, p. 59 (pdf p. 66).
Catalogue: rt-def-bimodule. -/
theorem exists_bimodule_of_laws {A B T : Type*} [Ring A] [Ring B] [AddCommGroup T]
    (left : A → T → T) (right : T → B → T)
    (hl_mul : ∀ (a a' : A) (t : T), left (a * a') t = left a (left a' t))
    (hl_one : ∀ t : T, left 1 t = t)
    (hl_add : ∀ (a : A) (t t' : T), left a (t + t') = left a t + left a t')
    (hl_add' : ∀ (a a' : A) (t : T), left (a + a') t = left a t + left a' t)
    (hr_mul : ∀ (t : T) (b b' : B), right (right t b) b' = right t (b * b'))
    (hr_one : ∀ t : T, right t 1 = t)
    (hr_add : ∀ (t t' : T) (b : B), right (t + t') b = right t b + right t' b)
    (hr_add' : ∀ (t : T) (b b' : B), right t (b + b') = right t b + right t b')
    (h_comm : ∀ (a : A) (b : B) (t : T), right (left a t) b = left a (right t b)) :
    ∃ (L : Module A T) (R : Module Bᵐᵒᵖ T),
      (letI := L; letI := R; SMulCommClass A Bᵐᵒᵖ T) ∧
        (∀ (a : A) (t : T), (letI := L; a • t) = left a t) ∧
        ∀ (b : B) (t : T), (letI := R; MulOpposite.op b • t) = right t b := by
  obtain ⟨L, hL⟩ := exists_module_of_left_laws left hl_mul hl_one hl_add hl_add'
  obtain ⟨R, hR⟩ := exists_module_op_of_right_laws right hr_mul hr_one hr_add hr_add'
  refine ⟨L, R, ?_, hL, hR⟩
  let _ := L
  let _ := R
  refine ⟨fun a x t => ?_⟩
  obtain ⟨b, rfl⟩ := MulOpposite.op_surjective x
  simp only [hL, hR]
  exact (h_comm a b t).symm

end BimoduleAgreement
