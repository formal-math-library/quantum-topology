import Canon.RingTheory.WittVector.DeRhamWitt.Relative
import Mathlib.RingTheory.WittVector.Compare

open CategoryTheory Limits

universe u

noncomputable section

namespace DeRhamWittRelativeSanity

section Witt

variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A]

/-- The Verschiebung `W_r(A) → W_{r+1}(A)` as an additive map. -/
def vHom (r : ℕ) : TruncatedWittVector p r A →+ TruncatedWittVector p (r + 1) A :=
  have hV : ∀ a : WittVector p A, TruncatedWittVector.verschiebung p (WittVector.truncate r a) =
      WittVector.truncate (r + 1) (WittVector.verschiebung a) := fun a => by
    refine TruncatedWittVector.ext fun i => Fin.cases ?_ (fun j => ?_) i
    · simp [WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
    · rw [TruncatedWittVector.coeff_verschiebung_succ, WittVector.coeff_truncate,
        WittVector.coeff_truncate]
      exact (WittVector.verschiebung_coeff_succ a j).symm
  { toFun := TruncatedWittVector.verschiebung p
    map_zero' := by simpa using hV 0
    map_add' := fun x y => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p r A x
      obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p r A y
      rw [← map_add, hV, hV, hV, map_add, map_add] }

/-- The Witt vector F-V-procomplex of `A/A`: `W_r(A)` in degree `0`, `0` in positive degrees,
`d = 0`, `R` the restriction, `F`, `V` the Witt vector Frobenius and Verschiebung, `λ_r = id`. -/
def wittFV : FVProcomplex p A A :=
  have hV : ∀ (r : ℕ) (a : WittVector p A), vHom p A r (WittVector.truncate r a) =
      WittVector.truncate (r + 1) (WittVector.verschiebung a) := fun r a => by
    refine TruncatedWittVector.ext fun i => Fin.cases ?_ (fun j => ?_) i
    · simp [vHom, WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
    · show (TruncatedWittVector.verschiebung p _).coeff j.succ = _
      rw [TruncatedWittVector.coeff_verschiebung_succ, WittVector.coeff_truncate,
        WittVector.coeff_truncate]
      exact (WittVector.verschiebung_coeff_succ a j).symm
  have hF : ∀ (r : ℕ) (a : WittVector p A),
      TruncatedWittVector.frobenius r (WittVector.truncate (r + 1) a) =
        WittVector.truncate r (WittVector.frobenius a) := fun r a => by
    unfold TruncatedWittVector.frobenius
    exact RingHom.liftOfSurjective_comp_apply _ _ _ _
  { obj := fun r => TruncatedWittVector p r A
    ring := fun _ => inferInstance
    algebra := fun _ => inferInstance
    grade := fun _ n => if n = 0 then ⊤ else ⊥
    isInternal := fun _ => (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨fun i => by
        by_cases hi : i = 0
        · subst hi
          exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hj])
        · simp [hi],
       eq_top_iff.2 (le_iSup_of_le 0 (by simp))⟩
    one_mem := fun _ => by simp
    mul_mem := fun _ m n x y hx hy => by
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp_all
    mul_comm_of_mem := fun _ m n x y hx hy => by
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp_all [mul_comm]
    mul_self_of_odd := fun _ n x hx hodd => by
      obtain ⟨k, rfl⟩ := hodd
      simp at hx
      simp [hx]
    d := fun _ => 0
    d_mem := fun _ _ _ _ => by simp
    d_d := fun _ _ => by simp
    d_mul := fun _ _ _ _ _ => by simp
    restriction := fun r => TruncatedWittVector.truncate r.le_succ
    restriction_mem := fun _ n x hx => by by_cases hn : n = 0 <;> simp_all
    restriction_algebraMap := fun _ _ => rfl
    restriction_d := fun _ _ => by simp
    frobenius := fun r => TruncatedWittVector.frobenius r
    frobenius_mem := fun _ n x hx => by by_cases hn : n = 0 <;> simp_all
    frobenius_algebraMap := fun _ _ => rfl
    verschiebung := vHom p A
    verschiebung_mem := fun _ n x hx => by by_cases hn : n = 0 <;> simp_all
    verschiebung_frobenius_mul := fun r x y => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (r + 1) A x
      obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p r A y
      simp only [hF, hV, ← map_mul]
      congr 1
      rw [mul_comm (WittVector.frobenius a) b, WittVector.verschiebung_mul_frobenius]
      exact mul_comm _ _
    restriction_frobenius := fun r x => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (r + 1 + 1) A x
      simp only [hF, TruncatedWittVector.truncate_wittVector_truncate]
    restriction_verschiebung := fun r x => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (r + 1 + 1) A x
      simp only [hV, TruncatedWittVector.truncate_wittVector_truncate]
    frobenius_verschiebung := fun r x => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p r A x
      simp only [hV, hF, WittVector.frobenius_verschiebung, map_mul, map_natCast, nsmul_eq_mul]
      exact mul_comm _ _
    frobenius_d_verschiebung := fun _ _ => by simp
    structureMap := fun _ => RingHom.id _
    structureMap_mem := fun _ _ => by simp
    structureMap_algebraMap := fun _ a => by simp [TruncatedWittVector.mk_coeff]
    restriction_structureMap := fun _ _ => rfl
    frobenius_structureMap := fun _ _ => rfl
    verschiebung_structureMap := fun _ _ => rfl
    frobenius_d_teichmuller := fun _ _ => by simp }

@[simp]
theorem wittFV_grade (r n : ℕ) :
    (wittFV p A).grade r n = if n = 0 then ⊤ else ⊥ :=
  rfl

/-- The zero F-V-procomplex for `B/A` (every level `PUnit`). -/
def zeroFV (B : Type u) [CommRing B] [Algebra A B] : FVProcomplex p A B where
  obj _ := PUnit.{u + 1}
  ring _ := inferInstance
  algebra _ := inferInstance
  grade _ _ := ⊤
  isInternal _ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨fun _ => disjoint_iff.2 (Subsingleton.elim _ _), Subsingleton.elim _ _⟩
  one_mem _ := Submodule.mem_top
  mul_mem := by intros; exact Submodule.mem_top
  mul_comm_of_mem := by intros; exact Subsingleton.elim _ _
  mul_self_of_odd := by intros; exact Subsingleton.elim _ _
  d _ := 0
  d_mem := by intros; exact Submodule.mem_top
  d_d := by intros; exact Subsingleton.elim _ _
  d_mul := by intros; exact Subsingleton.elim _ _
  restriction _ := RingHom.id _
  restriction_mem := by intros; exact Submodule.mem_top
  restriction_algebraMap := by intros; exact Subsingleton.elim _ _
  restriction_d := by intros; exact Subsingleton.elim _ _
  frobenius _ := RingHom.id _
  frobenius_mem := by intros; exact Submodule.mem_top
  frobenius_algebraMap := by intros; exact Subsingleton.elim _ _
  verschiebung _ := 0
  verschiebung_mem := by intros; exact Submodule.mem_top
  verschiebung_frobenius_mul := by intros; exact Subsingleton.elim _ _
  restriction_frobenius := by intros; exact Subsingleton.elim _ _
  restriction_verschiebung := by intros; exact Subsingleton.elim _ _
  frobenius_verschiebung := by intros; exact Subsingleton.elim _ _
  frobenius_d_verschiebung := by intros; exact Subsingleton.elim _ _
  structureMap _ :=
    { toFun := fun _ => PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  structureMap_mem := by intros; exact Submodule.mem_top
  structureMap_algebraMap := by intros; exact Subsingleton.elim _ _
  restriction_structureMap := by intros; exact Subsingleton.elim _ _
  frobenius_structureMap := by intros; exact Subsingleton.elim _ _
  verschiebung_structureMap := by intros; exact Subsingleton.elim _ _
  frobenius_d_teichmuller := by intros; exact Subsingleton.elim _ _

/-- In every F-V-procomplex `d 1 = 0` (from the Leibniz rule). -/
theorem d_one {B : Type u} [CommRing B] [Algebra A B] (W : FVProcomplex p A B) (r : ℕ) :
    W.d r 1 = 0 := by
  have h := W.d_mul r 0 1 1 (W.one_mem r)
  simpa using h

/-- BMS Remark 10.6: `d F(x) = p F(dx)` for homogeneous `x`, from `FdV = d`, `FV = p`,
`V(F(x)y) = xV(y)` and the Leibniz rule. -/
theorem d_frobenius {B : Type u} [CommRing B] [Algebra A B] (W : FVProcomplex p A B) (r m : ℕ)
    (x : W.obj (r + 1)) (hx : x ∈ W.grade (r + 1) m) :
    W.d r (W.frobenius r x) = p • W.frobenius r (W.d (r + 1) x) := by
  have hV : W.verschiebung r (W.frobenius r x) = x * W.verschiebung r 1 := by
    simpa using W.verschiebung_frobenius_mul r x 1
  rw [← W.frobenius_d_verschiebung r (W.frobenius r x), hV, W.d_mul (r + 1) m x _ hx, map_add,
    map_mul, map_zsmul, map_mul, W.frobenius_verschiebung, W.frobenius_d_verschiebung, d_one,
    mul_zero, smul_zero, add_zero, mul_smul_comm, mul_one]

/-- In an F-V-procomplex for `A/A`, `λ_r` is the algebra map `W_r(A) → W_r^•`. -/
theorem structureMap_eq_algebraMap (W : FVProcomplex p A A) (r : ℕ)
    (x : TruncatedWittVector p r A) : W.structureMap r x = algebraMap _ _ x := by
  have h := W.structureMap_algebraMap r x
  simp only [Algebra.algebraMap_self, RingHom.id_apply, TruncatedWittVector.mk_coeff] at h
  exact h

/-- Every F-V-procomplex for `A/A` receives a morphism from the Witt vector complex. -/
def wittFVLift (W : FVProcomplex p A A) : (wittFV p A).Hom W (AlgHom.id A A) where
  app r :=
    { W.structureMap r with
      commutes' := fun a => structureMap_eq_algebraMap p A W r a }
  app_mem r n x hx := by
    by_cases hn : n = 0
    · subst hn
      exact W.structureMap_mem r x
    · rw [wittFV_grade, if_neg hn, Submodule.mem_bot] at hx
      subst hx
      show W.structureMap r 0 ∈ _
      rw [map_zero]
      exact zero_mem _
  app_d := fun r (x : TruncatedWittVector p r A) => by
    show W.structureMap r 0 = W.d r (W.structureMap r x)
    rw [map_zero, structureMap_eq_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, d_one,
      smul_zero]
  app_restriction r x := (W.restriction_structureMap r x).symm
  app_frobenius r x := (W.frobenius_structureMap r x).symm
  app_verschiebung r x := (W.verschiebung_structureMap r x).symm
  app_structureMap r x := by
    show W.structureMap r x = W.structureMap r (TruncatedWittVector.mk p fun i => x.coeff i)
    rw [TruncatedWittVector.mk_coeff]

/-- Uniqueness: a morphism from the Witt vector complex of `A/A` is `λ`, so `W_r(A)` is the
initial F-V-procomplex for `A/A` (`W_rΩ_{A/A} = W_r(A)`). -/
theorem hom_app_eq_structureMap (W : FVProcomplex p A A)
    (f : (wittFV p A).Hom W (AlgHom.id A A)) (r : ℕ) (x : TruncatedWittVector p r A) :
    f.app r x = W.structureMap r x := by
  have h := f.app_structureMap r x
  simp only [AlgHom.coe_id, id_eq, TruncatedWittVector.mk_coeff] at h
  exact h

end Witt

section WittOver

variable (p : ℕ) [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]

/-- `W_r(f) : W_r(A) → W_r(B)` on Witt coordinates. -/
def truncMap (f : A →+* B) (r : ℕ) : TruncatedWittVector p r A →+* TruncatedWittVector p r B :=
  RingHom.liftOfSurjective (WittVector.truncate r) (WittVector.truncate_surjective p r A)
    ⟨(WittVector.truncate r).comp (WittVector.map f), fun x hx => by
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, (WittVector.mem_ker_truncate r x).1 hx i hi, map_zero]⟩

theorem truncMap_truncate (f : A →+* B) (r : ℕ) (a : WittVector p A) :
    truncMap p f r (WittVector.truncate r a) = WittVector.truncate r (WittVector.map f a) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

theorem coeff_truncMap (f : A →+* B) (r : ℕ) (x : TruncatedWittVector p r A) (i : Fin r) :
    (truncMap p f r x).coeff i = f (x.coeff i) := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p r A x
  rw [truncMap_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.map_coeff]

theorem truncMap_truncate_le (f : A →+* B) (r : ℕ) (x : TruncatedWittVector p (r + 1) A) :
    truncMap p f r (TruncatedWittVector.truncate r.le_succ x) =
      TruncatedWittVector.truncate r.le_succ (truncMap p f (r + 1) x) := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (r + 1) A x
  simp only [truncMap_truncate, TruncatedWittVector.truncate_wittVector_truncate]

theorem frobenius_truncate (r : ℕ) (a : WittVector p A) :
    TruncatedWittVector.frobenius r (WittVector.truncate (r + 1) a) =
      WittVector.truncate r (WittVector.frobenius a) := by
  unfold TruncatedWittVector.frobenius
  exact RingHom.liftOfSurjective_comp_apply _ _ _ _

theorem truncMap_frobenius (f : A →+* B) (r : ℕ) (x : TruncatedWittVector p (r + 1) A) :
    truncMap p f r (TruncatedWittVector.frobenius r x) =
      TruncatedWittVector.frobenius r (truncMap p f (r + 1) x) := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (r + 1) A x
  rw [frobenius_truncate, truncMap_truncate, truncMap_truncate, frobenius_truncate,
    (WittVector.frobenius_isPoly p).map f a]

theorem truncMap_verschiebung (f : A →+* B) (r : ℕ) (x : TruncatedWittVector p r A) :
    truncMap p f (r + 1) (TruncatedWittVector.verschiebung p x) =
      TruncatedWittVector.verschiebung p (truncMap p f r x) := by
  refine TruncatedWittVector.ext fun i => Fin.cases ?_ (fun j => ?_) i
  · rw [coeff_truncMap, TruncatedWittVector.coeff_verschiebung_zero,
      TruncatedWittVector.coeff_verschiebung_zero, map_zero]
  · rw [coeff_truncMap, TruncatedWittVector.coeff_verschiebung_succ,
      TruncatedWittVector.coeff_verschiebung_succ, coeff_truncMap]

theorem vHom_truncate (r : ℕ) (a : WittVector p A) :
    vHom p A r (WittVector.truncate r a) =
      WittVector.truncate (r + 1) (WittVector.verschiebung a) := by
  refine TruncatedWittVector.ext fun i => Fin.cases ?_ (fun j => ?_) i
  · simp [vHom, WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
  · show (TruncatedWittVector.verschiebung p _).coeff j.succ = _
    rw [TruncatedWittVector.coeff_verschiebung_succ, WittVector.coeff_truncate,
      WittVector.coeff_truncate]
    exact (WittVector.verschiebung_coeff_succ a j).symm

variable (A B) [Algebra A B]

/-- The Witt complex of `B/A`: `W_r(B)` in degree `0`, `0` in positive degrees, `d = 0`, `R` the
restriction, `F`, `V` the Witt vector Frobenius and Verschiebung, `λ_r = id`, with `W_r(A)`
acting through `W_r(A) → W_r(B)`. -/
def wittFVOver : FVProcomplex p A B :=
  letI : ∀ r, Algebra (TruncatedWittVector p r A) (TruncatedWittVector p r B) :=
    fun r => (truncMap p (algebraMap A B) r).toAlgebra
  { obj := fun r => TruncatedWittVector p r B
    ring := fun _ => inferInstance
    algebra := fun r => (truncMap p (algebraMap A B) r).toAlgebra
    grade := fun _ n => if n = 0 then ⊤ else ⊥
    isInternal := fun _ => (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨fun i => by
        by_cases hi : i = 0
        · subst hi
          exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hj])
        · simp [hi],
       eq_top_iff.2 (le_iSup_of_le 0 (by simp))⟩
    one_mem := fun _ => by simp
    mul_mem := fun _ m n x y hx hy => by
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp_all
    mul_comm_of_mem := fun _ m n x y hx hy => by
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp_all [mul_comm]
    mul_self_of_odd := fun _ n x hx hodd => by
      obtain ⟨k, rfl⟩ := hodd
      simp at hx
      simp [hx]
    d := fun _ => 0
    d_mem := fun _ _ _ _ => by simp
    d_d := fun _ _ => by simp
    d_mul := fun _ _ _ _ _ => by simp
    restriction := fun r => TruncatedWittVector.truncate r.le_succ
    restriction_mem := fun _ n x hx => by by_cases hn : n = 0 <;> simp_all
    restriction_algebraMap := fun r a => (truncMap_truncate_le p _ r a).symm
    restriction_d := fun _ _ => by simp
    frobenius := fun r => TruncatedWittVector.frobenius r
    frobenius_mem := fun _ n x hx => by by_cases hn : n = 0 <;> simp_all
    frobenius_algebraMap := fun r a => (truncMap_frobenius p _ r a).symm
    verschiebung := vHom p B
    verschiebung_mem := fun _ n x hx => by by_cases hn : n = 0 <;> simp_all
    verschiebung_frobenius_mul := fun r x y => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (r + 1) B x
      obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p r B y
      simp only [frobenius_truncate, vHom_truncate, ← map_mul]
      congr 1
      rw [mul_comm (WittVector.frobenius a) b, WittVector.verschiebung_mul_frobenius]
      exact mul_comm _ _
    restriction_frobenius := fun r x => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (r + 1 + 1) B x
      simp only [frobenius_truncate, TruncatedWittVector.truncate_wittVector_truncate]
    restriction_verschiebung := fun r x => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (r + 1 + 1) B x
      simp only [vHom_truncate, TruncatedWittVector.truncate_wittVector_truncate]
    frobenius_verschiebung := fun r x => by
      obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p r B x
      simp only [vHom_truncate, frobenius_truncate, WittVector.frobenius_verschiebung, map_mul,
        map_natCast, nsmul_eq_mul]
      exact mul_comm _ _
    frobenius_d_verschiebung := fun _ _ => by simp
    structureMap := fun _ => RingHom.id _
    structureMap_mem := fun _ _ => by simp
    structureMap_algebraMap := fun r a => TruncatedWittVector.ext fun i => by
      show TruncatedWittVector.coeff i (TruncatedWittVector.mk p fun j => algebraMap A B
        (a.coeff j)) = (truncMap p (algebraMap A B) r a).coeff i
      rw [TruncatedWittVector.coeff_mk, coeff_truncMap]
    restriction_structureMap := fun _ _ => rfl
    frobenius_structureMap := fun _ _ => rfl
    verschiebung_structureMap := fun _ _ => rfl
    frobenius_d_teichmuller := fun _ _ => by simp }

@[simp]
theorem wittFVOver_grade (r n : ℕ) :
    (wittFVOver p A B).grade r n = if n = 0 then ⊤ else ⊥ :=
  rfl

/-- The morphism `W_r(A) → W_r(B)` from the Witt complex of `A/A` to the Witt complex of `B/A`,
over the structure map `g : A → B`. -/
def wittFVToOver (g : A →ₐ[A] B) : (wittFV p A).Hom (wittFVOver p A B) g where
  app r := Algebra.ofId _ _
  app_mem r n x hx := by
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [wittFV_grade, if_neg hn, Submodule.mem_bot] at hx
      subst hx
      show truncMap p (algebraMap A B) r 0 ∈ _
      rw [map_zero]
      exact zero_mem _
  app_d r x := by
    show truncMap p _ r 0 = 0
    rw [map_zero]
  app_restriction r x := truncMap_truncate_le p _ r x
  app_frobenius r x := truncMap_frobenius p _ r x
  app_verschiebung r x := truncMap_verschiebung p _ r x
  app_structureMap r x := TruncatedWittVector.ext fun i => by
    show (truncMap p (algebraMap A B) r x).coeff i =
      TruncatedWittVector.coeff i (TruncatedWittVector.mk p fun j => g (x.coeff j))
    rw [TruncatedWittVector.coeff_mk, coeff_truncMap]
    exact (g.commutes _).symm

end WittOver

/-- The Witt vector F-V-procomplex of `ℤ/ℤ` at `p = 2`. -/
def wittFVInt : FVProcomplex 2 ℤ ℤ := wittFV 2 ℤ

/-- The Witt complex `W_r(𝔽_2)` of `(ℤ/2ℤ)/ℤ`. -/
def wittFVQuotTwo : FVProcomplex 2 ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := wittFVOver 2 ℤ _

/-- `W_r(ℤ) → W_r(ℤ/2ℤ)` over `ℤ → ℤ/2ℤ`. -/
def wittFVToQuotTwo :
    (wittFV 2 ℤ).Hom wittFVQuotTwo (Ideal.Quotient.mkₐ ℤ (Ideal.span {(2 : ℤ)})) :=
  wittFVToOver 2 ℤ _ _

/-- The identity morphism has kernel `0` in degree `0` (`I = 0`). -/
theorem kerGrade_lift_self : (wittFVLift 2 ℤ (wittFV 2 ℤ)).kerGrade 1 0 = ⊥ :=
  eq_bot_iff.2 fun _ hx => (Submodule.mem_bot _).2 (LinearMap.mem_ker.1 hx.2)

/-- The morphism to the zero complex (the case `I = R`, `R/I = 0`) has everything in its kernel
in degree `0`. -/
theorem kerGrade_toZero_zero : (wittFVLift 2 ℤ (zeroFV 2 ℤ ℤ)).kerGrade 1 0 = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨by simp, LinearMap.mem_ker.2 rfl⟩

/-- The kernel in degree `n` lies in degree `n`: for the zero target it is `0` in degree `1`. -/
theorem kerGrade_toZero_one : (wittFVLift 2 ℤ (zeroFV 2 ℤ ℤ)).kerGrade 1 1 = ⊥ :=
  eq_bot_iff.2 fun _ hx => by
    have h := hx.1
    rwa [wittFV_grade, if_neg one_ne_zero] at h

/-- Lemma 10.9 at `I = 2ℤ`, level `1`, degree `0`: the kernel of `W_1(ℤ) → W_1(ℤ/2ℤ)` contains
the Witt vector `(2)` and not `1`. -/
theorem kerGrade_toQuotTwo :
    (TruncatedWittVector.mk 2 fun _ => (2 : ℤ) : TruncatedWittVector 2 1 ℤ) ∈
        wittFVToQuotTwo.kerGrade 1 0 ∧
      (1 : TruncatedWittVector 2 1 ℤ) ∉ wittFVToQuotTwo.kerGrade 1 0 := by
  have h2 : (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have h1 : (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1) ≠ 0 := fun h => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    norm_num at h
  refine ⟨⟨by rw [wittFV_grade, if_pos rfl]; exact Submodule.mem_top, LinearMap.mem_ker.2 ?_⟩,
    fun h => h1 ?_⟩
  · refine TruncatedWittVector.ext (p := 2) fun i => ?_
    show (truncMap 2 (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) 1
      (TruncatedWittVector.mk 2 fun _ => (2 : ℤ))).coeff i =
        (0 : TruncatedWittVector 2 1 (ℤ ⧸ Ideal.span {(2 : ℤ)})).coeff i
    rw [coeff_truncMap, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_zero]
    exact h2
  · have h0 : truncMap 2 (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) 1 1 = 0 := h.2
    rw [map_one] at h0
    have h3 := congrArg (TruncatedWittVector.coeff (0 : Fin 1)) h0
    rw [← map_one (WittVector.truncate (p := 2) (R := ℤ ⧸ Ideal.span {(2 : ℤ)}) 1),
      WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at h3
    simpa using h3

/-- `W_1Ω^{0,cont}_{𝔽_2/𝔽_2} = W_1(𝔽_2)` is nonzero (`2 = 0` in `W_1(𝔽_2)`). -/
theorem continuous_zmod_nontrivial :
    Nontrivial ((wittFV 2 (ZMod 2)).continuousDeRhamWitt 1 0) := by
  have : CharP (TruncatedWittVector 2 1 (ZMod 2)) 2 := by
    simpa using TruncatedWittVector.charP_zmod (p := 2) (n := 1)
  have hI : Ideal.span {((2 : ℕ) : TruncatedWittVector 2 1 (ZMod 2))} = ⊥ := by
    rw [Ideal.span_singleton_eq_bot, CharP.cast_eq_zero]
  have h1 : (1 : TruncatedWittVector 2 1 (ZMod 2)) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (TruncatedWittVector 2 1 (ZMod 2)) 2 1).1 (by simpa using h)
    norm_num at this
  show Nontrivial (AdicCompletion (Ideal.span {((2 : ℕ) : TruncatedWittVector 2 1 (ZMod 2))})
    ((wittFV 2 (ZMod 2)).grade 1 0))
  rw [hI]
  refine ⟨⟨AdicCompletion.of ⊥ _ ⟨1, by simp⟩, 0, fun h => h1 ?_⟩⟩
  exact congrArg Subtype.val ((AdicCompletion.of_injective (I := ⊥) (M := _))
    (h.trans (map_zero _).symm))

/-- `W_1Ω^{0,cont}_{ℚ/ℚ} = 0`: `p` is invertible, so the `p`-adic completion vanishes. -/
theorem continuous_rat_subsingleton :
    Subsingleton ((wittFV 2 ℚ).continuousDeRhamWitt 1 0) := by
  have h1 : IsUnit ((2 : ℕ) : WittVector 2 ℚ) := by
    let : Invertible ((2 : ℕ) : ℚ) := invertibleOfNonzero (by norm_num)
    rw [← isUnit_map_iff (WittVector.ghostEquiv 2 ℚ), map_natCast]
    exact ⟨⟨_, fun _ => (2 : ℚ)⁻¹, funext fun _ => by norm_num, funext fun _ => by norm_num⟩, rfl⟩
  have hI : Ideal.span {((2 : ℕ) : TruncatedWittVector 2 1 ℚ)} = ⊤ :=
    Ideal.span_singleton_eq_top.2 (by
      rw [← map_natCast (WittVector.truncate (p := 2) (R := ℚ) 1)]
      exact h1.map _)
  refine ⟨fun x y => AdicCompletion.ext fun n => @Subsingleton.elim _ ?_ _ _⟩
  rw [Submodule.Quotient.subsingleton_iff, hI, Ideal.top_pow, Submodule.top_smul]

section Cont

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The completed differential is `AdicCompletion.map` of `d` on the degree-`i` piece. -/
theorem continuousD_apply (W : FVProcomplex p A B) (r i : ℕ)
    (x : AdicCompletion (Ideal.span {(p : TruncatedWittVector p r A)}) (W.grade r i)) :
    W.continuousD r i x = AdicCompletion.map (Ideal.span {(p : TruncatedWittVector p r A)})
      ((W.d r).restrict fun y hy => W.d_mem r i y hy) x :=
  rfl

/-- The completed differential extends `d`: `d(ι x) = ι(d x)` for `ι : W_r^i → W_rΩ^{i,cont}`. -/
theorem continuousD_of (W : FVProcomplex p A B) (r i : ℕ) (x : W.grade r i) :
    W.continuousD r i (AdicCompletion.of _ _ x) =
      AdicCompletion.of _ _ ⟨W.d r x, W.d_mem r i x x.2⟩ := by
  rw [continuousD_apply, AdicCompletion.map_of]
  rfl

/-- `d ∘ d = 0` on the continuous de Rham–Witt complex. -/
theorem continuousD_comp (W : FVProcomplex p A B) (r i : ℕ) :
    W.continuousD r (i + 1) ∘ₗ W.continuousD r i = 0 := by
  have h : ((W.d r).restrict fun y hy => W.d_mem r (i + 1) y hy) ∘ₗ
      ((W.d r).restrict fun y hy => W.d_mem r i y hy) = 0 :=
    LinearMap.ext fun y => Subtype.ext (W.d_d r y)
  refine LinearMap.ext fun x => ?_
  calc W.continuousD r (i + 1) (W.continuousD r i x)
      = AdicCompletion.map _ ((W.d r).restrict fun y hy => W.d_mem r (i + 1) y hy)
          (AdicCompletion.map _ ((W.d r).restrict fun y hy => W.d_mem r i y hy) x) := rfl
    _ = AdicCompletion.map _ (((W.d r).restrict fun y hy => W.d_mem r (i + 1) y hy) ∘ₗ
          ((W.d r).restrict fun y hy => W.d_mem r i y hy)) x :=
        AdicCompletion.map_comp_apply _ _ _ x
    _ = 0 := by rw [h, AdicCompletion.map_zero]; rfl

end Cont

section Ainf

section Eta

variable {C : Type*} [Category C] [Preadditive C] [HasPullbacks C]
  (D : CochainComplex C ℤ) (f : CatCenter C) (hD : ∀ i, Mono (f.app (D.X i)))

/-- `(η_f D)^n = 0` when `D^n = 0`. -/
theorem isZero_eta_X (n : ℤ) (h0 : IsZero (D.X n)) : IsZero ((D.eta f hD).X n) := by
  have hfst : pullback.fst (D.d n (n + 1)) (f.app (D.X (n + 1))) = 0 := h0.eq_of_tgt _ _
  change IsZero (pullback (D.d n (n + 1)) (f.app (D.X (n + 1))))
  rw [IsZero.iff_id_eq_zero]
  apply pullback.hom_ext
  · exact h0.eq_of_tgt _ _
  · rw [← cancel_mono (f.app _)]
    simp only [Category.assoc, ← pullback.condition, hfst, zero_comp, comp_zero]

/-- `(η_f D)^n ≅ D^n` when `D^{n+1} = 0`. -/
def etaXIso (n : ℤ) (h1 : IsZero (D.X (n + 1))) : (D.eta f hD).X n ≅ D.X n where
  hom := pullback.fst (D.d n (n + 1)) (f.app (D.X (n + 1)))
  inv := pullback.lift (𝟙 (D.X n)) 0 (h1.eq_of_tgt _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact h1.eq_of_tgt _ _
  inv_hom_id := pullback.lift_fst _ _ _

end Eta

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  (ε : PreTilt O p)

/-- `ξ̃_1 = φ(ξ) = 1 + [ε] + ⋯ + [ε]^{p-1}`. -/
theorem xiTilde_one :
    Ainf.xiTilde ε 1 = ∑ i ∈ Finset.range p, WittVector.teichmuller p ε ^ i := by
  have h : Ainf.xiTilde ε 1 =
      1 * WittVector.map (iterateFrobenius (PreTilt O p) p 1) (Ainf.xi ε) := rfl
  rw [h, one_mul, Ainf.xi, map_sum]
  simp only [map_pow, WittVector.map_teichmuller, iterateFrobenius_def, pow_one,
    frobeniusEquiv_symm_pow_p]

/-- BMS Lemma 3.23: `μ ξ̃_r = [ε^{p^r}] - 1 = φ^r(μ)`. -/
theorem mu_mul_xiTilde (r : ℕ) :
    Ainf.mu ε * Ainf.xiTilde ε r = WittVector.teichmuller p (ε ^ p ^ r) - 1 := by
  induction r with
  | zero => simp [Ainf.xiTilde, Ainf.mu]
  | succ r ih =>
    have hε : ((frobeniusEquiv (PreTilt O p) p).symm ε) ^ p ^ (r + 1) = ε ^ p ^ r := by
      rw [pow_succ', pow_mul, frobeniusEquiv_symm_pow_p]
    rw [Ainf.xiTilde, ← mul_assoc, ih, Ainf.xi, map_sum]
    simp only [map_pow, WittVector.map_teichmuller, iterateFrobenius_def, hε]
    rw [mul_geom_sum]
    simp only [← map_pow, ← pow_mul, ← pow_succ]

/-- `W_0^n(D) = 0`: `ξ̃_0 = 1` and the cone of the identity is contractible. -/
theorem wittGroup_zero (D : CochainComplex (ModuleCat.{u} (Ainf O p)) ℤ)
    (hD : ∀ i, Mono ((Linear.toCatCenter (Ainf O p) _ (Ainf.mu ε)).app (D.X i))) (n : ℕ) :
    IsZero (Ainf.wittGroup ε D hD 0 n) := by
  have key : ∀ (K : CochainComplex (ModuleCat.{u} (Ainf O p)) ℤ) (φ : K ⟶ K), φ = 𝟙 K →
      IsZero ((CochainComplex.mappingCone φ).homology (n : ℤ)) := by
    rintro K φ rfl
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id,
      (CochainComplex.mappingCone.homotopyToZeroOfId K).homologyMap_eq,
      HomologicalComplex.homologyMap_zero]
  exact key _ _ (by simp [Ainf.xiTilde])

/-- `W_r^n(D)` is the cohomology of `CochainComplex.mappingCone` of `ξ̃_r` on `η_μ D`. -/
theorem wittGroup_eq_homology (D : CochainComplex (ModuleCat.{u} (Ainf O p)) ℤ)
    (hD : ∀ i, Mono ((Linear.toCatCenter (Ainf O p) _ (Ainf.mu ε)).app (D.X i))) (r n : ℕ) :
    Ainf.wittGroup ε D hD r n =
      (CochainComplex.mappingCone (Ainf.xiTilde ε r • 𝟙 (D.eta _ hD))).homology (n : ℤ) :=
  rfl

/-- `W_r^0(M[0]) ≅ M/ξ̃_r M` for a module `M` in degree `0` on which `μ` acts injectively:
`(η_μ M[0])^0 = M`, and `H^0` of the cone of `ξ̃_r` on it is the cokernel of `ξ̃_r`. -/
theorem wittGroup_single (M : ModuleCat.{u} (Ainf O p))
    (hD : ∀ i, Mono ((Linear.toCatCenter (Ainf O p) _ (Ainf.mu ε)).app
      (((CochainComplex.singleFunctor (ModuleCat.{u} (Ainf O p)) 0).obj M).X i))) (r : ℕ) :
    Nonempty (Ainf.wittGroup ε ((CochainComplex.singleFunctor _ 0).obj M) hD r 0 ≅
      ModuleCat.of (Ainf O p)
        (M ⧸ (Ideal.span {Ainf.xiTilde ε r} • ⊤ : Submodule (Ainf O p) M))) := by
  set E := ((CochainComplex.singleFunctor (ModuleCat.{u} (Ainf O p)) 0).obj M).eta _ hD
  set φ : E ⟶ E := Ainf.xiTilde ε r • 𝟙 E
  set C := CochainComplex.mappingCone φ
  have hZ : ∀ n : ℤ, n ≠ 0 → IsZero (E.X n) := fun n hn =>
    isZero_eta_X _ _ hD n (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
  let e₀ : E.X 0 ≅ M := etaXIso _ _ hD 0 (HomologicalComplex.isZero_single_obj_X _ _ _ _
    (by norm_num)) ≪≫ HomologicalComplex.singleObjXSelf _ 0 M
  let e₁ : C.X (-1) ≅ M :=
    { hom := (CochainComplex.mappingCone.fst φ).1.v (-1) 0 (by norm_num) ≫ e₀.hom
      inv := e₀.inv ≫ (CochainComplex.mappingCone.inl φ).v 0 (-1) (by norm_num)
      hom_inv_id := by
        rw [Category.assoc, e₀.hom_inv_id_assoc,
          ← CochainComplex.mappingCone.id_X φ (-1) 0 (by norm_num),
          (hZ (-1) (by norm_num)).eq_of_tgt ((CochainComplex.mappingCone.snd φ).v (-1) (-1)
            (add_zero _)) 0, zero_comp, add_zero]
      inv_hom_id := by simp }
  let e₂ : C.X 0 ≅ M :=
    { hom := (CochainComplex.mappingCone.snd φ).v 0 0 (add_zero _) ≫ e₀.hom
      inv := e₀.inv ≫ (CochainComplex.mappingCone.inr φ).f 0
      hom_inv_id := by
        rw [Category.assoc, e₀.hom_inv_id_assoc,
          ← CochainComplex.mappingCone.id_X φ 0 1 (by norm_num),
          (hZ 1 (by norm_num)).eq_of_tgt ((CochainComplex.mappingCone.fst φ).1.v 0 1
            (by norm_num)) 0, zero_comp, zero_add]
      inv_hom_id := by simp }
  have hd : C.d 0 1 = 0 := by
    apply CochainComplex.mappingCone.ext_to φ 1 2 (by norm_num)
    · exact (hZ 2 (by norm_num)).eq_of_tgt _ _
    · exact (hZ 1 (by norm_num)).eq_of_tgt _ _
  have w : C.d (-1) 0 ≫ e₂.hom = e₁.hom ≫ (Ainf.xiTilde ε r • 𝟙 M) := by
    simp only [e₁, e₂, ← Category.assoc]
    rw [CochainComplex.mappingCone.d_snd_v φ (-1) 0 (by norm_num),
      (hZ (-1) (by norm_num)).eq_of_src (E.d (-1) 0) 0, comp_zero, add_zero]
    simp [φ, e₀]
  have hr : LinearMap.range (Ainf.xiTilde ε r • 𝟙 M).hom =
      (Ideal.span {Ainf.xiTilde ε r} • ⊤ : Submodule (Ainf O p) M) := by
    rw [Submodule.ideal_span_singleton_smul]
    ext x
    simp [Submodule.mem_smul_pointwise_iff_exists, eq_comm]
  exact ⟨C.isoHomologyι 0 1 (by simp) hd ≪≫
    (C.opcyclesIsCokernel (-1) 0 (by simp)).coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    cokernel.mapIso _ _ e₁ e₂ w ≪≫ ModuleCat.cokernelIsoRangeQuotient _ ≪≫
    (Submodule.quotEquivOfEq _ _ hr).toModuleIso⟩

end Ainf

end DeRhamWittRelativeSanity

namespace DeRhamWittRelativeSanity

section EpsOne

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- At `ε = 1`, `μ = [1] - 1 = 0`, which is not a non-zero-divisor of `A_inf(O)` (a nonzero
ring, as `p` is not a unit in `O`). BMS §11.1.2 has `μ` a non-zero-divisor for
`ε = (1, ζ_p, ζ_{p²}, …)`; here that is the field `muRegular` of `Ainf.CyclotomicRegime`. -/
theorem not_isSMulRegular_mu_one :
    ¬ IsSMulRegular (Ainf O p) (Ainf.mu (1 : PreTilt O p)) := by
  intro h
  have hmu : Ainf.mu (1 : PreTilt O p) = 0 := by rw [Ainf.mu, map_one, sub_self]
  have : Nontrivial (PreTilt O p) := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  exact zero_ne_one (α := Ainf O p)
    (h (by rw [hmu, zero_smul, zero_smul] : Ainf.mu (1 : PreTilt O p) • (0 : Ainf O p) = Ainf.mu 1 • 1))

/-- At `ε = 1`, `μ = 0`, so `μ` acting injectively on the terms of `D` forces every term of `D`
to be `0`, and `W_r^n(D) = 0` for every `D`, `r`, `n`: off the cyclotomic regime of BMS
§11.1.2 the value can be degenerate. -/
theorem wittGroup_junk_at_eps_one (D : CochainComplex (ModuleCat.{u} (Ainf O p)) ℤ)
    (hD : ∀ i, Mono ((Linear.toCatCenter (Ainf O p) _ (Ainf.mu (1 : PreTilt O p))).app (D.X i)))
    (r n : ℕ) : IsZero (Ainf.wittGroup (1 : PreTilt O p) D hD r n) := by
  have hmu : Ainf.mu (1 : PreTilt O p) = 0 := by rw [Ainf.mu, map_one, sub_self]
  have hX : ∀ i, IsZero (D.X i) := fun i => by
    have h := hD i
    have e : (Linear.toCatCenter (Ainf O p) (ModuleCat.{u} (Ainf O p))
        (Ainf.mu (1 : PreTilt O p))).app (D.X i) = 0 := by
      rw [hmu, map_zero]
      rfl
    rw [e] at h
    exact IsZero.of_mono_zero (D.X i) (D.X i)
  have hE : ∀ i, IsZero ((D.eta _ hD).X i) := fun i => isZero_eta_X _ _ hD i (hX i)
  have key : ∀ (K : CochainComplex (ModuleCat.{u} (Ainf O p)) ℤ) (φ : K ⟶ K), φ = 𝟙 K →
      IsZero ((CochainComplex.mappingCone φ).homology (n : ℤ)) := by
    rintro K φ rfl
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id,
      (CochainComplex.mappingCone.homotopyToZeroOfId K).homologyMap_eq,
      HomologicalComplex.homologyMap_zero]
  exact key _ _ (HomologicalComplex.hom_ext _ _ fun i => (hE i).eq_of_src _ _)

end EpsOne

end DeRhamWittRelativeSanity
