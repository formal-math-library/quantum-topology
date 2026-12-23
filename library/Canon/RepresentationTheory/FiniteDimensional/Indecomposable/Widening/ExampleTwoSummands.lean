import Canon.RepresentationTheory.FiniteDimensional.Indecomposable
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Prod


namespace PrincipalIndecomposableExample

theorem isIndecomposable_of_forall_generates {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] (h : ∀ x y : M, x ≠ 0 → ∃ r : R, r • x = y) :
    Module.IsIndecomposable R M := by
  refine ⟨inferInstance, fun N₁ N₂ hc => ?_⟩
  by_cases h₁ : N₁ = ⊥
  · exact Or.inl h₁
  · right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁
    have htop : N₁ = ⊤ := by
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨r, rfl⟩ := h x y hx0
      exact N₁.smul_mem r hx
    exact eq_bot_of_top_isCompl (htop ▸ hc)

theorem isIndecomposable_of_linearEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hN : Module.IsIndecomposable R N) (e : M ≃ₗ[R] N) :
    Module.IsIndecomposable R M := by
  refine ⟨@Equiv.nontrivial _ _ e.toEquiv hN.1, fun N₁ N₂ hc => ?_⟩
  let f := Submodule.orderIsoMapComap e
  rcases hN.2 (f N₁) (f N₂) (f.isCompl hc) with h | h
  · exact Or.inl (f.injective (h.trans f.map_bot.symm))
  · exact Or.inr (f.injective (h.trans f.map_bot.symm))

theorem isIndecomposable_of_isPrincipalIndecomposable {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (h : Module.IsPrincipalIndecomposable R M) : Module.IsIndecomposable R M := by
  obtain ⟨_, P, -, hP, i, ⟨e⟩⟩ := h
  exact isIndecomposable_of_linearEquiv (hP i) e

def firstLine : Submodule (ℂ × ℂ) (ℂ × ℂ) where
  carrier := {x | x.2 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.snd_add] at *
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Prod.snd_mul] at *
    rw [hx, mul_zero]

def secondLine : Submodule (ℂ × ℂ) (ℂ × ℂ) where
  carrier := {x | x.1 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add] at *
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Prod.fst_mul] at *
    rw [hx, mul_zero]

theorem mem_firstLine {x : ℂ × ℂ} : x ∈ firstLine ↔ x.2 = 0 := Iff.rfl

theorem mem_secondLine {x : ℂ × ℂ} : x ∈ secondLine ↔ x.1 = 0 := Iff.rfl

theorem firstLine_eq_span :
    firstLine = Submodule.span (ℂ × ℂ) {((1 : ℂ), (0 : ℂ))} := by
  ext x
  rw [mem_firstLine, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨(x.1, 0), Prod.ext ?_ ?_⟩
    · simp
    · simp [hx]
  · rintro ⟨a, rfl⟩
    simp

theorem isCompl_firstLine_secondLine : IsCompl firstLine secondLine := by
  refine ⟨Submodule.disjoint_def.2 fun x h₁ h₂ => Prod.ext h₂ h₁, codisjoint_iff.2 ?_⟩
  refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2 ⟨(x.1, 0), ?_, (0, x.2), ?_, ?_⟩
  · exact mem_firstLine.2 rfl
  · exact mem_secondLine.2 rfl
  · simp

def lines : Fin 2 → Submodule (ℂ × ℂ) (ℂ × ℂ) := ![firstLine, secondLine]

theorem isInternal_lines : DirectSum.IsInternal lines := by
  rw [DirectSum.isInternal_submodule_iff_isCompl lines (i := 0) (j := 1) (by decide)
    (by ext k; fin_cases k <;> simp)]
  exact isCompl_firstLine_secondLine

theorem isIndecomposable_firstLine : Module.IsIndecomposable (ℂ × ℂ) firstLine := by
  have : Nontrivial firstLine :=
    ⟨⟨⟨(1, 0), mem_firstLine.2 rfl⟩, 0, fun h => by
      simpa using congrArg (fun z : firstLine => (z : ℂ × ℂ).1) h⟩⟩
  refine isIndecomposable_of_forall_generates fun x y hx => ?_
  have hx2 : (x : ℂ × ℂ).2 = 0 := x.2
  have hy2 : (y : ℂ × ℂ).2 = 0 := y.2
  have hx1 : (x : ℂ × ℂ).1 ≠ 0 := fun h => hx (Subtype.ext (Prod.ext h hx2))
  refine ⟨((y : ℂ × ℂ).1 / (x : ℂ × ℂ).1, 0), Subtype.ext (Prod.ext ?_ ?_)⟩
  · simp [div_mul_cancel₀ _ hx1]
  · simp [hy2]

theorem isIndecomposable_secondLine : Module.IsIndecomposable (ℂ × ℂ) secondLine := by
  have : Nontrivial secondLine :=
    ⟨⟨⟨(0, 1), mem_secondLine.2 rfl⟩, 0, fun h => by
      simpa using congrArg (fun z : secondLine => (z : ℂ × ℂ).2) h⟩⟩
  refine isIndecomposable_of_forall_generates fun x y hx => ?_
  have hx1 : (x : ℂ × ℂ).1 = 0 := x.2
  have hy1 : (y : ℂ × ℂ).1 = 0 := y.2
  have hx2 : (x : ℂ × ℂ).2 ≠ 0 := fun h => hx (Subtype.ext (Prod.ext hx1 h))
  refine ⟨(0, (y : ℂ × ℂ).2 / (x : ℂ × ℂ).2), Subtype.ext (Prod.ext ?_ ?_)⟩
  · simp [hy1]
  · simp [div_mul_cancel₀ _ hx2]

theorem isIndecomposable_lines (i : Fin 2) : Module.IsIndecomposable (ℂ × ℂ) (lines i) := by
  fin_cases i
  · exact isIndecomposable_firstLine
  · exact isIndecomposable_secondLine

theorem isPrincipalIndecomposable_firstLine :
    Module.IsPrincipalIndecomposable (ℂ × ℂ) firstLine :=
  ⟨2, lines, isInternal_lines, isIndecomposable_lines, 0, ⟨LinearEquiv.refl _ _⟩⟩

theorem isPrincipalIndecomposable_secondLine :
    Module.IsPrincipalIndecomposable (ℂ × ℂ) secondLine :=
  ⟨2, lines, isInternal_lines, isIndecomposable_lines, 1, ⟨LinearEquiv.refl _ _⟩⟩

theorem firstLine_ne_secondLine :
    ((1 : ℂ), (0 : ℂ)) ∈ firstLine ∧ ((1 : ℂ), (0 : ℂ)) ∉ secondLine ∧
      firstLine ≠ ⊥ ∧ secondLine ≠ ⊥ := by
  refine ⟨mem_firstLine.2 rfl, fun h => one_ne_zero (mem_secondLine.1 h), ?_, ?_⟩
  · intro h
    have h' : ((1 : ℂ), (0 : ℂ)) ∈ firstLine := mem_firstLine.2 rfl
    rw [h, Submodule.mem_bot] at h'
    simpa using congrArg Prod.fst h'
  · intro h
    have h' : ((0 : ℂ), (1 : ℂ)) ∈ secondLine := mem_secondLine.2 rfl
    rw [h, Submodule.mem_bot] at h'
    simpa using congrArg Prod.snd h'

theorem not_isIndecomposable_regular : ¬ Module.IsIndecomposable (ℂ × ℂ) (ℂ × ℂ) := by
  rintro ⟨-, h⟩
  obtain ⟨-, -, h₁, h₂⟩ := firstLine_ne_secondLine
  rcases h _ _ isCompl_firstLine_secondLine with h' | h'
  · exact h₁ h'
  · exact h₂ h'

theorem not_isPrincipalIndecomposable_regular :
    ¬ Module.IsPrincipalIndecomposable (ℂ × ℂ) (ℂ × ℂ) :=
  fun h => not_isIndecomposable_regular (isIndecomposable_of_isPrincipalIndecomposable h)

abbrev firstCoordinateModule : Module (ℂ × ℂ) ℂ := Module.compHom ℂ (RingHom.fst ℂ ℂ)

def firstCoordinateEquiv :
    letI := firstCoordinateModule
    ℂ ≃ₗ[ℂ × ℂ] firstLine :=
  letI := firstCoordinateModule
  { toFun := fun a => ⟨(a, 0), mem_firstLine.2 rfl⟩
    invFun := fun x => (x : ℂ × ℂ).1
    map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
    map_smul' := fun c _ => Subtype.ext (Prod.ext rfl (mul_zero c.2).symm)
    left_inv := fun _ => rfl
    right_inv := fun x => Subtype.ext (Prod.ext rfl x.2.symm) }

theorem isPrincipalIndecomposable_firstCoordinate :
    letI := firstCoordinateModule
    Module.IsPrincipalIndecomposable (ℂ × ℂ) ℂ :=
  letI := firstCoordinateModule
  ⟨2, lines, isInternal_lines, isIndecomposable_lines, 0, ⟨firstCoordinateEquiv⟩⟩

theorem isPrincipalIndecomposable_firstLine_and_not_isIndecomposable_regular :
    Module.IsPrincipalIndecomposable (ℂ × ℂ) firstLine ∧
      ¬ Module.IsIndecomposable (ℂ × ℂ) (ℂ × ℂ) :=
  ⟨isPrincipalIndecomposable_firstLine, not_isIndecomposable_regular⟩


def upperTriangular : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro M N hM hN
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
  add_mem' := by
    intro M N hM hN
    simp only [Set.mem_ofPred_eq] at *
    simp [hM, hN]
  algebraMap_mem' := fun r => by
    simp [Algebra.algebraMap_eq_smul_one]

def ut (a b c : ℂ) : upperTriangular := ⟨!![a, b; 0, c], rfl⟩

@[simp] theorem coe_ut (a b c : ℂ) :
    ((ut a b c : upperTriangular) : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; 0, c] := rfl

theorem exists_eq_ut (x : upperTriangular) : ∃ a b c : ℂ, x = ut a b c := by
  have h : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := x.2
  refine ⟨(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  fin_cases i <;> fin_cases j <;> simp [h]

theorem ut_eq_ut {a b c a' b' c' : ℂ} : ut a b c = ut a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h' := congrArg (fun x : upperTriangular => (x : Matrix (Fin 2) (Fin 2) ℂ)) h
    simp only [coe_ut] at h'
    exact ⟨by simpa using congrFun (congrFun h' 0) 0, by simpa using congrFun (congrFun h' 0) 1,
      by simpa using congrFun (congrFun h' 1) 1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem ut_mul (a b c a' b' c' : ℂ) :
    ut a b c * ut a' b' c' = ut (a * a') (a * b' + b * c') (c * c') := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem ut_add (a b c a' b' c' : ℂ) :
    ut a b c + ut a' b' c' = ut (a + a') (b + b') (c + c') := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp

theorem ut_zero : ut 0 0 0 = 0 := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp

def firstColumn : Submodule upperTriangular upperTriangular where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0}
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
    obtain ⟨a', b', c', rfl⟩ := exists_eq_ut y
    simp only [Set.mem_ofPred_eq, coe_ut, ut_add] at *
    simp_all
  zero_mem' := by
    rw [← ut_zero]
    simp
  smul_mem' := by
    intro r x hx
    obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
    obtain ⟨a', b', c', rfl⟩ := exists_eq_ut r
    simp only [Set.mem_ofPred_eq, coe_ut, smul_eq_mul, ut_mul] at *
    simp_all

def secondColumn : Submodule upperTriangular upperTriangular where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0}
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
    obtain ⟨a', b', c', rfl⟩ := exists_eq_ut y
    simp only [Set.mem_ofPred_eq, coe_ut, ut_add] at *
    simp_all
  zero_mem' := by
    rw [← ut_zero]
    simp
  smul_mem' := by
    intro r x hx
    obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
    obtain ⟨a', b', c', rfl⟩ := exists_eq_ut r
    simp only [Set.mem_ofPred_eq, coe_ut, smul_eq_mul, ut_mul] at *
    simp_all

theorem ut_mem_firstColumn {a b c : ℂ} : ut a b c ∈ firstColumn ↔ b = 0 ∧ c = 0 := by
  show (ut a b c : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (ut a b c : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0
    ↔ _
  simp

theorem ut_mem_secondColumn {a b c : ℂ} : ut a b c ∈ secondColumn ↔ a = 0 := by
  show (ut a b c : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 ↔ _
  simp

theorem isCompl_firstColumn_secondColumn : IsCompl firstColumn secondColumn := by
  refine ⟨Submodule.disjoint_def.2 fun x h₁ h₂ => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
    obtain ⟨rfl, rfl⟩ := ut_mem_firstColumn.1 h₁
    obtain rfl := ut_mem_secondColumn.1 h₂
    exact ut_zero
  · obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
    refine Submodule.mem_sup.2 ⟨ut a 0 0, ut_mem_firstColumn.2 ⟨rfl, rfl⟩, ut 0 b c,
      ut_mem_secondColumn.2 rfl, ?_⟩
    rw [ut_add]
    simp

def columns : Fin 2 → Submodule upperTriangular upperTriangular := ![firstColumn, secondColumn]

theorem isInternal_columns : DirectSum.IsInternal columns := by
  rw [DirectSum.isInternal_submodule_iff_isCompl columns (i := 0) (j := 1) (by decide)
    (by ext k; fin_cases k <;> simp)]
  exact isCompl_firstColumn_secondColumn

theorem isIndecomposable_firstColumn : Module.IsIndecomposable upperTriangular firstColumn := by
  have : Nontrivial firstColumn :=
    ⟨⟨⟨ut 1 0 0, ut_mem_firstColumn.2 ⟨rfl, rfl⟩⟩, 0, fun h => by
      have h' := congrArg (fun z : firstColumn => (z : upperTriangular)) h
      simp only [Submodule.coe_zero, ← ut_zero, ut_eq_ut] at h'
      exact one_ne_zero h'.1⟩⟩
  refine isIndecomposable_of_forall_generates fun x y hx => ?_
  obtain ⟨x, hxm⟩ := x
  obtain ⟨y, hym⟩ := y
  obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
  obtain ⟨a', b', c', rfl⟩ := exists_eq_ut y
  obtain ⟨rfl, rfl⟩ := ut_mem_firstColumn.1 hxm
  obtain ⟨rfl, rfl⟩ := ut_mem_firstColumn.1 hym
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (Subtype.ext ut_zero)
  refine ⟨ut (a' / a) 0 0, Subtype.ext ?_⟩
  simp only [Submodule.coe_smul, smul_eq_mul, ut_mul, ut_eq_ut]
  exact ⟨div_mul_cancel₀ _ ha, by ring, by ring⟩

def corner : secondColumn := ⟨ut 0 1 0, ut_mem_secondColumn.2 rfl⟩

theorem corner_mem_of_ne_bot {N : Submodule upperTriangular secondColumn} (hN : N ≠ ⊥) :
    corner ∈ N := by
  obtain ⟨⟨x, hxm⟩, hxN, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
  obtain rfl := ut_mem_secondColumn.1 hxm
  by_cases hb : b = 0
  · subst hb
    have hc : c ≠ 0 := by
      rintro rfl
      exact hx (Subtype.ext ut_zero)
    have h : ut 0 (1 / c) 0 • (⟨ut 0 0 c, hxm⟩ : secondColumn) = corner := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_smul, smul_eq_mul, ut_mul, corner, ut_eq_ut]
      exact ⟨by ring, by simp [hc], by ring⟩
    exact h ▸ N.smul_mem _ hxN
  · have h : ut (1 / b) 0 0 • (⟨ut 0 b c, hxm⟩ : secondColumn) = corner := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_smul, smul_eq_mul, ut_mul, corner, ut_eq_ut]
      exact ⟨by ring, by simp [hb], by ring⟩
    exact h ▸ N.smul_mem _ hxN

theorem isIndecomposable_secondColumn : Module.IsIndecomposable upperTriangular secondColumn := by
  have hcorner : corner ≠ 0 := fun h => by
    have h' := congrArg (fun z : secondColumn => (z : upperTriangular)) h
    simp only [corner, Submodule.coe_zero, ← ut_zero, ut_eq_ut] at h'
    exact one_ne_zero h'.2.1
  refine ⟨⟨⟨corner, 0, hcorner⟩⟩, fun N₁ N₂ hc => ?_⟩
  by_contra hne
  rw [not_or] at hne
  exact hcorner (Submodule.disjoint_def.1 hc.disjoint _ (corner_mem_of_ne_bot hne.1)
    (corner_mem_of_ne_bot hne.2))

def cornerLine : Submodule upperTriangular secondColumn where
  carrier := {x | ((x : upperTriangular) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Submodule.coe_add, Subalgebra.coe_add, Matrix.add_apply] at *
    rw [hx, hy, add_zero]
  zero_mem' := by
    show ((0 : upperTriangular) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0
    simp
  smul_mem' := by
    intro r x hx
    obtain ⟨x, hxm⟩ := x
    obtain ⟨a, b, c, rfl⟩ := exists_eq_ut x
    obtain ⟨a', b', c', rfl⟩ := exists_eq_ut r
    simp only [Set.mem_ofPred_eq, Submodule.coe_smul, smul_eq_mul, ut_mul, coe_ut] at *
    simp_all

theorem cornerLine_ne_bot_ne_top : cornerLine ≠ ⊥ ∧ cornerLine ≠ ⊤ := by
  have hcorner : corner ∈ cornerLine := by
    show ((ut 0 1 0 : upperTriangular) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0
    simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Submodule.mem_bot] at hcorner
    have h' := congrArg (fun z : secondColumn => (z : upperTriangular)) hcorner
    simp only [corner, Submodule.coe_zero, ← ut_zero, ut_eq_ut] at h'
    exact one_ne_zero h'.2.1
  · have hm : (⟨ut 0 0 1, ut_mem_secondColumn.2 rfl⟩ : secondColumn) ∈ cornerLine :=
      h ▸ Submodule.mem_top
    have h' : ((ut 0 0 1 : upperTriangular) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := hm
    simp at h'

theorem isIndecomposable_columns (i : Fin 2) :
    Module.IsIndecomposable upperTriangular (columns i) := by
  fin_cases i
  · exact isIndecomposable_firstColumn
  · exact isIndecomposable_secondColumn

theorem isPrincipalIndecomposable_secondColumn :
    Module.IsPrincipalIndecomposable upperTriangular secondColumn :=
  ⟨2, columns, isInternal_columns, isIndecomposable_columns, 1, ⟨LinearEquiv.refl _ _⟩⟩

theorem isPrincipalIndecomposable_firstColumn :
    Module.IsPrincipalIndecomposable upperTriangular firstColumn :=
  ⟨2, columns, isInternal_columns, isIndecomposable_columns, 0, ⟨LinearEquiv.refl _ _⟩⟩

theorem not_isPrincipalIndecomposable_upperTriangular :
    ¬ Module.IsIndecomposable upperTriangular upperTriangular ∧
      ¬ Module.IsPrincipalIndecomposable upperTriangular upperTriangular := by
  have h : ¬ Module.IsIndecomposable upperTriangular upperTriangular := by
    rintro ⟨-, h⟩
    rcases h _ _ isCompl_firstColumn_secondColumn with h' | h'
    · have hm : ut 1 0 0 ∈ firstColumn := ut_mem_firstColumn.2 ⟨rfl, rfl⟩
      rw [h', Submodule.mem_bot, ← ut_zero, ut_eq_ut] at hm
      exact one_ne_zero hm.1
    · have hm : ut 0 0 1 ∈ secondColumn := ut_mem_secondColumn.2 rfl
      rw [h', Submodule.mem_bot, ← ut_zero, ut_eq_ut] at hm
      exact one_ne_zero hm.2.2
  exact ⟨h, fun hP => h (isIndecomposable_of_isPrincipalIndecomposable hP)⟩

end PrincipalIndecomposableExample
