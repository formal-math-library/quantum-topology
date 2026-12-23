import Canon.RepresentationTheory.Smooth.FiniteFunction

noncomputable section

namespace MulAction.Sanity

/-- `ℤ` written multiplicatively is infinite. -/
theorem infinite_multiplicative_int : Infinite (Multiplicative ℤ) :=
  inferInstanceAs (Infinite ℤ)

/-- A subspace of `ι → ℂ`, `ι` infinite, containing every point mass is infinite-dimensional. -/
theorem not_finiteDimensional_of_forall_single_mem {ι : Type*} [DecidableEq ι] [Infinite ι]
    (W : Submodule ℂ (ι → ℂ)) (hW : ∀ i, (Pi.single i 1 : ι → ℂ) ∈ W) :
    ¬FiniteDimensional ℂ W := fun _ =>
  Module.Finite.not_linearIndependent_of_infinite (R := ℂ) (M := W) (fun i => ⟨_, hW i⟩)
    (LinearIndependent.of_comp W.subtype (Pi.linearIndependent_single_one ι ℂ))

/-- The translate of `F` by `h` is `x ↦ F(h⁻¹ • x)`. -/
@[simp]
theorem translateRep_apply {H X : Type*} [Group H] [MulAction H X] (h : H) (F : X → ℂ) (x : X) :
    translateRep H X h F x = F (h⁻¹ • x) :=
  rfl

/-- The function `n ↦ a^n` on `ℤ` written multiplicatively. -/
def powFun (a : ℂ) (n : Multiplicative ℤ) : ℂ :=
  a ^ Multiplicative.toAdd n

/-- The character `h ↦ a^{-h}` of `ℤ` written multiplicatively, for `a ≠ 0`. -/
def invChar (a : ℂ) (ha : a ≠ 0) : Multiplicative ℤ →* ℂˣ where
  toFun h := Units.mk0 (a ^ (-Multiplicative.toAdd h)) (zpow_ne_zero _ ha)
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp [zpow_add₀ ha, mul_comm])

theorem powFun_ne_zero (a : ℂ) : powFun a ≠ 0 := fun h0 => by
  simpa [powFun] using congr_fun h0 1

theorem translateRep_powFun (a : ℂ) (ha : a ≠ 0) (h : Multiplicative ℤ) :
    translateRep (Multiplicative ℤ) (Multiplicative ℤ) h (powFun a) = (invChar a ha h : ℂ) • powFun a := by
  funext x
  simp [powFun, invChar, zpow_add₀ ha]

theorem span_translates_powFun_le (a : ℂ) (ha : a ≠ 0) :
    Submodule.span ℂ (Set.range fun h => translateRep (Multiplicative ℤ) (Multiplicative ℤ) h
      (powFun a)) ≤ ℂ ∙ powFun a :=
  Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨_, (translateRep_powFun a ha h).symm⟩)

theorem powFun_mem (a : ℂ) (ha : a ≠ 0) :
    powFun a ∈ finiteFunctions (Multiplicative ℤ) (Multiplicative ℤ) := by
  change FiniteDimensional ℂ (Submodule.span ℂ _)
  have : FiniteDimensional ℂ (ℂ ∙ powFun a) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  refine Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ powFun a) (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
  exact Submodule.mem_span_singleton.2 ⟨_, (translateRep_powFun a ha h).symm⟩

theorem sub_pow_smul_powFun (a : ℂ) (ha : a ≠ 0) (h : Multiplicative ℤ) (μ : ℂ) (k : ℕ)
    (c : ℂ) : ((translateRep (Multiplicative ℤ) (Multiplicative ℤ) h - μ • (1 : Module.End ℂ (Multiplicative ℤ → ℂ))) ^ k)
      (c • powFun a) = (((invChar a ha h : ℂ) - μ) ^ k * c) • powFun a := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    have h1 : (translateRep (Multiplicative ℤ) (Multiplicative ℤ) h - μ • (1 : Module.End ℂ (Multiplicative ℤ → ℂ)))
        (c • powFun a) = (((invChar a ha h : ℂ) - μ) * c) • powFun a := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul,
        translateRep_powFun a ha, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [pow_succ, Module.End.mul_apply, h1, ih, pow_succ, mul_assoc]

/-- Translating the coordinate `n ↦ n` by `1` gives `n ↦ n - 1`: its value at `5` is `4`
(the convention `F(h • x)` gives `6`). -/
theorem translateRep_coord_apply :
    translateRep (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative.ofAdd 1)
      (fun n : Multiplicative ℤ => ((Multiplicative.toAdd n : ℤ) : ℂ)) (Multiplicative.ofAdd 5) = 4 := by
  norm_num [translateRep_apply]

/-- Agreement with Mathlib's `LinearMap.funLeft`: translation by `1` on `ℤ` is precomposition
with `n ↦ n - 1`. -/
theorem translateRep_eq_funLeft :
    translateRep (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative.ofAdd 1) =
      LinearMap.funLeft ℂ ℂ fun n => Multiplicative.ofAdd (-1) * n :=
  rfl

/-- Example: on a finite `H`-set every function is `H`-finite. -/
theorem mem_finiteFunctions_of_finite {H X : Type*} [Group H] [MulAction H X] [Finite X]
    (F : X → ℂ) : F ∈ finiteFunctions H X := by
  change FiniteDimensional ℂ (Submodule.span ℂ _)
  infer_instance

/-- `n ↦ 2^n` on `ℤ` is `ℤ`-finite (its translates span a line) although it has infinitely many
distinct translates and infinitely many values. -/
theorem powFun_two_mem_finiteFunctions :
    powFun 2 ∈ finiteFunctions (Multiplicative ℤ) (Multiplicative ℤ) :=
  powFun_mem 2 two_ne_zero

/-- The point mass at `1` on `ℤ` is not `ℤ`-finite: its translates are the point masses at every
`n`, linearly independent. -/
theorem single_one_notMem_finiteFunctions :
    (Pi.single 1 1 : Multiplicative ℤ → ℂ) ∉ finiteFunctions (Multiplicative ℤ) (Multiplicative ℤ)
    := by
  intro hF
  change FiniteDimensional ℂ (Submodule.span ℂ _) at hF
  have := infinite_multiplicative_int
  refine not_finiteDimensional_of_forall_single_mem _ (fun n => ?_) hF
  refine Submodule.subset_span ⟨fun x => n⁻¹ • x, ⟨n, rfl⟩, funext fun x => ?_⟩
  by_cases hx : x = n
  · subst hx
    simp
  · simp [hx, inv_mul_eq_one, Ne.symm hx]

/-- The eigenfunction `n ↦ 2^n`, with `h · F = 2^{-h} F`, has exactly one
associated character, `h ↦ 2^{-h}`. -/
theorem genEigencharacters_powFun_two :
    genEigencharacters (⟨powFun 2, powFun_mem 2 two_ne_zero⟩ :
      finiteFunctions (Multiplicative ℤ) (Multiplicative ℤ)) = {invChar 2 two_ne_zero} := by
  ext χ
  simp only [genEigencharacters, Set.mem_ofPred_eq, Set.mem_singleton_iff, Submodule.ne_bot_iff,
    Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
  constructor
  · rintro ⟨w, ⟨hwW, hwE⟩, hw0⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (span_translates_powFun_le 2 two_ne_zero hwW)
    have hc : c ≠ 0 := by
      rintro rfl
      exact hw0 (zero_smul _ _)
    refine MonoidHom.ext fun h => Units.ext ?_
    obtain ⟨k, hk⟩ := hwE h
    rw [sub_pow_smul_powFun 2 two_ne_zero h] at hk
    have h2 : ((invChar 2 two_ne_zero h : ℂ) - χ h) ^ k * c = 0 := by
      simpa [powFun] using congr_fun hk 1
    exact (sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h2).resolve_right hc))).symm
  · rintro rfl
    refine ⟨powFun 2, ⟨Submodule.subset_span ⟨1, by simp⟩, fun h => ⟨1, ?_⟩⟩, powFun_ne_zero 2⟩
    simpa using sub_pow_smul_powFun 2 two_ne_zero h (invChar 2 two_ne_zero h) 1 1

/-- The zero function (whose translates span `0`) has no associated character. -/
theorem genEigencharacters_zero {H X : Type*} [CommGroup H] [MulAction H X] :
    genEigencharacters (0 : finiteFunctions H X) = ∅ := by
  ext χ
  simp [genEigencharacters]

/-- `n ↦ 2^n + 3^n` has `h ↦ 2^{-h}` among its associated characters, although it is not itself a
generalized eigenvector for it: `2^n = 6 · (translate by 1) - 2 · F` lies in the span. -/
theorem invChar_two_mem_genEigencharacters_add :
    invChar 2 two_ne_zero ∈ genEigencharacters (⟨powFun 2 + powFun 3,
      add_mem (powFun_mem 2 two_ne_zero) (powFun_mem 3 three_ne_zero)⟩ :
        finiteFunctions (Multiplicative ℤ) (Multiplicative ℤ)) := by
  simp only [genEigencharacters, Set.mem_ofPred_eq, Submodule.ne_bot_iff, Submodule.mem_inf,
    Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
  refine ⟨powFun 2, ⟨?_, fun h => ⟨1, ?_⟩⟩, powFun_ne_zero 2⟩
  · have e : powFun 2 =
        (6 : ℂ) • translateRep (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative.ofAdd 1) (powFun 2 + powFun 3) -
          (2 : ℂ) • translateRep (Multiplicative ℤ) (Multiplicative ℤ) 1 (powFun 2 + powFun 3) := by
      rw [map_add, translateRep_powFun 2 two_ne_zero, translateRep_powFun 3 three_ne_zero,
        (translateRep (Multiplicative ℤ) (Multiplicative ℤ)).map_one, Module.End.one_apply]
      funext x
      simp [invChar]
      ring
    have hmem := Submodule.sub_mem _ (Submodule.smul_mem (Submodule.span ℂ (Set.range fun h =>
      translateRep (Multiplicative ℤ) (Multiplicative ℤ) h (powFun 2 + powFun 3))) (6 : ℂ)
        (Submodule.subset_span ⟨Multiplicative.ofAdd 1, rfl⟩))
      (Submodule.smul_mem _ (2 : ℂ) (Submodule.subset_span ⟨1, rfl⟩))
    rw [← e] at hmem
    exact hmem
  · simpa using sub_pow_smul_powFun 2 two_ne_zero h (invChar 2 two_ne_zero h) 1 1

end MulAction.Sanity

