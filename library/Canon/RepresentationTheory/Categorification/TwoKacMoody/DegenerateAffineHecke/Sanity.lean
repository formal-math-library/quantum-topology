import Canon.RepresentationTheory.Categorification.TwoKacMoody.DegenerateAffineHecke

noncomputable section

open FreeAlgebra CategoryTheory QuiverHecke DegenerateAffineHecke

namespace DegenerateAffineHecke.Sanity

/-- The algebra map out of `H̄_n` given by generator values respecting `Rel`. -/
def liftRel {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ} (g : Gen n → A)
    (h : ∀ ⦃a b : FreeAlgebra k (Gen n)⦄, Rel a b → lift k g a = lift k g b) :
    DegenerateAffineHecke k n →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨lift k g, h⟩

/-- `liftRel` on a generator. -/
theorem liftRel_mk {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ} (g : Gen n → A)
    (h : ∀ ⦃a b : FreeAlgebra k (Gen n)⦄, Rel a b → lift k g a = lift k g b) (x : Gen n) :
    liftRel g h (RingQuot.mkAlgHom k Rel (ι k x)) = g x := by
  rw [liftRel, RingQuot.liftAlgHom_mkAlgHom_apply, lift_ι_apply]

/-- The crossing `T_1` of `H̄_2`. -/
abbrev i0 : Fin (2 - 1) := ⟨0, by decide⟩

/-- The only crossing of `H̄_2`. -/
theorem fin21 (i : Fin (2 - 1)) : i = i0 := Fin.ext (show i.1 = 0 by have := i.2; omega)

/-- `lft i0 = 0`. -/
theorem lft_i0 : lft i0 = (0 : Fin 2) := rfl

/-- `rgt i0 = 1`. -/
theorem rgt_i0 : rgt i0 = (1 : Fin 2) := rfl

/-- `s_1 = (0 1)`. -/
theorem sw_i0 (a : Fin 2) : sw i0 a = Equiv.swap 0 1 a := rfl

/-- Generator values `T_1 ↦ ε`, `X_1 ↦ c₀`, `X_2 ↦ c₁` on `H̄_2`. -/
def val2 (ε c₀ c₁ : ℚ) : Gen 2 → ℚ
  | .x a => ![c₀, c₁] a
  | .t _ => ε

/-- Generator values `X_1 ↦ y` on `H̄_1` (there is no `T`). -/
def val1 {A : Type*} (y : A) : Gen 1 → A
  | .x _ => y
  | .t i => absurd i.2 (by omega)

/-- `val1` respects `Rel` (in `H̄_1` only `X_1 X_1 = X_1 X_1` survives). -/
theorem rel_val1 {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (y : A) :
    ∀ ⦃a b : FreeAlgebra k (Gen 1)⦄, Rel a b → lift k (val1 y) a = lift k (val1 y) b := by
  intro a b h
  cases h with
  | comm a b => simp only [map_mul, lift_ι_apply, val1]
  | sq i => exact absurd i.2 (by omega)
  | far i j h => exact absurd i.2 (by omega)
  | braid i j h => exact absurd i.2 (by omega)
  | mixed i a => exact absurd i.2 (by omega)

/-- `H̄_1 ≅ k[X_1]` (no symmetric-group relations for one strand), `X_1 ↦ X`.
Catches a relation that constrains `X_1` alone (e.g. a spurious `X_a² = …`).
Catalogue: qt-def-degenerate-affine-hecke-algebra. -/
theorem oneStrand_equiv (k : Type*) [CommRing k] :
    ∃ e : DegenerateAffineHecke k 1 ≃ₐ[k] Polynomial k, e (X k 0) = Polynomial.X := by
  refine ⟨AlgEquiv.ofAlgHom (liftRel (val1 Polynomial.X) (rel_val1 _))
    (Polynomial.aeval (X k 0)) ?_ ?_, liftRel_mk _ _ (.x 0)⟩
  · apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, Polynomial.aeval_X, AlgHom.id_apply, X, liftRel_mk, val1]
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext g
    cases g with
    | x a =>
      obtain rfl : a = 0 := Subsingleton.elim _ _
      simp only [Function.comp_apply, AlgHom.comp_apply, liftRel_mk, val1, Polynomial.aeval_X,
        AlgHom.id_apply, X]
    | t i => exact absurd i.2 (by omega)

/-- A one-dimensional assignment `T_1 ↦ ε`, `X_1 ↦ c₀`, `X_2 ↦ c₁` with `ε² = 1` and
`ε (c₀ - c₁) = -1` respects the relations of `H̄_2` (trivial: `(1, 0, 1)`; sign: `(-1, 0, -1)`).
Catches the flipped mixed relation and `T_i² = 0`.
Catalogue: qt-def-degenerate-affine-hecke-algebra. -/
theorem rel_val2 {ε c₀ c₁ : ℚ} (hε : ε * ε = 1) (hm : ε * (c₀ - c₁) = -1) :
    ∀ ⦃a b : FreeAlgebra ℚ (Gen 2)⦄, Rel a b →
      lift ℚ (val2 ε c₀ c₁) a = lift ℚ (val2 ε c₀ c₁) b := by
  intro a b h
  cases h with
  | sq i => simp only [map_mul, lift_ι_apply, val2, map_one, hε]
  | far i j h => exact absurd h (by have := i.2; have := j.2; omega)
  | braid i j h => exact absurd h (by have := i.2; have := j.2; omega)
  | comm a b => simp only [map_mul]; exact mul_comm _ _
  | mixed i a =>
    obtain rfl := fin21 i
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
    · rw [show sw i0 0 = 1 by decide, if_pos (show (0 : Fin 2) = lft i0 by decide)]
      simp [val2]; linear_combination hm
    · rw [show sw i0 1 = 0 by decide, if_neg (show ¬ (1 : Fin 2) = lft i0 by decide),
        if_pos (show (1 : Fin 2) = rgt i0 by decide)]
      simp [val2]; linear_combination -hm

/-- Non-instance: `H̄_2` has no character `T_1 ↦ 1`, `X_1 ↦ 1`, `X_2 ↦ 0`
(`T_1 X_1 - X_2 T_1 = -1` forbids it; the opposite sign convention would allow it).
Catalogue: qt-def-degenerate-affine-hecke-algebra. -/
theorem no_flipped_character : ¬ ∃ φ : DegenerateAffineHecke ℚ 2 →ₐ[ℚ] ℚ,
    φ (T ℚ i0) = 1 ∧ φ (X ℚ 0) = 1 ∧ φ (X ℚ 1) = 0 := by
  rintro ⟨φ, hT, h0, h1⟩
  have h := RingQuot.mkAlgHom_rel ℚ (Rel.mixed (k := ℚ) (n := 2) i0 0)
  rw [show sw i0 0 = 1 by decide, if_pos (show (0 : Fin 2) = lft i0 by decide)] at h
  have h' := congrArg φ h
  simp only [map_sub, map_mul, map_neg, map_one] at h'
  change φ (T ℚ i0) * φ (X ℚ 0) - φ (X ℚ 1) * φ (T ℚ i0) = -1 at h'
  rw [hT, h0, h1] at h'
  norm_num at h'

/-- The character of `H̄_2` attached to `(ε, c₀, c₁)`. -/
def char2 {ε c₀ c₁ : ℚ} (hε : ε * ε = 1) (hm : ε * (c₀ - c₁) = -1) :
    DegenerateAffineHecke ℚ 2 →ₐ[ℚ] ℚ :=
  liftRel _ (rel_val2 hε hm)

/-- The quotient map `H̄_n → H̄_n(I, d)`. -/
abbrev cmk (n : ℕ) (d : ℚ →₀ ℕ) : DegenerateAffineHecke ℚ n →ₐ[ℚ] Cyclotomic ℚ n d :=
  RingQuot.mkAlgHom ℚ _

/-- Degenerate case: level zero (`I = ∅`) kills `H̄_1`: the empty product is `1`.
Catches a quotient by `X_1 ∏ (X_1 - i)^{d(i)}` or by the product over all of `k`.
Catalogue: qt-def-degenerate-cyclotomic-hecke-algebra. -/
theorem cyclotomic_level_zero : Subsingleton (Cyclotomic ℚ 1 0) := by
  have hp : cyclotomicPoly ℚ 0 = 1 := Finsupp.prod_zero_index
  have h : cmk 1 0 (Polynomial.aeval (X ℚ 0) 1) = cmk 1 0 0 :=
    RingQuot.mkAlgHom_rel ℚ ⟨⟨0, rfl, congrArg (Polynomial.aeval (X ℚ 0)) hp.symm⟩, rfl⟩
  rw [map_one, map_one, map_zero] at h
  exact subsingleton_of_zero_eq_one h.symm

/-- The character `T_1 ↦ 1`, `X_1 ↦ 1`, `X_2 ↦ 2` of `H̄_2`. -/
def chi12 : DegenerateAffineHecke ℚ 2 →ₐ[ℚ] ℚ := char2 (ε := 1) (c₀ := 1) (c₁ := 2) (by norm_num)
  (by norm_num)

/-- `H̄_2({1}, 1)` has the character `T_1 ↦ 1`, `X_1 ↦ 1`, `X_2 ↦ 2`: the cyclotomic relation is
`X_1 = 1` (it would fail for the factor `X_1 + 1`, or for `X_2` in place of `X_1`).
Catalogue: qt-def-degenerate-cyclotomic-hecke-algebra. -/
theorem cyclotomic_character : ∃ φ : Cyclotomic ℚ 2 (Finsupp.single 1 1) →ₐ[ℚ] ℚ,
    φ (cmk 2 _ (T ℚ i0)) = 1 ∧ φ (cmk 2 _ (X ℚ 0)) = 1 ∧ φ (cmk 2 _ (X ℚ 1)) = 2 := by
  have hX : ∀ a, chi12 (X ℚ a) = ![1, 2] a := fun a => liftRel_mk _ _ (.x a)
  have hp : cyclotomicPoly ℚ (Finsupp.single 1 1) = (Polynomial.X - Polynomial.C 1) ^ 1 :=
    Finsupp.prod_single_index (by simp)
  refine ⟨RingQuot.liftAlgHom ℚ ⟨chi12, ?_⟩, ?_⟩
  · rintro a b ⟨⟨a₀, ha₀, rfl⟩, rfl⟩
    obtain rfl : a₀ = 0 := Fin.ext ha₀
    rw [← Polynomial.aeval_algHom_apply, hX, hp, map_zero]
    simp
  · simp only [RingQuot.liftAlgHom_mkAlgHom_apply]
    refine ⟨liftRel_mk _ _ (.t i0), ?_, ?_⟩ <;> simp [hX]

/-- `ℚ` as an `H̄_n`-module through a character `χ`. -/
def CharMod {n : ℕ} (_χ : DegenerateAffineHecke ℚ n →ₐ[ℚ] ℚ) : Type := ℚ

/-- The additive group of `CharMod χ`. -/
instance {n : ℕ} (χ : DegenerateAffineHecke ℚ n →ₐ[ℚ] ℚ) : AddCommGroup (CharMod χ) :=
  inferInstanceAs (AddCommGroup ℚ)

/-- `h • m = χ(h) m`. -/
instance {n : ℕ} (χ : DegenerateAffineHecke ℚ n →ₐ[ℚ] ℚ) :
    Module (DegenerateAffineHecke ℚ n) (CharMod χ) :=
  Module.compHom ℚ χ.toRingHom

/-- The character `X_1 ↦ c` of `H̄_1`. -/
def char1 (c : ℚ) : DegenerateAffineHecke ℚ 1 →ₐ[ℚ] ℚ := liftRel (val1 c) (rel_val1 c)

/-- `char1 c (X_1) = c`. -/
theorem char1_X (c : ℚ) (j : Fin 1) : char1 c (X ℚ j) = c := liftRel_mk _ _ (.x j)

/-- On `ℚ` with `X_1` acting by `c`, `M_b = M` if `b = c` and `M_b = 0` otherwise.
Catches the sign `X_j + a_j`.
Catalogue: qt-def-generalized-weight-space-m-a-of-a-degenerate-affine-hecke-al. -/
theorem weightSpace_char (c : ℚ) (b : Fin 1 → ℚ) :
    weightSpace (CharMod (char1 c)) b = if b 0 = c then ⊤ else ⊥ := by
  split_ifs with hb
  · rw [eq_top_iff]
    intro m _
    show ∀ j, ∃ N : ℕ, (X ℚ j - algebraMap ℚ _ (b j)) ^ N • m = 0
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨1, ?_⟩
    show char1 c ((X ℚ 0 - algebraMap ℚ _ (b 0)) ^ 1) * (show ℚ from m) = 0
    rw [map_pow, map_sub, char1_X, AlgHom.commutes, hb]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, sub_self, pow_one]
    exact zero_mul _
  · rw [eq_bot_iff]
    intro m hm
    have hm' : ∀ j, ∃ N : ℕ, (X ℚ j - algebraMap ℚ _ (b j)) ^ N • m = 0 := hm
    obtain ⟨N, hN⟩ := hm' 0
    change char1 c ((X ℚ 0 - algebraMap ℚ _ (b 0)) ^ N) * (show ℚ from m) = 0 at hN
    rw [map_pow, map_sub, char1_X, AlgHom.commutes] at hN
    have hne : c - algebraMap ℚ ℚ (b 0) ≠ 0 := by
      simpa [sub_eq_zero] using Ne.symm hb
    exact (Submodule.mem_bot _).mpr ((mul_eq_zero.mp hN).resolve_left (pow_ne_zero _ hne))

/-- The nilpotent Jordan block `!![0, 1; 0, 0]`. -/
def jordan : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- `H̄_1 → End(ℚ²)`, `X_1 ↦ jordan`. -/
def jordanRep : DegenerateAffineHecke ℚ 1 →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ) :=
  liftRel (val1 (Matrix.toLin' jordan)) (rel_val1 _)

/-- `ℚ²` with `X_1` acting by `jordan`. -/
def JordanMod : Type := Fin 2 → ℚ

/-- The additive group of `JordanMod`. -/
instance : AddCommGroup JordanMod := inferInstanceAs (AddCommGroup (Fin 2 → ℚ))

/-- `h • m = jordanRep h m`. -/
instance : Module (DegenerateAffineHecke ℚ 1) JordanMod :=
  Module.compHom (Fin 2 → ℚ) jordanRep.toRingHom

/-- `M_0 = M` when `X_1` acts by a nonzero nilpotent Jordan block: `M_a` is the generalized
eigenspace (here `ker X_1 ≠ M`). Catches the plain eigenspace `ker (X_j - a_j)`. Catalogue:
qt-def-generalized-weight-space-m-a-of-a-degenerate-affine-hecke-al. -/
theorem weightSpace_jordan : weightSpace JordanMod (fun _ : Fin 1 => (0 : ℚ)) = ⊤ := by
  have hJ : Matrix.toLin' jordan ^ 2 = 0 := by
    have : jordan * jordan = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [jordan, Matrix.mul_apply, Fin.sum_univ_two]
    rw [sq, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, this, map_zero]
  rw [eq_top_iff]
  intro m _
  show ∀ j, ∃ N : ℕ, (X ℚ j - algebraMap ℚ _ 0) ^ N • m = 0
  intro j
  refine ⟨2, ?_⟩
  show jordanRep ((X ℚ j - algebraMap ℚ _ 0) ^ 2) (m : Fin 2 → ℚ) = 0
  rw [map_zero, sub_zero, map_pow,
    show jordanRep (X ℚ j) = Matrix.toLin' jordan from liftRel_mk _ _ (.x j), hJ]
  rfl

/-- `ℚ` with `X_1 ↦ 1` lies in `C̄_Γ` for `I = {0, 1}`.
Catches a condition that fails on a genuine weight decomposition (e.g. `M_a = M` for all `a`).
Catalogue: qt-def-the-category-c-of-integral-weight-degenerate-affine-hecke-al. -/
theorem isIntegralWeight_char : IsIntegralWeight 1 (CharMod (char1 1)) ({0, 1} : Set ℚ) := by
  have hf : ∀ a : Fin 1 → ({0, 1} : Set ℚ), weightSpace (CharMod (char1 1))
      (fun j => (a j : ℚ)) = if (a 0 : ℚ) = 1 then ⊤ else ⊥ := fun a => weightSpace_char 1 _
  unfold IsIntegralWeight
  refine ⟨iSupIndep_def.mpr fun a => ?_, ?_⟩
  swap
  · simp only [hf]; exact eq_top_iff.mpr (le_iSup_of_le (fun _ => ⟨1, by simp⟩) (by simp))
  simp only [hf]
  by_cases ha : (a 0 : ℚ) = 1
  · refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) disjoint_bot_right
    have : ¬ (j 0 : ℚ) = 1 := fun hj1 =>
      hj (funext fun i => by rw [Subsingleton.elim i 0]; exact Subtype.ext (hj1.trans ha.symm))
    simp [this]
  · simp [ha]

/-- Non-instance: `ℚ` with `X_1 ↦ 1` is not in `C̄_Γ` for `I = {0}` (its weight `1 ∉ I`).
Catches a condition that ignores `Γ`.
Catalogue: qt-def-the-category-c-of-integral-weight-degenerate-affine-hecke-al. -/
theorem not_isIntegralWeight_char : ¬ IsIntegralWeight 1 (CharMod (char1 1)) ({0} : Set ℚ) := by
  intro h
  unfold IsIntegralWeight at h
  have hne : ∀ a : Fin 1 → ({0} : Set ℚ), ¬ (a 0 : ℚ) = 1 := fun a h1 => by
    have h0 : (a 0 : ℚ) = 0 := (a 0).2
    rw [h0] at h1; norm_num at h1
  have hbot : (⨆ a : Fin 1 → ({0} : Set ℚ),
      weightSpace (CharMod (char1 1)) (fun j => (a j : ℚ))) = ⊥ :=
    iSup_eq_bot.mpr fun a => by rw [weightSpace_char, if_neg (hne a)]
  have hall : ∀ x : CharMod (char1 1),
      x ∈ (⊥ : Submodule (polynomials ℚ 1) (CharMod (char1 1))) := fun x => by
    rw [← hbot, h.2]; exact Submodule.mem_top
  have h1 := hall (show CharMod (char1 1) from (1 : ℚ))
  rw [Submodule.mem_bot] at h1
  exact one_ne_zero (α := ℚ) h1

/-- No colours (`I = ∅`, `n = 1`): there is no `1_ν`, so `Ō'H̄_1 = 0` (it is not the unital hull).
Catches `Ō'H̄_n` taken to be all of `LocHull`.
Catalogue: qt-def-the-algebra-h-n. -/
theorem localized_empty : localized ℚ (∅ : Set ℚ) 1 = ⊥ := by
  have : IsEmpty (Fin 1 → (∅ : Set ℚ)) := ⟨fun ν => (ν 0).2⟩
  rw [localized, Set.iUnion_of_empty, NonUnitalAlgebra.adjoin_empty]

/-- The colours `{0, 1} ⊆ ℚ`. -/
abbrev I01 : Set ℚ := {0, 1}

/-- `ν₀ = (0, 1)`. -/
def ν₀ : Fin 2 → I01 := ![⟨0, by simp⟩, ⟨1, by simp⟩]

/-- A character evaluates `f(y) e` to `f(χ y) χ(e)`. -/
theorem lift_evalMul {G : Type*} (g : G → ℚ) {m : ℕ} (f : MvPolynomial (Fin m) ℚ)
    (y : Fin m → FreeAlgebra ℚ G) (e : FreeAlgebra ℚ G) :
    lift ℚ g (evalMul f y e) = MvPolynomial.eval (fun j => lift ℚ g (y j)) f * lift ℚ g e := by
  simp only [evalMul, map_sum, map_smul, map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn,
    Function.comp_def, map_pow, smul_eq_mul, MvPolynomial.eval_eq', Finset.sum_mul, mul_assoc]

/-- The elements of `S_{ν₀}` do not vanish at `(0, 1)`. -/
theorem eval_ne_zero (f : locSet ℚ I01 ν₀) : MvPolynomial.eval ![(0 : ℚ), 1] f.1 ≠ 0 := by
  obtain ⟨f, i, j, hij, h⟩ := f
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> (try exact absurd rfl hij) <;>
    rcases h with ⟨-, rfl⟩ | ⟨hne, rfl⟩ <;>
    norm_num [show ((ν₀ 0 : ℚ)) = 0 from rfl, show ((ν₀ 1 : ℚ)) = 1 from rfl] at *
  exact hne (show (0 : ℚ) + 1 = 1 by norm_num)

open scoped Classical in
/-- Generator values of the one-dimensional representation of `Ō'H̄_2` at `ν₀`. -/
def locVal : LocGen ℚ I01 2 → ℚ
  | .base g => val2 1 0 1 g
  | .idem ν => if ν = ν₀ then 1 else 0
  | .inv ν f => if ν = ν₀ then (MvPolynomial.eval ![(0 : ℚ), 1] f.1)⁻¹ else 0

/-- The assignment `1_ν ↦ δ_{ν ν₀}`, `T_1 ↦ 1`, `X ↦ (0, 1)`, `(f 1_ν)⁻¹ ↦ δ_{ν ν₀} f(0, 1)⁻¹`
(`ν₀ = (0, 1)`) respects the relations of `Ō'H̄_2`: `X_1 - X_2 + 1` vanishes at `(0, 1)` and is not
inverted as `ν₀,₁ + 1 = ν₀,₂`, and the intertwiner relation forces `T_1 = (X_2 - X_1)⁻¹ = 1`.
Catches the intertwiner with the opposite sign.
Catalogue: qt-def-the-algebra-h-n. -/
theorem rel_locVal : ∀ ⦃a b : FreeAlgebra ℚ (LocGen ℚ I01 2)⦄, LocRel ℚ I01 a b →
    lift ℚ locVal a = lift ℚ locVal b := by
  intro a b h
  cases h with
  | @base a' b' h =>
    have e : (lift ℚ locVal).comp (lift ℚ (ι ℚ ∘ LocGen.base)) = lift ℚ (val2 1 0 1) :=
      FreeAlgebra.hom_ext (funext fun g => by simp [locVal])
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, e]
    exact rel_val2 (by norm_num) (by norm_num) h
  | idem ν ν' =>
    by_cases h1 : ν = ν'
    · subst h1; by_cases h2 : ν = ν₀ <;> simp [locVal, h2]
    · rw [if_neg h1, map_zero, map_mul, lift_ι_apply, lift_ι_apply]
      by_cases h2 : ν = ν₀
      · subst h2; simp [locVal, Ne.symm h1]
      · simp [locVal, h2]
  | idem_x ν a => simp only [map_mul]; exact mul_comm _ _
  | inv ν f =>
    by_cases h : ν = ν₀
    · subst h; simp [locVal]
    · simp [locVal, h]
  | inv_l ν f =>
    rw [map_mul, lift_evalMul]
    by_cases h : ν = ν₀
    · subst h; simp [locVal, val2, eval_ne_zero f]
    · simp [locVal, h]
  | inv_r ν f =>
    rw [map_mul, lift_evalMul]
    by_cases h : ν = ν₀
    · subst h; simp [locVal, val2, eval_ne_zero f]
    · simp [locVal, h]
  | inter i ν =>
    obtain rfl := fin21 i
    by_cases hν : ν (lft i0) = ν (rgt i0)
    · rw [dif_pos hν, map_zero]
      have hs : ν ∘ sw i0 = ν := by
        funext a
        rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
        · simp only [Function.comp_apply, sw_i0, Equiv.swap_apply_left]; exact hν.symm
        · simp only [Function.comp_apply, sw_i0, Equiv.swap_apply_right]; exact hν
      rw [hs]; simp [locVal, val2]
    · rw [dif_neg hν]
      simp only [map_sub, map_mul, lift_ι_apply, locVal, val2, lft_i0, rgt_i0]
      simp

/-- The character of `Ō'H̄_2` attached to `rel_locVal`. -/
def locChar : LocHull ℚ I01 2 →ₐ[ℚ] ℚ := RingQuot.liftAlgHom ℚ ⟨lift ℚ locVal, rel_locVal⟩

/-- `S_ν` (`locSet`) is the set inverted in the `ν`-component of `Ō'`: `QuiverHecke.localizedRing`
is `locSum` over `locSet`, so the domain of `LocHull.cornerHom ν` is the `ν`-component of `Ō'`.
Catches a restated `S_ν` that drifts from the one of `Ō'`.
Catalogue: qt-def-the-algebra-h-n. -/
theorem localizedRing_eq_locSum (F : Type*) [Field F] (n : ℕ) (I : Set F) :
    QuiverHecke.localizedRing F n I = QuiverHecke.locSum F n (locSet F I) :=
  rfl

/-- The structure maps of `Ō'H̄_2` at `ν₀ = (0, 1)`: `H̄_2 → LocHull` sends `T_1` to `T_1`, and the
character of `rel_locVal` sends `1_{ν₀}` to `1`, `X_2` to `1`, and the image of
`g / f ∈ F[X][S_{ν₀}⁻¹]` (`f ∈ S_{ν₀}`) under `F[X][S_{ν₀}⁻¹] → 1_{ν₀} LocHull 1_{ν₀}` to
`g(0, 1) / f(0, 1)`: `Ō'` acts on the corner through `X_a 1_{ν₀}` and the `(f 1_{ν₀})⁻¹`.
Catalogue: qt-def-the-algebra-h-n. -/
theorem locChar_structure (g f : MvPolynomial (Fin 2) ℚ) (hf : f ∈ locSet ℚ I01 ν₀) :
    LocHull.ofHecke ℚ I01 (T ℚ i0) = LocHull.T ℚ I01 i0 ∧
      locChar (LocHull.idem ℚ I01 ν₀) = 1 ∧ locChar (LocHull.X ℚ I01 1) = 1 ∧
      locChar (LocHull.cornerHom ℚ I01 ν₀
          (Localization.mk g ⟨f, Submonoid.subset_closure hf⟩)).1 =
        MvPolynomial.eval ![0, 1] g / MvPolynomial.eval ![0, 1] f := by
  have he : locChar (LocHull.idem ℚ I01 ν₀) = 1 := by simp [locChar, LocHull.idem, locVal]
  have hp : locChar.comp (LocHull.poly ℚ I01) = MvPolynomial.aeval ![0, 1] :=
    MvPolynomial.algHom_ext fun a => by
      simp [LocHull.poly, locChar, LocHull.X, locVal, val2]
  have hcp : ∀ g, locChar (LocHull.cornerPoly ℚ I01 ν₀ g).1 = MvPolynomial.eval ![0, 1] g := by
    intro g
    show locChar (LocHull.idem ℚ I01 ν₀ * LocHull.poly ℚ I01 g * LocHull.idem ℚ I01 ν₀) = _
    rw [map_mul, map_mul, he, ← AlgHom.comp_apply, hp, one_mul, mul_one]
    simp
  refine ⟨?_, he, by simp [locChar, LocHull.X, locVal, val2], ?_⟩
  · rw [LocHull.ofHecke, T]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp only [LocHull.T, AlgHom.comp_apply, lift_ι_apply, Function.comp_apply]
  obtain ⟨w, hw, hwf⟩ : ∃ w : (IsIdempotentElem.Corner (e := LocHull.idem ℚ I01 ν₀) _)ˣ,
      LocHull.cornerHom ℚ I01 ν₀ (Localization.mk g ⟨f, Submonoid.subset_closure hf⟩) =
        ↑w⁻¹ * LocHull.cornerPoly ℚ I01 ν₀ g ∧
      (w : IsIdempotentElem.Corner _) = LocHull.cornerPoly ℚ I01 ν₀ f := ⟨_, rfl, rfl⟩
  have h1 : locChar ((w⁻¹).val.1 * w.val.1) = 1 :=
    (congrArg (fun x => locChar x.1) w.inv_mul).trans he
  rw [map_mul, hwf, hcp] at h1
  rw [hw, eq_div_iff (eval_ne_zero ⟨f, hf⟩)]
  show locChar ((w⁻¹).val.1 * (LocHull.cornerPoly ℚ I01 ν₀ g).1) * _ = _
  rw [map_mul, hcp]
  linear_combination MvPolynomial.eval ![(0 : ℚ), 1] g * h1

/-- With `A = x₁ - x₂ + 1`, nil relations for `τ` give the degenerate ones for `A τ + 1`. -/
theorem ring_degenerate {R : Type*} [Ring R] {x₁ x₂ τ : R} (hx : x₁ * x₂ = x₂ * x₁)
    (hτ : τ * τ = 0) (h₁ : τ * x₁ - x₂ * τ = -1) (h₂ : τ * x₂ - x₁ * τ = 1) :
    ((x₁ - x₂ + 1) * τ + 1) * ((x₁ - x₂ + 1) * τ + 1) = 1 ∧
      ((x₁ - x₂ + 1) * τ + 1) * x₂ - x₁ * ((x₁ - x₂ + 1) * τ + 1) = 1 := by
  have e1 : τ * x₁ = -1 + x₂ * τ := sub_eq_iff_eq_add.mp h₁
  have e2 : τ * x₂ = 1 + x₁ * τ := sub_eq_iff_eq_add.mp h₂
  have hA : τ * (x₁ - x₂ + 1) = (x₂ - x₁ + 1) * τ - (1 + 1) := by
    calc τ * (x₁ - x₂ + 1) = τ * x₁ - τ * x₂ + τ := by noncomm_ring
      _ = (-1 + x₂ * τ) - (1 + x₁ * τ) + τ := by rw [e1, e2]
      _ = (x₂ - x₁ + 1) * τ - (1 + 1) := by noncomm_ring
  have hc : x₁ * (x₁ - x₂ + 1) = (x₁ - x₂ + 1) * x₁ := by
    rw [mul_add, mul_sub, add_mul, sub_mul, hx, mul_one, one_mul]
  constructor
  · calc ((x₁ - x₂ + 1) * τ + 1) * ((x₁ - x₂ + 1) * τ + 1)
        = (x₁ - x₂ + 1) * (τ * (x₁ - x₂ + 1)) * τ + 2 * ((x₁ - x₂ + 1) * τ) + 1 := by
          noncomm_ring
      _ = (x₁ - x₂ + 1) * (x₂ - x₁ + 1) * (τ * τ) + 1 := by rw [hA]; noncomm_ring
      _ = 1 := by rw [hτ]; noncomm_ring
  · calc ((x₁ - x₂ + 1) * τ + 1) * x₂ - x₁ * ((x₁ - x₂ + 1) * τ + 1)
        = (x₁ - x₂ + 1) * (τ * x₂) - (x₁ * (x₁ - x₂ + 1)) * τ + x₂ - x₁ := by noncomm_ring
      _ = (x₁ - x₂ + 1) * (1 + x₁ * τ) - ((x₁ - x₂ + 1) * x₁) * τ + x₂ - x₁ := by rw [e2, hc]
      _ = 1 := by noncomm_ring

/-- With `B = z x₁ - x₂` (`z` central), nil relations give `(B τ)(B τ + z + 1) = 0`. -/
theorem ring_affine {R : Type*} [Ring R] {x₁ x₂ τ z : R} (hz : ∀ y, z * y = y * z)
    (hτ : τ * τ = 0) (h₁ : τ * x₁ - x₂ * τ = -1) (h₂ : τ * x₂ - x₁ * τ = 1) :
    ((z * x₁ - x₂) * τ) * ((z * x₁ - x₂) * τ + (z + 1)) = 0 := by
  have e1 : τ * x₁ = -1 + x₂ * τ := sub_eq_iff_eq_add.mp h₁
  have e2 : τ * x₂ = 1 + x₁ * τ := sub_eq_iff_eq_add.mp h₂
  have hB : τ * (z * x₁ - x₂) = (z * x₂ - x₁) * τ - (z + 1) := by
    calc τ * (z * x₁ - x₂) = z * (τ * x₁) - τ * x₂ := by
          rw [mul_sub, ← mul_assoc, ← hz τ, mul_assoc]
      _ = z * (-1 + x₂ * τ) - (1 + x₁ * τ) := by rw [e1, e2]
      _ = (z * x₂ - x₁) * τ - (z + 1) := by noncomm_ring
  have hw : τ * (z + 1) = (z + 1) * τ := by rw [mul_add, add_mul, mul_one, one_mul, hz τ]
  calc ((z * x₁ - x₂) * τ) * ((z * x₁ - x₂) * τ + (z + 1))
      = (z * x₁ - x₂) * (τ * (z * x₁ - x₂)) * τ + (z * x₁ - x₂) * (τ * (z + 1)) := by
        noncomm_ring
    _ = (z * x₁ - x₂) * (z * x₂ - x₁) * (τ * τ) := by rw [hB, hw]; noncomm_ring
    _ = 0 := by rw [hτ, mul_zero]

variable {V : Type*} [Category V] [Preadditive V] {E : V ⥤ V} (Xe : E ⟶ E)

omit [Preadditive V] in
/-- `EX` and `XE` commute (naturality of `X`). -/
theorem endX_comm : endX₁ Xe * endX₂ Xe = endX₂ Xe * endX₁ Xe := by
  refine NatTrans.ext (funext fun v => ?_)
  simp only [End.mul_def, NatTrans.comp_app, endX₁, endX₂, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  exact (Xe.naturality (Xe.app v)).symm

/-- If `τ ∈ End(E²)` satisfies the nil relations `τ² = 0`, `τ X_1 - X_2 τ = -1`,
`τ X_2 - X_1 τ = 1` (`X_1 = EX`, `X_2 = XE`), then `T = (EX - XE + 1) τ + 1` has `T² = 1`.
Catches `EX` and `XE` swapped in the conversion.
Catalogue: qt-con-conversion-of-the-endomorphism-t-between-affine-degenerate-a. -/
theorem degenerateConversion_sq (τ : End (E ⋙ E)) (hτ : τ * τ = 0)
    (h₁ : τ * endX₁ Xe - endX₂ Xe * τ = -1) (h₂ : τ * endX₂ Xe - endX₁ Xe * τ = 1) :
    degenerateConversion Xe τ * degenerateConversion Xe τ = 1 :=
  (ring_degenerate (endX_comm Xe) hτ h₁ h₂).1

/-- Under the same nil relations, `T = (EX - XE + 1) τ + 1` satisfies the degenerate relation
`T X_2 - X_1 T = 1`. Catches `EX` and `XE` swapped in the conversion.
Catalogue: qt-con-conversion-of-the-endomorphism-t-between-affine-degenerate-a. -/
theorem degenerateConversion_mixed (τ : End (E ⋙ E)) (hτ : τ * τ = 0)
    (h₁ : τ * endX₁ Xe - endX₂ Xe * τ = -1) (h₂ : τ * endX₂ Xe - endX₁ Xe * τ = 1) :
    degenerateConversion Xe τ * endX₂ Xe - endX₁ Xe * degenerateConversion Xe τ = 1 :=
  (ring_degenerate (endX_comm Xe) hτ h₁ h₂).2

/-- Under the nil relations, `T = (q EX - XE) τ + q` satisfies the Hecke relation
`(T - q)(T + 1) = 0`. Catches `q` on the wrong `X` (`(q XE - EX) T + q`).
Catalogue: qt-con-conversion-of-the-endomorphism-t-between-affine-degenerate-a. -/
theorem affineConversion_quadratic [Linear ℚ V] (q : ℚ) (τ : End (E ⋙ E)) (hτ : τ * τ = 0)
    (h₁ : τ * endX₁ Xe - endX₂ Xe * τ = -1) (h₂ : τ * endX₂ Xe - endX₁ Xe * τ = 1) :
    (affineConversion Xe q τ - algebraMap ℚ _ q) * (affineConversion Xe q τ + 1) = 0 := by
  have h := ring_affine (z := algebraMap ℚ (End (E ⋙ E)) q) (Algebra.commutes q) hτ h₁ h₂
  rw [affineConversion, Algebra.smul_def, add_sub_cancel_right, add_assoc]
  exact h

/-- With identity functors and `η = ε = τ_{ts} = τ_{st} = 1`, `ψ(h)` is the action of `h` itself.
Catches a composite that drops the insertion of `h`.
Catalogue: qt-con-the-morphism-0h-r-1-end-e-s-e-t-r-1. -/
theorem psi_id (ρ : NilAffineHecke ℚ 1 →+* End ((𝟭 V).iterate 1)) (h : NilAffineHecke ℚ 1) (v : V) :
    NatTrans.app (psi (𝟭 V) (𝟭 V) (𝟭 V) (𝟭 V) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) 0 ρ h) v =
      NatTrans.app (ρ h) v := by
  simp [psi, Functor.iterate]

/-- With `τ_{ts} = 0` (and otherwise identity data), `ψ = 0`: `ψ` passes through `τ_{ts}`.
Catches a composite that bypasses `F_t τ_{ts} E_t^r`.
Catalogue: qt-con-the-morphism-0h-r-1-end-e-s-e-t-r-1. -/
theorem psi_zero (ρ : NilAffineHecke ℚ 1 →+* End ((𝟭 V).iterate 1)) (h : NilAffineHecke ℚ 1)
    (v : V) : NatTrans.app (psi (𝟭 V) (𝟭 V) (𝟭 V) (𝟭 V) (𝟙 _) (𝟙 _) 0 (𝟙 _) 0 ρ h) v = 0 := by
  simp [psi, Functor.iterate]; rfl

end DegenerateAffineHecke.Sanity
