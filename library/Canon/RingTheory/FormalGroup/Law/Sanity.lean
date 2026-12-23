import Canon.RingTheory.FormalGroup.Law
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace MvFormalGroup.Sanity

open MvFormalGroup MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Non-instance: over a nontrivial ring the zero tuple is not a formal group law (the linear
term `X + Y` is required). -/
theorem toFun_ne_zero [Nontrivial A] (F : MvFormalGroup A (n + 1)) : F.toFun ≠ 0 := by
  intro h
  have e := congrArg (MvPolynomial.coeff (Finsupp.single ((0 : Fin 2), (0 : Fin (n + 1))) 1))
    (F.truncTotal_two 0)
  rw [h] at e
  simp [coeff_truncTotal_eq_ite, coeff_X, Finsupp.single_eq_single_iff] at e

/-- Degenerate case: there is exactly one `0`-dimensional formal group law. -/
theorem subsingleton_dim_zero : Subsingleton (MvFormalGroup A 0) :=
  ⟨fun _ _ ↦ MvFormalGroup.ext (funext fun i ↦ i.elim0)⟩

/-- The components of the 3-dimensional Heisenberg law `(X₀ + Y₀, X₁ + Y₁, X₂ + Y₂ + X₀Y₁)`,
written as polynomials. -/
def heisenbergSeries : Fin 3 → MvPowerSeries (Fin 2 × Fin 3) ℤ := fun i ↦
  ((![MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0), MvPolynomial.X (0, 1) + MvPolynomial.X (1, 1),
    MvPolynomial.X (0, 2) + MvPolynomial.X (1, 2) + MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)] :
      Fin 3 → MvPolynomial (Fin 2 × Fin 3) ℤ) i : MvPowerSeries (Fin 2 × Fin 3) ℤ)

/-- The Heisenberg law evaluates as the Heisenberg group product:
`H(a, b) = (a₀ + b₀, a₁ + b₁, a₂ + b₂ + a₀b₁)`. -/
theorem subst₂_heisenbergSeries {τ : Type} (a b : Fin 3 → MvPowerSeries τ ℤ) :
    subst₂ heisenbergSeries a b = ![a 0 + b 0, a 1 + b 1, a 2 + b 2 + a 0 * b 1] := by
  funext i
  simp only [subst₂, heisenbergSeries, subst_coe]
  fin_cases i <;> simp

/-- The Heisenberg law, a 3-dimensional formal group law over `ℤ`. -/
def heisenberg : MvFormalGroup ℤ 3 where
  toFun := heisenbergSeries
  truncTotal_two i := by
    have hXX : truncTotal 2 (X (0, 0) * X (1, 1) : MvPowerSeries (Fin 2 × Fin 3) ℤ) = 0 := by
      ext d
      rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero]
      split_ifs with h
      · rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, if_neg]
        rintro rfl
        simp [Finsupp.degree_single] at h
      · rfl
    fin_cases i
    · simp [heisenbergSeries]
    · simp [heisenbergSeries]
    · simp [heisenbergSeries, map_add, hXX]
  assoc := by
    simp only [subst₂_heisenbergSeries]
    funext i
    fin_cases i <;> simp <;> ring

/-- Non-instance of commutativity: the Heisenberg law is a formal group law that is not
commutative (`X₀Y₁ ≠ Y₀X₁`). -/
theorem heisenberg_not_isComm : ¬ heisenberg.IsComm := by
  rintro ⟨h⟩
  have h' : subst₂ heisenbergSeries (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin 3) ℤ))
      (fun j ↦ X (0, j)) = heisenbergSeries := h
  rw [subst₂_heisenbergSeries] at h'
  have e := congrArg (coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 1 +
    Finsupp.single ((1 : Fin 2), (1 : Fin 3)) 1)) (congrFun h' 2)
  have hne1 (s : Fin 2 × Fin 3) : Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 1 +
      Finsupp.single ((1 : Fin 2), (1 : Fin 3)) 1 ≠ Finsupp.single s 1 := fun hs ↦ by
    simpa [Finsupp.degree_single] using congrArg Finsupp.degree hs
  have hne2 : Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 1 +
      Finsupp.single ((1 : Fin 2), (1 : Fin 3)) 1 ≠
        Finsupp.single ((1 : Fin 2), (0 : Fin 3)) 1 + Finsupp.single ((0 : Fin 2), (1 : Fin 3)) 1 :=
    fun hs ↦ by simpa [Finsupp.single_apply] using DFunLike.congr_fun hs ((0 : Fin 2), (0 : Fin 3))
  simp [heisenbergSeries, X_def, monomial_mul_monomial, coeff_monomial, hne1, hne2] at e

/-- The renaming `k ↦ (k, 0)` of `Fin m` onto `Fin m × Fin 1`. -/
def finProdFinOne (m : ℕ) : Fin m ≃ Fin m × Fin 1 := (Equiv.prodUnique (Fin m) (Fin 1)).symm

/-- Renaming along `k ↦ (k, 0)` is injective. -/
theorem rename_finProdFinOne_injective (m : ℕ) :
    Function.Injective (rename (R := A) (finProdFinOne m)) :=
  (renameEquiv A (finProdFinOne m)).injective

/-- Renaming back along `(k, 0) ↦ k` and then along `k ↦ (k, 0)` is the identity. -/
theorem rename_rename_finProdFinOne_symm {m : ℕ} (f : MvPowerSeries (Fin m × Fin 1) A) :
    rename (finProdFinOne m) (rename (finProdFinOne m).symm f) = f :=
  (renameEquiv A (finProdFinOne m)).apply_symm_apply f

/-- `X_{(k, 0)}`-coefficients of a renamed series in two variables are its `X_k`-coefficients. -/
theorem coeff_single_rename_finProdFinOne (F : MvPowerSeries (Fin 2) A) (k : Fin 2) :
    coeff (Finsupp.single (k, (0 : Fin 1)) 1) (rename (finProdFinOne 2) F) =
      coeff (Finsupp.single k 1) F := by
  have h := coeff_embDomain_rename (finProdFinOne 2).toEmbedding F (Finsupp.single k 1)
  rw [Finsupp.embDomain_single] at h
  exact h

/-- The monomials of total degree `< 2` in `X (0, 0)`, `X (1, 0)` are `1`, `X (0, 0)`,
`X (1, 0)`. -/
theorem degree_lt_two {d : Fin 2 × Fin 1 →₀ ℕ} (hd : d.degree < 2) :
    d = 0 ∨ d = Finsupp.single (0, 0) 1 ∨ d = Finsupp.single (1, 0) 1 := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.sum_univ_one] at hd
  obtain h0 | h0 : d (0, 0) = 0 ∨ d (0, 0) = 1 := by omega
  all_goals obtain h1 | h1 : d (1, 0) = 0 ∨ d (1, 0) = 1 := by omega
  · left; ext ⟨k, j⟩; fin_cases k <;> fin_cases j <;> simp [h0, h1]
  · right; right; ext ⟨k, j⟩; fin_cases k <;> fin_cases j <;> simp [h0, h1]
  · right; left; ext ⟨k, j⟩; fin_cases k <;> fin_cases j <;> simp [h0, h1]
  · omega

/-- At `n = 1`, `F ≡ X + Y` modulo degree `2` is Mathlib's normalisation: zero constant term and
linear coefficients `1`. -/
theorem truncTotal_two_rename_iff (F : MvPowerSeries (Fin 2) A) :
    truncTotal 2 (rename (finProdFinOne 2) F) =
        truncTotal 2 (X (0, 0) + X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) A) ↔
      F.constantCoeff = 0 ∧ coeff (Finsupp.single 0 1) F = 1 ∧
        coeff (Finsupp.single 1 1) F = 1 := by
  constructor
  · intro h
    have h0 := congrArg MvPolynomial.constantCoeff h
    have h1 := congrArg (MvPolynomial.coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1)) h
    have h2 := congrArg (MvPolynomial.coeff (Finsupp.single ((1 : Fin 2), (0 : Fin 1)) 1)) h
    simp [constantCoeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite,
      coeff_single_rename_finProdFinOne, coeff_X, Finsupp.single_eq_single_iff] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    ext d
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with hd
    · obtain rfl | rfl | rfl := degree_lt_two hd
      · simp [h0]
      · simp [coeff_single_rename_finProdFinOne, h1, coeff_X, Finsupp.single_eq_single_iff]
      · simp [coeff_single_rename_finProdFinOne, h2, coeff_X, Finsupp.single_eq_single_iff]
    · rfl

/-- Renaming commutes with substitution into a series in two variables. -/
theorem rename_subst_fin_two {σ τ : Type*} (e : σ ≃ τ) (F : MvPowerSeries (Fin 2) A)
    {a b : MvPowerSeries σ A} (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    rename e (F.subst ![a, b]) = F.subst ![rename e a, rename e b] := by
  have hab : HasSubst ![a, b] := hasSubst_of_constantCoeff_zero fun k ↦ by fin_cases k <;> simpa
  rw [rename_eq_subst, subst_comp_subst_apply hab (HasSubst.X_comp _)]
  congr 1
  funext k
  fin_cases k <;> simp [rename_eq_subst]

/-- `P(a, b)` for the renamed one-dimensional series `P = F(X (0, 0), X (1, 0))` is
`F(a₀, b₀)`. -/
theorem subst₂_rename {τ : Type*} (F : MvPowerSeries (Fin 2) A)
    {a b : Fin 1 → MvPowerSeries τ A} (ha : ∀ j, (a j).constantCoeff = 0)
    (hb : ∀ j, (b j).constantCoeff = 0) :
    subst₂ (fun _ ↦ rename (finProdFinOne 2) F) a b 0 = F.subst ![a 0, b 0] := by
  have hc : HasSubst fun p : Fin 2 × Fin 1 ↦ ![a, b] p.1 p.2 :=
    hasSubst_of_constantCoeff_zero fun ⟨k, j⟩ ↦ by
      fin_cases k <;> fin_cases j
      exacts [ha 0, hb 0]
  simp only [subst₂]
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
  congr 1
  funext k
  fin_cases k <;> simp [subst_X hc, finProdFinOne]

/-- `F(a, b)` has zero constant term when `F`, `a` and `b` do. -/
theorem constantCoeff_subst_fin_two {σ : Type*} {F : MvPowerSeries (Fin 2) A}
    (hF : F.constantCoeff = 0) {a b : MvPowerSeries σ A} (ha : a.constantCoeff = 0)
    (hb : b.constantCoeff = 0) : (F.subst ![a, b]).constantCoeff = 0 := by
  have h : ∀ k, (![a, b] k).constantCoeff = 0 := fun k ↦ by fin_cases k <;> simpa
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h) h hF

/-- `P(a, b)` has zero constant term for the renamed series `P` when `F`, `a` and `b` do. -/
theorem constantCoeff_subst₂_rename {τ : Type*} {F : MvPowerSeries (Fin 2) A}
    (hF : F.constantCoeff = 0) {a b : Fin 1 → MvPowerSeries τ A}
    (ha : ∀ j, (a j).constantCoeff = 0) (hb : ∀ j, (b j).constantCoeff = 0) (j : Fin 1) :
    (subst₂ (fun _ ↦ rename (finProdFinOne 2) F) a b j).constantCoeff = 0 := by
  rw [Fin.fin_one_eq_zero j, subst₂_rename F ha hb]
  exact constantCoeff_subst_fin_two hF (ha 0) (hb 0)

/-- At `n = 1`, the associativity field of `MvFormalGroup` is Mathlib's `FormalGroup.assoc`. -/
theorem assoc_rename_iff {F : MvPowerSeries (Fin 2) A} (hF : F.constantCoeff = 0) :
    subst₂ (fun _ ↦ rename (finProdFinOne 2) F)
        (subst₂ (fun _ ↦ rename (finProdFinOne 2) F)
          (fun j ↦ (X (0, j) : MvPowerSeries (Fin 3 × Fin 1) A)) fun j ↦ X (1, j))
        (fun j ↦ X (2, j)) =
      subst₂ (fun _ ↦ rename (finProdFinOne 2) F)
        (fun j ↦ (X (0, j) : MvPowerSeries (Fin 3 × Fin 1) A))
        (subst₂ (fun _ ↦ rename (finProdFinOne 2) F) (fun j ↦ X (1, j)) fun j ↦ X (2, j)) ↔
    F.subst ![F.subst ![(X 0 : MvPowerSeries (Fin 3) A), X 1], X 2] =
      F.subst ![(X 0 : MvPowerSeries (Fin 3) A), F.subst ![X 1, X 2]] := by
  have hX (k : Fin 3) (j : Fin 1) :
      (X (k, j) : MvPowerSeries (Fin 3 × Fin 1) A).constantCoeff = 0 := constantCoeff_X _
  have hY (k : Fin 3) : (X k : MvPowerSeries (Fin 3) A).constantCoeff = 0 := constantCoeff_X _
  rw [funext_iff, Fin.forall_fin_one,
    subst₂_rename F (constantCoeff_subst₂_rename hF (hX 0) (hX 1)) (hX 2),
    subst₂_rename F (hX 0) (constantCoeff_subst₂_rename hF (hX 1) (hX 2)),
    subst₂_rename F (hX 0) (hX 1), subst₂_rename F (hX 1) (hX 2),
    ← (rename_finProdFinOne_injective 3).eq_iff,
    rename_subst_fin_two _ _ (constantCoeff_subst_fin_two hF (hY 0) (hY 1)) (hY 2),
    rename_subst_fin_two _ _ (hY 0) (constantCoeff_subst_fin_two hF (hY 1) (hY 2)),
    rename_subst_fin_two _ _ (hY 0) (hY 1), rename_subst_fin_two _ _ (hY 1) (hY 2)]
  simp [finProdFinOne]

/-- The `1`-dimensional law `F(X (0, 0), X (1, 0))` of a Mathlib formal group law `F(X 0, X 1)`. -/
def ofFormalGroup (F : FormalGroup A) : MvFormalGroup A 1 where
  toFun _ := rename (finProdFinOne 2) F.toPowerSeries
  truncTotal_two i := by
    rw [Fin.fin_one_eq_zero i]
    exact (truncTotal_two_rename_iff _).2 ⟨F.zero_constantCoeff, F.lin_coeff_X, F.lin_coeff_Y⟩
  assoc := (assoc_rename_iff F.zero_constantCoeff).2 F.assoc

/-- Every `1`-dimensional law is the renaming of its own component with `X (k, 0) ↦ X k`. -/
theorem toFun_eq_rename (G : MvFormalGroup A 1) :
    G.toFun = fun _ ↦ rename (finProdFinOne 2) (rename (finProdFinOne 2).symm (G.toFun 0)) := by
  funext i
  rw [Fin.fin_one_eq_zero i, rename_rename_finProdFinOne_symm]

/-- The Mathlib formal group law `G(X 0, X 1)` of a `1`-dimensional law `G(X (0, 0), X (1, 0))`. -/
def toFormalGroup (G : MvFormalGroup A 1) : FormalGroup A :=
  have h := (truncTotal_two_rename_iff (rename (finProdFinOne 2).symm (G.toFun 0))).1
    (by rw [rename_rename_finProdFinOne_symm]; exact G.truncTotal_two 0)
  { toPowerSeries := rename (finProdFinOne 2).symm (G.toFun 0)
    zero_constantCoeff := h.1
    lin_coeff_X := h.2.1
    lin_coeff_Y := h.2.2
    assoc := (assoc_rename_iff h.1).1 (by rw [← toFun_eq_rename]; exact G.assoc) }

/-- Agreement with Mathlib: `1`-dimensional formal group laws are Mathlib's `FormalGroup A`,
renaming `X 0 ↦ X (0, 0)` and `X 1 ↦ X (1, 0)`. -/
def formalGroupEquiv : FormalGroup A ≃ MvFormalGroup A 1 where
  toFun := ofFormalGroup
  invFun := toFormalGroup
  left_inv _ := FormalGroup.ext ((renameEquiv A (finProdFinOne 2)).symm_apply_apply _)
  right_inv G := MvFormalGroup.ext (toFun_eq_rename G).symm

/-- Agreement with Mathlib, from `FormalGroup`: the `1`-dimensional law attached to `F` is
`F(X (0, 0), X (1, 0))`. -/
theorem formalGroupEquiv_apply_toFun (F : FormalGroup A) :
    (formalGroupEquiv F).toFun 0 =
      F.toPowerSeries.subst fun k : Fin 2 ↦ (X (k, 0) : MvPowerSeries (Fin 2 × Fin 1) A) :=
  rename_eq_subst _ _

/-- Agreement with Mathlib, to `FormalGroup`: every `1`-dimensional law is
`F(X (0, 0), X (1, 0))` for a Mathlib formal group law `F`. -/
theorem exists_formalGroup_toFun_eq (G : MvFormalGroup A 1) :
    ∃ F : FormalGroup A, G.toFun 0 =
      F.toPowerSeries.subst fun k : Fin 2 ↦ (X (k, 0) : MvPowerSeries (Fin 2 × Fin 1) A) :=
  ⟨formalGroupEquiv.symm G, by rw [← formalGroupEquiv_apply_toFun, Equiv.apply_symm_apply]⟩

/-- Agreement with Mathlib: the equivalence matches `MvFormalGroup.IsComm` with
`FormalGroup.IsComm`. -/
theorem isComm_formalGroupEquiv_iff (F : FormalGroup A) :
    (formalGroupEquiv F).IsComm ↔ F.IsComm := by
  have hX (k : Fin 2) (j : Fin 1) :
      (X (k, j) : MvPowerSeries (Fin 2 × Fin 1) A).constantCoeff = 0 := constantCoeff_X _
  have hY (k : Fin 2) : (X k : MvPowerSeries (Fin 2) A).constantCoeff = 0 := constantCoeff_X _
  have key : (formalGroupEquiv F).IsComm ↔
      rename (finProdFinOne 2) (F.toPowerSeries.subst ![X 1, X 0]) =
        rename (finProdFinOne 2) F.toPowerSeries := by
    rw [rename_subst_fin_two _ _ (hY 1) (hY 0)]
    refine ⟨fun ⟨h⟩ ↦ ?_, fun h ↦ ⟨?_⟩⟩
    · have h0 := congrFun h 0
      change subst₂ (fun _ ↦ rename (finProdFinOne 2) F.toPowerSeries) _ _ 0 = _ at h0
      rw [subst₂_rename _ (hX 1) (hX 0)] at h0
      simpa [finProdFinOne, formalGroupEquiv, ofFormalGroup] using h0
    · change subst₂ (fun _ ↦ rename (finProdFinOne 2) F.toPowerSeries) _ _ = fun _ ↦ _
      funext i
      rw [Fin.fin_one_eq_zero i, subst₂_rename _ (hX 1) (hX 0)]
      simpa [finProdFinOne, formalGroupEquiv, ofFormalGroup] using h
  rw [key, (rename_finProdFinOne_injective 2).eq_iff]
  exact ⟨fun h ↦ ⟨h.symm⟩, fun ⟨h⟩ ↦ h.symm⟩

/-- `G_a^n(a, b) = a + b` for all `n`-tuples `a`, `b` (no constant-term hypothesis needed). -/
theorem subst₂_additive {τ : Type} (a b : Fin n → MvPowerSeries τ A) :
    subst₂ (additive A n).toFun a b = a + b := by
  funext i
  have e : (additive A n).toFun i =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin n) A) :
        MvPowerSeries (Fin 2 × Fin n) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
    rfl
  simp only [subst₂]
  rw [e, subst_coe]
  simp

/-- Test (Hazewinkel (9.2.1)): `G_a^n` is a commutative formal group law. -/
theorem additive_isComm : (additive A n).IsComm :=
  ⟨by rw [subst₂_additive]; funext i; exact add_comm _ _⟩

/-- Agreement with Mathlib: at `n = 1`, `G_a^1` is Mathlib's `𝔾ₐ(X, Y) = X + Y` with `X 0`, `X 1`
renamed `X (0, 0)`, `X (1, 0)`. -/
theorem additive_one_eq_Ga : (additive A 1).toFun 0 = (FormalGroup.𝔾ₐ (R := A)).toPowerSeries.subst
    (fun k : Fin 2 ↦ (X (k, 0) : MvPowerSeries (Fin 2 × Fin 1) A)) := by
  have hs : HasSubst (fun k : Fin 2 ↦ (X (k, 0) : MvPowerSeries (Fin 2 × Fin 1) A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  rw [FormalGroup.𝔾ₐ_toPowerSeries, subst_add hs, subst_X hs, subst_X hs]
  rfl

/-- Test (Hazewinkel §9.1): the formal inverse of `G_a^n` is `ι(X) = -X`. -/
theorem inverse_additive : (additive A n).inverse = fun i ↦ -X i := by
  have hex : (additive A n).IsInverse (fun i ↦ -X i) :=
    ⟨fun i ↦ by simp, by rw [subst₂_additive]; funext i; simp⟩
  obtain ⟨-, h⟩ : (additive A n).IsInverse (additive A n).inverse := Classical.epsilon_spec ⟨_, hex⟩
  rw [subst₂_additive] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at hi
  linear_combination hi

/-- The formal inverse of the Heisenberg law has third component `-X₂ + X₀X₁`, not `-X₂`. -/
theorem heisenberg_inverse : heisenberg.inverse 2 = -X 2 + X 0 * X 1 := by
  have hex : heisenberg.IsInverse ![-X 0, -X 1, -X 2 + X 0 * X 1] := by
    refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
    change subst₂ heisenbergSeries _ _ = 0
    rw [subst₂_heisenbergSeries]
    funext i
    fin_cases i <;> simp
  obtain ⟨-, h⟩ : heisenberg.IsInverse heisenberg.inverse := Classical.epsilon_spec ⟨_, hex⟩
  change subst₂ heisenbergSeries _ _ = 0 at h
  rw [subst₂_heisenbergSeries] at h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp at h1 h2
  linear_combination h2 - X 0 * h1

/-- `[k]_{G_a^n}(X) = kX` for every `k ∈ ℕ`. -/
theorem additive_nsmulSeries (k : ℕ) :
    (additive A n).nsmulSeries k = fun i ↦ (k : MvPowerSeries (Fin n) A) * X i := by
  induction k with
  | zero => funext i; simp [nsmulSeries]
  | succ k ih =>
    cases k with
    | zero => funext i; simp [nsmulSeries]
    | succ k =>
      simp only [nsmulSeries] at ih ⊢
      rw [subst₂_additive, ih]
      funext i
      simp only [Pi.add_apply]
      push_cast
      ring

/-- `[m]_{G_a^n}(X) = mX` for every `m ∈ ℤ`; negative `m` goes through the formal inverse. -/
theorem additive_zsmulSeries (m : ℤ) :
    (additive A n).zsmulSeries m = fun i ↦ (m : MvPowerSeries (Fin n) A) * X i := by
  cases m with
  | ofNat k => simp only [zsmulSeries, additive_nsmulSeries]; funext i; simp
  | negSucc k =>
    simp only [zsmulSeries, inverse_additive, additive_nsmulSeries]
    funext i
    have hs : HasSubst fun j ↦ (((k + 1 : ℕ) : MvPowerSeries (Fin n) A) * X j) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by simp
    rw [← substAlgHom_apply hs, map_neg, substAlgHom_apply, subst_X hs, Int.cast_negSucc]
    push_cast
    ring

/-- `[2]_H(X) = (2X₀, 2X₁, 2X₂ + X₀X₁)` for the Heisenberg law: `[m]_F` depends on `F`. -/
theorem heisenberg_zsmulSeries_two :
    heisenberg.zsmulSeries 2 = ![2 * X 0, 2 * X 1, 2 * X 2 + X 0 * X 1] := by
  change subst₂ heisenbergSeries X X = _
  rw [subst₂_heisenbergSeries]
  funext i
  fin_cases i <;> simp <;> ring

/-- The curve `(t, 0, 0)` in the Heisenberg law. -/
def curve₀ : heisenberg.Curve := ⟨![PowerSeries.X, 0, 0], fun i ↦ by fin_cases i <;> simp⟩

/-- The curve `(0, t, 0)` in the Heisenberg law. -/
def curve₁ : heisenberg.Curve := ⟨![0, PowerSeries.X, 0], fun i ↦ by fin_cases i <;> simp⟩

/-- `(t, 0, 0) +_H (0, t, 0) = (t, t, t²)`: curves are added by `F(γ₁, γ₂)`, in this order. -/
theorem heisenberg_curve_add : (curve₀ + curve₁).toFun = ![PowerSeries.X, PowerSeries.X,
    PowerSeries.X ^ 2] := by
  change subst₂ heisenbergSeries curve₀.toFun curve₁.toFun = _
  rw [subst₂_heisenbergSeries]
  funext i
  fin_cases i <;> simp [curve₀, curve₁, sq]

/-- The zero curve is a left unit for curve addition in `G_a^n`. -/
theorem additive_zero_add (γ : (additive A n).Curve) : 0 + γ = γ := by
  ext1
  change subst₂ (additive A n).toFun 0 γ.toFun = γ.toFun
  rw [subst₂_additive, zero_add]

/-- Curve addition is associative for every formal group law:
`(γ₁ +_F γ₂) +_F γ₃ = γ₁ +_F (γ₂ +_F γ₃)`. -/
theorem curve_add_assoc (F : MvFormalGroup A n) (γ δ ε : F.Curve) :
    γ + δ + ε = γ + (δ + ε) := by
  ext1
  funext i
  let c : Fin 3 × Fin n → MvPowerSeries Unit A := fun p ↦ ![γ.toFun, δ.toFun, ε.toFun] p.1 p.2
  have hc : HasSubst c := hasSubst_of_constantCoeff_zero fun ⟨k, j⟩ ↦ by
    fin_cases k
    exacts [γ.constantCoeff_eq_zero j, δ.constantCoeff_eq_zero j, ε.constantCoeff_eq_zero j]
  have hF (j : Fin n) : (F.toFun j).constantCoeff = 0 := by
    have e := congrArg MvPolynomial.constantCoeff (F.truncTotal_two j)
    simpa [constantCoeff_truncTotal_eq_ite] using e
  have hab (a b : Fin n → MvPowerSeries (Fin 3 × Fin n) A) (ha : ∀ j, (a j).constantCoeff = 0)
      (hb : ∀ j, (b j).constantCoeff = 0) :
      HasSubst (fun p : Fin 2 × Fin n ↦ ![a, b] p.1 p.2) ∧
        ∀ p : Fin 2 × Fin n, (![a, b] p.1 p.2).constantCoeff = 0 := by
    have h : ∀ p : Fin 2 × Fin n, (![a, b] p.1 p.2).constantCoeff = 0 := fun ⟨k, j⟩ ↦ by
      fin_cases k
      exacts [ha j, hb j]
    exact ⟨hasSubst_of_constantCoeff_zero h, h⟩
  have hcc (a b : Fin n → MvPowerSeries (Fin 3 × Fin n) A) (ha : ∀ j, (a j).constantCoeff = 0)
      (hb : ∀ j, (b j).constantCoeff = 0) (j : Fin n) :
      (subst₂ F.toFun a b j).constantCoeff = 0 :=
    constantCoeff_subst_eq_zero (hab a b ha hb).1 (hab a b ha hb).2 (hF j)
  have key (a b : Fin n → MvPowerSeries (Fin 3 × Fin n) A) (ha : ∀ j, (a j).constantCoeff = 0)
      (hb : ∀ j, (b j).constantCoeff = 0) (j : Fin n) :
      subst c (subst₂ F.toFun a b j) =
        subst₂ F.toFun (fun j ↦ subst c (a j)) (fun j ↦ subst c (b j)) j := by
    simp only [subst₂]
    rw [subst_comp_subst_apply (hab a b ha hb).1 hc]
    congr 1
    funext ⟨k, l⟩
    fin_cases k <;> rfl
  have h0 (k : Fin 3) (j : Fin n) :
      (X (k, j) : MvPowerSeries (Fin 3 × Fin n) A).constantCoeff = 0 := constantCoeff_X _
  have hi := congrArg (subst c) (congrFun F.assoc i)
  rw [key _ _ (hcc _ _ (h0 0) (h0 1)) (h0 2), key _ _ (h0 0) (hcc _ _ (h0 1) (h0 2))] at hi
  simp only [key _ _ (h0 0) (h0 1), key _ _ (h0 1) (h0 2), subst_X hc, c] at hi
  exact hi

/-- A tuple `f(X, Y)` with `f ≡ X + Y` modulo degree `2` (constant term `0` and linear part
`X_i + Y_i`) and `f(f(X, Y), Z) = f(X, f(Y, Z))` is a formal group law with components `f`. The
defect it catches: a normalisation imposed modulo degree `1` only (the linear part unpinned).
Catalogue: ht-def-formal-group-law-2. -/
theorem toFun_mk (f : Fin n → MvPowerSeries (Fin 2 × Fin n) A)
    (h₁ : ∀ i, truncTotal 2 (f i) =
      truncTotal 2 (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin n) A))
    (h₂ : subst₂ f (subst₂ f (fun j ↦ (X (0, j) : MvPowerSeries (Fin 3 × Fin n) A))
        fun j ↦ X (1, j)) (fun j ↦ X (2, j)) =
      subst₂ f (fun j ↦ (X (0, j) : MvPowerSeries (Fin 3 × Fin n) A))
        (subst₂ f (fun j ↦ X (1, j)) fun j ↦ X (2, j))) :
    (MvFormalGroup.mk f h₁ h₂).toFun = f :=
  rfl

/-- The multiplicative formal group law `𝔾ₘ(X, Y) = X + Y + XY` over `ℤ` (Hazewinkel, Formal
Groups and Applications, (1.1.5)), as a `1`-dimensional `MvFormalGroup`: a commutative law that
is not the additive one.
Catalogue: ht-def-formal-group-law-2. -/
def multiplicativeInt_prepWitness : MvFormalGroup ℤ 1 :=
  formalGroupEquiv (FormalGroup.𝔾ₘ (R := ℤ))

/-- Witness for `IsComm`: the multiplicative formal group law over `ℤ` is commutative.
Catalogue: ht-def-formal-group-law-2. -/
theorem multInt_isComm_prepWitness : multiplicativeInt_prepWitness.IsComm :=
  (isComm_formalGroupEquiv_iff _).2 inferInstance

/-- The multiplicative law over `ℤ` is not the additive law `X + Y` (so the `IsComm` witness is
not the additive law). Catalogue: ht-def-formal-group-law-2. -/
theorem multiplicativeInt_ne_additive_prepWitness :
    multiplicativeInt_prepWitness ≠ additive ℤ 1 := by
  intro h
  have h1 := congrArg (fun G : MvFormalGroup ℤ 1 ↦ formalGroupEquiv.symm G) h
  simp only [multiplicativeInt_prepWitness, Equiv.symm_apply_apply] at h1
  have h2 := congrArg (fun F : FormalGroup ℤ ↦
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) F.toPowerSeries) h1
  simp [FormalGroup.𝔾ₘ, formalGroupEquiv, toFormalGroup, additive] at h2
  rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial] at h2
  simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial, finProdFinOne,
    Finsupp.ext_iff, Fin.forall_fin_two] at h2

/-- Agreement with Mathlib (Hazewinkel A.1.9): the inclusion `ι = MvPowerSeries.C` sends `a` to
the constant power series `a`, the augmentation `ε = MvPowerSeries.constantCoeff` takes the
coefficient of `X⁰`, and `ε (ι a) = a`.
Catalogue: ht-con-inclusion-and-augmentation-maps-for-a-formal-power-series-ri. -/
theorem inclusionAugmentation_agreement {K : Type*} [DecidableEq K] (a : A) :
    (∀ d : K →₀ ℕ, coeff d (C a : MvPowerSeries K A) = if d = 0 then a else 0) ∧
      (∀ f : MvPowerSeries K A, constantCoeff f = coeff 0 f) ∧
      constantCoeff (C a : MvPowerSeries K A) = a :=
  ⟨fun d ↦ coeff_C d a, fun f ↦ (coeff_zero_eq_constantCoeff_apply f).symm, constantCoeff_C a⟩

end MvFormalGroup.Sanity

