import Canon.RepresentationTheory.Hecke.Cyclotomic

noncomputable section

open FreeAlgebra

namespace AffineHecke.Cyclotomic.Sanity

/-- `q = 2 ∈ ℚˣ`. -/
abbrev q2 : ℚˣ := Units.mk0 2 (by norm_num)

/-- `3 ∈ ℚˣ`, the single point of `I`. -/
abbrev u3 : ℚˣ := Units.mk0 3 (by norm_num)

/-- The crossing `T_1` of `H_2`. -/
abbrev i0 : Fin (2 - 1) := ⟨0, by decide⟩

/-- The only crossing of `H_2`. -/
theorem fin21 (i : Fin (2 - 1)) : i = i0 := Fin.ext (show i.1 = 0 by have := i.2; omega)

/-- Generator values `T_1 ↦ -1`, `X_1^{±1} ↦ 3^{±1}`, `X_2^{±1} ↦ (3/2)^{±1}`. -/
def val : Gen 2 → ℚ
  | .x a => ![3, 3 / 2] a
  | .xinv a => ![1 / 3, 2 / 3] a
  | .t _ => -1

/-- Check: `H_2({3}, 1)` over `ℚ` with `q = 2` has the character `T_1 ↦ -1`,
`X_1 ↦ 3`, `X_2 ↦ 3/2`. It fails for the factor `X_1 + i`, for the relation on `X_n` instead of
`X_1`, for `(T_i - q)(T_i - 1) = 0`, for `(q - 1) X_i` on the right of the mixed relation, for
`X_a` sent to the generator `X_a⁻¹`, and for `T_i` normalised as `q - 1 - T_i`.
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
theorem character : ∃ χ : AffineHecke.Cyclotomic ℚ 2 q2 (Finsupp.single u3 1) →ₐ[ℚ] ℚ,
    χ (T ℚ q2 _ i0) = -1 ∧ χ (X ℚ q2 _ (0 : Fin 2)).val = 3 ∧
      χ (X ℚ q2 _ (1 : Fin 2)).val = 3 / 2 := by
  refine ⟨RingQuot.liftAlgHom ℚ ⟨lift ℚ val, ?_⟩, ?_⟩
  · intro a b h
    cases h with
    | quad i => simp [val]
    | far i j h => exact absurd h (by have := j.2; omega)
    | braid i j h => exact absurd h (by have := j.2; omega)
    | comm a b => simp only [map_mul]; exact mul_comm _ _
    | inv a => fin_cases a <;> simp [val]
    | inv' a => fin_cases a <;> simp [val]
    | distant i a h => simp only [map_mul]; exact mul_comm _ _
    | mixed i =>
      obtain rfl := fin21 i
      have hl : QuiverHecke.lft i0 = (0 : Fin 2) := rfl
      have hr : QuiverHecke.rgt i0 = (1 : Fin 2) := rfl
      rw [hl, hr]
      norm_num [val]
    | cyc a h =>
      obtain rfl : a = 0 := Fin.ext h
      have hp : (Finsupp.single u3 1).prod
          (fun (i : ℚˣ) m => (Polynomial.X - Polynomial.C (i : ℚ)) ^ m) =
          (Polynomial.X - Polynomial.C (u3 : ℚ)) ^ 1 := Finsupp.prod_single_index (pow_zero _)
      rw [← Polynomial.aeval_algHom_apply, lift_ι_apply, hp]
      simp [val]
  · simp [T, X, RingQuot.liftAlgHom_mkAlgHom_apply, val]

/-- Degenerate case: `I = ∅` (`d = 0`) and `n ≥ 1` give the zero ring (the empty product is `1`).
Catches dropping the cyclotomic relation (the affine Hecke algebra `H_n` itself).
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
theorem subsingleton_of_level_zero (k : Type*) [CommRing k] (n : ℕ) (hn : 1 ≤ n) (q : kˣ) :
    Subsingleton (AffineHecke.Cyclotomic k n q 0) := by
  have h := RingQuot.mkAlgHom_rel k (Rel.cyc (q := q) (d := 0) (⟨0, hn⟩ : Fin n) rfl)
  rw [Finsupp.prod_zero_index, map_one, map_one, map_zero] at h
  exact subsingleton_of_zero_eq_one h.symm

/-- Degenerate case: `H_0(∅, 0) = ℚ` is not the zero ring (with no strand there is no `X_1`,
so no cyclotomic relation, even at level zero).
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
theorem nontrivial_zero_strands : Nontrivial (AffineHecke.Cyclotomic ℚ 0 q2 0) := by
  let χ : AffineHecke.Cyclotomic ℚ 0 q2 0 →ₐ[ℚ] ℚ := RingQuot.liftAlgHom ℚ ⟨lift ℚ fun _ => 0, by
    intro a b h
    cases h with
    | quad i => exact absurd i.2 (by omega)
    | far i j h => exact absurd i.2 (by omega)
    | braid i j h => exact absurd i.2 (by omega)
    | comm a b => exact absurd a.2 (by omega)
    | inv a => exact absurd a.2 (by omega)
    | inv' a => exact absurd a.2 (by omega)
    | distant i a h => exact absurd a.2 (by omega)
    | mixed i => exact absurd i.2 (by omega)
    | cyc a h => exact absurd a.2 (by omega)⟩
  exact ⟨⟨0, 1, fun h => by simpa using congrArg χ h⟩⟩

/-- Characterisation, easiest instance: `T_i² = (q - 1) T_i + q` in `H_n(I, d)` (the quadratic
relation has eigenvalues `q` and `-1`). Fails for `(T_i - q)(T_i - 1) = 0`.
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
theorem T_mul_self (k : Type*) [CommRing k] (n : ℕ) (q : kˣ) (d : kˣ →₀ ℕ) (i : Fin (n - 1)) :
    T k q d i * T k q d i =
      algebraMap k _ ((q : k) - 1) * T k q d i + algebraMap k _ (q : k) := by
  have h : (T k q d i - algebraMap k _ (q : k)) * (T k q d i + 1) = 0 := by
    have := RingQuot.mkAlgHom_rel k (Rel.quad (q := q) (d := d) i)
    simpa only [T, map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes] using this
  rw [map_sub, map_one]
  set t := T k q d i
  set c := algebraMap k (AffineHecke.Cyclotomic k n q d) (q : k)
  have e : t * t = (t - c) * (t + 1) + ((c - 1) * t + c) := by
    simp only [sub_mul, mul_add, mul_one, one_mul]
    abel
  rw [e, h, zero_add]

end AffineHecke.Cyclotomic.Sanity

namespace DegenerateAffineHecke.Cyclotomic.Sanity

/-- The quotient map `H̄_n → H̄_n(I, d)`. -/
abbrev cmk (k : Type*) [CommRing k] (n : ℕ) (d : k →₀ ℕ) :
    DegenerateAffineHecke k n →ₐ[k] Cyclotomic k n d :=
  RingQuot.mkAlgHom k _

open scoped IsMulCommutative in
/-- There is a homomorphism from `k[x_1, …, x_n]` to `H̄_n(I, d)`. -/
theorem exists_polyHom (k : Type*) [CommRing k] (n : ℕ) (d : k →₀ ℕ) :
    ∃ f : MvPolynomial (Fin n) k →ₐ[k] Cyclotomic k n d, ∀ a, f (.X a) = cmk k n d (X k a) := by
  have : IsMulCommutative (Algebra.adjoin k (Set.range (X k (n := n)))) :=
    Algebra.isMulCommutative_adjoin k <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      have h := RingQuot.mkAlgHom_rel k (Rel.comm (k := k) a b)
      rwa [map_mul, map_mul] at h
  refine ⟨(cmk k n d).comp ((Algebra.adjoin k (Set.range (X k))).val.comp
    (MvPolynomial.aeval fun a => ⟨X k a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)), fun a => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

/-- `z_κ` is the image of the same product in `k[x_1, …, x_n]`. -/
theorem kappaProd_eq (k : Type*) [CommRing k] {n ℓ : ℕ} (π : Fin ℓ → k) (κ : Fin ℓ → ℕ)
    {f : MvPolynomial (Fin n) k →ₐ[k] Cyclotomic k n (∑ j, Finsupp.single (π j) 1)}
    (hf : ∀ a, f (.X a) = cmk k n _ (X k a)) :
    kappaProd (n := n) k π κ =
      f (∏ j, ∏ a : Fin n with a.1 < κ j, (MvPolynomial.X a - MvPolynomial.C (π j))) := by
  rw [Fin.prod_univ_def, map_list_prod, List.map_map, kappaProd]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  have h : (∏ a : Fin n with a.1 < κ j, (MvPolynomial.X a - MvPolynomial.C (π j)) :
      MvPolynomial (Fin n) k) = (((List.finRange n).filter fun a => a.1 < κ j).map fun a =>
        MvPolynomial.X a - MvPolynomial.C (π j)).prod := by
    rw [← List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  rw [Function.comp_apply, h, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  rw [Function.comp_apply, map_sub, hf, MvPolynomial.algHom_C]

/-- The cyclotomic polynomial of `λ = Σ_j ω_{π_j}` is `∏_j (x - π_j)`. -/
theorem cyclotomicPoly_sum (k : Type*) [CommRing k] {ℓ : ℕ} (π : Fin ℓ → k) :
    cyclotomicPoly k (∑ j, Finsupp.single (π j) 1) =
      ∏ j, (Polynomial.X - Polynomial.C (π j)) := by
  rw [cyclotomicPoly, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  exact Finset.prod_congr rfl fun j _ => (Finsupp.prod_single_index
    (h := fun i m => (Polynomial.X - Polynomial.C i) ^ m) (pow_zero _)).trans (pow_one _)

/-- The cyclotomic relation `∏_j (x_1 - π_j) = 0`. -/
theorem aeval_prod_eq_zero (k : Type*) [CommRing k] {n ℓ : ℕ} (π : Fin ℓ → k) (a : Fin n)
    (ha : a.1 = 0) : Polynomial.aeval (cmk k n (∑ j, Finsupp.single (π j) 1) (X k a))
      (∏ j, (Polynomial.X - Polynomial.C (π j))) = 0 := by
  rw [Polynomial.aeval_algHom_apply]
  exact (RingQuot.mkAlgHom_rel k ⟨⟨a, ha, by rw [cyclotomicPoly_sum]⟩, rfl⟩).trans (map_zero _)

/-- If some black strand is on the left of all red lines, then `z_κ = 0`: the product contains the
cyclotomic relation `∏_j (x_1 - π_j)`. Fails for the factors on the strands `k > κ(j)`.
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem kappaProd_eq_zero (k : Type*) [CommRing k] {n ℓ : ℕ} (π : Fin ℓ → k) (κ : Fin ℓ → ℕ)
    (hn : 0 < n) (hκ : ∀ j, 0 < κ j) : kappaProd (n := n) k π κ = 0 := by
  obtain ⟨f, hf⟩ := exists_polyHom k n (∑ j, Finsupp.single (π j) 1)
  have h1 := aeval_prod_eq_zero k π (⟨0, hn⟩ : Fin n) rfl
  rw [← hf, Polynomial.aeval_algHom_apply, map_prod] at h1
  have h2 : ∏ j, Polynomial.aeval (MvPolynomial.X ⟨0, hn⟩) (Polynomial.X - Polynomial.C (π j)) ∣
      ∏ j, ∏ a : Fin n with a.1 < κ j, (MvPolynomial.X a - MvPolynomial.C (π j)) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact Finset.dvd_prod_of_mem (fun a => MvPolynomial.X a - MvPolynomial.C (π j))
      (by simpa using hκ j)
  obtain ⟨r, hr⟩ := h2
  rw [kappaProd_eq k π κ hf, hr, map_mul, h1, zero_mul]

/-- `z_0 = 1`: if all red lines are on the left of all black strands, no strand crosses a red line.
Fails in Lean for the range `k = κ(j)+1, …, n` as we read it in (9.1), where `z_0` is zero.
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem kappaProd_zero (k : Type*) [CommRing k] {n ℓ : ℕ} (π : Fin ℓ → k) :
    kappaProd (n := n) k π 0 = 1 := by
  obtain ⟨f, hf⟩ := exists_polyHom k n (∑ j, Finsupp.single (π j) 1)
  rw [kappaProd_eq k π 0 hf]
  simp

/-- One strand between the first and the second of two red lines: `z_κ = x_1 - π_2`, whose image on
`P ⊗ V` is induced from `V_1` (proof of Proposition 9.9). Fails for the factor `x_1 - π_1`.
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem kappaProd_between (k : Type*) [CommRing k] (c d : k) :
    kappaProd (n := 1) k ![c, d] ![0, 1] = cmk k 1 _ (X k 0) - algebraMap k _ d := by
  obtain ⟨f, hf⟩ := exists_polyHom k 1 (∑ j, Finsupp.single (![c, d] j) 1)
  rw [kappaProd_eq k _ _ hf, ← hf, ← MvPolynomial.algHom_C f]
  refine (congrArg f ?_).trans (map_sub f _ _)
  simp

/-- `M_0` is the block `H^{λ,r}` of `H^λ_n`: all elements on which the `∏_{w ∈ W} (x_a - w)` act
nilpotently. Fails in Lean for the range as we read it in (9.1), where `M_0` is zero.
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem mem_kappaModule_zero (k : Type*) [CommRing k] {n ℓ : ℕ} (π : Fin ℓ → k) (W : Finset k)
    (m : Cyclotomic k n (∑ j, Finsupp.single (π j) 1)) :
    m ∈ kappaModule k π W 0 ↔ ∀ a, ∃ N : ℕ, Polynomial.aeval (cmk k n _ (X k a))
      (∏ w ∈ W, (Polynomial.X - Polynomial.C w)) ^ N * m = 0 := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [kappaProd_zero]
  exact Submodule.mem_span_singleton.2
    ⟨MulOpposite.op m, by rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]⟩

/-- For one strand and every `π_j` in the window `W`, `M_0` is the whole of `H^λ_1` (the spectrum
`{π_j}` of `x_1` lies in `W`). Fails for `M_κ` taken as the right annihilator `{m | z_κ m = 0}` of
`z_κ` (then `M_0 = 0`).
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem kappaModule_eq_top (k : Type*) [CommRing k] {ℓ : ℕ} (π : Fin ℓ → k) (W : Finset k)
    (hπ : ∀ j, π j ∈ W) : kappaModule (n := 1) k π W 0 = ⊤ := by
  have hd : ∏ j, (Polynomial.X - Polynomial.C (π j)) ∣
      (∏ w ∈ W, (Polynomial.X - Polynomial.C w)) ^ ℓ := by
    rw [show (∏ w ∈ W, (Polynomial.X - Polynomial.C w)) ^ ℓ =
        ∏ _j : Fin ℓ, ∏ w ∈ W, (Polynomial.X - Polynomial.C w) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => Finset.dvd_prod_of_mem _ (hπ j)
  obtain ⟨r, hr⟩ := hd
  refine eq_top_iff.2 fun m _ => (mem_kappaModule_zero k π W m).2 fun a => ⟨ℓ, ?_⟩
  obtain rfl : a = 0 := Subsingleton.elim _ _
  rw [← map_pow, hr, map_mul, aeval_prod_eq_zero k π 0 rfl, zero_mul, zero_mul]

/-- If some black strand is on the left of all red lines, then `M_κ = 0`, for every window `W`.
Fails for the annihilator reading of `M_κ`.
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem kappaModule_eq_bot (k : Type*) [CommRing k] {n ℓ : ℕ} (π : Fin ℓ → k) (κ : Fin ℓ → ℕ)
    (hn : 0 < n) (hκ : ∀ j, 0 < κ j) (W : Finset k) : kappaModule (n := n) k π W κ = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  obtain ⟨h, -⟩ : _ ∧ _ := hm
  rw [kappaProd_eq_zero k π κ hn hκ, Submodule.span_singleton_eq_bot.2 rfl] at h
  exact h

/-- Generator values `X_1 ↦ 1`, `X_2 ↦ 0`, `T_1 ↦ -1` of a character of `H^{ω_1}_2`. -/
def val2 : DegenerateAffineHecke.Gen 2 → ℚ
  | .x a => ![1, 0] a
  | .t _ => -1

/-- The character `X_1 ↦ 1`, `X_2 ↦ 0`, `T_1 ↦ -1` of `H̄_2`. -/
def chi2 : DegenerateAffineHecke ℚ 2 →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨lift ℚ val2, by
    intro a b h
    cases h with
    | sq i => simp [val2]
    | far i j h => exact absurd h (by have := j.2; omega)
    | braid i j h => exact absurd h (by have := j.2; omega)
    | comm a b => simp only [map_mul]; exact mul_comm _ _
    | mixed i a =>
      obtain rfl : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; omega)
      fin_cases a <;> simp [val2, QuiverHecke.lft, QuiverHecke.rgt, QuiverHecke.sw]⟩

/-- `H^{ω_1}_2`, two strands, `λ = ω_1`. -/
abbrev H12 : Type := Cyclotomic ℚ 2 (∑ j, Finsupp.single (![(1 : ℚ)] j) 1)

/-- Separates the truncation `H^{λ,r} = e_g H^λ e_g` (Webster, Prop. 9.6): `λ = ω_1`, `π = (1)`,
two strands, rank `2` (window `{1, 2}`), `κ = (0)`, so `z_κ = 1`. In `H^{ω_1}_2` the element
`x_2 - 2` is a generalised eigenvector of `x_2` at `0`, outside the window, so `x_2 - 2 ∉ M_κ`.
Fails for `M_κ = z_κ H^λ_2` untruncated (then `M_κ` is everything).
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem sub_two_not_mem_kappaModule :
    (RingQuot.mkAlgHom ℚ _ (X ℚ (1 : Fin 2)) - algebraMap ℚ H12 2 : H12) ∉
      kappaModule (n := 2) ℚ ![(1 : ℚ)] {1, 2} 0 := by
  have hp : cyclotomicPoly ℚ (∑ j, Finsupp.single (![(1 : ℚ)] j) 1) =
      (Polynomial.X - Polynomial.C 1) ^ 1 := by
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    exact Finsupp.prod_single_index (pow_zero _)
  have hX0 : chi2 (X ℚ 0) = 1 := by
    simp [chi2, X, RingQuot.liftAlgHom_mkAlgHom_apply, val2]
  have hX1 : chi2 (X ℚ 1) = 0 := by
    simp [chi2, X, RingQuot.liftAlgHom_mkAlgHom_apply, val2]
  let χ : H12 →ₐ[ℚ] ℚ :=
    RingQuot.liftAlgHom ℚ ⟨chi2, by
      rintro a b ⟨⟨a₀, ha₀, rfl⟩, rfl⟩
      obtain rfl : a₀ = 0 := Fin.ext ha₀
      rw [← Polynomial.aeval_algHom_apply, hX0, hp, map_zero]
      simp⟩
  have hχ : χ (RingQuot.mkAlgHom ℚ _ (X ℚ (1 : Fin 2))) = 0 := by
    simp [χ, RingQuot.liftAlgHom_mkAlgHom_apply, hX1]
  intro hm
  obtain ⟨-, hw⟩ : _ ∧ _ := hm
  obtain ⟨N, hN⟩ := hw 1
  have h := congrArg χ hN
  rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, hχ, map_sub χ, hχ, map_zero,
    AlgHom.commutes] at h
  norm_num [Polynomial.eval_prod] at h

/-- Generalised, not plain, eigenvectors: in `H^{2ω_c}_1 = k[x]/(x - c)²` with `κ = (0, 0)` and
`c` in the window `W`, `1 ∈ M_κ^{(c)}` although `(x_1 - c) · 1 ≠ 0` in general. Fails for `M_κ^i`
defined with `(x_a - i_a) m = 0` (eigenvectors).
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem one_mem_kappaWeightModule (k : Type*) [CommRing k] (c : k) (W : Finset k) (hc : c ∈ W) :
    (1 : Cyclotomic k 1 (∑ j, Finsupp.single (![c, c] j) 1)) ∈
      kappaWeightModule (n := 1) k ![c, c] W 0 ![c] := by
  have hp : cyclotomicPoly k (∑ j, Finsupp.single (![c, c] j) 1) =
      (Polynomial.X - Polynomial.C c) ^ 2 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Finsupp.single_add]
    exact Finsupp.prod_single_index (pow_zero _)
  have h : cmk k 1 (∑ j, Finsupp.single (![c, c] j) 1)
      (Polynomial.aeval (X k 0) ((Polynomial.X - Polynomial.C c) ^ 2)) = cmk k 1 _ 0 :=
    RingQuot.mkAlgHom_rel k ⟨⟨0, rfl, congrArg (Polynomial.aeval (X k 0)) hp.symm⟩, rfl⟩
  rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_pow, map_sub, map_zero,
    AlgHom.commutes] at h
  have htop := kappaModule_eq_top k ![c, c] W (fun j => by fin_cases j <;> simpa using hc)
  refine (show _ ∧ _ from ⟨?_, fun a => ⟨2, ?_⟩⟩)
  · rw [htop]
    exact Submodule.mem_top
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    simpa using h

/-- The character `X_1 ↦ 0` of `H̄_1`. -/
def chi0 : DegenerateAffineHecke ℚ 1 →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨lift ℚ fun _ => 0, by
    intro a b h
    cases h with
    | sq i => exact absurd i.2 (by omega)
    | far i j h => exact absurd i.2 (by omega)
    | braid i j h => exact absurd i.2 (by omega)
    | comm a b => simp only [map_mul]; exact mul_comm _ _
    | mixed i a => exact absurd i.2 (by omega)⟩

/-- `H^{ω_0}_1 = ℚ[x]/(x)`. -/
abbrev H0 : Type := Cyclotomic ℚ 1 (∑ j, Finsupp.single (![(0 : ℚ)] j) 1)

/-- `M_κ^i` sees the weight: in `H^{ω_0}_1 = ℚ[x]/(x)` with `κ = (0)` and window `{0}` (so `M_κ`
is everything), `1 ∉ M_κ^{(1)}`. Fails for `M_κ^i` taken to be `M_κ` (the idempotent `e(i)`
forgotten).
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
theorem one_not_mem_kappaWeightModule :
    (1 : Cyclotomic ℚ 1 (∑ j, Finsupp.single (![0] j) 1)) ∉
      kappaWeightModule (n := 1) ℚ ![(0 : ℚ)] {0} 0 ![1] := by
  have hp : cyclotomicPoly ℚ (∑ j, Finsupp.single (![(0 : ℚ)] j) 1) =
      (Polynomial.X - Polynomial.C 0) ^ 1 := by
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    exact Finsupp.prod_single_index (pow_zero _)
  have hX : chi0 (X ℚ 0) = 0 := by
    simp [chi0, X, RingQuot.liftAlgHom_mkAlgHom_apply]
  let χ : Cyclotomic ℚ 1 (∑ j, Finsupp.single (![(0 : ℚ)] j) 1) →ₐ[ℚ] ℚ :=
    RingQuot.liftAlgHom ℚ ⟨chi0, by
      rintro a b ⟨⟨a₀, ha₀, rfl⟩, rfl⟩
      obtain rfl : a₀ = 0 := Fin.ext ha₀
      rw [← Polynomial.aeval_algHom_apply, hX, hp, map_zero]
      simp⟩
  intro hm
  obtain ⟨-, hw⟩ : _ ∧ _ := hm
  obtain ⟨N, hN⟩ := hw 0
  have hs : χ ((RingQuot.mkAlgHom ℚ _ (X ℚ 0) : H0) -
      algebraMap ℚ (H0) ((![1] : Fin 1 → ℚ) 0)) =
      χ (RingQuot.mkAlgHom ℚ _ (X ℚ 0)) -
        χ (algebraMap ℚ (H0) ((![1] : Fin 1 → ℚ) 0)) :=
    map_sub χ _ _
  have h1 : χ (((RingQuot.mkAlgHom ℚ _ (X ℚ 0) : H0) -
      algebraMap ℚ (H0) ((![1] : Fin 1 → ℚ) 0)) ^ N *
        1) = 0 :=
    (congrArg χ hN).trans (map_zero χ)
  have h2 : χ (((RingQuot.mkAlgHom ℚ _ (X ℚ 0) : H0) -
      algebraMap ℚ (H0) ((![1] : Fin 1 → ℚ) 0)) ^ N *
        1) = (-1) ^ N := by
    rw [mul_one, map_pow, hs]
    simp [χ, hX]
  exact pow_ne_zero N (by norm_num) (h2.symm.trans h1)

end DegenerateAffineHecke.Cyclotomic.Sanity
