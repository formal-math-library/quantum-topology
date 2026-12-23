/-
Tests for the modified quantum group `U̇(sl_n)`.
-/
import Canon.QuantumGroup.IdempotentedSln
import Canon.QuantumGroup.IdempotentedAlgebra.Sanity
import Canon.Lemmas.QuantumGroup.IdempotentedSerreTwo

/-!
# Tests for `U̇(sl_n)`

The idempotent `1_lam` of `U̇(sl_n)` is written `Udot.Sln.idem n lam`, and the generators
`E_i 1_lam`, `F_i 1_lam` are `Udot.Sln.genE n i lam mu hw`, `Udot.Sln.genF n i lam mu hw`, where
`mu = lam ± i_X` is the left weight.

* The root datum: the coordinates of `i_X` and of `λ + i_X` (at `i`, at a neighbour of `i`,
  elsewhere), the displayed cases `i = 1`, `1 < i < n - 1`, `i = n - 1` for `sl_5`, the cases
  `sl_2` and `sl_3`, `⟨i, λ⟩ = λ_i`, `⟨i, j_X⟩ = a_ij`, and `i · j = a_ij`, so `i · i = 2`.
* The algebra: the product is bilinear over `ℚ(q)`; the `1_lam` are nonzero orthogonal
  idempotents; `E_i 1_lam` has left weight `lam + i_X` and `F_i 1_lam` has left weight
  `lam - i_X`, with the values for both vertices of `sl_3`;
  `E_i F_i 1_lam - F_i E_i 1_lam = [lam_i] 1_lam` with the quantum integer at `q`;
  `E_i F_j 1_lam = F_j E_i 1_lam` for `i ≠ j`; the quantum Serre relations
  `E_i E_i E_j 1_lam - (q + q⁻¹) E_i E_j E_i 1_lam + E_j E_i E_i 1_lam = 0` for neighbours `i`, `j`
  of the chain, and the same for the `F_i`; `E_i E_j 1_lam = E_j E_i 1_lam` for vertices that are
  not neighbours, with the vertices `1` and `3` of `sl_4`, while `E_i E_j 1_lam ≠ E_j E_i 1_lam`
  for neighbours, with the case of `sl_3`; the left weight of `E_2 1_0` for the middle vertex of
  `sl_4`; for `n ≥ 2` there is no unit.
* Outside the source, `n ≤ 1`: every element is a multiple of `1_0`, which is then a unit.
-/

namespace QuantumGroup

namespace Udot

section Datum

/-- The coordinates of `i_X`: `2` at `i`, `-1` at the neighbours of `i`, `0` elsewhere. -/
theorem slnRoot_apply (n : ℕ) (i j : Fin (n - 1)) :
    slnRoot n i j =
      if j = i then 2 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then -1 else 0 :=
  rfl

/-- The `i`-th coordinate of `λ + i_X` is `λ_i + 2`. -/
theorem add_slnRoot_apply_self (n : ℕ) (i : Fin (n - 1)) (lam : Fin (n - 1) → ℤ) :
    (lam + slnRoot n i) i = lam i + 2 := by
  rw [Pi.add_apply, slnRoot_apply, if_pos rfl]

/-- The coordinate of `λ + i_X` at a neighbour `j` of `i` is `λ_j - 1`. -/
theorem add_slnRoot_apply_of_adjacent (n : ℕ) (i j : Fin (n - 1)) (lam : Fin (n - 1) → ℤ)
    (hij : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) : (lam + slnRoot n i) j = lam j - 1 := by
  have hne : j ≠ i := by
    rintro rfl
    omega
  rw [Pi.add_apply, slnRoot_apply, if_neg hne, if_pos hij]
  rfl

/-- The coordinates of `λ + i_X` away from `i` and its neighbours are those of `λ`. -/
theorem add_slnRoot_apply_of_far (n : ℕ) (i j : Fin (n - 1)) (lam : Fin (n - 1) → ℤ)
    (hne : j ≠ i) (hij : ¬ ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j)) :
    (lam + slnRoot n i) j = lam j := by
  rw [Pi.add_apply, slnRoot_apply, if_neg hne, if_neg hij, add_zero]

/-- `sl_5`, first vertex: `λ + 1_X = (λ_1 + 2, λ_2 - 1, λ_3, λ_4)`. -/
theorem sl5_add_slnRoot_first (a b c d : ℤ) :
    (![a, b, c, d] + slnRoot 5 0 : Fin 4 → ℤ) = ![a + 2, b - 1, c, d] := by
  funext j
  fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  rfl

/-- `sl_5`, a middle vertex: `λ + 2_X = (λ_1 - 1, λ_2 + 2, λ_3 - 1, λ_4)`. -/
theorem sl5_add_slnRoot_middle (a b c d : ℤ) :
    (![a, b, c, d] + slnRoot 5 1 : Fin 4 → ℤ) = ![a - 1, b + 2, c - 1, d] := by
  funext j
  fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  all_goals rfl

/-- `sl_5`, last vertex: `λ + 4_X = (λ_1, λ_2, λ_3 - 1, λ_4 + 2)`. -/
theorem sl5_add_slnRoot_last (a b c d : ℤ) :
    (![a, b, c, d] + slnRoot 5 3 : Fin 4 → ℤ) = ![a, b, c - 1, d + 2] := by
  funext j
  fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  rfl

/-- `sl_2`: one vertex, and `λ + 1_X = λ + 2`. -/
theorem sl2_add_slnRoot (a : ℤ) : (![a] + slnRoot 2 0 : Fin 1 → ℤ) = ![a + 2] := by
  funext j
  fin_cases j
  simp [slnRoot, CartanMatrix.A]

/-- `sl_3`: `λ + 1_X = (λ_1 + 2, λ_2 - 1)` and `λ + 2_X = (λ_1 - 1, λ_2 + 2)`. -/
theorem sl3_add_slnRoot (a b : ℤ) :
    (![a, b] + slnRoot 3 0 : Fin 2 → ℤ) = ![a + 2, b - 1] ∧
      (![a, b] + slnRoot 3 1 : Fin 2 → ℤ) = ![a - 1, b + 2] := by
  constructor <;> funext j <;> fin_cases j <;> simp [slnRoot, CartanMatrix.A] <;> rfl

/-- The pairing with the simple coroot `i` is the `i`-th coordinate: `⟨i, λ⟩ = λ_i`. -/
theorem slnCoroot_apply (n : ℕ) (i : Fin (n - 1)) (lam : Fin (n - 1) → ℤ) :
    slnCoroot n i lam = lam i :=
  rfl

/-- `⟨i, j_X⟩ = a_ij`, the entry of the Cartan matrix of type `A_(n-1)`: the weights `i_X` and
the coordinates form a root datum of type `slnDatum n`. -/
theorem slnCoroot_slnRoot (n : ℕ) (i j : Fin (n - 1)) :
    slnCoroot n i (slnRoot n j) = CartanMatrix.A (n - 1) i j ∧
      slnCoroot n i (slnRoot n j) = (slnDatum n).cartan i j :=
  ⟨rfl, rfl⟩

/-- The form of the Cartan datum of `sl_n` is `i · j = a_ij`: `i · i = 2`, `i · j = -1` for
neighbours in the chain and `i · j = 0` otherwise. -/
theorem slnDatum_pairing (n : ℕ) (i j : Fin (n - 1)) :
    (slnDatum n).pairing i j =
      if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  change ((1 : ℕ) : ℤ) * CartanMatrix.A (n - 1) i j = _
  rw [Nat.cast_one, one_mul]
  rfl

end Datum

section Algebra

variable (n : ℕ)

/-- The idempotent `1_lam` of `U̇(sl_n)`. -/
noncomputable def Sln.idem (lam : Fin (n - 1) → ℤ) : Sln n :=
  Udot.idem (slnDatum n) (slnRoot n) (slnCoroot n) lam

/-- The generator `E_i 1_lam` of `U̇(sl_n)`; its left weight is `mu = lam + i_X`. -/
noncomputable def Sln.genE (i : Fin (n - 1)) (lam mu : Fin (n - 1) → ℤ)
    (hw : lam + slnRoot n i = mu) : Sln n :=
  Udot.genE (slnDatum n) (slnRoot n) (slnCoroot n) i lam mu hw

/-- The generator `F_i 1_lam` of `U̇(sl_n)`; its left weight is `mu = lam - i_X`. -/
noncomputable def Sln.genF (i : Fin (n - 1)) (lam mu : Fin (n - 1) → ℤ)
    (hw : lam - slnRoot n i = mu) : Sln n :=
  Udot.genF (slnDatum n) (slnRoot n) (slnCoroot n) i lam mu hw

/-- Scalars of `ℚ(q)` move out of both factors of a product in `U̇(sl_n)`. -/
theorem Sln.smul_mul_smul (c d : RatFunc ℚ) (x y : Sln n) :
    (c • x) * (d • y) = (c * d) • (x * y) :=
  ((Udot.smul_mul_eq (slnDatum n) (slnRoot n) (slnCoroot n) c x (d • y)).trans
    (congrArg (c • ·) (Udot.mul_smul_eq (slnDatum n) (slnRoot n) (slnCoroot n) d x y))).trans
    (smul_smul c d (x * y))

/-- Relation (a): the `1_lam` are pairwise orthogonal idempotents. -/
theorem Sln.idem_mul_idem (lam mu : Fin (n - 1) → ℤ) :
    Sln.idem n lam * Sln.idem n mu = if lam = mu then Sln.idem n lam else 0 :=
  Udot.idem_mul_idem (slnDatum n) (slnRoot n) (slnCoroot n) lam mu

/-- The idempotents `1_lam` of `U̇(sl_n)` are not zero. -/
theorem Sln.idem_ne_zero (lam : Fin (n - 1) → ℤ) : Sln.idem n lam ≠ 0 :=
  Udot.idem_ne_zero_of_rootDatum (slnDatum n) (slnRoot n) (slnCoroot n) (fun _ _ => rfl) lam

/-- Relation (c): `1_nu E_i 1_lam` is `E_i 1_lam` for `nu = lam + i_X` and `0` for every other
weight `nu`, and `E_i 1_lam 1_lam = E_i 1_lam`. -/
theorem Sln.idem_mul_genE (i : Fin (n - 1)) (lam mu nu : Fin (n - 1) → ℤ)
    (hw : lam + slnRoot n i = mu) :
    Sln.idem n nu * Sln.genE n i lam mu hw = (if mu = nu then Sln.genE n i lam mu hw else 0) ∧
      Sln.genE n i lam mu hw * Sln.idem n lam = Sln.genE n i lam mu hw :=
  ⟨Udot.idem_mul_ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam mu nu _,
    (Udot.idem_mul_genE_mul_idem (slnDatum n) (slnRoot n) (slnCoroot n) i lam mu hw).2⟩

/-- Relation (d): `1_nu F_i 1_lam` is `F_i 1_lam` for `nu = lam - i_X` and `0` for every other
weight `nu`, and `F_i 1_lam 1_lam = F_i 1_lam`. -/
theorem Sln.idem_mul_genF (i : Fin (n - 1)) (lam mu nu : Fin (n - 1) → ℤ)
    (hw : lam - slnRoot n i = mu) :
    Sln.idem n nu * Sln.genF n i lam mu hw = (if mu = nu then Sln.genF n i lam mu hw else 0) ∧
      Sln.genF n i lam mu hw * Sln.idem n lam = Sln.genF n i lam mu hw :=
  ⟨Udot.idem_mul_ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam mu nu _,
    (Udot.idem_mul_genF_mul_idem (slnDatum n) (slnRoot n) (slnCoroot n) i lam mu hw).2⟩

/-- `sl_3`, the weights of the generators read off from products: `E_1 1_(0,0)` has left weight
`(2, -1)` and, for the last vertex `i = n - 1 = 2`, `E_2 1_(0,0)` has left weight `(-1, 2)`. -/
theorem Sln.sl3_exists_idem_mul_genE :
    (∃ h : (![0, 0] : Fin (3 - 1) → ℤ) + slnRoot 3 0 = ![2, -1],
        Sln.idem 3 ![2, -1] * Sln.genE 3 0 ![0, 0] ![2, -1] h =
          Sln.genE 3 0 ![0, 0] ![2, -1] h) ∧
      ∃ h : (![0, 0] : Fin (3 - 1) → ℤ) + slnRoot 3 1 = ![-1, 2],
        Sln.idem 3 ![-1, 2] * Sln.genE 3 1 ![0, 0] ![-1, 2] h =
          Sln.genE 3 1 ![0, 0] ![-1, 2] h := by
  have h0 : (![0, 0] : Fin (3 - 1) → ℤ) + slnRoot 3 0 = ![2, -1] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  have h1 : (![0, 0] : Fin (3 - 1) → ℤ) + slnRoot 3 1 = ![-1, 2] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  exact ⟨⟨h0, ((Sln.idem_mul_genE 3 0 _ _ _ h0).1).trans (if_pos rfl)⟩,
    ⟨h1, ((Sln.idem_mul_genE 3 1 _ _ _ h1).1).trans (if_pos rfl)⟩⟩

/-- The commutator relation of `U_q(sl_n)` in `U̇(sl_n)`: with `mu = lam - i_X` and
`nu = lam + i_X`, `(E_i 1_mu) (F_i 1_lam) - (F_i 1_nu) (E_i 1_lam) = [lam_i] 1_lam`, the quantum
integer `[m] = (q^m - q^(-m)) / (q - q⁻¹)` being taken at `q` itself. -/
theorem Sln.genE_mul_genF_sub_genF_mul_genE (i : Fin (n - 1)) (lam mu nu : Fin (n - 1) → ℤ)
    (hF : lam - slnRoot n i = mu) (hE : mu + slnRoot n i = lam) (hE' : lam + slnRoot n i = nu)
    (hF' : nu - slnRoot n i = lam) :
    Sln.genE n i mu lam hE * Sln.genF n i lam mu hF -
        Sln.genF n i nu lam hF' * Sln.genE n i lam nu hE' =
      (qInt indeterminate (lam i) : RatFunc ℚ) • Sln.idem n lam := by
  have h := Udot.genE_mul_genF_sub_genF_mul_genE (slnDatum n) (slnRoot n) (slnCoroot n) i lam mu
    nu hF hE hE' hF'
  have hd : indeterminate ^ (slnDatum n).d i = indeterminate := pow_one _
  rw [hd] at h
  exact h

/-- `E_i F_j 1_lam = F_j E_i 1_lam` in `U̇(sl_n)` for `i ≠ j`: with `mu = lam - j_X`,
`mu' = lam + i_X` and `nu = lam + i_X - j_X`, `(E_i 1_mu) (F_j 1_lam) = (F_j 1_mu') (E_i 1_lam)`. -/
theorem Sln.genE_mul_genF_of_ne (i j : Fin (n - 1)) (hij : i ≠ j)
    (lam mu mu' nu : Fin (n - 1) → ℤ) (hF : lam - slnRoot n j = mu) (hE : mu + slnRoot n i = nu)
    (hE' : lam + slnRoot n i = mu') (hF' : mu' - slnRoot n j = nu) :
    Sln.genE n i mu nu hE * Sln.genF n j lam mu hF =
      Sln.genF n j mu' nu hF' * Sln.genE n i lam mu' hE' := by
  have hw : lam + wtDiv (slnRoot n) ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), j, 1)]) = nu := by
    rw [UdotOver.wtDiv_append, wtDiv_E, wtDiv_F, ← hE, ← hF]
    abel
  have hw' : lam + wtDiv (slnRoot n) ([((-1 : ℤˣ), j, 1)] ++ [((1 : ℤˣ), i, 1)]) = nu := by
    rw [UdotOver.wtDiv_append, wtDiv_E, wtDiv_F, ← hF', ← hE']
    abel
  have e1 := UdotOver.comp_divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ)
    indeterminate lam mu nu [(1, i, 1)] [(-1, j, 1)]
    ((congrArg (mu + ·) (wtDiv_E (slnRoot n) i)).trans hE)
    (((congrArg (lam + ·) (wtDiv_F (slnRoot n) j)).trans
      (sub_eq_add_neg lam (slnRoot n j)).symm).trans hF) hw
  have e2 := UdotOver.comp_divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ)
    indeterminate lam mu' nu [(-1, j, 1)] [(1, i, 1)]
    (((congrArg (mu' + ·) (wtDiv_F (slnRoot n) j)).trans
      (sub_eq_add_neg mu' (slnRoot n j)).symm).trans hF')
    ((congrArg (lam + ·) (wtDiv_E (slnRoot n) i)).trans hE') hw'
  have e3 := UdotOver.divWord_EF_eq_FE (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ)
    indeterminate hij lam nu hw hw'
  exact (Udot.ofHom_mul_ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam mu nu _ _).trans
    ((congrArg (Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu)
      ((e1.trans e3).trans e2.symm)).trans
      (Udot.ofHom_mul_ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam mu' nu _ _).symm)

/-- The entries of the Cartan matrix of `sl_n`: `a_ij = -1` for neighbours `i`, `j` of the chain
and `a_ij = 0` for distinct vertices that are not neighbours. -/
theorem slnDatum_cartan_of_ne (i j : Fin (n - 1)) (hne : i ≠ j) :
    (slnDatum n).cartan i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 :=
  if_neg hne

/-- The quantum Serre relation of `U_q(sl_n)` in `U̇(sl_n)` for neighbours `i`, `j` of the chain:
`E_i E_i E_j 1_lam - (q + q⁻¹) E_i E_j E_i 1_lam + E_j E_i E_i 1_lam = 0`.  The weights in between
are `a = lam + j_X`, `c = lam + i_X`, `b = lam + i_X + j_X`, `d = lam + 2 i_X` and
`nu = lam + 2 i_X + j_X`. -/
theorem Sln.serre_genE_of_adjacent (i j : Fin (n - 1))
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (lam a b c d nu : Fin (n - 1) → ℤ)
    (h₁ : lam + slnRoot n j = a) (h₂ : a + slnRoot n i = b) (h₃ : b + slnRoot n i = nu)
    (h₄ : lam + slnRoot n i = c) (h₅ : c + slnRoot n j = b) (h₆ : c + slnRoot n i = d)
    (h₇ : d + slnRoot n j = nu) :
    Sln.genE n i b nu h₃ * Sln.genE n i a b h₂ * Sln.genE n j lam a h₁ -
        ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
          (Sln.genE n i b nu h₃ * Sln.genE n j c b h₅ * Sln.genE n i lam c h₄) +
      Sln.genE n j d nu h₇ * Sln.genE n i c d h₆ * Sln.genE n i lam c h₄ = 0 := by
  have hne : i ≠ j := by
    rintro rfl
    omega
  have ha : (slnDatum n).cartan i j = -1 := (slnDatum_cartan_of_ne n i j hne).trans (if_pos hij)
  have w₁ : lam + wtDiv (slnRoot n) [((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] =
      nu := by
    rw [← h₃, ← h₂, ← h₁]
    simp [wtDiv]
    abel
  have w₂ : lam + wtDiv (slnRoot n) [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] =
      nu := by
    rw [← h₃, ← h₅, ← h₄]
    simp [wtDiv]
    abel
  have w₃ : lam + wtDiv (slnRoot n) [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] =
      nu := by
    rw [← h₇, ← h₆, ← h₄]
    simp [wtDiv]
    abel
  have p₁ : Sln.genE n i b nu h₃ * Sln.genE n i a b h₂ * Sln.genE n j lam a h₁ =
      Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu
        (UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
          [(1, i, 1), (1, i, 1), (1, j, 1)] lam nu w₁) :=
    (congrArg (· * Sln.genE n j lam a h₁)
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) a b nu
        [(1, i, 1)] [(1, i, 1)] _ _ (by rw [← h₃, ← h₂]; simp [wtDiv]; abel))).trans
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam a nu
        [(1, i, 1), (1, i, 1)] [(1, j, 1)] _ _ w₁)
  have p₂ : Sln.genE n i b nu h₃ * Sln.genE n j c b h₅ * Sln.genE n i lam c h₄ =
      Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu
        (UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
          [(1, i, 1), (1, j, 1), (1, i, 1)] lam nu w₂) :=
    (congrArg (· * Sln.genE n i lam c h₄)
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) c b nu
        [(1, i, 1)] [(1, j, 1)] _ _ (by rw [← h₃, ← h₅]; simp [wtDiv]; abel))).trans
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam c nu
        [(1, i, 1), (1, j, 1)] [(1, i, 1)] _ _ w₂)
  have p₃ : Sln.genE n j d nu h₇ * Sln.genE n i c d h₆ * Sln.genE n i lam c h₄ =
      Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu
        (UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
          [(1, j, 1), (1, i, 1), (1, i, 1)] lam nu w₃) :=
    (congrArg (· * Sln.genE n i lam c h₄)
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) c d nu
        [(1, j, 1)] [(1, i, 1)] _ _ (by rw [← h₇, ← h₆]; simp [wtDiv]; abel))).trans
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam c nu
        [(1, j, 1), (1, i, 1)] [(1, i, 1)] _ _ w₃)
  have hq : qInt (indeterminate ^ (slnDatum n).d i) 2 =
      (RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹ := by
    rw [show indeterminate ^ (slnDatum n).d i = indeterminate from pow_one _, qInt_two]
    simp [indeterminate]
  let x₁ : Hom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu :=
    UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
      [(1, i, 1), (1, i, 1), (1, j, 1)] lam nu w₁
  let x₂ : Hom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu :=
    UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
      [(1, i, 1), (1, j, 1), (1, i, 1)] lam nu w₂
  let x₃ : Hom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu :=
    UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
      [(1, j, 1), (1, i, 1), (1, i, 1)] lam nu w₃
  have key : x₁ - ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) • x₂ + x₃ = 0 :=
    hq ▸ UdotOver.divWord_serre_two (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ)
      indeterminate 1 hne ha lam nu w₁ w₂ w₃
  have e := congrArg (Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu) key
  rw [map_add, map_sub, map_smul, map_zero] at e
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) p₁
    (congrArg (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) • ·) p₂)) p₃).trans e

/-- `E_i E_j 1_lam = E_j E_i 1_lam` in `U̇(sl_n)` for distinct vertices `i`, `j` that are not
neighbours in the chain. -/
theorem Sln.genE_mul_genE_of_far (i j : Fin (n - 1)) (hne : i ≠ j)
    (hij : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) (lam a c nu : Fin (n - 1) → ℤ)
    (h₁ : lam + slnRoot n j = a) (h₂ : a + slnRoot n i = nu) (h₃ : lam + slnRoot n i = c)
    (h₄ : c + slnRoot n j = nu) :
    Sln.genE n i a nu h₂ * Sln.genE n j lam a h₁ =
      Sln.genE n j c nu h₄ * Sln.genE n i lam c h₃ := by
  have ha : (slnDatum n).cartan i j = 0 := (slnDatum_cartan_of_ne n i j hne).trans (if_neg hij)
  have w₁ : lam + wtDiv (slnRoot n) [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = nu := by
    rw [← h₂, ← h₁]
    simp [wtDiv]
    abel
  have w₂ : lam + wtDiv (slnRoot n) [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = nu := by
    rw [← h₄, ← h₃]
    simp [wtDiv]
    abel
  exact (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam a nu
    [(1, i, 1)] [(1, j, 1)] _ _ w₁).trans
    ((congrArg (Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu)
      (UdotOver.divWord_comm_of_cartan_eq_zero (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ)
        indeterminate 1 hne ha lam nu w₁ w₂)).trans
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam c nu
        [(1, j, 1)] [(1, i, 1)] _ _ w₂).symm)

/-- `E_i E_j 1_lam ≠ E_j E_i 1_lam` in `U̇(sl_n)` for neighbours `i`, `j` of the chain: the `E`s of
neighbouring vertices do not commute. -/
theorem Sln.genE_mul_genE_ne_of_adjacent (i j : Fin (n - 1))
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (lam a c nu : Fin (n - 1) → ℤ)
    (h₁ : lam + slnRoot n j = a) (h₂ : a + slnRoot n i = nu) (h₃ : lam + slnRoot n i = c)
    (h₄ : c + slnRoot n j = nu) :
    Sln.genE n i a nu h₂ * Sln.genE n j lam a h₁ ≠
      Sln.genE n j c nu h₄ * Sln.genE n i lam c h₃ := by
  have hne : i ≠ j := by
    rintro rfl
    omega
  have ha : (slnDatum n).cartan i j ≠ 0 := by
    rw [(slnDatum_cartan_of_ne n i j hne).trans (if_pos hij)]
    decide
  have w₁ : lam + wtDiv (slnRoot n) [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = nu := by
    rw [← h₂, ← h₁]
    simp [wtDiv]
    abel
  have w₂ : lam + wtDiv (slnRoot n) [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = nu := by
    rw [← h₄, ← h₃]
    simp [wtDiv]
    abel
  intro hEq
  have e₁ := Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam a nu
    [(1, i, 1)] [(1, j, 1)] ((congrArg (a + ·) (wtDiv_E (slnRoot n) i)).trans h₂)
    ((congrArg (lam + ·) (wtDiv_E (slnRoot n) j)).trans h₁) w₁
  have e₂ := Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam c nu
    [(1, j, 1)] [(1, i, 1)] ((congrArg (c + ·) (wtDiv_E (slnRoot n) j)).trans h₄)
    ((congrArg (lam + ·) (wtDiv_E (slnRoot n) i)).trans h₃) w₂
  exact Udot.divWord_EE_ne (slnDatum n) (slnRoot n) (slnCoroot n) (fun _ _ => rfl) hne ha lam nu
    w₁ w₂ (Udot.ofHom_injective (slnDatum n) (slnRoot n) (slnCoroot n) lam nu
      ((e₁.symm.trans hEq).trans e₂))

/-- `sl_3`: `E_1 E_2 1_(0,0) ≠ E_2 E_1 1_(0,0)`, both of left weight `(1, 1)`; the weights in
between are `(0,0) + 2_X = (-1, 2)` and `(0,0) + 1_X = (2, -1)`. -/
theorem Sln.sl3_genE_mul_genE_ne :
    ∃ (h₁ : (![0, 0] : Fin (3 - 1) → ℤ) + slnRoot 3 1 = ![-1, 2])
      (h₂ : (![-1, 2] : Fin (3 - 1) → ℤ) + slnRoot 3 0 = ![1, 1])
      (h₃ : (![0, 0] : Fin (3 - 1) → ℤ) + slnRoot 3 0 = ![2, -1])
      (h₄ : (![2, -1] : Fin (3 - 1) → ℤ) + slnRoot 3 1 = ![1, 1]),
      Sln.genE 3 0 ![-1, 2] ![1, 1] h₂ * Sln.genE 3 1 ![0, 0] ![-1, 2] h₁ ≠
        Sln.genE 3 1 ![2, -1] ![1, 1] h₄ * Sln.genE 3 0 ![0, 0] ![2, -1] h₃ := by
  have h₁ : (![0, 0] : Fin (3 - 1) → ℤ) + slnRoot 3 1 = ![-1, 2] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  have h₂ : (![-1, 2] : Fin (3 - 1) → ℤ) + slnRoot 3 0 = ![1, 1] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  have h₃ : (![0, 0] : Fin (3 - 1) → ℤ) + slnRoot 3 0 = ![2, -1] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  have h₄ : (![2, -1] : Fin (3 - 1) → ℤ) + slnRoot 3 1 = ![1, 1] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  exact ⟨h₁, h₂, h₃, h₄,
    Sln.genE_mul_genE_ne_of_adjacent 3 0 1 (Or.inl rfl) _ _ _ _ h₁ h₂ h₃ h₄⟩

/-- `sl_4`, a middle vertex `1 < i < n - 1`: `E_2 1_(0,0,0)` has left weight `(-1, 2, -1)`. -/
theorem Sln.sl4_exists_idem_mul_genE_middle :
    ∃ h : (![0, 0, 0] : Fin (4 - 1) → ℤ) + slnRoot 4 1 = ![-1, 2, -1],
      Sln.idem 4 ![-1, 2, -1] * Sln.genE 4 1 ![0, 0, 0] ![-1, 2, -1] h =
        Sln.genE 4 1 ![0, 0, 0] ![-1, 2, -1] h := by
  have h : (![0, 0, 0] : Fin (4 - 1) → ℤ) + slnRoot 4 1 = ![-1, 2, -1] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  exact ⟨h, ((Sln.idem_mul_genE 4 1 _ _ _ h).1).trans (if_pos rfl)⟩

/-- `sl_4`: `E_1 E_3 1_(0,0,0) = E_3 E_1 1_(0,0,0)`, both of left weight `(2, -2, 2)`; the weights
in between are `(0,0,0) + 3_X = (0, -1, 2)` and `(0,0,0) + 1_X = (2, -1, 0)`. -/
theorem Sln.sl4_genE_mul_genE_far :
    ∃ (h₁ : (![0, 0, 0] : Fin (4 - 1) → ℤ) + slnRoot 4 2 = ![0, -1, 2])
      (h₂ : (![0, -1, 2] : Fin (4 - 1) → ℤ) + slnRoot 4 0 = ![2, -2, 2])
      (h₃ : (![0, 0, 0] : Fin (4 - 1) → ℤ) + slnRoot 4 0 = ![2, -1, 0])
      (h₄ : (![2, -1, 0] : Fin (4 - 1) → ℤ) + slnRoot 4 2 = ![2, -2, 2]),
      Sln.genE 4 0 ![0, -1, 2] ![2, -2, 2] h₂ * Sln.genE 4 2 ![0, 0, 0] ![0, -1, 2] h₁ =
        Sln.genE 4 2 ![2, -1, 0] ![2, -2, 2] h₄ * Sln.genE 4 0 ![0, 0, 0] ![2, -1, 0] h₃ := by
  have h₁ : (![0, 0, 0] : Fin (4 - 1) → ℤ) + slnRoot 4 2 = ![0, -1, 2] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  have h₂ : (![0, -1, 2] : Fin (4 - 1) → ℤ) + slnRoot 4 0 = ![2, -2, 2] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  have h₃ : (![0, 0, 0] : Fin (4 - 1) → ℤ) + slnRoot 4 0 = ![2, -1, 0] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  have h₄ : (![2, -1, 0] : Fin (4 - 1) → ℤ) + slnRoot 4 2 = ![2, -2, 2] := by
    funext j
    fin_cases j <;> simp [slnRoot, CartanMatrix.A]
  exact ⟨h₁, h₂, h₃, h₄,
    Sln.genE_mul_genE_of_far 4 0 2 (by decide) (by decide) _ _ _ _ h₁ h₂ h₃ h₄⟩

/-- The quantum Serre relation for the `F`s in `U̇(sl_n)`, for neighbours `i`, `j` of the chain:
`F_i F_i F_j 1_lam - (q + q⁻¹) F_i F_j F_i 1_lam + F_j F_i F_i 1_lam = 0`.  The weights in between
are `a = lam - j_X`, `c = lam - i_X`, `b = lam - i_X - j_X`, `d = lam - 2 i_X` and
`nu = lam - 2 i_X - j_X`. -/
theorem Sln.serre_genF_of_adjacent (i j : Fin (n - 1))
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (lam a b c d nu : Fin (n - 1) → ℤ)
    (h₁ : lam - slnRoot n j = a) (h₂ : a - slnRoot n i = b) (h₃ : b - slnRoot n i = nu)
    (h₄ : lam - slnRoot n i = c) (h₅ : c - slnRoot n j = b) (h₆ : c - slnRoot n i = d)
    (h₇ : d - slnRoot n j = nu) :
    Sln.genF n i b nu h₃ * Sln.genF n i a b h₂ * Sln.genF n j lam a h₁ -
        ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
          (Sln.genF n i b nu h₃ * Sln.genF n j c b h₅ * Sln.genF n i lam c h₄) +
      Sln.genF n j d nu h₇ * Sln.genF n i c d h₆ * Sln.genF n i lam c h₄ = 0 := by
  have hne : i ≠ j := by
    rintro rfl
    omega
  have ha : (slnDatum n).cartan i j = -1 := (slnDatum_cartan_of_ne n i j hne).trans (if_pos hij)
  have w₁ : lam + wtDiv (slnRoot n) [((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] =
      nu := by
    rw [← h₃, ← h₂, ← h₁]
    simp [wtDiv]
    abel
  have w₂ : lam + wtDiv (slnRoot n) [((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1), ((-1 : ℤˣ), i, 1)] =
      nu := by
    rw [← h₃, ← h₅, ← h₄]
    simp [wtDiv]
    abel
  have w₃ : lam + wtDiv (slnRoot n) [((-1 : ℤˣ), j, 1), ((-1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] =
      nu := by
    rw [← h₇, ← h₆, ← h₄]
    simp [wtDiv]
    abel
  have p₁ : Sln.genF n i b nu h₃ * Sln.genF n i a b h₂ * Sln.genF n j lam a h₁ =
      Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu
        (UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
          [(-1, i, 1), (-1, i, 1), (-1, j, 1)] lam nu w₁) :=
    (congrArg (· * Sln.genF n j lam a h₁)
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) a b nu
        [(-1, i, 1)] [(-1, i, 1)] _ _ (by rw [← h₃, ← h₂]; simp [wtDiv]; abel))).trans
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam a nu
        [(-1, i, 1), (-1, i, 1)] [(-1, j, 1)] _ _ w₁)
  have p₂ : Sln.genF n i b nu h₃ * Sln.genF n j c b h₅ * Sln.genF n i lam c h₄ =
      Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu
        (UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
          [(-1, i, 1), (-1, j, 1), (-1, i, 1)] lam nu w₂) :=
    (congrArg (· * Sln.genF n i lam c h₄)
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) c b nu
        [(-1, i, 1)] [(-1, j, 1)] _ _ (by rw [← h₃, ← h₅]; simp [wtDiv]; abel))).trans
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam c nu
        [(-1, i, 1), (-1, j, 1)] [(-1, i, 1)] _ _ w₂)
  have p₃ : Sln.genF n j d nu h₇ * Sln.genF n i c d h₆ * Sln.genF n i lam c h₄ =
      Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu
        (UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
          [(-1, j, 1), (-1, i, 1), (-1, i, 1)] lam nu w₃) :=
    (congrArg (· * Sln.genF n i lam c h₄)
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) c d nu
        [(-1, j, 1)] [(-1, i, 1)] _ _ (by rw [← h₇, ← h₆]; simp [wtDiv]; abel))).trans
      (Udot.lof_divWord_mul_lof_divWord (slnDatum n) (slnRoot n) (slnCoroot n) lam c nu
        [(-1, j, 1), (-1, i, 1)] [(-1, i, 1)] _ _ w₃)
  have hq : qInt (indeterminate ^ (slnDatum n).d i) 2 =
      (RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹ := by
    rw [show indeterminate ^ (slnDatum n).d i = indeterminate from pow_one _, qInt_two]
    simp [indeterminate]
  let x₁ : Hom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu :=
    UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
      [(-1, i, 1), (-1, i, 1), (-1, j, 1)] lam nu w₁
  let x₂ : Hom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu :=
    UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
      [(-1, i, 1), (-1, j, 1), (-1, i, 1)] lam nu w₂
  let x₃ : Hom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu :=
    UdotOver.divWord (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ) indeterminate
      [(-1, j, 1), (-1, i, 1), (-1, i, 1)] lam nu w₃
  have key : x₁ - ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) • x₂ + x₃ = 0 :=
    hq ▸ UdotOver.divWord_serre_two (slnDatum n) (slnRoot n) (slnCoroot n) (RatFunc ℚ)
      indeterminate (-1) hne ha lam nu w₁ w₂ w₃
  have e := congrArg (Udot.ofHom (slnDatum n) (slnRoot n) (slnCoroot n) lam nu) key
  rw [map_add, map_sub, map_smul, map_zero] at e
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) p₁
    (congrArg (((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) • ·) p₂)) p₃).trans e

/-- For `n ≥ 2` the algebra `U̇(sl_n)` has no unit, neither on the left nor on the right. -/
theorem Sln.not_exists_unit (hn : 2 ≤ n) :
    (¬ ∃ e : Sln n, ∀ x : Sln n, e * x = x) ∧ ¬ ∃ e : Sln n, ∀ x : Sln n, x * e = x := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  exact ⟨Udot.not_exists_left_unit (slnDatum n) (slnRoot n) (slnCoroot n) (fun _ _ => rfl),
    Udot.not_exists_right_unit (slnDatum n) (slnRoot n) (slnCoroot n) (fun _ _ => rfl)⟩

/-- Over an empty set of vertices every element of the weight space `1_lam U̇ 1_lam` is a
multiple of its unit `1_lam`: the only word is the empty one. -/
theorem hom_eq_smul_one_of_isEmpty {I : Type*} [IsEmpty I] (C : CartanDatum I) {X : Type*}
    [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ) (lam : X) (y : Hom C α h lam lam) :
    ∃ c : RatFunc ℚ, y = c • one C α h lam := by
  have hy : y.1 ∈ Submodule.span (RatFunc ℚ)
      {(UdotOver.one C α h (RatFunc ℚ) indeterminate lam).1} := by
    refine Submodule.span_mono ?_ y.2
    rintro _ ⟨v, -, rfl⟩
    have hv : v = [] := by
      cases v with
      | nil => rfl
      | cons s _ => exact isEmptyElim s.2
    subst hv
    simp [UdotOver.one, UdotOver.word]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨c, Subtype.ext hc.symm⟩

/-- Outside the source, `n ≤ 1`: the chain has no vertices, all weights are equal to `0`, and
every element of `U̇(sl_n)` is a multiple of the idempotent `1_0` by an element of `ℚ(q)`. -/
theorem Sln.eq_smul_idem_of_le_one (hn : n ≤ 1) (x : Sln n) :
    ∃ c : RatFunc ℚ, x = c • Sln.idem n 0 := by
  have : IsEmpty (Fin (n - 1)) := by
    have h0 : n - 1 = 0 := by omega
    rw [h0]
    infer_instance
  revert x
  intro (x : Total (slnDatum n) (slnRoot n) (slnCoroot n))
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, by rw [zero_smul]; rfl⟩
  | of p y =>
    obtain ⟨a, b⟩ := p
    obtain rfl : a = 0 := Subsingleton.elim a 0
    obtain rfl : b = 0 := Subsingleton.elim b 0
    obtain ⟨c, rfl⟩ := hom_eq_smul_one_of_isEmpty (slnDatum n) (slnRoot n) (slnCoroot n) 0 y
    exact ⟨c, map_smul (ofHom (slnDatum n) (slnRoot n) (slnCoroot n) 0 0) c _⟩
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (add_smul c d _).symm⟩

/-- Outside the source, `n ≤ 1`: the idempotent `1_0` is a unit of `U̇(sl_n)`, in contrast with
the case `n ≥ 2`. -/
theorem Sln.idem_zero_mul_of_le_one (hn : n ≤ 1) (x : Sln n) :
    Sln.idem n 0 * x = x ∧ x * Sln.idem n 0 = x := by
  obtain ⟨c, rfl⟩ := Sln.eq_smul_idem_of_le_one n hn x
  have h1 : Sln.idem n 0 * Sln.idem n 0 = Sln.idem n 0 := by
    rw [Sln.idem_mul_idem, if_pos rfl]
  constructor
  · have := Sln.smul_mul_smul n 1 c (Sln.idem n 0) (Sln.idem n 0)
    rw [one_smul, one_mul, h1] at this
    exact this
  · have := Sln.smul_mul_smul n c 1 (Sln.idem n 0) (Sln.idem n 0)
    rw [one_smul, mul_one, h1] at this
    exact this

end Algebra

end Udot

end QuantumGroup
