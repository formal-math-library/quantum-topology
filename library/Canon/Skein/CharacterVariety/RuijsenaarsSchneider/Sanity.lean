import Canon.Skein.CharacterVariety.RuijsenaarsSchneider

noncomputable section

open MvPolynomial Matrix RuijsenaarsSchneider

namespace RuijsenaarsSchneiderSanity

/-- At `t = 1` the commuting pair `(1, 1)` is not almost commuting: the commutator must differ from
`t` by rank exactly one, not at most one.
Catalogue: qt-def-almost-commuting-matrices. -/
theorem one_one_not_mem_almostCommuting (N k : Type*) [Fintype N] [DecidableEq N] [Field k] :
    ((1 : GL N k), (1 : GL N k)) ∉ GeneralLinearGroup.almostCommuting N k 1 := by
  simp [GeneralLinearGroup.almostCommuting]

/-- For `N = 1` (commutator `1`) the pair `(1, 1)` is almost commuting whenever `t ≠ 1`.
Catalogue: qt-def-almost-commuting-matrices. -/
theorem one_one_mem_almostCommuting_fin_one {k : Type*} [Field k] (t : kˣ) (ht : (t : k) ≠ 1) :
    ((1 : GL (Fin 1) k), (1 : GL (Fin 1) k)) ∈ GeneralLinearGroup.almostCommuting (Fin 1) k t := by
  show (((1 * 1 * 1⁻¹ * 1⁻¹ : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) - (t : k) • 1).rank = 1
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 ?_), Fintype.card_fin]
  rw [Matrix.det_fin_one, isUnit_iff_ne_zero]
  simpa [sub_eq_zero] using ht.symm

/-- The unit `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `A = diag(4, 2, 1) ∈ GL₃(ℚ)`. -/
def matA : GL (Fin 3) ℚ :=
  ⟨!![4, 0, 0; 0, 2, 0; 0, 0, 1], !![1/4, 0, 0; 0, 1/2, 0; 0, 0, 1],
    by rw [Matrix.mul_fin_three, Matrix.one_fin_three]; norm_num,
    by rw [Matrix.mul_fin_three, Matrix.one_fin_three]; norm_num⟩

/-- `B ∈ GL₃(ℚ)`, the permutation matrix `(Bv)_i = v_{i+1}` of a `3`-cycle. -/
def matB : GL (Fin 3) ℚ :=
  ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], !![0, 0, 1; 1, 0, 0; 0, 1, 0],
    by rw [Matrix.mul_fin_three, Matrix.one_fin_three]; norm_num,
    by rw [Matrix.mul_fin_three, Matrix.one_fin_three]; norm_num⟩

/-- Test (`N = 3`, `t = 2`): `A B A⁻¹ B⁻¹ = diag(2, 2, 1/4)` differs from `2` by rank one, so
`(A, B)` is almost commuting (whereas `B A B⁻¹ A⁻¹ - 2 = diag(-3/2, -3/2, 2)` has rank three).
Catalogue: qt-def-almost-commuting-matrices. -/
theorem matA_matB_mem_almostCommuting :
    (matA, matB) ∈ GeneralLinearGroup.almostCommuting (Fin 3) ℚ two := by
  have h : ((matA * matB * matA⁻¹ * matB⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) -
      ((two : ℚˣ) : ℚ) • 1 = Matrix.diagonal ![0, 0, -7/4] := by
    simp only [matA, matB, two, Units.val_mul, Units.inv_mk, Units.val_mk0]
    rw [Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.one_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]
  show (((matA * matB * matA⁻¹ * matB⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) -
    ((two : ℚˣ) : ℚ) • 1).rank = 1
  rw [h, Matrix.rank_diagonal, Fintype.card_eq_one_iff]
  refine ⟨⟨2, show (-7/4 : ℚ) ≠ 0 by norm_num⟩, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i <;> first | rfl | exact absurd rfl hi

/-- Simultaneously conjugate almost-commuting pairs have the same orbit in
`AlmostCommutingSpace`.
Catalogue: qt-def-almost-commuting-matrices. -/
theorem almostCommutingSpace_mk_conj {N k : Type*} [Fintype N] [DecidableEq N] [Field k]
    {t : kˣ} (AB : GeneralLinearGroup.almostCommuting N k t) (g : GL N k)
    (h : (g * AB.1.1 * g⁻¹, g * AB.1.2 * g⁻¹) ∈ GeneralLinearGroup.almostCommuting N k t) :
    GeneralLinearGroup.AlmostCommutingSpace.mk N k t AB =
      GeneralLinearGroup.AlmostCommutingSpace.mk N k t ⟨_, h⟩ :=
  (Quotient.sound (Exists.intro (ConjAct.toConjAct g) (Prod.ext (by simp [ConjAct.smul_def])
    (by simp [ConjAct.smul_def])))).symm

/-- For `N = 1` conjugation is trivial, so distinct almost-commuting pairs stay distinct in
`AlmostCommutingSpace` (the orbit set is not the one-point space).
Catalogue: qt-def-almost-commuting-matrices. -/
theorem almostCommutingSpace_mk_injective_fin_one {k : Type*} [Field k] {t : kˣ}
    (AB CD : GeneralLinearGroup.almostCommuting (Fin 1) k t)
    (h : GeneralLinearGroup.AlmostCommutingSpace.mk (Fin 1) k t AB =
      GeneralLinearGroup.AlmostCommutingSpace.mk (Fin 1) k t CD) : AB = CD := by
  have hc : ∀ (g a : GL (Fin 1) k), g * a * g⁻¹ = a := fun g a => by
    have hm : g * a = a * g := Units.ext (Matrix.ext fun i j => by
      fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm])
    rw [hm, mul_inv_cancel_right]
  obtain ⟨g, hg⟩ := Quotient.exact h
  apply Subtype.ext
  rw [← hg]
  exact Prod.ext (hc _ _) (hc _ _)

/-- `positionDiffInv i j` is the inverse of `x_i - x_j` for `i ≠ j`:
`(x_i - x_j) (x_i - x_j)⁻¹ = 1`.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
theorem sub_mul_positionDiffInv {n : ℕ} {k : Type*} [Field k] {i j : Fin n} (h : i ≠ j) :
    (position i - position j) * positionDiffInv (k := k) i j = 1 := by
  rw [positionDiffInv, dif_neg h, position, position, ← map_sub, mul_comm,
    IsLocalization.mk'_spec, map_one]

/-- The momenta are invertible functions on the phase space (multiplicative momenta, `p ∈ kˣ`).
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
theorem isUnit_momentum {n : ℕ} {k : Type*} [Field k] (i : Fin n) :
    IsUnit (momentum (k := k) i) :=
  IsLocalization.map_units (CoordinateRing n k)
    (⟨X (Sum.inr i), Submonoid.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))⟩ : denominators n k)

/-- At `t = 1` (no interaction) `H_r` is the `r`-th elementary symmetric function of the momenta:
free relativistic particles.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
theorem hamiltonian_one {n : ℕ} {k : Type*} [Field k] (r : ℕ) :
    hamiltonian (n := n) (1 : k) r =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ I, momentum i := by
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.prod_eq_one fun i hi => Finset.prod_eq_one fun j hj => ?_, one_mul]
  rw [map_one, one_mul]
  exact sub_mul_positionDiffInv fun hij => Finset.mem_compl.1 hj (hij ▸ hi)

/-- The top Hamiltonian for two particles is `H_2 = p_1 p_2`, without a power of `t`.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
theorem hamiltonian_two_two {k : Type*} [Field k] (t : k) :
    hamiltonian (n := 2) t 2 = momentum 0 * momentum 1 := by
  have hu : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
  rw [hamiltonian, hu, Finset.sum_singleton, Finset.compl_univ]
  simp [Fin.prod_univ_two]

/-- The evaluation `k[x, p]_{reg} → ℚ` at a point `v` of the regular locus. -/
def evalAt {n : ℕ} (v : Fin n ⊕ Fin n → ℚ)
    (hv : denominators n ℚ ≤ (nonZeroDivisors ℚ).comap (MvPolynomial.eval v)) :
    CoordinateRing n ℚ →+* ℚ :=
  IsLocalization.lift (M := denominators n ℚ) (g := MvPolynomial.eval v) fun y =>
    isUnit_iff_ne_zero.2 (mem_nonZeroDivisors_iff_ne_zero.1 (hv y.2))

/-- The point `x = (1, 2)`, `p = (1, 3)`. -/
def pt : Fin 2 ⊕ Fin 2 → ℚ := Sum.elim ![1, 2] ![1, 3]

/-- The point `pt` lies in the regular locus: every inverted function is nonzero there. -/
theorem pt_regular : denominators 2 ℚ ≤ (nonZeroDivisors ℚ).comap (MvPolynomial.eval pt) := by
  refine Submonoid.closure_le.2 ?_
  rintro d ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) <;>
    simp only [SetLike.mem_coe, Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  · fin_cases i <;> simp [pt]
  · fin_cases i <;> simp [pt]
  · fin_cases i <;> fin_cases j <;> simp_all [pt] <;> norm_num

/-- Test (`n = 2`, `t = 3`, `x = (1, 2)`, `p = (1, 3)`):
`H_1 = (3·1 - 2)/(1 - 2) · 1 + (3·2 - 1)/(2 - 1) · 3 = 14`.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
theorem evalAt_hamiltonian_one_pt : evalAt pt pt_regular (hamiltonian 3 1) = 14 := by
  have hx (i : Fin 2) : evalAt pt pt_regular (position i) = pt (Sum.inl i) := by
    rw [evalAt, position, IsLocalization.lift_eq, MvPolynomial.eval_X]
  have hp (i : Fin 2) : evalAt pt pt_regular (momentum i) = pt (Sum.inr i) := by
    rw [evalAt, momentum, IsLocalization.lift_eq, MvPolynomial.eval_X]
  have hd (i j : Fin 2) (h : i ≠ j) : evalAt pt pt_regular (positionDiffInv i j) =
      (pt (Sum.inl i) - pt (Sum.inl j))⁻¹ := by
    have := congrArg (evalAt pt pt_regular) (sub_mul_positionDiffInv (k := ℚ) h)
    rw [map_mul, map_sub, hx, hx, map_one] at this
    exact eq_inv_of_mul_eq_one_right this
  have h1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have c0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have c1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  rw [hamiltonian, h1, Finset.sum_pair (by decide), c0, c1]
  simp only [Finset.prod_singleton, map_add, map_mul, map_sub, hx, hp,
    hd 0 1 (by decide), hd 1 0 (by decide)]
  have h3 : evalAt pt pt_regular (algebraMap ℚ (CoordinateRing 2 ℚ) 3) = 3 := by
    rw [map_ofNat, map_ofNat]
  rw [h3]
  norm_num [pt]

/-- Test for the system's Hamiltonians (`n = 2`, `t = 3`, `x = (1, 2)`, `p = (1, 3)`): `H_1 = 14`
(the coupling `t` of the system enters; at `t = 1` the value would be `4`).
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
theorem evalAt_hamiltonians_one_pt (S : TrigonometricRuijsenaarsSchneider 2 ℚ 3) :
    evalAt pt pt_regular (S.hamiltonians 1) = 14 :=
  evalAt_hamiltonian_one_pt

/-- The log-canonical bracket is a derivation with `{x_i, p_i} = x_i p_i`, so
`{x_i, p_i²} = 2 x_i p_i²` (the canonical `{x_i, p_i} = 1` would give `2 p_i`).
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
theorem bracket_position_momentum_sq {n : ℕ} {k : Type*} [Field k] {t : k}
    (S : TrigonometricRuijsenaarsSchneider n k t) (i : Fin n) :
    S.poisson.bracket (position i) (momentum i * momentum i) =
      2 * position i * momentum i * momentum i := by
  rw [S.poisson.leibniz, S.bracket_position_momentum, if_pos rfl]
  ring

/-- Antisymmetry on coordinates: `{p_i, x_i} = -x_i p_i`.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
theorem bracket_momentum_position {n : ℕ} {k : Type*} [Field k] {t : k}
    (S : TrigonometricRuijsenaarsSchneider n k t) (i : Fin n) :
    S.poisson.bracket (momentum i) (position i) = -(position i * momentum i) := by
  have h := S.poisson.bracket_self (position i + momentum i)
  simp only [map_add, LinearMap.add_apply, S.poisson.bracket_self, S.bracket_position_momentum,
    ↓reduceIte, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

namespace LogCanonical

variable {n : ℕ} {k : Type*} [Field k]

local notation "𝓟" => MvPolynomial (Fin n ⊕ Fin n) k
local notation "𝓛" => CoordinateRing n k

/-- The coordinate `y_s` of the phase space (`y (inl i) = x_i`, `y (inr i) = p_i`). -/
def coord (s : Fin n ⊕ Fin n) : 𝓛 := algebraMap 𝓟 𝓛 (X s)

/-- The dual-number lift `p ↦ (p, d p)` of a derivation `d : k[x, p] → L`. -/
def dualHom (d : Derivation k 𝓟 𝓛) : 𝓟 →+* TrivSqZeroExt 𝓛 𝓛 where
  toFun p := TrivSqZeroExt.inl (algebraMap 𝓟 𝓛 p) + TrivSqZeroExt.inr (d p)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' a b := TrivSqZeroExt.ext (by simp) (by
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      Derivation.leibniz, Algebra.smul_def, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul, add_zero, zero_add]
    ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp)

/-- The dual-number lift of a derivation, extended to the localisation. -/
def dualLift (d : Derivation k 𝓟 𝓛) : 𝓛 →+* TrivSqZeroExt 𝓛 𝓛 :=
  IsLocalization.lift (M := denominators n k) (S := 𝓛) (P := TrivSqZeroExt 𝓛 𝓛)
    (g := dualHom d) fun s => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by
      simpa [dualHom] using IsLocalization.map_units (M := denominators n k) 𝓛 s)

lemma dualLift_algebraMap (d : Derivation k 𝓟 𝓛) (p : 𝓟) :
    dualLift d (algebraMap 𝓟 𝓛 p) =
      TrivSqZeroExt.inl (algebraMap 𝓟 𝓛 p) + TrivSqZeroExt.inr (d p) :=
  IsLocalization.lift_eq (M := denominators n k) (S := 𝓛) (P := TrivSqZeroExt 𝓛 𝓛) _ p

lemma fst_dualLift (d : Derivation k 𝓟 𝓛) (x : 𝓛) : (dualLift d x).fst = x := by
  have h : (TrivSqZeroExt.fstHom 𝓛 𝓛 𝓛).toRingHom.comp (dualLift d) = RingHom.id 𝓛 :=
    IsLocalization.ringHom_ext (denominators n k) (RingHom.ext fun p => by
      simp [dualLift_algebraMap])
  exact congrArg (fun f : 𝓛 →+* 𝓛 => f x) h

/-- The extension of a derivation `k[x, p] → L` to a derivation of the localisation `L`. -/
def extend (d : Derivation k 𝓟 𝓛) : Derivation k 𝓛 𝓛 where
  toFun x := (dualLift d x).snd
  map_add' x y := by simp
  map_smul' c x := by
    have h0 : (dualLift d (algebraMap k 𝓛 c)).snd = 0 := by
      rw [IsScalarTower.algebraMap_apply k 𝓟 𝓛, dualLift_algebraMap]
      simp
    rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, h0, fst_dualLift,
      RingHom.id_apply, Algebra.smul_def]
    simp [smul_eq_mul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, fst_dualLift,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring

lemma extend_algebraMap (d : Derivation k 𝓟 𝓛) (p : 𝓟) :
    extend d (algebraMap 𝓟 𝓛 p) = d p := by
  show (dualLift d _).snd = _
  simp [dualLift_algebraMap]

/-- A `k`-linear Leibniz map on `L` vanishing on the coordinates is zero. -/
lemma eq_zero_of_coord (F : 𝓛 →ₗ[k] 𝓛) (hF : ∀ a b, F (a * b) = F a * b + a * F b)
    (h : ∀ s, F (coord s) = 0) (x : 𝓛) : F x = 0 := by
  have h1 : F 1 = 0 := by
    have := hF 1 1
    simp only [mul_one, one_mul] at this
    linear_combination -this
  have hp (p : 𝓟) : F (algebraMap 𝓟 𝓛 p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap 𝓟 𝓛 (C c) = c • 1 := by
        rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply k 𝓟 𝓛,
          MvPolynomial.algebraMap_eq]
      rw [hc, map_smul, h1, smul_zero]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p s hp => rw [map_mul, hF, hp, ← coord, h, zero_mul, mul_zero, add_zero]
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (denominators n k) x
  have hs := IsLocalization.mk'_spec 𝓛 p s
  have := congrArg F hs
  rw [hF, hp, hp, mul_zero, add_zero] at this
  exact (IsLocalization.map_units 𝓛 s).mul_left_eq_zero.1 this

/-- The Euler derivation `y_s ∂_{y_s}` of `L`. -/
def euler (s : Fin n ⊕ Fin n) : Derivation k 𝓛 𝓛 :=
  extend (MvPolynomial.mkDerivation k (Pi.single s (coord s)))

lemma euler_coord (s t : Fin n ⊕ Fin n) :
    euler (k := k) s (coord t) = if t = s then coord t else 0 := by
  rw [euler, show coord t = algebraMap 𝓟 𝓛 (X t) from rfl, extend_algebraMap,
    MvPolynomial.mkDerivation_X, Pi.single_apply]
  split_ifs with h <;> simp [h, coord]

/-- The log-canonical bracket
`{f, g} = Σ_i (x_i ∂_{x_i} f · p_i ∂_{p_i} g - p_i ∂_{p_i} f · x_i ∂_{x_i} g)`. -/
def bracket : 𝓛 →ₗ[k] 𝓛 →ₗ[k] 𝓛 :=
  LinearMap.mk₂ k (fun f g => ∑ i, (euler (.inl i) f * euler (.inr i) g -
      euler (.inr i) f * euler (.inl i) g))
    (fun f f' g => by
      simp only [map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c f g => by
      simp only [Derivation.map_smul, Finset.smul_sum, smul_sub, smul_mul_assoc])
    (fun f g g' => by
      simp only [map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c f g => by
      simp only [Derivation.map_smul, Finset.smul_sum, smul_sub, mul_smul_comm])

lemma bracket_apply (f g : 𝓛) : bracket f g = ∑ i, (euler (.inl i) f * euler (.inr i) g -
    euler (.inr i) f * euler (.inl i) g) := rfl

lemma bracket_self (f : 𝓛) : bracket f f = 0 := by
  rw [bracket_apply]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma bracket_leibniz (a b c : 𝓛) : bracket a (b * c) = bracket a b * c + b * bracket a c := by
  simp only [bracket_apply, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma bracket_antisymm (a b : 𝓛) : bracket a b = -bracket b a := by
  have h := bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

lemma bracket_one (a : 𝓛) : bracket a 1 = 0 := by
  have h := bracket_leibniz a 1 1
  simp only [mul_one, one_mul, left_eq_add] at h
  exact h

/-- The structure constants `{y_s, y_t} = c s t · y_s y_t`: `{x_i, p_j} = δ_ij x_i p_j`. -/
def const : Fin n ⊕ Fin n → Fin n ⊕ Fin n → 𝓛
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => if i = j then -1 else 0
  | _, _ => 0

lemma const_antisymm (s t : Fin n ⊕ Fin n) : const (k := k) s t = -const t s := by
  rcases s with i | i <;> rcases t with j | j <;> simp only [const, neg_zero] <;>
    split_ifs <;> simp_all

lemma bracket_const (a : 𝓛) (s t : Fin n ⊕ Fin n) : bracket a (const s t) = 0 := by
  rcases s with i | i <;> rcases t with j | j <;> simp only [const] <;> (try split_ifs) <;>
    simp [bracket_one]

lemma bracket_coord (s t : Fin n ⊕ Fin n) :
    bracket (coord s) (coord t) = const (k := k) s t * (coord s * coord t) := by
  rw [bracket_apply]
  simp only [euler_coord, ite_mul, mul_ite, zero_mul, mul_zero]
  rcases s with i | i <;> rcases t with j | j <;>
    simp [const, Finset.sum_ite_eq, eq_comm] <;> (try split_ifs) <;> (try simp_all) <;> ring

/-- The Jacobiator of the bracket, `c ↦ {a, {b, c}} - {{a, b}, c} - {b, {a, c}}`. -/
def jac (a b : 𝓛) : 𝓛 →ₗ[k] 𝓛 :=
  bracket a ∘ₗ bracket b - bracket (bracket a b) - bracket b ∘ₗ bracket a

lemma jac_apply (a b c : 𝓛) :
    jac a b c = bracket a (bracket b c) - bracket (bracket a b) c - bracket b (bracket a c) :=
  rfl

lemma jac_leibniz (a b c d : 𝓛) : jac a b (c * d) = jac a b c * d + c * jac a b d := by
  simp only [jac_apply, bracket_leibniz, map_add]
  ring

lemma jac_swap12 (a b c : 𝓛) : jac a b c = -jac b a c := by
  have h : bracket (bracket b a) c = -bracket (bracket a b) c := by
    rw [bracket_antisymm b a]; simp
  simp only [jac_apply, h]
  abel

lemma jac_swap23 (a b c : 𝓛) : jac a b c = -jac a c b := by
  have h1 : bracket a (bracket c b) = -bracket a (bracket b c) := by
    rw [bracket_antisymm c b, map_neg]
  have h2 : bracket (bracket a c) b = -bracket b (bracket a c) := bracket_antisymm _ _
  have h3 : bracket c (bracket a b) = -bracket (bracket a b) c := bracket_antisymm _ _
  simp only [jac_apply, h1, h2, h3]
  abel

lemma jac_cycle (a b c : 𝓛) : jac a b c = jac b c a := by
  rw [jac_swap12, jac_swap23, neg_neg]

lemma bracket_coord_mul (s t u : Fin n ⊕ Fin n) :
    bracket (coord s) (coord t * coord u) =
      (const (k := k) s t + const s u) * (coord s * coord t * coord u) := by
  rw [bracket_leibniz, bracket_coord, bracket_coord]
  ring

lemma jac_coord (s t u : Fin n ⊕ Fin n) : jac (k := k) (coord s) (coord t) (coord u) = 0 := by
  rw [jac_apply, bracket_coord, bracket_coord, bracket_coord, bracket_leibniz, bracket_const,
    bracket_coord_mul, bracket_antisymm (const s t * _), bracket_leibniz, bracket_const,
    bracket_coord_mul, bracket_leibniz, bracket_const, bracket_coord_mul,
    const_antisymm t s, const_antisymm u s, const_antisymm u t]
  ring

lemma jac_eq_zero (a b c : 𝓛) : jac a b c = 0 := by
  have h1 (s t : Fin n ⊕ Fin n) (c : 𝓛) : jac (coord s) (coord t) c = 0 :=
    eq_zero_of_coord _ (jac_leibniz _ _) (jac_coord s t) c
  have h2 (s : Fin n ⊕ Fin n) (b c : 𝓛) : jac (coord s) b c = 0 := by
    rw [jac_swap23]
    exact neg_eq_zero.2 (eq_zero_of_coord _ (jac_leibniz _ _) (fun t => by
      rw [jac_swap23, h1, neg_zero]) b)
  rw [jac_cycle]
  exact eq_zero_of_coord _ (jac_leibniz _ _) (fun s => by rw [← jac_cycle]; exact h2 s b c) a

/-- The log-canonical Poisson algebra on the coordinate ring of `T^*(kˣ)ⁿ_reg`. -/
def logCanonical : PoissonAlgebra k 𝓛 where
  bracket := bracket
  bracket_self := bracket_self
  jacobi a b c := by
    have := jac_eq_zero a b c
    rw [jac_apply, sub_sub, sub_eq_zero] at this
    exact this
  leibniz := bracket_leibniz

/-- The trigonometric Ruijsenaars–Schneider system with `n` particles over a field `k` at any
coupling `t`: the phase space `T^*(kˣ)ⁿ_reg` with its log-canonical Poisson bracket
`{x_i, p_j} = δ_ij x_i p_j`, `{x_i, x_j} = {p_i, p_j} = 0`. -/
def system (n : ℕ) (k : Type*) [Field k] (t : k) : TrigonometricRuijsenaarsSchneider n k t where
  poisson := logCanonical
  bracket_position_momentum i j := by
    show bracket (coord (.inl i)) (coord (.inr j)) = _
    rw [bracket_coord]
    simp only [const]
    split_ifs <;> simp [coord, position, momentum]
  bracket_position_position i j := by
    show bracket (coord (.inl i)) (coord (.inl j)) = _
    rw [bracket_coord]
    simp [const]
  bracket_momentum_momentum i j := by
    show bracket (coord (.inr i)) (coord (.inr j)) = _
    rw [bracket_coord]
    simp [const]

end LogCanonical

/-- The two-particle rational trigonometric Ruijsenaars–Schneider system at coupling `t = 3`: the
phase space `T^*(ℚˣ)²_reg` with the log-canonical bracket `{x_i, p_j} = δ_ij x_i p_j`,
`{x_i, x_j} = {p_i, p_j} = 0` (Ben-Zvi–Brochier–Jordan, §1.5, p. 9; the construction is
`LogCanonical.system`, for every `n`, field `k` and coupling `t`).
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
def rsTwo : TrigonometricRuijsenaarsSchneider 2 ℚ 3 :=
  LogCanonical.system 2 ℚ 3

end RuijsenaarsSchneiderSanity
