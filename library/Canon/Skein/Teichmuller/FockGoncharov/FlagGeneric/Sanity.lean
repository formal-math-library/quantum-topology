import Canon.Skein.Teichmuller.FockGoncharov.FlagGeneric

open MulAction Matrix Matrix.SpecialLinearGroup DoubleCoset

namespace FlagGenericSanity

variable {K : Type*} [Field K]

/-- The Weyl element `!![0, -1; 1, 0]`. -/
def W (K : Type*) [Field K] : SpecialLinearGroup (Fin 2) K :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩

/-- The lower unipotent `y(t) = !![1, 0; t, 1]`. -/
def Y (t : K) : SpecialLinearGroup (Fin 2) K := ⟨!![1, 0; t, 1], by simp [det_fin_two_of]⟩

/-- The upper unipotent `x(t) = !![1, t; 0, 1]`. -/
def X (t : K) : SpecialLinearGroup (Fin 2) K := ⟨!![1, t; 0, 1], by simp [det_fin_two_of]⟩

theorem mk_eq_mk_iff {G X C : Type*} [Group G] [MulAction G X] (x y : C → X) :
    configurationSpace.mk (G := G) x = configurationSpace.mk y ↔ ∃ g : G, g • y = x :=
  Quotient.eq

theorem weyl_eq_mat : ((((longestWord 1).map simpleReflectionLift).prod :
    SpecialLinearGroup (Fin (1 + 1)) K) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := by
  have hw : longestWord 1 = [0] := by decide
  simp only [hw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  show Matrix.transvection (1 : Fin 2) 0 (1 : K) * Matrix.transvection 0 1 (-1) *
    Matrix.transvection 1 0 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, Matrix.transvection, single_apply, one_apply]

theorem weyl_eq : (((longestWord 1).map simpleReflectionLift).prod :
    SpecialLinearGroup (Fin (1 + 1)) K) = W K :=
  Subtype.ext weyl_eq_mat

theorem minus_eq : flagMinus 1 K = QuotientGroup.mk (W K) := by
  unfold flagMinus
  congr 1
  ext i j
  rw [weyl_eq_mat]
  rfl

/-- `gB⁺ = hB⁺` iff the first columns of `g` and `h` are proportional. -/
theorem flag_eq_iff (a b : SpecialLinearGroup (Fin 2) K) :
    (QuotientGroup.mk a : FlagVariety 1 K) = QuotientGroup.mk b ↔
      (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 = a 1 0 * b 0 0 := by
  rw [QuotientGroup.eq]
  have e : ((a⁻¹ * b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      a 0 0 * b 1 0 - a 1 0 * b 0 0 := by
    rw [coe_mul, coe_inv, adjugate_fin_two]
    simp [mul_apply, Fin.sum_univ_two]
    ring
  change ((a⁻¹ * b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).BlockTriangular id
    ↔ _
  constructor
  · intro h
    have := h (show id (0 : Fin 2) < id 1 by decide)
    rw [e] at this
    linear_combination this
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact e.trans (by linear_combination h)
    · exact absurd hij (by decide)

theorem mem_upperBorel_two (g : SpecialLinearGroup (Fin 2) K) :
    g ∈ (upperBorel : Subgroup (SpecialLinearGroup (Fin 2) K)) ↔
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
  change (g : Matrix (Fin 2) (Fin 2) K).BlockTriangular id ↔ _
  constructor
  · intro h
    exact h (show id (0 : Fin 2) < id 1 by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact h
    · exact absurd hij (by decide)

theorem mem_lowerBorel_two (g : SpecialLinearGroup (Fin 2) K) :
    g ∈ (lowerBorel : Subgroup (SpecialLinearGroup (Fin 2) K)) ↔
      (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
  change (g : Matrix (Fin 2) (Fin 2) K).BlockTriangular OrderDual.toDual ↔ _
  constructor
  · intro h
    exact h (show OrderDual.toDual (1 : Fin 2) < OrderDual.toDual 0 by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact h
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

theorem lowerUnipotent_entries {u : SpecialLinearGroup (Fin 2) K}
    (hu : u ∈ (unitriangularSubgroup OrderDual.toDual OrderDual.toDual.injective :
      Subgroup (SpecialLinearGroup (Fin 2) K))) :
    (u : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 ∧ (u : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hu
  have hb : ((x : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).BlockTriangular
      OrderDual.toDual := x.2
  exact ⟨congrFun (MonoidHom.mem_ker.1 hx) 0,
    hb (show OrderDual.toDual (1 : Fin 2) < OrderDual.toDual 0 by decide)⟩

theorem upperUnipotent_entries {u : SpecialLinearGroup (Fin 2) K}
    (hu : u ∈ (unitriangularSubgroup id Function.injective_id :
      Subgroup (SpecialLinearGroup (Fin 2) K))) :
    (u : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 ∧ (u : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hu
  have hb : ((x : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).BlockTriangular id :=
    x.2
  exact ⟨congrFun (MonoidHom.mem_ker.1 hx) 1, hb (show id (0 : Fin 2) < id 1 by decide)⟩

theorem Y_mem_lowerBorel (t : K) : Y t ∈ (lowerBorel : Subgroup (SpecialLinearGroup (Fin 2) K)) :=
  (mem_lowerBorel_two _).2 (by simp [Y])

theorem X_mem_upperBorel (t : K) : X t ∈ (upperBorel : Subgroup (SpecialLinearGroup (Fin 2) K)) :=
  (mem_upperBorel_two _).2 (by simp [X])

theorem Y_mem (t : K) : Y t ∈ (unitriangularSubgroup OrderDual.toDual OrderDual.toDual.injective :
    Subgroup (SpecialLinearGroup (Fin 2) K)) := by
  refine Subgroup.mem_map.2
    ⟨⟨Y t, Y_mem_lowerBorel t⟩, MonoidHom.mem_ker.2 (funext fun i => ?_), rfl⟩
  fin_cases i <;> rfl

theorem X_mem (t : K) : X t ∈ (unitriangularSubgroup id Function.injective_id :
    Subgroup (SpecialLinearGroup (Fin 2) K)) := by
  refine Subgroup.mem_map.2
    ⟨⟨X t, X_mem_upperBorel t⟩, MonoidHom.mem_ker.2 (funext fun i => ?_), rfl⟩
  fin_cases i <;> rfl

/-- `aB⁺` and `bB⁺` are opposite when the first columns of `a` and `b` are independent. -/
theorem isOpposite_mk_of_det (a b : SpecialLinearGroup (Fin 2) K)
    (h : (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 - a 1 0 * b 0 0 ≠ 0) :
    FlagVariety.IsOpposite (QuotientGroup.mk a : FlagVariety 1 K) (QuotientGroup.mk b) := by
  set d := (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 - a 1 0 * b 0 0 with hd
  let g : SpecialLinearGroup (Fin 2) K := ⟨!![a 0 0, b 0 0 / d; a 1 0, b 1 0 / d], by
    rw [det_fin_two_of]; field_simp; ring⟩
  refine ⟨g, ?_, ?_⟩
  · rw [flagPlus, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, flag_eq_iff]
    simp [g]
    ring
  · rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff, coe_mul]
    simp [g, W, mul_apply, Fin.sum_univ_two]
    field_simp

theorem not_isOpposite_self (x : FlagVariety 1 K) : ¬ FlagVariety.IsOpposite x x := by
  rintro ⟨g, h1, h2⟩
  have h : flagPlus 1 K = flagMinus 1 K := smul_left_cancel g (h1.trans h2.symm)
  rw [minus_eq, flagPlus, flag_eq_iff] at h
  simp [W] at h

/-- In `SL_2`, `(aB⁺, bB⁺)` is in generic position iff the first columns of `a`, `b` are
independent (distinct lines of `K²`).
Catalogue: qt-def-generic-position. -/
theorem isOpposite_mk_iff (a b : SpecialLinearGroup (Fin 2) K) :
    FlagVariety.IsOpposite (QuotientGroup.mk a : FlagVariety 1 K) (QuotientGroup.mk b) ↔
      (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 - a 1 0 * b 0 0 ≠ 0 := by
  refine ⟨?_, isOpposite_mk_of_det a b⟩
  rintro ⟨g, h1, h2⟩ hd
  rw [flagPlus, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, flag_eq_iff] at h1
  rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff, coe_mul] at h2
  have h2' : (g : Matrix (Fin 2) (Fin 2) K) 0 1 * b 1 0 = g 1 1 * b 0 0 := by
    simpa [W, mul_apply, Fin.sum_univ_two] using h2
  have dg : (g : Matrix (Fin 2) (Fin 2) K) 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.2
  have da : (a : Matrix (Fin 2) (Fin 2) K) 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
    rw [← det_fin_two]; exact a.2
  have db : (b : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 1 - b 0 1 * b 1 0 = 1 := by
    rw [← det_fin_two]; exact b.2
  have hX0 : b 0 0 * (a 0 0 * g 1 1 - a 1 0 * g 0 1) = 0 := by
    linear_combination (-(a 0 0)) * h2' + g 0 1 * hd
  have hX1 : b 1 0 * (a 0 0 * g 1 1 - a 1 0 * g 0 1) = 0 := by
    linear_combination (-(a 1 0)) * h2' + g 1 1 * hd
  have hX : (a : Matrix (Fin 2) (Fin 2) K) 0 0 * g 1 1 - a 1 0 * g 0 1 = 0 := by
    linear_combination (b 1 1) * hX0 - (b 0 1) * hX1 - (a 0 0 * g 1 1 - a 1 0 * g 0 1) * db
  have ha0 : (a : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := by
    linear_combination g 0 0 * hX - a 0 0 * dg + g 0 1 * h1
  have ha1 : (a : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    linear_combination g 1 0 * hX - a 1 0 * dg + g 1 1 * h1
  exact one_ne_zero (by linear_combination -da + a 1 1 * ha0 - a 0 1 * ha1 : (1 : K) = 0)

/-- `G` is transitive on flags, so there is exactly one configuration of one flag (for every
`SL_{n+1}`): `Conf_1(B)` is a point, not `B`.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem flagConfiguration_fin_one_subsingleton (n : ℕ) :
    Subsingleton (FlagConfiguration n K (Fin 1)) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun x y => by
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (x 0)
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (y 0)
    refine (mk_eq_mk_iff x y).2 ⟨p * q⁻¹, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0, Pi.smul_apply, ← hp, ← hq, MulAction.Quotient.smul_mk, smul_eq_mul,
      inv_mul_cancel_right]⟩

/-- `[(B⁺, B⁺)] ≠ [(B⁺, B⁻)]` in `Conf_2(B)` of `SL_2`: configurations remember relative position.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem flagConfiguration_fin_two_nontrivial : Nontrivial (FlagConfiguration 1 K (Fin 2)) := by
  refine ⟨⟨configurationSpace.mk ![flagPlus 1 K, flagPlus 1 K],
    configurationSpace.mk ![flagPlus 1 K, flagMinus 1 K], fun h => ?_⟩⟩
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 h
  exact not_isOpposite_self (flagPlus 1 K) ⟨g, congrFun hg 0, congrFun hg 1⟩

/-- Every `P_α` contains `B⁺`, i.e. is parabolic (for every `SL_{n+1}` and every simple root).
Catalogue: qt-def-parabolic-subgroup. -/
theorem maximalParabolic_isParabolic (n : ℕ) (i : Fin n) :
    IsParabolic (maximalParabolic n K i) := by
  intro g hg
  change (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id at hg
  change (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular _
  intro r c hrc
  obtain ⟨hc, hr⟩ := Bool.lt_iff.1 hrc
  exact hg (lt_of_le_of_lt (not_lt.1 (of_decide_eq_false hc)) (of_decide_eq_true hr))

/-- The opposite Borel `B⁻` of `SL_2` is not parabolic: parabolic means containing `B⁺` itself,
not merely some Borel subgroup.
Catalogue: qt-def-parabolic-subgroup. -/
theorem lowerBorel_not_isParabolic :
    ¬ IsParabolic (lowerBorel : Subgroup (SpecialLinearGroup (Fin 2) K)) := by
  intro h
  have := (mem_lowerBorel_two _).1 (h (X_mem_upperBorel (1 : K)))
  simp [X] at this

/-- In `SL_2` the only proper maximal parabolic is `B⁺` itself: `P_{α₀} = B⁺`.
Catalogue: qt-def-parabolic-subgroup. -/
theorem maximalParabolic_sl2 : maximalParabolic 1 K 0 = upperBorel := by
  ext g
  change (g : Matrix (Fin 2) (Fin 2) K).BlockTriangular _ ↔
    (g : Matrix (Fin 2) (Fin 2) K).BlockTriangular id
  constructor
  · intro h r c hrc
    apply h
    fin_cases r <;> fin_cases c <;> first | exact absurd hrc (by decide) | decide
  · intro h r c hrc
    apply h
    fin_cases r <;> fin_cases c <;> first | exact absurd hrc (by decide) | decide

/-- In `SL_3`, `P_{α₀}` is the stabiliser of the line `⟨e₀⟩`: it contains `1 + E₂₁` but not
`1 + E₁₀` (so it is proper, and it is not the stabiliser of the plane `⟨e₀, e₁⟩`).
Catalogue: qt-def-parabolic-subgroup. -/
theorem maximalParabolic_sl3 :
    SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 1 by decide) (1 : K) ∈
        maximalParabolic 2 K 0 ∧
      SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 0 by decide) (1 : K) ∉
        maximalParabolic 2 K 0 := by
  constructor
  · change (SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 1 by decide) (1 : K) :
      Matrix (Fin 3) (Fin 3) K).BlockTriangular _
    intro r c hrc
    fin_cases r <;> fin_cases c <;> first
      | exact absurd hrc (by decide)
      | simp [transvection_coe, one_apply]
  · intro h
    have h' : (SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 0 by decide) (1 : K) :
        Matrix (Fin 3) (Fin 3) K).BlockTriangular
          (fun j : Fin 3 => decide ((0 : Fin 2).castSucc < j)) := h
    have := h' (show decide ((0 : Fin 2).castSucc < (0 : Fin 3)) <
      decide ((0 : Fin 2).castSucc < (1 : Fin 3)) by decide)
    simp [transvection_coe, one_apply] at this

/-- `B⁺ ∈ B₋` and `B⁻ ∈ B₊` (for every `SL_{n+1}`): `α₋(1) = B⁺`, `α₊(1) = B⁻`.
Catalogue: qt-def-schubert-cell. -/
theorem base_mem_openCells (n : ℕ) :
    flagPlus n K ∈ FlagVariety.openCellMinus n K ∧ flagMinus n K ∈ FlagVariety.openCellPlus n K :=
  ⟨⟨1, Subgroup.one_mem _, one_smul _ _⟩, ⟨1, Subgroup.one_mem _, one_smul _ _⟩⟩

/-- In `SL_2`, `y(t)B⁺ ∈ B₋` and `x(t)B⁻ ∈ B₊` for every `t` (the cells are `U⁻`- resp.
`U⁺`-orbits, not the lower/upper orbits swapped).
Catalogue: qt-def-schubert-cell. -/
theorem unipotent_smul_mem_openCells (t : K) :
    Y t • flagPlus 1 K ∈ FlagVariety.openCellMinus 1 K ∧
      X t • flagMinus 1 K ∈ FlagVariety.openCellPlus 1 K :=
  ⟨⟨Y t, Y_mem t, rfl⟩, ⟨X t, X_mem t, rfl⟩⟩

/-- In `SL_2`, every flag of `B₋` is in generic position with `B⁻`, and `B⁺` is in generic position
with every flag of `B₊`.
Catalogue: qt-def-schubert-cell. -/
theorem openCells_isOpposite (x : FlagVariety 1 K) :
    (x ∈ FlagVariety.openCellMinus 1 K → FlagVariety.IsOpposite x (flagMinus 1 K)) ∧
      (x ∈ FlagVariety.openCellPlus 1 K → FlagVariety.IsOpposite (flagPlus 1 K) x) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h00, -⟩ := lowerUnipotent_entries hu
    show FlagVariety.IsOpposite (u • flagPlus 1 K) (flagMinus 1 K)
    rw [flagPlus, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, minus_eq]
    exact isOpposite_mk_of_det _ _ (by simp [W, h00])
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h11, h10⟩ := upperUnipotent_entries hu
    show FlagVariety.IsOpposite (flagPlus 1 K) (u • flagMinus 1 K)
    rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, flagPlus]
    exact isOpposite_mk_of_det _ _ (by
      rw [coe_mul]; simp [W, mul_apply, Fin.sum_univ_two, h11, h10])

/-- In `SL_2`, `B⁻ ∉ B₋` and `B⁺ ∉ B₊`: the open cells are proper.
Catalogue: qt-def-schubert-cell. -/
theorem openCells_proper :
    flagMinus 1 K ∉ FlagVariety.openCellMinus 1 K ∧ flagPlus 1 K ∉ FlagVariety.openCellPlus 1 K :=
  ⟨fun h => not_isOpposite_self _ ((openCells_isOpposite _).1 h),
    fun h => not_isOpposite_self _ ((openCells_isOpposite _).2 h)⟩

/-- In `SL_2`, `y(1) = x(1) w̄₀ x(1) ∈ U_*^-` and `x(-1) = y(-1) w̄₀ y(-1) ∈ U_*^+`.
Catalogue: qt-def-the-subvarieties-b-u-u. -/
theorem unipotentStar_sl2 : Y 1 ∈ lowerUnipotentStar 1 K ∧ X (-1) ∈ upperUnipotentStar 1 K := by
  refine ⟨⟨Y_mem 1, mem_doubleCoset.2 ⟨X 1, X_mem_upperBorel 1, X 1, X_mem_upperBorel 1, ?_⟩⟩,
    ⟨X_mem (-1), mem_doubleCoset.2
      ⟨Y (-1), Y_mem_lowerBorel (-1), Y (-1), Y_mem_lowerBorel (-1), ?_⟩⟩⟩
  · rw [weyl_eq]
    apply Subtype.ext
    show (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) =
      !![1, 1; 0, 1] * !![0, -1; 1, 0] * !![1, 1; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  · rw [weyl_eq]
    apply Subtype.ext
    show (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) K) =
      !![1, 0; -1, 1] * !![0, -1; 1, 0] * !![1, 0; -1, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

/-- In `SL_2`, `1 ∉ U_*^-`: the double coset condition `B⁺w₀B⁺` is not vacuous.
Catalogue: qt-def-the-subvarieties-b-u-u. -/
theorem one_not_mem_lowerUnipotentStar :
    (1 : SpecialLinearGroup (Fin 2) K) ∉ lowerUnipotentStar 1 K := by
  rintro ⟨-, h⟩
  obtain ⟨b, hb, b', hb', e⟩ := mem_doubleCoset.1 h
  rw [weyl_eq] at e
  have hW : W K ∈ (upperBorel : Subgroup (SpecialLinearGroup (Fin 2) K)) := by
    have : W K = b⁻¹ * b'⁻¹ :=
      calc W K = b⁻¹ * (b * W K * b') * b'⁻¹ := by simp [mul_assoc]
        _ = b⁻¹ * b'⁻¹ := by rw [← e, mul_one]
    rw [this]
    exact mul_mem (inv_mem (SetLike.mem_coe.1 hb)) (inv_mem (SetLike.mem_coe.1 hb'))
  have := (mem_upperBorel_two _).1 hW
  simp [W] at this

/-- In `SL_2`, `y(1)B⁺ ∈ B_*` (the line `⟨e₀ + e₁⟩`) but `B⁺ ∉ B_*`.
Catalogue: qt-def-the-subvarieties-b-u-u. -/
theorem openCellStar_sl2 :
    Y (1 : K) • flagPlus 1 K ∈ FlagVariety.openCellStar 1 K ∧
      flagPlus 1 K ∉ FlagVariety.openCellStar 1 K := by
  refine ⟨⟨⟨Y 1, Y_mem 1, rfl⟩, ⟨X 1, X_mem 1, ?_⟩⟩, fun h => openCells_proper.2 h.2⟩
  show X (1 : K) • flagMinus 1 K = Y (1 : K) • flagPlus 1 K
  rw [minus_eq, flagPlus, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
    smul_eq_mul, mul_one, flag_eq_iff, coe_mul]
  simp [X, Y, W, mul_apply, Fin.sum_univ_two]

/-- In `SL_2` (`B = P¹`), `D_{B⁺} = {B⁺}`.
Catalogue: qt-def-the-divisor-d-b-of-flags-not-in-generic-position-with-b. -/
theorem nonGenericDivisor_sl2 : FlagVariety.nonGenericDivisor 1 K = {flagPlus 1 K} := by
  ext x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  show ¬ FlagVariety.IsOpposite (QuotientGroup.mk 1 : FlagVariety 1 K) (QuotientGroup.mk a) ↔
    (QuotientGroup.mk a : FlagVariety 1 K) = QuotientGroup.mk 1
  rw [isOpposite_mk_iff, flag_eq_iff]
  simp [eq_comm]

/-- `B⁻ ∉ D_{B⁺}` for every `SL_{n+1}`.
Catalogue: qt-def-the-divisor-d-b-of-flags-not-in-generic-position-with-b. -/
theorem flagMinus_not_mem_nonGenericDivisor (n : ℕ) :
    flagMinus n K ∉ FlagVariety.nonGenericDivisor n K :=
  fun h => h ⟨1, one_smul _ _, one_smul _ _⟩

/-- Degenerate case `SL_1`: the flag variety is a point and `D_{B⁺} = ∅`.
Catalogue: qt-def-the-divisor-d-b-of-flags-not-in-generic-position-with-b. -/
theorem nonGenericDivisor_sl1 : FlagVariety.nonGenericDivisor 0 K = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => hx ⟨1, one_smul _ _, ?_⟩
  rw [one_smul]
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  refine QuotientGroup.eq.2 ?_
  change Matrix.BlockTriangular _ _
  intro r c hrc
  have h1 := r.isLt
  have h2 := c.isLt
  have h3 : c.val < r.val := hrc
  omega

/-- In `SL_2`, `(y(1)) ∈ (U_*^-)¹` lies in the chart domain: `(B⁻, B⁺, y(1)B⁺)` is generic.
Catalogue: qt-def-generic-configurations-of-flags-and-the-moduli-space-conf-n. -/
theorem chart_mem_genericChartDomain :
    (![Y 1] : Fin 1 → SpecialLinearGroup (Fin 2) K) ∈ genericChartDomain 1 K 1 := by
  refine ⟨fun j => by fin_cases j; exact unipotentStar_sl2.1,
    ⟨fun i => QuotientGroup.mk (![W K, 1, Y 1] i), fun i j hij => ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact isOpposite_mk_of_det _ _ (by simp [W, Y])
  · refine congrArg configurationSpace.mk (funext fun i => ?_)
    fin_cases i <;> simp [minus_eq, flagPlus, MulAction.Quotient.smul_mk]

/-- In `SL_2`, `(y(1), y(1)) ∈ (U_*^-)²` is not in the chart domain: each entry is in `U_*^-`
but `(B⁻, B⁺, y(1)B⁺, y(1)B⁺)` repeats a flag.
Catalogue: qt-def-generic-configurations-of-flags-and-the-moduli-space-conf-n. -/
theorem chart_repeated_not_mem :
    (![Y 1, Y 1] : Fin 2 → SpecialLinearGroup (Fin 2) K) ∉ genericChartDomain 1 K 2 := by
  rintro ⟨-, y, hy, hmk⟩
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 hmk
  have h := hy (show (2 : Fin 4) ≠ 3 by decide)
  rw [← hg] at h
  exact not_isOpposite_self (g • (Y (1 : K) • flagPlus 1 K)) h

/-- `[s₀]` is a reduced word of `w₀ ∈ S_2`, `[s₀, s₁, s₀]` (`longestWord 2`) one of `w₀ ∈ S_3`;
`[s₀, s₀, s₀]` (wrong product) and `[s₀, s₁, s₀, s₀, s₀]` (not reduced) are not.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
theorem isLongestWord_examples :
    IsLongestWord ([0] : List (Fin 1)) ∧ IsLongestWord (longestWord 2) ∧
      ¬ IsLongestWord ([0, 0, 0] : List (Fin 2)) ∧
      ¬ IsLongestWord ([0, 1, 0, 0, 0] : List (Fin 2)) := by
  unfold IsLongestWord
  decide

/-- In `SL_2`, `U_*^-([s₀])` is exactly the set of `y(t) = 1 + tE₁₀` with `t ≠ 0`.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
theorem lowerWordCell_zero (g : SpecialLinearGroup (Fin 2) K) :
    g ∈ lowerWordCell 1 K [0] ↔
      ∃ t : Kˣ, g = SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) (t : K) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t 0, by rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨fun _ => t, by
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩

/-- In `SL_2`, `U_*^+([s₀])` is exactly the set of `x(t) = 1 + tE₀₁` with `t ≠ 0`.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
theorem upperWordCell_zero (g : SpecialLinearGroup (Fin 2) K) :
    g ∈ upperWordCell 1 K [0] ↔
      ∃ t : Kˣ, g = SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) (t : K) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t 0, by rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨fun _ => t, by
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩

/-- In `SL_2`, `U_*^-([s₀]) = {y(t) | t ≠ 0}`: `y(1)` is in it and `1 = y(0)` is not.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
theorem lowerWordCell_sl2 :
    Y 1 ∈ lowerWordCell 1 K [0] ∧ (1 : SpecialLinearGroup (Fin 2) K) ∉ lowerWordCell 1 K [0] := by
  constructor
  · refine (lowerWordCell_zero _).2 ⟨1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, transvection_coe]
  · intro h
    obtain ⟨t, ht⟩ := (lowerWordCell_zero _).1 h
    have := congrArg (fun g : SpecialLinearGroup (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 1 0) ht
    simp [transvection_coe, eq_comm] at this

theorem X_mem_upperWordCell : X 1 ∈ upperWordCell 1 K [0] := by
  refine (upperWordCell_zero _).2 ⟨1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, transvection_coe]

/-- In `SL_2`, `(B⁻, B⁺, y(1)B⁺) = y(1) · (B⁻, x(1)⁻¹B⁻x(1), B⁺)` is sufficiently generic for the
words `[s₀]`, `[s₀]`.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
theorem isSufficientlyGeneric_sl2 :
    IsSufficientlyGeneric 1 K [0] [0] ![flagMinus 1 K, flagPlus 1 K, Y (1 : K) • flagPlus 1 K] := by
  have hw : IsLongestWord ([0] : List (Fin 1)) := isLongestWord_examples.1
  refine ⟨hw, hw, ⟨1, Y 1, lowerWordCell_sl2.1, by rw [one_smul]⟩,
    ⟨Y 1, X 1, X_mem_upperWordCell, ?_⟩⟩
  funext i
  fin_cases i
  · show flagMinus 1 K = Y (1 : K) • flagMinus 1 K
    rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff, coe_mul]
    simp [W, Y, mul_apply, Fin.sum_univ_two]
  · show flagPlus 1 K = Y (1 : K) • (X (1 : K))⁻¹ • flagMinus 1 K
    rw [minus_eq, flagPlus, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
      smul_eq_mul, flag_eq_iff, coe_mul, coe_mul, coe_inv]
    simp [W, X, Y, adjugate_fin_two, mul_apply, Fin.sum_univ_two]
  · rfl

/-- In `SL_2`, the non-generic triple `(B⁻, B⁺, B⁺)` is not sufficiently generic.
Catalogue: qt-def-sufficiently-generic-triple-of-flags. -/
theorem not_isSufficientlyGeneric_sl2 :
    ¬ IsSufficientlyGeneric 1 K [0] [0] ![flagMinus 1 K, flagPlus 1 K, flagPlus 1 K] := by
  rintro ⟨-, -, ⟨g, u, hu, he⟩, -⟩
  have h1 : flagPlus 1 K = g • flagPlus 1 K := congrFun he 1
  have h2 : flagPlus 1 K = g • u • flagPlus 1 K := congrFun he 2
  have h3 : flagPlus 1 K = u • flagPlus 1 K := smul_left_cancel g (h1.symm.trans h2)
  obtain ⟨t, rfl⟩ := (lowerWordCell_zero _).1 hu
  rw [flagPlus, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, flag_eq_iff] at h3
  simp [transvection_coe] at h3

/-- `det d(s) = s` for the correction `d(s) = diag(s, 1, …, 1)`.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem det_detCorrection (n : ℕ) (s : Kˣ) :
    GeneralLinearGroup.det (detCorrection n K s) = s := by
  ext
  rw [GeneralLinearGroup.val_det_apply]
  change (diagonal (Function.update 1 0 (s : K))).det = _
  rw [det_diagonal, Fin.prod_univ_succ]
  simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
    Function.update_of_ne, Pi.one_apply, Finset.prod_const_one, mul_one]

/-- An element of `SL_{n+1}(K)`, seen in `GL_{n+1}(K)`, has `SL`-part `g h` on `hB⁺`.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem glSLPart_toGL (n : ℕ) (g h : SpecialLinearGroup (Fin (n + 1)) K) :
    glSLPart n K (toGL g) h = g * h := by
  apply toGL_injective
  have h1 : GeneralLinearGroup.det (toGL g) = 1 := by
    ext; rw [GeneralLinearGroup.val_det_apply, coe_GL_coe_matrix]; exact g.2
  rw [show toGL (glSLPart n K (toGL g) h) =
    toGL g * toGL h * (detCorrection n K (GeneralLinearGroup.det (toGL g)))⁻¹ from Units.ext rfl,
    h1, map_one, inv_one, mul_one, map_mul]

/-- `SL_{n+1}(K)` acts on flags through `GL_{n+1}(K)` as it acts on `G/B⁺`.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem toGL_smul_flag (n : ℕ) (g : SpecialLinearGroup (Fin (n + 1)) K) (x : FlagVariety n K) :
    toGL g • x = g • x := by
  induction x using QuotientGroup.induction_on with | H h => ?_
  show QuotientGroup.mk (glSLPart n K (toGL g) h) = QuotientGroup.mk (g * h)
  rw [glSLPart_toGL]

/-- First column of the `SL`-part of `d(s) h` in `SL_2`: `(h₀₀, s⁻¹ h₁₀)`. -/
theorem glSLPart_detCorrection_col (s : Kˣ) (h : SpecialLinearGroup (Fin 2) K) :
    ((glSLPart 1 K (detCorrection 1 K s) h : SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 0 0 = h 0 0 ∧
      ((glSLPart 1 K (detCorrection 1 K s) h : SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 1 0 = (s⁻¹ : Kˣ) * h 1 0 := by
  have e : ((glSLPart 1 K (detCorrection 1 K s) h : SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = diagonal (Function.update 1 0 (s : K)) *
        (h : Matrix (Fin 2) (Fin 2) K) * diagonal (Function.update 1 0 ((s⁻¹ : Kˣ) : K)) := by
    change ((detCorrection 1 K s * toGL h *
      (detCorrection 1 K (GeneralLinearGroup.det (detCorrection 1 K s)))⁻¹ :
        GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = _
    rw [det_detCorrection, ← map_inv, Units.val_mul, Units.val_mul, coe_GL_coe_matrix]
    rfl
  rw [e, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]
  simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
    Function.update_of_ne, Pi.one_apply, one_mul, Units.val_inv_eq_inv_val]
  refine ⟨?_, mul_comm _ _⟩
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero s), one_mul]

/-- The configurations of the source identify `(B⁻, B⁺, y(1)B⁺)` and `(B⁻, B⁺, y(−1)B⁺)` in
`P¹(ℝ)`: the element `diag(−1, 1)`, of determinant `−1 < 0`, carries one to the other.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem pglFlagConfiguration_sl2_real :
    (configurationSpace.mk ![flagMinus 1 ℝ, flagPlus 1 ℝ,
        QuotientGroup.mk (show SpecialLinearGroup (Fin 2) ℝ from
          ⟨!![1, 0; 1, 1], by rw [det_fin_two_of]; norm_num⟩)] :
        PGLFlagConfiguration 1 ℝ (Fin 3)) =
      configurationSpace.mk ![flagMinus 1 ℝ, flagPlus 1 ℝ,
        QuotientGroup.mk (show SpecialLinearGroup (Fin 2) ℝ from
          ⟨!![1, 0; -1, 1], by rw [det_fin_two_of]; norm_num⟩)] := by
  refine (mk_eq_mk_iff _ _).2 ⟨detCorrection 1 ℝ (-1), funext fun i => ?_⟩
  fin_cases i
  · show detCorrection 1 ℝ (-1) • flagMinus 1 ℝ = flagMinus 1 ℝ
    rw [minus_eq]
    show QuotientGroup.mk (glSLPart 1 ℝ (detCorrection 1 ℝ (-1)) (W ℝ)) = _
    rw [flag_eq_iff, (glSLPart_detCorrection_col _ _).1, (glSLPart_detCorrection_col _ _).2]
    norm_num [W]
  · show detCorrection 1 ℝ (-1) • flagPlus 1 ℝ = flagPlus 1 ℝ
    show QuotientGroup.mk (glSLPart 1 ℝ (detCorrection 1 ℝ (-1)) 1) = _
    rw [flagPlus, flag_eq_iff, (glSLPart_detCorrection_col _ _).1,
      (glSLPart_detCorrection_col _ _).2]
    norm_num
  · show detCorrection 1 ℝ (-1) • (QuotientGroup.mk _ : FlagVariety 1 ℝ) = QuotientGroup.mk _
    show QuotientGroup.mk (glSLPart 1 ℝ (detCorrection 1 ℝ (-1)) _) = _
    rw [flag_eq_iff, (glSLPart_detCorrection_col _ _).1, (glSLPart_detCorrection_col _ _).2]
    norm_num

/-- The `SL_2(ℝ)`-orbits keep `(B⁻, B⁺, y(1)B⁺)` and `(B⁻, B⁺, y(−1)B⁺)` apart: an element fixing
`B⁺` and `B⁻` is `diag(a, a⁻¹)`, which moves `y(−1)B⁺` only to lines of slope `−a⁻²`, never `1`.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem flagConfiguration_sl2_real_ne :
    (configurationSpace.mk ![flagMinus 1 ℝ, flagPlus 1 ℝ,
        QuotientGroup.mk (show SpecialLinearGroup (Fin 2) ℝ from
          ⟨!![1, 0; 1, 1], by rw [det_fin_two_of]; norm_num⟩)] :
        FlagConfiguration 1 ℝ (Fin 3)) ≠
      configurationSpace.mk ![flagMinus 1 ℝ, flagPlus 1 ℝ,
        QuotientGroup.mk (show SpecialLinearGroup (Fin 2) ℝ from
          ⟨!![1, 0; -1, 1], by rw [det_fin_two_of]; norm_num⟩)] := by
  intro h
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 h
  have h0 : g • flagMinus 1 ℝ = flagMinus 1 ℝ := congrFun hg 0
  have h1 : g • (QuotientGroup.mk 1 : FlagVariety 1 ℝ) = QuotientGroup.mk 1 := congrFun hg 1
  have h2 : g • (QuotientGroup.mk _ : FlagVariety 1 ℝ) = QuotientGroup.mk _ := congrFun hg 2
  rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff, coe_mul] at h0
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, flag_eq_iff] at h1
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff, coe_mul] at h2
  have dg : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.2
  simp only [Nat.reduceAdd, W, Fin.isValue, mul_apply, of_apply, cons_val', cons_val_zero,
    cons_val_fin_one, Fin.sum_univ_succ, mul_zero, Finset.univ_unique, Fin.default_eq_zero,
    cons_val_succ, mul_one, Finset.sum_singleton, Fin.succ_zero_eq_one, zero_add, cons_val_one,
    coe_one, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne, one_apply_eq, mul_neg,
    Finset.sum_neg_distrib] at h0 h1 h2
  rw [h0, ← h1] at h2 dg
  have e : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -g 1 1 := by linarith
  rw [e] at dg
  nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]

/-- `toPGL` is onto: every configuration of the source is the class of a tuple of flags.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem toPGL_surjective (n : ℕ) (C : Type*) :
    Function.Surjective (FlagConfiguration.toPGL n K (C := C)) := fun y =>
  Quotient.inductionOn' y fun x => ⟨configurationSpace.mk x, rfl⟩

/-- Over `ℝ`, `toPGL` is not injective on three flags: `SL_2(ℝ)`-orbits are strictly finer.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem toPGL_not_injective :
    ¬ Function.Injective (FlagConfiguration.toPGL 1 ℝ (C := Fin 3)) := fun hinj =>
  flagConfiguration_sl2_real_ne (hinj pglFlagConfiguration_sl2_real)

/-- Over `ℝ` the charts at `y(1)` and at `y(−1)` give one configuration modulo `PGL_2(ℝ)`.
Catalogue: qt-def-generic-configurations-of-flags-and-the-moduli-space-conf-n. -/
theorem genericConfigurationChartPGL_sl2_real :
    genericConfigurationChartPGL 1 ℝ ![show SpecialLinearGroup (Fin 2) ℝ from
        ⟨!![1, 0; 1, 1], by rw [det_fin_two_of]; norm_num⟩] =
      genericConfigurationChartPGL 1 ℝ ![show SpecialLinearGroup (Fin 2) ℝ from
        ⟨!![1, 0; -1, 1], by rw [det_fin_two_of]; norm_num⟩] := by
  have e : ∀ u : SpecialLinearGroup (Fin 2) ℝ,
      (vecCons (flagMinus 1 ℝ) (vecCons (flagPlus 1 ℝ) fun j : Fin 1 => ![u] j • flagPlus 1 ℝ)) =
        ![flagMinus 1 ℝ, flagPlus 1 ℝ, QuotientGroup.mk u] := fun u => by
    funext i
    fin_cases i
    · rfl
    · rfl
    · show u • (QuotientGroup.mk 1 : FlagVariety 1 ℝ) = QuotientGroup.mk u
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  unfold genericConfigurationChartPGL
  rw [e, e]
  exact pglFlagConfiguration_sl2_real

/-- `(1 + c E_{ab}) v = v + c v_b e_a`. -/
theorem transvection_mulVec_eq_add {N : ℕ} (a b : Fin N) (c : K) (v : Fin N → K) :
    Matrix.transvection a b c *ᵥ v = v + Pi.single a (c * v b) := by
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  rfl

/-- The matrix of `s_i = y_i(1) x_i(-1) y_i(1)`. -/
theorem coe_simpleReflectionLift_eq {m : ℕ} (i : Fin m) :
    ((simpleReflectionLift i : SpecialLinearGroup (Fin (m + 1)) K) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
      Matrix.transvection i.succ i.castSucc 1 * Matrix.transvection i.castSucc i.succ (-1) *
        Matrix.transvection i.succ i.castSucc 1 := rfl

/-- The lift `s_i` sends `e_i` to `e_{i+1}`. -/
theorem simpleReflectionLift_mulVec_single_castSucc {m : ℕ} (i : Fin m) :
    ((simpleReflectionLift i : SpecialLinearGroup (Fin (m + 1)) K) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ Pi.single i.castSucc 1 = Pi.single i.succ 1 := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [coe_simpleReflectionLift_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    transvection_mulVec_eq_add, transvection_mulVec_eq_add, transvection_mulVec_eq_add]
  funext x
  by_cases h1 : x = i.castSucc
  · subst h1; simp [h, h.symm]
  · by_cases h2 : x = i.succ
    · subst h2; simp [h, h.symm]
    · simp [h, h.symm, h1, h2]

/-- The lift `s_i` fixes `e_j` for `j ∉ {i, i+1}`. -/
theorem simpleReflectionLift_mulVec_single_of_ne {m : ℕ} (i : Fin m) (j : Fin (m + 1))
    (h1 : j ≠ i.castSucc) (h2 : j ≠ i.succ) :
    ((simpleReflectionLift i : SpecialLinearGroup (Fin (m + 1)) K) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ Pi.single j 1 = Pi.single j 1 := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [coe_simpleReflectionLift_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    transvection_mulVec_eq_add, transvection_mulVec_eq_add, transvection_mulVec_eq_add]
  simp [h1.symm, h2.symm]

/-- A word in the `s_i` that never uses `i` with `j ∈ {i, i+1}` fixes `e_j`. -/
theorem wordProd_mulVec_single_of_forall {m : ℕ} (l : List (Fin m)) (j : Fin (m + 1))
    (hl : ∀ i ∈ l, j ≠ i.castSucc ∧ j ≠ i.succ) :
    (((l.map simpleReflectionLift).prod : SpecialLinearGroup (Fin (m + 1)) K) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ Pi.single j 1 = Pi.single j 1 := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, coe_one, Matrix.one_mulVec]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      ih fun i hi => hl i (List.mem_cons_of_mem _ hi)]
    exact simpleReflectionLift_mulVec_single_of_ne a j (hl a List.mem_cons_self).1
      (hl a List.mem_cons_self).2

/-- The block `s_k ⋯ s_1 s_0` of the longest word sends `e_0` to `e_{k+1}`. -/
theorem wordBlock_mulVec_single_zero {m : ℕ} (k : ℕ) (hk : k < m) :
    (((((List.finRange (k + 1)).map (Fin.castLE hk)).reverse.map simpleReflectionLift).prod :
      SpecialLinearGroup (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ
      Pi.single 0 1 = Pi.single ⟨k + 1, by omega⟩ 1 := by
  induction k with
  | zero =>
    have e := simpleReflectionLift_mulVec_single_castSucc (K := K) (Fin.castLE hk (0 : Fin 1))
    rw [show (Fin.castLE hk (0 : Fin 1)).castSucc = 0 from Fin.ext rfl,
      show (Fin.castLE hk (0 : Fin 1)).succ = ⟨0 + 1, by omega⟩ from Fin.ext rfl] at e
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one]
    exact e
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.reverse_append, List.map_append,
      List.prod_append, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, List.map_map]
    have e1 : Fin.castLE hk ∘ Fin.castSucc = Fin.castLE (show k + 1 ≤ m by omega) :=
      funext fun _ => rfl
    rw [e1, ih]
    have e2 := simpleReflectionLift_mulVec_single_castSucc (K := K)
      (Fin.castLE hk (Fin.last (k + 1)))
    rw [show (Fin.castLE hk (Fin.last (k + 1))).castSucc = ⟨k + 1, by omega⟩ from Fin.ext rfl,
      show (Fin.castLE hk (Fin.last (k + 1))).succ = ⟨k + 1 + 1, by omega⟩ from Fin.ext rfl] at e2
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.prod_nil, mul_one]
    exact e2

/-- `w̄₀ e₀ = e_{m+1}` in `SL_{m+2}`: the first column of `w̄₀` is the last basis vector. -/
theorem longestWord_prod_mulVec_single_zero (m : ℕ) :
    ((((longestWord (m + 1)).map simpleReflectionLift).prod :
      SpecialLinearGroup (Fin (m + 1 + 1)) K) : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K) *ᵥ
      Pi.single 0 1 = Pi.single (Fin.last (m + 1)) 1 := by
  rw [longestWord, List.finRange_succ_last, List.flatMap_append, List.map_append,
    List.prod_append, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [wordBlock_mulVec_single_zero (K := K) (m := m + 1) (Fin.last m : ℕ) (Fin.last m).isLt,
    show (⟨(Fin.last m : ℕ) + 1, by simp⟩ : Fin (m + 1 + 1)) = Fin.last (m + 1) from
      Fin.ext (by simp)]
  refine wordProd_mulVec_single_of_forall _ _ fun i hi => ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_reverse] at hi
  obtain ⟨_, ⟨k, -, rfl⟩, j, -, rfl⟩ := hi
  have hj : (j : ℕ) < k + 1 := j.isLt
  have hk := k.isLt
  have hv : ((Fin.castLE (Fin.castSucc k).isLt j : Fin (m + 1)) : ℕ) = j := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> have := congrArg Fin.val h <;>
    simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ, hv] at this <;> omega

/-- In `SL_{m+2}` no flag is in generic position with itself (`B⁺ ≠ B⁻`). -/
theorem not_isOpposite_self_succ (m : ℕ) (x : FlagVariety (m + 1) K) :
    ¬ FlagVariety.IsOpposite x x := by
  rintro ⟨w, h1, h2⟩
  have h := h1.trans h2.symm
  rw [smul_left_cancel_iff, flagPlus, flagMinus, QuotientGroup.eq] at h
  have e := congrFun (longestWord_prod_mulVec_single_zero (K := K) m) (Fin.last (m + 1))
  rw [Matrix.mulVec_single_one, Pi.single_eq_same] at e
  have := h (show (0 : Fin (m + 1 + 1)) < Fin.last (m + 1) from Fin.last_pos)
  simp only [inv_one, one_mul] at this
  exact one_ne_zero (e.symm.trans this)

/-- `G` itself is parabolic (for every `SL_{n+1}`): it contains `B⁺`.
Catalogue: qt-def-parabolic-subgroup. -/
theorem isParabolic_top (n : ℕ) :
    IsParabolic (⊤ : Subgroup (SpecialLinearGroup (Fin (n + 1)) K)) :=
  le_top

/-- Standard parabolics only, as printed: for every `n ≥ 1` (here `SL_{m+2}`) the opposite Borel
`B⁻`, parabolic in the usual conjugation-closed sense, is not `IsParabolic`; the witness is
`1 + E₀₁ ∈ B⁺ \ B⁻`.
Catalogue: qt-def-parabolic-subgroup. -/
theorem lowerBorel_not_isParabolic_succ (m : ℕ) :
    ¬ IsParabolic (lowerBorel : Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) K)) := by
  have h01 : (0 : Fin (m + 1 + 1)) ≠ 1 := by simp
  intro h
  have hu : SpecialLinearGroup.transvection h01 (1 : K) ∈
      (upperBorel : Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) K)) := by
    change (Matrix.transvection (0 : Fin (m + 1 + 1)) 1 (1 : K)).BlockTriangular id
    intro r c hrc
    have hrc' : c < r := hrc
    simp [Matrix.transvection, one_apply, single_apply, hrc'.ne']
    rintro rfl
    exact absurd hrc' (Fin.not_lt_zero c)
  have hl : (Matrix.transvection (0 : Fin (m + 1 + 1)) 1 (1 : K)).BlockTriangular
      OrderDual.toDual := h hu
  have := hl (show OrderDual.toDual (1 : Fin (m + 1 + 1)) < OrderDual.toDual 0 from
    Fin.zero_lt_one)
  simp [Matrix.transvection, one_apply, h01] at this

/-- Every `P_α` is parabolic and proper (for every `SL_{n+1}` and every simple root `α_i`): it
misses `1 + E_{i+1,i}`. Its maximality is not stated here.
Catalogue: qt-def-parabolic-subgroup. -/
theorem maximalParabolic_isParabolic_ne_top (n : ℕ) (i : Fin n) :
    IsParabolic (maximalParabolic n K i) ∧ maximalParabolic n K i ≠ ⊤ := by
  refine ⟨maximalParabolic_isParabolic n i, fun htop => ?_⟩
  have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
  have hmem : SpecialLinearGroup.transvection hne (1 : K) ∈ maximalParabolic n K i :=
    htop ▸ Subgroup.mem_top _
  have hb : (Matrix.transvection i.succ i.castSucc (1 : K)).BlockTriangular
      (fun j : Fin (n + 1) => decide (i.castSucc < j)) := hmem
  have := hb (show decide (i.castSucc < i.castSucc) < decide (i.castSucc < i.succ) by simp)
  simp [Matrix.transvection, one_apply, hne] at this

/-- For every `n ≥ 1` (here `SL_{m+2}`), `B⁺ ∈ D_{B⁺}`: the base flag is not in generic position
with itself.
Catalogue: qt-def-the-divisor-d-b-of-flags-not-in-generic-position-with-b. -/
theorem flagPlus_mem_nonGenericDivisor (m : ℕ) :
    flagPlus (m + 1) K ∈ FlagVariety.nonGenericDivisor (m + 1) K :=
  not_isOpposite_self_succ m (flagPlus (m + 1) K)

end FlagGenericSanity
