import Canon.LambdaLattice.CommutingSquares
import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.Subfactor.TowerPositive
import Canon.Subfactor.Witnesses.RelativeCommutantFinite

/-!
# The lattice of relative commutants of a Jones tower

For the Jones tower `T 0 ⊆ T 1 ⊆ ⋯` of an inclusion of factors of type II₁ of finite index, the
relative commutants `(T i)' ∩ T j` form a standard λ-lattice of commuting squares inside their
union: the horizontal expectations are the conditional expectations of the tower that preserve
the trace, the vertical ones are `x ↦ τ • ∑ k, a k * x * b k` for dual bases `a`, `b` of
`T (i + 1)` over `T i`, and the Jones projections are those of the tower. No extremality is
needed. So every inclusion of factors of type II₁ of finite index has a standard invariant.

## Main definitions

* `Subfactor.Tower.lattice hJ`: the λ-lattice of commuting squares of the relative commutants
  of the Jones tower `hJ`.

## Main results

* `Subfactor.Tower.lattice_isStandard`: it is standard.
* `Subfactor.Tower.mem_lattice_alg`, `Subfactor.Tower.lattice_e`,
  `Subfactor.Tower.tr_lattice_condR_mul`, `Subfactor.Tower.lattice_condL`,
  `Subfactor.Tower.lattice_modulus_sq`: its algebras, Jones projections, expectations and
  modulus.
-/

universe u v w

namespace Subfactor

namespace Tower

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The union of the relative commutants -/

/-- The union of the relative commutants `(T 0)' ∩ T j` of a tower. -/
abbrev relativeCommutantUnion (T : ℕ → StarSubalgebra ℂ B) : StarSubalgebra ℂ B :=
  ⨆ j, relativeCommutant (T 0) (T j)

/-- Every relative commutant `(T i)' ∩ T j` lies in the union of the relative commutants
`(T 0)' ∩ T j`. -/
theorem relativeCommutant_le_iSup (h : IsAlgebraicJonesTower T e tr) (i j : ℕ) :
    relativeCommutant (T i) (T j) ≤ ⨆ j, relativeCommutant (T 0) (T j) :=
  fun _ hx => le_iSup (fun j => relativeCommutant (T 0) (T j)) j
    (mem_relativeCommutant_of_le (h.mono_le (Nat.zero_le i)) le_rfl hx)

/-- The union of the relative commutants `(T 0)' ∩ T j` consists of their elements. -/
theorem mem_iSup_relativeCommutant_iff (h : IsAlgebraicJonesTower T e tr) {x : B} :
    x ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) ↔
      ∃ j, x ∈ relativeCommutant (T 0) (T j) := by
  have hd : Directed (· ≤ ·) fun j => relativeCommutant (T 0) (T j) :=
    (monotone_nat_of_le_succ fun j _ hx =>
      mem_relativeCommutant_of_le le_rfl (h.mono j) hx).directed_le
  rw [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hd, Set.mem_iUnion]
  rfl

/-- The Jones projection `e (k + 1)` lies in `(T k)' ∩ T (k + 2)`. -/
theorem e_succ_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    e (k + 1) ∈ relativeCommutant (T k) (T (k + 2)) :=
  mem_relativeCommutant_iff.2 ⟨h.e_mem k, fun _ hs => (h.e_commute k hs).symm⟩

/-- Every Jones projection lies in the union of the relative commutants. -/
theorem e_mem_iSup (h : IsAlgebraicJonesTower T e tr) (j : ℕ) :
    e j ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) := by
  cases j with
  | zero =>
    rw [h.e_zero]
    exact zero_mem _
  | succ k => exact relativeCommutant_le_iSup h k (k + 2) (e_succ_mem_relativeCommutant h k)

section Data

variable (T)

/-- The relative commutant `(T i)' ∩ T j`, inside the union of the relative commutants. -/
def latticeAlg (i j : ℕ) :
    StarSubalgebra ℂ (relativeCommutantUnion T) :=
  (relativeCommutant (T i) (T j)).comap (StarSubalgebra.subtype _)

variable {T}

/-- An element of the union lies in `latticeAlg T i j` when it lies in `(T i)' ∩ T j`. -/
theorem mem_latticeAlg {i j : ℕ} {x : relativeCommutantUnion T} :
    x ∈ latticeAlg T i j ↔ (x : B) ∈ relativeCommutant (T i) (T j) :=
  Iff.rfl

/-- The relative commutant inside the union is the relative commutant, as a vector space. -/
def latticeAlgEquiv (h : IsAlgebraicJonesTower T e tr) (i j : ℕ) :
    latticeAlg T i j ≃ₗ[ℂ] relativeCommutant (T i) (T j) where
  toFun x := ⟨((x : relativeCommutantUnion T) : B), x.2⟩
  invFun y := ⟨⟨(y : B), relativeCommutant_le_iSup h i j y.2⟩, y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Data

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-! ### The expectations -/

/-- The horizontal expectation of `(T i)' ∩ T (j + 1)` onto `(T i)' ∩ T j`: the restriction of
the conditional expectation of the tower onto `T j` that preserves the trace. -/
noncomputable def latticeCondR (hJ : IsJonesTower N M T e tr) (i j : ℕ) :
    latticeAlg T i (j + 1) →ₗ[ℂ] latticeAlg T i j where
  toFun x := ⟨⟨cexp T tr j (x : B), relativeCommutant_le_iSup hJ.isAlgebraic i j
    (cexp_mem_relativeCommutant_of_isJonesTower hJ i j x.2)⟩,
    cexp_mem_relativeCommutant_of_isJonesTower hJ i j x.2⟩
  map_add' x y := Subtype.ext (Subtype.ext (cexp_add hJ.isAlgebraic
    (mem_of_mem_relativeCommutant x.2) (mem_of_mem_relativeCommutant y.2)))
  map_smul' c x := Subtype.ext (Subtype.ext (cexp_smul hJ.isAlgebraic c
    (mem_of_mem_relativeCommutant x.2)))

/-- The horizontal expectation is the conditional expectation of the tower. -/
theorem coe_latticeCondR (hJ : IsJonesTower N M T e tr) (i j : ℕ)
    (x : latticeAlg T i (j + 1)) :
    ((latticeCondR hJ i j x : relativeCommutantUnion T) : B) =
      cexp T tr j (x : B) :=
  rfl

/-- The vertical expectation of `(T i)' ∩ T j` onto `(T (i + 1))' ∩ T j`: the restriction of
`x ↦ τ • ∑ k, a k * x * b k`, for dual bases `a`, `b` of `T (i + 1)` over `T i`. -/
noncomputable def latticeCondL (hJ : IsJonesTower N M T e tr) (i j : ℕ) :
    latticeAlg T i j →ₗ[ℂ] latticeAlg T (i + 1) j where
  toFun x := ⟨⟨lexp T e tr i (x : B), relativeCommutant_le_iSup hJ.isAlgebraic (i + 1) j
    (lexp_mem_relativeCommutant_of_isJonesTower hJ i j x.2)⟩,
    lexp_mem_relativeCommutant_of_isJonesTower hJ i j x.2⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add (lexp T e tr i) (x : B) (y : B)))
  map_smul' c x := Subtype.ext (Subtype.ext (map_smul (lexp T e tr i) c (x : B)))

/-- The vertical expectation is the vertical expectation of the tower. -/
theorem coe_latticeCondL (hJ : IsJonesTower N M T e tr) (i j : ℕ) (x : latticeAlg T i j) :
    ((latticeCondL hJ i j x : relativeCommutantUnion T) : B) =
      lexp T e tr i (x : B) :=
  rfl

/-! ### The modulus -/

/-- The modulus of the lattice of relative commutants: `τ ^ (-1/2)` for `τ = tr (e 1)`. -/
noncomputable def latticeModulus (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) : ℝ :=
  (Real.sqrt (tr (e 1)).re)⁻¹

omit [StarRing B] [StarModule ℂ B] in
/-- The modulus `d` satisfies `d⁻² = τ`. -/
theorem inv_latticeModulus_sq {r : ℝ} (hr : 0 < r) (hr' : tr (e 1) = r) :
    ((latticeModulus e tr : ℝ) : ℂ)⁻¹ ^ 2 = tr (e 1) := by
  unfold latticeModulus
  rw [hr', Complex.ofReal_re, Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow,
    Real.sq_sqrt hr.le]

/-! ### The lattice -/

/-- **The lattice of relative commutants of a Jones tower.** For the Jones tower `T`, `e`, `tr`
of an inclusion of factors of type II₁ of finite index, the relative commutants
`(T i)' ∩ T j`, inside their union, with the restrictions of the conditional expectations of
the tower that preserve the trace as horizontal expectations, the maps
`x ↦ τ • ∑ k, a k * x * b k` for dual bases of `T (i + 1)` over `T i` as vertical expectations,
the Jones projections of the tower and the modulus `τ ^ (-1/2)`, form a λ-lattice of commuting
squares. -/
noncomputable def lattice (hJ : IsJonesTower N M T e tr) :
    CommutingSquareLattice (relativeCommutantUnion T) where
  alg := latticeAlg T
  condR := latticeCondR hJ
  condL := latticeCondL hJ
  e j := ⟨e j, e_mem_iSup hJ.isAlgebraic j⟩
  modulus := latticeModulus e tr
  alg_eq_bot i j hji := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mem_relativeCommutant hJ hji (mem_latticeAlg.1 hx)
    have hx' : x = c • (1 : relativeCommutantUnion T) := Subtype.ext hc
    rw [hx']
    exact (⊥ : StarSubalgebra ℂ (relativeCommutantUnion T)).smul_mem (one_mem _) c
  alg_mono i j k l hki hjl x hx :=
    mem_relativeCommutant_of_le (hJ.isAlgebraic.mono_le hki) (hJ.isAlgebraic.mono_le hjl)
      (mem_latticeAlg.1 hx)
  nontrivial :=
    ⟨⟨0, 1, fun h01 => hJ.isAlgebraic.one_ne_zero (congrArg Subtype.val h01).symm⟩⟩
  alg_finite i j := by
    have := finite_relativeCommutant_of_zero hJ.isAlgebraic (hJ.finite_relativeCommutant j) i
    exact Module.Finite.equiv (latticeAlgEquiv hJ.isAlgebraic i j).symm
  exists_mem_alg x := (mem_iSup_relativeCommutant_iff hJ.isAlgebraic).1 x.2
  condR_of_mem i j x hx :=
    Subtype.ext (cexp_of_mem hJ.isAlgebraic (mem_of_mem_relativeCommutant (mem_latticeAlg.1 hx)))
  condR_mul_mul i j a b x y hy := by
    have h := hJ.isAlgebraic
    have ha : ((a : relativeCommutantUnion T) : B) ∈ T j :=
      mem_of_mem_relativeCommutant (mem_latticeAlg.1 a.2)
    have hb : ((b : relativeCommutantUnion T) : B) ∈ T j :=
      mem_of_mem_relativeCommutant (mem_latticeAlg.1 b.2)
    have hx : ((x : relativeCommutantUnion T) : B) ∈ T (j + 1) :=
      mem_of_mem_relativeCommutant (mem_latticeAlg.1 x.2)
    have hy' : ((y : relativeCommutantUnion T) : B) = a * x * b := congrArg Subtype.val hy
    apply Subtype.ext
    show cexp T tr j (y : B) = a * cexp T tr j x * b
    rw [hy', cexp_mul_right h hb (mul_mem (h.mono j ha) hx), cexp_mul_left h ha hx]
  condR_nonneg i j x := by
    obtain ⟨y, hy, hxy⟩ := exists_cexp_star_mul_self_eq_of_isJonesTower hJ
      hJ.finite_relativeCommutant i j x.2
    exact ⟨⟨⟨y, relativeCommutant_le_iSup hJ.isAlgebraic i j hy⟩, hy⟩,
      Subtype.ext (Subtype.ext hxy)⟩
  condR_faithful i j x h0 := by
    have h1 : cexp T tr j (star ((x : relativeCommutantUnion T) : B) * x) = 0 :=
      congrArg (fun z : latticeAlg T i j => ((z : relativeCommutantUnion T) : B)) h0
    exact Subtype.ext (Subtype.ext (cexp_star_mul_self_eq_zero hJ.isAlgebraic
      (mem_of_mem_relativeCommutant (mem_latticeAlg.1 x.2)) h1))
  condL_of_mem i j x hx :=
    Subtype.ext (lexp_of_comm hJ.isAlgebraic
      (mem_relativeCommutant_iff.1 (mem_latticeAlg.1 hx)).2)
  condL_mul_mul i j a b x y hy := by
    have h := hJ.isAlgebraic
    have ha : ∀ s ∈ T (i + 1), s * ((a : relativeCommutantUnion T) : B) = a * s :=
      (mem_relativeCommutant_iff.1 (mem_latticeAlg.1 a.2)).2
    have hb : ∀ s ∈ T (i + 1), s * ((b : relativeCommutantUnion T) : B) = b * s :=
      (mem_relativeCommutant_iff.1 (mem_latticeAlg.1 b.2)).2
    have hx : ∀ s ∈ T i, s * ((x : relativeCommutantUnion T) : B) = x * s :=
      (mem_relativeCommutant_iff.1 (mem_latticeAlg.1 x.2)).2
    have hy' : ((y : relativeCommutantUnion T) : B) = a * x * b := congrArg Subtype.val hy
    have hax : ∀ s ∈ T i, s * (((a : relativeCommutantUnion T) : B) * x) = a * x * s :=
      fun s hs => by
      rw [← mul_assoc, ha s (h.mono i hs), mul_assoc, hx s hs, mul_assoc]
    apply Subtype.ext
    show lexp T e tr i (y : B) = a * lexp T e tr i x * b
    rw [hy', lexp_mul_right h hb hax, lexp_mul_left h ha hx]
  condL_nonneg i j x := by
    obtain ⟨y, hy, hxy⟩ := exists_lexp_star_mul_self_eq_of_isJonesTower hJ
      hJ.finite_relativeCommutant i j x.2
    exact ⟨⟨⟨y, relativeCommutant_le_iSup hJ.isAlgebraic (i + 1) j hy⟩, hy⟩,
      Subtype.ext (Subtype.ext hxy)⟩
  condL_faithful i j x h0 := by
    have h1 : lexp T e tr i (star ((x : relativeCommutantUnion T) : B) * x) = 0 :=
      congrArg (fun z : latticeAlg T (i + 1) j => ((z : relativeCommutantUnion T) : B)) h0
    exact Subtype.ext (Subtype.ext
      (lexp_star_mul_self_eq_zero_of_isJonesTower hJ (mem_latticeAlg.1 x.2) h1))
  condL_condR i j hij x :=
    Subtype.ext (Subtype.ext (cexp_lexp hJ.isAlgebraic hij x.2).symm)
  e_zero := Subtype.ext hJ.isAlgebraic.e_zero
  e_mem j hj := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact e_succ_mem_relativeCommutant hJ.isAlgebraic k
  e_isStarProjection j hj := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h1 := hJ.isAlgebraic.e_isStarProjection k
    exact ⟨Subtype.ext h1.isIdempotentElem.eq, Subtype.ext h1.isSelfAdjoint.star_eq⟩
  e_mul_comm i j hi hij := Subtype.ext (hJ.isAlgebraic.e_mul_comm hi hij)
  modulus_pos := by
    obtain ⟨r, hr, hr'⟩ := hJ.isAlgebraic.exists_tau_pos
    unfold latticeModulus
    rw [hr', Complex.ofReal_re]
    exact inv_pos.2 (Real.sqrt_pos.2 hr)
  e_mul_e_succ_mul_e j hj := by
    obtain ⟨r, hr, hr'⟩ := hJ.isAlgebraic.exists_tau_pos
    apply Subtype.ext
    show e j * e (j + 1) * e j = ((latticeModulus e tr : ℝ) : ℂ)⁻¹ ^ 2 • e j
    rw [inv_latticeModulus_sq hr hr']
    exact e_mul_e_succ_mul_e_of_pos hJ.isAlgebraic hj
  e_succ_mul_e_mul_e_succ j hj := by
    obtain ⟨r, hr, hr'⟩ := hJ.isAlgebraic.exists_tau_pos
    apply Subtype.ext
    show e (j + 1) * e j * e (j + 1) = ((latticeModulus e tr : ℝ) : ℂ)⁻¹ ^ 2 • e (j + 1)
    rw [inv_latticeModulus_sq hr hr']
    exact e_succ_mul_e_mul_e_succ_of_pos hJ.isAlgebraic hj
  e_mul_mul_e i j _ x :=
    Subtype.ext (e_mul_mul_e_eq_cexp hJ.isAlgebraic
      (mem_of_mem_relativeCommutant (mem_latticeAlg.1 x.2)))
  e_mul_mul_e' i j hi _ x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact Subtype.ext (e_mul_mul_e_eq_lexp hJ.isAlgebraic
      (mem_relativeCommutant_iff.1 (mem_latticeAlg.1 x.2)).2)
  finrank_alg_succ i j hij := by
    have h := hJ.isAlgebraic
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · have h1 : latticeAlg T i i = ⊥ := by
        refine eq_bot_iff.2 fun x hx => ?_
        obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mem_relativeCommutant hJ le_rfl
          (mem_latticeAlg.1 hx)
        have hx' : x = c • (1 : relativeCommutantUnion T) := Subtype.ext hc
        rw [hx']
        exact (⊥ : StarSubalgebra ℂ (relativeCommutantUnion T)).smul_mem (one_mem _) c
      have h2 : latticeAlg T (i + 1) (i + 1) = ⊥ := by
        refine eq_bot_iff.2 fun x hx => ?_
        obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mem_relativeCommutant hJ le_rfl
          (mem_latticeAlg.1 hx)
        have hx' : x = c • (1 : relativeCommutantUnion T) := Subtype.ext hc
        rw [hx']
        exact (⊥ : StarSubalgebra ℂ (relativeCommutantUnion T)).smul_mem (one_mem _) c
      rw [h1, h2]
    · obtain ⟨f⟩ := exists_linearEquiv_relativeCommutant h hlt
      exact (((latticeAlgEquiv h i j).trans f).trans
        (latticeAlgEquiv h (i + 1) (j + 1)).symm).finrank_eq
  finrank_alg_mul_e i j hij := by
    have h := hJ.isAlgebraic
    let val : relativeCommutantUnion T →ₗ[ℂ] B :=
      (StarSubalgebra.subtype (relativeCommutantUnion T)).toAlgHom.toLinearMap
    have hval : Function.Injective val := Subtype.val_injective
    have hmap : Submodule.map val (Submodule.map
        (LinearMap.mulRight ℂ (⟨e j, e_mem_iSup h j⟩ : relativeCommutantUnion T))
        (latticeAlg T i (j + 1)).toSubalgebra.toSubmodule) =
        Submodule.map (LinearMap.mulRight ℂ (e j))
          (relativeCommutant (T i) (T (j + 1))).toSubalgebra.toSubmodule := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(x : B), mem_latticeAlg.1 hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, relativeCommutant_le_iSup h i (j + 1) hx⟩ * ⟨e j, e_mem_iSup h j⟩,
          ⟨⟨x, relativeCommutant_le_iSup h i (j + 1) hx⟩, hx, rfl⟩, rfl⟩
    refine ((Submodule.equivMapOfInjective val hval _).finrank_eq).trans ?_
    rw [hmap, finrank_map_mulRight_e h hij, (latticeAlgEquiv h i j).finrank_eq]
  condR_e i j hij x hx := by
    obtain ⟨r, hr, hr'⟩ := hJ.isAlgebraic.exists_tau_pos
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hx' : ((x : relativeCommutantUnion T) : B) = e (k + 1) := congrArg Subtype.val hx
    apply Subtype.ext
    show cexp T tr (k + 1) (x : B) = ((latticeModulus e tr : ℝ) : ℂ)⁻¹ ^ 2 • (1 : B)
    rw [inv_latticeModulus_sq hr hr', hx', cexp_e hJ.isAlgebraic k]
  condL_e i j _ x hx := by
    obtain ⟨r, hr, hr'⟩ := hJ.isAlgebraic.exists_tau_pos
    have hx' : ((x : relativeCommutantUnion T) : B) = e (i + 1) := congrArg Subtype.val hx
    apply Subtype.ext
    show lexp T e tr i (x : B) = ((latticeModulus e tr : ℝ) : ℂ)⁻¹ ^ 2 • (1 : B)
    rw [inv_latticeModulus_sq hr hr', hx', lexp_e hJ.isAlgebraic i]

/-- The algebras of the lattice of relative commutants are the relative commutants. -/
theorem mem_lattice_alg (hJ : IsJonesTower N M T e tr) {i j : ℕ} {x : relativeCommutantUnion T} :
    x ∈ (lattice hJ).alg i j ↔ (x : B) ∈ relativeCommutant (T i) (T j) :=
  Iff.rfl

/-- The Jones projections of the lattice of relative commutants are those of the tower. -/
theorem lattice_e (hJ : IsJonesTower N M T e tr) (j : ℕ) :
    (((lattice hJ).e j : relativeCommutantUnion T) : B) = e j :=
  rfl

/-- The horizontal expectations of the lattice of relative commutants preserve the trace against
the level `T j`: they are the conditional expectations of the tower. -/
theorem tr_lattice_condR_mul (hJ : IsJonesTower N M T e tr) (i j : ℕ)
    (x : (lattice hJ).alg i (j + 1)) {z : B} (hz : z ∈ T j) :
    tr ((((lattice hJ).condR i j x : relativeCommutantUnion T) : B) * z) =
      tr (((x : relativeCommutantUnion T) : B) * z) :=
  tr_cexp_mul hJ.isAlgebraic (mem_of_mem_relativeCommutant (mem_latticeAlg.1 x.2)) hz

/-- The vertical expectations of the lattice of relative commutants are
`x ↦ τ • ∑ k, a k * x * b k`, for any dual bases `a`, `b` of `T (i + 1)` over `T i`. -/
theorem lattice_condL (hJ : IsJonesTower N M T e tr) {i n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPairAt T e i a b) (j : ℕ) (x : (lattice hJ).alg i j) :
    (((lattice hJ).condL i j x : relativeCommutantUnion T) : B) =
      tr (e 1) • ∑ k, a k * ((x : relativeCommutantUnion T) : B) * b k :=
  lexp_apply hJ.isAlgebraic hab (mem_relativeCommutant_iff.1 (mem_latticeAlg.1 x.2)).2

/-- **The lattice of relative commutants of a Jones tower is standard**: `(T i)' ∩ T j` commutes
with `(T k)' ∩ T l` for `i ≤ j ≤ k ≤ l`. -/
theorem lattice_isStandard (hJ : IsJonesTower N M T e tr) : (lattice hJ).IsStandard :=
  fun _ _ _ _ hjk _ _ x hx _ hy =>
    Subtype.ext ((mem_relativeCommutant_iff.1 (mem_latticeAlg.1 hy)).2 (x : B)
      (hJ.isAlgebraic.mono_le hjk (mem_of_mem_relativeCommutant (mem_latticeAlg.1 hx))))

/-- The modulus of the lattice of relative commutants is the square root of the index. -/
theorem lattice_modulus_sq (hJ : IsJonesTower N M T e tr) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((lattice hJ).modulus ^ 2) := by
  obtain ⟨r, hr, hr'⟩ := hJ.isAlgebraic.exists_tau_pos
  rw [hJ.jonesIndex_eq]
  show ENNReal.ofReal (tr (e 1)).re⁻¹ = ENNReal.ofReal (latticeModulus e tr ^ 2)
  unfold latticeModulus
  rw [hr', Complex.ofReal_re, inv_pow, Real.sq_sqrt hr.le]

end Tower

end Subfactor
