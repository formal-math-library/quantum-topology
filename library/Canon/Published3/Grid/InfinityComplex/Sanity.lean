/-
Tests for the complex `CFK^∞` of a grid diagram and the invariant `Υ`.
-/
import Canon.Published3.Grid.InfinityComplex
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Grid.TrefoilFive
import Canon.Lemmas.Grid.UnknotTwo

/-!
# Tests for the complex `CFK^∞` of a grid diagram

Every element of the complex is an element of the grid complex `C⁻(G)` divided by a power of the
product of the variables, and the division respects the differentials.  The homology has exactly one
nonzero class in Maslov grading zero, and there is a least half-plane `(t / 2) j + (1 - t / 2) i ≤
ν` with a representative of this class, so that `Υ(t) = -2 ν(t)`.  For the unknot `Υ(t) = 0` for all
`t`, and for the left-handed trefoil `Υ(t) = 2 - t` for `1 ≤ t`.
-/

namespace Published3

namespace Grid

namespace InfinityComplexSanity

open MvPolynomial

variable {n : ℕ} (G : Grid.Diagram n)

/-! ### The grid complex inside `CFK^∞` -/

/-- The grid complex `C⁻(G)` inside `CFK^∞(G)`, divided by `(U₁ ⋯ Uₙ)^N`. -/
noncomputable def divide (n N : ℕ) : (Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[ZMod 2]
    (Grid.State n × (Fin n → ℤ) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      (fun g : Grid.State n × (Fin n → ℕ) => (g.1, fun i => (g.2 i : ℤ) - N)) ∘ₗ
    (Grid.monomialEquiv n (ZMod 2)).symm.toLinearMap

theorem divide_single (N : ℕ) (x : Grid.State n) (m : Fin n → ℕ) (a : ZMod 2) :
    divide n N (Finsupp.single x (monomial (Finsupp.equivFunOnFinite.symm m) a)) =
      Finsupp.single (x, fun i => (m i : ℤ) - N) a := by
  rw [divide, LinearMap.comp_apply, ← Grid.monomialEquiv_single, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The division commutes with the differentials. -/
theorem infinityDifferential_divide (N : ℕ) (c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) :
    infinityDifferential G (divide n N c) =
      divide n N (G.differential (ZMod 2) (fun _ => 1) c) := by
  obtain ⟨v, rfl⟩ := (Grid.monomialEquiv n (ZMod 2)).surjective c
  rw [← G.monomialEquiv_rectOp]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g a =>
    obtain ⟨x, m⟩ := g
    rw [G.rectOp_empty_single]
    simp only [divide, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum,
      infinityDifferential, Finsupp.linearCombination_single, Finset.smul_sum, Finsupp.smul_single,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    have h : 0 ≤ r.rect.chain (i, G.O i) := by
      unfold Grid.RectB.chain
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Grid.Diagram.chainExponent, Nat.cast_add, Int.toNat_of_nonneg h]
    ring

/-- A larger power of `U₁ ⋯ Uₙ` can be used. -/
theorem divide_prod_pow_smul (N k : ℕ) (c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) :
    divide n (N + k) ((∏ i, X i ^ k : MvPolynomial (Fin n) (ZMod 2)) • c) = divide n N c := by
  obtain ⟨v, rfl⟩ := (Grid.monomialEquiv n (ZMod 2)).surjective c
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | single g a =>
    obtain ⟨x, m⟩ := g
    have h : (Finsupp.equivFunOnFinite.symm (fun _ => k) + Finsupp.equivFunOnFinite.symm m :
        Fin n →₀ ℕ) = Finsupp.equivFunOnFinite.symm ((fun _ => k) + m) := by
      ext
      simp
    rw [Grid.prod_X_pow_eq_monomial_fun (ZMod 2) fun _ => k, Grid.monomialEquiv_single,
      Finsupp.smul_single, smul_eq_mul, monomial_mul, one_mul, h, divide_single, divide_single]
    congr 2
    funext i
    simp only [Pi.add_apply, Nat.cast_add]
    ring

/-- Every element of `CFK^∞(G)` is an element of the grid complex, divided by a power of the
product of the variables. -/
theorem exists_divide (z : Grid.State n × (Fin n → ℤ) →₀ ZMod 2) :
    ∃ N c, divide n N c = z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨N, c, rfl⟩ := ha
    obtain ⟨M, d, rfl⟩ := hb
    refine ⟨N + M, (∏ i, X i ^ M : MvPolynomial (Fin n) (ZMod 2)) • c +
      (∏ i, X i ^ N : MvPolynomial (Fin n) (ZMod 2)) • d, ?_⟩
    rw [map_add, divide_prod_pow_smul, add_comm N M, divide_prod_pow_smul]
  | single g a =>
    obtain ⟨x, m⟩ := g
    refine ⟨∑ i, (m i).natAbs, Finsupp.single x (monomial (Finsupp.equivFunOnFinite.symm
      fun i => (m i + ∑ j, (m j).natAbs).toNat) a), ?_⟩
    rw [divide_single]
    congr 2
    funext i
    have h : (m i).natAbs ≤ ∑ j, (m j).natAbs :=
      Finset.single_le_sum (f := fun j => (m j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega

/-- The square of the differential is zero. -/
theorem infinityDifferential_infinityDifferential (z : Grid.State n × (Fin n → ℤ) →₀ ZMod 2) :
    infinityDifferential G (infinityDifferential G z) = 0 := by
  obtain ⟨N, c, rfl⟩ := exists_divide z
  rw [infinityDifferential_divide, infinityDifferential_divide, G.differential_differential_two,
    map_zero]

/-! ### The class in Maslov grading zero -/

/-- The elements of `CFK^∞(G)` of Maslov grading zero. -/
noncomputable abbrev gradingZero : Submodule (ZMod 2) (Grid.State n × (Fin n → ℤ) →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {g | G.maslov g.1 - 2 * ∑ i, g.2 i = 0}

theorem divide_apply (N : ℕ) (c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2))
    (x : Grid.State n) (a : Fin n →₀ ℕ) :
    divide n N c (x, fun i => (a i : ℤ) - N) = coeff a (c x) := by
  obtain ⟨v, rfl⟩ := (Grid.monomialEquiv n (ZMod 2)).surjective c
  have h : Function.Injective
      fun g : Grid.State n × (Fin n → ℕ) => (g.1, fun i => (g.2 i : ℤ) - N) := by
    rintro ⟨x, m⟩ ⟨y, m'⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exact Prod.ext rfl (funext fun i => by simpa using congrFun h i)
  rw [Grid.Diagram.coeff_monomialEquiv, divide, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply h v (x, ⇑a)

theorem divide_injective (N : ℕ) : Function.Injective (divide n N) := fun c d h => by
  ext x a
  rw [← divide_apply N, h, divide_apply]

theorem mem_maslovPiece_of_divide {N : ℕ} {c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)}
    (h : divide n N c ∈ gradingZero G) : c ∈ G.maslovPiece (ZMod 2) (-(2 * (n * N))) := by
  rw [G.mem_maslovPiece_iff]
  intro x a ha
  have := h (Finsupp.mem_support_iff.2 ((divide_apply N c x a).trans_ne (mem_support_iff.1 ha)))
  simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem divide_zero_mem {c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)}
    (h : c ∈ G.maslovPiece (ZMod 2) 0) : divide n 0 c ∈ gradingZero G := by
  classical
  intro g hg
  obtain ⟨⟨x, m⟩, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  have h0 := (G.mem_maslovPiece_iff.1 h) x (Finsupp.equivFunOnFinite.symm m) (mem_support_iff.2 ?_)
  · simpa using h0
  · rw [Finsupp.mem_support_iff] at hv
    rwa [← (Grid.monomialEquiv n (ZMod 2)).apply_symm_apply c, Grid.Diagram.coeff_monomialEquiv]

/-- The homology of `CFK^∞(G)` has a nonzero class in Maslov grading zero. -/
theorem exists_class {m : ℕ} (G : Grid.Diagram (m + 2)) : ∃ z ∈ gradingZero G,
    infinityDifferential G z = 0 ∧ z ∉ LinearMap.range (infinityDifferential G) := by
  obtain ⟨c, hc, hdc, h1⟩ := G.exists_cycle_topCoeff_eq_one
  refine ⟨divide _ 0 c, divide_zero_mem G hc, by rw [infinityDifferential_divide, hdc, map_zero],
    ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨N, b, rfl⟩ := exists_divide b
  rw [infinityDifferential_divide, ← divide_prod_pow_smul 0 N, zero_add] at hb
  have h (s : Finset (Fin (m + 2))) :
      (∏ i ∈ s, X i ^ N : MvPolynomial (Fin (m + 2)) (ZMod 2)) • c ∈
        LinearMap.range (G.differential (ZMod 2) fun _ => 1) →
      c ∈ LinearMap.range (G.differential (ZMod 2) fun _ => 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_smul]
      exact fun h => ih (G.mem_range_differential_of_X_pow_smul a N
        (by rw [map_smul, hdc, smul_zero]) h)
  obtain ⟨b', hb'⟩ := h Finset.univ ⟨b, divide_injective N hb⟩
  rw [← hb', G.topCoeff_differential] at h1
  exact zero_ne_one h1

/-- It is the only one. -/
theorem sub_mem_range {m : ℕ} (G : Grid.Diagram (m + 2))
    {z z' : Grid.State (m + 2) × (Fin (m + 2) → ℤ) →₀ ZMod 2} (hz : z ∈ gradingZero G)
    (hz' : z' ∈ gradingZero G) (hd : infinityDifferential G z = 0)
    (hd' : infinityDifferential G z' = 0) (hn : z ∉ LinearMap.range (infinityDifferential G))
    (hn' : z' ∉ LinearMap.range (infinityDifferential G)) :
    z - z' ∈ LinearMap.range (infinityDifferential G) := by
  obtain ⟨N, c, c', rfl, rfl⟩ : ∃ N c c', divide _ N c = z ∧ divide _ N c' = z' := by
    obtain ⟨N, c, rfl⟩ := exists_divide z
    obtain ⟨M, d, rfl⟩ := exists_divide z'
    exact ⟨N + M, _, _, divide_prod_pow_smul N M c, add_comm M N ▸ divide_prod_pow_smul M N d⟩
  rw [infinityDifferential_divide] at hd hd'
  obtain ⟨-, b, hb⟩ := G.sub_mem_range_differential (mem_maslovPiece_of_divide G hz)
    (mem_maslovPiece_of_divide G hz') (divide_injective N (hd.trans (map_zero _).symm))
    (divide_injective N (hd'.trans (map_zero _).symm))
    (fun ⟨b, hb⟩ => hn ⟨divide _ N b, by rw [infinityDifferential_divide, hb]⟩)
    (fun ⟨b, hb⟩ => hn' ⟨divide _ N b, by rw [infinityDifferential_divide, hb]⟩)
  exact ⟨divide _ N b, by rw [infinityDifferential_divide, hb, map_sub]⟩

/-! ### The half-planes -/

/-- For `t = 0` the level is the algebraic filtration level, for `t = 2` the Alexander filtration
level.  The variables lower both. -/
theorem halfPlaneLevel_zero_two (x : Grid.State n) (m : Fin n → ℤ) :
    halfPlaneLevel G 0 (x, m) = -∑ i, (m i : ℝ) ∧
      halfPlaneLevel G 2 (x, m) = (∑ c, G.alexander x c : ℚ) - ∑ i, (m i : ℝ) := by
  simp [halfPlaneLevel]

/-- In Maslov grading zero the level of a monomial depends on its grid state alone. -/
theorem halfPlaneLevel_eq (t : ℝ) {g : Grid.State n × (Fin n → ℤ)}
    (h : G.maslov g.1 - 2 * ∑ i, g.2 i = 0) :
    halfPlaneLevel G t g = t / 2 * (∑ c, G.alexander g.1 c : ℚ) - G.maslov g.1 / 2 := by
  have h' : (G.maslov g.1 : ℝ) = 2 * (∑ i, g.2 i : ℤ) := by
    exact_mod_cast sub_eq_zero.1 h
  rw [halfPlaneLevel, h']
  ring

/-- A larger half-plane contains the representatives of a smaller one. -/
theorem IsRepresentedBelow.mono {G : Grid.Diagram n} {t s s' : ℝ} (h : IsRepresentedBelow G t s)
    (hs : s ≤ s') : IsRepresentedBelow G t s' := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, fun g hg => ⟨(hc hg).1, (hc hg).2.trans hs⟩, h⟩

/-- There is a least half-plane with a representative. -/
theorem exists_isRepresentedBelow_iff {m : ℕ} (G : Grid.Diagram (m + 2)) (t : ℝ) :
    ∃ ν, ∀ s, IsRepresentedBelow G t s ↔ ν ≤ s := by
  set V : Grid.State (m + 2) → ℝ := fun x =>
    t / 2 * (∑ c, G.alexander x c : ℚ) - G.maslov x / 2
  have hV {s : ℝ} (h : IsRepresentedBelow G t s) : ∃ x, V x ≤ s ∧ IsRepresentedBelow G t (V x) := by
    obtain ⟨c, hc, hd, hn⟩ := h
    obtain ⟨g, hg, hmax⟩ := c.support.exists_max_image (fun g => V g.1)
      (Finsupp.support_nonempty_iff.2 fun h => hn (h ▸ zero_mem _))
    refine ⟨g.1, ?_, c, fun g' hg' => ⟨(hc hg').1, ?_⟩, hd, hn⟩
    · exact (halfPlaneLevel_eq G t (hc hg).1).symm.trans_le (hc hg).2
    · exact (halfPlaneLevel_eq G t (hc hg').1).trans_le (hmax g' hg')
  obtain ⟨z, hz, hdz, hnz⟩ := exists_class G
  obtain ⟨y, -, hy⟩ := Finset.univ.exists_max_image V ⟨1, Finset.mem_univ _⟩
  have hy' : IsRepresentedBelow G t (V y) := ⟨z, fun g hg => ⟨hz hg,
    (halfPlaneLevel_eq G t (hz hg)).trans_le (hy g.1 (Finset.mem_univ _))⟩, hdz, hnz⟩
  obtain ⟨x, hx, hmin⟩ := (Set.toFinite {x | IsRepresentedBelow G t (V x)}).exists_minimalFor V _
    ⟨y, hy'⟩
  refine ⟨V x, fun s => ⟨fun h => ?_, fun h => IsRepresentedBelow.mono hx h⟩⟩
  obtain ⟨x', h1, h2⟩ := hV h
  exact ((le_total (V x') (V x)).elim (hmin h2) id).trans h1

/-- If `ν` is the least level of a half-plane with a representative, then `Υ(t) = -2 ν`. -/
theorem upsilon_eq_of_iff {G : Grid.Diagram n} {t ν : ℝ}
    (h : ∀ s, IsRepresentedBelow G t s ↔ ν ≤ s) : upsilon G t = -2 * ν := by
  rw [upsilon, show {s | IsRepresentedBelow G t s} = Set.Ici ν from Set.ext h, csInf_Ici]

/-- The half-planes with a representative are those of level at least `-Υ(t) / 2`. -/
theorem isRepresentedBelow_iff_upsilon {m : ℕ} (G : Grid.Diagram (m + 2)) (t s : ℝ) :
    IsRepresentedBelow G t s ↔ -upsilon G t / 2 ≤ s := by
  obtain ⟨ν, h⟩ := exists_isRepresentedBelow_iff G t
  rw [h, upsilon_eq_of_iff h]
  ring_nf

/-! ### Values -/

/-- The monomial at the end of the rectangle that starts at the monomial `g` and has its left side
on the vertical circle `a` and its right side on `b`. -/
def target (g : Grid.State n × (Fin n → ℤ)) (a b : Fin n) : Grid.State n × (Fin n → ℤ) :=
  (g.1 * Equiv.swap a b, g.2 + fun i =>
    if Grid.InArc a b i ∧ Grid.InArc (g.1 a) (g.1 b) (G.O i) then 1 else 0)

/-- The differential of a monomial, as a sum over pairs of columns. -/
theorem infinityDifferential_single (g : Grid.State n × (Fin n → ℤ)) :
    infinityDifferential G (Finsupp.single g 1) = ∑ a, ∑ b, if a ≠ b ∧
      (∀ i, Grid.InOpenArc a b i → ¬ Grid.InOpenArc (g.1 a) (g.1 b) (g.1 i))
      then Finsupp.single (target G g a b) 1 else 0 := by
  rw [infinityDifferential, Finsupp.linearCombination_single, one_smul]
  have := Grid.EmptyRectB.sum_filter_src g.1 (fun _ => True)
    (fun r => (Finsupp.single (r.tgt, g.2 + fun i => r.rect.chain (i, G.O i)) 1 :
      Grid.State n × (Fin n → ℤ) →₀ ZMod 2)) (fun _ _ => True)
    (fun a b => Finsupp.single (target G g a b) 1) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ => rfl)
  simpa only [and_true] using this

/-- On the diagram of the unknot of grid number two, the two rectangles from the state `1` contain
one `O` each, and the two rectangles from the other state cancel. -/
theorem infinityDifferential_unknot (m : Fin 2 → ℤ) :
    infinityDifferential Grid.Diagram.unknotTwo (Finsupp.single (1, m) 1) =
        Finsupp.single (Equiv.swap 0 1, m + Pi.single 0 1) 1 +
          Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) 1 ∧
      infinityDifferential Grid.Diagram.unknotTwo (Finsupp.single (Equiv.swap 0 1, m) 1) = 0 := by
  have h : ∀ (x : Grid.State 2) (a b : Fin 2), (a ≠ b ∧
      ∀ i, Grid.InOpenArc a b i → ¬ Grid.InOpenArc (x a) (x b) (x i)) ↔ a ≠ b := by decide
  have h1 : ∀ a b : Fin 2, a ≠ b → (1 : Grid.State 2) * Equiv.swap a b = Equiv.swap 0 1 ∧
      (Equiv.swap 0 1 : Grid.State 2) * Equiv.swap a b = 1 := by decide
  have h2 : ∀ a b : Fin 2, a ≠ b → (fun i => if Grid.InArc a b i ∧ Grid.InArc a b i then 1 else 0) =
        (Pi.single a 1 : Fin 2 → ℤ) ∧
      (fun i => if Grid.InArc a b i ∧ Grid.InArc (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) i
        then 1 else 0) = (0 : Fin 2 → ℤ) := by decide
  have ht (a b : Fin 2) (hab : a ≠ b) :
      target Grid.Diagram.unknotTwo (1, m) a b = (Equiv.swap 0 1, m + Pi.single a 1) :=
    Prod.ext (h1 a b hab).1 (congrArg (m + ·) (h2 a b hab).1)
  have ht' (a b : Fin 2) (hab : a ≠ b) :
      target Grid.Diagram.unknotTwo (Equiv.swap 0 1, m) a b = (1, m) :=
    Prod.ext (h1 a b hab).2 ((congrArg (m + ·) (h2 a b hab).2).trans (add_zero m))
  rw [infinityDifferential_single, infinityDifferential_single]
  simp only [h, Fin.sum_univ_two]
  simp [ht, ht', ← Finsupp.single_add, CharTwo.add_self_eq_zero (1 : ZMod 2)]

/-- The sum of the monomials in a finite set. -/
noncomputable def sumOf (L : Finset (Grid.State n × (Fin n → ℤ))) :
    Grid.State n × (Fin n → ℤ) →₀ ZMod 2 :=
  ∑ g ∈ L, Finsupp.single g 1

/-- The pairs of columns of the empty rectangles that start at a state in the set `L`. -/
def terms (L : Finset (Grid.State n × (Fin n → ℤ))) :
    Finset ((Grid.State n × (Fin n → ℤ)) × Fin n × Fin n) :=
  (L ×ˢ Finset.univ).filter fun p => p.2.1 ≠ p.2.2 ∧
    ∀ i, Grid.InOpenArc p.2.1 p.2.2 i → ¬ Grid.InOpenArc (p.1.1 p.2.1) (p.1.1 p.2.2) (p.1.1 i)

/-- The differential of a sum of monomials, in terms of pairs of columns. -/
theorem infinityDifferential_sumOf (L : Finset (Grid.State n × (Fin n → ℤ))) :
    infinityDifferential G (sumOf L) =
      ∑ p ∈ terms L, Finsupp.single (target G p.1 p.2.1 p.2.2) 1 := by
  rw [sumOf, map_sum, terms, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [infinityDifferential_single, Fintype.sum_prod_type]

/-- A sum of monomials in which every monomial appears an even number of times is zero. -/
theorem sum_single_eq_zero {ι α : Type*} [DecidableEq α] (J : Finset ι) (f : ι → α)
    (h : ∀ j ∈ J, Even (J.filter fun i => f i = f j).card) :
    ∑ j ∈ J, Finsupp.single (f j) (1 : ZMod 2) = 0 := by
  ext a
  rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
  simp only [Finsupp.single_apply, Finset.sum_boole]
  by_cases ha : ∃ j ∈ J, f j = a
  · obtain ⟨j, hj, rfl⟩ := ha
    exact (ZMod.natCast_eq_zero_iff_even).2 (h j hj)
  · rw [Finset.filter_false_of_mem fun j hj hja => ha ⟨j, hj, hja⟩]
    simp

/-- The coefficients of the monomials of the state `x`, added up. -/
noncomputable def total (x : Grid.State n) :
    (Grid.State n × (Fin n → ℤ) →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun g => if g.1 = x then 1 else 0

/-- When an even number of empty rectangles leads from every state to `x`, the coefficients of the
monomials of `x` in a boundary add up to zero. -/
theorem total_infinityDifferential (x : Grid.State n)
    (hx : ∀ y : Grid.State n, Even (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧
      (∀ i, Grid.InOpenArc p.1 p.2 i → ¬ Grid.InOpenArc (y p.1) (y p.2) (y i)) ∧
        y * Equiv.swap p.1 p.2 = x).card) (b : Grid.State n × (Fin n → ℤ) →₀ ZMod 2) :
    total x (infinityDifferential G b) = 0 := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single g a =>
    have := Grid.EmptyRectB.sum_filter_src g.1 (fun r => r.tgt = x) (fun _ => (1 : ZMod 2))
      (fun a b => g.1 * Equiv.swap a b = x) (fun _ _ => 1) (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ => rfl)
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_one, nsmul_one, (ZMod.natCast_eq_zero_iff_even).2 (hx g.1)] at this
    rw [infinityDifferential, Finsupp.linearCombination_single, map_smul, map_sum]
    simp only [total, Finsupp.linearCombination_single, one_smul, Finset.sum_boole,
      Finset.filter_filter]
    rw [this, smul_zero]

/-- A representative of the class in which no monomial has a level above that of the monomials of
`x`, for a state `x` as in `total_infinityDifferential` that appears in it an odd number of times,
gives the value of `ν`. -/
theorem isRepresentedBelow_iff {m : ℕ} (G : Grid.Diagram (m + 2)) (x : Grid.State (m + 2))
    (hx : ∀ y : Grid.State (m + 2), Even (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) =>
      p.1 ≠ p.2 ∧ (∀ i, Grid.InOpenArc p.1 p.2 i → ¬ Grid.InOpenArc (y p.1) (y p.2) (y i)) ∧
        y * Equiv.swap p.1 p.2 = x).card)
    (L : Finset (Grid.State (m + 2) × (Fin (m + 2) → ℤ)))
    (hL : ∀ g ∈ L, G.maslov g.1 - 2 * ∑ i, g.2 i = 0)
    (hd : ∀ p ∈ terms L, Even ((terms L).filter fun q =>
      target G q.1 q.2.1 q.2.2 = target G p.1 p.2.1 p.2.2).card)
    (h1 : Odd (L.filter fun g => g.1 = x).card) {t v : ℝ}
    (hv : t / 2 * (∑ c, G.alexander x c : ℚ) - G.maslov x / 2 = v)
    (ht : ∀ g ∈ L, t / 2 * (∑ c, G.alexander g.1 c : ℚ) - G.maslov g.1 / 2 ≤ v) (s : ℝ) :
    IsRepresentedBelow G t s ↔ v ≤ s := by
  have hsupp {g} (hg : g ∈ (sumOf L).support) : g ∈ L := by
    by_contra h
    refine Finsupp.mem_support_iff.1 hg ?_
    rw [sumOf, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun g' hg' => Finsupp.single_eq_of_ne fun h' => h (h' ▸ hg')
  have hz : sumOf L ∈ gradingZero G := fun g hg => hL g (hsupp hg)
  have hdz : infinityDifferential G (sumOf L) = 0 := by
    rw [infinityDifferential_sumOf, sum_single_eq_zero _ _ hd]
  have htot : total x (sumOf L) = 1 := by
    rw [sumOf, map_sum]
    simp only [total, Finsupp.linearCombination_single, one_smul, Finset.sum_boole]
    exact (ZMod.natCast_eq_one_iff_odd).2 h1
  have hn : sumOf L ∉ LinearMap.range (infinityDifferential G) := by
    rintro ⟨b, hb⟩
    rw [← hb, total_infinityDifferential G x hx] at htot
    exact zero_ne_one htot
  constructor
  · rintro ⟨c, hc, hdc, hnc⟩
    obtain ⟨b, hb⟩ := sub_mem_range G (fun g hg => (hc hg).1) hz hdc hdz hnc hn
    have hc1 : total x c = 1 := by
      rw [← sub_add_cancel c (sumOf L), ← hb, map_add, total_infinityDifferential G x hx, htot,
        zero_add]
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ c.support, g.1 = x := by
      by_contra! h
      rw [total, Finsupp.linearCombination_apply, Finsupp.sum,
        Finset.sum_eq_zero fun g hg => by rw [if_neg (h g hg), smul_zero]] at hc1
      exact zero_ne_one hc1
    exact hv ▸ (halfPlaneLevel_eq G t (hc hg).1).symm.trans_le (hc hg).2
  · intro h
    exact ⟨sumOf L, fun g hg => ⟨hz hg, (halfPlaneLevel_eq G t (hz hg)).trans_le
      ((ht g (hsupp hg)).trans h)⟩, hdz, hn⟩

/-- **The unknot**: `ν(t) = 0` for all `t`, so `Υ = 0`. -/
theorem isRepresentedBelow_unknot (t s : ℝ) :
    IsRepresentedBelow Grid.Diagram.unknotTwo t s ↔ 0 ≤ s := by
  refine isRepresentedBelow_iff Grid.Diagram.unknotTwo (Equiv.swap 0 1) (by decide)
    {(Equiv.swap 0 1, 0)} ?_ (by decide) (by decide) ?_ ?_ s
  · simp [Grid.Diagram.unknotTwo_maslov_swap]
  · simp [Grid.Diagram.unknotTwo_maslov_swap, Grid.Diagram.unknotTwo_alexander_swap]
  · simp [Grid.Diagram.unknotTwo_maslov_swap, Grid.Diagram.unknotTwo_alexander_swap]

/-- A representative of the class of the trefoil. -/
def trefoilCycle : Finset (Grid.State 5 × (Fin 5 → ℤ)) :=
  {(finRotate 5 ^ 2, ![1, 0, 0, 0, 0]), (finRotate 5 ^ 3, ![1, 0, 0, 0, 0]), (finRotate 5, 0),
    (finRotate 5 ^ 4, 0), (⟨![2, 3, 1, 4, 0], ![4, 2, 0, 1, 3], by decide, by decide⟩, 0),
    (⟨![3, 2, 4, 1, 0], ![4, 3, 1, 0, 2], by decide, by decide⟩, 0),
    (⟨![3, 4, 1, 2, 0], ![4, 2, 3, 0, 1], by decide, by decide⟩, 0),
    (⟨![4, 2, 0, 1, 3], ![2, 3, 1, 4, 0], by decide, by decide⟩, 0),
    (⟨![4, 2, 3, 0, 1], ![3, 4, 1, 2, 0], by decide, by decide⟩, 0),
    (⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩, 0)}

/-- **The left-handed trefoil**: `ν(t) = t / 2 - 1` for `1 ≤ t ≤ 2`, so `Υ(t) = 2 - t` there. -/
theorem isRepresentedBelow_trefoil {t : ℝ} (h1 : 1 ≤ t) (s : ℝ) :
    IsRepresentedBelow Grid.Diagram.trefoilFive t s ↔ t / 2 - 1 ≤ s := by
  refine isRepresentedBelow_iff Grid.Diagram.trefoilFive (finRotate 5 ^ 2) (by decide +kernel)
    trefoilCycle (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (fun g hg => ?_) s
  · have h : ∑ c, Grid.Diagram.trefoilFive.alexander (finRotate 5 ^ 2) c = 1 ∧
        Grid.Diagram.trefoilFive.maslov (finRotate 5 ^ 2) = 2 := by decide +kernel
    rw [h.1, h.2]
    norm_num
  · have h : ∀ g ∈ trefoilCycle,
        ∑ c, Grid.Diagram.trefoilFive.alexander g.1 c ≤ 1 ∧
            Grid.Diagram.trefoilFive.maslov g.1 = 2 ∨
          ∑ c, Grid.Diagram.trefoilFive.alexander g.1 c ≤ -1 ∧
            Grid.Diagram.trefoilFive.maslov g.1 = 0 := by
      decide +kernel
    rcases h g hg with ⟨hA, hM⟩ | ⟨hA, hM⟩
    all_goals
      have hA' := Rat.cast_le (K := ℝ).2 hA
      rw [hM]
      push_cast at hA' ⊢
      nlinarith

/-- **The unknot**: `Υ(t) = 0` for all `t`. -/
theorem upsilon_unknot (t : ℝ) : upsilon Grid.Diagram.unknotTwo t = 0 := by
  rw [upsilon_eq_of_iff (isRepresentedBelow_unknot t), mul_zero]

/-- **The left-handed trefoil**: `Υ(t) = 2 - t` for `1 ≤ t`. -/
theorem upsilon_trefoil {t : ℝ} (h1 : 1 ≤ t) : upsilon Grid.Diagram.trefoilFive t = 2 - t := by
  rw [upsilon_eq_of_iff (isRepresentedBelow_trefoil h1)]
  ring

end InfinityComplexSanity

end Grid

end Published3
