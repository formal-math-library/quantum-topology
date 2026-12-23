/-
Tests for the dual filtration.
-/
import Canon.Topology.Knot.Khovanov.DualFiltration
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod

/-!
# Tests for `CochainComplex.FiniteFiltration.dualFiltration`

* the source's formula: `x ∈ C*_{-i}` if and only if `⟨x, y⟩ = 0` for every `y ∈ C_i`;
* the ends: `C_0 = C` gives `C*_0 = 0`, and `C_n = 0` gives `C*_{-n} = C*`; the levels grow,
  `C*_{-i} ⊆ C*_{-(i+1)}`;
* over a field, in finite dimension, `dim C*_{-i} = dim C - dim C_i` in each degree;
* an example: for `ℤ × ℤ` with `C_0 = ℤ × ℤ ⊃ C_1 = ℤ × 0 ⊃ C_2 = 0`, the dual filtration is
  `C*_0 = 0`, `C*_{-1}` holds the second coordinate and not the first, and `C*_{-2}` is
  everything;
* the levels are subcomplexes for the transposed differential, `⟨d* x, y⟩ = ⟨x, d y⟩`; an example
  with a nonzero differential, `ℤ → ℤ` multiplication by `2`, where the transposed differential
  carries a functional outside `C*_{-1}` to one inside.
-/

namespace DualFiltrationSanity

open CategoryTheory CochainComplex

universe u

section General

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℤ}
  (F : K.FiniteFiltration)

/-- The evaluation pairing `⟨x, y⟩` between the dual complex and the complex. -/
def pairing {n : ℤ} (x : K.linearDual.X n) (y : K.X (-n)) : R :=
  letI φ : Module.Dual R (K.X (-n)) := x
  φ y

/-- The source's formula: `x` lies in `C*_{-i}` if and only if `⟨x, y⟩ = 0` for all `y ∈ C_i`. -/
theorem mem_dualFiltration_neg_iff (i n : ℤ) (x : K.linearDual.X n) :
    x ∈ F.dualFiltration.F (-i) n ↔ ∀ y ∈ F.F i (-n), pairing x y = 0 := by
  change x ∈ (F.F (- -i) (-n)).dualAnnihilator ↔ _
  rw [neg_neg]
  exact Submodule.mem_dualAnnihilator x

/-- If `C_0 = C` then `C*_0 = 0`. -/
theorem dualFiltration_zero_eq_bot (h : ∀ m, F.F 0 m = ⊤) (n : ℤ) :
    F.dualFiltration.F 0 n = ⊥ := by
  change (F.F (-0) (-n)).dualAnnihilator = ⊥
  rw [neg_zero, h, Submodule.dualAnnihilator_top]

/-- If `C_b = 0` then `C*_{-b} = C*`. -/
theorem dualFiltration_neg_eq_top (b : ℤ) (h : ∀ m, F.F b m = ⊥) (n : ℤ) :
    F.dualFiltration.F (-b) n = ⊤ := by
  change (F.F (- -b) (-n)).dualAnnihilator = ⊤
  rw [neg_neg, h, Submodule.dualAnnihilator_bot]

/-- The levels grow as the index goes down: `C*_{-i} ⊆ C*_{-(i+1)}`. -/
theorem dualFiltration_neg_le (i n : ℤ) :
    F.dualFiltration.F (-i) n ≤ F.dualFiltration.F (-(i + 1)) n :=
  F.dualFiltration.antitone n (by omega)

/-- The levels of the dual filtration are subcomplexes for the transposed differential `d*`:
for `x ∈ C*_{-i}`, `⟨d* x, y⟩ = ⟨x, d y⟩` for every `y`, and this vanishes for `y ∈ C_i`, since
`d y ∈ C_i`. -/
theorem pairing_d_of_mem_dualFiltration (i n m : ℤ) (x : K.linearDual.X n)
    (hx : x ∈ F.dualFiltration.F (-i) n) (y : K.X (-m)) :
    pairing ((K.linearDual.d n m).hom x) y = pairing x ((K.d (-m) (-n)).hom y) ∧
      (y ∈ F.F i (-m) → pairing ((K.linearDual.d n m).hom x) y = 0) :=
  ⟨rfl, fun hy => (mem_dualFiltration_neg_iff F i m _).1 (F.dualFiltration.d_mem _ _ _ x hx) y hy⟩

end General

/-- Over a field, in finite dimension: `dim C_i + dim C*_{-i} = dim C` in each degree. -/
theorem finrank_add_finrank_dualFiltration {k : Type u} [Field k]
    {K : CochainComplex (ModuleCat.{u} k) ℤ} (F : K.FiniteFiltration) (i n : ℤ)
    [FiniteDimensional k (K.X (-n))] :
    Module.finrank k (F.F i (-n)) + Module.finrank k (F.dualFiltration.F (-i) n) =
      Module.finrank k (K.X (-n)) := by
  change Module.finrank k (F.F i (-n)) +
    Module.finrank k ((F.F (- -i) (-n)).dualAnnihilator) = _
  rw [neg_neg]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

/-! ### An example -/

/-- The complex with `ℤ × ℤ` in every degree and zero differentials. -/
def pairComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ (ℤ × ℤ)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- The submodules `C_i` of `ℤ × ℤ`: everything for `i ≤ 0`, the first factor `ℤ × 0` for
`i = 1`, and zero for `i ≥ 2`. -/
def level (i : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {p | (1 ≤ i → p.2 = 0) ∧ (2 ≤ i → p.1 = 0)}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun h => by simp [h1 h, h3 h], fun h => by simp [h2 h, h4 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨fun h => by simp [h1 h], fun h => by simp [h2 h]⟩

/-- The filtration `ℤ × ℤ = C_0 ⊃ C_1 = ℤ × 0 ⊃ C_2 = 0` of `pairComplex`, the same in every
degree. -/
def pairFiltration : pairComplex.FiniteFiltration where
  F i _ := level i
  antitone _ _ _ hij _ hp := ⟨fun h => hp.1 (h.trans hij), fun h => hp.2 (h.trans hij)⟩
  d_mem _ _ _ _ _ := Submodule.zero_mem _
  exists_eq_top := ⟨0, fun _ => eq_top_iff.mpr fun _ _ => ⟨fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩⟩
  exists_eq_bot := ⟨2, fun _ => eq_bot_iff.mpr fun p hp =>
    (Submodule.mem_bot ℤ).mpr (Prod.ext (hp.2 le_rfl) (hp.1 (by decide)))⟩

/-- The first coordinate, as an element of the dual complex in degree `n`. -/
def firstCoordinate (n : ℤ) : pairComplex.linearDual.X n :=
  (LinearMap.fst ℤ ℤ ℤ : Module.Dual ℤ (ℤ × ℤ))

/-- The second coordinate, as an element of the dual complex in degree `n`. -/
def secondCoordinate (n : ℤ) : pairComplex.linearDual.X n :=
  (LinearMap.snd ℤ ℤ ℤ : Module.Dual ℤ (ℤ × ℤ))

/-- In the example `C*_0 = 0`. -/
theorem pairFiltration_dualFiltration_zero (n : ℤ) : pairFiltration.dualFiltration.F 0 n = ⊥ :=
  dualFiltration_zero_eq_bot pairFiltration
    (fun _ => eq_top_iff.mpr fun _ _ => ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩) n

/-- In the example the second coordinate lies in `C*_{-1}`: it vanishes on `C_1 = ℤ × 0`. -/
theorem secondCoordinate_mem (n : ℤ) :
    secondCoordinate n ∈ pairFiltration.dualFiltration.F (-1) n :=
  (mem_dualFiltration_neg_iff pairFiltration 1 n _).mpr fun _ hy => hy.1 le_rfl

/-- In the example the first coordinate does not lie in `C*_{-1}`. -/
theorem firstCoordinate_not_mem (n : ℤ) :
    firstCoordinate n ∉ pairFiltration.dualFiltration.F (-1) n := by
  intro h
  have h1 := (mem_dualFiltration_neg_iff pairFiltration 1 n _).mp h (1, 0)
    ⟨fun _ => rfl, fun h2 => absurd h2 (by decide)⟩
  exact absurd h1 one_ne_zero

/-- In the example `C*_{-2}` is the whole dual. -/
theorem pairFiltration_dualFiltration_neg_two (n : ℤ) :
    pairFiltration.dualFiltration.F (-2) n = ⊤ :=
  dualFiltration_neg_eq_top pairFiltration 2
    (fun _ => eq_bot_iff.mpr fun p hp =>
      (Submodule.mem_bot ℤ).mpr (Prod.ext (hp.2 le_rfl) (hp.1 (by decide)))) n

/-! ### An example with a nonzero differential -/

/-- The complex with `ℤ` in every degree whose only nonzero differential is multiplication by
`2` from degree `0` to degree `1`. -/
def twoComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d n m := if n = 0 ∧ m = 1 then ModuleCat.ofHom ((2 : ℤ) • LinearMap.id) else 0
  shape n m h := if_neg fun hnm => h (by
    change n + 1 = m
    omega)
  d_comp_d' n m l _ _ := by
    by_cases h : m = 0 ∧ l = 1
    · rw [if_neg (fun h' => by omega), Limits.zero_comp]
    · rw [if_neg h, Limits.comp_zero]

/-- The filtration of `twoComplex` with `C_0` everything, `C_1` the subcomplex that is `ℤ` in
degree `1` and zero elsewhere, and `C_2 = 0`. -/
def twoFiltration : twoComplex.FiniteFiltration where
  F i n := if i ≤ 0 then ⊤ else if i = 1 ∧ n = 1 then ⊤ else ⊥
  antitone n i j hij := by
    change (if j ≤ 0 then ⊤ else if j = 1 ∧ n = 1 then ⊤ else ⊥ : Submodule ℤ (twoComplex.X n)) ≤
      if i ≤ 0 then ⊤ else if i = 1 ∧ n = 1 then ⊤ else ⊥
    by_cases hi : i ≤ 0
    · rw [if_pos hi]
      exact le_top
    · rw [if_neg hi, if_neg (by omega)]
      by_cases hj : j = 1 ∧ n = 1
      · rw [if_pos hj, if_pos ⟨by omega, hj.2⟩]
      · rw [if_neg hj]
        exact bot_le
  d_mem i n m x hx := by
    by_cases hi : i ≤ 0
    · rw [if_pos hi]
      exact Submodule.mem_top
    · by_cases hnm : n = 0 ∧ m = 1
      · rw [if_neg hi, if_neg (by omega)] at hx
        rw [(Submodule.mem_bot ℤ).1 hx, map_zero]
        exact Submodule.zero_mem _
      · have h0 : twoComplex.d n m = 0 := if_neg hnm
        rw [h0]
        exact Submodule.zero_mem _
  exists_eq_top := ⟨0, fun _ => if_pos le_rfl⟩
  exists_eq_bot := ⟨2, fun _ => by
    rw [if_neg (by decide), if_neg fun h => absurd h.1 (by decide)]⟩

/-- The identity of `ℤ`, as an element of the dual complex of `twoComplex` in degree `n`. -/
def coordinate (n : ℤ) : twoComplex.linearDual.X n :=
  (LinearMap.id : Module.Dual ℤ ℤ)

/-- In the example the transposed differential from degree `-1` to degree `0` of the dual
complex is multiplication by `2` on the coordinates. -/
theorem twoComplex_linearDual_d_coordinate :
    (twoComplex.linearDual.d (-1) 0).hom (coordinate (-1)) = (2 : ℤ) • coordinate 0 := by
  change (LinearMap.id : Module.Dual ℤ ℤ).comp (twoComplex.d (-0) (- -1)).hom = _
  have h : twoComplex.d (-0) (- -1) = ModuleCat.ofHom ((2 : ℤ) • LinearMap.id) := by
    change (if (-0 : ℤ) = 0 ∧ (- -1 : ℤ) = 1 then ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
      else 0) = _
    rw [if_pos ⟨by norm_num, by norm_num⟩]
  rw [h]
  rfl

/-- In the example `C*_{-1}`, the annihilator of `C_1`, is zero in degree `-1`, where `C_1` is
everything, and is everything in degree `0`, where `C_1` is zero: the coordinate of degree `-1`
is not in `C*_{-1}`, and its image `2 ·` coordinate under the transposed differential is. -/
theorem twoFiltration_dualFiltration_neg_one :
    twoFiltration.dualFiltration.F (-1) (-1) = ⊥ ∧ twoFiltration.dualFiltration.F (-1) 0 = ⊤ ∧
      coordinate (-1) ∉ twoFiltration.dualFiltration.F (-1) (-1) ∧
      (twoComplex.linearDual.d (-1) 0).hom (coordinate (-1)) ∈
        twoFiltration.dualFiltration.F (-1) 0 := by
  have h1 : twoFiltration.dualFiltration.F (-1) (-1) = ⊥ := by
    change (twoFiltration.F (- -1) (- -1)).dualAnnihilator = ⊥
    have h : twoFiltration.F (- -1) (- -1) = ⊤ := by
      change (if (- -1 : ℤ) ≤ 0 then ⊤ else if (- -1 : ℤ) = 1 ∧ (- -1 : ℤ) = 1 then ⊤ else ⊥ :
        Submodule ℤ (twoComplex.X (- -1))) = ⊤
      rw [if_neg (by norm_num), if_pos ⟨by norm_num, by norm_num⟩]
    rw [h, Submodule.dualAnnihilator_top]
  have h2 : twoFiltration.dualFiltration.F (-1) 0 = ⊤ := by
    change (twoFiltration.F (- -1) (-0)).dualAnnihilator = ⊤
    have h : twoFiltration.F (- -1) (-0) = ⊥ := by
      change (if (- -1 : ℤ) ≤ 0 then ⊤ else if (- -1 : ℤ) = 1 ∧ (-0 : ℤ) = 1 then ⊤ else ⊥ :
        Submodule ℤ (twoComplex.X (-0))) = ⊥
      rw [if_neg (by norm_num), if_neg (by norm_num)]
    rw [h, Submodule.dualAnnihilator_bot]
  refine ⟨h1, h2, fun h => ?_, ?_⟩
  · rw [h1] at h
    have h0 : coordinate (-1) = 0 := (Submodule.mem_bot ℤ).1 h
    have h3 : (LinearMap.id : Module.Dual ℤ ℤ) (1 : ℤ) = (0 : Module.Dual ℤ ℤ) (1 : ℤ) :=
      congrArg (fun f : Module.Dual ℤ ℤ => f 1) h0
    exact absurd h3 one_ne_zero
  · rw [h2]
    exact Submodule.mem_top

end DualFiltrationSanity
