import Canon.RepresentationTheory.GeometricLanglands.Relative.Hyperspherical
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Complex Matrix ComplexConjugate

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.Hyperspherical

/-- `Sp₂(ℝ)`. -/
abbrev Sp2 : Type := Matrix.symplecticGroup (Fin 1) ℝ

/-- The entry `a` of `g = (a b; c d)`. -/
def ea (g : Sp2) : ℝ := g.1 (.inl 0) (.inl 0)
/-- The entry `b` of `g = (a b; c d)`. -/
def eb (g : Sp2) : ℝ := g.1 (.inl 0) (.inr 0)
/-- The entry `c` of `g = (a b; c d)`. -/
def ec (g : Sp2) : ℝ := g.1 (.inr 0) (.inl 0)
/-- The entry `d` of `g = (a b; c d)`. -/
def ed (g : Sp2) : ℝ := g.1 (.inr 0) (.inr 0)

theorem det_eq_one (g : Sp2) : ea g * ed g - eb g * ec g = 1 := by
  have h := congrFun (congrFun (SymplecticGroup.mem_iff.1 g.2) (.inr 0)) (.inl 0)
  simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type] at h
  simp only [ea, eb, ec, ed]
  linear_combination h

section entries

variable (g h : Sp2)

theorem ea_mul : ea (g * h) = ea g * ea h + eb g * ec h := by
  simp [ea, eb, ec, Matrix.mul_apply, Fintype.sum_sum_type]
theorem eb_mul : eb (g * h) = ea g * eb h + eb g * ed h := by
  simp [ea, eb, ed, Matrix.mul_apply, Fintype.sum_sum_type]
theorem ec_mul : ec (g * h) = ec g * ea h + ed g * ec h := by
  simp [ea, ec, ed, Matrix.mul_apply, Fintype.sum_sum_type]
theorem ed_mul : ed (g * h) = ec g * eb h + ed g * ed h := by
  simp [eb, ec, ed, Matrix.mul_apply, Fintype.sum_sum_type]

end entries

/-- The multiplier `A(g) = ((a + d) + i(b - c))/2`. -/
def cA (g : Sp2) : ℂ := (((ea g + ed g) / 2 : ℝ) : ℂ) + (((eb g - ec g) / 2 : ℝ) : ℂ) * I

/-- `B(g) = ((a - d) - i(b + c))/2`. -/
def cB (g : Sp2) : ℂ := (((ea g - ed g) / 2 : ℝ) : ℂ) + ((-(eb g + ec g) / 2 : ℝ) : ℂ) * I

@[simp] theorem cA_re (g : Sp2) : (cA g).re = (ea g + ed g) / 2 := by simp [cA]
@[simp] theorem cA_im (g : Sp2) : (cA g).im = (eb g - ec g) / 2 := by simp [cA]
@[simp] theorem cB_re (g : Sp2) : (cB g).re = (ea g - ed g) / 2 := by simp [cB]
@[simp] theorem cB_im (g : Sp2) : (cB g).im = -(eb g + ec g) / 2 := by simp [cB]

theorem cA_mul (g h : Sp2) : cA (g * h) = cA g * cA h + cB g * conj (cB h) := by
  apply Complex.ext <;>
    simp only [cA_re, cA_im, cB_re, cB_im, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
      ea_mul, eb_mul, ec_mul, ed_mul] <;> ring

theorem normSq_cA (g : Sp2) : normSq (cA g) = normSq (cB g) + 1 := by
  rw [normSq_apply, normSq_apply, cA_re, cA_im, cB_re, cB_im, ← det_eq_one g]; ring

theorem norm_cB_lt (g : Sp2) : ‖cB g‖ < ‖cA g‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_cA]
  linarith

theorem cA_ne_zero (g : Sp2) : cA g ≠ 0 := fun h =>
  (norm_nonneg (cB g)).not_gt (by simpa [h] using norm_cB_lt g)

theorem cA_one : cA 1 = 1 := by
  apply Complex.ext <;> simp [ea, eb, ec, ed]

/-- The ratio `A(gh)/(A(g)A(h))`. -/
def ratio (g h : Sp2) : ℂ := cA (g * h) / (cA g * cA h)

theorem ratio_re_pos (g h : Sp2) : 0 < (ratio g h).re := by
  have hr : ratio g h = 1 + cB g * conj (cB h) / (cA g * cA h) := by
    rw [ratio, cA_mul, add_div, div_self (mul_ne_zero (cA_ne_zero g) (cA_ne_zero h))]
  have hn : ‖cB g * conj (cB h) / (cA g * cA h)‖ < 1 := by
    rw [norm_div, norm_mul, norm_mul, RCLike.norm_conj,
      div_lt_one (mul_pos ((norm_nonneg _).trans_lt (norm_cB_lt g))
        ((norm_nonneg _).trans_lt (norm_cB_lt h)))]
    exact mul_lt_mul'' (norm_cB_lt g) (norm_cB_lt h) (norm_nonneg _) (norm_nonneg _)
  rw [hr, add_re, one_re]
  linarith [(abs_lt.1 ((abs_re_le_norm _).trans_lt hn)).1]

/-- The principal square root. -/
def sq (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

theorem sq_sq (z : ℂ) : sq z ^ 2 = z := by
  have h := cpow_nat_inv_pow z (n := 2) two_ne_zero
  rwa [Nat.cast_ofNat] at h

theorem sq_one : sq 1 = 1 := one_cpow _

theorem sq_re_nonneg (z : ℂ) : 0 ≤ (sq z).re := by
  rw [sq, cpow_inv_two_re]; exact Real.sqrt_nonneg _

/-- `√z` lies in the sector `|Im| < Re` when `Re z > 0`. -/
theorem sq_sector {z : ℂ} (hz : 0 < z.re) : |(sq z).im| < (sq z).re := by
  have h2 := congrArg Complex.re (sq_sq z)
  rw [pow_two, mul_re] at h2
  have h0 := sq_re_nonneg z
  rw [← h2] at hz
  exact abs_lt_of_sq_lt_sq' (by nlinarith [sq_abs (sq z).im]) h0 |>.2 |> fun h =>
    abs_lt.2 ⟨(abs_lt_of_sq_lt_sq' (by nlinarith) h0).1, h⟩

theorem re_mul_pos_of_sector {p q : ℂ} (hp : |p.im| < p.re) (hq : |q.im| < q.re) :
    0 < (p * q).re := by
  rw [mul_re]
  have h1 : |p.im| * |q.im| < p.re * q.re :=
    mul_lt_mul'' hp hq (abs_nonneg _) (abs_nonneg _)
  have h2 : p.im * q.im ≤ |p.im| * |q.im| := by rw [← abs_mul]; exact le_abs_self _
  linarith

theorem eq_of_sq_eq {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) (h : p ^ 2 = q ^ 2) : p = q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · rw [h, neg_re] at hp; linarith

/-- The cocycle `√(A(gh)/(A(g)A(h)))`. -/
def sr (g h : Sp2) : ℂ := sq (ratio g h)

theorem sr_sq (g h : Sp2) : sr g h ^ 2 = ratio g h := sq_sq _

theorem sr_sector (g h : Sp2) : |(sr g h).im| < (sr g h).re := sq_sector (ratio_re_pos g h)

theorem sr_ne_zero (g h : Sp2) : sr g h ≠ 0 := fun h0 => by
  have := sr_sq g h
  rw [h0, ratio] at this
  exact div_ne_zero (cA_ne_zero _) (mul_ne_zero (cA_ne_zero _) (cA_ne_zero _))
    (by simpa using this.symm)

theorem sr_one_left (g : Sp2) : sr 1 g = 1 := by
  rw [sr, ratio, one_mul, cA_one, one_mul, div_self (cA_ne_zero g), sq_one]

theorem sr_one_right (g : Sp2) : sr g 1 = 1 := by
  rw [sr, ratio, mul_one, cA_one, mul_one, div_self (cA_ne_zero g), sq_one]

theorem sr_assoc (g h k : Sp2) : sr g h * sr (g * h) k = sr h k * sr g (h * k) := by
  apply eq_of_sq_eq (re_mul_pos_of_sector (sr_sector _ _) (sr_sector _ _))
    (re_mul_pos_of_sector (sr_sector _ _) (sr_sector _ _))
  rw [mul_pow, mul_pow, sr_sq, sr_sq, sr_sq, sr_sq, ratio, ratio, ratio, ratio, mul_assoc g h k]
  have := cA_ne_zero g; have := cA_ne_zero h; have := cA_ne_zero k
  have := cA_ne_zero (g * h); have := cA_ne_zero (h * k)
  field_simp

/-- The real metaplectic group `Mp₂(ℝ) = {(g, α) ∈ Sp₂(ℝ) × ℂ : α² = A(g)}`. -/
def Mp2 : Type := {p : Sp2 × ℂ // p.2 ^ 2 = cA p.1}

namespace Mp2

theorem ext' {x y : Mp2} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

theorem snd_ne_zero (x : Mp2) : x.1.2 ≠ 0 := fun h => cA_ne_zero x.1.1 (by
  rw [← x.2, h]; simp)

instance : Mul Mp2 where
  mul x y := ⟨(x.1.1 * y.1.1, x.1.2 * y.1.2 * sr x.1.1 y.1.1), by
    rw [mul_pow, mul_pow, x.2, y.2, sr_sq, ratio]
    field_simp [cA_ne_zero x.1.1, cA_ne_zero y.1.1]⟩

instance : One Mp2 where
  one := ⟨(1, 1), by rw [cA_one]; simp⟩

instance : Inv Mp2 where
  inv x := ⟨(x.1.1⁻¹, (x.1.2 * sr x.1.1⁻¹ x.1.1)⁻¹), by
    rw [inv_pow, mul_pow, x.2, sr_sq, ratio, inv_mul_cancel, cA_one]
    field_simp [cA_ne_zero x.1.1, cA_ne_zero x.1.1⁻¹]⟩

@[simp] theorem mul_fst (x y : Mp2) : (x * y).1.1 = x.1.1 * y.1.1 := rfl
@[simp] theorem mul_snd (x y : Mp2) : (x * y).1.2 = x.1.2 * y.1.2 * sr x.1.1 y.1.1 := rfl
@[simp] theorem one_fst : (1 : Mp2).1.1 = 1 := rfl
@[simp] theorem one_snd : (1 : Mp2).1.2 = 1 := rfl
@[simp] theorem inv_fst (x : Mp2) : x⁻¹.1.1 = x.1.1⁻¹ := rfl
@[simp] theorem inv_snd (x : Mp2) : x⁻¹.1.2 = (x.1.2 * sr x.1.1⁻¹ x.1.1)⁻¹ := rfl

instance : Group Mp2 where
  mul_assoc x y z := ext' (mul_assoc _ _ _) (by
    simp only [mul_fst, mul_snd]
    linear_combination x.1.2 * y.1.2 * z.1.2 * sr_assoc x.1.1 y.1.1 z.1.1)
  one_mul x := ext' (one_mul _) (by simp [sr_one_left])
  mul_one x := ext' (mul_one _) (by simp [sr_one_right])
  inv_mul_cancel x := ext' (inv_mul_cancel _) (by
    simp only [mul_snd, inv_fst, inv_snd, one_snd]
    have := snd_ne_zero x; have := sr_ne_zero x.1.1⁻¹ x.1.1
    field_simp)

instance : TopologicalSpace Mp2 := instTopologicalSpaceSubtype

instance : T2Space Mp2 := inferInstanceAs (T2Space {p : Sp2 × ℂ // p.2 ^ 2 = cA p.1})

theorem continuous_ent (i j : Fin 1 ⊕ Fin 1) : Continuous fun g : Sp2 => g.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_cA : Continuous cA := by
  have ha := continuous_ent (.inl 0) (.inl 0); have hb := continuous_ent (.inl 0) (.inr 0)
  have hc := continuous_ent (.inr 0) (.inl 0); have hd := continuous_ent (.inr 0) (.inr 0)
  exact (continuous_ofReal.comp ((ha.add hd).div_const _)).add
    ((continuous_ofReal.comp ((hb.sub hc).div_const _)).mul continuous_const)

theorem continuous_inv_Sp2 : Continuous fun g : Sp2 => g⁻¹ := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun g : Sp2 => (-J (Fin 1) ℝ) * (g.1)ᵀ * J (Fin 1) ℝ
  exact (continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
    continuous_const

theorem continuousAt_sq {z : ℂ} (hz : 0 < z.re) : ContinuousAt sq z :=
  continuousAt_cpow_const (Or.inl hz)

theorem continuous_sr : Continuous fun p : Sp2 × Sp2 => sr p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine (continuousAt_sq (ratio_re_pos p.1 p.2)).comp
    (f := fun p : Sp2 × Sp2 => ratio p.1 p.2) ?_
  refine Continuous.continuousAt ?_
  exact (continuous_cA.comp continuous_mul).div
    ((continuous_cA.comp continuous_fst).mul (continuous_cA.comp continuous_snd))
    fun p => mul_ne_zero (cA_ne_zero _) (cA_ne_zero _)

theorem continuous_sr_comp {X : Type*} [TopologicalSpace X] {f g : X → Sp2} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => sr (f x) (g x) :=
  Continuous.comp (g := fun p : Sp2 × Sp2 => sr p.1 p.2) (f := fun x => (f x, g x)) continuous_sr
    (hf.prodMk hg)

theorem continuous_fst' : Continuous fun x : Mp2 => x.1.1 :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_snd' : Continuous fun x : Mp2 => x.1.2 :=
  continuous_snd.comp continuous_subtype_val

theorem continuous_mul' : Continuous fun p : Mp2 × Mp2 => p.1 * p.2 := by
  have h1 : Continuous fun p : Mp2 × Mp2 => p.1.1.1 := continuous_fst'.comp continuous_fst
  have h2 : Continuous fun p : Mp2 × Mp2 => p.2.1.1 := continuous_fst'.comp continuous_snd
  have h3 : Continuous fun p : Mp2 × Mp2 => p.1.1.2 := continuous_snd'.comp continuous_fst
  have h4 : Continuous fun p : Mp2 × Mp2 => p.2.1.2 := continuous_snd'.comp continuous_snd
  have h5 : Continuous fun p : Mp2 × Mp2 => sr p.1.1.1 p.2.1.1 :=
    continuous_sr_comp h1 h2
  have h6 : Continuous fun p : Mp2 × Mp2 => p.1.1.1 * p.2.1.1 := h1.mul h2
  have h7 : Continuous fun p : Mp2 × Mp2 => p.1.1.2 * p.2.1.2 * sr p.1.1.1 p.2.1.1 :=
    (h3.mul h4).mul h5
  exact continuous_induced_rng.2 (h6.prodMk h7)

theorem continuous_inv' : Continuous fun x : Mp2 => x⁻¹ := by
  have h1 : Continuous fun x : Mp2 => x.1.1⁻¹ := continuous_inv_Sp2.comp continuous_fst'
  have h2 : Continuous fun x : Mp2 => sr x.1.1⁻¹ x.1.1 :=
    continuous_sr_comp h1 continuous_fst'
  have h3 : Continuous fun x : Mp2 => (x.1.2 * sr x.1.1⁻¹ x.1.1)⁻¹ :=
    (continuous_snd'.mul h2).inv₀ fun x => mul_ne_zero (snd_ne_zero x) (sr_ne_zero _ _)
  exact continuous_induced_rng.2 (h1.prodMk h3)

instance : IsTopologicalGroup Mp2 where
  continuous_mul := continuous_mul'
  continuous_inv := continuous_inv'

/-- The projection `Mp₂(ℝ) → Sp₂(ℝ)`. -/
def proj : Mp2 →* Sp2 where
  toFun x := x.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The section `h ↦ (h, α √(A(h)/A(g)))` through `(g, α)`, continuous at `g`. -/
def localSection (x : Mp2) (h : Sp2) : Mp2 :=
  ⟨(h, x.1.2 * sq (cA h / cA x.1.1)), by
    rw [mul_pow, x.2, sq_sq]; field_simp [cA_ne_zero x.1.1]⟩

theorem isOpenQuotientMap_proj : IsOpenQuotientMap proj where
  surjective g := ⟨⟨(g, sq (cA g)), sq_sq _⟩, rfl⟩
  continuous := continuous_fst'
  isOpenMap := IsOpenMap.of_sections fun x => ⟨localSection x, by
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
    refine continuousAt_id.prodMk (continuousAt_const.mul ?_)
    refine ContinuousAt.comp (g := sq) ?_ ((continuous_cA.div_const _).continuousAt)
    apply continuousAt_sq
    change 0 < (cA x.1.1 / cA x.1.1).re
    rw [div_self (cA_ne_zero _)]; simp, ext' rfl (by
    change x.1.2 * sq (cA x.1.1 / cA x.1.1) = x.1.2
    rw [div_self (cA_ne_zero _), sq_one, mul_one]), fun _ => rfl⟩

/-- The nontrivial kernel element `ε = (1, -1)`. -/
def eps : Mp2 := ⟨(1, -1), by rw [cA_one]; simp⟩

/-- `-1 ∈ Sp₂(ℝ)`. -/
def negOne : Sp2 := ⟨-1, SymplecticGroup.mem_iff.2 (by simp)⟩

theorem cA_negOne : cA negOne = -1 := by
  apply Complex.ext <;> simp [negOne, ea, eb, ec, ed]

end Mp2

open Mp2 in
/-- Catalogue: rt-con-metaplectic-cover. Weil's real
metaplectic group `Mp₂(ℝ)`: the nonsplit topological double cover of `Sp₂(ℝ) = SL₂(ℝ)`, realised
as `{(g, α) : α² = A(g)}` with the Cayley multiplier `A(g) = ((a + d) + i(b - c))/2`. -/
def metaplecticCoverReal : MetaplecticCover.{0, 0} ℝ 1 where
  E := Mp2
  π := proj
  isOpenQuotientMap := isOpenQuotientMap_proj
  ε := eps
  ε_ne_one h := by
    have := congrArg (fun x : Mp2 => x.1.2) h
    norm_num [eps] at this
  mem_ker e := by
    constructor
    · intro he
      have he' : e.1.1 = 1 := he
      have h2 : e.1.2 ^ 2 = 1 := by rw [e.2, he', cA_one]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans (one_pow 2).symm) with h | h
      · exact Or.inl (ext' he' h)
      · exact Or.inr (ext' he' h)
    · rintro (rfl | rfl) <;> rfl
  ε_central e := ext' ((one_mul _).trans (mul_one _).symm) (by
    change (-1) * e.1.2 * sr 1 e.1.1 = e.1.2 * (-1) * sr e.1.1 1
    rw [sr_one_left, sr_one_right]; ring)
  not_split := by
    rintro ⟨s, -, hs⟩
    have h1 : (s negOne).1.1 = negOne := hs negOne
    have hsq : s negOne * s negOne = 1 := by
      rw [← map_mul, show negOne * negOne = 1 from Subtype.ext (by simp [negOne]), map_one]
    have h2 := congrArg (fun x : Mp2 => x.1.2) hsq
    simp only [mul_snd, one_snd, h1] at h2
    have h3 : sr negOne negOne = 1 := by
      rw [sr, ratio, show negOne * negOne = 1 from Subtype.ext (by simp [negOne]), cA_one,
        cA_negOne]
      norm_num [sq_one]
    have h4 := (s negOne).2
    rw [h1, cA_negOne] at h4
    rw [h3, mul_one, ← pow_two, h4] at h2
    norm_num at h2

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.Hyperspherical
