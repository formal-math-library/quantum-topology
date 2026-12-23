import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstruction
import Canon.Other.Proofs.Lemmas.Subfactor.FiniteDepth
import Canon.Other.Proofs.Lemmas.Subfactor.TowerRowData

/-!
# The shift of higher relative commutants

In a Jones tower of a subfactor with a finite Pimsner–Popa basis, the map
`x ↦ ∑ b x e_j ⋯ e_{i+1} b⋆` is a linear bijection of `P_i′ ∩ P_j` onto `P_{i+1}′ ∩ P_{j+1}` for
`i < j`. So all higher relative commutants are finite dimensional and their dimensions depend only
on `j - i`; in particular irreducibility passes up the tower.

## Main results

* `Canon.Subfactor.JonesTower.exists_pimsnerPopaBasis`
* `Canon.Subfactor.JonesTower.finrank_higherRelativeCommutant`
* `Canon.Subfactor.JonesTower.exists_eq_smul_one_of_irreducible`
-/

noncomputable section

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

/-- If `Y` commutes with a subfactor then the average `∑ b i Y (b i)⋆` over a family expanding
every element as `∑ b i E_N ((b i)⋆ x)` commutes with the whole factor. -/
theorem commute_average_family {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]
    [IIOneFactor M] {N : Subfactor M} {κ : Type*} [Fintype κ] {b : κ → M}
    (hrec : ∀ x, ∑ i, b i * (N.condExp (star (b i) * x) : M) = x) {R : Type*}
    [Ring R] [Algebra ℂ R] [StarRing R] (β : M →⋆ₐ[ℂ] R) {Y : R}
    (hY : ∀ a : N, β (a : M) * Y = Y * β (a : M)) (x : M) :
    β x * (∑ i, β (b i) * Y * β (star (b i))) = (∑ i, β (b i) * Y * β (star (b i))) * β x := by
  have hrec' : ∀ z : M, ∑ i, (N.condExp (z * b i) : M) * star (b i) = z := fun z => by
    have h1 := congrArg star (hrec (star z))
    simp only [star_sum, star_mul, star_star, ← StarMemClass.coe_star, ← Subfactor.condExp_star]
      at h1
    exact h1
  calc β x * (∑ i, β (b i) * Y * β (star (b i)))
      = ∑ i, β (x * b i) * Y * β (star (b i)) := by
        simp only [Finset.mul_sum, map_mul, mul_assoc]
    _ = ∑ i, ∑ j, β (b j) * (β (N.condExp (star (b j) * (x * b i)) : M) * Y) *
          β (star (b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← hrec (x * b i)]
        simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    _ = ∑ j, ∑ i, β (b j) * Y * β ((N.condExp (star (b j) * x * b i) : M) * star (b i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hY, map_mul β, mul_assoc (star (b j))]
        simp only [mul_assoc]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← map_sum, hrec' (star (b j) * x), map_mul, ← mul_assoc]

/-- If `Y` commutes with a subfactor then the average `∑ b Y b⋆` over a basis commutes with the
whole factor. -/
theorem commute_average {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]
    [IIOneFactor M] {N : Subfactor M} {B : Finset M} (hB : N.IsPimsnerPopaBasis B) {R : Type*}
    [Ring R] [Algebra ℂ R] [StarRing R] (β : M →⋆ₐ[ℂ] R) {Y : R}
    (hY : ∀ a : N, β (a : M) * Y = Y * β (a : M)) (x : M) :
    β x * (∑ b ∈ B, β b * Y * β (star b)) = (∑ b ∈ B, β b * Y * β (star b)) * β x := by
  rw [← Finset.sum_coe_sort B]
  exact commute_average_family (b := fun b : B => (b : M))
    (fun z => (Finset.sum_coe_sort B fun b => b * (N.condExp (star b * z) : M)).trans
      ((isPimsnerPopaBasis_iff _ _).1 hB z)) β hY x

namespace JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

open Classical in
/-- Every step of the tower has a basis if the first one has. -/
theorem exists_pimsnerPopaBasis {B : Finset M} (hB : N.IsPimsnerPopaBasis B) (n : ℕ) :
    ∃ B' : Finset (T.obj (n + 1)), (T.sub n).IsPimsnerPopaBasis B' := by
  induction n with
  | zero => exact ⟨_, T.isPimsnerPopaBasis_sub_zero hB⟩
  | succ n ih =>
    obtain ⟨B', hB'⟩ := ih
    have hpos := inv_pos.1 T.inv_index_pos
    refine ⟨_, ((T.isBasicConstruction n).isPimsnerPopaBasis_image (T.tr_incl (n + 1))
      (T.coe_sub (n + 1)) (T.isBasicConstruction (n + 1)) hB' (T.tr_incl_mul_proj n)
      (δ := ((√N.index.toReal : ℝ) : ℂ)) ?_).1⟩
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]

theorem proj_succ_mul_proj_mul_proj_succ (n : ℕ) :
    T.proj (n + 1) * T.incl (n + 2) (T.proj n) * T.proj (n + 1) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) • T.proj (n + 1) :=
  IsBasicConstruction.proj'_mul_proj_mul_proj' (T.tr_incl (n + 1)) (T.coe_sub (n + 1))
    (T.isBasicConstruction (n + 1)) (T.tr_incl_mul_proj n)

/-- The descending product `e_{i+d+1} ⋯ e_{i+1}` in `P_{i+d+2}`. -/
def projChain (i : ℕ) : ∀ d, T.obj (i + d + 2)
  | 0 => T.proj i
  | d + 1 => T.proj (i + d + 1) * T.incl (i + d + 2) (projChain i d)

theorem inclLE_mul_projChain {i : ℕ} : ∀ d (a : T.obj i),
    T.inclLE (show i ≤ i + d + 2 by omega) a * T.projChain i d =
      T.projChain i d * T.inclLE (show i ≤ i + d + 2 by omega) a
  | 0, a => by
    show T.inclLE _ a * T.proj i = T.proj i * T.inclLE _ a
    rw [T.inclLE_succ i.le_succ, T.inclLE_succ le_rfl, T.inclLE_self]
    exact (T.proj_mul_incl_incl i a).symm
  | d + 1, a => by
    show T.inclLE _ a * (T.proj (i + d + 1) * T.incl (i + d + 2) (T.projChain i d)) =
      T.proj (i + d + 1) * T.incl (i + d + 2) (T.projChain i d) * T.inclLE _ a
    have hle : i ≤ i + d + 1 := by omega
    have h1 : T.inclLE (show i ≤ i + (d + 1) + 2 by omega) a =
        T.incl (i + d + 2) (T.inclLE (show i ≤ i + d + 2 by omega) a) := by
      rw [← StarAlgHom.comp_apply, ← T.inclLE_succ]
    have h2 : T.inclLE (show i ≤ i + d + 2 by omega) a =
        T.incl (i + d + 1) (T.inclLE hle a) := by
      rw [← StarAlgHom.comp_apply, ← T.inclLE_succ]
    rw [h1, mul_assoc _ _ (T.incl (i + d + 2) _), ← map_mul, ← inclLE_mul_projChain d a,
      map_mul, ← mul_assoc, ← mul_assoc, h2, T.proj_mul_incl_incl]

theorem projChain_mul_proj (i : ℕ) : ∀ d,
    T.projChain i d * T.inclLE (show i + 2 ≤ i + d + 2 by omega) (T.proj i) = T.projChain i d
  | 0 => by
    show T.proj i * T.inclLE _ _ = T.proj i
    rw [T.inclLE_self]
    exact (T.isBasicConstruction i).proj_mul_self
  | d + 1 => by
    show T.proj (i + d + 1) * T.incl (i + d + 2) _ * T.inclLE _ _ = _
    rw [T.inclLE_succ (show i + 2 ≤ i + d + 2 by omega), StarAlgHom.comp_apply, mul_assoc,
      ← map_mul, projChain_mul_proj i d]
    rfl

theorem proj_mul_projChain (i : ℕ) : ∀ d,
    T.proj (i + d) * T.projChain i d = T.projChain i d
  | 0 => (T.isBasicConstruction i).proj_mul_self
  | d + 1 => by
    show T.proj (i + d + 1) * (T.proj (i + d + 1) * _) = T.proj (i + d + 1) * _
    rw [← mul_assoc, (T.isBasicConstruction (i + d + 1)).proj_mul_self]

theorem projChain_mul_star (i : ℕ) : ∀ d,
    T.projChain i d * star (T.projChain i d) = ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ d • T.proj (i + d)
  | 0 => by
    show T.proj i * star (T.proj i) = _
    rw [(T.isBasicConstruction i).proj_star, (T.isBasicConstruction i).proj_mul_self, pow_zero,
      one_smul]
    rfl
  | d + 1 => by
    show T.proj (i + d + 1) * _ * star (T.proj (i + d + 1) * _) = _
    rw [star_mul, (T.isBasicConstruction (i + d + 1)).proj_star, ← mul_assoc,
      mul_assoc (T.proj (i + d + 1)), ← map_star, ← map_mul, projChain_mul_star i d, map_smul,
      mul_smul_comm, smul_mul_assoc, T.proj_succ_mul_proj_mul_proj_succ, smul_smul, ← pow_succ]
    rfl

theorem star_projChain_mul (i : ℕ) : ∀ d,
    star (T.projChain i d) * T.projChain i d =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ d • T.inclLE (show i + 2 ≤ i + d + 2 by omega) (T.proj i)
  | 0 => by
    show star (T.proj i) * T.proj i = _
    rw [(T.isBasicConstruction i).proj_star, (T.isBasicConstruction i).proj_mul_self,
      T.inclLE_self, pow_zero, one_smul]
    rfl
  | d + 1 => by
    show star (T.proj (i + d + 1) * _) * (T.proj (i + d + 1) * _) = _
    have h1 := T.proj_mul_proj_succ_mul_proj (i + d)
    calc star (T.proj (i + d + 1) * T.incl (i + d + 2) (T.projChain i d)) *
          (T.proj (i + d + 1) * T.incl (i + d + 2) (T.projChain i d))
        = T.incl (i + d + 2) (star (T.projChain i d)) * (T.proj (i + d + 1) *
            T.proj (i + d + 1)) * T.incl (i + d + 2) (T.projChain i d) := by
          rw [star_mul, (T.isBasicConstruction (i + d + 1)).proj_star, map_star]
          simp only [mul_assoc]
      _ = T.incl (i + d + 2) (star (T.projChain i d)) * (T.incl (i + d + 2) (T.proj (i + d)) *
            T.proj (i + d + 1) * T.incl (i + d + 2) (T.proj (i + d))) *
            T.incl (i + d + 2) (T.projChain i d) := by
          rw [(T.isBasicConstruction (i + d + 1)).proj_mul_self]
          conv_lhs => rw [← T.proj_mul_projChain i d, star_mul,
            (T.isBasicConstruction (i + d)).proj_star, map_mul, map_mul]
          simp only [mul_assoc]
      _ = _ := by
          rw [h1, mul_smul_comm, smul_mul_assoc, mul_assoc, ← map_mul, ← map_mul,
            T.proj_mul_projChain, star_projChain_mul i d, map_smul, smul_smul, ← pow_succ',
            T.inclLE_succ (show i + 2 ≤ i + d + 2 by omega)]
          rfl

variable {i d : ℕ} {B : Finset (T.obj (i + 1))}

/-- The inclusion of `P_{i+1}` in `P_{i+d+2}`. -/
abbrev shiftIncl (i d : ℕ) : T.obj (i + 1) →⋆ₐ[ℂ] T.obj (i + d + 2) :=
  T.inclLE (show i + 1 ≤ i + d + 2 by omega)

theorem shiftIncl_eq (b : T.obj (i + 1)) :
    T.shiftIncl i d b =
      T.inclLE (show i + 2 ≤ i + d + 2 by omega) (T.incl (i + 1) b) := by
  have h : T.shiftIncl i d =
      (T.inclLE (show i + 2 ≤ i + d + 2 by omega)).comp (T.inclLE (i + 1).le_succ) :=
    (T.inclLE_trans _ _).symm
  rw [h, T.inclLE_succ le_rfl, T.inclLE_self, StarAlgHom.comp_id]
  rfl

theorem inclLE_sub_apply (a : T.obj i) :
    T.shiftIncl i d (T.incl i a) = T.inclLE (show i ≤ i + d + 2 by omega) a := by
  rw [← T.inclLE_trans i.le_succ (show i + 1 ≤ i + d + 2 by omega), T.inclLE_succ le_rfl,
    T.inclLE_self, StarAlgHom.comp_id]
  rfl

/-- `∑ b x e ⋯ e b⋆`, the image of `x` under the shift. -/
def shiftUp (B : Finset (T.obj (i + 1))) : T.obj (i + d + 1) →ₗ[ℂ] T.obj (i + d + 2) where
  toFun x := ∑ b ∈ B,
    T.shiftIncl i d b * (T.incl (i + d + 1) x * T.projChain i d) * T.shiftIncl i d (star b)
  map_add' x y := by simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

theorem inclLE_mul_shiftArg {x : T.obj (i + d + 1)}
    (hx : x ∈ T.higherRelativeCommutant (show i ≤ i + d + 1 by omega)) (a : T.obj i) :
    T.inclLE (show i ≤ i + d + 2 by omega) a * (T.incl (i + d + 1) x * T.projChain i d) =
      T.incl (i + d + 1) x * T.projChain i d * T.inclLE (show i ≤ i + d + 2 by omega) a := by
  rw [mul_assoc, ← T.inclLE_mul_projChain, ← mul_assoc, ← mul_assoc,
    T.inclLE_succ (show i ≤ i + d + 1 by omega), StarAlgHom.comp_apply, ← map_mul, ← map_mul,
    (T.mem_higherRelativeCommutant_iff _ x).1 hx a]

theorem shiftUp_mem (hB : (T.sub i).IsPimsnerPopaBasis B) {x : T.obj (i + d + 1)}
    (hx : x ∈ T.higherRelativeCommutant (show i ≤ i + d + 1 by omega)) :
    T.shiftUp B x ∈ T.higherRelativeCommutant (show i + 1 ≤ i + d + 2 by omega) := by
  refine (T.mem_higherRelativeCommutant_iff _ _).2 fun z =>
    commute_average hB (T.shiftIncl i d) (fun a => ?_) z
  obtain ⟨a', ha'⟩ : (a : T.obj (i + 1)) ∈ Set.range (T.incl i) := T.coe_sub i ▸ a.2
  rw [← ha', T.inclLE_sub_apply, T.inclLE_mul_shiftArg hx]

/-- `E (y e ⋯ e)`, the image of `y` under the inverse of the shift. -/
def shiftDown : T.obj (i + d + 2) →ₗ[ℂ] T.obj (i + d + 2) :=
  ((T.sub (i + d + 1)).toStarSubalgebra.toSubalgebra.val.toLinearMap.comp
    ((T.sub (i + d + 1)).condExp)).comp (LinearMap.mulRight ℂ (star (T.projChain i d)))

theorem shiftDown_apply (y : T.obj (i + d + 2)) :
    T.shiftDown (i := i) (d := d) y =
      ((T.sub (i + d + 1)).condExp (y * star (T.projChain i d)) : T.obj (i + d + 2)) :=
  rfl

theorem projChain_mul_mul_star (b : T.obj (i + 1)) :
    T.projChain i d * T.shiftIncl i d b * star (T.projChain i d) =
      T.shiftIncl i d ((T.sub i).condExp b : T.obj (i + 1)) *
        (T.projChain i d * star (T.projChain i d)) := by
  obtain ⟨a, ha⟩ : ((T.sub i).condExp b : T.obj (i + 1)) ∈ Set.range (T.incl i) :=
    T.coe_sub i ▸ ((T.sub i).condExp b).2
  set κ := T.inclLE (show i + 2 ≤ i + d + 2 by omega) with hκ
  have hb : ∀ c : T.obj (i + 1), T.shiftIncl i d c = κ (T.incl (i + 1) c) := T.shiftIncl_eq
  have he : κ (T.proj i) * T.shiftIncl i d b * κ (T.proj i) =
      T.shiftIncl i d ((T.sub i).condExp b : T.obj (i + 1)) * κ (T.proj i) := by
    rw [hb, hb, ← map_mul, ← map_mul, ← map_mul, (T.isBasicConstruction i).proj_mul_ι_mul_proj]
  calc T.projChain i d * T.shiftIncl i d b * star (T.projChain i d)
      = T.projChain i d * (κ (T.proj i) * T.shiftIncl i d b * κ (T.proj i)) *
          star (T.projChain i d) := by
        conv_lhs => rw [← T.projChain_mul_proj i d, star_mul, ← map_star,
          (T.isBasicConstruction i).proj_star]
        simp only [mul_assoc, hκ]
    _ = T.projChain i d * T.shiftIncl i d ((T.sub i).condExp b : T.obj (i + 1)) *
          (κ (T.proj i) * star (T.projChain i d)) := by
        rw [he]; simp only [mul_assoc]
    _ = _ := by
        rw [← ha, T.inclLE_sub_apply, ← T.inclLE_mul_projChain, ← mul_assoc, mul_assoc _ _ (κ _),
          T.projChain_mul_proj, mul_assoc]

theorem shiftDown_shiftUp (hB : (T.sub i).IsPimsnerPopaBasis B) {x : T.obj (i + d + 1)}
    (hx : x ∈ T.higherRelativeCommutant (show i ≤ i + d + 1 by omega)) :
    T.shiftDown (T.shiftUp B x) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (d + 1) • T.incl (i + d + 1) x := by
  have hrec := (isPimsnerPopaBasis_iff _ _).1 hB 1
  have h1 : T.shiftUp B x * star (T.projChain i d) =
      T.incl (i + d + 1) x * (((N.index.toReal⁻¹ : ℝ) : ℂ) ^ d • T.proj (i + d)) := by
    show (∑ b ∈ B, _) * _ = _
    rw [Finset.sum_mul, ← T.projChain_mul_star i d]
    calc ∑ b ∈ B, T.shiftIncl i d b * (T.incl (i + d + 1) x * T.projChain i d) *
          T.shiftIncl i d (star b) * star (T.projChain i d)
        = ∑ b ∈ B, T.shiftIncl i d b * (T.incl (i + d + 1) x *
            T.shiftIncl i d ((T.sub i).condExp (star b * 1) : T.obj (i + 1))) *
            (T.projChain i d * star (T.projChain i d)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [mul_assoc]
          rw [← mul_assoc (T.projChain i d), T.projChain_mul_mul_star, mul_one]
      _ = ∑ b ∈ B, T.shiftIncl i d (b * ((T.sub i).condExp (star b * 1) : T.obj (i + 1))) *
            (T.incl (i + d + 1) x * (T.projChain i d * star (T.projChain i d))) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          obtain ⟨a, ha⟩ : ((T.sub i).condExp (star b * 1) : T.obj (i + 1)) ∈
              Set.range (T.incl i) := T.coe_sub i ▸ ((T.sub i).condExp _).2
          have hc : T.shiftIncl i d (T.incl i a) * T.incl (i + d + 1) x =
              T.incl (i + d + 1) x * T.shiftIncl i d (T.incl i a) := by
            rw [T.inclLE_sub_apply, T.inclLE_succ (show i ≤ i + d + 1 by omega),
              StarAlgHom.comp_apply, ← map_mul, ← map_mul,
              (T.mem_higherRelativeCommutant_iff _ x).1 hx a]
          rw [← ha, ← hc, map_mul]
          simp only [mul_assoc]
      _ = _ := by rw [← Finset.sum_mul, ← map_sum, hrec, map_one, one_mul]
  have hmem : T.incl (i + d + 1) x ∈ T.sub (i + d + 1) := by
    rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨x, rfl⟩
  have hE : ((T.sub (i + d + 1)).condExp (T.proj (i + d)) : T.obj (i + d + 2)) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) • 1 :=
    IsBasicConstruction.condExp_proj (T.tr_incl (i + d + 1)) (T.coe_sub (i + d + 1))
      (T.tr_incl_mul_proj (i + d))
  have hmul := congrArg Subtype.val
    ((T.sub (i + d + 1)).condExp_mul_left ⟨_, hmem⟩
      (((N.index.toReal⁻¹ : ℝ) : ℂ) ^ d • T.proj (i + d)))
  rw [shiftDown_apply, h1]
  refine hmul.trans ?_
  rw [MulMemClass.coe_mul, map_smul]
  show T.incl (i + d + 1) x * (((N.index.toReal⁻¹ : ℝ) : ℂ) ^ d •
    ((T.sub (i + d + 1)).condExp (T.proj (i + d)) :
    T.obj (i + d + 2))) = _
  rw [hE, smul_smul, mul_smul_comm, mul_one, ← pow_succ]

theorem shiftUp_eq (hB : (T.sub i).IsPimsnerPopaBasis B) {y : T.obj (i + d + 2)}
    (hy : y ∈ T.higherRelativeCommutant (show i + 1 ≤ i + d + 2 by omega)) {w : T.obj (i + d + 1)}
    (hw : T.incl (i + d + 1) w = T.shiftDown y) :
    T.shiftUp B w = ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (d + 1) • y := by
  have hsum : ∑ b ∈ B, T.shiftIncl i d b *
      T.inclLE (show i + 2 ≤ i + d + 2 by omega) (T.proj i) * T.shiftIncl i d (star b) = 1 := by
    have h := congrArg (T.inclLE (show i + 2 ≤ i + d + 2 by omega))
      ((T.isBasicConstruction i).sum_ι_mul_proj_mul_ι hB)
    simp only [map_sum, map_mul, map_one] at h
    simpa only [T.shiftIncl_eq] using h
  have he := T.isBasicConstruction (i + d)
  have hpush : T.incl (i + d + 1) w * T.proj (i + d) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) • (y * star (T.projChain i d)) := by
    obtain ⟨m, hm⟩ := he.exists_mul_proj_eq_of_hasFiniteIndex (T.hasFiniteIndex_sub (i + d))
      (y * star (T.projChain i d))
    have hz : y * star (T.projChain i d) * T.proj (i + d) = y * star (T.projChain i d) := by
      conv_rhs => rw [← T.proj_mul_projChain i d, star_mul, he.proj_star]
      rw [mul_assoc]
    rw [hz] at hm
    have hmem : T.incl (i + d + 1) m ∈ T.sub (i + d + 1) := by
      rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨m, rfl⟩
    rw [hw, shiftDown_apply, hm, (T.sub (i + d + 1)).condExp_mul_left ⟨_, hmem⟩,
      MulMemClass.coe_mul, IsBasicConstruction.condExp_proj (T.tr_incl (i + d + 1))
        (T.coe_sub (i + d + 1)) (T.tr_incl_mul_proj (i + d)), mul_smul_comm, mul_one,
      smul_mul_assoc]
  have hwC : T.incl (i + d + 1) w * T.projChain i d =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (d + 1) •
        (y * T.inclLE (show i + 2 ≤ i + d + 2 by omega) (T.proj i)) := by
    rw [← T.proj_mul_projChain i d, ← mul_assoc, hpush, smul_mul_assoc, mul_assoc,
      T.star_projChain_mul, mul_smul_comm, smul_smul, ← pow_succ']
  have hcomm := (T.mem_higherRelativeCommutant_iff _ y).1 hy
  show ∑ b ∈ B, _ = _
  calc ∑ b ∈ B, T.shiftIncl i d b * (T.incl (i + d + 1) w * T.projChain i d) *
        T.shiftIncl i d (star b)
      = ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (d + 1) • ∑ b ∈ B, y * (T.shiftIncl i d b *
          T.inclLE (show i + 2 ≤ i + d + 2 by omega) (T.proj i) * T.shiftIncl i d (star b)) := by
        rw [hwC, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc (T.shiftIncl i d b) y, hcomm b]
        simp only [mul_assoc]
    _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

theorem shiftDown_mem {y : T.obj (i + d + 2)}
    (hy : y ∈ T.higherRelativeCommutant (show i + 1 ≤ i + d + 2 by omega)) :
    ∃ w ∈ T.higherRelativeCommutant (show i ≤ i + d + 1 by omega),
      T.incl (i + d + 1) w = T.shiftDown y := by
  obtain ⟨w, hw⟩ : T.shiftDown (i := i) (d := d) y ∈ Set.range (T.incl (i + d + 1)) := by
    rw [shiftDown_apply, ← T.coe_sub]
    exact ((T.sub (i + d + 1)).condExp _).2
  refine ⟨w, (T.mem_higherRelativeCommutant_iff _ w).2 fun a =>
    injective_of_tr_eq _ (T.tr_incl (i + d + 1)) ?_, hw⟩
  set A := T.inclLE (show i ≤ i + d + 2 by omega) a with hA
  have hA' : T.incl (i + d + 1) (T.inclLE (show i ≤ i + d + 1 by omega) a) = A := by
    rw [hA, T.inclLE_succ (show i ≤ i + d + 1 by omega)]; rfl
  have hmem : A ∈ T.sub (i + d + 1) := by
    rw [← SetLike.mem_coe, T.coe_sub, ← hA']; exact ⟨_, rfl⟩
  have hAy : A * y = y * A := by
    rw [hA, ← T.inclLE_trans i.le_succ (show i + 1 ≤ i + d + 2 by omega), StarAlgHom.comp_apply]
    exact (T.mem_higherRelativeCommutant_iff _ y).1 hy _
  have hAC : A * star (T.projChain i d) = star (T.projChain i d) * A := by
    have h := congrArg star (T.inclLE_mul_projChain (i := i) d (star a))
    simp only [star_mul, map_star, star_star] at h
    exact h.symm
  rw [map_mul, map_mul, hA', hw, shiftDown_apply]
  have h1 := congrArg Subtype.val ((T.sub (i + d + 1)).condExp_mul_left ⟨A, hmem⟩
    (y * star (T.projChain i d)))
  have h2 := congrArg Subtype.val ((T.sub (i + d + 1)).condExp_mul_right
    (y * star (T.projChain i d)) ⟨A, hmem⟩)
  simp only [MulMemClass.coe_mul] at h1 h2
  rw [← h1, ← h2, ← mul_assoc, hAy, mul_assoc, hAC, ← mul_assoc]

/-- The shift is a bijection between the relative commutants. -/
theorem exists_linearEquiv_shift {B₀ : Finset M} (hB₀ : N.IsPimsnerPopaBasis B₀) (i d : ℕ) :
    Nonempty (T.higherRelativeCommutant (show i ≤ i + d + 1 by omega) ≃ₗ[ℂ]
      T.higherRelativeCommutant (show i + 1 ≤ i + d + 2 by omega)) := by
  obtain ⟨B, hB⟩ := T.exists_pimsnerPopaBasis hB₀ i
  let f : T.higherRelativeCommutant (show i ≤ i + d + 1 by omega) →ₗ[ℂ]
      T.higherRelativeCommutant (show i + 1 ≤ i + d + 2 by omega) :=
    { toFun := fun x => ⟨T.shiftUp B x.1, T.shiftUp_mem hB x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (T.shiftUp B) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (T.shiftUp B) c x.1) }
  have hc : ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (d + 1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 T.inv_index_pos.ne')
  refine ⟨LinearEquiv.ofBijective f ⟨fun x x' hxx' => ?_, fun y => ?_⟩⟩
  · have h := congrArg (fun z => T.shiftDown (Subtype.val z)) hxx'
    change T.shiftDown (T.shiftUp B x.1) = T.shiftDown (T.shiftUp B x'.1) at h
    rw [T.shiftDown_shiftUp hB x.2, T.shiftDown_shiftUp hB x'.2] at h
    exact Subtype.ext (injective_of_tr_eq _ (T.tr_incl _) (smul_right_injective _ hc h))
  · obtain ⟨w, hw, hwy⟩ := T.shiftDown_mem y.2
    refine ⟨(((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (d + 1))⁻¹ • ⟨w, hw⟩, Subtype.ext ?_⟩
    show T.shiftUp B ((((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (d + 1))⁻¹ • w) = y.1
    rw [map_smul, T.shiftUp_eq hB y.2 hwy, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem eq_smul_one_of_mem_center {i : ℕ} {x : T.obj i}
    (hx : x ∈ T.higherRelativeCommutant (le_refl i)) : ∃ c : ℂ, x = c • 1 := by
  have hc : x ∈ Set.center (T.obj i) := Semigroup.mem_center_iff.2 fun a => by
    simpa using (T.mem_higherRelativeCommutant_iff le_rfl x).1 hx a
  rw [IIOneFactor.center_eq] at hc
  obtain ⟨c, rfl⟩ := hc
  exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩

/-- The relative commutants `P_i′ ∩ P_{i+k}` are finite dimensional, of a dimension that does not
depend on `i`. -/
theorem finrank_higherRelativeCommutant {B₀ : Finset M} (hB₀ : N.IsPimsnerPopaBasis B₀)
    (i k : ℕ) :
    FiniteDimensional ℂ (T.higherRelativeCommutant (Nat.le_add_right i k)) ∧
      Module.finrank ℂ (T.higherRelativeCommutant (Nat.le_add_right i k)) =
        Module.finrank ℂ (T.evenRow k) := by
  rcases k with - | d
  · have key : ∀ i, FiniteDimensional ℂ (T.higherRelativeCommutant (le_refl i)) ∧
        Module.finrank ℂ (T.higherRelativeCommutant (le_refl i)) = 1 := fun i => by
      have hne : (1 : T.higherRelativeCommutant (le_refl i)) ≠ 0 := fun h0 => by
        have h1 := tr_one (M := T.obj i)
        rw [show (1 : T.obj i) = 0 from congrArg Subtype.val h0, map_zero] at h1
        exact zero_ne_one h1
      have h1 := finrank_eq_one 1 hne fun x =>
        (T.eq_smul_one_of_mem_center x.2).imp fun c hc => (Subtype.ext hc : x = c • 1).symm
      exact ⟨Module.finite_of_finrank_eq_succ h1, h1⟩
    exact ⟨(key i).1, (key i).2.trans (key 0).2.symm⟩
  induction i with
  | zero =>
    have key : ∀ n, n = d + 1 → ∀ h : 0 ≤ n,
        FiniteDimensional ℂ (T.higherRelativeCommutant h) ∧
          Module.finrank ℂ (T.higherRelativeCommutant h) =
            Module.finrank ℂ (T.evenRow (d + 1)) := by
      rintro n rfl h
      exact ⟨T.finiteDimensional_evenRow (d + 1), rfl⟩
    exact key _ (Nat.zero_add _) _
  | succ i ih =>
    obtain ⟨e⟩ := T.exists_linearEquiv_shift hB₀ i d
    have hcast : ∀ (n : ℕ) (h : i + 1 ≤ n), n = i + d + 2 →
        Nonempty (T.higherRelativeCommutant h ≃ₗ[ℂ]
          T.higherRelativeCommutant (show i + 1 ≤ i + d + 2 by omega)) := by
      rintro n h rfl
      exact ⟨LinearEquiv.refl ℂ _⟩
    obtain ⟨c⟩ := hcast (i + 1 + (d + 1)) (Nat.le_add_right _ _) (by omega)
    have : FiniteDimensional ℂ (T.higherRelativeCommutant (Nat.le_add_right i (d + 1))) := ih.1
    exact ⟨(e.trans c.symm).finiteDimensional, (e.trans c.symm).finrank_eq.symm.trans ih.2⟩

/-- An irreducible subfactor has only irreducible steps in its tower. -/
theorem exists_eq_smul_one_of_irreducible {B₀ : Finset M} (hB₀ : N.IsPimsnerPopaBasis B₀)
    (hirr : ∀ x : M, x ∈ N.relativeCommutant → ∃ c : ℂ, x = c • 1) (n : ℕ) {x : T.obj (n + 1)}
    (hx : x ∈ T.higherRelativeCommutant n.le_succ) : ∃ c : ℂ, x = c • 1 := by
  have h0 : Module.finrank ℂ (T.evenRow 1) = 1 := by
    have hne : (1 : T.evenRow 1) ≠ 0 := fun h0 => by
      have h1 := tr_one (M := T.obj 1)
      rw [show (1 : T.obj 1) = 0 from congrArg Subtype.val h0, map_zero] at h1
      exact zero_ne_one h1
    refine finrank_eq_one 1 hne fun z => ?_
    obtain ⟨m, hm⟩ := EquivLike.surjective T.iso₁ z.1
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, m = c • 1 := by
      refine hirr m ((StarSubalgebra.mem_centralizer_iff ℂ).2 ?_)
      intro a ha
      have key : ∀ a : N, (a : M) * m = m * (a : M) := fun a => by
        refine EquivLike.injective T.iso₁ ?_
        rw [map_mul, map_mul, ← T.incl_iso₀, hm]
        have h := (T.mem_higherRelativeCommutant_iff _ z.1).1 z.2 (T.iso₀ a)
        rwa [T.inclLE_succ le_rfl, T.inclLE_self, StarAlgHom.comp_id] at h
      exact ⟨key ⟨a, ha⟩, key ⟨star a, star_mem ha⟩⟩
    exact ⟨c, Subtype.ext (by rw [← hm]; simp)⟩
  obtain ⟨hf, hr⟩ := T.finrank_higherRelativeCommutant hB₀ n 1
  rw [h0] at hr
  have hne : (1 : T.higherRelativeCommutant (Nat.le_add_right n 1)) ≠ 0 := fun h0 => by
    have h1 := tr_one (M := T.obj (n + 1))
    rw [show (1 : T.obj (n + 1)) = 0 from congrArg Subtype.val h0, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hr ⟨x, hx⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end JonesTower

end Canon.Subfactor

end
