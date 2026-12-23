import Canon.Other.Proofs.Lemmas.Subfactor.CommutantShift
import Canon.Other.Proofs.Lemmas.Subfactor.TowerBasis

/-!
# From one row of a Jones tower to the other

Turning one strand around, `y ↦ y e₁ ⋯ e_k` is a bijection of `M′ ∩ M_k` onto `N′ ∩ M_{k-1}`, so
the two algebras have the same dimension. Conjugation by `e₁ ⋯ e_{k+1}` followed by averaging
over a basis carries `N′ ∩ M_{k-1}` into `M′ ∩ M_{k+1}`, so where one row consists of its basic
ideal, so does the other one level up.

## Main results

* `Canon.Subfactor.JonesTower.finrank_one_eq_zero`
* `Canon.Subfactor.JonesTower.one_mem_basicIdeal_zero_succ`, `one_mem_basicIdeal_one_succ`
-/

noncomputable section

open scoped ComplexOrder ENNReal

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra Averaging

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- The product `e₁ e₂ ⋯ e_{n+1}`. -/
def projWord : ∀ n, T.obj (n + 2)
  | 0 => T.proj 0
  | n + 1 => T.incl (n + 2) (projWord n) * T.proj (n + 1)

/-- The word ends in its last projection. -/
theorem projWord_mul_proj : ∀ n, T.projWord n * T.proj n = T.projWord n
  | 0 => (T.isBasicConstruction 0).proj_mul_self
  | n + 1 => by rw [projWord, mul_assoc, (T.isBasicConstruction (n + 1)).proj_mul_self]

/-- The word begins with the first projection. -/
theorem projIn_mul_projWord :
    ∀ n, T.projIn (show 0 + 2 ≤ n + 2 by omega) * T.projWord n = T.projWord n
  | 0 => (congrArg (· * T.proj 0) (T.projIn_self 0)).trans (T.isBasicConstruction 0).proj_mul_self
  | n + 1 => by
    rw [projWord, ← mul_assoc, ← T.incl_projIn (show 0 + 2 ≤ n + 2 by omega), ← map_mul,
      projIn_mul_projWord n]

/-- The word commutes with `N`. -/
theorem commute_projWord : ∀ (n : ℕ) (a : T.obj 0),
    T.inclLE (Nat.zero_le (n + 2)) a * T.projWord n =
      T.projWord n * T.inclLE (Nat.zero_le (n + 2)) a
  | 0, a => (T.commute_proj_inclLE le_rfl a).symm
  | n + 1, a => by
    rw [projWord, T.inclLE_succ (Nat.zero_le (n + 2)), StarAlgHom.comp_apply, ← mul_assoc,
      ← map_mul, commute_projWord n a, map_mul, mul_assoc, mul_assoc]
    congr 1
    rw [← StarAlgHom.comp_apply, ← T.inclLE_succ (Nat.zero_le (n + 2))]
    exact (T.commute_proj_inclLE (Nat.zero_le (n + 1)) a).symm

/-- The word is a multiple of a partial isometry from its last projection. -/
theorem star_projWord_mul : ∀ n,
    star (T.projWord n) * T.projWord n = ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ n • T.proj n
  | 0 => by
    rw [projWord, (T.isBasicConstruction 0).proj_star, (T.isBasicConstruction 0).proj_mul_self,
      pow_zero, one_smul]
  | n + 1 => by
    rw [projWord, star_mul, (T.isBasicConstruction (n + 1)).proj_star, ← map_star, mul_assoc,
      ← mul_assoc (T.incl _ _) (T.incl _ _), ← map_mul, star_projWord_mul n, map_smul,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc, T.proj_succ_mul_proj_mul_proj_succ, smul_smul,
      ← pow_succ]

/-- The word is a multiple of a partial isometry onto the first projection. -/
theorem projWord_mul_star : ∀ n,
    T.projWord n * star (T.projWord n) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ n • T.projIn (show 0 + 2 ≤ n + 2 by omega)
  | 0 => by
    rw [projWord, (T.isBasicConstruction 0).proj_star, (T.isBasicConstruction 0).proj_mul_self,
      pow_zero, one_smul]
    exact (T.projIn_self 0).symm
  | n + 1 => by
    have hw := T.projWord_mul_proj n
    have hs : T.proj n * star (T.projWord n) = star (T.projWord n) := by
      simpa [(T.isBasicConstruction n).proj_star] using congrArg star hw
    calc T.projWord (n + 1) * star (T.projWord (n + 1))
        = T.incl (n + 2) (T.projWord n * T.proj n) * T.proj (n + 1) *
            T.incl (n + 2) (T.proj n * star (T.projWord n)) := by
          rw [hw, hs, projWord, star_mul, (T.isBasicConstruction (n + 1)).proj_star, ← map_star,
            mul_assoc, ← mul_assoc (T.proj (n + 1)) (T.proj (n + 1)),
            (T.isBasicConstruction (n + 1)).proj_mul_self, mul_assoc]
      _ = T.incl (n + 2) (T.projWord n) * (T.incl (n + 2) (T.proj n) * T.proj (n + 1) *
            T.incl (n + 2) (T.proj n)) * T.incl (n + 2) (star (T.projWord n)) := by
          simp only [map_mul, mul_assoc]
      _ = _ := by
          rw [T.proj_mul_proj_succ_mul_proj, mul_smul_comm, smul_mul_assoc, ← map_mul, hw,
            ← map_mul, projWord_mul_star n, map_smul, smul_smul, ← pow_succ', T.incl_projIn]

/-- The inclusions of a tower are injective. -/
theorem inclLE_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (T.inclLE h) :=
  injective_of_tr_eq _ (T.tr_inclLE h)

/-- The first projection has the corner property in every later algebra. -/
theorem exists_projIn_mul_inclLE_mul {K : ℕ} (h : 0 + 2 ≤ K) (x : T.obj 1) :
    ∃ a ∈ Set.range (T.incl 0), T.projIn h * T.inclLE (show 1 ≤ K by omega) x * T.projIn h =
      T.inclLE (show 1 ≤ K by omega) a * T.projIn h := by
  obtain ⟨a, ha, hax⟩ := T.exists_proj_mul_incl_mul_proj 0 x
  refine ⟨a, ha, ?_⟩
  have h' := congrArg (T.inclLE h) hax
  have hj : ∀ z : T.obj 1, T.inclLE (show 1 ≤ K by omega) z = T.inclLE h (T.incl 1 z) := fun z => by
    rw [← T.inclLE_trans (Nat.le_succ 1) h, T.inclLE_succ le_rfl, T.inclLE_self]
    rfl
  simpa only [map_mul, ← hj, projIn] using h'

/-- An element of `M` is determined by its product with the first projection in a later algebra. -/
theorem inclLE_mul_projIn_injective {K : ℕ} (h : 0 + 2 ≤ K) (x y : T.obj 1)
    (hxy : T.inclLE (show 1 ≤ K by omega) x * T.projIn h =
      T.inclLE (show 1 ≤ K by omega) y * T.projIn h) : x = y := by
  refine (T.isBasicConstruction 0).ι_mul_proj_injective (T.inclLE_injective h ?_)
  rw [map_mul, map_mul]
  simpa only [← StarAlgHom.comp_apply, ← T.inclLE_trans (Nat.le_succ 1) h, T.inclLE_succ le_rfl,
    T.inclLE_self, StarAlgHom.comp_id, projIn] using hxy

/-- A basis of `M` over `N` in a later algebra. -/
theorem sum_inclLE_basis {K : ℕ} (h : 0 + 2 ≤ K) {m : ℕ} {b : Fin m → T.obj 1}
    (hsum : ∑ i, T.incl 1 (b i) * T.proj 0 * T.incl 1 (star (b i)) = 1) :
    ∑ i, T.inclLE (show 1 ≤ K by omega) (b i) * T.projIn h *
      T.inclLE (show 1 ≤ K by omega) (star (b i)) = 1 := by
  have h' := congrArg (T.inclLE h) hsum
  simpa only [map_sum, map_mul, map_one, ← StarAlgHom.comp_apply,
    ← T.inclLE_trans (Nat.le_succ 1) h, T.inclLE_succ le_rfl, T.inclLE_self, StarAlgHom.comp_id,
    projIn] using h'

/-- In `P_n` the range of `N` in `M` is the range of `N`. -/
theorem inclLE_incl_zero {K : ℕ} (h : 1 ≤ K) (a : T.obj 0) :
    T.inclLE h (T.incl 0 a) = T.inclLE (Nat.zero_le K) a := by
  rw [← T.inclLE_trans (Nat.zero_le 1) h, StarAlgHom.comp_apply, T.inclLE_succ le_rfl,
    T.inclLE_self]
  rfl

/-- The first projection commutes with `N`. -/
theorem projIn_mul_inclLE_incl {K : ℕ} (h : 0 + 2 ≤ K) :
    ∀ a ∈ Set.range (T.incl 0), T.projIn h * T.inclLE (show 1 ≤ K by omega) a =
      T.inclLE (show 1 ≤ K by omega) a * T.projIn h := by
  rintro _ ⟨a, rfl⟩
  rw [T.inclLE_incl_zero, ← T.inclLE_trans (Nat.zero_le 2) h, StarAlgHom.comp_apply, projIn,
    ← map_mul, ← map_mul]
  exact congrArg (T.inclLE h) (T.commute_proj_inclLE le_rfl a)

/-- The average over a basis lands in the commutant of `M`. -/
theorem average_mem {K : ℕ} (h : 0 + 2 ≤ K) {m : ℕ} {b : Fin m → T.obj 1}
    (hsum : ∑ i, T.incl 1 (b i) * T.proj 0 * T.incl 1 (star (b i)) = 1) {y : T.obj K}
    (hye : y * T.projIn h = y) (hy : y ∈ T.higherRelativeCommutant (Nat.zero_le K)) :
    average (T.inclLE (show 1 ≤ K by omega)) b y ∈
      T.higherRelativeCommutant (show 1 ≤ K by omega) :=
  (T.mem_higherRelativeCommutant_iff _ _).2 fun x =>
    average_commute (T.exists_projIn_mul_inclLE_mul h) (T.inclLE_mul_projIn_injective h)
      (T.sum_inclLE_basis h hsum) (T.projIn_mul_inclLE_incl h) hye
      (by
        rintro _ ⟨a, rfl⟩
        rw [T.inclLE_incl_zero]
        exact (T.mem_higherRelativeCommutant_iff _ y).1 hy a) x

/-- Only `N′ ∩ N` is one dimensional for certain. -/
theorem finrank_higherRelativeCommutant_self (n : ℕ) :
    Module.finrank ℂ (T.higherRelativeCommutant (le_refl n)) = 1 := by
  refine finrank_eq_one 1 (fun h => ?_) fun q => ?_
  · simpa [show (1 : T.obj n) = 0 from congrArg Subtype.val h] using tr_one (M := T.obj n)
  · obtain ⟨c, hc⟩ := T.exists_algebraMap_eq_self n q
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

/-- The algebras `M′ ∩ M_k` and `N′ ∩ M_{k-1}` have the same dimension. -/
theorem finrank_one_eq_zero : ∀ k : ℕ,
    Module.finrank ℂ (T.higherRelativeCommutant (Nat.le_add_left 1 k)) =
      Module.finrank ℂ (T.higherRelativeCommutant (Nat.zero_le k))
  | 0 => by rw [T.finrank_higherRelativeCommutant_self 0,
      show (Nat.le_add_left 1 0) = le_refl 1 from rfl, T.finrank_higherRelativeCommutant_self 1]
  | n + 1 => by
    set w := T.projWord n
    set c : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ n with hc
    have hc0 : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 T.inv_index_pos.ne')
    have hP := T.isBasicConstruction n
    obtain ⟨m, b, hsum⟩ := T.exists_fin_basis 0
    have h02 : 0 + 2 ≤ n + 2 := by omega
    have hzero : ∀ {y : T.obj (n + 2)}, y ∈ T.higherRelativeCommutant (Nat.zero_le (n + 2)) →
        ∃ z ∈ T.higherRelativeCommutant (Nat.zero_le (n + 1)),
          y * w = T.incl (n + 1) z * T.proj n := fun {y} hy => by
      obtain ⟨z, hz, hyz⟩ := T.exists_pushdown_mem (Nat.zero_le n)
        (x := y * w) (mul_mem hy ((T.mem_higherRelativeCommutant_iff _ w).2 (T.commute_projWord n)))
      exact ⟨z, hz, by rw [← hyz, mul_assoc, T.projWord_mul_proj]⟩
    have hodd : ∀ {y : T.obj (n + 2)}, y ∈ T.higherRelativeCommutant (Nat.le_add_left 1 (n + 1)) →
        y ∈ T.higherRelativeCommutant (Nat.zero_le (n + 2)) := fun {y} hy =>
      (T.mem_higherRelativeCommutant_iff _ y).2 fun a => by
        rw [← T.inclLE_incl_zero (show 1 ≤ n + 2 by omega)]
        exact (T.mem_higherRelativeCommutant_iff _ y).1 hy _
    choose G hG hGw using fun y : T.higherRelativeCommutant (Nat.le_add_left 1 (n + 1)) =>
      hzero (hodd y.2)
    let g : T.higherRelativeCommutant (Nat.le_add_left 1 (n + 1)) →ₗ[ℂ]
        T.higherRelativeCommutant (Nat.zero_le (n + 1)) :=
      { toFun := fun y => ⟨G y, hG y⟩
        map_add' := fun y y' => Subtype.ext (hP.ι_mul_proj_injective (by
          simp only [AddMemClass.coe_add, map_add, add_mul, ← hGw]))
        map_smul' := fun r y => Subtype.ext (hP.ι_mul_proj_injective (by
          simp only [SetLike.val_smul, map_smul, smul_mul_assoc, ← hGw, RingHom.id_apply])) }
    refine (LinearEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).2 fun y hy => ?_,
      fun z => ?_⟩).finrank_eq
    · have hyw : (y : T.obj (n + 2)) * w = 0 := by
        rw [hGw y, show G y = 0 from congrArg Subtype.val hy, map_zero, zero_mul]
      have hye : (y : T.obj (n + 2)) * T.projIn h02 = 0 := by
        have h := congrArg (fun x => x * star w) hyw
        simp only [zero_mul, mul_assoc, w, T.projWord_mul_star, mul_smul_comm, ← hc,
          smul_eq_zero] at h
        exact h.resolve_left hc0
      refine Subtype.ext ?_
      show (y : T.obj (n + 2)) = 0
      rw [← mul_one (y : T.obj (n + 2)), ← T.sum_inclLE_basis h02 hsum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← (T.mem_higherRelativeCommutant_iff _ _).1 y.2 (b i),
        mul_assoc _ (y : T.obj (n + 2)), hye, mul_zero, zero_mul]
    · set u := T.incl (n + 1) (z : T.obj (n + 1)) * star w
      have hue : u * T.projIn h02 = u := by
        have h := congrArg star (T.projIn_mul_projWord n)
        rw [star_mul, projIn, ← map_star, (T.isBasicConstruction 0).proj_star, ← projIn] at h
        simp only [u, w, mul_assoc, h]
      have humem : u ∈ T.higherRelativeCommutant (Nat.zero_le (n + 2)) := by
        refine mul_mem ((T.mem_higherRelativeCommutant_iff _ _).2 fun a => ?_)
          (star_mem ((T.mem_higherRelativeCommutant_iff _ w).2 (T.commute_projWord n)))
        rw [T.inclLE_succ (Nat.zero_le (n + 1)), StarAlgHom.comp_apply, ← map_mul, ← map_mul,
          (T.mem_higherRelativeCommutant_iff _ _).1 z.2 a]
      refine ⟨c⁻¹ • ⟨average (T.inclLE (show 1 ≤ n + 2 by omega)) b u,
        T.average_mem h02 hsum hue humem⟩, Subtype.ext (hP.ι_mul_proj_injective ?_)⟩
      refine (hGw _).symm.trans ?_
      rw [SetLike.val_smul, smul_mul_assoc]
      calc c⁻¹ • (average (T.inclLE (show 1 ≤ n + 2 by omega)) b u * w)
          = c⁻¹ • (u * w) := by
            congr 1
            conv_lhs => rw [show w = T.projIn h02 * w from (T.projIn_mul_projWord n).symm,
              ← mul_assoc]
            rw [average_mul_proj (T.exists_projIn_mul_inclLE_mul h02)
              (T.inclLE_mul_projIn_injective h02) (T.sum_inclLE_basis h02 hsum) hue]
            rintro _ ⟨a, rfl⟩
            rw [T.inclLE_incl_zero]
            exact (T.mem_higherRelativeCommutant_iff _ u).1 humem a
        _ = T.incl (n + 1) z * T.proj n := by
            simp only [u, w, mul_assoc, T.star_projWord_mul, mul_smul_comm, smul_smul, ← hc,
              inv_mul_cancel₀ hc0, one_smul]

section ideals

variable (e₀ : ∀ k, T.higherRelativeCommutant (Nat.zero_le (k + 2)))
  (e₁ : ∀ k, T.higherRelativeCommutant (Nat.le_add_left 1 (k + 2)))
  (he₀ : ∀ k, (e₀ k : T.obj (k + 2)) = T.proj k)
  (he₁ : ∀ k, (e₁ k : T.obj (k + 3)) = T.proj (k + 1))

include he₀ he₁

/-- Where `M′ ∩ M_k` is its basic ideal, so is `N′ ∩ M_k`. -/
theorem one_mem_basicIdeal_zero_succ : ∀ {k : ℕ},
    (1 : T.higherRelativeCommutant (Nat.le_add_left 1 k)) ∈
      basicIdeal (A := fun k => T.higherRelativeCommutant (Nat.le_add_left 1 k)) e₁ k →
    (1 : T.higherRelativeCommutant (Nat.zero_le (k + 1))) ∈
      basicIdeal (A := fun k => T.higherRelativeCommutant (Nat.zero_le k)) e₀ (k + 1)
  | 0, h => absurd (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h)) fun h0 => by
      simpa [show (1 : T.obj 1) = 0 from h0] using tr_one (M := T.obj 1)
  | 1, h => absurd (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h)) fun h0 => by
      simpa [show (1 : T.obj 2) = 0 from h0] using tr_one (M := T.obj 2)
  | j + 2, h => by
    let f : T.higherRelativeCommutant (Nat.le_add_left 1 (j + 2)) →ₗ[ℂ]
        T.higherRelativeCommutant (Nat.zero_le (j + 3)) :=
      { toFun := fun y => ⟨y.1, (T.mem_higherRelativeCommutant_iff _ y.1).2 fun a => by
          rw [← T.inclLE_incl_zero (show 1 ≤ j + 3 by omega)]
          exact (T.mem_higherRelativeCommutant_iff _ _).1 y.2 _⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    suffices ∀ x ∈ basicIdeal (A := fun k => T.higherRelativeCommutant (Nat.le_add_left 1 k)) e₁
        (j + 2), f x ∈ basicIdeal (A := fun k => T.higherRelativeCommutant (Nat.zero_le k)) e₀
          (j + 3) from this 1 h
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      refine Submodule.subset_span ⟨(f a, f b), Subtype.ext ?_⟩
      simp [f, he₀, he₁]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Where `N′ ∩ M_{k-1}` is its basic ideal, so is `M′ ∩ M_{k+1}`. -/
theorem one_mem_basicIdeal_one_succ : ∀ {k : ℕ},
    (1 : T.higherRelativeCommutant (Nat.zero_le k)) ∈
      basicIdeal (A := fun k => T.higherRelativeCommutant (Nat.zero_le k)) e₀ k →
    (1 : T.higherRelativeCommutant (Nat.le_add_left 1 (k + 1))) ∈
      basicIdeal (A := fun k => T.higherRelativeCommutant (Nat.le_add_left 1 k)) e₁ (k + 1)
  | 0, h => absurd (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h)) fun h0 => by
      simpa [show (1 : T.obj 0) = 0 from h0] using tr_one (M := T.obj 0)
  | 1, h => absurd (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h)) fun h0 => by
      simpa [show (1 : T.obj 1) = 0 from h0] using tr_one (M := T.obj 1)
  | j + 2, h => by
    set w := T.projWord (j + 2)
    set C := T.proj (j + 2)
    set c : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (j + 2) with hc
    have hc0 : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 T.inv_index_pos.ne')
    have h02 : 0 + 2 ≤ j + 4 := by omega
    obtain ⟨m, b, hsum⟩ := T.exists_fin_basis 0
    let up : T.obj (j + 2) →⋆ₐ[ℂ] T.obj (j + 4) := (T.incl (j + 3)).comp (T.incl (j + 2))
    have hwe : T.projIn h02 * w = w := T.projIn_mul_projWord (j + 2)
    have hwe' : star w * T.projIn h02 = star w := by
      have h := congrArg star hwe
      rwa [star_mul, projIn, ← map_star, (T.isBasicConstruction 0).proj_star] at h
    have hCup : ∀ a, C * up a = up a * C := fun a => T.proj_mul_incl_incl (j + 2) a
    have hwmem : w ∈ T.higherRelativeCommutant (Nat.zero_le (j + 4)) :=
      (T.mem_higherRelativeCommutant_iff _ _).2 (T.commute_projWord (j + 2))
    let γ : T.higherRelativeCommutant (Nat.zero_le (j + 2)) →ₗ[ℂ] T.obj (j + 4) :=
      { toFun := fun a => w * up a.1 * star w
        map_add' := fun a a' => by simp [add_mul, mul_add]
        map_smul' := fun r a => by simp }
    have hγmem : ∀ a, γ a ∈ T.higherRelativeCommutant (Nat.zero_le (j + 4)) := fun a =>
      mul_mem (mul_mem hwmem ((T.mem_higherRelativeCommutant_iff _ _).2 fun x => by
        rw [T.inclLE_add_two (Nat.zero_le (j + 2))]
        show up _ * up a.1 = up a.1 * up _
        rw [← map_mul, ← map_mul, (T.mem_higherRelativeCommutant_iff _ _).1 a.2 x]))
        (star_mem hwmem)
    have hγr : ∀ a, γ a * T.projIn h02 = γ a := fun a => by
      show w * up a.1 * star w * _ = w * up a.1 * star w
      rw [mul_assoc, hwe']
    have hγl : ∀ a, T.projIn h02 * γ a = γ a := fun a => by
      show _ * (w * up a.1 * star w) = w * up a.1 * star w
      rw [← mul_assoc, ← mul_assoc, hwe]
    let Φ : T.higherRelativeCommutant (Nat.zero_le (j + 2)) →ₗ[ℂ]
        T.higherRelativeCommutant (Nat.le_add_left 1 (j + 3)) :=
      { toFun := fun a => ⟨average (T.inclLE (show 1 ≤ j + 4 by omega)) b (γ a),
          T.average_mem h02 hsum (hγr a) (hγmem a)⟩
        map_add' := fun a a' => Subtype.ext (by simp [average, mul_add, add_mul,
          Finset.sum_add_distrib])
        map_smul' := fun r a => Subtype.ext (by simp [average_smul]) }
    have hγmul : ∀ a a', γ a * γ a' = c • γ (a * a') := fun a a' => by
      show w * up a.1 * star w * (w * up a'.1 * star w) = c • (w * up (a * a').1 * star w)
      calc w * up a.1 * star w * (w * up a'.1 * star w)
          = w * up a.1 * (star w * w) * up a'.1 * star w := by simp only [mul_assoc]
        _ = c • (w * (up a.1 * C) * up a'.1 * star w) := by
            rw [show star w * w = c • C from T.star_projWord_mul (j + 2)]
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = _ := by
            rw [← hCup, ← mul_assoc w, show w * C = w from T.projWord_mul_proj (j + 2),
              MulMemClass.coe_mul, map_mul]
            simp only [mul_assoc]
    have hΦmul : ∀ a a', Φ a * Φ a' = c • Φ (a * a') := fun a a' => Subtype.ext (by
      show average _ b (γ a) * average _ b (γ a') = c • average _ b (γ (a * a'))
      rw [average_mul (T.exists_projIn_mul_inclLE_mul h02) (T.inclLE_mul_projIn_injective h02)
        (T.sum_inclLE_basis h02 hsum) (hγr a) (hγl a'), hγmul, average_smul]
      rintro _ ⟨x, rfl⟩
      rw [T.inclLE_incl_zero]
      exact (T.mem_higherRelativeCommutant_iff _ _).1 (hγmem a) x)
    have hΦone : Φ 1 = c • 1 := Subtype.ext (by
      show average _ b (w * up 1 * star w) = c • 1
      rw [map_one, mul_one, show w * star w = c • T.projIn h02 from T.projWord_mul_star (j + 2),
        average_smul]
      exact congrArg (c • ·) (T.sum_inclLE_basis h02 hsum))
    have hCA : C * γ (e₀ j) = γ (e₀ j) := by
      show C * (w * up (e₀ j).1 * star w) = w * up (e₀ j).1 * star w
      rw [he₀]
      set A := up (T.proj j)
      set B := T.incl (j + 3) (T.proj (j + 1))
      set v := up (T.projWord j)
      have hvA : v * A = v := by rw [← map_mul, T.projWord_mul_proj]
      have hwv : w = v * B * C := by
        show T.projWord (j + 2) = _
        rw [projWord, projWord, map_mul]
        rfl
      have hABA : A * B * A = ((N.index.toReal⁻¹ : ℝ) : ℂ) • A := by
        have h := congrArg (T.incl (j + 3)) (T.proj_mul_proj_succ_mul_proj j)
        simpa only [map_mul, map_smul, A, B, up, StarAlgHom.comp_apply] using h
      have hwA : w * A = ((N.index.toReal⁻¹ : ℝ) : ℂ) • (v * C) := by
        rw [hwv, mul_assoc (v * B) C A, show C * A = A * C from hCup _]
        calc v * B * (A * C) = v * A * B * (A * C) := by rw [hvA]
          _ = v * (A * B * A) * C := by simp only [mul_assoc]
          _ = _ := by rw [hABA, mul_smul_comm, smul_mul_assoc, hvA]
      rw [hwA, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc,
        show C * v = v * C from hCup _, mul_assoc v C C,
        (T.isBasicConstruction (j + 2)).proj_mul_self]
    have hΦe : e₁ (j + 1) * Φ (e₀ j) = Φ (e₀ j) := Subtype.ext (by
      show (e₁ (j + 1)).1 * average _ b (γ (e₀ j)) = average _ b (γ (e₀ j))
      rw [he₁, average, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc,
        T.commute_proj_inclLE (show 1 ≤ j + 2 by omega) (b i), mul_assoc _ C, hCA])
    suffices ∀ x ∈ basicIdeal (A := fun k => T.higherRelativeCommutant (Nat.zero_le k)) e₀
        (j + 2), Φ x ∈ basicIdeal (A := fun k => T.higherRelativeCommutant (Nat.le_add_left 1 k))
          e₁ (j + 3) by
      have h1 := this 1 h
      rw [hΦone] at h1
      exact (Submodule.smul_mem_iff _ hc0).1 h1
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨a, a'⟩, rfl⟩ := hx
      have h3 : Φ a * e₁ (j + 1) * (Φ (e₀ j) * Φ a') = (c * c) • Φ (a * e₀ j * a') := by
        rw [mul_assoc, ← mul_assoc (e₁ (j + 1)), hΦe, hΦmul, mul_smul_comm, hΦmul, smul_smul,
          mul_assoc]
      refine (Submodule.smul_mem_iff _ (mul_ne_zero hc0 hc0)).1 ?_
      rw [← h3]
      exact Submodule.subset_span ⟨(_, _), rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end ideals

end Canon.Subfactor.JonesTower

end
