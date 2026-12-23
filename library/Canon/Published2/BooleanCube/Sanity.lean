/-
Tests for the degree of functions on the Boolean cube.
-/
import Canon.Published2.BooleanCube
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Function.DependsOn

/-!
# Tests for `Published2.BooleanCube.degreeLE`

* The functions of degree at most `d` are the linear combinations of the functions that depend on
  at most `d` coordinates.  Over a ring in which `2` is invertible they are also the combinations of
  the characters of at most `d` coordinates, the definition by the Fourier expansion.
* They are the functions whose alternating sums over the faces of dimension above `d` vanish.
* Degree zero means constant, and every function of `n` coordinates has degree at most `n`.
* A product of `m` coordinates has degree `m` and no less; the exclusive or of two coordinates has
  degree two over the integers and degree one modulo two.
-/

namespace Published2.BooleanCube.Sanity

open MvPolynomial

variable {ι R : Type*} [CommRing R]

/-- A function has degree at most `d` when a polynomial of total degree at most `d` has its values
at the points with coordinates `0` and `1`. -/
theorem mem_iff {d : ℕ} {f : (ι → Bool) → R} :
    f ∈ degreeLE ι R d ↔ ∃ p : MvPolynomial ι R, p.totalDegree ≤ d ∧
      ∀ x, f x = eval (fun i => if x i then 1 else 0) p := by
  simp only [degreeLE, Submodule.mem_map, mem_restrictTotalDegree]
  refine exists_congr fun p => and_congr_right fun _ => ⟨?_, fun h => funext fun x => (h x).symm⟩
  rintro rfl x
  rfl

/-- A product of coordinates, as a function on the cube: `1` where they are all `1`. -/
def product (R : Type*) [CommRing R] (S : Finset ι) : (ι → Bool) → R :=
  fun x => ∏ i ∈ S, if x i then 1 else 0

/-- A product of linear functions of the coordinates in `S` has degree at most the size of `S`. -/
theorem prod_affine_mem {d : ℕ} {S : Finset ι} (h : S.card ≤ d) (a b : ι → R) :
    (fun x => ∏ i ∈ S, (a i + b i * if x i then 1 else 0)) ∈ degreeLE ι R d := by
  refine mem_iff.2 ⟨∏ i ∈ S, (C (a i) + C (b i) * X i), ?_, fun x => by simp⟩
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul S _ 1 fun i _ => ?_).trans
    (by simpa using h))
  refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (X i : MvPolynomial ι R) 0]
  · simp

/-- A product of at most `d` coordinates has degree at most `d`. -/
theorem product_mem {d : ℕ} {S : Finset ι} (h : S.card ≤ d) : product R S ∈ degreeLE ι R d := by
  have := prod_affine_mem (R := R) h 0 1
  simp only [Pi.zero_apply, Pi.one_apply, zero_add, one_mul] at this
  exact this

/-- The functions of degree at most `d` are the combinations of products of at most `d`
coordinates. -/
theorem eq_span_product (d : ℕ) :
    degreeLE ι R d = Submodule.span R {f | ∃ S : Finset ι, S.card ≤ d ∧ f = product R S} := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨p, hp, h⟩ := mem_iff.1 hf
    have e : f = ∑ m ∈ p.support, p.coeff m • product R m.support := by
      funext x
      rw [h, eval_eq, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, product]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      split_ifs
      · exact one_pow _
      · exact zero_pow (Finsupp.mem_support_iff.1 hi)
    rw [e]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨m.support, le_trans ?_ ((le_totalDegree hm).trans hp), rfl⟩)
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  · rintro f ⟨S, hS, rfl⟩
    exact product_mem hS

/-- **A function has degree at most `d` exactly when it is a combination of functions each of which
depends on at most `d` coordinates.** -/
theorem eq_span_dependsOn (d : ℕ) :
    degreeLE ι R d =
      Submodule.span R {f | ∃ S : Finset ι, S.card ≤ d ∧ DependsOn f (S : Set ι)} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [eq_span_product]
    refine Submodule.span_mono ?_
    rintro f ⟨S, hS, rfl⟩
    exact ⟨S, hS, fun x y h => Finset.prod_congr rfl fun i hi => by rw [h i hi]⟩
  · rintro f ⟨S, hS, hf⟩
    have e : f = ∑ T ∈ S.powerset, f (fun i => decide (i ∈ T)) • fun x : ι → Bool =>
        ∏ i ∈ S, ((if i ∈ T then 0 else 1) + (if i ∈ T then 1 else -1) * if x i then 1 else 0) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (S.filter fun i => x i)]
      · rw [Pi.smul_apply, smul_eq_mul, Finset.prod_eq_one, mul_one]
        · exact hf fun i hi => by simp [Finset.mem_coe.1 hi]
        · intro i hi
          by_cases hx : x i <;> simp [hi, hx]
      · intro T hT hne
        rw [Pi.smul_apply, smul_eq_mul]
        obtain ⟨i, hi, h⟩ : ∃ i ∈ S, ¬ (i ∈ T ↔ x i = true) := by
          by_contra! h
          refine hne (Finset.ext fun i => ?_)
          rw [Finset.mem_filter]
          exact ⟨fun hi => ⟨Finset.mem_powerset.1 hT hi, (h i (Finset.mem_powerset.1 hT hi)).1 hi⟩,
            fun hi => (h i hi.1).2 hi.2⟩
        rw [Finset.prod_eq_zero hi, mul_zero]
        by_cases hx : x i <;> by_cases hT' : i ∈ T <;> simp_all
      · intro h
        exact absurd (Finset.mem_powerset.2 (Finset.filter_subset _ _)) h
    rw [e]
    exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (prod_affine_mem hS _ _)

/-- The character of the coordinates in `S`: the product of the signs `1`, for a coordinate `0`, and
`-1`, for a coordinate `1`. -/
def character (R : Type*) [CommRing R] (S : Finset ι) : (ι → Bool) → R :=
  fun x => ∏ i ∈ S, if x i then -1 else 1

/-- The sign of a coordinate is a linear function of it. -/
theorem character_eq (S : Finset ι) :
    character R S = fun x => ∏ i ∈ S, (1 + -2 * if x i then 1 else 0) := by
  funext x
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- **The degree by the Fourier expansion.**  Where `2` is invertible, as over the real numbers, the
functions of degree at most `d` are the combinations of the characters of at most `d`
coordinates. -/
theorem eq_span_character [Invertible (2 : R)] (d : ℕ) :
    degreeLE ι R d = Submodule.span R {f | ∃ S : Finset ι, S.card ≤ d ∧ f = character R S} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [eq_span_product, Submodule.span_le]
    rintro f ⟨S, hS, rfl⟩
    have e : product R S =
        ∑ T ∈ S.powerset, ((⅟2 : R) ^ S.card * (-1) ^ T.card) • character R T := by
      funext x
      have h : ∀ i, (if x i then 1 else 0 : R) = ⅟2 * (-(if x i then -1 else 1) + 1) := by
        intro i
        by_cases hx : x i
        · simp only [hx, if_true, neg_neg, one_add_one_eq_two, invOf_mul_self]
        · simp [hx]
      simp only [product, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, character]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [one_pow, mul_one, Finset.prod_neg, mul_assoc]
    rw [e]
    exact Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨T, (Finset.card_le_card (Finset.mem_powerset.1 hT)).trans hS, rfl⟩)
  · rintro f ⟨S, hS, rfl⟩
    rw [character_eq]
    exact prod_affine_mem hS _ _

/-- The alternating sum of a function over the face of the cube through `x` in the directions of the
coordinates in `S`. -/
def faceSum [DecidableEq ι] (S : Finset ι) (x : ι → Bool) (f : (ι → Bool) → R) : R :=
  ∑ T ∈ S.powerset, (-1) ^ T.card * f fun i => if i ∈ S then decide (i ∈ T) else x i

/-- The alternating sums of a function of degree at most `d` over the faces of dimension above `d`
vanish. -/
theorem faceSum_eq_zero [DecidableEq ι] {d : ℕ} {f : (ι → Bool) → R} (hf : f ∈ degreeLE ι R d)
    {S : Finset ι} (hS : d < S.card) (x : ι → Bool) : faceSum S x f = 0 := by
  rw [eq_span_dependsOn] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, hU, hf⟩ := hf
    obtain ⟨i, hi, hiU⟩ : ∃ i ∈ S, i ∉ U := by
      by_contra! h
      exact absurd (Finset.card_le_card h) (by omega)
    rw [faceSum, ← Finset.insert_erase hi, Finset.sum_powerset_insert (Finset.notMem_erase i S),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hiT : i ∉ T := fun h => Finset.notMem_erase i S (Finset.mem_powerset.1 hT h)
    rw [Finset.card_insert_of_notMem hiT, pow_succ, mul_neg_one, neg_mul, add_neg_eq_zero]
    congr 1
    refine hf fun j hj => ?_
    have hji : j ≠ i := fun h => hiU (h ▸ hj)
    simp [hji]
  | zero => simp [faceSum]
  | add f g _ _ hf hg =>
    have : faceSum S x (f + g) = faceSum S x f + faceSum S x g := by
      simp only [faceSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [this, hf, hg, add_zero]
  | smul a f _ hf =>
    have : faceSum S x (a • f) = a * faceSum S x f := by
      simp only [faceSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [this, hf, mul_zero]

/-- **A product of `m` coordinates has degree `m` and no less.** -/
theorem product_mem_iff [Nontrivial R] {d : ℕ} {S : Finset ι} :
    product R S ∈ degreeLE ι R d ↔ S.card ≤ d := by
  classical
  refine ⟨fun h => ?_, product_mem⟩
  by_contra! hS
  have h0 := faceSum_eq_zero h hS fun _ => false
  rw [faceSum, Finset.sum_eq_single S] at h0
  · rw [product, Finset.prod_eq_one fun i hi => by simp [hi], mul_one] at h0
    exact (isUnit_one.neg.pow S.card).ne_zero h0
  · intro T hT hne
    obtain ⟨i, hi, hiT⟩ : ∃ i ∈ S, i ∉ T := by
      by_contra! h
      exact hne ((Finset.mem_powerset.1 hT).antisymm h)
    rw [product, Finset.prod_eq_zero hi (by simp [hi, hiT]), mul_zero]
  · exact fun h => absurd (Finset.mem_powerset_self S) h

/-- Value. The functions of degree zero are the constant ones. -/
theorem mem_zero_iff {f : (ι → Bool) → R} : f ∈ degreeLE ι R 0 ↔ ∃ c, ∀ x, f x = c := by
  constructor
  · intro hf
    obtain ⟨p, hp, h⟩ := mem_iff.1 hf
    rw [Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at hp
    exact ⟨p.coeff 0, fun x => by rw [h, hp]; simp⟩
  · rintro ⟨c, hc⟩
    exact mem_iff.2 ⟨C c, by simp, fun x => by simp [hc]⟩

/-- Value. Every function of `n` coordinates has degree at most `n`. -/
theorem degreeLE_card [Fintype ι] : degreeLE ι R (Fintype.card ι) = ⊤ := by
  rw [eq_top_iff, eq_span_dependsOn]
  exact fun f _ => Submodule.subset_span
    ⟨Finset.univ, le_rfl, fun x y h => congrArg f (funext fun i => h i (by simp))⟩

/-- The submodules grow with the degree. -/
theorem degreeLE_mono {d e : ℕ} (h : d ≤ e) : degreeLE ι R d ≤ degreeLE ι R e := by
  intro f hf
  obtain ⟨p, hp, hpf⟩ := mem_iff.1 hf
  exact mem_iff.2 ⟨p, hp.trans h, hpf⟩

/-- Degrees add in products. -/
theorem mul_mem {d e : ℕ} {f g : (ι → Bool) → R} (hf : f ∈ degreeLE ι R d)
    (hg : g ∈ degreeLE ι R e) : f * g ∈ degreeLE ι R (d + e) := by
  obtain ⟨p, hp, hpf⟩ := mem_iff.1 hf
  obtain ⟨q, hq, hqg⟩ := mem_iff.1 hg
  exact mem_iff.2 ⟨p * q, (totalDegree_mul p q).trans (add_le_add hp hq), fun x => by
    rw [Pi.mul_apply, hpf, hqg, map_mul]⟩

/-- Value. Over the integers the exclusive or of two coordinates, with the values `0` and `1`, is
not of degree one. -/
theorem exclusiveOr_notMem :
    (fun x : Fin 2 → Bool => if x 0 = x 1 then (0 : ℤ) else 1) ∉ degreeLE (Fin 2) ℤ 1 := by
  intro h
  have := faceSum_eq_zero h (S := Finset.univ) (by decide) fun _ => false
  revert this
  decide

/-- Value. Modulo two it is the sum of the coordinates, so that it has degree one. -/
theorem exclusiveOr_mem_two :
    (fun x : Fin 2 → Bool => if x 0 = x 1 then (0 : ZMod 2) else 1) ∈
      degreeLE (Fin 2) (ZMod 2) 1 := by
  have e : (fun x : Fin 2 → Bool => if x 0 = x 1 then (0 : ZMod 2) else 1) =
      product (ZMod 2) {0} + product (ZMod 2) {1} := by decide
  rw [e]
  exact Submodule.add_mem _ (product_mem (by simp)) (product_mem (by simp))

/-- Value. A coordinate with the values `0` and `1` has degree one over the integers. -/
theorem coordinate_mem :
    (fun x : Fin 1 → Bool => if x 0 then (1 : ℤ) else 0) ∈ degreeLE (Fin 1) ℤ 1 := by
  have e : (fun x : Fin 1 → Bool => if x 0 then (1 : ℤ) else 0) = product ℤ {0} := by decide
  rw [e]
  exact product_mem (by simp)

end Published2.BooleanCube.Sanity
