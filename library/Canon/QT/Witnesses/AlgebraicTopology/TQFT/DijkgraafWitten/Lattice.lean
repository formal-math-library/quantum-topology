import Canon.Lemmas.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.Topology.EMetricSpace.Paracompact
import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Lattice
import Mathlib.Analysis.Normed.Lp.lpSpace


open Topology

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.DijkgraafWitten.Lattice

abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

theorem two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

def shiftFun (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

theorem memℓp_shiftFun (x : L2) : Memℓp (shiftFun x) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have hx := (memℓp_gen_iff two_toReal_pos).1 x.2
  exact (summable_nat_add_iff 1).1 (by simpa [shiftFun] using hx)

def shift : L2 →ₗ[ℝ] L2 where
  toFun x := ⟨shiftFun x, memℓp_shiftFun x⟩
  map_add' x y := by
    ext n; change shiftFun _ n = shiftFun _ n + shiftFun _ n; cases n <;> simp [shiftFun]
  map_smul' c x := by
    ext n; change shiftFun _ n = c • shiftFun _ n; cases n <;> simp [shiftFun]

theorem shift_apply_zero (x : L2) : shift x 0 = 0 := rfl

theorem shift_apply_succ (x : L2) (n : ℕ) : shift x (n + 1) = x n := rfl

theorem norm_shift (x : L2) : ‖shift x‖ = ‖x‖ := by
  have h1 := lp.norm_rpow_eq_tsum two_toReal_pos (shift x)
  have h2 := lp.norm_rpow_eq_tsum two_toReal_pos x
  have hs : Summable fun i ↦ ‖shift x i‖ ^ (2 : ENNReal).toReal :=
    (memℓp_gen_iff two_toReal_pos).1 (shift x).2
  rw [hs.tsum_eq_zero_add] at h1
  simp only [shift_apply_zero, shift_apply_succ, norm_zero] at h1
  rw [Real.zero_rpow two_toReal_pos.ne', zero_add, ← h2] at h1
  exact (Real.rpow_left_injOn two_toReal_pos.ne' |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 h1

theorem continuous_shift : Continuous shift :=
  AddMonoidHomClass.continuous_of_bound shift 1 fun x ↦ by rw [norm_shift, one_mul]

@[simp] theorem shift_apply_zero' (x : L2) : (shift x : ℕ → ℝ) 0 = 0 := rfl

@[simp] theorem shift_apply_succ' (x : L2) (n : ℕ) : (shift x : ℕ → ℝ) (n + 1) = x n := rfl

def e (k : ℕ) : L2 := lp.single 2 k (1 : ℝ)

theorem norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [e, lp.norm_single (by norm_num), norm_one]

theorem e_apply (k n : ℕ) : (e k : ℕ → ℝ) n = if n = k then 1 else 0 := by
  rw [e, lp.single_apply]
  split_ifs with h
  · subst h; exact Pi.single_eq_same _ _
  · exact Pi.single_eq_of_ne h _

theorem continuous_apply_L2 (n : ℕ) : Continuous fun x : L2 ↦ (x : ℕ → ℝ) n := by
  let f : L2 →+ ℝ :=
    { toFun x := x n, map_zero' := rfl, map_add' x y := rfl }
  exact AddMonoidHomClass.continuous_of_bound f 1 fun x ↦ by
    rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero x n

abbrev Sphere : Type := Metric.sphere (0 : L2) 1

theorem norm_sphere (x : Sphere) : ‖(x : L2)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

theorem sphere_ne_zero (x : Sphere) : (x : L2) ≠ 0 := by
  intro h; have := norm_sphere x; rw [h, norm_zero] at this; exact zero_ne_one this

def nrm (v : L2) : L2 := ‖v‖⁻¹ • v

theorem nrm_mem {v : L2} (hv : v ≠ 0) : nrm v ∈ Metric.sphere (0 : L2) 1 := by
  rw [mem_sphere_zero_iff_norm, nrm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem nrm_of_sphere (x : Sphere) : nrm x = x := by
  rw [nrm, norm_sphere, inv_one, one_smul]

theorem continuous_nrm {X : Type*} [TopologicalSpace X] {v : X → L2} (hv : Continuous v)
    (hne : ∀ x, v x ≠ 0) : Continuous fun x ↦ nrm (v x) :=
  (hv.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hne x)).smul hv

theorem homotopic_of_ne_zero {X : Type*} [TopologicalSpace X] (f g : C(X, Sphere))
    (h : ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • (f x : L2) + t • (g x : L2) ≠ 0) :
    f.Homotopic g := by
  let v : unitInterval × X → L2 := fun p ↦
    (1 - (p.1 : ℝ)) • (f p.2 : L2) + (p.1 : ℝ) • (g p.2 : L2)
  have hv : Continuous v := by
    have hf : Continuous fun p : unitInterval × X ↦ (f p.2 : L2) :=
      continuous_subtype_val.comp (f.continuous.comp continuous_snd)
    have hg : Continuous fun p : unitInterval × X ↦ (g p.2 : L2) :=
      continuous_subtype_val.comp (g.continuous.comp continuous_snd)
    have ht : Continuous fun p : unitInterval × X ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul hf).add (ht.smul hg)
  have hne : ∀ p, v p ≠ 0 := fun p ↦ h p.2 p.1 p.1.2.1 p.1.2.2
  exact ⟨{ toFun := fun p ↦ ⟨nrm (v p), nrm_mem (hne p)⟩
           continuous_toFun := (continuous_nrm hv hne).subtype_mk _
           map_zero_left := fun x ↦ by
             ext1; simp only [v, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
             exact nrm_of_sphere (f x)
           map_one_left := fun x ↦ by
             ext1; simp only [v, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
             exact nrm_of_sphere (g x) }⟩

def e₀ : Sphere := ⟨e 0, by rw [mem_sphere_zero_iff_norm, norm_e]⟩

def shiftS : C(Sphere, Sphere) :=
  ⟨fun x ↦ ⟨shift x, by rw [mem_sphere_zero_iff_norm, norm_shift, norm_sphere]⟩,
    continuous_induced_rng.2 (continuous_shift.comp continuous_subtype_val)⟩

@[simp] theorem shiftS_apply (x : Sphere) : (shiftS x : L2) = shift x := rfl

theorem coord_eq {v w : L2} (h : v = w) (n : ℕ) : (v : ℕ → ℝ) n = (w : ℕ → ℝ) n := by rw [h]

theorem eq_zero_of_shift (x : L2) (t : ℝ) (ht : t < 1) (h : (1 - t) • x + t • shift x = 0) :
    x = 0 := by
  have hc : ∀ n, (1 - t) * x n + t * (shift x : ℕ → ℝ) n = 0 := fun n ↦ by
    have := coord_eq h n
    simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] using this
  have h1 : (1 - t) ≠ 0 := by linarith
  have hx : ∀ n, x n = 0 := by
    intro n
    induction n with
    | zero => simpa [h1] using hc 0
    | succ n ih => simpa [ih, h1] using hc (n + 1)
  ext n; exact hx n

instance : ContractibleSpace Sphere := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨e₀, ?_⟩
  refine (homotopic_of_ne_zero (ContinuousMap.id _) shiftS fun x t _ ht h ↦ ?_).trans
    (homotopic_of_ne_zero shiftS _ fun x t _ _ h ↦ ?_)
  · rcases ht.lt_or_eq with ht | rfl
    · simp only [ContinuousMap.id_apply, shiftS_apply] at h
      exact sphere_ne_zero x (eq_zero_of_shift x t ht h)
    · simp only [sub_self, zero_smul, one_smul, zero_add, shiftS_apply] at h
      have := norm_shift (x : L2)
      rw [show shift (x : L2) = 0 from h, norm_zero, norm_sphere] at this
      exact zero_ne_one this
  · have h0 := coord_eq h 0
    simp only [shiftS_apply, e₀, ContinuousMap.const_apply, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, shift_apply_zero', e_apply, if_pos,
      smul_eq_mul, mul_zero, mul_one, zero_add, lp.coeFn_zero, Pi.zero_apply] at h0
    subst h0
    simp only [sub_zero, one_smul, zero_smul, add_zero, shiftS_apply] at h
    have := norm_shift (x : L2)
    rw [h, norm_zero, norm_sphere] at this
    exact zero_ne_one this


def sgn (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

theorem sgn_mul (u v : ℤˣ) : sgn (u * v) = sgn u * sgn v := by simp [sgn]

theorem sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

theorem abs_sgn (u : ℤˣ) : |sgn u| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

instance : MulAction ℤˣ Sphere where
  smul u x := ⟨sgn u • (x : L2), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_sgn, one_mul, norm_sphere]⟩
  one_smul x := Subtype.ext (by change sgn 1 • (x : L2) = x; simp [sgn])
  mul_smul u v x := Subtype.ext (by
    change sgn (u * v) • (x : L2) = sgn u • sgn v • (x : L2)
    rw [sgn_mul, mul_smul])

@[simp] theorem coe_smul (u : ℤˣ) (x : Sphere) : ((u • x : Sphere) : L2) = sgn u • (x : L2) :=
  rfl

instance : ContinuousSMul ℤˣ Sphere :=
  ⟨continuous_prod_of_discrete_left.2 fun u ↦
    continuous_induced_rng.2 (continuous_subtype_val.const_smul (sgn u))⟩

abbrev Q : Type := Quotient (MulAction.orbitRel ℤˣ Sphere)

theorem mk_eq_iff {x y : Sphere} :
    (Quotient.mk _ x : Q) = Quotient.mk _ y ↔ ∃ u : ℤˣ, u • y = x := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

theorem mk_smul (u : ℤˣ) (x : Sphere) : (Quotient.mk _ (u • x) : Q) = Quotient.mk _ x :=
  mk_eq_iff.2 ⟨u, rfl⟩

theorem mk_of_coe_eq {x y : Sphere} (u : ℤˣ) (h : (x : L2) = sgn u • (y : L2)) :
    (Quotient.mk _ x : Q) = Quotient.mk _ y :=
  mk_eq_iff.2 ⟨u, Subtype.ext h.symm⟩

theorem nrm_smul_sphere {c : ℝ} (hc : c ≠ 0) (y : Sphere) :
    ∃ u : ℤˣ, nrm (c • (y : L2)) = sgn u • (y : L2) := by
  rw [nrm, norm_smul, norm_sphere, mul_one, smul_smul, Real.norm_eq_abs]
  rcases hc.lt_or_gt with hc | hc
  · refine ⟨-1, ?_⟩
    rw [abs_of_neg hc, inv_neg, neg_mul, inv_mul_cancel₀ hc.ne]; simp [sgn]
  · refine ⟨1, ?_⟩
    rw [abs_of_pos hc, inv_mul_cancel₀ hc.ne']; simp [sgn]

theorem nrm_sgn_smul (u : ℤˣ) (v : L2) : nrm (sgn u • v) = sgn u • nrm v := by
  rw [nrm, nrm, norm_smul, Real.norm_eq_abs, abs_sgn, one_mul, smul_comm]

theorem free (u : ℤˣ) (x : Sphere) (h : u • x = x) : u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  exfalso
  have h' : -(x : L2) = x := by simpa [sgn] using congrArg Subtype.val h
  have h2 : (2 : ℝ) • (x : L2) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel _
  exact sphere_ne_zero x ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

theorem exists_localSection (b : Q) : ∃ U : Set Q, IsOpen U ∧ b ∈ U ∧
    ∃ s : U → Sphere, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  obtain ⟨n, hn⟩ : ∃ n, (x : L2) n ≠ 0 := by
    by_contra! h
    exact sphere_ne_zero x (lp.ext (funext h))
  let Φ : Q → L2 := Quotient.lift (fun y : Sphere ↦ (y : L2) n • (y : L2)) (by
    rintro y z hyz
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hyz)
    simp only [coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    linear_combination ((z : L2) n) * sgn_mul_self u)
  have hΦ : Continuous Φ := Continuous.quotient_lift
    (((continuous_apply_L2 n).comp continuous_subtype_val).smul continuous_subtype_val) _
  refine ⟨{b | Φ b ≠ 0}, isOpen_ne_fun hΦ continuous_const,
    smul_ne_zero hn (sphere_ne_zero x), fun b ↦ ⟨nrm (Φ b), nrm_mem b.2⟩,
    continuous_induced_rng.2 (continuous_nrm (hΦ.comp continuous_subtype_val) fun b ↦ b.2), ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  have hy : (y : L2) n ≠ 0 := fun h ↦ hb (by simp [Φ, h])
  obtain ⟨u, hu⟩ := nrm_smul_sphere hy y
  exact mk_of_coe_eq u hu

theorem exists_translation : ∃ τ : {p : Sphere × Sphere //
    (Quotient.mk (MulAction.orbitRel ℤˣ Sphere) p.1 : Q) = Quotient.mk _ p.2} → ℤˣ,
    Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2 := by
  let d : {p : Sphere × Sphere // (Quotient.mk _ p.1 : Q) = Quotient.mk _ p.2} → ℝ :=
    fun p ↦ ‖(p.1.1 : L2) - p.1.2‖
  have hd : Continuous d := continuous_norm.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hcases : ∀ p, (p.1.1 = p.1.2 ∧ d p = 0) ∨ (p.1.2 = (-1 : ℤˣ) • p.1.1 ∧ d p = 2) := by
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨u, hu⟩ := mk_eq_iff.1 hxy
    dsimp only at hu
    subst hu
    rcases Int.units_eq_one_or u with rfl | rfl
    · left; simp [d]
    · right
      refine ⟨by rw [smul_smul]; simp, ?_⟩
      simp only [d, coe_smul, sgn, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_smul, one_smul]
      rw [← neg_add', ← two_smul ℝ, norm_neg, norm_smul, norm_sphere]
      norm_num
  refine ⟨fun p ↦ if d p < 1 then 1 else -1, continuous_iff_continuousAt.2 fun p ↦ ?_, ?_⟩
  · refine (continuousAt_const (y := if d p < 1 then (1 : ℤˣ) else -1)).congr ?_
    by_cases h : d p < 1
    · filter_upwards [hd.continuousAt.eventually (Iio_mem_nhds h)] with q hq
      simp [h, show d q < 1 from hq]
    · have h' : 1 < d p := by rcases hcases p with h0 | h0 <;> linarith [h0.2]
      filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds h')] with q hq
      simp [h, (show 1 < d q from hq).not_gt]
  · intro p
    rcases hcases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h2, h1]
    · show (if d p < 1 then (1 : ℤˣ) else -1) • p.1.1 = p.1.2
      rw [h2, if_neg (by norm_num), h1]

def bundle : UniversalPrincipalBundle ℤˣ where
  E := Sphere
  free := free
  isNumerable :=
    haveI := MulAction.t2Space_quotient_of_finite ℤˣ Sphere
    haveI := MulAction.paracompactSpace_quotient_of_finite ℤˣ Sphere
    .of_paracompactSpace free exists_localSection exists_translation


def vec (c₀ c₁ c₂ c₃ : ℝ) : L2 := c₀ • e 0 + c₁ • e 1 + c₂ • e 2 + c₃ • e 3

@[fun_prop]
theorem Continuous.vec {X : Type*} [TopologicalSpace X] {c₀ c₁ c₂ c₃ : X → ℝ}
    (h₀ : Continuous c₀) (h₁ : Continuous c₁) (h₂ : Continuous c₂) (h₃ : Continuous c₃) :
    Continuous fun x ↦ vec (c₀ x) (c₁ x) (c₂ x) (c₃ x) :=
  (((h₀.smul continuous_const).add (h₁.smul continuous_const)).add
    (h₂.smul continuous_const)).add (h₃.smul continuous_const)

theorem vec_eq_zero {c₀ c₁ c₂ c₃ : ℝ} (h : vec c₀ c₁ c₂ c₃ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hc := fun n ↦ coord_eq h n
  simp only [vec, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    e_apply, lp.coeFn_zero, Pi.zero_apply] at hc
  exact ⟨by simpa using hc 0, by simpa using hc 1, by simpa using hc 2, by simpa using hc 3⟩

theorem smul_vec (a c₀ c₁ c₂ c₃ : ℝ) :
    a • vec c₀ c₁ c₂ c₃ = vec (a * c₀) (a * c₁) (a * c₂) (a * c₃) := by
  simp only [vec, smul_add, smul_smul]

@[fun_prop]
theorem continuous_coord {n : ℕ} (i : Fin n) : Continuous fun p : stdSimplex ℝ (Fin n) ↦ p i :=
  (continuous_apply i).comp continuous_subtype_val

theorem map_apply {m n : ℕ} (f : Fin m → Fin n) (q : stdSimplex ℝ (Fin m)) (j : Fin n) :
    stdSimplex.map f q j = ∑ i, if f i = j then q i else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

def V₂ (a : ℝ) (q : stdSimplex ℝ (Fin 2)) : L2 :=
  vec (q 0 + a * q 1) (q 0 * q 1 * ((1 - a) / 2)) 0 0

def V₃ (a b : ℝ) (p : stdSimplex ℝ (Fin 3)) : L2 :=
  vec (p 0 + a * p 1 + b * p 2)
    (p 0 * p 1 * ((1 - a) / 2) + p 0 * p 2 * ((1 - b) / 2) + p 1 * p 2 * ((a - b) / 2))
    (p 0 * p 1 * p 2) 0

def V₄ (a b c : ℝ) (p : stdSimplex ℝ (Fin 4)) : L2 :=
  vec (p 0 + a * p 1 + b * p 2 + c * p 3)
    (p 0 * p 1 * ((1 - a) / 2) + p 0 * p 2 * ((1 - b) / 2) + p 0 * p 3 * ((1 - c) / 2) +
      p 1 * p 2 * ((a - b) / 2) + p 1 * p 3 * ((a - c) / 2) + p 2 * p 3 * ((b - c) / 2))
    (p 0 * p 1 * p 2 + p 0 * p 1 * p 3 + p 0 * p 2 * p 3 + a * (p 1 * p 2 * p 3))
    (p 0 * p 1 * p 2 * p 3)

theorem continuous_V₂ (a : ℝ) : Continuous (V₂ a) := by unfold V₂; fun_prop

theorem continuous_V₃ (a b : ℝ) : Continuous (V₃ a b) := by unfold V₃; fun_prop

theorem continuous_V₄ (a b c : ℝ) : Continuous (V₄ a b c) := by unfold V₄; fun_prop

theorem sgn_ne_zero (u : ℤˣ) : sgn u ≠ 0 := fun h ↦ by simpa [h] using sgn_mul_self u

theorem sgn_cases (u : ℤˣ) : sgn u = 1 ∨ sgn u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

theorem V₂_ne_zero (u : ℤˣ) (q : stdSimplex ℝ (Fin 2)) : V₂ (sgn u) q ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁, -, -⟩ := vec_eq_zero h
  have hs := stdSimplex.sum_eq_one q
  simp only [Fin.sum_univ_two] at hs
  rcases sgn_cases u with ha | ha <;> rw [ha] at h₀ h₁ <;>
    rcases eq_or_ne (q 0) 0 with z₀ | z₀ <;> rcases eq_or_ne (q 1) 0 with z₁ | z₁ <;>
    simp_all

theorem V₃_ne_zero (u v : ℤˣ) (p : stdSimplex ℝ (Fin 3)) : V₃ (sgn u) (sgn v) p ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁, h₂, -⟩ := vec_eq_zero h
  have hs := stdSimplex.sum_eq_one p
  simp only [Fin.sum_univ_three] at hs
  rcases sgn_cases u with ha | ha <;> rcases sgn_cases v with hb | hb <;> rw [ha, hb] at h₀ h₁ <;>
    rcases eq_or_ne (p 0) 0 with z₀ | z₀ <;> rcases eq_or_ne (p 1) 0 with z₁ | z₁ <;>
    rcases eq_or_ne (p 2) 0 with z₂ | z₂ <;> simp_all <;> linarith

theorem V₄_ne_zero (u v w : ℤˣ) (p : stdSimplex ℝ (Fin 4)) :
    V₄ (sgn u) (sgn v) (sgn w) p ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := vec_eq_zero h
  have hs := stdSimplex.sum_eq_one p
  simp only [Fin.sum_univ_four] at hs
  rcases sgn_cases u with ha' | ha' <;> rcases sgn_cases v with hb | hb <;>
    rcases sgn_cases w with hc | hc <;> rw [ha', hb, hc] at h₀ h₁ <;> rw [ha'] at h₂ <;>
    rcases eq_or_ne (p 0) 0 with z₀ | z₀ <;> rcases eq_or_ne (p 1) 0 with z₁ | z₁ <;>
    rcases eq_or_ne (p 2) 0 with z₂ | z₂ <;> rcases eq_or_ne (p 3) 0 with z₃ | z₃ <;>
    simp_all <;> linarith

theorem sgn_one : sgn 1 = 1 := by simp [sgn]

def liftMap {n : ℕ} (V : stdSimplex ℝ (Fin n) → L2) (hV : Continuous V) (hne : ∀ p, V p ≠ 0) :
    C(stdSimplex ℝ (Fin n), Sphere) :=
  ⟨fun p ↦ ⟨nrm (V p), nrm_mem (hne p)⟩, continuous_induced_rng.2 (continuous_nrm hV hne)⟩

def baseMap {n : ℕ} (V : stdSimplex ℝ (Fin n) → L2) (hV : Continuous V) (hne : ∀ p, V p ≠ 0) :
    C(stdSimplex ℝ (Fin n), bundle.base) :=
  ⟨fun p ↦ (Quotient.mk _ (liftMap V hV hne p) : Q),
    continuous_quotient_mk'.comp (liftMap V hV hne).continuous⟩

theorem restrict_baseMap {m n : ℕ} {V : stdSimplex ℝ (Fin n) → L2} {hV : Continuous V}
    {hne : ∀ p, V p ≠ 0} {W : stdSimplex ℝ (Fin m) → L2} {hW : Continuous W}
    {hWne : ∀ p, W p ≠ 0} (f : Fin m → Fin n) (u : ℤˣ)
    (h : ∀ q, V (stdSimplex.map f q) = sgn u • W q) :
    (baseMap V hV hne).restrictSimplex f = baseMap W hW hWne := by
  ext q
  show (Quotient.mk _ (liftMap V hV hne (stdSimplex.map f q)) : Q) =
    Quotient.mk _ (liftMap W hW hWne q)
  exact mk_of_coe_eq u (by
    change nrm (V (stdSimplex.map f q)) = sgn u • nrm (W q)
    rw [h, nrm_sgn_smul])

def path (g : ℤˣ) : C(stdSimplex ℝ (Fin 2), bundle.base) :=
  baseMap (V₂ (sgn g)) (continuous_V₂ _) (V₂_ne_zero g)

def fill₂ (g h : ℤˣ) : C(stdSimplex ℝ (Fin 3), bundle.base) :=
  baseMap (V₃ (sgn g) (sgn (g * h))) (continuous_V₃ _ _) (V₃_ne_zero g (g * h))

def fill₃ (g h k : ℤˣ) : C(stdSimplex ℝ (Fin 4), bundle.base) :=
  baseMap (V₄ (sgn g) (sgn (g * h)) (sgn (g * h * k))) (continuous_V₄ _ _ _)
    (V₄_ne_zero g (g * h) (g * h * k))

theorem isHolonomy_path (g : ℤˣ) : bundle.IsHolonomy e₀ (path g) g := by
  refine ⟨liftMap (V₂ (sgn g)) (continuous_V₂ _) (V₂_ne_zero g), fun t ↦ rfl, ?_, ?_⟩
  · apply Subtype.ext
    change nrm (V₂ (sgn g) (stdSimplex.vertex 0)) = e 0
    have : V₂ (sgn g) (stdSimplex.vertex 0) = e 0 := by simp [V₂, vec]
    rw [this]; exact nrm_of_sphere e₀
  · apply Subtype.ext
    change nrm (V₂ (sgn g) (stdSimplex.vertex 1)) = sgn g • e 0
    have : V₂ (sgn g) (stdSimplex.vertex 1) = sgn g • e 0 := by simp [V₂, vec]
    rw [this, nrm_sgn_smul]; exact congrArg _ (nrm_of_sphere e₀)

theorem fill₂_edge (g h : ℤˣ) : (fill₂ g h).restrictSimplex ![0, 1] = path g ∧
    (fill₂ g h).restrictSimplex ![1, 2] = path h ∧
    (fill₂ g h).restrictSimplex ![0, 2] = path (g * h) := by
  refine ⟨restrict_baseMap _ 1 fun q ↦ ?_, restrict_baseMap _ g fun q ↦ ?_,
    restrict_baseMap _ 1 fun q ↦ ?_⟩ <;>
  · simp only [V₂, V₃, map_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, smul_vec, sgn_mul,
      sgn_one]
    simp
    try (congr 1 <;> ring)

theorem fill₃_face (g h k : ℤˣ) : (fill₃ g h k).restrictSimplex ![1, 2, 3] = fill₂ h k ∧
    (fill₃ g h k).restrictSimplex ![0, 2, 3] = fill₂ (g * h) k ∧
    (fill₃ g h k).restrictSimplex ![0, 1, 3] = fill₂ g (h * k) ∧
    (fill₃ g h k).restrictSimplex ![0, 1, 2] = fill₂ g h := by
  refine ⟨restrict_baseMap _ g fun q ↦ ?_, restrict_baseMap _ 1 fun q ↦ ?_,
    restrict_baseMap _ 1 fun q ↦ ?_, restrict_baseMap _ 1 fun q ↦ ?_⟩ <;>
  · simp only [V₃, V₄, map_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, smul_vec, sgn_mul,
      sgn_one]
    simp
    try (congr 1 <;> ring)

def canonicalFillings : bundle.CanonicalFillings e₀ where
  path := path
  isHolonomy_path := isHolonomy_path
  fill₂ := fill₂
  fill₂_edge := fill₂_edge
  fill₃ := fill₃
  fill₃_face := fill₃_face


end QT.Witnesses.AlgebraicTopology.TQFT.DijkgraafWitten.Lattice
