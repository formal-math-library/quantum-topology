import Canon.Other.Proofs.Lemmas.Subfactor.BasisExistence
import Canon.Other.Proofs.Lemmas.Subfactor.CommutantExpectation
import Canon.Other.Proofs.Lemmas.Subfactor.FrameIndex
import Canon.Other.Proofs.Lemmas.Subfactor.LocalIndex

/-!
# The second trace on the higher relative commutants

Bases of the steps of a Jones tower multiply to finite families expanding the inclusion of `P_i`
in `P_n`. The weight of such a family, divided by the index to the power `n - i`, is a faithful
trace `ψ` on `P_i′ ∩ P_n` that is independent of the family, is compatible with the inclusions,
scales by the inverse index under reflection, and has `1 ≤ [M : N]^(n - i) tr q ψ q` on non-zero
projections. For an irreducible subfactor it is the trace.

## Main results

* `Canon.Subfactor.JonesTower.commutantWeight`
* `Canon.Subfactor.JonesTower.one_le_pow_mul_trace_mul_commutantWeight`
* `Canon.Subfactor.JonesTower.commutantWeight_eq_tr_of_irreducible`
-/

noncomputable section

open scoped ComplexOrder

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

section family

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {κ κ' : Type v} [Fintype κ] [Fintype κ'] {b : κ → M} {c : κ' → M} {x y : M}

/-- The weights of two expanding families agree on the relative commutant, and are traces. -/
theorem weight_mul_eq_weight_mul (hb : ∀ z, ∑ i, b i * (N.condExp (star (b i) * z) : M) = z)
    (hc : ∀ z, ∑ i, c i * (N.condExp (star (c i) * z) : M) = z)
    (hx : ∀ a : N, (a : M) * x = x * (a : M)) (hy : ∀ a : N, (a : M) * y = y * (a : M)) :
    weight b (x * y) = weight c (y * x) := by
  have hb' : ∀ z : M, ∑ i, (N.condExp (z * b i) : M) * star (b i) = z := fun z => by
    have h1 := congrArg star (hb (star z))
    simp only [star_sum, star_mul, star_star, ← StarMemClass.coe_star, ← Subfactor.condExp_star]
      at h1
    exact h1
  calc weight b (x * y)
      = ∑ i, ∑ j, tr (c j * (N.condExp (star (c j) * (b i * x)) : M) * (y * star (b i))) := by
        rw [weight_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_sum, ← Finset.sum_mul, hc]
        simp only [mul_assoc]
    _ = ∑ j, ∑ i, tr (c j * y * ((N.condExp (x * star (c j) * b i) : M) * star (b i))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc (star (c j)), condExp_mul_comm hx, ← mul_assoc, mul_assoc (c j) y]
        simp only [mul_assoc]
        rw [← mul_assoc y _ (star (b i)), ← hy, mul_assoc]
    _ = _ := by
        rw [weight_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← map_sum, ← Finset.mul_sum, hb']
        simp only [mul_assoc]

/-- The weights of two expanding families agree on the relative commutant. -/
theorem weight_eq_weight (hb : ∀ z, ∑ i, b i * (N.condExp (star (b i) * z) : M) = z)
    (hc : ∀ z, ∑ i, c i * (N.condExp (star (c i) * z) : M) = z)
    (hx : ∀ a : N, (a : M) * x = x * (a : M)) : weight b x = weight c x := by
  simpa using weight_mul_eq_weight_mul hb hc hx (y := 1) fun a => by rw [one_mul, mul_one]

/-- The weight of an expanding family is faithful on the relative commutant. -/
theorem weight_star_mul_self_pos (hb : ∀ z, ∑ i, b i * (N.condExp (star (b i) * z) : M) = z)
    (hx : ∀ a : N, (a : M) * x = x * (a : M)) (h0 : x ≠ 0) : 0 < weight b (star x * x) := by
  rw [weight_apply]
  have hterm : ∀ i, b i * (star x * x) * star (b i) = star (x * star (b i)) * (x * star (b i)) :=
    fun i => by rw [star_mul, star_star]; simp only [mul_assoc]
  simp only [hterm]
  refine Finset.sum_pos' (fun i _ => tr_star_mul_self_nonneg _) ?_
  by_contra! hall
  refine h0 ?_
  have h1 := congrArg star (hb 1)
  simp only [mul_one, star_sum, star_mul, star_one] at h1
  calc x = ∑ i, x * (star ((N.condExp (star (b i)) : M)) * star (b i)) := by
        rw [← Finset.mul_sum, h1, mul_one]
    _ = 0 := Finset.sum_eq_zero fun i _ => by
        rw [← mul_assoc, ← StarMemClass.coe_star, ← hx, mul_assoc]
        rw [show x * star (b i) = 0 from by_contra fun hne =>
          hall i (Finset.mem_univ i) (tr_star_mul_self_pos _ hne), mul_zero]

end family

namespace JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- The image of `P_i` in `P_n`. -/
abbrev subLE {i n : ℕ} (h : i ≤ n) : Subfactor (T.obj n) :=
  Subfactor.ofRange (T.inclLE h) (T.tr_inclLE h)

/-- A relative commutant commutes with the image of the smaller algebra. -/
theorem commute_subLE {i n : ℕ} (h : i ≤ n) {x : T.obj n}
    (hx : x ∈ T.higherRelativeCommutant h) (a : T.subLE h) :
    (a : T.obj n) * x = x * (a : T.obj n) := by
  obtain ⟨a₀, ha⟩ : (a : T.obj n) ∈ Set.range (T.inclLE h) := a.2
  rw [← ha]
  exact (T.mem_higherRelativeCommutant_iff h x).1 hx a₀

/-- The expectation on `P_i` factors through the algebra below the top one. -/
theorem coe_condExp_subLE_succ {i n : ℕ} (h : i ≤ n) {x : T.obj (n + 1)} {Z : T.obj n}
    (hZ : T.incl n Z = ((T.sub n).condExp x : T.obj (n + 1))) :
    ((T.subLE (h.trans n.le_succ)).condExp x : T.obj (n + 1)) =
      T.incl n ((T.subLE h).condExp Z : T.obj n) := by
  obtain ⟨a, ha⟩ : ((T.subLE h).condExp Z : T.obj n) ∈ Set.range (T.inclLE h) :=
    ((T.subLE h).condExp Z).2
  rw [← ha, ← StarAlgHom.comp_apply, ← T.inclLE_succ h]
  refine congrArg Subtype.val ((T.subLE (h.trans n.le_succ)).condExp_eq_of_trace_mul
    (a := ⟨_, a, rfl⟩) fun y => ?_)
  obtain ⟨c, hc⟩ : (y : T.obj (n + 1)) ∈ Set.range (T.inclLE (h.trans n.le_succ)) := y.2
  show tr ((y : T.obj (n + 1)) * T.inclLE (h.trans n.le_succ) a) = _
  rw [← hc, ← map_mul, T.tr_inclLE]
  have h1 := (T.sub n).trace_mul_condExp ⟨T.incl n (T.inclLE h c), by
    rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨_, rfl⟩⟩ x
  rw [T.inclLE_succ h, StarAlgHom.comp_apply, ← h1, ← hZ, ← map_mul, T.tr_incl]
  have h2 := (T.subLE h).trace_mul_condExp ⟨T.inclLE h c, c, rfl⟩ Z
  rw [← h2, ← ha, ← map_mul, T.tr_inclLE]

/-- A family expanding a step followed by one expanding the algebras below expands the whole. -/
theorem expanding_mul {i n : ℕ} (h : i ≤ n) {κ : Type u} [Fintype κ] {b : κ → T.obj n}
    (hb : ∀ z, ∑ j, b j * ((T.subLE h).condExp (star (b j) * z) : T.obj n) = z)
    {B : Finset (T.obj (n + 1))} (hB : (T.sub n).IsPimsnerPopaBasis B) (z : T.obj (n + 1)) :
    ∑ p : B × κ, (p.1 : T.obj (n + 1)) * T.incl n (b p.2) *
      ((T.subLE (h.trans n.le_succ)).condExp
        (star ((p.1 : T.obj (n + 1)) * T.incl n (b p.2)) * z) : T.obj (n + 1)) = z := by
  rw [Fintype.sum_prod_type]
  calc _ = ∑ β : B, (β : T.obj (n + 1)) *
        ((T.sub n).condExp (star (β : T.obj (n + 1)) * z) : T.obj (n + 1)) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        obtain ⟨Z, hZ⟩ : ((T.sub n).condExp (star (β : T.obj (n + 1)) * z) : T.obj (n + 1)) ∈
            Set.range (T.incl n) :=
          T.coe_sub n ▸ ((T.sub n).condExp _).2
        rw [← hZ, ← hb Z, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [T.coe_condExp_subLE_succ h (Z := star (b j) * Z), map_mul (T.incl n), mul_assoc]
        rw [map_mul (T.incl n)]
        have h1 := congrArg Subtype.val ((T.sub n).condExp_mul_left ⟨T.incl n (star (b j)), by
          rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨_, rfl⟩⟩ (star (β : T.obj (n + 1)) * z))
        simp only [MulMemClass.coe_mul] at h1
        rw [star_mul, ← map_star, mul_assoc, h1, hZ]
    _ = z :=
      (Finset.sum_coe_sort B fun β =>
        β * ((T.sub n).condExp (star β * z) : T.obj (n + 1))).trans
          ((isPimsnerPopaBasis_iff _ _).1 hB z)

/-- Every inclusion of the tower has a finite expanding family. -/
theorem exists_expanding {i n : ℕ} (h : i ≤ n) :
    ∃ (m : ℕ) (b : Fin m → T.obj n),
      ∀ z, ∑ j, b j * ((T.subLE h).condExp (star (b j) * z) : T.obj n) = z := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨1, fun _ => 1, fun z => ?_⟩
    simp only [Fin.sum_univ_one, star_one, one_mul]
    exact congrArg Subtype.val ((T.subLE le_rfl).condExp_coe ⟨z, z, by rw [T.inclLE_self]; rfl⟩)
  | succ n h ih =>
    obtain ⟨m, b, hb⟩ := ih
    obtain ⟨B, hB⟩ := exists_isPimsnerPopaBasis (T.sub n) (T.hasFiniteIndex_sub n)
    let e := Fintype.equivFin (B × ULift.{u} (Fin m))
    refine ⟨_, fun j => ((e.symm j).1 : T.obj (n + 1)) * T.incl n (b (e.symm j).2.down),
      fun z => ?_⟩
    rw [e.symm.sum_comp fun p : B × ULift.{u} (Fin m) => (p.1 : T.obj (n + 1)) *
      T.incl n (b p.2.down) * ((T.subLE (h.trans n.le_succ)).condExp
        (star ((p.1 : T.obj (n + 1)) * T.incl n (b p.2.down)) * z) : T.obj (n + 1))]
    exact T.expanding_mul h (b := fun j : ULift.{u} (Fin m) => b j.down)
      (fun w => (Equiv.ulift.sum_comp _).trans (hb w)) hB z

/-- The normalised weight of an expanding family on `P_i′ ∩ P_n`. -/
def commutantWeight {i n : ℕ} (h : i ≤ n) : T.higherRelativeCommutant h →ₗ[ℂ] ℂ :=
  ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (n - i) • (weight (T.exists_expanding h).choose_spec.choose).comp
    (T.higherRelativeCommutant h).toSubalgebra.val.toLinearMap

/-- The weight may be computed with any expanding family. -/
theorem commutantWeight_apply {i n : ℕ} (h : i ≤ n) {κ : Type} [Fintype κ] {b : κ → T.obj n}
    (hb : ∀ z, ∑ j, b j * ((T.subLE h).condExp (star (b j) * z) : T.obj n) = z)
    (x : T.higherRelativeCommutant h) :
    T.commutantWeight h x = ((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (n - i) * weight b (x : T.obj n) :=
  congrArg (((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (n - i) * ·)
    (weight_eq_weight (T.exists_expanding h).choose_spec.choose_spec hb (T.commute_subLE h x.2))

/-- The weight of a relative commutant is tracial. -/
theorem commutantWeight_mul_comm {i n : ℕ} (h : i ≤ n) (x y : T.higherRelativeCommutant h) :
    T.commutantWeight h (x * y) = T.commutantWeight h (y * x) :=
  congrArg (((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (n - i) * ·)
    (weight_mul_eq_weight_mul (T.exists_expanding h).choose_spec.choose_spec
      (T.exists_expanding h).choose_spec.choose_spec (T.commute_subLE h x.2)
      (T.commute_subLE h y.2))

/-- The weight of a relative commutant is faithful and positive. -/
theorem commutantWeight_star_mul_self_pos {i n : ℕ} (h : i ≤ n)
    (x : T.higherRelativeCommutant h) (hx : x ≠ 0) : 0 < T.commutantWeight h (star x * x) := by
  refine mul_pos ?_ (weight_star_mul_self_pos (T.exists_expanding h).choose_spec.choose_spec
    (T.commute_subLE h x.2) fun h0 => hx (Subtype.ext h0))
  rw [← Complex.ofReal_pow]
  exact Complex.zero_lt_real.2 (pow_pos T.inv_index_pos _)

/-- A projection has product of trace and weight at least the index to the power `i - n`. -/
theorem one_le_pow_mul_trace_mul_commutantWeight {i n : ℕ} (h : i ≤ n)
    {q : T.higherRelativeCommutant h} (hq : IsStarProjection q) (h0 : q ≠ 0) :
    1 ≤ N.index.toReal ^ (n - i) * ((tr (q : T.obj n)).re * (T.commutantWeight h q).re) := by
  have h1 := one_le_trace_mul_weight (T.exists_expanding h).choose_spec.choose_spec
    (q := (q : T.obj n)) ⟨congrArg Subtype.val hq.isIdempotentElem,
      congrArg Subtype.val hq.isSelfAdjoint⟩ (fun h' => h0 (Subtype.ext h'))
    (T.commute_subLE h q.2)
  refine h1.trans_eq ?_
  show _ = _ * (_ * (((N.index.toReal⁻¹ : ℝ) : ℂ) ^ (n - i) * _).re)
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, inv_pow]
  have hI : N.index.toReal ^ (n - i) ≠ 0 := pow_ne_zero _ (inv_pos.1 T.inv_index_pos).ne'
  field_simp
  rfl

/-- The weight of the two steps `b` and `B`: first the average over `b`, then that over `B`. -/
theorem weight_mul_family {n : ℕ} {κ : Type} [Fintype κ] (b : κ → T.obj n)
    {m : ℕ} (β : Fin m → T.obj (n + 1)) (X : T.obj (n + 1)) :
    weight (fun p : Fin m × κ => β p.1 * T.incl n (b p.2)) X =
      weight β (∑ j, T.incl n (b j) * X * T.incl n (star (b j))) := by
  simp only [weight_apply, Fintype.sum_prod_type, map_sum,
    star_mul, map_star, mul_assoc]
  rw [Finset.sum_comm]

/-- One step of a family, numbered. -/
theorem exists_step (n : ℕ) : ∃ (m : ℕ) (β : Fin m → T.obj (n + 1)),
    (∀ z, ∑ j, β j * ((T.sub n).condExp (star (β j) * z) : T.obj (n + 1)) = z) ∧
      (∑ j, T.incl (n + 1) (β j) * T.proj n * T.incl (n + 1) (star (β j)) = 1) ∧
        weight β 1 = (N.index.toReal : ℂ) ∧
          ∀ {i : ℕ} (h : i ≤ n) {κ : Type} [Fintype κ] {b : κ → T.obj n},
            (∀ z, ∑ j, b j * ((T.subLE h).condExp (star (b j) * z) : T.obj n) = z) →
            ∀ z, ∑ p : Fin m × κ, β p.1 * T.incl n (b p.2) *
              ((T.subLE (h.trans n.le_succ)).condExp
                (star (β p.1 * T.incl n (b p.2)) * z) : T.obj (n + 1)) = z := by
  obtain ⟨B, hB⟩ := exists_isPimsnerPopaBasis (T.sub n) (T.hasFiniteIndex_sub n)
  refine ⟨_, fun j => (B.equivFin.symm j : T.obj (n + 1)), fun z => ?_, ?_, ?_, ?_⟩
  · rw [B.equivFin.symm.sum_comp fun b : B => (b : T.obj (n + 1)) *
      ((T.sub n).condExp (star (b : T.obj (n + 1)) * z) : T.obj (n + 1))]
    exact (Finset.sum_coe_sort B fun b =>
      b * ((T.sub n).condExp (star b * z) : T.obj (n + 1))).trans
        ((isPimsnerPopaBasis_iff _ _).1 hB z)
  · rw [B.equivFin.symm.sum_comp fun b : B =>
      T.incl (n + 1) (b : T.obj (n + 1)) * T.proj n * T.incl (n + 1) (star (b : T.obj (n + 1)))]
    exact (Finset.sum_coe_sort B fun b =>
      T.incl (n + 1) b * T.proj n * T.incl (n + 1) (star b)).trans
        ((T.isBasicConstruction n).sum_ι_mul_proj_mul_ι hB)
  · rw [weight_apply, B.equivFin.symm.sum_comp fun b : B =>
      tr ((b : T.obj (n + 1)) * 1 * star (b : T.obj (n + 1)))]
    simp only [mul_one]
    rw [Finset.sum_coe_sort B fun b => tr (b * star b), T.sum_tr_basis n hB, Complex.ofReal_inv,
      inv_inv]
  · intro i h κ _ b hb z
    let e : Fin B.card × κ ≃ B × ULift.{u} κ := Equiv.prodCongr B.equivFin.symm Equiv.ulift.symm
    exact (e.sum_comp fun p : B × ULift.{u} κ => (p.1 : T.obj (n + 1)) * T.incl n (b p.2.down) *
      ((T.subLE (h.trans n.le_succ)).condExp
        (star ((p.1 : T.obj (n + 1)) * T.incl n (b p.2.down)) * z) : T.obj (n + 1))).trans
      (T.expanding_mul h (b := fun j : ULift.{u} κ => b j.down)
        (fun w => (Equiv.ulift.sum_comp _).trans (hb w)) hB z)

/-- The weight of the unit of `P_i′ ∩ P_i` is one. -/
theorem commutantWeight_self_one {i : ℕ} : T.commutantWeight (le_refl i) 1 = 1 := by
  rw [T.commutantWeight_apply le_rfl (b := fun _ : Fin 1 => (1 : T.obj i)) fun z => ?_]
  · simp [weight_apply, tr_one]
  · simp only [Fin.sum_univ_one, star_one, one_mul]
    exact congrArg Subtype.val ((T.subLE le_rfl).condExp_coe ⟨z, z, by rw [T.inclLE_self]; rfl⟩)

/-- The weight is compatible with the inclusions. -/
theorem commutantWeight_incl {i n : ℕ} (h : i ≤ n) (x : T.higherRelativeCommutant h) :
    T.commutantWeight (h.trans n.le_succ) (T.commutantIncl h x) = T.commutantWeight h x := by
  obtain ⟨m, β, -, -, h1, hmul⟩ := T.exists_step n
  obtain ⟨b, hb⟩ := (T.exists_expanding h).choose_spec
  rw [T.commutantWeight_apply _ (hmul h hb), T.commutantWeight_apply h hb]
  show _ * weight _ (T.incl n (x : T.obj n)) = _
  rw [T.weight_mul_family]
  simp only [← map_mul, ← map_sum,
    sum_conj_eq_weight_smul hb (T.commute_subLE h x.2), map_smul, map_one, smul_eq_mul, h1]
  rw [show n.succ - i = n - i + 1 by omega, pow_succ, Complex.ofReal_inv]
  have := Complex.ofReal_ne_zero.2 (inv_pos.1 T.inv_index_pos).ne'
  field_simp

/-- The weight of a reflected element. -/
theorem commutantWeight_reflect {i n : ℕ} (h : i ≤ n) (r : T.higherRelativeCommutant h) :
    T.commutantWeight (show i ≤ n + 2 by omega)
        (T.commutantIncl (show i ≤ n + 1 by omega) (T.commutantIncl h r) * T.commutantProj h) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) * T.commutantWeight h r := by
  obtain ⟨m, β, -, he, -, hmul⟩ := T.exists_step n
  obtain ⟨m', γ, -, -, h1, hmul'⟩ := T.exists_step (n + 1)
  obtain ⟨b, hb⟩ := (T.exists_expanding h).choose_spec
  rw [T.commutantWeight_apply _ (hmul' _ (hmul h hb)), T.commutantWeight_apply h hb]
  show _ * weight _ (T.incl (n + 1) (T.incl n (r : T.obj n)) * T.proj n) = _
  rw [T.weight_mul_family (fun p : Fin m × _ => β p.1 * T.incl n (b p.2)) γ]
  have hin : ∑ p : Fin m × _, T.incl (n + 1) (β p.1 * T.incl n (b p.2)) *
      (T.incl (n + 1) (T.incl n (r : T.obj n)) * T.proj n) *
        T.incl (n + 1) (star (β p.1 * T.incl n (b p.2))) = weight b (r : T.obj n) • 1 := by
    calc _ = ∑ j, ∑ k, T.incl (n + 1) (β j) *
          (T.incl (n + 1) (T.incl n (b k * r * star (b k))) * T.proj n) *
            T.incl (n + 1) (star (β j)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [star_mul, map_mul, ← map_star, mul_assoc]
          congr 3
          rw [← mul_assoc (T.proj n), T.proj_mul_incl_incl, mul_assoc]
      _ = ∑ j, weight b (r : T.obj n) •
          (T.incl (n + 1) (β j) * T.proj n * T.incl (n + 1) (star (β j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← map_sum,
            sum_conj_eq_weight_smul hb (T.commute_subLE h r.2), map_smul, map_smul, map_one,
            map_one, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [← Finset.smul_sum, he]
  rw [hin, map_smul, smul_eq_mul, h1, show (n + 1).succ - i = (n - i) + 1 + 1 by omega, pow_succ,
    pow_succ, Complex.ofReal_inv]
  have := Complex.ofReal_ne_zero.2 (inv_pos.1 T.inv_index_pos).ne'
  field_simp

/-- For an irreducible subfactor the weight is the trace. -/
theorem commutantWeight_eq_tr_of_irreducible {B : Finset M} (hB : N.IsPimsnerPopaBasis B)
    (hirr : ∀ x : M, x ∈ N.relativeCommutant → ∃ c : ℂ, x = c • 1) {i n : ℕ} (h : i ≤ n)
    (x : T.higherRelativeCommutant h) : T.commutantWeight h x = tr (x : T.obj n) := by
  induction n, h using Nat.le_induction with
  | base =>
    obtain ⟨c, hc⟩ := T.eq_smul_one_of_mem_center x.2
    rw [show x = c • 1 from Subtype.ext hc, map_smul, T.commutantWeight_self_one,
      SetLike.val_smul, map_smul, OneMemClass.coe_one, tr_one]
  | succ n h ih =>
    obtain ⟨m, β, -, -, h1, hmul⟩ := T.exists_step n
    obtain ⟨b, hb⟩ := (T.exists_expanding h).choose_spec
    obtain ⟨Z, hZ, -, htr, -⟩ := T.exists_expectation h x.2
    set Y := ∑ j, T.incl n (b j) * (x : T.obj (n + 1)) * T.incl n (star (b j)) with hY
    have hcomm : ∀ a : T.subLE h, T.incl n (a : T.obj n) * (x : T.obj (n + 1)) =
        (x : T.obj (n + 1)) * T.incl n (a : T.obj n) := fun a => by
      obtain ⟨a₀, ha⟩ : (a : T.obj n) ∈ Set.range (T.inclLE h) := a.2
      rw [← ha, ← StarAlgHom.comp_apply, ← T.inclLE_succ h]
      exact (T.mem_higherRelativeCommutant_iff _ _).1 x.2 a₀
    have hmem : Y ∈ T.higherRelativeCommutant n.le_succ :=
      (T.mem_higherRelativeCommutant_iff _ Y).2 fun a => by
        rw [T.inclLE_succ le_rfl, T.inclLE_self, StarAlgHom.comp_id]
        exact commute_average_family hb (T.incl n) hcomm a
    obtain ⟨c, hc⟩ := T.exists_eq_smul_one_of_irreducible hB hirr n hmem
    have htrY : tr Y = weight b Z := by
      rw [hY, map_sum, weight_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tr_mul_comm, ← mul_assoc, ← map_mul, ← htr, tr_mul_comm (b j * Z), mul_assoc]
    have hcw : c = weight b Z := by
      rw [← htrY, hc, map_smul, tr_one, smul_eq_mul, mul_one]
    have hih := ih ⟨Z, hZ⟩
    rw [T.commutantWeight_apply h hb] at hih
    rw [T.commutantWeight_apply _ (hmul h hb), T.weight_mul_family, ← hY, hc, hcw, map_smul,
      smul_eq_mul, h1]
    have h2 := htr 1
    rw [one_mul, map_one, one_mul] at h2
    rw [← h2, ← hih, show n.succ - i = n - i + 1 by omega, pow_succ, Complex.ofReal_inv]
    have := Complex.ofReal_ne_zero.2 (inv_pos.1 T.inv_index_pos).ne'
    field_simp

end JonesTower

end Canon.Subfactor

end
