import Canon.Skein.QuantumTorus.Casimir
import Canon.Skein.Cluster.FockGoncharov.QuantumTorus
import Mathlib.LinearAlgebra.StdBasis

noncomputable section

open LinearMap.BilinForm.QuantumTorus

namespace QuantumTorusCasimirSanity

section General

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] {ω : Rˣ}
  {B : LinearMap.BilinForm ℤ E}

/-- `Z_a Z_b = ω^{B(a,b)} Z_{a+b}`. -/
theorem monomial_mul (a b : E) : monomial R ω B a * monomial R ω B b =
    algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- `Z_0 = 1`. -/
theorem monomial_zero : monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- `Z_a` is central as soon as `ω^{B(a,b)} = ω^{B(b,a)}` for every `b`. -/
theorem commute_monomial {a : E} (h : ∀ b, ω ^ B a b = ω ^ B b a) (w : B.QuantumTorus R ω) :
    Commute (monomial R ω B a) w := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ w
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | grade1 b =>
    show monomial R ω B a * monomial R ω B b = monomial R ω B b * monomial R ω B a
    rw [monomial_mul, monomial_mul, h, add_comm]
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

/-- `Z_a` and `Z_b` do not commute when `ω^{B(a,b)} ≠ ω^{B(b,a)}` in `R`. -/
theorem not_commute_monomial {a b : E} (h : (↑(ω ^ B a b) : R) ≠ ↑(ω ^ B b a)) :
    ¬ Commute (monomial R ω B a) (monomial R ω B b) := by
  intro hc
  have h1 := congrArg (fun x => (basis ω B).repr x (a + b)) hc.eq
  have hab : monomial R ω B (a + b) = basis ω B (a + b) := by rw [basis, Module.Basis.coe_mk]
  rw [monomial_mul, monomial_mul, add_comm b a, hab, ← Algebra.smul_def, ← Algebra.smul_def]
    at h1
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h1
  exact h h1

/-- Distinct exponents give distinct monomials (over a nontrivial ring). -/
theorem monomial_injective [Nontrivial R] : Function.Injective (monomial R ω B) := by
  intro a b h
  apply (basis ω B).injective
  rwa [basis, Module.Basis.coe_mk]

/-- The kernel of `B` over `ℤ` is the left kernel `E_0` of its reduction mod `0`. -/
theorem mem_leftKernelMod_zero (e : E) : e ∈ B.leftKernelMod 0 ↔ e ∈ LinearMap.ker B := by
  simp only [LinearMap.BilinForm.leftKernelMod, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker,
    AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe, Int.coe_castAddHom,
    CharP.intCast_eq_zero_iff (ZMod 0) 0, Nat.cast_zero, zero_dvd_iff, LinearMap.mem_ker,
    LinearMap.ext_iff, LinearMap.zero_apply]
  exact Iff.rfl

/-- The kernel of `B` over `ℤ` lies in the left kernel `E_N` of its reduction mod `N`. -/
theorem ker_le_leftKernelMod (N : ℕ) (e : E) (he : e ∈ LinearMap.ker B) :
    e ∈ B.leftKernelMod N := by
  simp only [LinearMap.BilinForm.leftKernelMod, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker,
    AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe]
  intro i
  change ((B e i : ℤ) : ZMod N) = 0
  rw [LinearMap.mem_ker.1 he, LinearMap.zero_apply, Int.cast_zero]

/-- `casimirMap ω B (Z_{e₀}) = Z_{e₀}`. -/
theorem casimirMap_monomial (e₀ : LinearMap.ker B) :
    casimirMap ω B (monomial R ω (B.restrict (LinearMap.ker B)) e₀) = monomial R ω B e₀ := by
  simp only [casimirMap, map, monomial, LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

end General

section Examples

/-- The pairing `(x, y) = x_i y_j − x_j y_i` on `ℤ^ι`: the standard symplectic form on the
coordinates `i, j`, degenerate along the others. -/
def pairForm (ι : Type) (i j : ι) : LinearMap.BilinForm ℤ (ι → ℤ) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj i) (LinearMap.proj j) -
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj j) (LinearMap.proj i)

theorem pairForm_apply (ι : Type) (i j : ι) (x y : ι → ℤ) :
    pairForm ι i j x y = x i * y j - x j * y i := by
  simp only [pairForm, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.coe_proj,
      Function.eval, LinearMap.mul_apply_apply]

/-- The kernel of `pairForm ι i j`, `i ≠ j`: the vectors with vanishing `i`- and `j`-coordinates. -/
theorem mem_ker_pairForm {ι : Type} [DecidableEq ι] {i j : ι} (hij : i ≠ j) (e : ι → ℤ) :
    e ∈ LinearMap.ker (pairForm ι i j) ↔ e i = 0 ∧ e j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h0 := LinearMap.congr_fun h (Pi.single i 1)
    have h1 := LinearMap.congr_fun h (Pi.single j 1)
    simp only [pairForm_apply, LinearMap.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
      Pi.single_eq_of_ne hij.symm, mul_zero, mul_one, zero_sub, sub_zero, neg_eq_zero] at h0 h1
    exact ⟨h1, h0⟩
  · rintro ⟨h0, h1⟩
    refine LinearMap.ext fun y => ?_
    simp only [pairForm_apply, h0, h1, zero_mul, sub_zero, LinearMap.zero_apply]

/-- The standard symplectic quadratic pair `(ℤ², x₀ y₁ − x₁ y₀)`, non-degenerate. -/
abbrev symplecticQP : QuadraticPair where
  carrier := Fin 2 → ℤ
  form := pairForm (Fin 2) 0 1
  skew x y := by rw [pairForm_apply, pairForm_apply]; ring

/-- The quadratic pair `(ℤ³, x₀ y₁ − x₁ y₀)`, with kernel `ℤ e₂`. -/
abbrev degenerateQP : QuadraticPair where
  carrier := Fin 3 → ℤ
  form := pairForm (Fin 3) 0 1
  skew x y := by rw [pairForm_apply, pairForm_apply]; ring

/-- The unit `2` of `ℚ`, not a root of unity. -/
abbrev twoQ : ℚˣ := Units.mk0 2 two_ne_zero

/-- The unit `2` of `ZMod 5`, of order `4` (`2⁻¹ = 3`, `2² = -1`). -/
abbrev twoZMod5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

end Examples

section Propositions

variable {R : Type*} [CommRing R]

/-- Test (source §3.1): for every quadratic pair and every unit `ω`, root of unity or not,
every Casimir element is central. -/
theorem commute_of_isCasimir (ω : Rˣ) (P : QuadraticPair) {z : P.form.QuantumTorus R ω}
    (hz : P.IsCasimir R ω z) (w : P.form.QuantumTorus R ω) : Commute z w := by
  obtain ⟨e₀, he₀, rfl⟩ := hz
  refine commute_monomial (fun b => ?_) w
  rw [LinearMap.mem_ker.1 he₀, LinearMap.zero_apply, P.skew, LinearMap.mem_ker.1 he₀,
    LinearMap.zero_apply, neg_zero]

/-- Agreement: `z` is Casimir iff it is the image `θ_q(Z_{e₀})` of a monomial under
Fock–Goncharov's Casimir map `T_ω(ker) → T_ω(E)`, iff `z = Z_{e₀}` with `e₀` in the left kernel
`E_0` of the pairing mod `0`; and then `z = Z_{e₀}` with `e₀ ∈ E_N` for every `N`. -/
theorem isCasimir_iff_casimirMap (ω : Rˣ) (P : QuadraticPair) (z : P.form.QuantumTorus R ω) :
    (P.IsCasimir R ω z ↔ ∃ e₀ : LinearMap.ker P.form,
      z = casimirMap ω P.form (monomial R ω (P.form.restrict (LinearMap.ker P.form)) e₀)) ∧
    (P.IsCasimir R ω z ↔ ∃ e₀ ∈ P.form.leftKernelMod 0, z = monomial R ω P.form e₀) ∧
    (P.IsCasimir R ω z → ∀ N : ℕ, ∃ e₀ ∈ P.form.leftKernelMod N, z = monomial R ω P.form e₀) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e₀, he₀, rfl⟩
    exact ⟨⟨e₀, he₀⟩, (casimirMap_monomial (R := R) (ω := ω) ⟨e₀, he₀⟩).symm⟩
  · rintro ⟨e₀, rfl⟩
    exact ⟨e₀, e₀.2, casimirMap_monomial (R := R) (ω := ω) e₀⟩
  · rintro ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, (mem_leftKernelMod_zero e₀).2 he₀, rfl⟩
  · rintro ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, (mem_leftKernelMod_zero e₀).1 he₀, rfl⟩
  · rintro ⟨e₀, he₀, rfl⟩ N
    exact ⟨e₀, ker_le_leftKernelMod N e₀ he₀, rfl⟩

/-- On `ℤ³` with `(x, y) = x₀ y₁ − x₁ y₀` over `ℤ` at `ω = -1`, `1 = Z_0` and `Z_{e₂}` are
Casimir and `Z_{e₀}` is not. -/
theorem isCasimir_degenerateQP :
    degenerateQP.IsCasimir ℤ (-1) 1 ∧
    degenerateQP.IsCasimir ℤ (-1) (monomial ℤ (-1) degenerateQP.form ![0, 0, 1]) ∧
    ¬ degenerateQP.IsCasimir ℤ (-1) (monomial ℤ (-1) degenerateQP.form ![1, 0, 0]) := by
  refine ⟨⟨0, Submodule.zero_mem _, monomial_zero.symm⟩,
    ⟨![0, 0, 1], (mem_ker_pairForm (by decide) _).2 ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨e₀, he₀, h⟩
  have h' := (mem_ker_pairForm (ι := Fin 3) (i := 0) (j := 1) (by decide) e₀).1 he₀
  rw [← monomial_injective h] at h'
  simp only [Fin.isValue, Matrix.cons_val_zero, one_ne_zero, Matrix.cons_val_one,
      and_true] at h'

/-- Non-instance: on the standard symplectic `ℤ²` over `ℤ` at the root of unity `ω = -1`,
`Z_{(2,0)}` is central but is not Casimir: `(2,0)` is not in the kernel of the pairing. At
`ω = -1` the torus is commutative (`ω^{(a,b)} = ω^{-(a,b)}` for all `a`, `b`), so the first
conjunct holds of every element, `Z_{(1,0)}` included; central and Casimir are told apart in a
non-commutative torus by `not_isCasimir_central_zmod_five`. -/
theorem not_isCasimir_central :
    (∀ w : symplecticQP.form.QuantumTorus ℤ (-1),
      Commute (monomial ℤ (-1) symplecticQP.form ![2, 0]) w) ∧
    ¬ symplecticQP.IsCasimir ℤ (-1) (monomial ℤ (-1) symplecticQP.form ![2, 0]) := by
  refine ⟨commute_monomial fun b => ?_, ?_⟩
  · have h2 : ∀ m : ℤ, (-1 : ℤˣ) ^ (2 * m) = 1 := fun m => Even.neg_one_zpow ⟨m, two_mul m⟩
    have hx : pairForm (Fin 2) 0 1 ![2, 0] b = 2 * b 1 := by
      rw [pairForm_apply]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, sub_zero]
    have hy : pairForm (Fin 2) 0 1 b ![2, 0] = 2 * -b 1 := by
      rw [pairForm_apply]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        Matrix.cons_val_zero, zero_sub, mul_neg, neg_inj]
      ring
    show (-1 : ℤˣ) ^ pairForm (Fin 2) 0 1 ![2, 0] b = (-1 : ℤˣ) ^ pairForm (Fin 2) 0 1 b ![2, 0]
    rw [hx, hy, h2, h2]
  · rintro ⟨e₀, he₀, h⟩
    have h' := (mem_ker_pairForm (ι := Fin 2) (i := 0) (j := 1) (by decide) e₀).1 he₀
    rw [← monomial_injective h] at h'
    simp only [Fin.isValue, Matrix.cons_val_zero, OfNat.ofNat_ne_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, and_true] at h'

/-- On `ℤ³` with `(x, y) = x₀ y₁ − x₁ y₀` over `ℚ` at `ω = 2`, not a root of unity,
`Z_{(0,0,1)}` is Casimir and commutes with everything, while `Z_{(1,0,0)}` is not central: it does
not commute with `Z_{(0,1,0)}` (the two products are `2 Z_{(1,1,0)}` and `2⁻¹ Z_{(1,1,0)}`). -/
theorem isCasimir_degenerateQP_rat_two :
    degenerateQP.IsCasimir ℚ twoQ (monomial ℚ twoQ degenerateQP.form ![0, 0, 1]) ∧
    (∀ w : degenerateQP.form.QuantumTorus ℚ twoQ,
      Commute (monomial ℚ twoQ degenerateQP.form ![0, 0, 1]) w) ∧
    ¬ Commute (monomial ℚ twoQ degenerateQP.form ![1, 0, 0])
      (monomial ℚ twoQ degenerateQP.form ![0, 1, 0]) := by
  have hc : degenerateQP.IsCasimir ℚ twoQ (monomial ℚ twoQ degenerateQP.form ![0, 0, 1]) :=
    ⟨![0, 0, 1], (mem_ker_pairForm (by decide) _).2 ⟨rfl, rfl⟩, rfl⟩
  refine ⟨hc, commute_of_isCasimir twoQ degenerateQP hc, not_commute_monomial ?_⟩
  have h1 : pairForm (Fin 3) 0 1 ![1, 0, 0] ![0, 1, 0] = 1 := by rw [pairForm_apply]; rfl
  have h2 : pairForm (Fin 3) 0 1 ![0, 1, 0] ![1, 0, 0] = -1 := by rw [pairForm_apply]; rfl
  show ((twoQ ^ pairForm (Fin 3) 0 1 ![1, 0, 0] ![0, 1, 0] : ℚˣ) : ℚ) ≠
    ((twoQ ^ pairForm (Fin 3) 0 1 ![0, 1, 0] ![1, 0, 0] : ℚˣ) : ℚ)
  rw [h1, h2, zpow_one, zpow_neg_one, Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num

/-- Non-instance: on the standard symplectic `ℤ²` over `ZMod 5` at `ω = 2`, of order `4`,
`Z_{(2,0)}` is central (`ω^{((2,0),b)} = ω^{-((2,0),b)}`, as `((2,0),b) = 2 b₁` and `ω⁴ = 1`) but
is not Casimir, while `Z_{(1,0)}` is not central: it does not commute with `Z_{(0,1)}` (the two
products are `2 Z_{(1,1)}` and `3 Z_{(1,1)}`). -/
theorem not_isCasimir_central_zmod_five :
    (∀ w : symplecticQP.form.QuantumTorus (ZMod 5) twoZMod5,
      Commute (monomial (ZMod 5) twoZMod5 symplecticQP.form ![2, 0]) w) ∧
    ¬ symplecticQP.IsCasimir (ZMod 5) twoZMod5
      (monomial (ZMod 5) twoZMod5 symplecticQP.form ![2, 0]) ∧
    ¬ Commute (monomial (ZMod 5) twoZMod5 symplecticQP.form ![1, 0])
      (monomial (ZMod 5) twoZMod5 symplecticQP.form ![0, 1]) := by
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨commute_monomial fun b => ?_, ?_, not_commute_monomial ?_⟩
  · have hx : pairForm (Fin 2) 0 1 ![2, 0] b = -2 * b 1 + 4 * b 1 := by
      rw [pairForm_apply]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, sub_zero]
      ring
    have hy : pairForm (Fin 2) 0 1 b ![2, 0] = -2 * b 1 := by
      rw [pairForm_apply]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        Matrix.cons_val_zero, zero_sub]
      ring
    show twoZMod5 ^ pairForm (Fin 2) 0 1 ![2, 0] b = twoZMod5 ^ pairForm (Fin 2) 0 1 b ![2, 0]
    rw [hx, hy, zpow_add, zpow_mul twoZMod5 4, show twoZMod5 ^ (4 : ℤ) = 1 by decide, one_zpow,
      mul_one]
  · rintro ⟨e₀, he₀, h⟩
    have h' := (mem_ker_pairForm (ι := Fin 2) (i := 0) (j := 1) (by decide) e₀).1 he₀
    rw [← monomial_injective h] at h'
    simp only [Fin.isValue, Matrix.cons_val_zero, OfNat.ofNat_ne_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, and_true] at h'
  · have h1 : pairForm (Fin 2) 0 1 ![1, 0] ![0, 1] = 1 := by rw [pairForm_apply]; rfl
    have h2 : pairForm (Fin 2) 0 1 ![0, 1] ![1, 0] = -1 := by rw [pairForm_apply]; rfl
    show ((twoZMod5 ^ pairForm (Fin 2) 0 1 ![1, 0] ![0, 1] : (ZMod 5)ˣ) : ZMod 5) ≠
      ((twoZMod5 ^ pairForm (Fin 2) 0 1 ![0, 1] ![1, 0] : (ZMod 5)ˣ) : ZMod 5)
    rw [h1, h2]
    decide

end Propositions

section InlinePropositions

/-- Non-instance: over `ℤ`, `0` is not Casimir for the zero form on `ℤ`, though it is central.
Catches a definition that reads Casimir as centrality, which accepts `0`.
Catalogue: qt-def-casimir-element-3. -/
theorem not_isCasimir_zero_zeroForm :
    ¬ QuadraticPair.IsCasimir ℤ 1
      ({ carrier := ℤ, form := 0, skew := fun _ _ => by simp } : QuadraticPair) 0 := by
  rintro ⟨e, -, h⟩
  have hne := (basis (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ ℤ)).ne_zero e
  rw [basis, Module.Basis.coe_mk] at hne
  exact hne h.symm

/-- Non-instance (`not_isCasimir_central` with its test object written out): on the standard
symplectic `ℤ²` at `ω = -1`, `Z_{(2,0)}` is not Casimir, although `(2,0)` lies in `E_2` and
`(-1)^{((2,0),b)} = 1` for every `b`. Catches a definition that drops the kernel condition, one that replaces the kernel
by `E_2`, and one that replaces it by `{e | ω^{(e,·)} = 1}`.
Catalogue: qt-def-casimir-element-3. -/
theorem not_isCasimir_two_zero_symplectic :
    ¬ QuadraticPair.IsCasimir ℤ (-1)
      ({ carrier := Fin 2 → ℤ
         form := (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1) -
           (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0)
         skew := fun x y => by simp; ring } : QuadraticPair)
      (monomial ℤ (-1)
        ({ carrier := Fin 2 → ℤ
           form := (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1) -
             (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0)
           skew := fun x y => by simp; ring } : QuadraticPair).form ![2, 0]) :=
  not_isCasimir_central.2

/-- For the zero form on `ℤ`, `Z_1 ≠ 1` is Casimir, since `1` lies in the kernel.
Catches a definition keeping only `1 = Z_0`, which rejects it.
Catalogue: qt-def-casimir-element-3. -/
theorem isCasimir_monomial_one_zeroForm :
    QuadraticPair.IsCasimir ℤ 1
      ({ carrier := ℤ, form := 0, skew := fun _ _ => by simp } : QuadraticPair)
      (monomial ℤ 1 (0 : LinearMap.BilinForm ℤ ℤ) 1) :=
  ⟨1, LinearMap.mem_ker.2 rfl, rfl⟩

end InlinePropositions

end QuantumTorusCasimirSanity
