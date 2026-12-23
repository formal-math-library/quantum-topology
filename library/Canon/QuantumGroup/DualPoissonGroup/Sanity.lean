/-
Tests for the dual Poisson group of an adjoint group.
-/
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Canon.QuantumGroup.DualPoissonGroup
import Canon.Lemmas.QuantumGroup.DualPoissonGroupSL2
import Canon.Lemmas.Gauge.SerreA1Coordinates
import Canon.Lemmas.QuantumGroup.DualPoissonGroupUnique
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.Adjoint
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.Closure
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.Coefficients
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.Differential
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.FiniteType
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.GLTwo
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.GLTwoAction
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.PoissonLie
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.RMatrix
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.StandardLink
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.YangBaxter

/-!
# Tests for `CartanMatrix.dualGroup`, its functions, r-matrices and Poisson structures

* For every Cartan datum of finite type `G*` is a group.  For every integer matrix its members are
  invertible.
* For `𝔰𝔩₂` the pair `(exp ad E, 1)` lies in `G*`, while at every point the factors act on `E`,
  resp. `F`, by one and the same number; so `(1, exp ad E)` and a pair `(t, t)` of torus elements do
  not.
* The regular functions separate points.  For `𝔰𝔩₂` the torus coordinate is one, with regular
  inverse, and all are holomorphic along the curve `s ↦ (exp (s ad E), 1)`, so not every function is
  regular.
* `E ⊗ F + (1/4) H ⊗ H` is a standard r-matrix of `𝔰𝔩₂`; `0` and `F ⊗ E + (1/4) H ⊗ H` are not.
* The Lie algebra of `G*` and the diagonal of `𝔤 × 𝔤` make a Manin triple.  For every nondegenerate
  invariant `c` the regular functions have one differential at the identity, which fills `𝔤`.
* The standard structure of `c` is given by the r-matrix `r` with `c = r + r₂₁`: the coefficients of
  the factors `g`, `h` have the brackets `[r, g₁ g₂]`, `[r, h₁ h₂]` and `[r, h₁ g₂]`.  So there is
  at most one for each `c`; it determines `c`, is multiplied by `t` if `c` is, and vanishes at the
  identity.  For a simple `𝔤` all are multiples of one.
* For `𝔰𝔩₂` the standard structure of `E ⊗ F + F ⊗ E + ½ H ⊗ H` exists, with
  `{a, b} = c² + a b - 1` in the coordinates of `G*`; the zero bracket is standard for no `c`.
* Every nondegenerate invariant `c` is `r + r₂₁` for exactly one `r` with a part in `𝔫₋ ⊗ 𝔫₊`.  Its
  coefficient at `F i ⊗ E i` is `(B (E i) (F i))⁻¹`, with `B` the form that has the Casimir element
  `c`.
* `G*` of `𝔰𝔩₂` is a group with the law `(c, a, b) (d, a', b') = (c d, a + c a', b + c b')` on
  parameters.
* Every standard r-matrix of finite type solves the classical Yang–Baxter equation, and every
  standard r-matrix sends the dual space into the Lie algebra of `G*`.
* `GL_N` and `SL_N`: the pairs in `B₊ × B₋` with inverse diagonals form groups, and those of
  `GL_{n+1}`, `SL_{n+1}` map onto `G*` of type `A_n`, with the fibres of the scalars, two to one for
  `SL₂`; so `G*` of type `A_n` is a group in every rank.
* In matrices the flip of a standard r-matrix of type `A_n` is the r-matrix of `gl_{n+1}` less a
  scalar, in every rank.
* The image under `(b₊, b₋) ↦ b₊ b₋⁻¹` is the big cell: `U₊ T U₋` for any Cartan datum, `B₊ B₋` in
  `GL_N`, where it is the dressing orbit of `1`, contains the centre and is proper for `N = 2`.
* For `GL₂` and `SL₂` the standard structure `{L_s ⊗, L_t} = [R, L_s ⊗ L_t]` of each scale exists on
  the matrix entries, is unique, has `det` as a Casimir, maps onto the one of `𝔰𝔩₂`, and is carried
  by `(g, h) ↦ g h⁻¹` to the Semenov-Tian-Shansky bracket; for `SL₂` that map is two to one. The
  Lie algebra acts on these dual groups so that the map is equivariant for conjugation, and the
  trace of the image is a Casimir.
* The Lie algebra of the dual group of `GL_N` is isotropic and complementary to the diagonal.
* The standard r-matrices of a Cartan datum are those of the nondegenerate invariant forms.
-/

noncomputable section

open TensorProduct

namespace CartanMatrix.DualPoissonGroupSanity

/-- The Lie algebra `𝔰𝔩₂`. -/
abbrev g₁ : Type := Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1)

/-- The Cartan datum of `𝔰𝔩₂`. -/
abbrev sl2Datum : QuantumGroup.CartanDatum (Fin 1) where
  cartan := CartanMatrix.A 1
  d _ := 1
  cartan_diag i := by rw [Subsingleton.elim i 0]; rfl
  cartan_nonpos i j h := absurd (Subsingleton.elim i j) h
  d_pos _ := one_pos
  symm i j := by rw [Subsingleton.elim i j]

/-- The datum of `𝔰𝔩₂` is of finite type. -/
theorem isFiniteType_sl2Datum : sl2Datum.IsFiniteType := by
  intro β hβ
  have h0 : β 0 ≠ 0 := fun h => hβ (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  have hA : (CartanMatrix.A 1) 0 0 = 2 := rfl
  simp only [QuantumGroup.CartanDatum.rootNorm, QuantumGroup.CartanDatum.form,
    QuantumGroup.CartanDatum.toWeight, QuantumGroup.CartanDatum.simpleRoot,
    Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, hA]
  have := mul_self_pos.2 h0
  push_cast
  nlinarith

/-- The dual group of a Cartan datum of finite type is a group: it is closed under products and
contains an inverse of each of its elements. -/
theorem dualGroup_group {I : Type*} [Fintype I] [DecidableEq I] {C : QuantumGroup.CartanDatum I}
    (hC : C.IsFiniteType)
    {p q : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) ×
      Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hp : p ∈ dualGroup C.cartan) (hq : q ∈ dualGroup C.cartan) :
    p * q ∈ dualGroup C.cartan ∧ ∃ p' ∈ dualGroup C.cartan, p * p' = 1 ∧ p' * p = 1 :=
  ⟨FurtherTheory.DualPoissonClosure.mul_mem_dualGroup hC hp hq,
    FurtherTheory.DualPoissonClosure.exists_inverse_mem_dualGroup hC hp⟩

/-- For `𝔰𝔩₂` the elements of `𝔫₊` are the multiples of `E`, those of `𝔫₋` the multiples of
`F`. -/
theorem sl2_nilradicals :
    (∀ x ∈ posNilradical (CartanMatrix.A 1), ∃ a : ℂ, x = a • serreE (CartanMatrix.A 1) 0) ∧
      ∀ x ∈ negNilradical (CartanMatrix.A 1), ∃ a : ℂ, x = a • serreF (CartanMatrix.A 1) 0 := by
  constructor <;> intro x hx <;> induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨1, by rw [Subsingleton.elim i 0, one_smul]⟩
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, (add_smul a b _).symm⟩
  | smul c y _ hy => obtain ⟨a, rfl⟩ := hy; exact ⟨c * a, smul_smul c a _⟩
  | lie y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨0, by rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_smul]⟩

/-- `exp (ad (a E))` fixes `E`, and `exp (ad (a F))` fixes `F`. -/
theorem sl2_unipotent_fix {u v : Module.End ℂ g₁}
    (hu : IsUnipotentElement (CartanMatrix.A 1) (posNilradical (CartanMatrix.A 1)) u)
    (hv : IsUnipotentElement (CartanMatrix.A 1) (negNilradical (CartanMatrix.A 1)) v) :
    u (serreE (CartanMatrix.A 1) 0) = serreE (CartanMatrix.A 1) 0 ∧
      v (serreF (CartanMatrix.A 1) 0) = serreF (CartanMatrix.A 1) 0 := by
  let : Module ℚ (Module.End ℂ g₁) := Module.compHom _ (algebraMap ℚ ℂ)
  let : Module ℚ g₁ := Module.compHom _ (algebraMap ℚ ℂ)
  have key : ∀ (y : g₁) (T : Module.End ℂ g₁), IsNilpotent T → T y = 0 →
      IsNilpotent.exp T y = y := by
    intro y T hT hy
    obtain ⟨n, hn⟩ := hT
    rw [IsNilpotent.exp_eq_sum (k := n + 1) (by rw [pow_succ, hn, zero_mul])]
    rw [LinearMap.sum_apply, Finset.sum_range_succ']
    have : ∀ i : ℕ, ((((i + 1).factorial : ℚ))⁻¹ • T ^ (i + 1)) y = 0 := fun i => by
      change algebraMap ℚ ℂ _ • (T ^ (i + 1)) y = 0
      rw [pow_succ, Module.End.mul_apply, hy, map_zero, smul_zero]
    rw [Finset.sum_eq_zero fun i _ => this i, zero_add]
    change algebraMap ℚ ℂ _ • (T ^ 0) y = y
    simp
  obtain ⟨x, hx, hn, rfl⟩ := hu
  obtain ⟨z, hz, hm, rfl⟩ := hv
  obtain ⟨a, rfl⟩ := sl2_nilradicals.1 x hx
  obtain ⟨b, rfl⟩ := sl2_nilradicals.2 z hz
  exact ⟨key _ _ hn (by simp), key _ _ hm (by simp)⟩

/-- At every point of `G*` of `𝔰𝔩₂` the first factor multiplies `E` and the second `F` by one and
the same nonzero number, and the first multiplies `F`, modulo `𝔟₊`, by its inverse. -/
theorem sl2_factors {p : Module.End ℂ g₁ × Module.End ℂ g₁}
    (hp : p ∈ dualGroup (CartanMatrix.A 1)) :
    ∃ c : ℂˣ, p.1 (serreE (CartanMatrix.A 1) 0) = (c : ℂ) • serreE (CartanMatrix.A 1) 0 ∧
      p.2 (serreF (CartanMatrix.A 1) 0) = (c : ℂ) • serreF (CartanMatrix.A 1) 0 := by
  obtain ⟨c, u, t, v, t', hu, ht, hv, ht', rfl⟩ := hp
  refine ⟨c 0, ?_, ?_⟩
  · rw [Module.End.mul_apply, (ht.2 0).1, map_smul, (sl2_unipotent_fix hu hv).1]
  · rw [Module.End.mul_apply, (ht'.2 0).2, inv_inv, map_smul, (sl2_unipotent_fix hu hv).2]

/-- The pair `(1, exp ad E)` is not in `G*` and the pair `(exp ad E, 1)` is. -/
theorem sl2_exp_mem :
    letI : Module ℚ (Module.End ℂ g₁) := Module.compHom _ (algebraMap ℚ ℂ)
    (IsNilpotent.exp (LieAlgebra.ad ℂ g₁ (serreE (CartanMatrix.A 1) 0)), (1 : Module.End ℂ g₁)) ∈
      dualGroup (CartanMatrix.A 1) ∧
      ((1 : Module.End ℂ g₁), IsNilpotent.exp (LieAlgebra.ad ℂ g₁ (serreE (CartanMatrix.A 1) 0))) ∉
        dualGroup (CartanMatrix.A 1) := by
  let : Module ℚ (Module.End ℂ g₁) := Module.compHom _ (algebraMap ℚ ℂ)
  let : Module ℚ g₁ := Module.compHom _ (algebraMap ℚ ℂ)
  refine ⟨?_, fun hmem => ?_⟩
  · have ht : IsTorusElement (CartanMatrix.A 1) 1 1 := ⟨fun _ _ => rfl, fun i => by simp⟩
    refine ⟨1, _, 1, 1, 1,
      ⟨_, LieSubalgebra.subset_lieSpan ⟨0, rfl⟩, ⟨3, Gauge.serreA1_ad_E_pow_three⟩, rfl⟩, ht,
      ⟨0, zero_mem _, by simp, by simp [IsNilpotent.exp_zero]⟩, ?_, by simp⟩
    rw [show (fun i => ((1 : Fin 1 → ℂˣ) i)⁻¹) = 1 by funext i; simp]
    exact ht
  · obtain ⟨c, -, hc⟩ := sl2_factors hmem
    obtain ⟨a, b, d, ha, hb, hd, -⟩ := Gauge.exists_serreA1_coordinates
    have h := congrArg d hc
    rw [map_smul, IsNilpotent.exp_eq_sum Gauge.serreA1_ad_E_pow_three, LinearMap.sum_apply,
      map_sum] at h
    obtain ⟨h1, h2, h3⟩ := Gauge.serreA1_relations
    have h4 : ⁅serreE (CartanMatrix.A 1) 0, serreH (CartanMatrix.A 1) 0⁆ =
        (-2 : ℂ) • serreE (CartanMatrix.A 1) 0 := by
      rw [← lie_skew, h1, neg_smul]
    have e : ∀ i : ℕ, d ((((i.factorial : ℚ))⁻¹ •
          LieAlgebra.ad ℂ g₁ (serreE (CartanMatrix.A 1) 0) ^ i) (serreF (CartanMatrix.A 1) 0)) =
        (i.factorial : ℂ)⁻¹ *
          d ((LieAlgebra.ad ℂ g₁ (serreE (CartanMatrix.A 1) 0) ^ i)
            (serreF (CartanMatrix.A 1) 0)) := fun i => by
      change d (algebraMap ℚ ℂ _ • _) = _
      simp
    simp only [e, Finset.sum_range_succ, Finset.sum_range_zero] at h
    simp [pow_succ, h3, h4, hd.1, hd.2.1, hd.2.2] at h

/-- A pair of torus elements `(t, t)` with `t E = 2 E` is not in `G*`. -/
theorem sl2_same_torus_notMem (c : Fin 1 → ℂˣ) (hc : (c 0 : ℂ) = 2) (t : Module.End ℂ g₁)
    (ht : IsTorusElement (CartanMatrix.A 1) c t) : (t, t) ∉ dualGroup (CartanMatrix.A 1) := by
  intro hmem
  obtain ⟨d, hd, hd'⟩ := sl2_factors hmem
  obtain ⟨a, b, e, ha, hb, he, -⟩ := Gauge.exists_serreA1_coordinates
  have h1 := congrArg a hd
  have h2 := congrArg b hd'
  simp only [(ht.2 0).1, (ht.2 0).2, map_smul, ha.1, hb.2.1, smul_eq_mul, mul_one,
    Units.val_inv_eq_inv_val, hc] at h1 h2
  rw [← h1] at h2
  norm_num at h2

/-- The torus coordinate of `𝔰𝔩₂` is a regular function and does not vanish; it is also the
coefficient of the second factor at `F`. -/
theorem sl2_torus_coordinate :
    ∃ f : dualGroupFunctions (CartanMatrix.A 1), ∀ p : dualGroup (CartanMatrix.A 1),
      (f : dualGroup (CartanMatrix.A 1) → ℂ) p ≠ 0 ∧
        p.1.1 (serreE (CartanMatrix.A 1) 0) =
          (f : dualGroup (CartanMatrix.A 1) → ℂ) p • serreE (CartanMatrix.A 1) 0 ∧
        p.1.2 (serreF (CartanMatrix.A 1) 0) =
          (f : dualGroup (CartanMatrix.A 1) → ℂ) p • serreF (CartanMatrix.A 1) 0 := by
  obtain ⟨a, b, d, ha, -, -, -⟩ := Gauge.exists_serreA1_coordinates
  refine ⟨⟨_, dualGroupCoefficient_mem (CartanMatrix.A 1) 0 a (serreE (CartanMatrix.A 1) 0)⟩,
    fun p => ?_⟩
  obtain ⟨c, h1, h2⟩ := sl2_factors p.2
  have hf : dualGroupCoefficient (CartanMatrix.A 1) 0 a (serreE (CartanMatrix.A 1) 0) p = c := by
    simp [dualGroupCoefficient, dualGroupComponent, h1, ha.1]
  exact ⟨by simp [hf], by simpa only [hf] using h1, by simpa only [hf] using h2⟩

/-- The regular functions separate the points of `G*`. -/
theorem dualGroupFunctions_separate {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)
    {p q : dualGroup A} (h : ∀ f ∈ dualGroupFunctions A, f p = f q) : p = q := by
  have key : ∀ s, dualGroupComponent A p s = dualGroupComponent A q s := fun s =>
    LinearMap.ext fun x => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
      rw [map_sub, sub_eq_zero]
      exact h _ (dualGroupCoefficient_mem A s φ x))
  exact Subtype.ext (Prod.ext (by simpa [dualGroupComponent] using key 0)
    (by simpa [dualGroupComponent] using key 1))

/-- The regular functions are holomorphic along the curve `s ↦ (exp (s ad E), 1)` in `G*` for
`𝔰𝔩₂`. -/
theorem sl2_curve :
    ∃ γ : ℂ → dualGroup (CartanMatrix.A 1), Function.Injective γ ∧
      ∀ f ∈ dualGroupFunctions (CartanMatrix.A 1), Differentiable ℂ fun s => f (γ s) := by
  let : Module ℚ (Module.End ℂ g₁) := Module.compHom _ (algebraMap ℚ ℂ)
  let T := LieAlgebra.ad ℂ g₁ (serreE (CartanMatrix.A 1) 0)
  let u : ℂ → Module.End ℂ g₁ := fun s =>
    IsNilpotent.exp (LieAlgebra.ad ℂ g₁ (s • serreE (CartanMatrix.A 1) 0))
  have hpow : ∀ s : ℂ, LieAlgebra.ad ℂ g₁ (s • serreE (CartanMatrix.A 1) 0) ^ 3 = 0 := fun s => by
    rw [map_smul, smul_pow, Gauge.serreA1_ad_E_pow_three, smul_zero]
  have hu : ∀ s, u s = 1 + s • T + ((2 : ℂ)⁻¹ * s ^ 2) • T ^ 2 := fun s => by
    simp only [u]
    rw [IsNilpotent.exp_eq_sum (hpow s), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, map_smul, smul_pow, smul_pow]
    have hq : ∀ (c : ℚ) (S : Module.End ℂ g₁), c • S = algebraMap ℚ ℂ c • S := fun _ _ => rfl
    simp only [hq]
    simp [T, smul_pow, smul_smul]
  have hmem : ∀ s, (u s, (1 : Module.End ℂ g₁)) ∈ dualGroup (CartanMatrix.A 1) := fun s => by
    have ht : IsTorusElement (CartanMatrix.A 1) 1 1 := ⟨fun _ _ => rfl, fun i => by simp⟩
    refine ⟨1, u s, 1, 1, 1, ⟨_, (posNilradical (CartanMatrix.A 1)).smul_mem s
      (LieSubalgebra.subset_lieSpan ⟨0, rfl⟩), ⟨3, hpow s⟩, rfl⟩, ht,
      ⟨0, zero_mem _, by simp, by simp [IsNilpotent.exp_zero]⟩, ?_, by simp⟩
    rw [show (fun i => ((1 : Fin 1 → ℂˣ) i)⁻¹) = 1 by funext i; simp]
    exact ht
  refine ⟨fun s => ⟨_, hmem s⟩, fun s t hst => ?_, fun f hf => ?_⟩
  · obtain ⟨a, b, d, ha, hb, hd, -⟩ := Gauge.exists_serreA1_coordinates
    obtain ⟨h1, h2, h3⟩ := Gauge.serreA1_relations
    have h4 : ⁅serreE (CartanMatrix.A 1) 0, serreH (CartanMatrix.A 1) 0⁆ =
        (-2 : ℂ) • serreE (CartanMatrix.A 1) 0 := by
      rw [← lie_skew, h1, neg_smul]
    have h := congrArg (fun q : dualGroup (CartanMatrix.A 1) =>
      d (q.1.1 (serreF (CartanMatrix.A 1) 0))) hst
    simpa [hu, T, pow_two, h3, h4, hd.1, hd.2.1, hd.2.2] using h
  · induction hf using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨i, φ, x, rfl⟩ := hg
      simp only [dualGroupCoefficient, dualGroupComponent]
      split
      · simp only [hu, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
          Module.End.one_apply]
        fun_prop
      · exact differentiable_const _
    | algebraMap c => exact differentiable_const _
    | add g h _ _ hg hh => exact hg.add hh
    | mul g h _ _ hg hh => exact hg.mul hh

/-- Not every function on `G*` is regular. -/
theorem sl2_exists_not_regular :
    ∃ f : dualGroup (CartanMatrix.A 1) → ℂ, f ∉ dualGroupFunctions (CartanMatrix.A 1) := by
  classical
  obtain ⟨γ, hγ, hcont⟩ := sl2_curve
  refine ⟨fun p => if p = γ 0 then 1 else 0, fun hf => ?_⟩
  have h := (hcont _ hf).continuous.isOpen_preimage {(0 : ℂ)}ᶜ isOpen_compl_singleton
  have he : (fun s => if γ s = γ 0 then (1 : ℂ) else 0) ⁻¹' {(0 : ℂ)}ᶜ = {0} := by
    ext s
    simp [hγ.eq_iff]
  rw [he] at h
  exact not_isOpen_singleton (0 : ℂ) h

/-- `E ⊗ F + (1/4) H ⊗ H` is a standard r-matrix of `𝔰𝔩₂`; `0` and the tensor with the factors
in the other order are not. -/
theorem sl2_rMatrix :
    IsStandardRMatrix (CartanMatrix.A 1)
        (serreE (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreF (CartanMatrix.A 1) 0 +
          (4 : ℂ)⁻¹ • (serreH (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreH (CartanMatrix.A 1) 0)) ∧
      ¬ IsStandardRMatrix (CartanMatrix.A 1) 0 ∧
      ¬ IsStandardRMatrix (CartanMatrix.A 1)
        (serreF (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreE (CartanMatrix.A 1) 0 +
          (4 : ℂ)⁻¹ • (serreH (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreH (CartanMatrix.A 1) 0)) := by
  obtain ⟨a, b, d, ha, hb, hd, hx⟩ := Gauge.exists_serreA1_coordinates
  obtain ⟨h1, h2, h3⟩ := Gauge.serreA1_relations
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, fun h => ?_, fun h => ?_⟩
  · simp only [map_add, map_smul, TensorProduct.comm_tmul]
    abel
  · intro x
    have h4 : ⁅serreE (CartanMatrix.A 1) 0, serreH (CartanMatrix.A 1) 0⁆ =
        (-2 : ℂ) • serreE (CartanMatrix.A 1) 0 := by
      rw [← lie_skew, h1, neg_smul]
    have h5 : ⁅serreF (CartanMatrix.A 1) 0, serreH (CartanMatrix.A 1) 0⁆ =
        (2 : ℂ) • serreF (CartanMatrix.A 1) 0 := by
      rw [← lie_skew, h2, neg_smul, neg_neg]
    have h6 : ⁅serreF (CartanMatrix.A 1) 0, serreE (CartanMatrix.A 1) 0⁆ =
        -serreH (CartanMatrix.A 1) 0 := by rw [← lie_skew, h3]
    rw [hx x]
    simp only [map_add, map_smul, TensorProduct.comm_tmul, add_lie, smul_lie, lie_add, lie_smul,
      TensorProduct.LieModule.lie_tmul_right, lie_self, h1, h2, h3, h4, h5, h6,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    module
  · have hform : ∀ ξ : Module.Dual ℂ g₁,
        TensorProduct.lid ℂ g₁ (ξ.rTensor g₁
          (serreE (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreF (CartanMatrix.A 1) 0 +
            (4 : ℂ)⁻¹ • (serreH (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreH (CartanMatrix.A 1) 0) +
            TensorProduct.comm ℂ g₁ g₁
              (serreE (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreF (CartanMatrix.A 1) 0 +
                (4 : ℂ)⁻¹ • (serreH (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreH (CartanMatrix.A 1) 0)))) =
          ξ (serreE (CartanMatrix.A 1) 0) • serreF (CartanMatrix.A 1) 0 +
            ξ (serreF (CartanMatrix.A 1) 0) • serreE (CartanMatrix.A 1) 0 +
            (2⁻¹ * ξ (serreH (CartanMatrix.A 1) 0)) • serreH (CartanMatrix.A 1) 0 := by
      intro ξ
      simp [smul_smul]
      module
    refine ⟨fun ξ η he => ?_, fun y => ⟨a y • b + b y • a + (2 * d y) • d, ?_⟩⟩
    · simp only [hform] at he
      refine LinearMap.ext fun x => ?_
      have e1 := congrArg b he
      have e2 := congrArg a he
      have e3 := congrArg d he
      simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, hd.1, hd.2.1, hd.2.2] at e1 e2 e3
      rw [hx x]
      simp [e1, e2, e3]
    · simp only [hform]
      conv_rhs => rw [hx y]
      simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, hd.1, hd.2.1, hd.2.2]
      abel
  · refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span
      ⟨_, LieSubalgebra.subset_lieSpan ⟨0, rfl⟩, _, LieSubalgebra.subset_lieSpan ⟨0, rfl⟩,
        rfl⟩)) (Submodule.mem_sup_right ?_)
    have e : (4 : ℂ)⁻¹ • (serreH (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreH (CartanMatrix.A 1) 0) =
        (8 : ℂ)⁻¹ • (serreH (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreH (CartanMatrix.A 1) 0 +
          serreH (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreH (CartanMatrix.A 1) 0) := by
      module
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, Submodule.subset_span ⟨0, rfl⟩, _, Submodule.subset_span ⟨0, rfl⟩, rfl⟩)
  · obtain ⟨⟨-, -, hbij⟩, -⟩ := h
    have := hbij.injective (a₁ := a) (a₂ := 0) (by simp)
    simpa [this] using ha.1
  · have hmem := h.2
    let η := (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ b a))
    have hη : η (serreF (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreE (CartanMatrix.A 1) 0 +
        (4 : ℂ)⁻¹ • (serreH (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreH (CartanMatrix.A 1) 0)) = 0 := by
      refine LinearMap.mem_ker.mp ((sup_le ?_ ?_ : _ ≤ LinearMap.ker η) hmem)
      · rw [Submodule.span_le]
        rintro z ⟨x, hxm, y, hym, rfl⟩
        obtain ⟨p, rfl⟩ := sl2_nilradicals.1 x hxm
        simp [η, hb.1]
      · rw [Submodule.span_le]
        rintro z ⟨x, hxm, y, hym, rfl⟩
        have hb0 : ∀ w ∈ cartanSpan (CartanMatrix.A 1), b w = 0 := by
          intro w hw
          refine (Submodule.span_le.mpr ?_ : cartanSpan (CartanMatrix.A 1) ≤ LinearMap.ker b) hw
          rintro _ ⟨i, rfl⟩
          simp [Subsingleton.elim i 0, hb.2.2]
        simp [η, hb0 x hxm, hb0 y hym]
    simp [η, hb.2.1, ha.1, hb.2.2] at hη

/-- A nonzero multiple of a standard r-matrix is a standard r-matrix. -/
theorem standard_smul {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)
    {r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A} (hr : IsStandardRMatrix A r)
    {t : ℂ} (ht : t ≠ 0) : IsStandardRMatrix A (t • r) :=
  FurtherTheory.DualPoissonFiniteType.standard_smul hr ht

/-! ### The standard structures of finite type -/

section Standard

open CartanMatrix.DualPoissonUnique FurtherTheory.DualPoissonFiniteType

variable {I : Type*} [Fintype I] [DecidableEq I] {C : QuantumGroup.CartanDatum I}
  {hC : C.IsFiniteType}
  {c c' : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
  {P Q : PoissonAlgebra ℂ (dualGroupFunctions C.cartan)}

omit [Fintype I] in
/-- Every element of `𝔤` is `a - b` for a pair `(a, b)` in the Lie algebra of `G*`. -/
theorem exists_mem_dualLieAlgebra (d : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ a ∈ dualLieAlgebra C.cartan, a.1 - a.2 = d := by
  obtain ⟨p, hp, η, hη, m, hm, rfl⟩ := exists_decomposition d
  exact ⟨_, ⟨p, hp, -m, neg_mem hm, (2 : ℂ)⁻¹ • η, Submodule.smul_mem _ _ hη, rfl⟩, by module⟩

/-- For every nondegenerate invariant element `c` the regular functions have a differential at the
identity; it is unique and takes every value in `𝔤`. -/
theorem existsUnique_differential (hC : C.IsFiniteType) (hc : LieAlgebra.IsInvariantPairing ℂ c) :
    ∃ δ : dualGroupFunctions C.cartan →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan,
      Function.Surjective δ ∧ ∀ δ', IsDifferentialAtOne C.cartan c δ' ↔ δ' = δ := by
  obtain ⟨r, rfl, hr⟩ := exists_rMatrix hC hc
  obtain ⟨B, hs, hi, hB, hBc⟩ := exists_inverse_form hr
  obtain ⟨δ, h1, h2, h3, -⟩ := exists_differential hC hr hs hi hB hBc
    (e := ⟨1, one_mem_dualGroup C.cartan⟩) rfl
  have hδ : IsDifferentialAtOne C.cartan (r + TensorProduct.comm ℂ _ _ r) δ := by
    refine ⟨h1, fun ξ a ha h φ x => ?_⟩
    obtain ⟨z, rfl⟩ := hB ξ
    obtain ⟨p, hp, m, hm, η, hη, rfl⟩ := ha
    obtain rfl : p - m + (2 : ℂ) • η = z := by
      rw [← hBc z]
      refine Eq.trans ?_ h
      module
    exact ⟨h2 0 φ x p hp η hη m hm, h2 1 φ x p hp η hη m hm⟩
  refine ⟨δ, h3, fun δ' => ⟨fun h => LinearMap.ext fun f => ?_, fun h => h ▸ hδ⟩⟩
  have hone : ∀ {d}, IsDifferentialAtOne C.cartan (r + TensorProduct.comm ℂ _ _ r) d →
      d 1 = 0 := fun {d} h => by
    have e := h.1 1 1
    rw [mul_one, show ((1 : dualGroupFunctions C.cartan) : dualGroup C.cartan → ℂ)
      ⟨1, one_mem_dualGroup C.cartan⟩ = 1 from rfl, one_smul] at e
    exact left_eq_add.1 e
  induction f using function_induction with
  | hc s φ x =>
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ξ => ?_)
    obtain ⟨a, ha, e⟩ := exists_mem_dualLieAlgebra
      (TensorProduct.lid ℂ _ (ξ.rTensor _ (r + TensorProduct.comm ℂ _ _ r)))
    rw [map_sub, sub_eq_zero]
    fin_cases s
    · exact (h.2 ξ a ha e φ x).1.trans (hδ.2 ξ a ha e φ x).1.symm
    · exact (h.2 ξ a ha e φ x).2.trans (hδ.2 ξ a ha e φ x).2.symm
  | hr t => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hone h, hone hδ]
  | hadd f g hf hg => rw [map_add, map_add, hf, hg]
  | hmul f g hf hg => rw [h.1, hδ.1, hf, hg]

/-- **The r-matrix formula.**  If `r` has a part in `𝔫₋ ⊗ 𝔫₊` and a symmetric part in `𝔥 ⊗ 𝔥`, the
standard structure of `r + r₂₁` is the one with the brackets `[r, g₁ g₂]`, `[r, h₁ h₂]` and
`[r, h₁ g₂]` of the coefficients of the two factors `g` and `h`. -/
theorem standard_iff_rMatrix
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r)) :
    IsStandardDualPoisson C hC (r + TensorProduct.comm ℂ _ _ r) P ↔ ∀ s φ x s' ψ y,
      (P.bracket ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩
          ⟨_, dualGroupCoefficient_mem C.cartan s' ψ y⟩ : dualGroup C.cartan → ℂ) =
        standardBracketValue C.cartan r s φ x s' ψ y :=
  isStandardDualPoisson_iff hC hr P

/-- Every standard structure has the r-matrix formula for some `r` with `r + r₂₁ = c`. -/
theorem exists_rMatrix_of_standard (hP : IsStandardDualPoisson C hC c P) :
    ∃ r, r + TensorProduct.comm ℂ _ _ r = c ∧
      IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r) ∧ ∀ s φ x s' ψ y,
        (P.bracket ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩
            ⟨_, dualGroupCoefficient_mem C.cartan s' ψ y⟩ : dualGroup C.cartan → ℂ) =
          standardBracketValue C.cartan r s φ x s' ψ y := by
  obtain ⟨r, rfl, hr⟩ := exists_rMatrix hC hP.1
  exact ⟨r, rfl, hr, (standard_iff_rMatrix hr).1 hP⟩

/-- There is at most one standard structure for each `c`. -/
theorem standard_unique (hP : IsStandardDualPoisson C hC c P)
    (hQ : IsStandardDualPoisson C hC c Q) : P.bracket = Q.bracket := by
  obtain ⟨r, rfl, hr, h⟩ := exists_rMatrix_of_standard hP
  exact bracket_eq fun s φ x s' ψ y =>
    Subtype.ext ((h s φ x s' ψ y).trans ((standard_iff_rMatrix hr).1 hQ s φ x s' ψ y).symm)

/-- A standard structure belongs to one element `c` only. -/
theorem standard_determines (hP : IsStandardDualPoisson C hC c P)
    (hP' : IsStandardDualPoisson C hC c' P) : c = c' := by
  obtain ⟨hc, -, δ, hδ, hb⟩ := hP
  obtain ⟨hc', -, δ', hδ', hb'⟩ := hP'
  obtain ⟨δ₀, h3, e⟩ := existsUnique_differential hC hc
  obtain rfl := (e δ).1 hδ
  obtain ⟨δ₀', h3', e'⟩ := existsUnique_differential hC hc'
  obtain rfl := (e' δ').1 hδ'
  obtain ⟨B, hs, hi, hB, hBc⟩ := exists_form_of_pairing hc
  obtain ⟨B', hs', hi', hB', hBc'⟩ := exists_form_of_pairing hc'
  have hinj : ∀ {z}, B' z = 0 → z = 0 := fun {z} h => by
    rw [← hBc' z, h]
    simp [contract]
  have hone : δ 1 = 0 ∧ δ' 1 = 0 := by
    have a := hδ.1 1 1
    have b := hδ'.1 1 1
    rw [mul_one, show ((1 : dualGroupFunctions C.cartan) : dualGroup C.cartan → ℂ)
      ⟨1, one_mem_dualGroup C.cartan⟩ = 1 from rfl, one_smul] at a b
    exact ⟨left_eq_add.1 a, left_eq_add.1 b⟩
  have hval : ∀ f d, B d (δ f) = B' d (δ' f) := fun f d => by
    obtain ⟨a, ha, had⟩ := exists_mem_dualLieAlgebra d
    induction f using function_induction with
    | hc s φ x =>
      have h := hδ.2 (B d) a ha (had.trans (hBc d).symm) φ x
      have h' := hδ'.2 (B' d) a ha (had.trans (hBc' d).symm) φ x
      fin_cases s
      · exact h.1.trans h'.1.symm
      · exact h.2.trans h'.2.symm
    | hr t => simp only [Algebra.algebraMap_eq_smul_one, map_smul, hone.1, hone.2, map_zero]
    | hadd f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | hmul f g hf hg =>
      rw [hδ.1, hδ'.1, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hf, hg]
  have hextB : ∀ {z z'}, (∀ d, B' d z = B' d z') → z = z' := fun {z z'} h => by
    refine sub_eq_zero.1 (hinj (LinearMap.ext fun d => ?_))
    rw [hs', map_sub, h, sub_self, LinearMap.zero_apply]
  have hδδ : ∀ f, δ f = δ' f := fun f => by
    have hz : ∀ w : Matrix.ToLieAlgebra ℂ C.cartan, ⁅δ f - δ' f, w⁆ = 0 := fun w => by
      obtain ⟨g, rfl⟩ := h3' w
      rw [sub_lie, sub_eq_zero]
      refine hextB fun d => ?_
      have e1 := hval (P.bracket f g) d
      rw [hb, hb', ← hi, hval, hi'] at e1
      exact e1
    have hW : ∀ x y : Matrix.ToLieAlgebra ℂ C.cartan, B' (δ f - δ' f) ⁅x, y⁆ = 0 := fun x y => by
      rw [← hi', hz, map_zero, LinearMap.zero_apply]
    have htwo : ∀ i, (C.cartan i i : ℂ) = 2 := fun i => by
      rw [C.cartan_diag]
      norm_num
    have htop := serre_eq_top C.cartan (LinearMap.ker (B' (δ f - δ' f)))
      (fun i => by
        have h := hW (serreE C.cartan i) (serreF C.cartan i)
        rwa [serre_lie_E_F, if_pos rfl] at h)
      (fun i => by
        have h := hW (serreH C.cartan i) (serreE C.cartan i)
        rw [serre_lie_H_E, ← Int.cast_smul_eq_zsmul ℂ, htwo] at h
        exact (Submodule.smul_mem_iff _ two_ne_zero).1 h)
      (fun i => by
        have h := hW (serreH C.cartan i) (serreF C.cartan i)
        rw [serre_lie_H_F, ← Int.cast_smul_eq_zsmul ℂ, htwo, map_neg, neg_eq_zero] at h
        exact (Submodule.smul_mem_iff _ two_ne_zero).1 h)
      fun x _ y _ => hW x y
    exact sub_eq_zero.1 (hinj (LinearMap.ker_eq_top.1 htop))
  have hBB : B = B' := LinearMap.ext fun d => LinearMap.ext fun z => by
    obtain ⟨f, rfl⟩ := h3 z
    rw [hval, hδδ]
  subst hBB
  exact sub_eq_zero.1 (eq_zero_of_contract fun ξ => by
    obtain ⟨z, rfl⟩ := hB ξ
    rw [map_sub, hBc, hBc', sub_self])

/-- If `c` is multiplied by `t ≠ 0`, so is the standard structure. -/
theorem standard_scale (hP : IsStandardDualPoisson C hC c P) {t : ℂ} (ht : t ≠ 0)
    (hQ : Q.bracket = t • P.bracket) : IsStandardDualPoisson C hC (t • c) Q := by
  obtain ⟨r, rfl, hr, h⟩ := exists_rMatrix_of_standard hP
  have e := standard_iff_rMatrix (hC := hC) (P := Q) (r := t • r)
    (by rw [map_smul]; exact FurtherTheory.DualPoissonFiniteType.standard_smul hr ht)
  rw [map_smul, ← smul_add] at e
  refine e.2 fun s φ x s' ψ y => ?_
  rw [hQ]
  change t • (P.bracket _ _ : dualGroup C.cartan → ℂ) = _
  rw [h]
  funext p
  simp only [standardBracketValue, Pi.smul_apply, map_smul, ← smul_neg]
  split <;> simp

/-- For a simple `𝔤` the standard structures are the nonzero multiples of any one of them. -/
theorem simple_standard_scale (hI : C.IsIndecomposable) (hP : IsStandardDualPoisson C hC c P)
    (hQ : IsStandardDualPoisson C hC c' Q) :
    ∃ t : ℂ, t ≠ 0 ∧ c' = t • c ∧ Q.bracket = t • P.bracket := by
  obtain ⟨r, rfl, hr⟩ := exists_rMatrix hC hP.1
  obtain ⟨r', rfl, hr'⟩ := exists_rMatrix hC hQ.1
  obtain ⟨t, ht, rfl⟩ := exists_smul_standard hC hI hr hr'
  obtain ⟨R, hR⟩ := exists_bracket_smul P t
  have e : t • r + TensorProduct.comm ℂ _ _ (t • r) = t • (r + TensorProduct.comm ℂ _ _ r) := by
    rw [map_smul, smul_add]
  rw [e] at hQ
  exact ⟨t, ht, e, (standard_unique hQ (standard_scale hP ht hR)).trans hR⟩

/-- A standard bracket vanishes at the identity of `G*`. -/
theorem bracket_one (hP : IsStandardDualPoisson C hC c P) (f g : dualGroupFunctions C.cartan) :
    (P.bracket f g : dualGroup C.cartan → ℂ) ⟨1, one_mem_dualGroup C.cartan⟩ = 0 := by
  have hskew : ∀ a b, P.bracket a b = -P.bracket b a := fun a b => by
    have h := P.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hconst : ∀ a t, P.bracket a (algebraMap ℂ _ t) = 0 := fun a t => by
    have h := P.leibniz a 1 1
    simp only [mul_one, one_mul] at h
    rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.1 h, smul_zero]
  have key : ∀ a, (∀ s φ x, (P.bracket a ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩ :
      dualGroup C.cartan → ℂ) ⟨1, one_mem_dualGroup C.cartan⟩ = 0) → ∀ b,
      (P.bracket a b : dualGroup C.cartan → ℂ) ⟨1, one_mem_dualGroup C.cartan⟩ = 0 :=
    fun a ha b => by
      induction b using function_induction with
      | hc s φ x => exact ha s φ x
      | hr t => rw [hconst]; rfl
      | hadd f g hf hg => rw [map_add]; exact (congrArg₂ (· + ·) hf hg).trans (add_zero 0)
      | hmul f g hf hg =>
        rw [P.leibniz]
        simp [hf, hg]
  refine key f (fun s φ x => ?_) g
  rw [hskew]
  refine neg_eq_zero.2 (key _ (fun s' ψ y => ?_) f)
  have h := hP.2.1 ⟨1, one_mem_dualGroup _⟩ ⟨1, one_mem_dualGroup _⟩ ⟨1, one_mem_dualGroup _⟩
    (mul_one 1).symm s φ x s' ψ y
  have hc : ∀ s, dualGroupComponent C.cartan ⟨1, one_mem_dualGroup _⟩ s = 1 := fun s => by
    rw [dualGroupComponent]
    split <;> rfl
  simp only [hc] at h
  exact left_eq_add.1 h

/-- The Lie algebra of `G*` and the diagonal of `𝔤 × 𝔤` make a Manin triple: the first is closed
under the bracket, isotropic for the difference of an invariant form on the two factors, and
complementary to the diagonal. -/
theorem dualLieAlgebra_maninTriple (hC : C.IsFiniteType) (hc : LieAlgebra.IsInvariantPairing ℂ c) :
    (∀ a ∈ dualLieAlgebra C.cartan, ∀ b ∈ dualLieAlgebra C.cartan,
      (⁅a.1, b.1⁆, ⁅a.2, b.2⁆) ∈ dualLieAlgebra C.cartan) ∧
    (∀ B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
      (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) → ∀ a ∈ dualLieAlgebra C.cartan,
        ∀ b ∈ dualLieAlgebra C.cartan, B a.1 b.1 = B a.2 b.2) ∧
    ∀ X Y, ∃! Z, (X - Z, Y - Z) ∈ dualLieAlgebra C.cartan := by
  refine ⟨?_, fun B hi => ?_, fun X Y => ?_⟩
  · rintro _ ⟨x, hx, y, hy, h, hh, rfl⟩ _ ⟨x', hx', y', hy', h', hh', rfl⟩
    refine ⟨⁅x, x'⁆ + ⁅h, x'⁆ - ⁅h', x⁆, sub_mem (add_mem (LieSubalgebra.lie_mem _ hx hx')
      ((lie_cartan_mem hh).1 hx')) ((lie_cartan_mem hh').1 hx),
      ⁅y, y'⁆ - ⁅h, y'⁆ + ⁅h', y⁆, add_mem (sub_mem (LieSubalgebra.lie_mem _ hy hy')
      ((lie_cartan_mem hh).2 hy')) ((lie_cartan_mem hh').2 hy), 0, zero_mem _, ?_⟩
    have e := lie_cartan_cartan hh hh'
    refine Prod.ext ?_ ?_
    · simp only [add_lie, lie_add, e, ← lie_skew x h']
      abel
    · simp only [sub_lie, lie_sub, e, ← lie_skew y h']
      abel
  · have hz : ∀ {S T : Set ℤ}, (∀ a ∈ S, ∀ b ∈ T, a + b ≠ 0) → ∀ {x y},
        x ∈ heightSum C S → y ∈ heightSum C T → B x y = 0 := fun {S T} h {x y} hx hy =>
      form_eq_zero_sums hC hi h hx hy
    have hH : ∀ {x}, x ∈ cartanSpan C.cartan → x ∈ heightSum C ({0} : Set ℤ) := fun hx =>
      Submodule.mem_iSup_of_mem ⟨0, rfl⟩ (cartanSpan_le C hx)
    rintro _ ⟨x, hx, y, hy, h, hh, rfl⟩ _ ⟨x', hx', y', hy', h', hh', rfl⟩
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [hz (fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) => by omega) (pos_mem C hx) (pos_mem C hx'),
      hz (fun a (ha : 1 ≤ a) b (hb : b = 0) => by omega) (pos_mem C hx) (hH hh'),
      hz (fun a (ha : a = 0) b (hb : 1 ≤ b) => by omega) (hH hh) (pos_mem C hx'),
      hz (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => by omega) (neg_mem_heightSum C hy)
        (neg_mem_heightSum C hy'),
      hz (fun a (ha : a ≤ -1) b (hb : b = 0) => by omega) (neg_mem_heightSum C hy) (hH hh'),
      hz (fun a (ha : a = 0) b (hb : b ≤ -1) => by omega) (hH hh) (neg_mem_heightSum C hy')]
    ring
  · obtain ⟨B, -, hi, -, hBc⟩ := exists_form_of_pairing hc
    obtain ⟨a, ha, e⟩ := exists_mem_dualLieAlgebra (X - Y)
    have e' : Y - (X - a.1) = a.2 := by rw [← sub_sub_cancel a.1 a.2, e]; abel
    refine ⟨X - a.1, by beta_reduce; rwa [sub_sub_cancel, e'], fun Z hZ => ?_⟩
    obtain ⟨x, hx, y, hy, h, hh, rfl⟩ := ha
    obtain ⟨x', hx', y', hy', h', hh', hz⟩ := hZ
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    dsimp only at h1 h2 e
    obtain ⟨hx0, hh0, -⟩ := parts_eq_zero hC hi (fun z hz => by rw [← hBc z, hz]; simp [contract])
      (sub_mem hx' hx) (Submodule.smul_mem _ (2 : ℂ) (sub_mem hh' hh)) (sub_mem hy hy')
      (by
        have e1 : x' + h' - (y' - h') = x + h - (y - h) := by rw [← h1, ← h2, e]; abel
        rw [← sub_eq_zero.2 e1]
        module)
    rw [sub_eq_zero.1 hx0, sub_eq_zero.1 ((smul_eq_zero.1 hh0).resolve_left two_ne_zero)] at h1
    rw [← h1, sub_sub_cancel]

end Standard

/-! ### The case of `𝔰𝔩₂` -/

/-- The Cartan matrix of type `A₁`. -/
abbrev A₁ : Matrix (Fin 1) (Fin 1) ℤ := CartanMatrix.A 1

/-- The generator `E` of `𝔰𝔩₂`. -/
abbrev E₀ : g₁ := serreE (CartanMatrix.A 1) 0

/-- The generator `F` of `𝔰𝔩₂`. -/
abbrev F₀ : g₁ := serreF (CartanMatrix.A 1) 0

/-- The generator `H` of `𝔰𝔩₂`. -/
abbrev H₀ : g₁ := serreH (CartanMatrix.A 1) 0

/-- A linear map of `𝔰𝔩₂` given by its values on `E`, `F`, `H`. -/
theorem sl2_exists_map (e f h : g₁) :
    ∃ t : Module.End ℂ g₁, t E₀ = e ∧ t F₀ = f ∧ t H₀ = h := by
  obtain ⟨a, b, d, ha, hb, hd, -⟩ := Gauge.exists_serreA1_coordinates
  exact ⟨a.smulRight e + b.smulRight f + d.smulRight h, by simp [ha.1, hb.1, hd.1],
    by simp [ha.2.1, hb.2.1, hd.2.1], by simp [ha.2.2, hb.2.2, hd.2.2]⟩

/-- A torus element of `𝔰𝔩₂` fixes `H`, and every value at `E` occurs. -/
theorem sl2_torus (c : Fin 1 → ℂˣ) :
    (∀ t, IsTorusElement A₁ c t → t H₀ = H₀) ∧ ∃ t, IsTorusElement A₁ c t := by
  obtain ⟨h1, h2, h3⟩ := Gauge.serreA1_relations
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [show H₀ = ⁅E₀, F₀⁆ from h3.symm, ht.1, (ht.2 0).1, (ht.2 0).2, smul_lie, lie_smul,
      smul_smul, Units.mul_inv, one_smul]
  · obtain ⟨t, tE, tF, tH⟩ := sl2_exists_map ((c 0 : ℂ) • E₀) (((c 0)⁻¹ : ℂˣ).val • F₀) H₀
    refine ⟨t, fun x y => ?_, fun i => by rw [Subsingleton.elim i 0]; exact ⟨tE, tF⟩⟩
    obtain ⟨a, b, d, -, -, -, hx⟩ := Gauge.exists_serreA1_coordinates
    have h4 : ⁅E₀, H₀⁆ = (-2 : ℂ) • E₀ := by rw [← lie_skew, h1, neg_smul]
    have h5 : ⁅F₀, H₀⁆ = (2 : ℂ) • F₀ := by rw [← lie_skew, h2, neg_smul, neg_neg]
    have h6 : ⁅F₀, E₀⁆ = -H₀ := by rw [← lie_skew, h3]
    rw [hx x, hx y]
    simp only [map_add, map_smul, lie_add, add_lie, lie_smul, smul_lie, lie_self, h1, h2, h3, h4,
      h5, h6, tE, tF, tH, smul_zero, map_neg, smul_neg, smul_smul, zero_add, add_zero]
    match_scalars <;> field_simp

/-- The values of `exp (ad (a E))` and of `exp (ad (b F))` of `𝔰𝔩₂`. -/
theorem sl2_exp (a b : ℂ) :
    letI : Module ℚ (Module.End ℂ g₁) := Module.compHom _ (algebraMap ℚ ℂ)
    let u := IsNilpotent.exp (LieAlgebra.ad ℂ g₁ (a • E₀))
    let v := IsNilpotent.exp (LieAlgebra.ad ℂ g₁ (b • F₀))
    (u E₀ = E₀ ∧ u H₀ = H₀ - (2 * a) • E₀ ∧ u F₀ = F₀ + a • H₀ - a ^ 2 • E₀) ∧
      v F₀ = F₀ ∧ v H₀ = H₀ + (2 * b) • F₀ ∧ v E₀ = E₀ - b • H₀ - b ^ 2 • F₀ := by
  let : Module ℚ (Module.End ℂ g₁) := Module.compHom _ (algebraMap ℚ ℂ)
  have hq : ∀ (c : ℚ) (S : Module.End ℂ g₁), c • S = algebraMap ℚ ℂ c • S := fun _ _ => rfl
  obtain ⟨h1, h2, h3⟩ := Gauge.serreA1_relations
  have h4 : ⁅E₀, H₀⁆ = (-2 : ℂ) • E₀ := by rw [← lie_skew, h1, neg_smul]
  have h5 : ⁅F₀, H₀⁆ = (2 : ℂ) • F₀ := by rw [← lie_skew, h2, neg_smul, neg_neg]
  have h6 : ⁅F₀, E₀⁆ = -H₀ := by rw [← lie_skew, h3]
  have key : ∀ (z : g₁) (s : ℂ), LieAlgebra.ad ℂ g₁ z ^ 3 = 0 → ∀ y,
      IsNilpotent.exp (LieAlgebra.ad ℂ g₁ (s • z)) y =
        y + s • ⁅z, y⁆ + (s ^ 2 / 2) • ⁅z, ⁅z, y⁆⁆ := by
    intro z s hz y
    have h0 : LieAlgebra.ad ℂ g₁ (s • z) ^ 3 = 0 := by rw [map_smul, smul_pow, hz, smul_zero]
    rw [IsNilpotent.exp_eq_sum h0, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hq]
    simp [pow_two, smul_smul]
    match_scalars
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    rw [key _ _ (by first | exact Gauge.serreA1_ad_E_pow_three |
      exact Gauge.serreA1_ad_F_pow_three)] <;>
    simp only [h3, h4, h5, h6, lie_self, lie_smul, lie_neg, lie_zero, smul_zero] <;>
    module

/-- Points of `G*` of `𝔰𝔩₂` with given torus value and unipotent parameters: they exist, and
every point is one. -/
def IsPoint (c : ℂˣ) (a b : ℂ) (p : dualGroup A₁) : Prop :=
  (p.1.1 E₀ = (c : ℂ) • E₀ ∧ p.1.1 F₀ = (c⁻¹ : ℂˣ).val • (F₀ + a • H₀ - a ^ 2 • E₀) ∧
      p.1.1 H₀ = H₀ - (2 * a) • E₀) ∧
    p.1.2 F₀ = (c : ℂ) • F₀ ∧ p.1.2 E₀ = (c⁻¹ : ℂˣ).val • (E₀ - b • H₀ - b ^ 2 • F₀) ∧
      p.1.2 H₀ = H₀ + (2 * b) • F₀

/-- Every triple of parameters occurs. -/
theorem exists_isPoint (c : ℂˣ) (a b : ℂ) : ∃ p, IsPoint c a b p := by
  let : Module ℚ (Module.End ℂ g₁) := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨t, ht⟩ := (sl2_torus fun _ => c).2
  obtain ⟨t', ht'⟩ := (sl2_torus fun _ => c⁻¹).2
  obtain ⟨⟨uE, uH, uF⟩, vF, vH, vE⟩ := sl2_exp a b
  refine ⟨⟨(IsNilpotent.exp (LieAlgebra.ad ℂ g₁ (a • E₀)) * t,
    IsNilpotent.exp (LieAlgebra.ad ℂ g₁ (b • F₀)) * t'), fun _ => c, _, t, _, t',
    ⟨_, SMulMemClass.smul_mem a (LieSubalgebra.subset_lieSpan ⟨0, rfl⟩), ⟨3, ?_⟩, rfl⟩, ht,
    ⟨_, SMulMemClass.smul_mem b (LieSubalgebra.subset_lieSpan ⟨0, rfl⟩), ⟨3, ?_⟩, rfl⟩, ht',
    rfl⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [map_smul, smul_pow, Gauge.serreA1_ad_E_pow_three, smul_zero]
  · rw [map_smul, smul_pow, Gauge.serreA1_ad_F_pow_three, smul_zero]
  all_goals
    simp only [Module.End.mul_apply, (ht.2 0).1, (ht.2 0).2, (ht'.2 0).1, (ht'.2 0).2,
      (sl2_torus _).1 t ht, (sl2_torus _).1 t' ht', LinearMap.map_smul, uE, uH, uF, vE, vH, vF,
      inv_inv]

/-- Every point has parameters. -/
theorem isPoint_surjective (p : dualGroup A₁) : ∃ c a b, IsPoint c a b p := by
  obtain ⟨⟨p, q⟩, c, u, t, v, t', ⟨x, hx, -, rfl⟩, ht, ⟨y, hy, -, rfl⟩, ht', h⟩ := p
  obtain ⟨a, rfl⟩ := sl2_nilradicals.1 x hx
  obtain ⟨b, rfl⟩ := sl2_nilradicals.2 y hy
  obtain ⟨⟨uE, uH, uF⟩, vF, vH, vE⟩ := sl2_exp a b
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨c 0, a, b, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [Module.End.mul_apply, (ht.2 0).1, (ht.2 0).2, (ht'.2 0).1, (ht'.2 0).2,
      (sl2_torus _).1 t ht, (sl2_torus _).1 t' ht', LinearMap.map_smul, uE, uH, uF, vE, vH, vF,
      inv_inv]

/-- The parameters determine the point. -/
theorem isPoint_unique {c : ℂˣ} {a b : ℂ} {p p' : dualGroup A₁}
    (h : IsPoint c a b p) (h' : IsPoint c a b p') : p = p' := by
  obtain ⟨α, β, δ, -, -, -, hx⟩ := Gauge.exists_serreA1_coordinates
  refine Subtype.ext (Prod.ext ?_ ?_) <;> refine LinearMap.ext fun x => ?_ <;>
    rw [hx x] <;>
    simp only [map_add, map_smul, h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2, h'.1.1,
      h'.1.2.1, h'.1.2.2, h'.2.1, h'.2.2.1, h'.2.2.2]

/-- The point with given parameters. -/
def point (T : ℂˣ × ℂ × ℂ) : dualGroup A₁ :=
  (exists_isPoint T.1 T.2.1 T.2.2).choose

/-- The chosen point has the given parameters. -/
theorem isPoint_point (T : ℂˣ × ℂ × ℂ) : IsPoint T.1 T.2.1 T.2.2 (point T) :=
  (exists_isPoint T.1 T.2.1 T.2.2).choose_spec

/-- Every point is the point of some parameters. -/
theorem point_surjective : Function.Surjective point := fun p => by
  obtain ⟨c, a, b, h⟩ := isPoint_surjective p
  exact ⟨(c, a, b), isPoint_unique (isPoint_point (c, a, b)) h⟩

/-- Different parameters give different points. -/
theorem point_injective : Function.Injective point := fun ⟨c, a, b⟩ ⟨c', a', b'⟩ h => by
  obtain ⟨α, β, δ, hα, hβ, -, -⟩ := Gauge.exists_serreA1_coordinates
  have h1 := isPoint_point (c, a, b)
  rw [h] at h1
  have h2 := isPoint_point (c', a', b')
  have e1 := congrArg α (h1.1.1.symm.trans h2.1.1)
  have e2 := congrArg α (h1.1.2.2.symm.trans h2.1.2.2)
  have e3 := congrArg β (h1.2.2.2.symm.trans h2.2.2.2)
  simp [hα.1, hα.2.2, hβ.2.1, hβ.2.2] at e1 e2 e3
  simp [Units.ext e1, e2, e3]

/-- The parameters of a point. -/
def coords (p : dualGroup A₁) : ℂˣ × ℂ × ℂ :=
  (point_surjective p).choose

/-- The parameters of a point give it back. -/
theorem point_coords (p : dualGroup A₁) : point (coords p) = p :=
  (point_surjective p).choose_spec

/-- The point of given parameters has these parameters. -/
theorem coords_point (T : ℂˣ × ℂ × ℂ) : coords (point T) = T :=
  point_injective (point_coords _)

/-- The four coordinate functions `c`, `c⁻¹`, `a`, `b`. -/
def coordFn (k : Fin 4) (p : dualGroup A₁) : ℂ :=
  ![((coords p).1 : ℂ), ((coords p).1 : ℂ)⁻¹, (coords p).2.1, (coords p).2.2] k

/-- The regular functions are generated by the four coordinate functions. -/
theorem dualGroupFunctions_eq :
    dualGroupFunctions A₁ = Algebra.adjoin ℂ (Set.range coordFn) := by
  obtain ⟨α, β, δ, hα, hβ, hδ, hx⟩ := Gauge.exists_serreA1_coordinates
  have hval : ∀ (s : Fin 2) φ x T, dualGroupCoefficient A₁ s φ x (point T) =
      φ (α x • (if s = 0 then (T.1 : ℂ) • E₀ else (T.1⁻¹ : ℂˣ).val •
          (E₀ - T.2.2 • H₀ - T.2.2 ^ 2 • F₀)) +
        β x • (if s = 0 then (T.1⁻¹ : ℂˣ).val • (F₀ + T.2.1 • H₀ - T.2.1 ^ 2 • E₀)
          else (T.1 : ℂ) • F₀) +
        δ x • (if s = 0 then H₀ - (2 * T.2.1) • E₀ else H₀ + (2 * T.2.2) • F₀)) := by
    intro s φ x T
    obtain ⟨⟨aE, aF, aH⟩, bF, bE, bH⟩ := isPoint_point T
    change φ (dualGroupComponent A₁ (point T) s x) = _
    conv_lhs => rw [hx x]
    fin_cases s <;> simp [dualGroupComponent, aE, aF, aH, bE, bF, bH]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨s, φ, x, rfl⟩
    have hg : ∀ k, coordFn k ∈ Algebra.adjoin ℂ (Set.range coordFn) :=
      fun k => Algebra.subset_adjoin ⟨k, rfl⟩
    have hf : dualGroupCoefficient A₁ s φ x = if s = 0 then
        (α x * φ E₀) • coordFn 0 + coordFn 1 * ((β x * φ F₀) • 1 +
          (β x * φ H₀) • coordFn 2 - (β x * φ E₀) • (coordFn 2 * coordFn 2)) +
          ((δ x * φ H₀) • 1 - (2 * δ x * φ E₀) • coordFn 2)
      else (β x * φ F₀) • coordFn 0 + coordFn 1 * ((α x * φ E₀) • 1 -
          (α x * φ H₀) • coordFn 3 - (α x * φ F₀) • (coordFn 3 * coordFn 3)) +
          ((δ x * φ H₀) • 1 + (2 * δ x * φ F₀) • coordFn 3) := by
      funext p
      obtain ⟨T, rfl⟩ := point_surjective p
      rw [hval]
      fin_cases s <;> simp [coordFn, coords_point] <;> ring
    rw [hf]
    split
    · exact add_mem (add_mem (Subalgebra.smul_mem _ (hg 0) _) (mul_mem (hg 1)
        (sub_mem (add_mem (Subalgebra.smul_mem _ (OneMemClass.one_mem _) _)
          (Subalgebra.smul_mem _ (hg 2) _))
          (Subalgebra.smul_mem _ (mul_mem (hg 2) (hg 2)) _))))
        (sub_mem (Subalgebra.smul_mem _ (OneMemClass.one_mem _) _) (Subalgebra.smul_mem _ (hg 2) _))
    · exact add_mem (add_mem (Subalgebra.smul_mem _ (hg 0) _) (mul_mem (hg 1)
        (sub_mem (sub_mem (Subalgebra.smul_mem _ (OneMemClass.one_mem _) _)
          (Subalgebra.smul_mem _ (hg 3) _))
          (Subalgebra.smul_mem _ (mul_mem (hg 3) (hg 3)) _))))
        (add_mem (Subalgebra.smul_mem _ (OneMemClass.one_mem _) _) (Subalgebra.smul_mem _ (hg 3) _))
  · rintro _ ⟨k, rfl⟩
    have hc : coordFn k = ![dualGroupCoefficient A₁ 0 α E₀, dualGroupCoefficient A₁ 0 β F₀,
        (-1 / 2 : ℂ) • dualGroupCoefficient A₁ 0 α H₀,
        (1 / 2 : ℂ) • dualGroupCoefficient A₁ 1 β H₀] k := by
      funext p
      obtain ⟨T, rfl⟩ := point_surjective p
      fin_cases k <;>
        simp [coordFn, coords_point, hval, hα.1, hα.2.1, hα.2.2, hβ.1, hβ.2.1, hβ.2.2, hδ.1,
          hδ.2.1, hδ.2.2]
      all_goals ring
    rw [hc]
    fin_cases k
    · exact dualGroupCoefficient_mem _ _ _ _
    · exact dualGroupCoefficient_mem _ _ _ _
    · exact Subalgebra.smul_mem _ (dualGroupCoefficient_mem _ _ _ _) _
    · exact Subalgebra.smul_mem _ (dualGroupCoefficient_mem _ _ _ _) _

/-- Moving one parameter: `c` by the factor `exp t`, `a` and `b` by `t`. -/
def move (i : Fin 3) (t : ℂ) (T : ℂˣ × ℂ × ℂ) : ℂˣ × ℂ × ℂ :=
  ![(Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t) * T.1, T.2.1, T.2.2),
    (T.1, T.2.1 + t, T.2.2), (T.1, T.2.1, T.2.2 + t)] i

/-- The derivative along a parameter. -/
def partialFn (i : Fin 3) (f : dualGroup A₁ → ℂ) (p : dualGroup A₁) : ℂ :=
  deriv (fun t => f (point (move i t (coords p)))) 0

/-- Moving by zero does nothing. -/
theorem move_zero (i : Fin 3) (T : ℂˣ × ℂ × ℂ) : move i 0 T = T := by
  fin_cases i <;> simp [move]

/-- The derivatives of the coordinate functions. -/
def partialCoord (i : Fin 3) (k : Fin 4) : dualGroup A₁ → ℂ :=
  ![![coordFn 0, -coordFn 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] i k

/-- The coordinate functions have these derivatives. -/
theorem hasDerivAt_coordFn (i : Fin 3) (k : Fin 4) (p : dualGroup A₁) :
    HasDerivAt (fun t => coordFn k (point (move i t (coords p)))) (partialCoord i k p) 0 := by
  set T := coords p
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp t * (T.1 : ℂ)) ((T.1 : ℂ)) 0 := by
    simpa using (Complex.hasDerivAt_exp 0).mul_const (T.1 : ℂ)
  have hneg : HasDerivAt (fun t : ℂ => (Complex.exp t)⁻¹ * (T.1 : ℂ)⁻¹) (-(T.1 : ℂ)⁻¹) 0 := by
    simpa [Complex.exp_neg] using
      (((hasDerivAt_id (0 : ℂ)).fun_neg.cexp).mul_const (T.1 : ℂ)⁻¹)
  have h0 : ∀ k, coordFn k p = ![(T.1 : ℂ), (T.1 : ℂ)⁻¹, T.2.1, T.2.2] k := fun _ => rfl
  have h1 : ∀ k t, coordFn k (point (move i t T)) =
      ![((move i t T).1 : ℂ), ((move i t T).1 : ℂ)⁻¹, (move i t T).2.1, (move i t T).2.2] k :=
    fun k t => by rw [coordFn, coords_point]
  simp only [h1]
  fin_cases i <;> fin_cases k <;>
    simp [move, partialCoord, h0, hasDerivAt_const, mul_comm] <;>
    first
    | simpa [mul_comm] using hexp
    | simpa [mul_comm] using hneg
    | simpa [add_comm] using (hasDerivAt_id (0 : ℂ)).const_add T.2.1

/-- A regular function is differentiable along each parameter, with regular derivative. -/
theorem partialFn_spec {f : dualGroup A₁ → ℂ} (hf : f ∈ dualGroupFunctions A₁) :
    (∀ i p, HasDerivAt (fun t => f (point (move i t (coords p)))) (partialFn i f p) 0) ∧
      ∀ i, partialFn i f ∈ dualGroupFunctions A₁ := by
  rw [dualGroupFunctions_eq] at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨k, rfl⟩ := hg
    have h : ∀ i, partialFn i (coordFn k) = partialCoord i k :=
      fun i => funext fun p => (hasDerivAt_coordFn i k p).deriv
    refine ⟨fun i p => by rw [h]; exact hasDerivAt_coordFn i k p, fun i => ?_⟩
    rw [h]
    have hg : ∀ k, coordFn k ∈ Algebra.adjoin ℂ (Set.range coordFn) :=
      fun k => Algebra.subset_adjoin ⟨k, rfl⟩
    fin_cases i <;> fin_cases k <;>
      simp [partialCoord, hg, zero_mem, OneMemClass.one_mem]
  | algebraMap r =>
    have h : ∀ i, partialFn i (algebraMap ℂ (dualGroup A₁ → ℂ) r) = 0 :=
      fun i => funext fun p => deriv_const 0 r
    exact ⟨fun i p => by rw [h]; exact hasDerivAt_const 0 r, fun i => by rw [h]; exact zero_mem _⟩
  | add g₁ g₂ _ _ h₁ h₂ =>
    have h : ∀ i, partialFn i (g₁ + g₂) = partialFn i g₁ + partialFn i g₂ :=
      fun i => funext fun p => ((h₁.1 i p).add (h₂.1 i p)).deriv
    exact ⟨fun i p => by rw [h]; exact (h₁.1 i p).add (h₂.1 i p),
      fun i => by rw [h]; exact add_mem (h₁.2 i) (h₂.2 i)⟩
  | mul g₁ g₂ m₁ m₂ h₁ h₂ =>
    have hd : ∀ i p, HasDerivAt (fun t => (g₁ * g₂) (point (move i t (coords p))))
        (partialFn i g₁ p * g₂ p + g₁ p * partialFn i g₂ p) 0 := fun i p => by
      have h := (h₁.1 i p).fun_mul (h₂.1 i p)
      simp only [move_zero, point_coords] at h
      exact h
    have h : ∀ i, partialFn i (g₁ * g₂) = partialFn i g₁ * g₂ + g₁ * partialFn i g₂ :=
      fun i => funext fun p => (hd i p).deriv
    exact ⟨fun i p => by rw [h]; exact hd i p,
      fun i => by rw [h]; exact add_mem (mul_mem (h₁.2 i) m₂) (mul_mem m₁ (h₂.2 i))⟩

/-- The derivative is additive. -/
theorem partialFn_add (i : Fin 3) (f g : dualGroupFunctions A₁) :
    partialFn i (f + g : dualGroupFunctions A₁).1 = partialFn i f + partialFn i g :=
  funext fun p => (((partialFn_spec f.2).1 i p).fun_add ((partialFn_spec g.2).1 i p)).deriv

/-- The derivative commutes with scalars. -/
theorem partialFn_smul (i : Fin 3) (r : ℂ) (f : dualGroupFunctions A₁) :
    partialFn i (r • f : dualGroupFunctions A₁).1 = r • partialFn i f :=
  funext fun p => (((partialFn_spec f.2).1 i p).fun_const_smul r).deriv

/-- The derivative obeys the product rule. -/
theorem partialFn_mul (i : Fin 3) (f g : dualGroupFunctions A₁) :
    partialFn i (f * g : dualGroupFunctions A₁).1 =
      (f : dualGroup A₁ → ℂ) * partialFn i g + (g : dualGroup A₁ → ℂ) * partialFn i f :=
  funext fun p => by
    have h := (((partialFn_spec f.2).1 i p).fun_mul ((partialFn_spec g.2).1 i p)).deriv
    simp only [move_zero, point_coords] at h
    refine h.trans ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    ring

/-- The derivative along a parameter, as a derivation of the regular functions. -/
def partialDer (i : Fin 3) : Derivation ℂ (dualGroupFunctions A₁) (dualGroupFunctions A₁) :=
  Derivation.mk'
    { toFun := fun f => ⟨partialFn i f, (partialFn_spec f.2).2 i⟩
      map_add' := fun f g => Subtype.ext (partialFn_add i f g)
      map_smul' := fun r f => Subtype.ext (partialFn_smul i r f) }
    fun f g => Subtype.ext (partialFn_mul i f g)

/-- The derivation is the derivative. -/
theorem partialDer_apply (i : Fin 3) (f : dualGroupFunctions A₁) :
    (partialDer i f : dualGroup A₁ → ℂ) = partialFn i f :=
  rfl

/-- The coordinate functions as regular functions. -/
def coord (k : Fin 4) : dualGroupFunctions A₁ :=
  ⟨coordFn k, dualGroupFunctions_eq ▸ Algebra.subset_adjoin ⟨k, rfl⟩⟩

/-- The derivations on the coordinates. -/
theorem partialDer_coord (i : Fin 3) (k : Fin 4) :
    (partialDer i (coord k) : dualGroup A₁ → ℂ) = partialCoord i k :=
  funext fun p => (hasDerivAt_coordFn i k p).deriv

/-- Induction over the regular functions from the coordinates. -/
theorem coord_induction {Q : dualGroupFunctions A₁ → Prop} (hc : ∀ k, Q (coord k))
    (hr : ∀ r, Q (algebraMap ℂ _ r)) (hadd : ∀ f g, Q f → Q g → Q (f + g))
    (hmul : ∀ f g, Q f → Q g → Q (f * g)) (f : dualGroupFunctions A₁) : Q f := by
  have hmem : ∀ {g}, g ∈ Algebra.adjoin ℂ (Set.range coordFn) → g ∈ dualGroupFunctions A₁ :=
    fun {g} h => (SetLike.ext_iff.1 dualGroupFunctions_eq g).2 h
  have key : ∀ g, g ∈ Algebra.adjoin ℂ (Set.range coordFn) →
      ∀ h : g ∈ dualGroupFunctions A₁, Q ⟨g, h⟩ := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem g hg => obtain ⟨k, rfl⟩ := hg; exact fun _ => hc k
    | algebraMap r => exact fun _ => hr r
    | add a b ha hb iha ihb => exact fun _ => hadd _ _ (iha (hmem ha)) (ihb (hmem hb))
    | mul a b ha hb iha ihb => exact fun _ => hmul _ _ (iha (hmem ha)) (ihb (hmem hb))
  exact key f.1 ((SetLike.ext_iff.1 dualGroupFunctions_eq f.1).1 f.2) f.2

/-- The derivations commute. -/
theorem partialDer_comm (i j : Fin 3) (f : dualGroupFunctions A₁) :
    partialDer i (partialDer j f) = partialDer j (partialDer i f) := by
  induction f using coord_induction with
  | hr r => simp
  | hadd f g hf hg => simp [hf, hg]
  | hmul f g hf hg => simp [hf, hg]; ring
  | hc k =>
    have hval : ∀ j : Fin 3, partialDer j (coord k) =
        ![![coord 0, -coord 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] j k := fun j => by
      refine Subtype.ext ?_
      rw [partialDer_coord]
      fin_cases j <;> fin_cases k <;> rfl
    have hval0 : ∀ j : Fin 3, partialDer j (coord 0) =
        ![coord 0, 0, 0] j := fun j => by
      refine Subtype.ext ?_
      rw [partialDer_coord]
      fin_cases j <;> rfl
    have hval1 : ∀ j : Fin 3, partialDer j (coord 1) =
        ![-coord 1, 0, 0] j := fun j => by
      refine Subtype.ext ?_
      rw [partialDer_coord]
      fin_cases j <;> rfl
    rw [hval, hval]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hval0, hval1]

/-- The Jacobi identity of a bivector in three commuting derivations. -/
theorem jacobi_aux {A : Type*} [CommRing A] [Algebra ℂ A] {D₀ D₁ D₂ : Derivation ℂ A A}
    {c a b : A} (h10 : ∀ u, D₁ (D₀ u) = D₀ (D₁ u)) (h20 : ∀ u, D₂ (D₀ u) = D₀ (D₂ u))
    (h21 : ∀ u, D₂ (D₁ u) = D₁ (D₂ u)) (c0 : D₀ c = c) (a0 : D₀ a = 0) (b0 : D₀ b = 0)
    (c1 : D₁ c = 0) (a1 : D₁ a = 1) (b1 : D₁ b = 0) (c2 : D₂ c = 0) (a2 : D₂ a = 0)
    (b2 : D₂ b = 1) (f g h : A) :
    let π : A → A → A := fun f g => (c ^ 2 + a * b - 1) * (D₁ f * D₂ g - D₂ f * D₁ g) -
      a * (D₀ f * D₁ g - D₁ f * D₀ g) + b * (D₀ f * D₂ g - D₂ f * D₀ g)
    π f (π g h) = π (π f g) h + π g (π f h) := by
  simp only [pow_two, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    Derivation.map_one_eq_zero, c0, a0, b0, c1, a1, b1, c2, a2, b2, h10, h20, h21]
  ring

/-- The bivector coefficients of the standard bracket of `𝔰𝔩₂`. -/
def bracketFun (f g : dualGroupFunctions A₁) : dualGroupFunctions A₁ :=
  (coord 0 ^ 2 + coord 2 * coord 3 - 1) *
      (partialDer 1 f * partialDer 2 g - partialDer 2 f * partialDer 1 g) -
    coord 2 * (partialDer 0 f * partialDer 1 g - partialDer 1 f * partialDer 0 g) +
    coord 3 * (partialDer 0 f * partialDer 2 g - partialDer 2 f * partialDer 0 g)

/-- A Poisson bracket on the regular functions of `G*` of `𝔰𝔩₂`. -/
def sl2Poisson : PoissonAlgebra ℂ (dualGroupFunctions A₁) where
  bracket := LinearMap.mk₂ ℂ bracketFun
    (fun f f' g => by simp [bracketFun]; ring)
    (fun r f g => by simp [bracketFun, Algebra.smul_def]; ring)
    (fun f g g' => by simp [bracketFun]; ring)
    (fun r f g => by simp [bracketFun, Algebra.smul_def]; ring)
  bracket_self f := by simp [bracketFun, mul_comm]
  leibniz f g h := by simp [bracketFun]; ring
  jacobi f g h := jacobi_aux (partialDer_comm 1 0) (partialDer_comm 2 0) (partialDer_comm 2 1)
    (Subtype.ext (partialDer_coord 0 0)) (Subtype.ext (partialDer_coord 0 2))
    (Subtype.ext (partialDer_coord 0 3)) (Subtype.ext (partialDer_coord 1 0))
    (Subtype.ext (partialDer_coord 1 2)) (Subtype.ext (partialDer_coord 1 3))
    (Subtype.ext (partialDer_coord 2 0)) (Subtype.ext (partialDer_coord 2 2))
    (Subtype.ext (partialDer_coord 2 3)) f g h

set_option maxHeartbeats 4000000 in
-- four large polynomial identities
/-- The bracket `sl2Poisson` takes on the coefficients the values of the formula for
`r = F ⊗ E + (1/4) H ⊗ H`. -/
theorem sl2Poisson_value (s : Fin 2) (φ : Module.Dual ℂ g₁) (x : g₁) (s' : Fin 2)
    (ψ : Module.Dual ℂ g₁) (y : g₁) :
    (sl2Poisson.bracket ⟨_, dualGroupCoefficient_mem A₁ s φ x⟩
        ⟨_, dualGroupCoefficient_mem A₁ s' ψ y⟩ : dualGroup A₁ → ℂ) =
      standardBracketValue A₁ (F₀ ⊗ₜ[ℂ] E₀ + (4 : ℂ)⁻¹ • (H₀ ⊗ₜ[ℂ] H₀)) s φ x s' ψ y := by
  obtain ⟨α, β, δ, hα, hβ, hδ, hx⟩ := Gauge.exists_serreA1_coordinates
  obtain ⟨h1, h2, h3⟩ := Gauge.serreA1_relations
  have h4 : ⁅E₀, H₀⁆ = (-2 : ℂ) • E₀ := by rw [← lie_skew, h1, neg_smul]
  have h5 : ⁅F₀, H₀⁆ = (2 : ℂ) • F₀ := by rw [← lie_skew, h2, neg_smul, neg_neg]
  have h6 : ⁅F₀, E₀⁆ = -H₀ := by rw [← lie_skew, h3]
  funext p
  obtain ⟨T, rfl⟩ := point_surjective p
  obtain ⟨⟨aE, aF, aH⟩, bF, bE, bH⟩ := isPoint_point T
  have hmove : ∀ (i : Fin 3) (s : Fin 2) φ x,
      partialFn i (dualGroupCoefficient A₁ s φ x) (point T) = φ
        (if s = 0 then ![α x • (T.1 : ℂ) • E₀ -
            β x • (T.1⁻¹ : ℂˣ).val • (F₀ + T.2.1 • H₀ - T.2.1 ^ 2 • E₀),
          β x • (T.1⁻¹ : ℂˣ).val • (H₀ - (2 * T.2.1) • E₀) - δ x • (2 : ℂ) • E₀, 0] i
        else ![β x • (T.1 : ℂ) • F₀ -
            α x • (T.1⁻¹ : ℂˣ).val • (E₀ - T.2.2 • H₀ - T.2.2 ^ 2 • F₀), 0,
          α x • (T.1⁻¹ : ℂˣ).val • (-H₀ - (2 * T.2.2) • F₀) + δ x • (2 : ℂ) • F₀] i) := by
    intro i s φ x
    have hf : dualGroupCoefficient A₁ s φ x = if s = 0 then
        (α x * φ E₀) • coordFn 0 + coordFn 1 * ((β x * φ F₀) • 1 +
          (β x * φ H₀) • coordFn 2 - (β x * φ E₀) • (coordFn 2 * coordFn 2)) +
          ((δ x * φ H₀) • 1 - (2 * δ x * φ E₀) • coordFn 2)
      else (β x * φ F₀) • coordFn 0 + coordFn 1 * ((α x * φ E₀) • 1 -
          (α x * φ H₀) • coordFn 3 - (α x * φ F₀) • (coordFn 3 * coordFn 3)) +
          ((δ x * φ H₀) • 1 + (2 * δ x * φ F₀) • coordFn 3) := by
      funext p
      obtain ⟨T, rfl⟩ := point_surjective p
      obtain ⟨⟨aE, aF, aH⟩, bF, bE, bH⟩ := isPoint_point T
      change φ (dualGroupComponent A₁ (point T) s x) = _
      conv_lhs => rw [hx x]
      fin_cases s <;>
        simp [dualGroupComponent, aE, aF, aH, bE, bF, bH, coordFn, coords_point] <;> ring
    have hw : dualGroupCoefficient A₁ s φ x = (if s = 0 then
        (α x * φ E₀) • coord 0 + coord 1 * ((β x * φ F₀) • 1 +
          (β x * φ H₀) • coord 2 - (β x * φ E₀) • (coord 2 * coord 2)) +
          ((δ x * φ H₀) • 1 - (2 * δ x * φ E₀) • coord 2)
      else (β x * φ F₀) • coord 0 + coord 1 * ((α x * φ E₀) • 1 -
          (α x * φ H₀) • coord 3 - (α x * φ F₀) • (coord 3 * coord 3)) +
          ((δ x * φ H₀) • 1 + (2 * δ x * φ F₀) • coord 3) : dualGroupFunctions A₁) := by
      rw [hf]; split <;> rfl
    have hcoord : ∀ k, (coord k : dualGroup A₁ → ℂ) = coordFn k := fun _ => rfl
    rw [hw, show ∀ f : dualGroupFunctions A₁, partialFn i f = (partialDer i f : dualGroup A₁ → ℂ)
      from fun _ => rfl]
    fin_cases s <;> fin_cases i <;>
      simp [partialDer_coord, partialCoord, coordFn, coords_point, hcoord] <;> ring
  change ((bracketFun _ _ : dualGroupFunctions A₁) : dualGroup A₁ → ℂ) (point T) = _
  simp only [bracketFun, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul,
    Subalgebra.coe_pow, Subalgebra.coe_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply, Pi.one_apply, partialDer_apply, hmove]
  have hg : ∀ z : g₁,
      (point T).1.1 z = α z • ((T.1 : ℂ) • E₀) +
          β z • ((T.1⁻¹ : ℂˣ).val • (F₀ + T.2.1 • H₀ - T.2.1 ^ 2 • E₀)) +
          δ z • (H₀ - (2 * T.2.1) • E₀) ∧
        (point T).1.2 z = α z • ((T.1⁻¹ : ℂˣ).val • (E₀ - T.2.2 • H₀ - T.2.2 ^ 2 • F₀)) +
          β z • ((T.1 : ℂ) • F₀) + δ z • (H₀ + (2 * T.2.2) • F₀) := fun z => by
    constructor <;> conv_lhs => rw [hx z]
    · simp only [map_add, map_smul, aE, aF, aH]
    · simp only [map_add, map_smul, bE, bF, bH]
  have hE : ∀ z, ⁅E₀, z⁆ = β z • H₀ - (2 * δ z) • E₀ := fun z => by
    conv_lhs => rw [hx z]
    simp only [lie_add, lie_smul, lie_self, h3, h4]
    module
  have hF : ∀ z, ⁅F₀, z⁆ = (2 * δ z) • F₀ - α z • H₀ := fun z => by
    conv_lhs => rw [hx z]
    simp only [lie_add, lie_smul, lie_self, h5, h6]
    module
  have hH : ∀ z, ⁅H₀, z⁆ = (2 * α z) • E₀ - (2 * β z) • F₀ := fun z => by
    conv_lhs => rw [hx z]
    simp only [lie_add, lie_smul, lie_self, h1, h2]
    module
  unfold standardBracketValue
  simp only [map_add, map_smul, TensorProduct.comm_tmul, invariantFieldPairing]
  have hc : (T.1 : ℂ) ≠ 0 := T.1.ne_zero
  fin_cases s <;> fin_cases s' <;>
    simp [dualGroupComponent, coord, coordFn, coords_point, hg, hE, hF, hH, hα.1, hα.2.1,
      hα.2.2, hβ.1, hβ.2.1, hβ.2.2, hδ.1, hδ.2.1, hδ.2.2] <;>
    field_simp <;> ring

/-- The invariant element `E ⊗ F + F ⊗ E + ½ H ⊗ H` of `𝔰𝔩₂`. -/
abbrev sl2Casimir : g₁ ⊗[ℂ] g₁ := E₀ ⊗ₜ F₀ + F₀ ⊗ₜ E₀ + (2 : ℂ)⁻¹ • (H₀ ⊗ₜ H₀)

/-- Example. The bracket `sl2Poisson` is the standard structure of `E ⊗ F + F ⊗ E + ½ H ⊗ H`. -/
theorem sl2Poisson_standard :
    IsStandardDualPoisson sl2Datum isFiniteType_sl2Datum sl2Casimir sl2Poisson := by
  have h := (standard_iff_rMatrix (hC := isFiniteType_sl2Datum) (P := sl2Poisson)
    (r := F₀ ⊗ₜ[ℂ] E₀ + (4 : ℂ)⁻¹ • (H₀ ⊗ₜ[ℂ] H₀)) (by simpa using sl2_rMatrix.1)).2
    sl2Poisson_value
  have e : F₀ ⊗ₜ[ℂ] E₀ + (4 : ℂ)⁻¹ • (H₀ ⊗ₜ[ℂ] H₀) +
      TensorProduct.comm ℂ _ _ (F₀ ⊗ₜ[ℂ] E₀ + (4 : ℂ)⁻¹ • (H₀ ⊗ₜ[ℂ] H₀)) = sl2Casimir := by
    rw [map_add, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
    module
  exact e ▸ h

/-- Example. For `𝔰𝔩₂` the standard structures are the nonzero multiples of `sl2Poisson`, one for
each nondegenerate invariant element. -/
theorem sl2_standard_iff (c : g₁ ⊗[ℂ] g₁) (P : PoissonAlgebra ℂ (dualGroupFunctions A₁)) :
    IsStandardDualPoisson sl2Datum isFiniteType_sl2Datum c P ↔
      ∃ t : ℂ, t ≠ 0 ∧ c = t • sl2Casimir ∧ P.bracket = t • sl2Poisson.bracket := by
  have hI : sl2Datum.IsIndecomposable :=
    ⟨⟨0⟩, fun _ ⟨i, hi⟩ _ => Finset.eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi⟩
  constructor
  · exact fun h => simple_standard_scale (C := sl2Datum) hI sl2Poisson_standard h
  · rintro ⟨t, ht, hc, h⟩
    rw [hc]
    exact standard_scale (C := sl2Datum) sl2Poisson_standard ht h

/-- Example. For `𝔰𝔩₂` and `c = E ⊗ F + F ⊗ E + ½ H ⊗ H` there is one standard structure.  In terms
of the coefficients `k` of `E` in `g E`, `u` of `E` in `g H` and `v` of `F` in `h H` at the points
`(g, h)` it has `{u, v} = u v - 4 k² + 4`, `{k, u} = -k u` and `{k, v} = k v`. -/
theorem sl2_standard_values {α β : Module.Dual ℂ g₁} (hα : α E₀ = 1 ∧ α F₀ = 0 ∧ α H₀ = 0)
    (hβ : β E₀ = 0 ∧ β F₀ = 1 ∧ β H₀ = 0) :
    ∃ P : PoissonAlgebra ℂ (dualGroupFunctions A₁),
      (∀ Q, IsStandardDualPoisson sl2Datum isFiniteType_sl2Datum
        (E₀ ⊗ₜ F₀ + F₀ ⊗ₜ E₀ + (2 : ℂ)⁻¹ • (H₀ ⊗ₜ H₀)) Q ↔ Q.bracket = P.bracket) ∧
      ∀ k u v : dualGroupFunctions A₁, (∀ p, (k : dualGroup A₁ → ℂ) p = α (p.1.1 E₀)) →
        (∀ p, (u : dualGroup A₁ → ℂ) p = α (p.1.1 H₀)) →
        (∀ p, (v : dualGroup A₁ → ℂ) p = β (p.1.2 H₀)) →
          P.bracket u v = u * v - 4 * k ^ 2 + 4 ∧ P.bracket k u = -(k * u) ∧
            P.bracket k v = k * v := by
  refine ⟨sl2Poisson, fun Q => ⟨fun h => standard_unique h sl2Poisson_standard, fun h =>
    (sl2_standard_iff _ Q).2 ⟨1, one_ne_zero, (one_smul ℂ _).symm, h.trans (one_smul ℂ _).symm⟩⟩,
    fun k u v hk hu hv => ?_⟩
  have hp : ∀ p, (k : dualGroup A₁ → ℂ) p = coordFn 0 p ∧
      (u : dualGroup A₁ → ℂ) p = -2 * coordFn 2 p ∧ (v : dualGroup A₁ → ℂ) p = 2 * coordFn 3 p :=
    fun p => by
      obtain ⟨T, rfl⟩ := point_surjective p
      obtain ⟨⟨aE, -, aH⟩, -, -, bH⟩ := isPoint_point T
      rw [hk, hu, hv, aE, aH, bH]
      simp [hα.1, hα.2.2, hβ.2.1, hβ.2.2, coordFn, coords_point]
  obtain rfl : k = coord 0 := Subtype.ext (funext fun p => (hp p).1)
  obtain rfl : u = (-2 : ℂ) • coord 2 := Subtype.ext (funext fun p => (hp p).2.1)
  obtain rfl : v = (2 : ℂ) • coord 3 := Subtype.ext (funext fun p => (hp p).2.2)
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine Subtype.ext (funext fun p => ?_)
    change ((bracketFun _ _ : dualGroupFunctions A₁) : dualGroup A₁ → ℂ) p = _
    have hc : ∀ k, (coord k : dualGroup A₁ → ℂ) p = coordFn k p := fun _ => rfl
    have h4 : ((4 : dualGroupFunctions A₁) : dualGroup A₁ → ℂ) p = 4 := rfl
    simp [bracketFun, partialDer_coord, partialCoord, hc, h4]
    try ring

/-- For `𝔰𝔩₂` the zero bracket is not standard, for any `c`. -/
theorem sl2_zero_not_standard (c : g₁ ⊗[ℂ] g₁) (P : PoissonAlgebra ℂ (dualGroupFunctions A₁))
    (h0 : P.bracket = 0) : ¬ IsStandardDualPoisson sl2Datum isFiniteType_sl2Datum c P := by
  rintro ⟨hc, -, δ, hδ, h⟩
  obtain ⟨δ₀, hs, e⟩ := existsUnique_differential isFiniteType_sl2Datum hc
  obtain rfl := (e δ).1 hδ
  obtain ⟨f, hf⟩ := hs E₀
  obtain ⟨g, hg⟩ := hs F₀
  obtain ⟨-, -, d, -, -, hd, -⟩ := Gauge.exists_serreA1_coordinates
  have e := congrArg d (h f g)
  rw [h0, hf, hg, Gauge.serreA1_relations.2.2, hd.2.2] at e
  simp at e

/-- The skew part of a standard r-matrix lies in `𝔫₊ ∧ 𝔫₋`: it has no part in `𝔥 ∧ 𝔥`. -/
theorem standard_skew_part {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)
    {r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A} (hr : IsStandardRMatrix A r) :
    r - TensorProduct.comm ℂ _ _ r ∈ Submodule.span ℂ
      {z | ∃ x ∈ posNilradical A, ∃ y ∈ negNilradical A, z = x ⊗ₜ y - y ⊗ₜ x} := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hr.2
  clear hr
  have ha' : a - TensorProduct.comm ℂ _ _ a ∈ Submodule.span ℂ
      {z | ∃ x ∈ posNilradical A, ∃ y ∈ negNilradical A, z = x ⊗ₜ y - y ⊗ₜ x} := by
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      exact Submodule.subset_span ⟨x, hx, y, hy, by simp⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, add_sub_add_comm]; exact add_mem hu hv
    | smul c u _ hu => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ c hu
  have hb' : TensorProduct.comm ℂ _ _ b = b := by
    induction hb using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, _, y, _, rfl⟩ := hz
      simp [add_comm]
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv]
    | smul c u _ hu => rw [map_smul, hu]
  rw [map_add, hb', add_sub_add_right_eq_sub]
  exact ha'

/-- `E ⊗ F` without its Cartan part is not a standard r-matrix of `𝔰𝔩₂`. -/
theorem sl2_nilpotent_part_not_standard :
    ¬ IsStandardRMatrix (CartanMatrix.A 1)
      (serreE (CartanMatrix.A 1) 0 ⊗ₜ[ℂ] serreF (CartanMatrix.A 1) 0) := by
  intro h
  obtain ⟨a, b, d, ha, hb, hd, -⟩ := Gauge.exists_serreA1_coordinates
  obtain ⟨h1, h2, h3⟩ := Gauge.serreA1_relations
  have e := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ a d))
    (h.1.2.1 (serreE (CartanMatrix.A 1) 0))
  simp [h3, ha.1, ha.2.2, hd.1, hd.2.2] at e

/-- The product of the points with parameters `(c, a, b)` and `(d, a', b')` is the point with
parameters `(c d, a + c a', b + c b')`. -/
theorem sl2_group_law (T S : ℂˣ × ℂ × ℂ) :
    ((point T).1 * (point S).1 : Module.End ℂ g₁ × Module.End ℂ g₁) =
      (point (T.1 * S.1, T.2.1 + T.1 * S.2.1, T.2.2 + T.1 * S.2.2)).1 := by
  obtain ⟨⟨aE, aF, aH⟩, bF, bE, bH⟩ := isPoint_point T
  obtain ⟨⟨aE', aF', aH'⟩, bF', bE', bH'⟩ := isPoint_point S
  obtain ⟨⟨cE, cF, cH⟩, dF, dE, dH⟩ :=
    isPoint_point (T.1 * S.1, T.2.1 + T.1 * S.2.1, T.2.2 + T.1 * S.2.2)
  obtain ⟨α, β, δ, -, -, -, hx⟩ := Gauge.exists_serreA1_coordinates
  have hc : (T.1 : ℂ) ≠ 0 := T.1.ne_zero
  have hd : (S.1 : ℂ) ≠ 0 := S.1.ne_zero
  refine Prod.ext ?_ ?_ <;> refine LinearMap.ext fun x => ?_ <;> rw [hx x] <;>
    simp only [Prod.fst_mul, Prod.snd_mul, Module.End.mul_apply, map_add, map_sub, map_smul,
      aE, aF, aH, bE, bF, bH, aE', aF', aH', bE', bF', bH', cE, cF, cH, dE, dF, dH, smul_add,
      smul_sub, smul_smul, Units.val_inv_eq_inv_val, Units.val_mul] <;>
    match_scalars <;> field_simp <;> ring

/-- For `𝔰𝔩₂` the set `G*` is closed under products and inverses. -/
theorem sl2_dualGroup_group {p q : Module.End ℂ g₁ × Module.End ℂ g₁}
    (hp : p ∈ dualGroup A₁) (hq : q ∈ dualGroup A₁) :
    p * q ∈ dualGroup A₁ ∧ ∃ p' ∈ dualGroup A₁, p * p' = 1 ∧ p' * p = 1 := by
  obtain ⟨T, hT⟩ := point_surjective ⟨p, hp⟩
  obtain ⟨S, hS⟩ := point_surjective ⟨q, hq⟩
  obtain rfl : (point T).1 = p := congrArg Subtype.val hT
  obtain rfl : (point S).1 = q := congrArg Subtype.val hS
  refine ⟨?_, CartanMatrix.exists_inverse_mem_dualGroup_A1 (point T).2⟩
  rw [sl2_group_law]
  exact Subtype.coe_prop _

/-- The standard r-matrix of `𝔰𝔩₂` solves the classical Yang–Baxter equation. -/
theorem sl2_rMatrix_classicalYangBaxter :
    let r := E₀ ⊗ₜ[ℂ] F₀ + (4 : ℂ)⁻¹ • (H₀ ⊗ₜ[ℂ] H₀)
    IsStandardRMatrix A₁ r ∧ LieAlgebra.IsClassicalYangBaxter ℂ r :=
  ⟨sl2_rMatrix.1, CartanMatrix.isClassicalYangBaxter_standard_A1⟩

/-- A standard r-matrix of a Cartan datum of finite type solves the classical Yang–Baxter
equation. -/
theorem standard_classicalYangBaxter {I : Type*} [Fintype I] [DecidableEq I]
    {C : QuantumGroup.CartanDatum I} (hC : C.IsFiniteType)
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan r) : LieAlgebra.IsClassicalYangBaxter ℂ r :=
  hr.isClassicalYangBaxter hC

/-- The embedding `𝔤* → 𝔤 × 𝔤` that a standard r-matrix gives has values in the Lie algebra of
`G*`. -/
theorem standard_dual_algebra {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)
    {r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A} (hr : IsStandardRMatrix A r)
    (ξ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) :
    (TensorProduct.rid ℂ _ (ξ.lTensor _ r), -TensorProduct.lid ℂ _ (ξ.rTensor _ r)) ∈
      dualLieAlgebra A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hr.2
  clear hr
  have ha' : TensorProduct.rid ℂ _ (ξ.lTensor _ a) ∈ posNilradical A ∧
      -TensorProduct.lid ℂ _ (ξ.rTensor _ a) ∈ negNilradical A := by
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      constructor
      · simpa using (posNilradical A).smul_mem (ξ y) hx
      · simpa using (negNilradical A).smul_mem (ξ x) hy
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [map_add, neg_add]
      exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
    | smul c u _ hu =>
      simp only [map_smul, ← smul_neg]
      exact ⟨(posNilradical A).smul_mem c hu.1, (negNilradical A).smul_mem c hu.2⟩
  have hb' : TensorProduct.rid ℂ _ (ξ.lTensor _ b) ∈ cartanSpan A ∧
      TensorProduct.lid ℂ _ (ξ.rTensor _ b) = TensorProduct.rid ℂ _ (ξ.lTensor _ b) := by
    induction hb using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      constructor
      · simpa using add_mem ((cartanSpan A).smul_mem (ξ y) hx) ((cartanSpan A).smul_mem (ξ x) hy)
      · simp [add_comm]
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [map_add]
      exact ⟨add_mem hu.1 hv.1, by rw [hu.2, hv.2]⟩
    | smul c u _ hu =>
      simp only [map_smul]
      exact ⟨(cartanSpan A).smul_mem c hu.1, by rw [hu.2]⟩
  refine ⟨_, ha'.1, _, ha'.2, _, hb'.1, Prod.ext (by simp only [map_add]) ?_⟩
  dsimp only
  rw [map_add, map_add, hb'.2, neg_add, ← sub_eq_add_neg]

/-! ### `GL_N`, `SL_N` and the type `A_n` -/

section General

open FurtherTheory FurtherTheory.DualPoissonTypeA
open scoped Kronecker

variable {N : ℕ}

/-- The group `{(b₊, b₋) ∈ B₊ × B₋ | p₊ b₊ p₋ b₋ = 1}` for `G = GL_N`, `B₊` the upper and `B₋` the
lower triangular matrices, `p_±` their diagonals. -/
def glDualGroup (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
  {p | (∀ i j, j < i → p.1 i j = 0) ∧ (∀ i j, i < j → p.2 i j = 0) ∧
    ∀ i, p.1 i i * p.2 i i = 1}

/-- The same group for `G = SL_N`. -/
def slDualGroup (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
  {p | p ∈ glDualGroup N ∧ p.1.det = 1}

/-- Membership, in the terms of the lemmas. -/
theorem mem_glDualGroup {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ} :
    p ∈ glDualGroup N ↔ IsDualPair p := by
  refine ⟨fun h => ⟨fun i j hij => h.1 i j (by simpa using hij), fun i j hij => ?_, h.2.2⟩,
    fun h => ⟨fun i j hij => h.1 i j (by simpa using hij), fun i j hij => ?_, h.2.2⟩⟩
  · exact h.2.1 j i (by simpa using hij)
  · exact h.2.1 j i (by simpa using hij)

/-- The dual group of `GL_N` is a group. -/
theorem glDualGroup_group :
    (1 : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) ∈ glDualGroup N ∧
      (∀ p ∈ glDualGroup N, ∀ q ∈ glDualGroup N, p * q ∈ glDualGroup N) ∧
      ∀ p ∈ glDualGroup N, (p.1⁻¹, p.2⁻¹) ∈ glDualGroup N := by
  refine ⟨⟨fun i j h => ?_, fun i j h => ?_, by simp⟩, fun p hp q hq => ?_, fun p hp => ?_⟩
  · exact Matrix.one_apply_ne h.ne'
  · exact Matrix.one_apply_ne h.ne
  · exact mem_glDualGroup.2 ((mem_glDualGroup.1 hp).mul (mem_glDualGroup.1 hq))
  · exact mem_glDualGroup.2 (mem_glDualGroup.1 hp).inv

/-- The Lie algebra of type `A_n` is `𝔰𝔩_{n+1}`: `E i`, `F i` are the units next to the diagonal
and `𝔫_±` the strictly triangular matrices. -/
theorem typeA_matrices (n : ℕ) :
    Function.Injective (toMatrix n) ∧
    (∀ M, M ∈ Set.range (toMatrix n) ↔ Matrix.trace M = 0) ∧
    (∀ x y, toMatrix n ⁅x, y⁆ = toMatrix n x * toMatrix n y - toMatrix n y * toMatrix n x) ∧
    (∀ i : Fin n,
      toMatrix n (serreE (CartanMatrix.A n) i) = Matrix.single i.castSucc i.succ 1 ∧
      toMatrix n (serreF (CartanMatrix.A n) i) = Matrix.single i.succ i.castSucc 1) ∧
    (∀ x, x ∈ posNilradical (CartanMatrix.A n) ↔ ∀ i j, j ≤ i → toMatrix n x i j = 0) ∧
    ∀ x, x ∈ negNilradical (CartanMatrix.A n) ↔ ∀ i j, i ≤ j → toMatrix n x i j = 0 := by
  refine ⟨toMatrix_injective n, fun M => ⟨?_, fun h => ?_⟩, toMatrix_lie n, fun i => ⟨?_, ?_⟩,
    fun x => ?_, fun x => ?_⟩
  · rintro ⟨x, rfl⟩; exact trace_toMatrix n x
  · exact exists_toMatrix_eq n h
  · rw [(toMatrix_gen n i).2.1]; ext a b; simp [unit, Matrix.single_apply, Fin.ext_iff, eq_comm]
  · rw [(toMatrix_gen n i).2.2]; ext a b; simp [unit, Matrix.single_apply, Fin.ext_iff, eq_comm]
  · rw [mem_posNilradical_iff]
    exact ⟨fun h i j hij => h i j (by rw [Fin.le_def] at hij; omega),
      fun h i j hij => h i j (by rw [Fin.le_def]; omega)⟩
  · rw [mem_negNilradical_iff]
    exact ⟨fun h i j hij => h j i (by rw [Fin.le_def] at hij; omega),
      fun h i j hij => h j i (by rw [Fin.le_def]; omega)⟩

/-- Conjugation by a matrix of `GL_{n+1}`, on the Lie algebra of type `A_n`. -/
theorem typeA_adjoint (n : ℕ) {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hg : IsUnit g.det)
    (x : Sl n) : toMatrix n (adMap n g x) = g * toMatrix n x * g⁻¹ :=
  toMatrix_adMap hg x

/-- Example. The dual group of type `A_n` is the image of the dual group of `GL_{n+1}` under the
adjoint action on both factors, and two pairs have one image when they differ by `(z, z⁻¹)`. -/
theorem glDualGroup_adjoint (n : ℕ) :
    adPair '' glDualGroup (n + 1) = dualGroup (CartanMatrix.A n) ∧
      ∀ p ∈ glDualGroup (n + 1), ∀ q ∈ glDualGroup (n + 1),
        adPair p = adPair q ↔ ∃ z : ℂ, z ≠ 0 ∧ q = (z • p.1, z⁻¹ • p.2) := by
  refine ⟨Set.ext fun q => ?_, fun p hp q hq =>
    adPair_eq_iff (mem_glDualGroup.1 hp) (mem_glDualGroup.1 hq)⟩
  rw [mem_dualGroup_iff]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, mem_glDualGroup.1 hp, h.symm⟩,
    fun ⟨p, hp, h⟩ => ⟨p, mem_glDualGroup.2 hp, h.symm⟩⟩

/-- Example. The dual group of `SL_{n+1}` maps onto that of type `A_n` with the fibres of the
scalars `z` with `z ^ (n + 1) = 1`. -/
theorem slDualGroup_adjoint (n : ℕ) :
    adPair '' slDualGroup (n + 1) = dualGroup (CartanMatrix.A n) ∧
      ∀ p ∈ slDualGroup (n + 1), ∀ q ∈ slDualGroup (n + 1),
        adPair p = adPair q ↔ ∃ z : ℂ, z ^ (n + 1) = 1 ∧ q = (z • p.1, z⁻¹ • p.2) := by
  obtain ⟨himg, hfib⟩ := glDualGroup_adjoint n
  refine ⟨Set.ext fun x => ⟨?_, fun hx => ?_⟩, fun p hp q hq => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact himg ▸ Set.mem_image_of_mem _ hp.1
  · rw [← himg] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hd : p.1.det ≠ 0 := ((mem_glDualGroup.1 hp).isUnit_det.1).ne_zero
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq p.1.det⁻¹ (Nat.add_one_pos n)
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz; exact hd hz.symm
    have hmem : (z • p.1, z⁻¹ • p.2) ∈ glDualGroup (n + 1) :=
      ⟨fun i j h => by simp [hp.1 i j h], fun i j h => by simp [hp.2.1 i j h],
        fun i => by simp; field_simp; linear_combination hp.2.2 i⟩
    refine ⟨(z • p.1, z⁻¹ • p.2), ⟨hmem, ?_⟩, ((hfib p hp _ hmem).2 ⟨z, hz0, rfl⟩).symm⟩
    simp [hz, hd]
  · rw [hfib p hp.1 q hq.1]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, ?_, rfl⟩
      have h := hq.2
      simpa [Matrix.det_smul, hp.2] using h
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, fun h => by simp [h] at hz, rfl⟩

/-- Example. For `SL₂` the map is two to one: its kernel is the centre `{1, -1}`. -/
theorem sl2DualGroup_double_cover :
    adPair '' slDualGroup 2 = dualGroup A₁ ∧
      (∀ p ∈ slDualGroup 2, -p ∈ slDualGroup 2 ∧ -p ≠ p ∧ adPair (n := 1) (-p) = adPair p ∧
        ∀ q ∈ slDualGroup 2, adPair (n := 1) p = adPair q → q = p ∨ q = -p) := by
  obtain ⟨himg, hfib⟩ := slDualGroup_adjoint 1
  refine ⟨himg, fun p hp => ?_⟩
  have hneg : -p ∈ slDualGroup 2 := by
    refine ⟨⟨fun i j h => by simp [hp.1.1 i j h], fun i j h => by simp [hp.1.2.1 i j h],
      fun i => by simp [hp.1.2.2 i]⟩, ?_⟩
    rw [Prod.fst_neg, Matrix.det_neg, hp.2]
    simp
  refine ⟨hneg, fun h => ?_, ((hfib p hp _ hneg).2 ⟨-1, by norm_num, ?_⟩).symm, fun q hq h => ?_⟩
  · have h0 := congrArg (fun q => q.1 0 0) h
    have := left_ne_zero_of_mul_eq_one (hp.1.2.2 0)
    simp only [Prod.fst_neg, Matrix.neg_apply] at h0
    exact this (by linear_combination -(1 / 2 : ℂ) * h0)
  · rw [inv_neg, inv_one]; ext <;> simp
  · obtain ⟨z, hz, rfl⟩ := (hfib p hp q hq).1 h
    obtain rfl | rfl : z = 1 ∨ z = -1 := sq_eq_one_iff.1 hz
    · left; simp
    · right; rw [inv_neg, inv_one]; ext <;> simp

/-- The dual group of type `A_n` is a group, for every rank. -/
theorem typeA_dualGroup_group (n : ℕ) {p q : Module.End ℂ (Sl n) × Module.End ℂ (Sl n)}
    (hp : p ∈ dualGroup (CartanMatrix.A n)) (hq : q ∈ dualGroup (CartanMatrix.A n)) :
    p * q ∈ dualGroup (CartanMatrix.A n) ∧
      ∃ p' ∈ dualGroup (CartanMatrix.A n), p * p' = 1 ∧ p' * p = 1 :=
  ⟨mul_mem_dualGroup hp hq, exists_inverse_mem_dualGroup hp⟩

/-! ### The big cell and the dressing orbit -/

/-- The image of `(b₊, b₋) ↦ b₊ b₋⁻¹` in `GL_N`. -/
def glImage (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  (fun p => p.1 * p.2⁻¹) '' glDualGroup N

/-- Example. For `GL_N` the image is `B₊ B₋`, it contains the centre, and two pairs have one
image when they differ by signs on the diagonal, so finitely many have one image. -/
theorem glImage_bigCell (N : ℕ) :
    glImage N = {m | ∃ b c : Matrix (Fin N) (Fin N) ℂ, (∀ i j, j < i → b i j = 0) ∧
      (∀ i j, i < j → c i j = 0) ∧ IsUnit b.det ∧ IsUnit c.det ∧ m = b * c} ∧
    (∀ z : ℂ, z ≠ 0 → z • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ glImage N) ∧
    ∀ p ∈ glDualGroup N, ∀ q ∈ glDualGroup N, p.1 * p.2⁻¹ = q.1 * q.2⁻¹ ↔
      ∃ e : Fin N → ℂ, (∀ a, e a = 1 ∨ e a = -1) ∧
        q = (p.1 * Matrix.diagonal e, p.2 * Matrix.diagonal e) := by
  have h : glImage N = {m | ∃ b c : Matrix (Fin N) (Fin N) ℂ, (∀ i j, j < i → b i j = 0) ∧
      (∀ i j, i < j → c i j = 0) ∧ IsUnit b.det ∧ IsUnit c.det ∧ m = b * c} := by
    ext m
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hi := (mem_glDualGroup.1 hp).inv
      exact ⟨p.1, p.2⁻¹, hp.1, (mem_glDualGroup.2 hi).2.1, (mem_glDualGroup.1 hp).isUnit_det.1,
        hi.isUnit_det.2, rfl⟩
    · rintro ⟨b, c, hb, hc, hbu, hcu, rfl⟩
      obtain ⟨p, hp, h⟩ := (isDualPair_image_eq (N := N)).ge
        (⟨b, c, fun i j hij => hb i j (by simpa using hij),
          fun i j hij => hc j i (by simpa using hij), hbu, hcu, rfl⟩ :
            b * c ∈ {m | ∃ b c, IsUpperBy 0 b ∧ IsUpperBy 0 c.transpose ∧ IsUnit b.det ∧
              IsUnit c.det ∧ m = b * c})
      exact ⟨p, mem_glDualGroup.2 hp, h⟩
  refine ⟨h, fun z hz => ?_, fun p hp q hq =>
    isDualPair_fibre (mem_glDualGroup.1 hp) (mem_glDualGroup.1 hq)⟩
  rw [h]
  refine ⟨z • 1, 1, fun i j hij => by simp [Matrix.one_apply_ne hij.ne'],
    fun i j hij => Matrix.one_apply_ne hij.ne, ?_, by simp, by simp⟩
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact (IsUnit.mk0 z hz).pow _

/-- The dressing action `g ↦ b₊ g b₋⁻¹` is an action, the image is the orbit of `1`, and it is
stable. -/
theorem glImage_orbit (N : ℕ) :
    (∀ p ∈ glDualGroup N, ∀ q ∈ glDualGroup N, ∀ g : Matrix (Fin N) (Fin N) ℂ,
      (p * q).1 * g * (p * q).2⁻¹ = p.1 * (q.1 * g * q.2⁻¹) * p.2⁻¹) ∧
    glImage N = (fun p => p.1 * 1 * p.2⁻¹) '' glDualGroup N ∧
    ∀ p ∈ glDualGroup N, ∀ m ∈ glImage N, p.1 * m * p.2⁻¹ ∈ glImage N := by
  refine ⟨fun p _ q _ g => ?_, by simp [glImage], fun p hp m hm => ?_⟩
  · simp only [Prod.fst_mul, Prod.snd_mul, Matrix.mul_inv_rev, mul_assoc]
  · obtain ⟨q, hq, rfl⟩ := hm
    refine ⟨p * q, glDualGroup_group.2.1 p hp q hq, ?_⟩
    simp only [Prod.fst_mul, Prod.snd_mul, Matrix.mul_inv_rev, mul_assoc]

/-- Example. In `GL₂` the image is the open set of invertible matrices with nonzero lower right
entry, a proper subset. -/
theorem gl2Image_eq :
    glImage 2 = {m | IsUnit m.det ∧ m 1 1 ≠ 0} ∧
      IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det ∧
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∉ glImage 2 := by
  have h : glImage 2 = {m | IsUnit m.det ∧ m 1 1 ≠ 0} := by
    ext m
    constructor
    · intro hm
      obtain ⟨p, hp, rfl⟩ := hm
      have hp' := mem_glDualGroup.1 hp
      exact ⟨by rw [Matrix.det_mul]; exact hp'.isUnit_det.1.mul hp'.inv.isUnit_det.2,
        hp'.image_last_ne_zero (a := 1) rfl⟩
    · rintro ⟨hu, h11⟩
      rw [(glImage_bigCell 2).1]
      refine ⟨!![m.det / m 1 1, m 0 1; 0, m 1 1], !![1, 0; m 1 0 / m 1 1, 1],
        fun i j hij => ?_, fun i j hij => ?_, ?_, by simp [Matrix.det_fin_two], ?_⟩
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · simpa [Matrix.det_fin_two, h11] using hu
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          field_simp
        rw [Matrix.det_fin_two]; ring
  exact ⟨h, by simp [Matrix.det_fin_two], fun hm => by rw [h] at hm; simpa using hm.2⟩

/-- The members of the dual group are invertible for every integer matrix: an element of `𝔫₊` enters
only if its adjoint map is nilpotent and so has an exponential. -/
theorem isUnit_of_mem_dualGroup {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)
    (p : Module.End ℂ (Matrix.ToLieAlgebra ℂ A) × Module.End ℂ (Matrix.ToLieAlgebra ℂ A))
    (hp : p ∈ dualGroup A) : IsUnit p := by
  obtain ⟨c, u, t, v, t', hu, ht, hv, ht', rfl⟩ := hp
  obtain ⟨u', -, hu, hu'⟩ := DualPoissonTorus.exists_unipotent_inverse hu
  obtain ⟨v', -, hv, hv'⟩ := DualPoissonTorus.exists_unipotent_inverse hv
  have h : t * t' = 1 := by
    refine DualPoissonTorus.isTorusElement_unique ?_ DualPoissonTorus.isTorusElement_one
    convert ht.mul ht' using 1
    funext i
    simp
  have h' : t' * t = 1 := by
    refine DualPoissonTorus.isTorusElement_unique ?_ DualPoissonTorus.isTorusElement_one
    convert ht'.mul ht using 1
    funext i
    simp
  exact IsUnit.mul (a := (u, v)) (b := (t, t'))
    ⟨⟨_, (u', v'), Prod.ext hu hv, Prod.ext hu' hv'⟩, rfl⟩
    ⟨⟨_, (t', t), Prod.ext h h', Prod.ext h' h⟩, rfl⟩

/-- The image of the dual group in the adjoint group, for any Cartan datum, is the big cell
`U₊ T U₋`. -/
theorem dualGroup_image_bigCell {I : Type*} [DecidableEq I] (C : QuantumGroup.CartanDatum I) :
    {g | ∃ q ∈ dualGroup C.cartan, g * q.2 = q.1} =
      {g | ∃ u c t v, IsUnipotentElement C.cartan (posNilradical C.cartan) u ∧
        IsTorusElement C.cartan c t ∧
          IsUnipotentElement C.cartan (negNilradical C.cartan) v ∧ g = u * t * v} :=
  DualPoissonTorus.image_eq_bigCell C

/-- For type `A_n` that image is the adjoint image of `B₊ B₋`; for `n = 1` it is not all of the
adjoint group. -/
theorem typeA_image (n : ℕ) :
    {g | ∃ q ∈ dualGroup (CartanMatrix.A n), g * q.2 = q.1} = adMap n '' glImage (n + 1) ∧
      adMap 1 !![0, 1; 1, 0] ∉ {g | ∃ q ∈ dualGroup A₁, g * q.2 = q.1} := by
  have key : ∀ n, {g | ∃ q ∈ dualGroup (CartanMatrix.A n), g * q.2 = q.1} =
      adMap n '' glImage (n + 1) := by
    intro n
    ext g
    constructor
    · rintro ⟨q, hq, hg⟩
      obtain ⟨p, hp, rfl⟩ := mem_dualGroup_iff.1 hq
      obtain ⟨h1, h2⟩ := hp.isUnit_det
      refine ⟨p.1 * p.2⁻¹, ⟨p, mem_glDualGroup.2 hp, rfl⟩, ?_⟩
      rw [adMap_mul h1 hp.inv.isUnit_det.2]
      calc adMap n p.1 * adMap n p.2⁻¹ = g * adMap n p.2 * adMap n p.2⁻¹ :=
            congrArg (fun x => x * adMap n p.2⁻¹) hg.symm
        _ = g := by rw [mul_assoc, ← adMap_mul h2 hp.inv.isUnit_det.2,
            Matrix.mul_nonsing_inv _ h2, adMap_one, mul_one]
    · rintro ⟨-, ⟨p, hp, rfl⟩, rfl⟩
      have hp' := mem_glDualGroup.1 hp
      obtain ⟨h1, h2⟩ := hp'.isUnit_det
      refine ⟨adPair p, mem_dualGroup_iff.2 ⟨p, hp', rfl⟩, ?_⟩
      rw [adMap_mul h1 hp'.inv.isUnit_det.2, mul_assoc, ← adMap_mul hp'.inv.isUnit_det.2 h2,
        Matrix.nonsing_inv_mul _ h2, adMap_one, mul_one]
  refine ⟨key n, ?_⟩
  rw [key 1]
  rintro ⟨m, hm, h⟩
  rw [gl2Image_eq.1] at hm
  obtain ⟨z, -, hz⟩ := (adMap_eq_iff hm.1 gl2Image_eq.2.1).1 h
  have h1 := congrFun (congrFun hz 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul] at h1
  rcases mul_eq_zero.1 (h1.symm.trans (by simp)) with hz0 | hz0
  · have h0 := congrFun (congrFun hz 0) 1
    simp [hz0] at h0
  · exact hm.2 hz0

/-- Example. The map `(g, h) ↦ g h⁻¹` of the dual group of `SL₂` is two to one onto the open set of
the matrices with determinant `1` and nonzero lower right entry. -/
theorem sl2DualGroup_image :
    (fun p => p.1 * p.2⁻¹) '' slDualGroup 2 = {m | m.det = 1 ∧ m 1 1 ≠ 0} ∧
      ∀ p ∈ slDualGroup 2, ∀ q ∈ slDualGroup 2,
        p.1 * p.2⁻¹ = q.1 * q.2⁻¹ ↔ q = p ∨ q = -p := by
  have hdet : ∀ p ∈ glDualGroup 2, (p.1 * p.2⁻¹).det = p.1.det ^ 2 := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := DualPoissonGLTwo.entries_eq (mem_glDualGroup.1 hp)
    have e : p.1.det * p.2.det = 1 := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two, h1, h2]
      linear_combination (p.1 1 1 * p.2 1 1) * h3 + h4
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_eq_of_mul_eq_one_left e]
    ring
  refine ⟨Set.ext fun m => ⟨?_, fun hm => ?_⟩, fun p hp q hq => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by rw [hdet p hp.1, hp.2, one_pow],
      (mem_glDualGroup.1 hp.1).image_last_ne_zero (a := 1) rfl⟩
  · obtain ⟨p, hp, rfl⟩ : m ∈ glImage 2 := by
      rw [gl2Image_eq.1]; exact ⟨by rw [hm.1]; exact isUnit_one, hm.2⟩
    rcases sq_eq_one_iff.1 ((hdet p hp).symm.trans hm.1) with h | h
    · exact ⟨p, ⟨hp, h⟩, rfl⟩
    · have he : ∀ a : Fin 2, ![-1, 1] a = (1 : ℂ) ∨ ![-1, 1] a = (-1 : ℂ) := fun a => by
        fin_cases a <;> simp
      have hq : (p.1 * Matrix.diagonal ![-1, 1], p.2 * Matrix.diagonal ![-1, 1]) ∈
          glDualGroup 2 := ⟨fun i j hij => by simp [hp.1 i j hij],
            fun i j hij => by simp [hp.2.1 i j hij],
            fun i => by fin_cases i <;> simp [hp.2.2 0, hp.2.2 1]⟩
      refine ⟨_, ⟨hq, ?_⟩, (((glImage_bigCell 2).2.2 p hp _ hq).2 ⟨_, he, rfl⟩).symm⟩
      simp [Matrix.det_mul, h]
  · obtain ⟨e, he, rfl⟩ := ((glImage_bigCell 2).2.2 p hp.1 q hq.1).1 h
    have hd := hq.2
    simp [Matrix.det_mul, hp.2, Fin.prod_univ_two] at hd
    have h01 : e 1 = e 0 := by
      rcases he 0 with h0 | h0 <;> rcases he 1 with h1 | h1 <;> simp [h0, h1] at hd ⊢ <;>
        norm_num at hd
    rcases he 0 with h0 | h0
    · left
      have : e = 1 := funext fun a => by fin_cases a <;> simp [h0, h01]
      simp [this]
    · right
      have : e = -1 := funext fun a => by fin_cases a <;> simp [h0, h01]
      ext <;> simp [this]
  · rintro (rfl | rfl)
    · rfl
    · refine ((glImage_bigCell 2).2.2 p hp.1 _ (sl2DualGroup_double_cover.2 p hp).1.1).2
        ⟨-1, fun a => Or.inr rfl, ?_⟩
      ext <;> simp

/-- The Lie algebra `{(x, y) ∈ 𝔟₊ × 𝔟₋ | x_ii + y_ii = 0}` of the dual group of `GL_N` is
isotropic for the difference of the trace forms and complementary to the diagonal. -/
theorem glDualAlgebra_transverse (N : ℕ) :
    let D : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
      {q | (∀ i j, j < i → q.1 i j = 0) ∧ (∀ i j, i < j → q.2 i j = 0) ∧
        ∀ i, q.1 i i + q.2 i i = 0}
    (∀ q ∈ D, ∀ q' ∈ D, (q.1 * q'.1).trace - (q.2 * q'.2).trace = 0) ∧
      ∀ X Y : Matrix (Fin N) (Fin N) ℂ, ∃! Z, (X - Z, Y - Z) ∈ D := by
  refine ⟨fun q hq q' hq' => ?_, fun X Y => ?_⟩
  · have h : ∀ i, (q.1 * q'.1) i i = q.1 i i * q'.1 i i ∧
        (q.2 * q'.2) i i = q.2 i i * q'.2 i i := fun i => by
      constructor <;>
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_single i (fun b _ hb => ?_) (by simp)
        rcases lt_or_gt_of_ne hb with hb | hb
        · first | rw [hq.1 i b hb, zero_mul] | rw [hq'.2.1 b i hb, mul_zero]
        · first | rw [hq'.1 b i hb, mul_zero] | rw [hq.2.1 i b hb, zero_mul]
    rw [Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, (h i).1, (h i).2]
    linear_combination q.1 i i * hq'.2.2 i - q'.2 i i * hq.2.2 i
  · refine ⟨Matrix.of fun i j =>
      if j < i then X i j else if i < j then Y i j else 2⁻¹ * (X i i + Y i i),
      ⟨fun i j h => by simp [h], fun i j h => by simp [h, h.not_gt],
        fun i => by simp; ring⟩, fun Z hZ => ?_⟩
    ext i j
    rw [Matrix.of_apply]
    rcases lt_trichotomy j i with h | rfl | h
    · rw [if_pos h]
      exact (sub_eq_zero.1 (hZ.1 i j h)).symm
    · have := hZ.2.2 j
      simp only [Matrix.sub_apply] at this
      simp
      linear_combination -(1 / 2 : ℂ) * this
    · rw [if_neg h.not_gt, if_pos h]
      exact (sub_eq_zero.1 (hZ.2.1 i j h)).symm

/-! ### The standard structure for `GL₂` and `SL₂` -/

/-- The matrix entries of the two factors, as functions. -/
def entryFn (S : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ))
    (x : Fin 2 × Fin N × Fin N) : S → ℂ :=
  fun p => (if x.1 = 0 then p.1.1 else p.1.2) x.2.1 x.2.2

/-- The algebra generated by the entries. It has the inverses of the diagonal entries. -/
abbrev matrixFunctions (S : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ)) :
    Subalgebra ℂ (S → ℂ) :=
  Algebra.adjoin ℂ (Set.range (entryFn S))

/-- An entry as a member of that algebra. -/
def entryMem (S : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ))
    (x : Fin 2 × Fin N × Fin N) : matrixFunctions S :=
  ⟨entryFn S x, Algebra.subset_adjoin ⟨x, rfl⟩⟩

/-- The value of a member. -/
theorem entryMem_apply (S : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ))
    (x : Fin 2 × Fin N × Fin N) : (entryMem S x : S → ℂ) = entryFn S x :=
  rfl

/-- The r-matrix `∑_{i > j} e_ij ⊗ e_ji + ½ ∑ e_ii ⊗ e_ii` of `gl_N`. -/
def glRMatrix (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (∑ i, ∑ j, if j < i then Matrix.single i j 1 ⊗ₖ Matrix.single j i 1 else 0) +
    (2⁻¹ : ℂ) • ∑ i : Fin N, Matrix.single i i 1 ⊗ₖ Matrix.single i i 1

/-- That r-matrix with the factors exchanged. -/
def glRMatrixFlip (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (glRMatrix N).submatrix Prod.swap Prod.swap

/-- The bracket `[R, L_s ⊗ L_t]` of two matrices of functions, `R` being `-m r₂₁` for the first
factor against the second and `m r` otherwise. -/
def IsMatrixStandard (m : ℂ) {S : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ)}
    (P : PoissonAlgebra ℂ (matrixFunctions S)) : Prop :=
  ∀ (s t : Fin 2) (i j k l : Fin N) (p : S),
    let R := if s = 0 ∧ t = 1 then -m • glRMatrixFlip N else m • glRMatrix N
    let L : Fin 2 → Matrix (Fin N) (Fin N) ℂ := fun s => if s = 0 then p.1.1 else p.1.2
    (P.bracket (entryMem S (s, i, j)) (entryMem S (t, k, l)) : S → ℂ) p =
      (R * (L s ⊗ₖ L t) - (L s ⊗ₖ L t) * R) (i, k) (j, l)

/-- The r-matrix of `gl₂`. -/
theorem glRMatrix_two :
    glRMatrix 2 = Matrix.single 1 0 1 ⊗ₖ Matrix.single 0 1 1 +
        (2⁻¹ : ℂ) • ∑ a : Fin 2, Matrix.single a a 1 ⊗ₖ Matrix.single a a 1 ∧
      glRMatrixFlip 2 = Matrix.single 0 1 1 ⊗ₖ Matrix.single 1 0 1 +
        (2⁻¹ : ℂ) • ∑ a : Fin 2, Matrix.single a a 1 ⊗ₖ Matrix.single a a 1 := by
  have h : glRMatrix 2 = Matrix.single 1 0 1 ⊗ₖ Matrix.single 0 1 1 +
      (2⁻¹ : ℂ) • ∑ a : Fin 2, Matrix.single a a 1 ⊗ₖ Matrix.single a a 1 := by
    simp [glRMatrix, Fin.sum_univ_two]
  refine ⟨h, ?_⟩
  rw [glRMatrixFlip, h]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.single_apply, Fin.sum_univ_two, mul_comm]

/-- Example. In matrices the flip of a standard r-matrix of type `A_n` is the r-matrix of `gl_{n+1}`
less a multiple of the identity, which drops out of `[R, L_s ⊗ L_t]`. -/
theorem typeA_standard_rMatrix (n : ℕ) :
    ∃ r, IsStandardRMatrix (CartanMatrix.A n) r ∧
      TensorProduct.lift ((Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)).compl₁₂ (toMatrix n)
          (toMatrix n)) (TensorProduct.comm ℂ _ _ r) =
        glRMatrix (n + 1) - (2 * ((n : ℂ) + 1))⁻¹ • 1 := by
  obtain ⟨r, hr, hk⟩ := exists_standard n
  exact ⟨_, hr, by rw [TensorProduct.comm_comm]; exact hk⟩

/-- A pair of `GL₂*` in the parameters of the dual group of `𝔰𝔩₂`. -/
theorem gl2_isPoint {p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ}
    (hp : p ∈ glDualGroup 2) (hq : adPair (n := 1) p ∈ dualGroup A₁) :
    ∃ c : ℂˣ, (c : ℂ) = p.1 0 0 * p.2 1 1 ∧ ((c⁻¹ : ℂˣ) : ℂ) = p.2 0 0 * p.1 1 1 ∧
      IsPoint c (p.1 0 1 * p.2 1 1) (p.2 1 0 * p.1 0 0) ⟨adPair p, hq⟩ := by
  have hp' := mem_glDualGroup.1 hp
  obtain ⟨h1, h2, h3, h4⟩ := DualPoissonGLTwo.entries_eq hp'
  obtain ⟨hu1, hu2⟩ := hp'.isUnit_det
  let c : ℂˣ := ⟨p.1 0 0 * p.2 1 1, p.2 0 0 * p.1 1 1,
    by linear_combination (p.1 1 1 * p.2 1 1) * h3 + h4,
    by linear_combination (p.1 1 1 * p.2 1 1) * h3 + h4⟩
  refine ⟨c, rfl, rfl, ?_⟩
  have hconj : ∀ {g : Matrix (Fin 2) (Fin 2) ℂ}, IsUnit g.det → ∀ x y : Sl 1,
      g * toMatrix 1 x = toMatrix 1 y * g → adMap 1 g x = y := fun hg x y h =>
    toMatrix_injective 1 (by
      rw [toMatrix_adMap hg, h, mul_assoc, Matrix.mul_nonsing_inv _ hg, mul_one])
  have hgen : toMatrix 1 E₀ = !![0, 1; 0, 0] ∧ toMatrix 1 F₀ = !![0, 0; 1, 0] ∧
      toMatrix 1 H₀ = !![1, 0; 0, -1] := by
    obtain ⟨hH, hE, hF⟩ := toMatrix_gen 1 0
    refine ⟨hE.trans ?_, hF.trans ?_, hH.trans ?_⟩ <;> ext i j <;> fin_cases i <;>
      fin_cases j <;> simp [unit, diagVec]
  refine ⟨⟨hconj hu1 _ _ ?_, hconj hu1 _ _ ?_, hconj hu1 _ _ ?_⟩, hconj hu2 _ _ ?_,
    hconj hu2 _ _ ?_, hconj hu2 _ _ ?_⟩ <;>
    simp only [map_smul, map_add, map_sub, hgen.1, hgen.2.1, hgen.2.2] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [c, Matrix.mul_apply, Fin.sum_univ_two, h1, h2] <;>
    grobner

/-- Example. For `G = GL₂` and for `G = SL₂` the standard Poisson structure exists on the
functions on `G*`, is unique, and has `det b₊` as a Casimir. -/
theorem gl2_standard_structure (m : ℂ)
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : S = glDualGroup 2 ∨ S = slDualGroup 2) :
    ∃ P : PoissonAlgebra ℂ (matrixFunctions S), IsMatrixStandard m P ∧
      (∀ d f : matrixFunctions S, (d : S → ℂ) = (fun p => p.1.1.det) → P.bracket d f = 0) ∧
      ∀ P' : PoissonAlgebra ℂ (matrixFunctions S), IsMatrixStandard m P' →
        P'.bracket = P.bracket := by
  have hsub : ∀ p ∈ S, IsDualPair p := fun p hp => mem_glDualGroup.1 (by
    rcases hS with rfl | rfl
    · exact hp
    · exact hp.1)
  have hmove : ∀ p ∈ S, ∀ a b c, DualPoissonGLTwo.move a b c p ∈ S := fun p hp a b c => by
    obtain ⟨h1, h2⟩ := DualPoissonGLTwo.isDualPair_move (hsub p hp) a b c
    rcases hS with rfl | rfl
    · exact mem_glDualGroup.2 h1
    · exact ⟨mem_glDualGroup.2 h1, h2.trans hp.2⟩
  obtain ⟨P, hP, hdet⟩ := DualPoissonGLTwo.exists_poisson hsub hmove m
  have hPstd : IsMatrixStandard m (S := S) P := fun s t i j k l p => by
    rw [glRMatrix_two.1, glRMatrix_two.2]
    exact hP s t i j k l p
  exact ⟨P, hPstd, hdet, fun P' hP' => FlowDerivations.bracket_ext fun x y =>
    Subtype.ext (funext fun p => (hP' x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2 p).trans
      (hPstd x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2 p).symm)⟩

set_option maxHeartbeats 4000000 in
-- sixteen pairs of coordinates
/-- Example. The adjoint map `G* → G*` of `GL₂` and of `SL₂` onto that of `𝔰𝔩₂` is a Poisson map
for the standard structures of one scale. -/
theorem gl2_adjoint_poisson (t : ℂ)
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : S = glDualGroup 2 ∨ S = slDualGroup 2)
    (P : PoissonAlgebra ℂ (matrixFunctions S)) (hP : IsMatrixStandard t P)
    (P₁ : PoissonAlgebra ℂ (dualGroupFunctions A₁)) (hP₁ : P₁.bracket = t • sl2Poisson.bracket) :
    ∃ Φ : dualGroupFunctions A₁ →ₐ[ℂ] matrixFunctions S,
      (∀ f (p : S) (h : adPair (n := 1) p.1 ∈ dualGroup A₁),
        (Φ f : S → ℂ) p = (f : dualGroup A₁ → ℂ) ⟨adPair p.1, h⟩) ∧
      ∀ f g, Φ (P₁.bracket f g) = P.bracket (Φ f) (Φ g) := by
  have hsub : ∀ p : S, p.1 ∈ glDualGroup 2 := fun p => by
    rcases hS with rfl | rfl
    · exact p.2
    · exact p.2.1
  let π : S → dualGroup A₁ := fun p => ⟨adPair p.1, (glDualGroup_adjoint 1).1 ▸
    Set.mem_image_of_mem _ (hsub p)⟩
  let K : Fin 4 → matrixFunctions S := ![entryMem S (0, 0, 0) * entryMem S (1, 1, 1),
    entryMem S (1, 0, 0) * entryMem S (0, 1, 1), entryMem S (0, 0, 1) * entryMem S (1, 1, 1),
    entryMem S (1, 1, 0) * entryMem S (0, 0, 0)]
  have hK : ∀ k p, coordFn k (π p) = (K k : S → ℂ) p := fun k p => by
    obtain ⟨c, hc, hc', hpt⟩ := gl2_isPoint (hsub p) (π p).2
    have hp : π p = point (c, _, _) := isPoint_unique hpt (isPoint_point _)
    rw [hp, coordFn, coords_point]
    fin_cases k <;> simp [K, entryMem_apply, entryFn, ← hc, ← hc', Units.val_inv_eq_inv_val]
  have hmem : ∀ f : dualGroupFunctions A₁,
      (fun p => (f : dualGroup A₁ → ℂ) (π p)) ∈ matrixFunctions S := fun f => by
    induction f using coord_induction with
    | hc k => rw [show (fun p => (coord k : dualGroup A₁ → ℂ) (π p)) = K k from funext (hK k)]
              exact (K k).2
    | hr r => exact Subalgebra.algebraMap_mem _ r
    | hadd f g hf hg => exact add_mem hf hg
    | hmul f g hf hg => exact mul_mem hf hg
  let Φ : dualGroupFunctions A₁ →ₐ[ℂ] matrixFunctions S :=
    { toFun := fun f => ⟨_, hmem f⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨Φ, fun f p h => rfl, ?_⟩
  have hΦ : ∀ k, Φ (coord k) = K k := fun k => Subtype.ext (funext (hK k))
  have hskew : ∀ a b, P.bracket a b = -P.bracket b a := fun a b => by
    have e := P.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, P.bracket_self] at e
    linear_combination e
  have hleft : ∀ a b c, P.bracket (a * b) c = a * P.bracket b c + b * P.bracket a c :=
    fun a b c => by rw [hskew, P.leibniz, hskew c a, hskew c b]; ring
  have hskew₁ : ∀ a b, P₁.bracket a b = -P₁.bracket b a := fun a b => by
    have e := P₁.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, P₁.bracket_self] at e
    linear_combination e
  have hgen : ∀ i j, Φ (P₁.bracket (coord i) (coord j)) = P.bracket (K i) (K j) := by
    intro i j
    rw [hP₁]
    refine Subtype.ext (funext fun p => ?_)
    change t * ((bracketFun (coord i) (coord j) : dualGroupFunctions A₁) :
      dualGroup A₁ → ℂ) (π p) = _
    have hc : ∀ k, (coord k : dualGroup A₁ → ℂ) (π p) = (K k : S → ℂ) p := fun k => hK k p
    obtain ⟨h1, h2, h3, h4⟩ := DualPoissonGLTwo.entries_eq (mem_glDualGroup.1 (hsub p))
    have e0 := hK 0 p
    have e2 := hK 2 p
    have e3 := hK 3 p
    simp [π, K, coordFn, entryMem_apply, entryFn] at e0 e2 e3
    have e4 : (p.1.1 0 0)⁻¹ = p.1.2 0 0 := inv_eq_of_mul_eq_one_right h3
    have e5 : (p.1.2 1 1)⁻¹ = p.1.1 1 1 := inv_eq_of_mul_eq_one_left h4
    have hv : ∀ s t i j k l, (P.bracket (entryMem S (s, i, j)) (entryMem S (t, k, l)) : S → ℂ) p
        = _ := fun s t i j k l => hP s t i j k l p
    fin_cases i <;> fin_cases j <;>
      simp [K, bracketFun, partialDer_coord, partialCoord, coordFn, hc, hleft, P.leibniz, hv,
        entryMem_apply, entryFn, glRMatrix_two.1, glRMatrix_two.2, Matrix.mul_apply,
        Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.single_apply, h1, h2, π, e0, e2, e3, e4, e5] <;>
      grobner
  have hext : ∀ a, (∀ k, Φ (P₁.bracket a (coord k)) = P.bracket (Φ a) (K k)) →
      ∀ b, Φ (P₁.bracket a b) = P.bracket (Φ a) (Φ b) := fun a ha b => by
    induction b using coord_induction with
    | hc k => rw [hΦ]; exact ha k
    | hr r =>
      have h1 : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (Q : PoissonAlgebra ℂ A) (a : A),
          Q.bracket a 1 = 0 := fun Q a => by
        have e := Q.leibniz a 1 1
        simp only [mul_one, one_mul] at e
        linear_combination -e
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp only [map_smul, h1, map_zero, smul_zero]
    | hadd f g hf hg => simp only [map_add, hf, hg]
    | hmul f g hf hg => rw [P₁.leibniz, map_add, map_mul, map_mul, map_mul, hf, hg, P.leibniz]
  refine fun f g => hext f (fun k => ?_) g
  rw [hskew₁, map_neg, hext (coord k) (fun l => by rw [hΦ]; exact hgen k l) f, hΦ, ← hskew]

set_option maxHeartbeats 4000000 in
-- sixteen pairs of matrix entries
/-- Example. `(g, h) ↦ g h⁻¹` is a Poisson map to the Semenov-Tian-Shansky structure: the entries
of `M = g h⁻¹` have `{M₁, M₂} = m (r M₁ M₂ - M₁ M₂ r₂₁ - M₁ r M₂ + M₂ r₂₁ M₁)`. -/
theorem gl2_image_poisson (m : ℂ)
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : S = glDualGroup 2 ∨ S = slDualGroup 2)
    (P : PoissonAlgebra ℂ (matrixFunctions S)) (hP : IsMatrixStandard m P) :
    ∃ F : Fin 2 → Fin 2 → matrixFunctions S,
      (∀ i j (p : S), (F i j : S → ℂ) p = (p.1.1 * p.1.2⁻¹) i j) ∧
      ∀ i j k l (p : S),
        let M₁ := (p.1.1 * p.1.2⁻¹) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        let M₂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (p.1.1 * p.1.2⁻¹)
        let r := glRMatrix 2
        let r' := glRMatrixFlip 2
        (P.bracket (F i j) (F k l) : S → ℂ) p =
          (m • (r * M₁ * M₂ - M₁ * M₂ * r' - M₁ * r * M₂ + M₂ * r' * M₁)) (i, k) (j, l) := by
  have hsub : ∀ p : S, IsDualPair p.1 := fun p => mem_glDualGroup.1 (by
    rcases hS with rfl | rfl
    · exact p.2
    · exact p.2.1)
  let e := entryMem S
  let F : Fin 2 → Fin 2 → matrixFunctions S := fun i j =>
    ![![e (0, 0, 0) * e (0, 0, 0) - e (0, 0, 1) * (e (1, 1, 0) * (e (0, 0, 0) * e (0, 1, 1))),
      e (0, 0, 1) * e (0, 1, 1)],
    ![-(e (0, 1, 1) * (e (1, 1, 0) * (e (0, 0, 0) * e (0, 1, 1)))),
      e (0, 1, 1) * e (0, 1, 1)]] i j
  have hinv : ∀ p : S, p.1.2⁻¹ =
      !![p.1.1 0 0, 0; -(p.1.2 1 0 * (p.1.1 0 0 * p.1.1 1 1)), p.1.1 1 1] := fun p => by
    obtain ⟨h1, h2, h3, h4⟩ := DualPoissonGLTwo.entries_eq (hsub p)
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2] <;> grobner
  have hF : ∀ i j (p : S), (F i j : S → ℂ) p = (p.1.1 * p.1.2⁻¹) i j := fun i j p => by
    obtain ⟨h1, -, -, -⟩ := DualPoissonGLTwo.entries_eq (hsub p)
    rw [hinv]
    fin_cases i <;> fin_cases j <;>
      simp [F, e, entryMem_apply, entryFn, Matrix.mul_apply, Fin.sum_univ_two, h1]
    all_goals ring
  refine ⟨F, hF, fun i j k l p => ?_⟩
  have hskew : ∀ a b, P.bracket a b = -P.bracket b a := fun a b => by
    have h := P.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, P.bracket_self] at h
    linear_combination h
  have hleft : ∀ a b c, P.bracket (a * b) c = a * P.bracket b c + b * P.bracket a c :=
    fun a b c => by rw [hskew, P.leibniz, hskew c a, hskew c b]; ring
  obtain ⟨h1, h2, h3, h4⟩ := DualPoissonGLTwo.entries_eq (hsub p)
  have hv : ∀ s t i j k l, (P.bracket (entryMem S (s, i, j)) (entryMem S (t, k, l)) : S → ℂ) p
      = _ := fun s t i j k l => hP s t i j k l p
  rw [hinv]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [F, e, hleft, P.leibniz, hv, entryMem_apply, entryFn, glRMatrix_two.1, glRMatrix_two.2,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.single_apply,
      Matrix.one_apply, h1] <;>
    grobner

/-! ### The examples put together -/

/-- `φ` is `𝔤 ≅ 𝔰𝔩_{n+1}` for the Lie algebra `𝔤` of type `A_n`. -/
def IsMatrixModel (n : ℕ) (φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A n) →ₗ[ℂ]
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  Function.Injective φ ∧ (∀ M, M ∈ Set.range φ ↔ Matrix.trace M = 0) ∧
    (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧
    ∀ i : Fin n, φ (serreE (CartanMatrix.A n) i) = Matrix.single i.castSucc i.succ 1 ∧
      φ (serreF (CartanMatrix.A n) i) = Matrix.single i.succ i.castSucc 1

/-- In the model `φ` the two factors of `q` are the conjugations by those of `p`. -/
def IsConjugation {n : ℕ} (φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A n) →ₗ[ℂ]
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (q : Module.End ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A n)) ×
      Module.End ℂ (Matrix.ToLieAlgebra ℂ (CartanMatrix.A n))) : Prop :=
  ∀ x, φ (q.1 x) = p.1 * φ x * p.1⁻¹ ∧ φ (q.2 x) = p.2 * φ x * p.2⁻¹

/-- The matrices of the Lie algebra of type `A_n` are a model of it. -/
theorem isMatrixModel_toMatrix (n : ℕ) : IsMatrixModel n (toMatrix n) :=
  ⟨(typeA_matrices n).1, (typeA_matrices n).2.1, (typeA_matrices n).2.2.1,
    (typeA_matrices n).2.2.2.1⟩

/-- An endomorphism is the adjoint of an invertible matrix when it conjugates by it. -/
theorem eq_adMap_iff (n : ℕ) {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hg : IsUnit g.det)
    (f : Module.End ℂ (Sl n)) :
    f = adMap n g ↔ ∀ x, toMatrix n (f x) = g * toMatrix n x * g⁻¹ :=
  ⟨fun h x => h ▸ toMatrix_adMap hg x, eq_adMap hg⟩

/-- The conjugations by a pair of invertible matrices are its adjoint pair. -/
theorem isConjugation_iff {n : ℕ}
    {p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hp : p ∈ glDualGroup (n + 1)) (q : Module.End ℂ (Sl n) × Module.End ℂ (Sl n)) :
    IsConjugation (toMatrix n) p q ↔ q = adPair p := by
  have hu := (mem_glDualGroup.1 hp).isUnit_det
  exact ⟨fun h => Prod.ext (eq_adMap hu.1 fun x => (h x).1) (eq_adMap hu.2 fun x => (h x).2),
    fun h x => h ▸ ⟨toMatrix_adMap hu.1 x, toMatrix_adMap hu.2 x⟩⟩

/-- Example. For `𝔰𝔩_{n+1}` the set `G*` consists of the pairs of conjugations by the members of the
group `{(b₊, b₋) ∈ B₊ × B₋ | p₊ b₊ p₋ b₋ = 1}` of `GL_{n+1}`. -/
theorem gl_dual_example (n : ℕ) :
    ∃ φ, IsMatrixModel n φ ∧
      (∀ p ∈ glDualGroup (n + 1), ∀ q ∈ glDualGroup (n + 1), p * q ∈ glDualGroup (n + 1)) ∧
      (∀ p ∈ glDualGroup (n + 1), (p.1⁻¹, p.2⁻¹) ∈ glDualGroup (n + 1)) ∧
      ∀ q, q ∈ dualGroup (CartanMatrix.A n) ↔ ∃ p ∈ glDualGroup (n + 1), IsConjugation φ p q := by
  refine ⟨toMatrix n, isMatrixModel_toMatrix n, glDualGroup_group.2.1, glDualGroup_group.2.2,
    fun q => ?_⟩
  rw [mem_dualGroup_iff]
  exact exists_congr fun p => ⟨fun ⟨hp, h⟩ => ⟨mem_glDualGroup.2 hp,
      (isConjugation_iff (mem_glDualGroup.2 hp) q).2 h⟩,
    fun ⟨hp, h⟩ => ⟨mem_glDualGroup.1 hp, (isConjugation_iff hp q).1 h⟩⟩

/-- Example. The image of `G*` of `𝔰𝔩_{n+1}` in the adjoint group is that of the big cell
`B₊ B₋ ⊆ GL_{n+1}`, the orbit of `1` under `g ↦ b₊ g b₋⁻¹`, which contains the centre. -/
theorem gl_bigCell_example (n : ℕ) :
    ∃ φ, IsMatrixModel n φ ∧
      (∀ g, (∃ q ∈ dualGroup (CartanMatrix.A n), g * q.2 = q.1) ↔
        ∃ m ∈ glImage (n + 1), ∀ x, φ (g x) = m * φ x * m⁻¹) ∧
      glImage (n + 1) = {m | ∃ b c : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        (∀ i j, j < i → b i j = 0) ∧ (∀ i j, i < j → c i j = 0) ∧
          IsUnit b.det ∧ IsUnit c.det ∧ m = b * c} ∧
      (∀ z : ℂ, z ≠ 0 → z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∈ glImage (n + 1)) ∧
      ∀ p ∈ glDualGroup (n + 1), ∀ m ∈ glImage (n + 1), p.1 * m * p.2⁻¹ ∈ glImage (n + 1) := by
  refine ⟨toMatrix n, isMatrixModel_toMatrix n, fun g => ?_, (glImage_bigCell _).1,
    (glImage_bigCell _).2.1, (glImage_orbit _).2.2⟩
  refine Iff.trans (Set.ext_iff.1 (typeA_image n).1 g) (exists_congr fun m => and_congr_right fun
    hm => ?_)
  obtain ⟨p, hp, rfl⟩ := hm
  have hp' := mem_glDualGroup.1 hp
  exact eq_comm.trans (eq_adMap_iff n
    (by rw [Matrix.det_mul]; exact hp'.isUnit_det.1.mul hp'.inv.isUnit_det.2) g)

/-- Example. `SL₂* → G*` for `𝔰𝔩₂` is onto and two to one, and so is `(g, h) ↦ g h⁻¹` onto the
open set `m₂₂ ≠ 0` of `SL₂`. -/
theorem sl2_dual_example :
    ∃ φ, IsMatrixModel 1 φ ∧
      (∀ q, q ∈ dualGroup (CartanMatrix.A 1) ↔ ∃ p ∈ slDualGroup 2, IsConjugation φ p q) ∧
      (∀ q, ∀ p ∈ slDualGroup 2, IsConjugation φ p q → ∀ p' ∈ slDualGroup 2,
        IsConjugation φ p' q ↔ p' = p ∨ p' = -p) ∧
      (fun p => p.1 * p.2⁻¹) '' slDualGroup 2 = {m | m.det = 1 ∧ m 1 1 ≠ 0} ∧
      ∀ p ∈ slDualGroup 2, ∀ q ∈ slDualGroup 2,
        p.1 * p.2⁻¹ = q.1 * q.2⁻¹ ↔ q = p ∨ q = -p := by
  obtain ⟨himg, hcover⟩ := sl2DualGroup_double_cover
  refine ⟨toMatrix 1, isMatrixModel_toMatrix 1, fun q => ?_, fun q p hp h p' hp' => ?_,
    sl2DualGroup_image⟩
  · exact (Set.ext_iff.1 himg q).symm.trans (exists_congr fun p => and_congr_right fun hp =>
      eq_comm.trans (isConjugation_iff hp.1 q).symm)
  · rw [isConjugation_iff hp'.1, (isConjugation_iff hp.1 q).1 h]
    refine ⟨fun h => (hcover p hp).2.2.2 p' hp' h, ?_⟩
    rintro (rfl | rfl)
    · rfl
    · exact (hcover p hp).2.2.1.symm

/-- The entries of `M = b₊ b₋⁻¹` are functions with the Semenov-Tian-Shansky bracket
`{M₁, M₂} = m (r M₁ M₂ - M₁ M₂ r₂₁ - M₁ r M₂ + M₂ r₂₁ M₁)`. -/
def HasReflectionBracket (m : ℂ)
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)}
    (P : PoissonAlgebra ℂ (matrixFunctions S)) : Prop :=
  ∃ F : Fin 2 → Fin 2 → matrixFunctions S,
    (∀ i j (p : S), (F i j : S → ℂ) p = (p.1.1 * p.1.2⁻¹) i j) ∧
    ∀ i j k l (p : S),
      let M₁ := (p.1.1 * p.1.2⁻¹) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      let M₂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (p.1.1 * p.1.2⁻¹)
      let r := glRMatrix 2
      let r' := glRMatrixFlip 2
      (P.bracket (F i j) (F k l) : S → ℂ) p =
        (m • (r * M₁ * M₂ - M₁ * M₂ * r' - M₁ * r * M₂ + M₂ * r' * M₁)) (i, k) (j, l)

/-- `𝔤𝔩₂` acts on the functions on `S` by derivations, compatibly with conjugation on `b₊ b₋⁻¹`. -/
def HasConjugationAction (S : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  ∃ Δ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Derivation ℂ (matrixFunctions S) (matrixFunctions S),
    (∀ X Y, Δ (X * Y - Y * X) = ⁅Δ X, Δ Y⁆) ∧
      ∀ F : Fin 2 → Fin 2 → matrixFunctions S,
        (∀ i j (p : S), (F i j : S → ℂ) p = (p.1.1 * p.1.2⁻¹) i j) →
          ∀ X i j (p : S), (Δ X (F i j) : S → ℂ) p =
            (p.1.1 * p.1.2⁻¹ * X - X * (p.1.1 * p.1.2⁻¹)) i j

/-- The conjugation action exists for `GL₂*` and `SL₂*`. -/
theorem gl2_conjugation_action {S : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : S = glDualGroup 2 ∨ S = slDualGroup 2) : HasConjugationAction S := by
  have hsub : ∀ p ∈ S, IsDualPair p := fun p hp => mem_glDualGroup.1 (by
    rcases hS with rfl | rfl
    · exact hp
    · exact hp.1)
  have hmove : ∀ p ∈ S, ∀ a b c, DualPoissonGLTwo.move a b c p ∈ S := fun p hp a b c => by
    obtain ⟨h1, h2⟩ := DualPoissonGLTwo.isDualPair_move (hsub p hp) a b c
    rcases hS with rfl | rfl
    · exact mem_glDualGroup.2 h1
    · exact ⟨mem_glDualGroup.2 h1, h2.trans hp.2⟩
  obtain ⟨Δ, hlie, hΔ⟩ := DualPoissonGLTwo.exists_action hsub hmove
  refine ⟨Δ, hlie, fun F hF X i j p => ?_⟩
  have hF' : ∀ a b, F a b = DualPoissonGLTwo.imageEntry a b := fun a b => Subtype.ext <|
    funext fun q => (hF a b q).trans (DualPoissonGLTwo.imageEntry_apply hsub a b q).symm
  have hFp : ∀ a b, (DualPoissonGLTwo.imageEntry (S := S) a b).1 p = (p.1.1 * p.1.2⁻¹) a b :=
    fun a b => DualPoissonGLTwo.imageEntry_apply hsub a b p
  rw [hF']
  refine (congrArg (fun f => (f.1 : S → ℂ) p) (hΔ X i j)).trans ?_
  simp [Fin.sum_univ_two, hFp, Matrix.sub_apply, Matrix.mul_apply, mul_comm]

/-- The adjoint map to the dual group of `𝔰𝔩₂` is Poisson: functions on that group pull back to
functions on `S`, with the brackets of `P₁` and `P`. -/
def IsAdjointPoisson {S : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)}
    (P₁ : PoissonAlgebra ℂ (dualGroupFunctions (CartanMatrix.A 1)))
    (P : PoissonAlgebra ℂ (matrixFunctions S)) : Prop :=
  ∃ φ, IsMatrixModel 1 φ ∧
    ∃ Φ : dualGroupFunctions (CartanMatrix.A 1) →ₐ[ℂ] matrixFunctions S,
      (∀ f (p : S) (q : dualGroup (CartanMatrix.A 1)), IsConjugation φ p.1 q.1 →
        (Φ f : S → ℂ) p = (f : dualGroup (CartanMatrix.A 1) → ℂ) q) ∧
      ∀ f g, Φ (P₁.bracket f g) = P.bracket (Φ f) (Φ g)

/-- Example. Every standard structure on `G*` of `𝔰𝔩₂` comes from a standard bracket on `GL₂*`, and
from one on `SL₂*`, for which the adjoint map onto `G*` is Poisson.  That bracket is unique, has
`det b₊` as a Casimir and gives the reflection bracket on `b₊ b₋⁻¹`; `𝔤𝔩₂` acts equivariantly for
`b₊ b₋⁻¹`. -/
theorem gl2_dual_example {c : g₁ ⊗[ℂ] g₁} {P₁ : PoissonAlgebra ℂ (dualGroupFunctions A₁)}
    (hP₁ : IsStandardDualPoisson sl2Datum isFiniteType_sl2Datum c P₁)
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : S = glDualGroup 2 ∨ S = slDualGroup 2) :
    ∃ (t : ℂ) (P : PoissonAlgebra ℂ (matrixFunctions S)), t ≠ 0 ∧ IsMatrixStandard t P ∧
      (∀ P' : PoissonAlgebra ℂ (matrixFunctions S), IsMatrixStandard t P' →
        P'.bracket = P.bracket) ∧
      (∀ d f : matrixFunctions S, (d : S → ℂ) = (fun p => p.1.1.det) → P.bracket d f = 0) ∧
      HasReflectionBracket t P ∧ HasConjugationAction S ∧ IsAdjointPoisson P₁ P := by
  obtain ⟨t, ht, -, h⟩ := (sl2_standard_iff c P₁).1 hP₁
  obtain ⟨P, hP, hdet, huniq⟩ := gl2_standard_structure t hS
  obtain ⟨Φ, hΦ, hΦb⟩ := gl2_adjoint_poisson t hS P hP P₁ h
  refine ⟨t, P, ht, hP, huniq, hdet, gl2_image_poisson t hS P hP, gl2_conjugation_action hS,
    toMatrix 1, isMatrixModel_toMatrix 1, Φ, fun f p q hq => ?_, hΦb⟩
  have hp : p.1 ∈ glDualGroup 2 := by
    rcases hS with rfl | rfl
    · exact p.2
    · exact p.2.1
  have he := (isConjugation_iff hp q.1).1 hq
  rw [hΦ f p (he ▸ q.2)]
  exact congrArg (f : dualGroup A₁ → ℂ) (Subtype.ext he.symm)

/-- The function `c + c⁻¹ (1 - a b)` on `G*` of `𝔰𝔩₂`. -/
def sl2Trace : dualGroupFunctions A₁ := coord 0 + coord 1 * (1 - coord 2 * coord 3)

/-- Example. The trace of `g h⁻¹` on `SL₂*` is a function on `G*` and a Casimir of the standard
structures. -/
theorem sl2_trace_casimir {c : g₁ ⊗[ℂ] g₁} {P : PoissonAlgebra ℂ (dualGroupFunctions A₁)}
    (hP : IsStandardDualPoisson sl2Datum isFiniteType_sl2Datum c P) :
    (∀ f, P.bracket sl2Trace f = 0) ∧
      ∀ p ∈ slDualGroup 2, ∀ h : adPair (n := 1) p ∈ dualGroup A₁,
        (sl2Trace : dualGroup A₁ → ℂ) ⟨adPair p, h⟩ = (p.1 * p.2⁻¹).trace := by
  refine ⟨fun f => ?_, fun p hp h => ?_⟩
  · obtain ⟨t, -, -, ht⟩ := (sl2_standard_iff c P).1 hP
    rw [ht]
    refine Subtype.ext (funext fun q => ?_)
    change t * ((bracketFun _ _ : dualGroupFunctions A₁) : dualGroup A₁ → ℂ) q = 0
    have hc : ∀ k, (coord k : dualGroup A₁ → ℂ) q = coordFn k q := fun _ => rfl
    have h01 : coordFn 0 q * coordFn 1 q = 1 := mul_inv_cancel₀ (coords q).1.ne_zero
    refine mul_eq_zero_of_right _ ?_
    simp [bracketFun, sl2Trace, partialDer_coord, partialCoord, hc]
    linear_combination (coordFn 0 q * (coordFn 2 q * (partialDer 1 f : dualGroup A₁ → ℂ) q -
      coordFn 3 q * (partialDer 2 f : dualGroup A₁ → ℂ) q)) * h01
  · obtain ⟨c, hc, hc', hpt⟩ := gl2_isPoint hp.1 h
    obtain ⟨h1, h2, h3, h4⟩ := DualPoissonGLTwo.entries_eq (mem_glDualGroup.1 hp.1)
    have hdet := hp.2
    rw [Matrix.det_fin_two, h1, mul_zero, sub_zero] at hdet
    have hinv : p.2⁻¹ = !![p.1 0 0, 0; -(p.2 1 0 * (p.1 0 0 * p.1 1 1)), p.1 1 1] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2] <;> grobner
    have he : (⟨adPair p, h⟩ : dualGroup A₁) =
        point (c, p.1 0 1 * p.2 1 1, p.2 1 0 * p.1 0 0) :=
      isPoint_unique hpt (isPoint_point (c, _, _))
    rw [he, hinv]
    simp [sl2Trace, coord, coordFn, coords_point, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, h1, ← Units.val_inv_eq_inv_val, hc']
    rw [hc]
    grobner

end General

/-- `B` is an invariant symmetric form on `𝔤` with the Casimir element `c`. -/
def IsCasimir {I : Type*} [DecidableEq I] {A : Matrix I I ℤ}
    (B : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A))
    (c : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A) : Prop :=
  (∀ x y, B x y = B y x) ∧ (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧
    ∀ z, TensorProduct.lid ℂ _ ((B z).rTensor _ c) = z

/-- The coefficients of a standard r-matrix `r`: with `B` the form that has the Casimir element
`r + r₂₁`, the flip `r₂₁` is `∑ (B (E i) (F i))⁻¹ • F i ⊗ E i` up to the brackets in both factors
and the symmetric square of `𝔥`. -/
theorem standard_coefficients {I : Type*} [Fintype I] [DecidableEq I]
    {C : QuantumGroup.CartanDatum I} (hC : C.IsFiniteType)
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan r) :
    ∃ B, IsCasimir B (r + TensorProduct.comm ℂ _ _ r) ∧
      TensorProduct.comm ℂ _ _ r - ∑ i, (B (serreE C.cartan i) (serreF C.cartan i))⁻¹ •
          (serreF C.cartan i ⊗ₜ serreE C.cartan i) ∈
        Submodule.span ℂ {z | ∃ x ∈ negNilradical C.cartan, ∃ x' ∈ negNilradical C.cartan,
            ∃ y ∈ posNilradical C.cartan, ∃ y' ∈ posNilradical C.cartan,
              z = ⁅x, x'⁆ ⊗ₜ ⁅y, y'⁆} ⊔
          Submodule.span ℂ {z | ∃ x ∈ cartanSpan C.cartan, ∃ y ∈ cartanSpan C.cartan,
            z = x ⊗ₜ y + y ⊗ₜ x} := by
  have hr' : IsStandardRMatrix C.cartan
      (TensorProduct.comm ℂ _ _ (TensorProduct.comm ℂ _ _ r)) := by
    rwa [TensorProduct.comm_comm]
  obtain ⟨B, hs, hi, -, hc⟩ := FurtherTheory.DualPoissonFiniteType.exists_inverse_form hr'
  refine ⟨B, ⟨hs, hi, ?_⟩, FurtherTheory.DualPoissonFiniteType.sub_sum_mem hC hr' hs hi hc⟩
  rwa [TensorProduct.comm_comm, add_comm] at hc

/-- Every nondegenerate invariant element `c` of `𝔤 ⊗ 𝔤` is `r + r₂₁` for exactly one `r` with a
part in `𝔫₋ ⊗ 𝔫₊` and a symmetric part in `𝔥 ⊗ 𝔥`. -/
theorem invariant_element_rMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {C : QuantumGroup.CartanDatum I} (hC : C.IsFiniteType)
    {c : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hc : LieAlgebra.IsInvariantPairing ℂ c) :
    ∃! r, r + TensorProduct.comm ℂ _ _ r = c ∧
      IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r) := by
  obtain ⟨r, hr, hstd⟩ := FurtherTheory.DualPoissonFiniteType.exists_rMatrix hC hc
  exact ⟨r, ⟨hr, hstd⟩, fun r' ⟨hr', hd⟩ =>
    FurtherTheory.DualPoissonFiniteType.rMatrix_eq hC hd hstd (hr'.trans hr.symm)⟩

/-- A tensor is a standard r-matrix of a datum of finite type exactly when it is the standard
r-matrix `LieSubalgebra.IsStandardRMatrix` of some nondegenerate invariant symmetric form, for the
span `H` of the `H i` and the simple roots `α`. -/
theorem standardRMatrix_iff_form {I : Type*} [Fintype I] [DecidableEq I]
    {C : QuantumGroup.CartanDatum I} (hC : C.IsFiniteType)
    [FiniteDimensional ℂ (Matrix.ToLieAlgebra ℂ C.cartan)]
    {H : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)} {α : I → Module.Dual ℂ H}
    (hH : H.toSubmodule = cartanSpan C.cartan)
    (hα : ∀ i j (h : H), (h : Matrix.ToLieAlgebra ℂ C.cartan) = serreH C.cartan j →
      α i h = C.cartan j i)
    (r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) :
    IsStandardRMatrix C.cartan r ↔
      ∃ κ : LinearMap.BilinForm ℂ (Matrix.ToLieAlgebra ℂ C.cartan), κ.Nondegenerate ∧ κ.IsSymm ∧
        κ.lieInvariant (Matrix.ToLieAlgebra ℂ C.cartan) ∧ H.IsStandardRMatrix κ α r :=
  FurtherTheory.DualPoissonLink.isStandardRMatrix_iff hH hα hC r

end CartanMatrix.DualPoissonGroupSanity

end
