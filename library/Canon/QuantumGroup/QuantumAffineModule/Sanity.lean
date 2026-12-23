/-
Tests for type 1 modules, characters and Kirillov–Reshetikhin modules of quantum affine algebras.
-/
import Canon.QuantumGroup.QuantumAffineModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalVerma
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignCentral
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignWeight
import Canon.Lemmas.QuantumGroup.QuantumAffine.SpectralPullBack
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThreeModule
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.QuantumAffine.WeightBound
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction

/-!
# Tests for the modules of quantum affine algebras

* The `x^±_{j,r}` shift weights by `±α_j`; what a weight vector fixed by `c^{1/2}` generates is of
  type 1; where `c^{1/2}` acts as `-1` no vector is a highest ℓ-weight vector.
* The trivial representation is of type 1, has character `1` and is `W^{(i)}_{0,a}`; two copies of
  it are not.
* The evaluation module of quantum affine `sl(2)` with parameter `a` is `W_{1, a v⁻¹}`: type 1,
  character `e^1 + e^{-1}`, highest ℓ-weight vector the first basis vector; it is no `W_0`, no
  `W_2` and no `W_1` of another parameter.
* Highest ℓ-weight vectors of a given weight: those with polynomials are the ones with a weight
  of Drinfeld's form, the weights have `Φ^+_0 Φ^-_0 = 1` and vanish on the opposite side, and the
  evaluation Verma modules have weights of no polynomials.
* For `q` not a root of unity a highest ℓ-weight vector has one tuple of polynomials.
* Pulling back along the spectral shift by `a` turns the polynomials `P_i (u)` into `P_i (a u)`.
* The vector module of quantum affine `sl(3)` has the character `e^{ϖ₁} + e^{ϖ₂-ϖ₁} + e^{-ϖ₂}`,
  is `W^{(1)}_{1, a q⁻¹}` at the first node and is no `W^{(2)}_{0,b}` at the second.
* For finite type and `q` not a root of unity a simple type 1 module with a highest ℓ-weight vector
  of polynomials is finite-dimensional.
-/

namespace QuantumGroup

namespace QuantumAffineModuleSanity

open _root_.QuantumGroup.QuantumAffine Polynomial

/-- Weight vectors of different weights: a scalar determines the exponent when the parameter is
not a root of unity. -/
theorem zpow_injective {v : ℂˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {m n : ℤ}
    (h : ((v ^ m : ℂˣ) : ℂ) = ((v ^ n : ℂˣ) : ℂ)) : m = n := by
  have h1 : v ^ (m - n) = 1 := by rw [zpow_sub, Units.ext h, mul_inv_cancel]
  by_contra hne
  have hd : (m - n).natAbs ≠ 0 := by omega
  rcases Int.natAbs_eq (m - n) with e | e <;> rw [e] at h1
  · exact hv _ hd (by rwa [zpow_natCast] at h1)
  · exact hv _ hd (by rwa [zpow_neg, zpow_natCast, inv_eq_one] at h1)

/-- Property. The weight space of weight `y`. -/
theorem mem_weightSpace {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type} [AddCommGroup V]
    [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
    (y : I → ℤ) (v : V) :
    v ∈ QuantumAffine.weightSpace C q V y ↔
      ∀ i, k C q 1 i • v = ((q ^ ((C.d i : ℤ) * y i) : ℂˣ) : ℂ) • v :=
  forall_congr' fun i => by rw [qPow, ← zpow_natCast q (C.d i), ← zpow_mul]

/-- Property. The weight space of weight `y` is the intersection of the eigenspaces of the `k_i`. -/
theorem weightSpace_eq_iInf_eigenspace {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] (y : I → ℤ) :
    QuantumAffine.weightSpace C q V y = ⨅ i,
      Module.End.eigenspace (Algebra.lsmul ℂ ℂ V (k C q 1 i)) ((qPow C q i ^ y i : ℂˣ) : ℂ) := by
  ext v
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  rfl

/-- Property. The generators shift weights by simple roots: `x^±_{j,r}` maps the weight space of
`y` into that of `y ± α_j`. -/
theorem x_smul_mem_weightSpace {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type} [AddCommGroup V]
    [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
    (s : ℤˣ) (j : I) (r : ℤ) {y : I → ℤ} {v : V}
    (hv : v ∈ QuantumAffine.weightSpace C q V y) :
    x C q s j r • v ∈
      QuantumAffine.weightSpace C q V fun i => y i + (s : ℤ) * C.cartan i j := by
  intro i
  rw [← mul_smul, k_mul_x, smul_assoc, mul_smul, hv i, smul_comm (x C q s j r) _ v, smul_smul,
    ← Units.val_mul, ← zpow_add, add_comm]

/-- Property. A module that a weight vector fixed by `c^{1/2}` generates is of type 1; in
particular every highest weight representation is. -/
theorem isTypeOne_of_generator {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] {y : I → ℤ} {v : V}
    (hv : v ∈ QuantumAffine.weightSpace C q V y) (hc : cHalf C q 1 • v = v)
    (hV : Submodule.span (QuantumAffine C q) {v} = ⊤) : QuantumAffine.IsTypeOne C q V := by
  have key : ∀ (u : FreeAlgebra ℂ (Gen I)) (w : V), cHalf C q 1 • w = w →
      w ∈ (⨆ y, QuantumAffine.weightSpace C q V y) → cHalf C q 1 • mk C q u • w = mk C q u • w ∧
        mk C q u • w ∈ ⨆ y, QuantumAffine.weightSpace C q V y := by
    intro u
    induction u using FreeAlgebra.induction with
    | grade0 c =>
      intro w h1 h2
      rw [AlgHom.commutes, algebraMap_smul, smul_comm, h1]
      exact ⟨rfl, Submodule.smul_mem _ c h2⟩
    | grade1 g =>
      intro w h1 h2
      refine ⟨by rw [← mul_smul, cHalf, ← map_mul, mk_eq_of_rel (.inr (.inl ⟨g, rfl, rfl⟩)),
        map_mul, mul_smul]; exact congrArg _ h1, ?_⟩
      refine Submodule.iSup_induction _ (motive := fun w => mk C q (FreeAlgebra.ι ℂ g) • w ∈ _) h2
        (fun y w hw => ?_) (by rw [smul_zero]; exact zero_mem _)
        fun w w' h h' => by rw [smul_add]; exact add_mem h h'
      have comm : (∀ i, Commute (k C q 1 i) (mk C q (FreeAlgebra.ι ℂ g))) →
          mk C q (FreeAlgebra.ι ℂ g) • w ∈ ⨆ y, QuantumAffine.weightSpace C q V y := fun h =>
        Submodule.mem_iSup_of_mem y fun i => by rw [← mul_smul, h i, mul_smul, hw i, smul_comm]
      rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
      · exact Submodule.mem_iSup_of_mem _ (x_smul_mem_weightSpace s i r hw)
      · exact comm fun j => k_mul_h_comm j i r
      · exact comm fun j => (commute_k_of_commute (k_mul_k_comm i j) s).symm
      · have h0 : ∀ j, Commute (k C q 1 j) (cHalf C q 1) := fun j => by
          have := mk_eq_of_rel (C := C) (q := q) (.inr (.inl ⟨.inr (.inr (.inl (1, j))), rfl, rfl⟩))
          rw [map_mul, map_mul] at this
          exact this.symm
        have h1 : ∀ s, cHalf C q s * cHalf C q (-s) = 1 := fun s => by
          rw [cHalf, cHalf, ← map_mul, mk_eq_of_rel (.inl ⟨s, rfl, rfl⟩), map_one]
        rcases Int.units_eq_one_or s with rfl | rfl
        · exact comm h0
        · exact comm fun j =>
            Commute.units_inv_right (u := ⟨cHalf C q 1, cHalf C q (-1), h1 1, h1 (-1)⟩) (h0 j)
    | mul a b ha hb =>
      intro w h1 h2
      rw [map_mul, mul_smul]
      exact ha _ (hb w h1 h2).1 (hb w h1 h2).2
    | add a b ha hb =>
      intro w h1 h2
      rw [map_add, add_smul, smul_add, (ha w h1 h2).1, (hb w h1 h2).1]
      exact ⟨rfl, add_mem (ha w h1 h2).2 (hb w h1 h2).2⟩
  have all : ∀ w : V, cHalf C q 1 • w = w ∧ w ∈ ⨆ y, QuantumAffine.weightSpace C q V y := by
    intro w
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hV ▸ Submodule.mem_top : w ∈ _)
    obtain ⟨u, rfl⟩ := mk_surjective a
    exact key u v hc (Submodule.mem_iSup_of_mem y hv)
  exact ⟨fun w => (all w).1, eq_top_iff.2 fun w _ => (all w).2⟩

section trivial

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- An element acts on the trivial representation by its scalar. -/
theorem trivial_smul (z : QuantumAffine C q) (w : RepModule (trivialEnd C q)) :
    z • w = trivialHom C q z • w := rfl

/-- An element acts on the trivial representation by multiplication in `ℂ`. -/
theorem trivial_smul_of (z : QuantumAffine C q) (w : ℂ) :
    z • RepModule.of (trivialEnd C q) w = RepModule.of (trivialEnd C q) (trivialHom C q z * w) := rfl

/-- The weight space of weight zero of the trivial representation is everything. -/
theorem trivial_weightSpace_zero :
    QuantumAffine.weightSpace C q (RepModule (trivialEnd C q)) 0 = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w i => ?_
  rw [trivial_smul]
  simp [trivialHom, k, freeK, trivialGen]

/-- Example. The trivial representation is of type 1. -/
theorem trivial_isTypeOne : QuantumAffine.IsTypeOne C q (RepModule (trivialEnd C q)) := by
  refine ⟨fun w => ?_, eq_top_iff.2 fun w _ => ?_⟩
  · rw [trivial_smul]
    simp [trivialHom, cHalf, freeC, trivialGen]
  · exact Submodule.mem_iSup_of_mem 0 (by rw [trivial_weightSpace_zero]; trivial)

/-- Value. The character of the trivial representation is `1`. -/
theorem trivial_character (hv : ∀ i, ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1) :
    QuantumAffine.character C q (RepModule (trivialEnd C q)) = AddMonoidAlgebra.single 0 1 := by
  classical
  have hfin : Module.finrank ℂ (RepModule (trivialEnd C q)) = 1 := Module.finrank_self ℂ
  have h0 : ∀ y : I → ℤ, y ≠ 0 →
      QuantumAffine.weightSpace C q (RepModule (trivialEnd C q)) y = ⊥ := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    obtain ⟨w, rfl⟩ := (RepModule.of (trivialEnd C q)).surjective w
    by_contra hne
    have hw0 : w ≠ 0 := fun e => hne (by rw [e, map_zero])
    have := hw i
    rw [trivial_smul_of, ← map_smul] at this
    have h1 := (RepModule.of (trivialEnd C q)).injective this
    rw [smul_eq_mul] at h1
    have h2 := mul_right_cancel₀ hw0 h1
    simp [trivialHom, k, freeK, trivialGen] at h2
    exact hi (zpow_injective (hv i) (by simpa using h2.symm))
  rw [QuantumAffine.character, finsum_eq_single _ 0 fun y hy => by
    rw [h0 y hy, finrank_bot]; simp]
  rw [trivial_weightSpace_zero, finrank_top, hfin]
  simp

/-- Example. The trivial representation is `W^{(i)}_{0,a}`. -/
theorem trivial_isKirillovReshetikhin (i : I) (a : ℂˣ) :
    QuantumAffine.IsKirillovReshetikhin C q (RepModule (trivialEnd C q)) i 0 a := by
  refine ⟨inferInstanceAs (Module.Finite ℂ ℂ), trivial_isTypeOne C q, ?_,
    RepModule.of (trivialEnd C q) 1, (RepModule.of (trivialEnd C q)).map_eq_zero_iff.not.2 one_ne_zero,
    (trivial_isTypeOne C q).1 _, fun j r => ?_, fun j => ?_⟩
  · have : Nontrivial (RepModule (trivialEnd C q)) := inferInstanceAs (Nontrivial ℂ)
    refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun w hw u => ?_⟩
    obtain ⟨w, rfl⟩ := (RepModule.of (trivialEnd C q)).surjective w
    obtain ⟨u, rfl⟩ := (RepModule.of (trivialEnd C q)).surjective u
    refine ⟨algebraMap ℂ (QuantumAffine C q) (u / w), ?_⟩
    simp only [LinearMap.toSpanSingleton_apply, trivial_smul_of, AlgHom.commutes]
    rw [Algebra.algebraMap_self, RingHom.id_apply,
      div_mul_cancel₀ _ fun e => hw (by rw [e, map_zero])]
  · rw [trivial_smul]
    simp [trivialHom, x, freeX, trivialGen]
  · refine ⟨by by_cases hj : j = i <;> simp [hj, krPolynomial], fun _ => 1, fun s n => ?_, ?_, ?_⟩
    · rw [trivial_smul, trivialHom, phi, lift_mk, trivial_freePhi]
      simp [PowerSeries.coeff_one, s.ne_zero]
    · by_cases hj : j = i <;> simp [hj, krPolynomial]
    · by_cases hj : j = i <;> simp [hj, krPolynomial]

/-- Non-example. Two copies of the trivial representation are no `W^{(i)}_{0,a}`, although both
basis vectors are highest ℓ-weight vectors with the empty monomial. -/
theorem trivial_prod_not_isKirillovReshetikhin (i : I) (a : ℂˣ) :
    ¬ QuantumAffine.IsKirillovReshetikhin C q
      (RepModule (trivialEnd C q) × RepModule (trivialEnd C q)) i 0 a := fun h => by
  have := h.2.2.1
  let T := RepModule (trivialEnd C q)
  let N := LinearMap.range (LinearMap.inl (QuantumAffine C q) T T)
  have hmem : ∀ w : T, (w, (0 : T)) ∈ N := fun w => ⟨w, rfl⟩
  rcases eq_bot_or_eq_top N with hN | hN
  · have h1 : (RepModule.of (trivialEnd C q) 1, (0 : T)) ∈ N := hmem _
    rw [hN, Submodule.mem_bot, Prod.ext_iff] at h1
    exact (RepModule.of (trivialEnd C q)).map_eq_zero_iff.not.2 one_ne_zero h1.1
  · have h1 : ((0 : T), RepModule.of (trivialEnd C q) 1) ∈ N := hN ▸ Submodule.mem_top
    obtain ⟨w, hw⟩ := h1
    exact (RepModule.of (trivialEnd C q)).map_eq_zero_iff.not.2 one_ne_zero
      (congrArg Prod.snd hw).symm

/-- Non-example. Where `c^{1/2}` acts as `-1` the module is not of type 1, although it is spanned by
a weight vector. -/
theorem signCentral_not_isTypeOne :
    ¬ QuantumAffine.IsTypeOne C q (RepModule (signCentralEnd C q)) := fun h => by
  have h1 : signCentralHom C q (cHalf C q 1) * (1 : ℂ) = 1 := h.1 (1 : ℂ)
  simp [signCentralHom, cHalf, freeC, signCentralGen] at h1
  norm_num at h1

/-- Non-example. Where the `k_i` act as `-1` and no power of `q_i` is `-1` the module is not of
type 1, although `c^{1/2}` acts as the identity. -/
theorem signWeight_not_isTypeOne (i : I) (hi : ∀ n : ℤ, ((qPow C q i ^ n : ℂˣ) : ℂ) ≠ -1) :
    ¬ QuantumAffine.IsTypeOne C q (RepModule (signWeightEnd C q)) := fun h => by
  have hbot : ∀ y, QuantumAffine.weightSpace C q (RepModule (signWeightEnd C q)) y = ⊥ := fun y =>
    (Submodule.eq_bot_iff _).2 fun w hw => by
      by_contra hne
      have h1 : signWeightHom C q (k C q 1 i) • w = ((qPow C q i ^ y i : ℂˣ) : ℂ) • w := hw i
      refine hi (y i) (smul_left_injective ℂ hne h1.symm |>.trans ?_)
      simp [signWeightHom, k, freeK, signWeightGen]
  have htop := h.2
  simp only [hbot, iSup_bot] at htop
  have : Nontrivial (RepModule (signWeightEnd C q)) := inferInstanceAs (Nontrivial ℂ)
  exact bot_ne_top htop

/-- Value. The character of two copies of the trivial representation is `2`: weights are counted
with the dimensions of their spaces. -/
theorem trivial_sum_character (hv : ∀ i, ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1) :
    QuantumAffine.character C q
        (RepModule ((Algebra.lsmul ℂ ℂ (Fin 2 → ℂ)).comp (trivialHom C q))) =
      AddMonoidAlgebra.single 0 2 := by
  classical
  set V := RepModule ((Algebra.lsmul ℂ ℂ (Fin 2 → ℂ)).comp (trivialHom C q))
  have hk : ∀ (i : I) (w : V), k C q 1 i • w = w := fun i w => by
    change trivialHom C q (k C q 1 i) • w = w
    simp [trivialHom, k, freeK, trivialGen]
  have htop : QuantumAffine.weightSpace C q V 0 = ⊤ :=
    Submodule.eq_top_iff'.2 fun w i => by simp [hk]
  have hbot : ∀ y : I → ℤ, y ≠ 0 → QuantumAffine.weightSpace C q V y = ⊥ := fun y hy => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    by_contra hne
    have h1 : (1 : ℂ) • w = ((qPow C q i ^ y i : ℂˣ) : ℂ) • w := by rw [one_smul, ← hw i, hk]
    exact hi (zpow_injective (hv i) (by simpa using (smul_left_injective ℂ hne h1).symm))
  rw [QuantumAffine.character, finsum_eq_single _ 0 fun y hy => by
    rw [hbot y hy, finrank_bot]; simp, htop, finrank_top,
    show Module.finrank ℂ V = 2 from Module.finrank_fin_fun ℂ]
  norm_num

/-- Non-example. The zero polynomials are no ℓ-weight: their constant terms are not `1`. -/
theorem zero_polynomial_not_highest (i : I) :
    ¬ QuantumAffine.IsHighestLWeightVector C q (RepModule (trivialEnd C q)) (fun _ => 0)
      (RepModule.of (trivialEnd C q) 1) :=
  fun h => by simpa using (h.2.2.2 i).1

/-- Non-example. The line with `c^{1/2} = -1` is no Kirillov–Reshetikhin module: those are of
type 1. -/
theorem signCentral_not_isKirillovReshetikhin (i : I) (a : ℂˣ) :
    ¬ QuantumAffine.IsKirillovReshetikhin C q (RepModule (signCentralEnd C q)) i 0 a := fun h =>
  signCentral_not_isTypeOne C q h.2.1

/-- Non-example. Where `c^{1/2}` acts as `-1` no vector is a highest ℓ-weight vector. -/
theorem signCentral_not_highest (P : I → ℂ[X]) (w : RepModule (signCentralEnd C q)) :
    ¬ QuantumAffine.IsHighestLWeightVector C q (RepModule (signCentralEnd C q)) P w := fun h => by
  have h1 : signCentralHom C q (cHalf C q 1) * (show ℂ from w) = w := h.2.1
  simp [signCentralHom, cHalf, freeC, signCentralGen] at h1
  have h0 : ∀ z : ℂ, -1 * z = z → z = 0 := fun z hz => by linear_combination (-1 / 2 : ℂ) * hz
  exact h.1 (h0 _ h1)

/-- Non-example. The zero vector is no highest ℓ-weight vector. -/
theorem zero_not_highest :
    ¬ QuantumAffine.IsHighestLWeightVector C q (RepModule (trivialEnd C q)) (fun _ => 1) 0 :=
  fun h => h.1 rfl

end trivial

/-- Value. The Kirillov–Reshetikhin polynomials of the strings of length `1` and `2`. -/
theorem krPolynomial_values {I : Type} (C : CartanDatum I) (q : ℂˣ) (i : I) (a : ℂˣ) :
    krPolynomial C q i 1 a = 1 - Polynomial.C (a : ℂ) * X ∧
      krPolynomial C q i 2 a = (1 - Polynomial.C (a : ℂ) * X) *
        (1 - Polynomial.C ((a : ℂ) * ((q ^ C.d i : ℂˣ) : ℂ) ^ 2) * X) := by
  refine ⟨by simp [krPolynomial], ?_⟩
  simp [krPolynomial, qPow, Finset.prod_range_succ]

/-- Value. The highest ℓ-weight of `W^{(i)}_{2,a}` is `Y_{i,a} Y_{i,a q_i²}`: the polynomial at
`i` is `(1 - a u) (1 - a q_i² u)` and is `1` at the other nodes. -/
theorem isKirillovReshetikhin_two {I : Type} [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] (i : I) (a : ℂˣ)
    (h : QuantumAffine.IsKirillovReshetikhin C q V i 2 a) :
    ∃ v : V, QuantumAffine.IsHighestLWeightVector C q V
      (fun j => if j = i then (1 - Polynomial.C (a : ℂ) * X) *
        (1 - Polynomial.C ((a : ℂ) * ((q ^ C.d i : ℂˣ) : ℂ) ^ 2) * X) else 1) v := by
  obtain ⟨-, -, -, v, hv⟩ := h
  refine ⟨v, ?_⟩
  simp only [← (krPolynomial_values C q i a).2]
  convert hv

section evaluation

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ)
  (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- An element acts on the evaluation module by its matrix. -/
theorem eval_smul_of (z : QuantumAffine C q) (w : Fin 2 → ℂ) :
    z • RepModule.of (evalEnd C q a hv) w =
      RepModule.of (evalEnd C q a hv) ((evalRep C q a hv z).mulVec w) := rfl

/-- The action of the generator `k`. -/
theorem eval_k (w : Fin 2 → ℂ) :
    (evalRep C q a hv (k C q 1 0)).mulVec w =
      ![(qPow C q 0 : ℂ) * w 0, ((qPow C q 0)⁻¹ : ℂˣ) * w 1] := by
  funext j
  fin_cases j <;>
    simp [evalRep, k, freeK, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The weight spaces: the first vector has weight `1`, the second `-1`. -/
theorem eval_mem_weightSpace (w : Fin 2 → ℂ) (y : Fin 1 → ℤ) :
    (RepModule.of (evalEnd C q a hv) w) ∈ QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) y ↔
      ![(qPow C q 0 : ℂ) * w 0, ((qPow C q 0)⁻¹ : ℂˣ) * w 1] =
        ((qPow C q 0 ^ y 0 : ℂˣ) : ℂ) • w := by
  constructor
  · intro h
    rw [← eval_k C q a hv w]
    have h0 := h 0
    rw [eval_smul_of, ← map_smul] at h0
    exact (RepModule.of (evalEnd C q a hv)).injective h0
  · intro h i
    rw [Fin.eq_zero i, eval_smul_of, eval_k, h, map_smul]

/-- Example. The evaluation module is of type 1. -/
theorem eval_isTypeOne : QuantumAffine.IsTypeOne C q (RepModule (evalEnd C q a hv)) := by
  refine ⟨fun w => ?_, eq_top_iff.2 fun w _ => ?_⟩
  · obtain ⟨w, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
    rw [eval_smul_of]
    simp [evalRep, cHalf, freeC, evalGen]
  · obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
    have hw : u = ![u 0, 0] + ![0, u 1] := by funext j; fin_cases j <;> simp
    rw [hw, map_add]
    refine add_mem (Submodule.mem_iSup_of_mem (fun _ => 1) ?_)
      (Submodule.mem_iSup_of_mem (fun _ => -1) ?_) <;>
    · rw [eval_mem_weightSpace]
      funext j; fin_cases j <;> simp

/-- Value. The highest vector of the evaluation module has weight `1`. -/
theorem eval_first_mem_weightSpace :
    RepModule.of (evalEnd C q a hv) ![1, 0] ∈
      QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) fun _ => 1 := by
  rw [eval_mem_weightSpace]
  funext j
  fin_cases j <;> simp

/-- The dimensions of the weight spaces of the evaluation module. -/
theorem eval_finrank_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → qPow C q 0 ^ n ≠ 1) (y : Fin 1 → ℤ) :
    Module.finrank ℂ (QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) y) =
      if y 0 = 1 ∨ y 0 = -1 then 1 else 0 := by
  have key : ∀ w : Fin 2 → ℂ,
      RepModule.of (evalEnd C q a hv) w ∈ QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) y ↔
        (w 0 ≠ 0 → y 0 = 1) ∧ (w 1 ≠ 0 → y 0 = -1) := by
    intro w
    rw [eval_mem_weightSpace]
    constructor
    · intro h
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · have e := congrFun h 0
        simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at e
        exact zpow_injective hq (by rw [zpow_one]; exact (mul_right_cancel₀ h0 e).symm)
      · have e := congrFun h 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at e
        exact zpow_injective hq (by rw [zpow_neg_one]; exact (mul_right_cancel₀ h1 e).symm)
    · rintro ⟨h0, h1⟩
      funext j
      fin_cases j
      · by_cases h : w 0 = 0
        · simp [h]
        · simp [h0 h]
      · by_cases h : w 1 = 0
        · simp [h]
        · simp [h1 h]
  have line : ∀ j : Fin 2, (∀ w : Fin 2 → ℂ,
      RepModule.of (evalEnd C q a hv) w ∈ QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) y ↔
        ∀ j', j' ≠ j → w j' = 0) →
      Module.finrank ℂ (QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) y) = 1 := by
    intro j hj
    have : QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) y =
        ℂ ∙ RepModule.of (evalEnd C q a hv) (Pi.single j 1) := by
      refine le_antisymm (fun w hw => ?_) ?_
      · obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
        rw [hj] at hw
        refine Submodule.mem_span_singleton.2 ⟨u j, ?_⟩
        rw [← map_smul]
        congr 1
        funext j'
        by_cases h : j' = j
        · subst h; simp
        · simp [h, hw j' h]
      · rw [Submodule.span_singleton_le_iff_mem, hj]
        intro j' h
        simp [h]
    rw [this]
    exact finrank_span_singleton (by simp)
  by_cases h1 : y 0 = 1
  · rw [if_pos (Or.inl h1)]
    refine line 0 fun w => ?_
    rw [key]
    simp [Fin.forall_fin_two, h1]
  · by_cases h2 : y 0 = -1
    · rw [if_pos (Or.inr h2)]
      refine line 1 fun w => ?_
      rw [key]
      simp [Fin.forall_fin_two, h2]
    · rw [if_neg (by simp [h1, h2])]
      have : QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) y = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
        obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
        rw [key] at hw
        have : u = 0 := by
          funext j; fin_cases j
          · exact not_not.1 fun h => h1 (hw.1 h)
          · exact not_not.1 fun h => h2 (hw.2 h)
        simp [this]
      rw [this, finrank_bot]

/-- Value. The character of the evaluation module is `e^1 + e^{-1}`. -/
theorem eval_character (hq : ∀ n : ℕ, n ≠ 0 → qPow C q 0 ^ n ≠ 1) :
    QuantumAffine.character C q (RepModule (evalEnd C q a hv)) =
      AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => -1) 1 := by
  classical
  rw [QuantumAffine.character, finsum_eq_finsetSum_of_support_subset _
    (s := {fun _ => (1 : ℤ), fun _ => -1}) ?_]
  · rw [Finset.sum_pair (fun h => by simpa using congrFun h 0)]
    simp [eval_finrank_weightSpace C q a hv hq]
  · intro y hy
    simp only [Function.mem_support, eval_finrank_weightSpace C q a hv hq y] at hy
    by_cases h : y 0 = 1 ∨ y 0 = -1
    · rcases h with h | h <;> simp [funext_iff, Fin.forall_fin_one, h]
    · simp [h] at hy

/-- The action of `φ^s_{0, s n}` on the first basis vector. -/
theorem eval_phi (s : ℤˣ) (n : ℕ) :
    phi C q s 0 ((s : ℤ) * n) • RepModule.of (evalEnd C q a hv) ![1, 0] =
      (if n = 0 then ((qPow C q 0 ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) *
          ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ n) • RepModule.of (evalEnd C q a hv) ![1, 0] := by
  rw [RepModule.smul_of, ← map_smul]
  congr 1
  rw [evalEnd_apply, evalRep, phi, lift_mk, eval_freePhi,
    if_neg (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, if_true]
    funext j
    fin_cases j <;> simp [evalGen, Matrix.mulVec_diagonal]
  · rw [if_neg (mul_ne_zero s.ne_zero (by simpa using hn)), if_neg hn]
    funext j
    fin_cases j <;>
      simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal, zpow_mul, zpow_natCast]

/-- Example. The first basis vector is a highest ℓ-weight vector of polynomial
`1 - a v⁻¹ u`: the monomial `Y_{a v⁻¹}`. -/
theorem eval_isHighestLWeightVector (i : Fin 1) :
    QuantumAffine.IsHighestLWeightVector C q (RepModule (evalEnd C q a hv))
      (fun j => if j = i then krPolynomial C q i 1 (a * (qPow C q 0)⁻¹) else 1)
      (RepModule.of (evalEnd C q a hv) ![1, 0]) := by
  obtain rfl := Fin.eq_zero i
  refine ⟨?_, (eval_isTypeOne C q a hv).1 _, fun j r => ?_, fun j => ?_⟩
  · intro h
    have := congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from h) 0
    simp at this
  · rw [Fin.eq_zero j, RepModule.smul_of]
    have : evalEnd C q a hv (x C q 1 0 r) ![1, 0] = 0 := by
      rw [evalEnd_apply]
      funext p
      fin_cases p <;> simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this, map_zero]
  · rw [Fin.eq_zero j]
    set v := qPow C q 0 with hvdef
    have hP : krPolynomial C q 0 1 (a * v⁻¹) = 1 - Polynomial.C ((a : ℂ) * (v : ℂ)⁻¹) * X := by
      simp [krPolynomial]
    simp only [if_true, hP]
    obtain ⟨h1, h2⟩ := linear_series v a
    exact ⟨by simp, fun s => PowerSeries.mk fun n => if n = 0 then ((v ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((v : ℂ) - (v⁻¹ : ℂˣ)) * ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ n,
      fun s n => by rw [eval_phi, PowerSeries.coeff_mk], h1, h2⟩

/-- Example. The evaluation module is `W_{1, a v⁻¹}`. -/
theorem eval_isKirillovReshetikhin :
    QuantumAffine.IsKirillovReshetikhin C q (RepModule (evalEnd C q a hv)) 0 1 (a * (qPow C q 0)⁻¹) := by
  refine ⟨inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)), eval_isTypeOne C q a hv, ?_,
    _, by convert eval_isHighestLWeightVector C q a hv 0⟩
  have : Nontrivial (RepModule (evalEnd C q a hv)) := inferInstanceAs (Nontrivial (Fin 2 → ℂ))
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun w hw u => ?_⟩
  obtain ⟨w, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
  obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective u
  simp only [LinearMap.toSpanSingleton_apply, RepModule.smul_of, evalEnd_apply]
  have hE := fun z => (evalRep C q a hv).map_mul (x C q 1 0 0) z
  set E := x C q 1 0 0
  set F := x C q (-1) 0 0
  have hA : ∀ w : Fin 2 → ℂ, (evalRep C q a hv E).mulVec w = ![w 1, 0] ∧
      (evalRep C q a hv F).mulVec w = ![0, w 0] ∧
      (evalRep C q a hv (E * F)).mulVec w = ![w 0, 0] := by
    intro w
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
      simp [E, F, evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply]
  obtain ⟨z, hz⟩ : ∃ z, (evalRep C q a hv z).mulVec w = ![1, 0] := by
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := fun h1 => hw (by
        rw [show w = 0 from funext fun j => by fin_cases j <;> assumption, map_zero])
      exact ⟨(w 1)⁻¹ • E, by rw [map_smul, Matrix.smul_mulVec, (hA w).1]; simp [h1]⟩
    · exact ⟨(w 0)⁻¹ • (E * F), by rw [map_smul, Matrix.smul_mulVec, (hA w).2.2]; simp [h0]⟩
  refine ⟨(u 0 • (1 : QuantumAffine C q) + u 1 • F) * z, ?_⟩
  congr 1
  rw [map_mul, ← Matrix.mulVec_mulVec, hz, map_add, map_smul, map_smul, map_one, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, (hA _).2.1]
  funext j
  fin_cases j <;> simp

/-- A vector killed by `x^+_0` is a multiple of the first basis vector. -/
theorem eval_second_eq_zero {w : Fin 2 → ℂ}
    (h : x C q 1 0 0 • RepModule.of (evalEnd C q a hv) w = 0) : w 1 = 0 := by
  rw [RepModule.smul_of, evalEnd_apply] at h
  have := congrFun (show (evalRep C q a hv (x C q 1 0 0)).mulVec w = 0 from h) 0
  simpa [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this

/-- Non-example. The second basis vector is no highest ℓ-weight vector. -/
theorem eval_second_not_highest (P : Fin 1 → ℂ[X]) :
    ¬ QuantumAffine.IsHighestLWeightVector C q (RepModule (evalEnd C q a hv)) P (RepModule.of (evalEnd C q a hv) ![0, 1]) :=
  fun h => one_ne_zero (α := ℂ) (by simpa using eval_second_eq_zero C q a hv (h.2.2.1 0 0))

/-- Non-example. The evaluation module is neither `W_0` nor `W_2` nor a `W_1` with another
parameter. -/
theorem eval_not_isKirillovReshetikhin (b : ℂˣ) :
    ¬ QuantumAffine.IsKirillovReshetikhin C q (RepModule (evalEnd C q a hv)) 0 0 b ∧
      ¬ QuantumAffine.IsKirillovReshetikhin C q (RepModule (evalEnd C q a hv)) 0 2 b ∧
      (QuantumAffine.IsKirillovReshetikhin C q (RepModule (evalEnd C q a hv)) 0 1 b → b = a * (qPow C q 0)⁻¹) := by
  have key : ∀ (m : ℕ) (b : ℂˣ), QuantumAffine.IsKirillovReshetikhin C q (RepModule (evalEnd C q a hv)) 0 m b →
      ∃ Ψ : PowerSeries ℂ, PowerSeries.coeff 0 Ψ = (qPow C q 0 : ℂ) ∧
        PowerSeries.coeff 1 Ψ = ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * (a : ℂ) ∧
        Ψ * (((krPolynomial C q 0 m b).comp (Polynomial.C (qPow C q 0 : ℂ) * X) : ℂ[X]) :
            PowerSeries ℂ) =
          ((Polynomial.C ((qPow C q 0 : ℂ) ^ (krPolynomial C q 0 m b).natDegree) *
            (krPolynomial C q 0 m b).comp (Polynomial.C (((qPow C q 0)⁻¹ : ℂˣ) : ℂ) * X) : ℂ[X]) :
            PowerSeries ℂ) := by
    rintro m b ⟨-, -, -, w, hw0, -, hx, hpsi⟩
    obtain ⟨w, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
    have h1 : w 1 = 0 := eval_second_eq_zero C q a hv (hx 0 0)
    have h0 : w 0 ≠ 0 := fun h0 => hw0 (by
      rw [show w = 0 from funext fun j => by fin_cases j <;> assumption, map_zero])
    obtain ⟨-, Ψ, hΨ, e1, -⟩ := hpsi 0
    have he : RepModule.of (evalEnd C q a hv) w = w 0 • RepModule.of (evalEnd C q a hv) ![1, 0] := by
      rw [← map_smul]; congr 1; funext j; fin_cases j <;> simp [h1]
    have hc : ∀ n : ℕ, PowerSeries.coeff n (Ψ 1) =
        if n = 0 then (qPow C q 0 : ℂ)
        else ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * (a : ℂ) ^ n := by
      intro n
      have h := hΨ 1 n
      rw [he, smul_comm, eval_phi C q a hv 1 n, smul_smul, smul_smul, ← map_smul, ← map_smul] at h
      have := congrFun ((RepModule.of (evalEnd C q a hv)).injective h) 0
      simp at this
      split_ifs at this ⊢ with hn
      · rw [mul_comm (w 0)] at this
        exact (mul_right_cancel₀ h0 this).symm
      · rw [mul_comm (w 0)] at this
        simpa using (mul_right_cancel₀ h0 this).symm
    refine ⟨Ψ 1, by simpa using hc 0, by simpa using hc 1, ?_⟩
    simpa using e1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨Ψ, c0, c1, e⟩ := key 0 b h
    have := congrArg (PowerSeries.coeff 0) e
    simp [krPolynomial] at this
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, c0] at this
    exact hv (by simp [Units.val_inv_eq_inv_val, this])
  · obtain ⟨Ψ, c0, c1, e⟩ := key 2 b h
    have hlin : ∀ z : ℂ, z ≠ 0 → (1 - Polynomial.C z * X : ℂ[X]).natDegree = 1 := fun z hz => by
      rw [show (1 : ℂ[X]) - Polynomial.C z * X = Polynomial.C (-z) * X + Polynomial.C 1 by simp; ring,
        Polynomial.natDegree_linear (neg_ne_zero.2 hz)]
    have hne : ∀ z : ℂ, (1 - Polynomial.C z * X : ℂ[X]) ≠ 0 := fun z h0 => by
      simpa using congrArg (fun p : ℂ[X] => p.coeff 0) h0
    have hd : (krPolynomial C q 0 2 b).natDegree = 2 := by
      simp only [krPolynomial, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rw [Polynomial.natDegree_mul (hne _) (hne _), hlin _ (Units.ne_zero _), hlin _ (Units.ne_zero _)]
    have := congrArg (PowerSeries.coeff 0) e
    rw [hd] at this
    simp [krPolynomial, Finset.prod_range_succ, sub_comp, mul_comp] at this
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, c0] at this
    refine hv ?_
    have h1 : (qPow C q 0 : ℂ) = 1 :=
      mul_left_cancel₀ (qPow C q 0).ne_zero (by rw [mul_one, ← pow_two]; exact this.symm)
    simp [Units.val_inv_eq_inv_val, h1]
  · obtain ⟨Ψ, c0, c1, e⟩ := key 1 b h
    have hd : (krPolynomial C q 0 1 b).natDegree = 1 := by
      rw [show krPolynomial C q 0 1 b = Polynomial.C (-(b : ℂ)) * X + Polynomial.C 1 by
        simp [krPolynomial]; ring, Polynomial.natDegree_linear (by simp)]
    have := congrArg (PowerSeries.coeff 1) e
    rw [hd] at this
    simp [krPolynomial, sub_comp, mul_sub, PowerSeries.coeff_succ_mul_X, ← mul_assoc] at this
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, c0, c1] at this
    refine Units.ext ?_
    push_cast
    simp only [Units.val_inv_eq_inv_val] at this ⊢
    apply mul_left_cancel₀ (a := (qPow C q 0 : ℂ) * ((qPow C q 0 : ℂ) - (qPow C q 0 : ℂ)⁻¹))
      (mul_ne_zero (qPow C q 0).ne_zero (by simpa using hv))
    field_simp at this ⊢
    linear_combination -this

end evaluation

section vector

variable {q : ℂˣ} (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- Value. The character of the vector module of quantum affine `sl(3)` is
`e^{(1,0)} + e^{(-1,1)} + e^{(0,-1)}`: the three weights are not closed under negation. -/
theorem vector_character (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    QuantumAffine.character (CartanDatum.typeA 2) q (RepModule (slThreeEnd a hv)) =
      AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![-1, 1] 1 +
        AddMonoidAlgebra.single ![0, -1] 1 := by
  rw [QuantumAffine.character, slThree_finsum a hv hq _ (fun y u => Iff.rfl)
    (fun y d => AddMonoidAlgebra.single y (d : ℤ)) (fun y => by simp)]
  simp

/-- Example. The vector module is of type 1. -/
theorem vector_isTypeOne :
    QuantumAffine.IsTypeOne (CartanDatum.typeA 2) q (RepModule (slThreeEnd a hv)) := by
  refine ⟨slThree_cHalf_smul a hv, eq_top_iff.2 fun u _ => ?_⟩
  obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u
  rw [← Finset.univ_sum_single w, map_sum]
  exact sum_mem fun p _ => Submodule.mem_iSup_of_mem (fun i => slThreeWeight i p)
    fun i => slThree_k_single a hv i p (w p)

/-- Example. The vector module is the fundamental module `W^{(0)}_{1, a q⁻¹}` of the first node:
its polynomial at the other node is `1`. -/
theorem vector_isKirillovReshetikhin :
    QuantumAffine.IsKirillovReshetikhin (CartanDatum.typeA 2) q (RepModule (slThreeEnd a hv)) 0 1
      (a * q⁻¹) := by
  refine ⟨inferInstanceAs (Module.Finite ℂ (Fin 3 → ℂ)), vector_isTypeOne a hv,
    slThree_isSimpleModule a hv, RepModule.of (slThreeEnd a hv) (Pi.single 0 1), by simp,
    slThree_cHalf_smul a hv _,
    slThree_x_first a hv, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := linear_series q a
  rw [qPow_typeA_two]
  refine ⟨by fin_cases i <;> simp [krPolynomial], fun s => PowerSeries.mk fun n =>
    if i = 0 then
      (if n = 0 then ((q ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((q : ℂ) - (q⁻¹ : ℂˣ)) * ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ n)
      else if n = 0 then 1 else 0,
    fun s n => by rw [slThree_phi_first_series, PowerSeries.coeff_mk], ?_⟩
  fin_cases i
  · simpa [krPolynomial, qPow_typeA_two] using And.intro h1 h2
  · have he : (PowerSeries.mk fun n : ℕ => if n = 0 then (1 : ℂ) else 0) = 1 :=
      PowerSeries.ext fun n => by simp [PowerSeries.coeff_one]
    simp [he]

/-- Non-example. The vector module is no `W^{(1)}_{0,b}`: the highest weight also has to vanish at
the nodes other than the chosen one. -/
theorem vector_not_isKirillovReshetikhin (b : ℂˣ) :
    ¬ QuantumAffine.IsKirillovReshetikhin (CartanDatum.typeA 2) q (RepModule (slThreeEnd a hv))
      1 0 b := by
  rintro ⟨-, -, -, u, hu, -, hx, hpsi⟩
  obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u
  have he := slThree_eq_smul_first a hv fun i => hx i 0
  obtain ⟨-, Ψ, hΨ, e, -⟩ := hpsi 0
  have hc := hΨ 1 0
  rw [he, smul_comm, slThree_phi_first_series, smul_smul, smul_smul] at hc
  have h0 := mul_right_cancel₀ (fun h0 => hu (by rw [he, h0, zero_smul]))
    ((mul_comm _ _).trans (smul_left_injective ℂ (by simp) hc))
  have hc0 := congrArg (PowerSeries.coeff 0) e
  simp at hc0 h0
  rw [← h0] at hc0
  exact hv (by simp [hc0])

end vector

section weightOf

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- Property. A highest ℓ-weight has `Φ^+_{i,0} Φ^-_{i,0} = 1`, and `Φ^±_{i,n}` vanishes for
`± n < 0`. -/
theorem highestLWeight_constraints {Φ : ℤˣ → I → ℤ → ℂ} {v : V}
    (h : QuantumAffine.IsHighestLWeightVectorOf C q V Φ v) (i : I) :
    Φ 1 i 0 * Φ (-1) i 0 = 1 ∧ ∀ (s : ℤˣ) (n : ℤ), (s : ℤ) * n < 0 → Φ s i n = 0 := by
  obtain ⟨hv, -, -, hΦ⟩ := h
  refine ⟨smul_left_injective ℂ hv ?_, fun s n hn => smul_left_injective ℂ hv ?_⟩
  · change (Φ 1 i 0 * Φ (-1) i 0) • v = (1 : ℂ) • v
    rw [mul_comm, mul_smul, one_smul, ← hΦ 1, smul_comm, ← hΦ (-1), ← mul_smul, phi_zero,
      phi_zero, k_mul_k_neg, one_smul]
  · change Φ s i n • v = (0 : ℂ) • v
    rw [← hΦ, zero_smul, show phi C q s i n = 0 by simp [phi, freePhi, not_le.2 hn], zero_smul]

/-- Property. The highest ℓ-weight vectors with polynomials `P` are those of a highest ℓ-weight
whose series, on each side, times `P_i (q_i u)` is `q_i ^ deg P_i * P_i (u / q_i)`. -/
theorem isHighestLWeightVector_iff_weight (P : I → ℂ[X]) (v : V) :
    QuantumAffine.IsHighestLWeightVector C q V P v ↔
      ∃ Φ, QuantumAffine.IsHighestLWeightVectorOf C q V Φ v ∧ ∀ i, (P i).coeff 0 = 1 ∧
        PowerSeries.mk (fun n => Φ 1 i n) *
            (((P i).comp (Polynomial.C (qPow C q i : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) =
          ((Polynomial.C ((qPow C q i : ℂ) ^ (P i).natDegree) *
            (P i).comp (Polynomial.C (((qPow C q i)⁻¹ : ℂˣ) : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) ∧
        PowerSeries.mk (fun n => Φ (-1) i (-(n : ℤ))) *
            ((((P i).comp (Polynomial.C (qPow C q i : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ) =
          ((Polynomial.C ((qPow C q i : ℂ) ^ (P i).natDegree) *
            ((P i).comp (Polynomial.C (((qPow C q i)⁻¹ : ℂˣ) : ℂ) * X)).reverse : ℂ[X]) :
              PowerSeries ℂ) := by
  constructor
  · rintro ⟨hv, hc, hx, h⟩
    choose h0 Ψ hΨ h1 h2 using h
    refine ⟨fun s i n =>
      if 0 ≤ (s : ℤ) * n then PowerSeries.coeff ((s : ℤ) * n).toNat (Ψ i s) else 0,
      ⟨hv, hc, hx, fun s i n => ?_⟩, fun i => ⟨h0 i, ?_, ?_⟩⟩
    · by_cases hn : 0 ≤ (s : ℤ) * n
      · simp only [if_pos hn]
        rw [← hΨ i s ((s : ℤ) * n).toNat, Int.toNat_of_nonneg hn, ← mul_assoc,
          show (s : ℤ) * (s : ℤ) = 1 by rw [← Units.val_mul, Int.units_mul_self, Units.val_one],
          one_mul]
      · simp only [if_neg hn]
        rw [zero_smul, show phi C q s i n = 0 by simp [phi, freePhi, hn], zero_smul]
    · convert h1 i using 2
      ext n
      simp
    · convert h2 i using 2
      ext n
      simp
  · rintro ⟨Φ, ⟨hv, hc, hx, hΦ⟩, h⟩
    refine ⟨hv, hc, hx, fun i => ⟨(h i).1,
      fun s => PowerSeries.mk fun n => Φ s i ((s : ℤ) * n), fun s n => by
        rw [hΦ, PowerSeries.coeff_mk], ?_, ?_⟩⟩
    · simpa using (h i).2.1
    · simpa using (h i).2.2

/-- Example. A highest ℓ-weight vector with polynomials has a highest ℓ-weight. -/
theorem exists_weight_of_polynomials {P : I → ℂ[X]} {v : V}
    (h : QuantumAffine.IsHighestLWeightVector C q V P v) :
    ∃ Φ, QuantumAffine.IsHighestLWeightVectorOf C q V Φ v :=
  ((isHighestLWeightVector_iff_weight P v).1 h).imp fun _ hΦ => hΦ.1

/-- Property. The spectral shift `τ_a` moves the roots: if `g` identifies `W` with `V` acted on
through an endomorphism that fixes `c^{1/2}` and multiplies `x^+_{i,r}` and `φ^±_{i,r}` by `a ^ r`,
then the polynomials of a highest ℓ-weight vector of `V` are evaluated at `a u` on `W`. -/
theorem isHighestLWeightVector_pullBack {W : Type} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] (g : W ≃ₗ[ℂ] V)
    (τ : QuantumAffine C q →ₐ[ℂ] QuantumAffine C q) (a : ℂˣ)
    (hg : ∀ z w, g (z • w) = τ z • g w) (hc : τ (cHalf C q 1) = cHalf C q 1)
    (hx : ∀ i r, τ (x C q 1 i r) = ((a ^ r : ℂˣ) : ℂ) • x C q 1 i r)
    (hφ : ∀ s i r, τ (phi C q s i r) = ((a ^ r : ℂˣ) : ℂ) • phi C q s i r)
    {P : I → ℂ[X]} {v : V} (h : QuantumAffine.IsHighestLWeightVector C q V P v) :
    QuantumAffine.IsHighestLWeightVector C q W
      (fun i => (P i).comp (Polynomial.C (a : ℂ) * X)) (g.symm v) :=
  isHighestLWeightVector_of_spectralShift g.toLinearMap g.injective a
    (fun w => by rw [LinearEquiv.coe_coe, hg, hc])
    (fun i r w => by rw [LinearEquiv.coe_coe, hg, hx, smul_assoc])
    (fun s i r w => by rw [LinearEquiv.coe_coe, hg, hφ, smul_assoc])
    (by rwa [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])

end weightOf

/-- Property. For `q` not a root of unity the constant term `1` makes the polynomials of a highest
ℓ-weight vector unique. -/
theorem polynomials_unique {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] (hq : ¬ IsOfFinOrder q) {P Q : I → ℂ[X]} {v : V}
    (hP : QuantumAffine.IsHighestLWeightVector C q V P v)
    (hQ : QuantumAffine.IsHighestLWeightVector C q V Q v) : P = Q := by
  funext i
  have key : ∀ {R : I → ℂ[X]}, QuantumAffine.IsHighestLWeightVector C q V R v →
      ∃ S : ℂ[X], S.Monic ∧ S.coeff 0 ≠ 0 ∧ R i = frPolynomial C q i (Polynomial.C (S.coeff 0)⁻¹ * S) := by
    intro R hR
    obtain ⟨S, hS, hS0, h⟩ := exists_monic_of_coeff_zero_eq_one
      (P := (R i).comp (Polynomial.C (qPow C q i : ℂ) * X))
      (by simpa [comp_C_mul_X_coeff] using (hR.2.2.2 i).1)
    refine ⟨S, hS, hS0, ?_⟩
    rw [← h]
    simp [frPolynomial, comp_assoc, ← mul_assoc, ← map_mul]
  obtain ⟨R, hR, hR0, hRP⟩ := key hP
  obtain ⟨S, hS, hS0, hSQ⟩ := key hQ
  obtain ⟨-, Ψ, hΨ, h1, -⟩ := hP.2.2.2 i
  obtain ⟨-, Φ, hΦ, h2, -⟩ := hQ.2.2.2 i
  have he : Φ 1 = Ψ 1 := PowerSeries.ext fun n => smul_left_injective ℂ hP.1 <| by
    change _ • v = _ • v
    rw [← hΦ, hΨ]
  rw [hRP, (frPolynomial_series_iff i hR0 _).2.1] at h1
  rw [hSQ, he, (frPolynomial_series_iff i hS0 _).2.1] at h2
  rw [hRP, hSQ, QuantumLoop.monic_drinfeld_unique (qPow C q i).ne_zero (qPow_pow_ne_one hq i) hR
    hS hR0 hS0 h1 h2]

section weightOfExamples

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- Non-example. The zero vector and the vectors on which `c^{1/2}` acts as `-1` have no highest
ℓ-weight. -/
theorem not_highest_weightOf :
    (∀ Φ, ¬ QuantumAffine.IsHighestLWeightVectorOf C q (RepModule (trivialEnd C q)) Φ 0) ∧
      ∀ Φ w, ¬ QuantumAffine.IsHighestLWeightVectorOf C q (RepModule (signCentralEnd C q)) Φ w := by
  refine ⟨fun Φ h => h.1 rfl, fun Φ w h => ?_⟩
  have h1 : signCentralHom C q (cHalf C q 1) * (show ℂ from w) = w := h.2.1
  simp [signCentralHom, cHalf, freeC, signCentralGen] at h1
  have h0 : ∀ z : ℂ, -1 * z = z → z = 0 := fun z hz => by linear_combination (-1 / 2 : ℂ) * hz
  exact h.1 (h0 _ h1)

variable (C₁ : CartanDatum (Fin 1)) (a : ℂˣ)
  (hv : (qPow C₁ q 0 : ℂ) - ((qPow C₁ q 0)⁻¹ : ℂˣ) ≠ 0)

/-- Value. The ℓ-weight of the first basis vector of the evaluation module: `φ^±_0` is `v^{±1}`
and `φ^±_{±n}` is `± (v - v⁻¹) a^{±n}`. -/
theorem eval_weightOf :
    ∃ Φ, QuantumAffine.IsHighestLWeightVectorOf C₁ q (RepModule (evalEnd C₁ q a hv)) Φ
        (RepModule.of (evalEnd C₁ q a hv) ![1, 0]) ∧
      Φ 1 0 0 = (qPow C₁ q 0 : ℂ) ∧
      Φ 1 0 1 = ((qPow C₁ q 0 : ℂ) - ((qPow C₁ q 0)⁻¹ : ℂˣ)) * (a : ℂ) := by
  obtain ⟨Φ, hΦ⟩ :=
    exists_weight_of_polynomials (eval_isHighestLWeightVector C₁ q a hv 0)
  refine ⟨Φ, hΦ, smul_left_injective ℂ hΦ.1 ?_, smul_left_injective ℂ hΦ.1 ?_⟩
  · simpa [← hΦ.2.2.2] using eval_phi C₁ q a hv 1 0
  · simpa [← hΦ.2.2.2] using eval_phi C₁ q a hv 1 1

/-- Non-example. The second basis vector of the evaluation module has no highest ℓ-weight. -/
theorem eval_second_not_weightOf (Φ : ℤˣ → Fin 1 → ℤ → ℂ) :
    ¬ QuantumAffine.IsHighestLWeightVectorOf C₁ q (RepModule (evalEnd C₁ q a hv)) Φ
      (RepModule.of (evalEnd C₁ q a hv) ![0, 1]) :=
  fun h => one_ne_zero (α := ℂ) (by simpa using eval_second_eq_zero C₁ q a hv (h.2.2.1 0 0))

/-- The top vector of the evaluation Verma module with `k = μ`. -/
theorem verma_weightOf (μ : ℂˣ) :
    ∃ Φ, QuantumAffine.IsHighestLWeightVectorOf C₁ q (RepModule (vermaRep C₁ q μ a hv)) Φ
      (RepModule.of (vermaRep C₁ q μ a hv) (Pi.single 0 1)) ∧ Φ 1 0 0 = (μ : ℂ) := by
  set f := vermaRep C₁ q μ a hv
  refine ⟨fun s i n => (f (phi C₁ q s i n) (Pi.single 0 1)) 0,
    ⟨by simp, ?_, fun i r => ?_, fun s i n => ?_⟩, ?_⟩
  · rw [RepModule.smul_of]
    simp [f, vermaRep, cHalf, freeC, vermaGen]
  · rw [RepModule.smul_of, LinearEquiv.map_eq_zero_iff]
    funext j
    simp [f, vermaRep, x, freeX, vermaGen, vermaRaise]
  · rw [RepModule.smul_of, ← map_smul]
    congr 1
    obtain rfl := Fin.eq_zero i
    funext j
    simp only [f, vermaRep, phi, lift_mk, verma_freePhi hv]
    rcases eq_or_ne j 0 with rfl | hj <;> simp [*]
  · simp [f, vermaRep, phi, lift_mk, verma_freePhi hv, vermaWeight]

/-- Non-example. A highest ℓ-weight vector on which `k` is no `v^n`, `n ≥ 0`, as in the evaluation
Verma modules, has a highest ℓ-weight and no polynomials: the ℓ-weights of polynomials are not
all. -/
theorem verma_weightOf_no_polynomials (μ : ℂˣ)
    (hμ : ∀ n : ℕ, (μ : ℂ) ≠ (qPow C₁ q 0 : ℂ) ^ n) :
    ∃ Φ v, QuantumAffine.IsHighestLWeightVectorOf C₁ q (RepModule (vermaRep C₁ q μ a hv)) Φ v ∧
      ∀ P, ¬ QuantumAffine.IsHighestLWeightVector C₁ q (RepModule (vermaRep C₁ q μ a hv)) P v := by
  obtain ⟨Φ, hΦ, h0⟩ := verma_weightOf q C₁ a hv μ
  refine ⟨Φ, _, hΦ, fun P hP => ?_⟩
  obtain ⟨Φ', hΦ', h⟩ := (isHighestLWeightVector_iff_weight P _).1 hP
  have he : Φ' 1 0 0 = Φ 1 0 0 := smul_left_injective ℂ hΦ.1 <| by
    change _ • _ = _ • _
    rw [← hΦ'.2.2.2, ← hΦ.2.2.2]
  obtain ⟨hc, h1, -⟩ := h 0
  have := congrArg PowerSeries.constantCoeff h1
  simp [hc, he, h0, ← coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero] at this
  rw [Polynomial.coeff_zero_eq_eval_zero] at hc
  simp [hc] at this
  exact hμ _ this

end weightOfExamples

section finite

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ} {V W : Type} [AddCommGroup V]
  [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
  [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

omit [Fintype I] in
/-- The weight of a highest ℓ-weight vector: the degrees of its polynomials. -/
theorem highest_mem_weightSpace {P : I → ℂ[X]} {v : V}
    (hv : QuantumAffine.IsHighestLWeightVector C q V P v) :
    v ∈ QuantumAffine.weightSpace C q V fun i => (P i).natDegree := by
  intro i
  obtain ⟨h0, Ψ, hΨ, h1, -⟩ := hv.2.2.2 i
  have hc := congrArg PowerSeries.constantCoeff h1
  simp [h0] at hc
  have h := hΨ 1 0
  rw [Nat.cast_zero, mul_zero, phi_zero] at h
  rw [h]
  simp [hc]

/-- Property. For `q` not a root of unity and finite type a simple type 1 module with a highest
ℓ-weight vector of polynomials is finite-dimensional. -/
theorem finite_of_highest (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h1 : QuantumAffine.IsTypeOne C q W) [IsSimpleModule (QuantumAffine C q) W] {P : I → ℂ[X]}
    {w : W} (hw : QuantumAffine.IsHighestLWeightVector C q W P w) : Module.Finite ℂ W := by
  classical
  have hP : (fun i => frPolynomial C q i ((P i).comp (Polynomial.C (qPow C q i : ℂ) * X))) = P := by
    funext i
    simp [frPolynomial, comp_assoc, ← mul_assoc, ← map_mul]
  obtain ⟨V, _, _, _, _, _, _, hV, -, -, v, hv, -⟩ :=
    exists_simple_typeOne_of_isDrinfeldTuple.{0} hC
      (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩))
      (P := fun i => (P i).comp (Polynomial.C (qPow C q i : ℂ) * X)) fun i => by
        simpa [comp_C_mul_X_coeff] using (hw.2.2.2 i).1
  rw [hP] at hv
  have hq' := qPow_sub_inv_ne_zero (C := C) hq
  have hc : ∀ z : V × W, cHalf C q 1 • z = z := fun z => Prod.ext (hV.1 z.1) (h1.1 z.2)
  set A := loopAction C q (V × W) hc hq'
  set y : I → ℤ := fun i => (P i).natDegree
  have hvw : (v, w) ∈ QuantumAffine.weightSpace C q (V × W) y := fun i =>
    Prod.ext (highest_mem_weightSpace hv i) (highest_mem_weightSpace hw i)
  have h0w : ((0 : V), w) ∈ QuantumAffine.weightSpace C q (V × W) y := fun i =>
    Prod.ext (by simp) (highest_mem_weightSpace hw i)
  have hp : ∀ z, ∃ c : ℂ, A.cartan z (v, w) = c • (v, w) := by
    rintro (⟨i, n⟩ | ⟨i, n⟩)
    · obtain ⟨c, hcv, hcw⟩ := series_eq_of_isHighestLWeightVector hv hw 1 i n
      exact ⟨c, Prod.ext hcv hcw⟩
    · obtain ⟨c, hcv, hcw⟩ := series_eq_of_isHighestLWeightVector hv hw (-1) i n
      exact ⟨c, Prod.ext hcv hcw⟩
  choose p hp using hp
  have hstab := A.iSup_layer_stable (fun i => _root_.QuantumAffine.sub_inv_pow_ne_zero hq (C.d_pos i)) hp
    fun i n => Prod.ext (hv.2.2.1 i n) (hw.2.2.1 i n)
  -- the submodule generated by the two highest vectors
  let N : Submodule (QuantumAffine C q) (V × W) :=
    { carrier := (⨆ k, A.layer (v, w) k : Submodule ℂ (V × W))
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun a z hz => smul_mem_of_isStable hc hq'
        ⟨fun i n z hz => (hstab i n (.inl (i, 0)) z hz).1,
          fun i n z hz => (hstab i n (.inl (i, 0)) z hz).2.1,
          fun y z hz => (hstab (y.elim Prod.fst Prod.fst) 0 y z hz).2.2⟩ a z hz }
  have hN : (v, w) ∈ N := le_iSup (A.layer (v, w)) 0 (Submodule.mem_span_singleton_self _)
  have h0N : ((0 : V), w) ∉ N := fun h => by
    have hsplit : (⨆ k, A.layer (v, w) k) ≤ Submodule.span ℂ {(v, w)} ⊔
        ⨆ (z : I → ℤ) (_ : z ≠ y), QuantumAffine.weightSpace C q (V × W) z := by
      refine iSup_le fun k => ?_
      rcases k with - | k
      · exact le_sup_left
      · refine (layer_le_iSup_weightSpace hc hq' hvw (k + 1)).trans
          ((iSup₂_le fun β hβ => ?_).trans le_sup_right)
        refine le_iSup₂_of_le (y - C.toWeight β) (fun he => ?_) le_rfl
        have hβ0 : β = 0 := hC.toWeight_injective
          (by rw [C.toWeight_zero]; exact sub_eq_self.1 he)
        have := hβ.2
        simp [hβ0] at this
        omega
    obtain ⟨_, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hsplit h)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have hb0 : b = 0 := Submodule.disjoint_def.1
      (QuantumAffine.iSupIndep_weightSpace (fun i h => hq (h.of_pow (C.d_pos i).ne')) y) b
      (eq_sub_of_add_eq' hab ▸ sub_mem h0w (Submodule.smul_mem _ a hvw)) hb
    rw [hb0, add_zero, Prod.smul_mk, Prod.mk.injEq] at hab
    exact hw.1 (by rw [← hab.2, (smul_eq_zero.1 hab.1).resolve_right hv.1, zero_smul])
  let f : N →ₗ[QuantumAffine C q] V := LinearMap.fst _ V W ∘ₗ N.subtype
  let g : N →ₗ[QuantumAffine C q] W := LinearMap.snd _ V W ∘ₗ N.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz => by
    by_contra hne
    have hz2 : (z : V × W).2 ≠ 0 := fun h => hne (Subtype.ext (Prod.ext hz h))
    have htop := (eq_bot_or_eq_top
      (Submodule.comap (LinearMap.inr (QuantumAffine C q) V W) N)).resolve_left fun h => hz2 <|
        (Submodule.mem_bot (QuantumAffine C q)).1 (h ▸ (show ((0 : V), (z : V × W).2) ∈ N from
          (Prod.ext hz.symm rfl : ((0 : V), (z : V × W).2) = (z : V × W)) ▸ z.2))
    exact h0N (htop.symm ▸ Submodule.mem_top : w ∈ Submodule.comap (LinearMap.inr _ V W) N)
  have hg : Function.Surjective g := LinearMap.range_eq_top.1 <|
    (eq_bot_or_eq_top _).resolve_left fun h => hw.1 <|
      (Submodule.mem_bot (QuantumAffine C q)).1 (h ▸ LinearMap.mem_range_self g ⟨(v, w), hN⟩)
  have := Module.Finite.of_injective (f.restrictScalars ℂ) hf
  exact Module.Finite.of_surjective (g.restrictScalars ℂ) hg

/-- Property. For `q` not a root of unity and finite type the finite dimension of a
Kirillov–Reshetikhin module follows from the other conditions. -/
theorem isKirillovReshetikhin_iff_simple [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) (i : I) (m : ℕ) (a : ℂˣ) :
    QuantumAffine.IsKirillovReshetikhin C q W i m a ↔
      QuantumAffine.IsTypeOne C q W ∧ IsSimpleModule (QuantumAffine C q) W ∧
        ∃ w : W, QuantumAffine.IsHighestLWeightVector C q W
          (fun j => if j = i then krPolynomial C q i m a else 1) w := by
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, ?_⟩, fun ⟨h1, hs, w, hw⟩ => ⟨finite_of_highest hC hq h1 hw, h1, hs, w, ?_⟩⟩
  · obtain ⟨w, hw⟩ := h.2.2.2
    exact ⟨w, by convert hw⟩
  · convert hw

end finite

end QuantumAffineModuleSanity

end QuantumGroup
