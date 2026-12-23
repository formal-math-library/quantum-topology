/-
Tests for the `l`-centre of the specialised De Concini–Kac form.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Canon.QuantumGroup.DeConciniKacLCenter
import Canon.QuantumGroup.DeConciniKacSpecialization.Sanity
import Canon.QuantumGroup.LCenter
import Canon.Lemmas.QuantumGroup.RootVectorKernel
import Canon.Lemmas.QuantumGroup.DCK.Finite
import Canon.Lemmas.RootSystem.RankOne
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationChevalley
import Canon.Lemmas.QuantumGroup.DCK.SlThreeVector
import Canon.QuantumGroup.RootVector.Sanity

/-!
# Tests for `deConciniKacSpecialization.lCenter`

* It contains the `l`-th powers of the root vectors and of the `K_i^{±1}` and is the least such
  subalgebra.
* It is the image of the `l`-centre of the algebra presented at `ζ` under every map that keeps
  the generators.
* The root vectors of quantum `sl₂` in longer words have `K⁻¹` where Lusztig's operators have it.
* For quantum `sl₂` it contains the powers of `E` and `F`; at `ζ^l = 1` it does not contain `E`,
  and for the empty word it commutes with `E`.
* For quantum `sl₃` the root vectors of the simple roots' sum are the `ζ`-commutators of
  Lusztig's operators, of weights `±(α₁ + α₂)` under the torus, and the last root vectors of
  `s₁ s₂ s₁` are the generators of the other simple root.
* For every datum, value `ζ` and word the root vectors have the weights `±β` under all `K_μ`,
  and in finite type, at a primitive root of odd order, those of a simple root are the generators.
* In the vector representation of quantum `sl₃` they are the matrix units with the scalars of
  Lusztig's operators.
* For a reduced word the `E_β` lie in the subalgebra of the `E_i` and the `F_β` in that of the
  `F_i`.
* At a primitive root of odd order `l` prime to the `d_i` in finite type the root vectors are the
  classes of the root vectors of the generic algebra, and the images of generators under the
  automorphisms that the braid operators induce.
-/

noncomputable section

namespace QuantumGroup.DeConciniKacLCenterSanity

open Uq
open Uq.deConciniKacSpecialization (mk)
open DeConciniKacSpecializationSanity (sl2)

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)
  (w : List I) (l : ℕ)

/-- `Z₀` is the least subalgebra with the prescribed elements. -/
theorem lCenter_le_iff
    (S : Subalgebra k (deConciniKacSpecialization k C ζ)) :
    deConciniKacSpecialization.lCenter k C ζ w l ≤ S ↔
      (∀ r, deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∈ S) ∧
        (∀ r, deConciniKacSpecialization.negRootVector k C ζ w r ^ l ∈ S) ∧
        ∀ i, deConciniKacSpecialization.K k C ζ
            (Finsupp.single i (l : ℤ)) ∈ S ∧
          deConciniKacSpecialization.K k C ζ
            (Finsupp.single i (-(l : ℤ))) ∈ S := by
  refine ⟨fun h => ⟨fun r => h (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨r, rfl⟩)))),
    fun r => h (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨r, rfl⟩)))),
    fun i => ⟨h (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))),
      h (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩⟩, ?_⟩
  rintro ⟨hE, hF, hK⟩
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  exacts [hE r, hF r, (hK i).1, (hK i).2]

/-- A map from the algebra presented at `ζ` that keeps the generators keeps the root vectors. -/
theorem map_rootVectors
    (φ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k]
      deConciniKacSpecialization k C ζ)
    (hE : ∀ i, φ (Uq.E k ζ _ i) =
      deConciniKacSpecialization.E k C ζ i)
    (hF : ∀ i, φ (Uq.F k ζ _ i) =
      deConciniKacSpecialization.F k C ζ i)
    (hK : ∀ μ, φ (Uq.K k ζ _ μ) =
      deConciniKacSpecialization.K k C ζ μ) (r : Fin w.length) :
    φ (Uq.posRootVector k ζ C w r) = deConciniKacSpecialization.posRootVector k C ζ w r ∧
      φ (Uq.negRootVector k ζ C w r) = deConciniKacSpecialization.negRootVector k C ζ w r := by
  constructor
  · rw [Uq.posRootVector, map_rootVectorE]
    simp only [hE, hF, hK]
    rfl
  · rw [Uq.negRootVector, map_rootVectorF]
    simp only [hE, hF, hK]
    rfl

/-- Under a map from the algebra presented at `ζ` that keeps the generators, the `l`-centre of
that algebra has the image `Z₀`. -/
theorem map_lCenter
    (φ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k]
      deConciniKacSpecialization k C ζ)
    (hE : ∀ i, φ (Uq.E k ζ _ i) =
      deConciniKacSpecialization.E k C ζ i)
    (hF : ∀ i, φ (Uq.F k ζ _ i) =
      deConciniKacSpecialization.F k C ζ i)
    (hK : ∀ μ, φ (Uq.K k ζ _ μ) =
      deConciniKacSpecialization.K k C ζ μ) :
    (Uq.lCenter k ζ C w l).map φ = deConciniKacSpecialization.lCenter k C ζ w l := by
  have hp : ∀ r, φ (Uq.posRootVector k ζ C w r) =
      deConciniKacSpecialization.posRootVector k C ζ w r := fun r => by
    rw [Uq.posRootVector, map_rootVectorE]
    simp only [hE, hF, hK]
    rfl
  have hn : ∀ r, φ (Uq.negRootVector k ζ C w r) =
      deConciniKacSpecialization.negRootVector k C ζ w r := fun r => by
    rw [Uq.negRootVector, map_rootVectorF]
    simp only [hE, hF, hK]
    rfl
  rw [Uq.lCenter, AlgHom.map_adjoin, deConciniKacSpecialization.lCenter]
  simp only [Set.image_union, ← Set.range_comp]
  congr 1
  congr 1
  · congr 1
    · congr 1
      · funext r; simp only [Function.comp_def, map_pow, hp]
      · funext r; simp only [Function.comp_def, map_pow, hn]
    · funext i; simp only [Function.comp_def, hK]
  · funext i; simp only [Function.comp_def, hK]

/-! ### Quantum `sl₂` -/

/-- For quantum `sl₂` with its word of length one, `Z₀` contains `E ^ l` and `F ^ l`. -/
theorem sl2_pow_mem :
    deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 ^ l ∈ deConciniKacSpecialization.lCenter k (CartanDatum.typeA 1) ζ [0] l ∧
      deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 ^ l ∈ deConciniKacSpecialization.lCenter k (CartanDatum.typeA 1) ζ [0] l := by
  have hp : deConciniKacSpecialization.posRootVector k (CartanDatum.typeA 1) ζ [0] ⟨0, by simp⟩ =
      deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 := by
    simp [deConciniKacSpecialization.posRootVector, rootVectorE]
  have hn : deConciniKacSpecialization.negRootVector k (CartanDatum.typeA 1) ζ [0] ⟨0, by simp⟩ =
      deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 := by
    simp [deConciniKacSpecialization.negRootVector, rootVectorF]
  exact ⟨hp ▸ ((lCenter_le_iff k _ ζ [0] l _).mp le_rfl).1 _,
    hn ▸ ((lCenter_le_iff k _ ζ [0] l _).mp le_rfl).2.1 _⟩

/-- For quantum `sl₂` at `ζ ^ l = 1`, `ζ ^ 2 ≠ 1`, the generator `E` is not in `Z₀`. -/
theorem sl2_E_notMem (hl : ζ ^ l = 1) (h2 : ζ ^ 2 ≠ 1) :
    deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 ∉ deConciniKacSpecialization.lCenter k (CartanDatum.typeA 1) ζ [0] l := by
  let Kα := deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 1)
  suffices h : deConciniKacSpecialization.lCenter k (CartanDatum.typeA 1) ζ [0] l ≤ Subalgebra.centralizer k {Kα} by
    exact fun hE => DeConciniKacSpecializationSanity.sl2_E_not_central k ζ h2
      ((Subalgebra.mem_centralizer_iff k).mp (h hE) Kα rfl)
  have hK : ∀ μ, deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ μ ∈ Subalgebra.centralizer k {Kα} := by
    intro μ
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    simp only [Kα]
    rw [(DeConciniKacSpecializationSanity.K_relations k (CartanDatum.typeA 1) ζ).2,
      (DeConciniKacSpecializationSanity.K_relations k (CartanDatum.typeA 1) ζ).2, add_comm]
  have hpow : ∀ (x : deConciniKacSpecialization k (CartanDatum.typeA 1) ζ) (m : ℤ),
      Kα * x = ((ζ ^ m : kˣ) : k) • (x * Kα) → x ^ l ∈ Subalgebra.centralizer k {Kα} := by
    intro x m hx
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    have key : ∀ n : ℕ, Kα * x ^ n = (((ζ ^ m) ^ n : kˣ) : k) • (x ^ n * Kα) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hx, mul_smul_comm,
          smul_smul, ← mul_assoc, Units.val_mul]
    rw [key, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hl, one_zpow,
      Units.val_one, one_smul]
  refine (lCenter_le_iff k _ ζ [0] l _).mpr ⟨fun r => ?_, fun r => ?_, fun i => ⟨hK _, hK _⟩⟩
  · have hr : deConciniKacSpecialization.posRootVector k (CartanDatum.typeA 1) ζ [0] r =
        deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 := by
      obtain ⟨r, hr⟩ := r
      obtain rfl : r = 0 := by simpa using hr
      simp [deConciniKacSpecialization.posRootVector, rootVectorE]
    rw [hr]
    exact hpow _ _ (DeConciniKacSpecializationSanity.K_mul_E k (CartanDatum.typeA 1) ζ _ 0)
  · have hr : deConciniKacSpecialization.negRootVector k (CartanDatum.typeA 1) ζ [0] r =
        deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 := by
      obtain ⟨r, hr⟩ := r
      obtain rfl : r = 0 := by simpa using hr
      simp [deConciniKacSpecialization.negRootVector, rootVectorF]
    rw [hr]
    exact hpow _ _ (DeConciniKacSpecializationSanity.K_mul_F k (CartanDatum.typeA 1) ζ _ 0)

/-- For quantum `sl₂` and the word of length three the last root vectors: `K⁻¹` occurs at the
places where Lusztig's operators have it. -/
theorem sl2_rootVector_values :
    deConciniKacSpecialization.negRootVector k (CartanDatum.typeA 1) ζ [0, 0] ⟨1, by simp⟩ =
        -(deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 (-1)) *
          deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0) ∧
      deConciniKacSpecialization.posRootVector k (CartanDatum.typeA 1) ζ [0, 0, 0] ⟨2, by simp⟩ =
        deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 (-1)) *
          deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 *
          deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 (-1)) := by
  have h : (CartanDatum.typeA 1).cartan (0 : Fin 1) 0 = 2 := by decide
  refine ⟨by simp [deConciniKacSpecialization.negRootVector, rootVectorF, braidSubst], ?_⟩
  simp [deConciniKacSpecialization.posRootVector, rootVectorE, braidSubst, h, pow_two,
    mul_assoc]
  rw [← mul_assoc (deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 1)),
    (DeConciniKacSpecializationSanity.K_relations k (CartanDatum.typeA 1) ζ).2, add_neg_cancel,
    (DeConciniKacSpecializationSanity.K_relations k (CartanDatum.typeA 1) ζ).1, one_mul]

/-- For quantum `sl₂` at `ζ = 2` the second positive root vector of `[0, 0]` is `T(E) = -F K`. -/
theorem complex_sl2_posRootVector_two :
    deConciniKacSpecialization.posRootVector ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero)
        [0, 0] ⟨1, by simp⟩ =
      -(deConciniKacSpecialization.F ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) 0 *
        deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) (Finsupp.single 0 1)) := by
  simp [deConciniKacSpecialization.posRootVector, rootVectorE, braidSubst]

/-- Over the complex numbers at `ζ = 2` the root vectors of those words. -/
theorem complex_sl2_rootVector_values :
    deConciniKacSpecialization.negRootVector ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero)
          [0, 0] ⟨1, by simp⟩ =
        -(deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) (Finsupp.single 0 (-1)) *
          deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) 0) ∧
      deConciniKacSpecialization.posRootVector ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero)
          [0, 0, 0] ⟨2, by simp⟩ =
        deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) (Finsupp.single 0 (-1)) *
          deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) 0 *
          deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) (Finsupp.single 0 (-1)) :=
  sl2_rootVector_values ℂ _

/-- For the empty word `Z₀` is generated by the `K ^ (±l)`, and at `ζ ^ l = 1` it commutes with
`E`. -/
theorem sl2_empty_word_commute_E (hl : ζ ^ l = 1) :
    ∀ x ∈ deConciniKacSpecialization.lCenter k (CartanDatum.typeA 1) ζ [] l,
      x * deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 = deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 * x := by
  intro x hx
  suffices h : deConciniKacSpecialization.lCenter k (CartanDatum.typeA 1) ζ [] l ≤
      Subalgebra.centralizer k {deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0} from
    ((Subalgebra.mem_centralizer_iff k).mp (h hx) _ rfl).symm
  have hK : ∀ m : ℤ, deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ ((l : ℤ) • Finsupp.single 0 m) ∈
      Subalgebra.centralizer k {deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0} := by
    intro m
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    rw [DeConciniKacSpecializationSanity.K_mul_E, map_zsmul, smul_eq_mul, zpow_mul, zpow_natCast,
      hl, one_zpow, Units.val_one, one_smul]
  refine (lCenter_le_iff k _ ζ [] l _).mpr ⟨fun r => r.elim0, fun r => r.elim0, fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  have h1 := hK 1
  have h2 := hK (-1)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one, mul_neg] at h1 h2
  exact ⟨h1, h2⟩

/-- Quantum `sl₂` at a complex number of order three: the empty word gives elements commuting
with `E`. -/
theorem complex_empty_word_commute_E (z : ℂˣ) (h3 : z ^ 3 = 1) :
    ∀ x ∈ deConciniKacSpecialization.lCenter ℂ (CartanDatum.typeA 1) z [] 3,
      x * deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) z 0 = deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) z 0 * x :=
  sl2_empty_word_commute_E ℂ z 3 h3

/-- The source's setting in rank one: at a complex number of order three `Z₀` does not contain
the generator `E`. -/
theorem complex_sl2_E_notMem (z : ℂˣ) (h3 : z ^ 3 = 1) (h : z ≠ 1) :
    deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) z 0 ∉ deConciniKacSpecialization.lCenter ℂ (CartanDatum.typeA 1) z [0] 3 :=
  sl2_E_notMem ℂ z 3 h3 fun h2 => h <| by
    calc z = z ^ 3 * ((z ^ 2)⁻¹) := by group
      _ = 1 := by rw [h3, h2]; simp

/-- The source's setting in rank one: at a complex number of order three `Z₀` is central. -/
theorem complex_sl2_central (z : ℂˣ) (hz : IsPrimitiveRoot (z : ℂ) 3) :
    ∀ x ∈ deConciniKacSpecialization.lCenter ℂ (CartanDatum.typeA 1) z [0] 3,
      ∀ u, u * x = x * u := fun _ hx =>
  Subalgebra.mem_center_iff.mp <|
    lCenter_le_center (hC := CartanDatum.isFiniteType_fin_one _) (by norm_num) (by decide)
      (fun _ => by simp [show (CartanDatum.typeA 1).d (0 : Fin 1) = 1 from rfl,
        Subsingleton.elim _ (0 : Fin 1)]) hz [0] hx

/-! ### Quantum `sl₃` -/

/-- For quantum `sl₃` the root vectors of `α₁ + α₂` in the word `s₁ s₂` are
`E₁ E₂ - ζ⁻¹ E₂ E₁` and `F₂ F₁ - ζ F₁ F₂`. -/
theorem sl3_rootVector_values :
    deConciniKacSpecialization.posRootVector k (CartanDatum.typeA 2) ζ [0, 1] ⟨1, by simp⟩ =
        deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ 0 *
            deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ 1 -
          ((ζ⁻¹ : kˣ) : k) •
            (deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ 1 *
              deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ 0) ∧
      deConciniKacSpecialization.negRootVector k (CartanDatum.typeA 2) ζ [0, 1] ⟨1, by simp⟩ =
        deConciniKacSpecialization.F k (CartanDatum.typeA 2) ζ 1 *
            deConciniKacSpecialization.F k (CartanDatum.typeA 2) ζ 0 -
          (ζ : k) •
            (deConciniKacSpecialization.F k (CartanDatum.typeA 2) ζ 0 *
              deConciniKacSpecialization.F k (CartanDatum.typeA 2) ζ 1) := by
  have hc : (CartanDatum.typeA 2).cartan (0 : Fin 2) 1 = -1 := by decide
  have hd : (CartanDatum.typeA 2).d (0 : Fin 2) = 1 := rfl
  constructor <;>
    simp [deConciniKacSpecialization.posRootVector, deConciniKacSpecialization.negRootVector,
      rootVectorE, rootVectorF, braidSubst, hc, hd, Finset.sum_range_succ, dividedPowerB,
      qFactorial, qInt, sub_eq_add_neg]

/-- The same over the complex numbers at a number `z` of order three, the source's setting. -/
theorem complex_sl3_posRootVector (z : ℂˣ) :
    deConciniKacSpecialization.posRootVector ℂ (CartanDatum.typeA 2) z [0, 1] ⟨1, by simp⟩ =
      deConciniKacSpecialization.E ℂ (CartanDatum.typeA 2) z 0 *
          deConciniKacSpecialization.E ℂ (CartanDatum.typeA 2) z 1 -
        ((z⁻¹ : ℂˣ) : ℂ) •
          (deConciniKacSpecialization.E ℂ (CartanDatum.typeA 2) z 1 *
            deConciniKacSpecialization.E ℂ (CartanDatum.typeA 2) z 0) :=
  (sl3_rootVector_values ℂ z).1

/-- For a reduced word at a good value of `ζ` the root vectors `E_β` lie in the subalgebra
generated by the `E_i` and the root vectors `F_β` in the one generated by the `F_i`. -/
theorem rootVectors_mem_adjoin [Fintype I] (hC : C.IsFiniteType) (hζ : Uq.IsGoodValue C ζ)
    {w : List I} (hw : C.IsReducedWord w) (r : Fin w.length) :
    deConciniKacSpecialization.posRootVector k C ζ w r ∈ Algebra.adjoin k
        (Set.range (deConciniKacSpecialization.E k C ζ)) ∧
      deConciniKacSpecialization.negRootVector k C ζ w r ∈ Algebra.adjoin k
        (Set.range (deConciniKacSpecialization.F k C ζ)) := by
  have hp := Uq.posRootVector_mem_adjoin_E hC hζ hw r
  refine ⟨hp, ?_⟩
  obtain ⟨c, -, hc⟩ := Uq.exists_negRootVector_eq_smul hC hζ w r
  have hm : Uq.chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) ∈
      (Algebra.adjoin k (Set.range
        (deConciniKacSpecialization.E k C ζ))).map
          (Uq.chevalleySpec k C ζ) := ⟨_, hp, rfl⟩
  rw [AlgHom.map_adjoin, ← Set.range_comp, Function.comp_def,
    funext fun i => Uq.chevalleySpec_E (k := k) (C := C) (ζ := ζ) i] at hm
  rw [hc]
  exact Subalgebra.smul_mem _ hm c

/-- For quantum `sl₃` at a complex number of order three the last root vectors of the word
`s₁ s₂ s₁` are the generators of the simple root `α₂`. -/
theorem complex_sl3_simple_rootVectors (z : ℂˣ) (hz : IsPrimitiveRoot (z : ℂ) 3) :
    deConciniKacSpecialization.posRootVector ℂ (CartanDatum.typeA 2) z [0, 1, 0] ⟨2, by simp⟩ =
        deConciniKacSpecialization.E ℂ (CartanDatum.typeA 2) z 1 ∧
      deConciniKacSpecialization.negRootVector ℂ (CartanDatum.typeA 2) z [0, 1, 0] ⟨2, by simp⟩ =
        deConciniKacSpecialization.F ℂ (CartanDatum.typeA 2) z 1 := by
  have hg : Uq.IsGoodValue (CartanDatum.typeA 2) z :=
    Uq.isGoodValue_of_isPrimitiveRoot (CartanDatum.isFiniteType_typeA 2) (l := 3) (by norm_num)
      (by decide) (fun i => by
        rw [show (CartanDatum.typeA 2).d i = 1 from rfl]
        exact Nat.coprime_one_right 3) hz
  obtain ⟨hp, hn⟩ := map_rootVectors ℂ (CartanDatum.typeA 2) z [0, 1, 0] (Uq.specHom hg)
    (Uq.specHom_E hg) (Uq.specHom_F hg) (Uq.specHom_K hg) ⟨2, by simp⟩
  rw [← hp, ← hn, RootVectorSanity.uq_posRootVector_two_of_cartan_eq_neg_one ℂ z
      (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide) (by decide) (by decide)
      (hg.sub_inv_ne_zero 0) [],
    RootVectorSanity.uq_negRootVector_two_of_cartan_eq_neg_one ℂ z
      (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide) (by decide) (by decide)
      (hg.sub_inv_ne_zero 0) []]
  exact ⟨Uq.specHom_E hg 1, Uq.specHom_F hg 1⟩

/-- In every representation of quantum `sl₃` at `ζ = 2` with the values of the vector
representation on the generators (one exists: `exists_sl3_vector_rep`), the root vectors at the
second position of `s₂ s₁` are `-ζ⁻¹ e₁₃` and `-ζ e₃₁`, and those at the third position of
`s₁ s₂ s₁` are the matrix units of `E₂` and `F₂`: this fixes the powers of `ζ` in the operators
and the order in which they act. -/
theorem rat_sl3_vector_values
    (g : deConciniKacSpecialization ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero) →ₐ[ℚ]
      Matrix (Fin 3) (Fin 3) ℚ)
    (hE : ∀ i, g (deConciniKacSpecialization.E ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero) i)
      = Sl3Vector.E i)
    (hF : ∀ i, g (deConciniKacSpecialization.F ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero) i)
      = Sl3Vector.F i)
    (hK : ∀ i, g (deConciniKacSpecialization.K ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero)
      (Finsupp.single i 1)) = Sl3Vector.K (Units.mk0 2 two_ne_zero) i)
    (hKi : ∀ i, g (deConciniKacSpecialization.K ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero)
      (Finsupp.single i (-1))) = Sl3Vector.Kinv (Units.mk0 2 two_ne_zero) i) :
    g (deConciniKacSpecialization.posRootVector ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero)
        [1, 0] ⟨1, by simp⟩) = !![0, 0, -(1 / 2); 0, 0, 0; 0, 0, 0] ∧
      g (deConciniKacSpecialization.negRootVector ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero)
        [1, 0] ⟨1, by simp⟩) = !![0, 0, 0; 0, 0, 0; -2, 0, 0] ∧
      g (deConciniKacSpecialization.posRootVector ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero)
        [0, 1, 0] ⟨2, by simp⟩) = !![0, 0, 0; 0, 0, 1; 0, 0, 0] ∧
      g (deConciniKacSpecialization.negRootVector ℚ (CartanDatum.typeA 2) (Units.mk0 2 two_ne_zero)
        [0, 1, 0] ⟨2, by simp⟩) = !![0, 0, 0; 0, 0, 0; 0, 1, 0] := by
  have hc : ∀ i j : Fin 2, (CartanDatum.typeA 2).cartan i j = if i = j then 2 else -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hd : ∀ i : Fin 2, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  simp only [deConciniKacSpecialization.posRootVector, deConciniKacSpecialization.negRootVector,
    rootVectorE, rootVectorF, map_lift_sumElim, hE, hF, hK, hKi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [braidSubst, hc, hd, Finset.sum_range_succ, dividedPowerB, qFactorial, qInt] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Sl3Vector.E, Sl3Vector.F, Sl3Vector.K, Sl3Vector.Kinv]


/-- A product of two eigenvectors of conjugation by `K` is one, for the product of the values. -/
theorem eigen_mul {A : Type*} [Ring A] [Algebra k A] {K a b : A} {c d : k}
    (ha : K * a = c • (a * K)) (hb : K * b = d • (b * K)) :
    K * (a * b) = (c * d) • (a * b * K) := by
  rw [← mul_assoc, ha, smul_mul_assoc, mul_assoc, hb, mul_smul_comm, smul_smul, ← mul_assoc]

/-- The weights under the torus: over the complex numbers `K₁` multiplies the root vectors of
`α₁ + α₂` of quantum `sl₃` by `z^{±1}`, and `K` the root vector `F` of quantum `sl₂` by
`z^{-2}`. -/
theorem complex_rootVector_weights (z : ℂˣ) :
    deConciniKacSpecialization.K ℂ (CartanDatum.typeA 2) z
          (Finsupp.single 0 1) *
        deConciniKacSpecialization.posRootVector ℂ (CartanDatum.typeA 2) z [0, 1] ⟨1, by simp⟩ =
      (z : ℂ) • (deConciniKacSpecialization.posRootVector ℂ (CartanDatum.typeA 2) z [0, 1]
          ⟨1, by simp⟩ *
        deConciniKacSpecialization.K ℂ (CartanDatum.typeA 2) z
          (Finsupp.single 0 1)) ∧
    deConciniKacSpecialization.K ℂ (CartanDatum.typeA 2) z
          (Finsupp.single 0 1) *
        deConciniKacSpecialization.negRootVector ℂ (CartanDatum.typeA 2) z [0, 1] ⟨1, by simp⟩ =
      ((z⁻¹ : ℂˣ) : ℂ) • (deConciniKacSpecialization.negRootVector ℂ (CartanDatum.typeA 2) z
          [0, 1] ⟨1, by simp⟩ *
        deConciniKacSpecialization.K ℂ (CartanDatum.typeA 2) z
          (Finsupp.single 0 1)) ∧
    deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) z (Finsupp.single 0 1) *
        deConciniKacSpecialization.negRootVector ℂ (CartanDatum.typeA 1) z [0] ⟨0, by simp⟩ =
      ((z ^ (-2 : ℤ) : ℂˣ) : ℂ) • (deConciniKacSpecialization.negRootVector ℂ (CartanDatum.typeA 1)
          z [0] ⟨0, by simp⟩ * deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) z (Finsupp.single 0 1)) := by
  set R := RootDatum.rootLattice (CartanDatum.typeA 2)
  have h00 : R.pairing 0 (Finsupp.single 0 1) = 2 := by
    rw [show (Finsupp.single 0 1 : Fin 2 →₀ ℤ) = R.root 0 from rfl, R.pairing_root]; decide
  have h10 : R.pairing 1 (Finsupp.single 0 1) = -1 := by
    rw [show (Finsupp.single 0 1 : Fin 2 →₀ ℤ) = R.root 0 from rfl, R.pairing_root]; decide
  have h2 : sl2.pairing 0 (Finsupp.single 0 1) = 2 := by
    rw [show (Finsupp.single 0 1 : Fin 1 →₀ ℤ) = sl2.root 0 from rfl, sl2.pairing_root]; decide
  have e0 := DeConciniKacSpecializationSanity.K_mul_E ℂ (CartanDatum.typeA 2) z (Finsupp.single 0 1) 0
  have e1 := DeConciniKacSpecializationSanity.K_mul_E ℂ (CartanDatum.typeA 2) z (Finsupp.single 0 1) 1
  have f0 := DeConciniKacSpecializationSanity.K_mul_F ℂ (CartanDatum.typeA 2) z (Finsupp.single 0 1) 0
  have f1 := DeConciniKacSpecializationSanity.K_mul_F ℂ (CartanDatum.typeA 2) z (Finsupp.single 0 1) 1
  rw [h00] at e0 f0
  rw [h10] at e1 f1
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [(sl3_rootVector_values ℂ z).1, mul_sub, mul_smul_comm, eigen_mul ℂ e0 e1,
      eigen_mul ℂ e1 e0, sub_mul, smul_mul_assoc, smul_sub, smul_smul, smul_smul]
    congr 2
    · simp [zpow_ofNat]; field_simp
    · simp [zpow_ofNat]; field_simp
  · rw [(sl3_rootVector_values ℂ z).2, mul_sub, mul_smul_comm, eigen_mul ℂ f0 f1,
      eigen_mul ℂ f1 f0, sub_mul, smul_mul_assoc, smul_sub, smul_smul, smul_smul]
    congr 2
    · simp [zpow_ofNat]; field_simp
    · simp [zpow_ofNat]; field_simp
  · have hn : deConciniKacSpecialization.negRootVector ℂ (CartanDatum.typeA 1) z [0] ⟨0, by simp⟩ =
        deConciniKacSpecialization.F ℂ (CartanDatum.typeA 1) z 0 := by
      simp [deConciniKacSpecialization.negRootVector, rootVectorF]
    rw [hn, DeConciniKacSpecializationSanity.K_mul_F, h2]

/-! ### Weights and simple roots in general -/

section Weights

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The exponent of `ζ` by which `K_μ` passes an element of degree `γ`: the form `(γ, μ)`, linear
in `γ`, with value `(α_i, μ)` at `α_i`. -/
def weightExponent (μ : I →₀ ℤ) : (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i => zmultiplesHom ℤ ((RootDatum.rootLattice C).pairing i μ)

/-- The elements of weight `γ`: `K_μ x = ζ ^ (γ, μ) x K_μ` for all `μ`. -/
def weightPart (γ : I →₀ ℤ) : Submodule k (deConciniKacSpecialization k C ζ) where
  carrier := {x | ∀ μ, deConciniKacSpecialization.K k C ζ μ * x =
    ((ζ ^ weightExponent C μ γ : kˣ) : k) • (x * deConciniKacSpecialization.K k C ζ μ)}
  zero_mem' μ := by simp
  add_mem' hx hy μ := by rw [mul_add, hx μ, hy μ, add_mul, smul_add]
  smul_mem' c x hx μ := by rw [mul_smul_comm, hx μ, smul_mul_assoc, smul_comm]

/-- The weight parts multiply by adding the weights. -/
theorem weightPart_gradedMonoid : SetLike.GradedMonoid (weightPart k C ζ) where
  one_mem μ := by simp
  mul_mem γ δ x y hx hy μ := by
    rw [map_add, zpow_add, Units.val_mul]
    exact eigen_mul k (hx μ) (hy μ)

/-- **The weights of the root vectors.**  For every field, Cartan datum, value `ζ` and word, and
every `μ`: `K_μ E_β = ζ ^ (β, μ) E_β K_μ` and `K_μ F_β = ζ ^ (-(β, μ)) F_β K_μ`, where `β` is the
root `s_(w_0) ⋯ s_(w_(r-1)) (α_(w_r))` of the position. -/
theorem rootVectors_weight [DecidableEq I] (w : List I) (r : Fin w.length) (μ : I →₀ ℤ) :
    deConciniKacSpecialization.K k C ζ μ * deConciniKacSpecialization.posRootVector k C ζ w r =
        ((ζ ^ weightExponent C μ (C.wordRoot w r) : kˣ) : k) •
          (deConciniKacSpecialization.posRootVector k C ζ w r *
            deConciniKacSpecialization.K k C ζ μ) ∧
      deConciniKacSpecialization.K k C ζ μ * deConciniKacSpecialization.negRootVector k C ζ w r =
        ((ζ ^ (-weightExponent C μ (C.wordRoot w r)) : kˣ) : k) •
          (deConciniKacSpecialization.negRootVector k C ζ w r *
            deConciniKacSpecialization.K k C ζ μ) := by
  have := weightPart_gradedMonoid k C ζ
  have hK : ∀ ν, deConciniKacSpecialization.K k C ζ ν ∈ weightPart k C ζ 0 := fun ν μ => by
    rw [map_zero, zpow_zero, Units.val_one, one_smul,
      (deConciniKacSpecialization.K_relations k C ζ).2,
      (deConciniKacSpecialization.K_relations k C ζ).2, add_comm]
  have hE : ∀ i, deConciniKacSpecialization.E k C ζ i ∈
      weightPart k C ζ (Finsupp.single i 1) := fun i μ => by
    simpa [weightExponent] using deConciniKacSpecialization.K_mul_E k C ζ μ i
  have hF : ∀ i, deConciniKacSpecialization.F k C ζ i ∈
      weightPart k C ζ (-Finsupp.single i 1) := fun i μ => by
    rw [map_neg, show weightExponent C μ (Finsupp.single i 1) =
      (RootDatum.rootLattice C).pairing i μ by simp [weightExponent]]
    exact deConciniKacSpecialization.K_mul_F k C ζ μ i
  refine ⟨RootVectorSanity.rootVectorE_mem_graded ζ C (weightPart k C ζ) _ _ _ _ hE hF
    (fun i => hK (Finsupp.single i 1)) (fun i => hK (Finsupp.single i (-1))) w r μ, ?_⟩
  have h := RootVectorSanity.rootVectorF_mem_graded ζ C (weightPart k C ζ) _ _ _ _ hE hF
    (fun i => hK (Finsupp.single i 1)) (fun i => hK (Finsupp.single i (-1))) w r μ
  rwa [map_neg] at h

end Weights

/-- **The root vectors of a simple root are the generators.**  In finite type, over a field of
characteristic zero and at a primitive root of odd order prime to the `d_i`: if the root of a
position of a reduced word is the simple root `α_j`, the root vectors there are `E_j` and `F_j`. -/
theorem rootVectors_eq_generators {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k]
    [CharZero k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) {j : I}
    (hj : C.wordRoot w r = Finsupp.single j 1) :
    deConciniKacSpecialization.posRootVector k C ζ w r = deConciniKacSpecialization.E k C ζ j ∧
      deConciniKacSpecialization.negRootVector k C ζ w r =
        deConciniKacSpecialization.F k C ζ j := by
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ :=
    specRootVector_eq (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hC w r
  let σ : RatFunc ℚ →+* RatFunc k :=
    (IsFractionRing.map (K := RatFunc ℚ) (L := RatFunc k)
      (j := Polynomial.mapRingHom (algebraMap ℚ k))
      (Polynomial.map_injective (algebraMap ℚ k) (algebraMap ℚ k).injective)).comp ratFuncBar
  have hσ : Units.map (σ : RatFunc ℚ →* RatFunc k) LusztigFree.vParameter =
      genericParameter k := by
    apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_coe, σ, RingHom.coe_comp, Function.comp_apply]
    rw [show ratFuncBar ((LusztigFree.vParameter : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X from ?_]
    · rw [← RatFunc.algebraMap_X]
      refine (IsLocalization.map_eq _ _).trans ?_
      rw [Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
      rfl
    · show ratFuncBar ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ : (RatFunc ℚ)ˣ) = _
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, ratFuncBar_X, inv_inv]
  rw [Uq.posRootVector_eq_E_of_ringHom σ hσ hC hw r hj] at hx
  rw [Uq.negRootVector_eq_F_of_ringHom σ hσ hC hw r hj] at hy
  rw [← hx', ← hy', show x = localE C ζ j from Subtype.ext hx,
    show y = localF C ζ j from Subtype.ext hy]
  exact ⟨dckLocalMk_localE j, dckLocalMk_localF j⟩

/-! ### The root vectors of the generic algebra -/

section Generic

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
include hC hl hodd hd hζ

/-- The root vector `E_β` of the specialisation is the class of the one of the generic algebra: a
polynomial multiple `p(v) E_β` with `p(ζ) ≠ 0` lies in the form and has the class
`p(ζ) E_β`. -/
theorem posRootVector_eq_class (w : List I) (r : Fin w.length) :
    ∃ (p : Polynomial k) (y : deConciniKacFormBase k (RootDatum.rootLattice C)),
      p.eval (ζ : k) ≠ 0 ∧
        (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
          algebraMap (Polynomial k) (RatFunc k) p •
            Uq.posRootVector (RatFunc k) (genericParameter k) C w r ∧
        mk k C ζ y = p.eval (ζ : k) • deConciniKacSpecialization.posRootVector k C ζ w r := by
  obtain ⟨x, hx, hx'⟩ :=
    (specRootVector_eq (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hC w r).1
  obtain ⟨p, hp, hm⟩ := exists_smul_mem_formBase x.2
  refine ⟨p, ⟨_, hm⟩, hp, by rw [← hx], ?_⟩
  rw [← hx', dckLocalMk_apply, dckLocalMkFun_eq x hp ⟨_, hm⟩ rfl, smul_smul,
    mul_inv_cancel₀ hp, one_smul]

/-- The root vector `F_β` of the specialisation is the class of the one of the generic algebra. -/
theorem negRootVector_eq_class (w : List I) (r : Fin w.length) :
    ∃ (p : Polynomial k) (y : deConciniKacFormBase k (RootDatum.rootLattice C)),
      p.eval (ζ : k) ≠ 0 ∧
        (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
          algebraMap (Polynomial k) (RatFunc k) p •
            Uq.negRootVector (RatFunc k) (genericParameter k) C w r ∧
        mk k C ζ y = p.eval (ζ : k) • deConciniKacSpecialization.negRootVector k C ζ w r := by
  obtain ⟨x, hx, hx'⟩ :=
    (specRootVector_eq (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hC w r).2
  obtain ⟨p, hp, hm⟩ := exists_smul_mem_formBase x.2
  refine ⟨p, ⟨_, hm⟩, hp, by rw [← hx], ?_⟩
  rw [← hx', dckLocalMk_apply, dckLocalMkFun_eq x hp ⟨_, hm⟩ rfl, smul_smul,
    mul_inv_cancel₀ hp, one_smul]

/-- The root vectors are `T_(w_0) ⋯ T_(w_(r-1))` of the generators at `w_r`, for the automorphisms
of the specialisation that the braid operators induce. -/
theorem rootVectors_eq_foldr (w : List I) (r : Fin w.length) :
    let T := fun i y => braidSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) i y
    deConciniKacSpecialization.posRootVector k C ζ w r =
        (w.take r).foldr T (deConciniKacSpecialization.E k C ζ (w.get r)) ∧
      deConciniKacSpecialization.negRootVector k C ζ w r =
        (w.take r).foldr T (deConciniKacSpecialization.F k C ζ (w.get r)) :=
  specRootVector_eq_foldr (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hC w r

end Generic

end QuantumGroup.DeConciniKacLCenterSanity

end
