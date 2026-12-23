/-
The linking pairing on the classes of a marking.
-/
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PairTransitive
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.PathClass
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinWord

/-!
# The pairing on a marked basis

A marking of the fundamental group of a surface mapped into a collared one gives classes for the
generators. When the twists of the model are carried to twists along bands, the skew part of the
linking pairing on these classes is, up to one sign, the intersection matrix: each transvection
ties it to the class of the band, and the basis vectors and their sums are such classes.

## Main definitions

* `StableMappingClass.markedSum i μ v`: the class of an exponent vector;
* `StableMappingClass.markedForm c i μ`: the linking pairing on the marked generators;
* `StableMappingClass.BandSystem i μ`: bands whose twists act as the twists of the model.

## Main results

* `StableMappingClass.BandSystem.exists_sign`: the form is a Seifert form up to one sign, which
  relates the signs of the letters to those of the bands.
-/

noncomputable section

open Function Matrix
open scoped Manifold ContDiff

namespace StableMappingClass

open StableMappingClass.Torelli (HandleFree)

open BirmanCraggs
open Surface (surfaceRelator)
open Surface.Johnson (Homology wordStabilizer expo)

variable {g : ℕ}

namespace BirmanCraggs

/-- A Seifert form of the intersection pairing, to read the letters. -/
def upperForm (g : ℕ) : Matrix (Idx g) (Idx g) ℤ := Matrix.fromBlocks 0 1 0 0

/-- The upper form is a Seifert form. -/
theorem isSeifertForm_upperForm : IsSeifertForm (upperForm g) := by
  simp [IsSeifertForm, upperForm, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    sub_eq_add_neg, Matrix.fromBlocks_add]

/-- The class of a letter is not zero. -/
theorem classOf_ne_zero [NeZero g] {h : MulAut (HandleFree g)} : classOf h ≠ 0 := fun e => by
  have h1 : actMatrix g h⁻¹ *ᵥ classOf h = baseClass g := by
    rw [classOf, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
  rw [e, mulVec_zero] at h1
  simpa [baseClass] using congrFun h1 (.inl 0)

/-- The form on exponent vectors is the intersection matrix. -/
theorem form_eq_dotProduct (u v : Homology g) :
    Surface.Johnson.form u v = (⇑u ᵥ* Matrix.J (Fin g) ℤ) ⬝ᵥ ⇑v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, Finsupp.coe_add, add_vecMul, add_dotProduct]
  | single x k =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, Finsupp.coe_add, dotProduct_add]
    | single y l =>
      classical
      simp [Surface.Johnson.form, Finsupp.single_eq_pi_single, mul_comm, mul_left_comm]

/-- The partner of a generator in its handle. -/
def partner : Idx g → Idx g := Sum.swap

/-- Pairing a generator with another gives zero off the handle and one sign on it. -/
theorem intersection_row (x y : Idx g) :
    (Pi.single x 1 ᵥ* -Matrix.J (Fin g) ℤ) y =
      if y = partner x then (if x.isLeft then 1 else -1) else 0 := by
  rcases x with a | a <;> rcases y with b | b <;>
    simp [partner, Matrix.neg_apply, Surface.Johnson.J_entries, eq_comm] <;>
    split_ifs <;> simp_all

end BirmanCraggs

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {X : Type*} [TopologicalSpace X] (i : C(X, F)) {x₀ : X}
  (μ : FundamentalGroup X x₀ ≃* HandleFree g)

/-- The classes of the marked generators. -/
def markedFamily (y : Idx g) : loopLattice F :=
  Multiplicative.toAdd (markedClass i x₀ (μ.symm (FreeGroup.of y)))

/-- The combination of the classes of the marked generators. -/
def markedSum : (Idx g → ℤ) →+ loopLattice F :=
  AddMonoidHom.mk' (fun v => ∑ y, v y • markedFamily i μ y) fun v w => by
    simp [add_smul, Finset.sum_add_distrib]

/-- The combination at a vector. -/
theorem markedSum_apply (v : Idx g → ℤ) : markedSum i μ v = ∑ y, v y • markedFamily i μ y := rfl

/-- The combination at a basis vector. -/
theorem markedSum_single (y : Idx g) : markedSum i μ (Pi.single y 1) = markedFamily i μ y := by
  simp [markedSum_apply, Pi.single_apply]

/-- The class of a based loop is that of its exponent vector. -/
theorem markedClass_eq_sum (a : FundamentalGroup X x₀) :
    Multiplicative.toAdd (markedClass i x₀ a) = markedSum i μ (expo (μ a) ·) := by
  suffices h : ∀ f : HandleFree g, Multiplicative.toAdd (markedClass i x₀ (μ.symm f)) =
      markedSum i μ (expo f ·) by
    simpa using h (μ a)
  intro f
  induction f using FreeGroup.induction_on with
  | C1 =>
    rw [map_one, map_one]
    simp [markedSum_apply]
  | of y => simp [markedSum_apply, markedFamily, Finsupp.single_apply]
  | inv_of y ih => simp [markedSum_apply, ih]
  | mul a b iha ihb =>
    rw [map_mul, map_mul, toAdd_mul, iha, ihb, Surface.Johnson.expo_mul]
    exact (map_add (markedSum i μ) _ _).symm

/-- A map which acts in the marking by an automorphism pushes the combinations by its matrix. -/
theorem pushClass_markedSum (f : C(X, X)) (hf : f x₀ = x₀) (Φ : C(F, F))
    (hΦ : ∀ s, Φ (i s) = i (f s)) (α : MulAut (HandleFree g))
    (hα : ∀ a, μ (FundamentalGroup.mapOfEq f hf a) = α (μ a)) (v : Idx g → ℤ) :
    pushClass Φ (markedSum i μ v) = markedSum i μ (actMatrix g α *ᵥ v) := by
  have h : ∀ y, pushClass Φ (markedFamily i μ y) =
      markedSum i μ (fun x => actMatrix g α x y) := fun y => by
    rw [markedFamily, pushClass_markedClass f hf Φ hΦ, markedClass_eq_sum i μ, hα]
    exact congrArg (markedSum i μ) (funext fun x => by simp [actMatrix_apply])
  rw [markedSum_apply, map_sum]
  simp only [map_zsmul, h, markedSum_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_comm (v _)]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The lattice has no torsion. -/
theorem eq_zero_of_smul_eq_zero {k : ℤ} {a : loopLattice F} (h : k • a = 0) (ha : a ≠ 0) :
    k = 0 := by
  by_contra hk
  refine ha (Subtype.ext (DFunLike.ext _ _ fun f => ?_))
  have h' : k * a.1 f = 0 := by simpa using DFunLike.congr_fun (congrArg Subtype.val h) f
  simpa [hk] using h'

variable [T2Space F] (c : Canon.LayerCollar F)

/-- The linking pairing on the marked generators. -/
def markedForm : Matrix (Idx g) (Idx g) ℤ :=
  Matrix.of fun a b => levelPairing c (markedFamily i μ a) (markedFamily i μ b)

omit [T2Space F] in
/-- The pairing of two combinations. -/
theorem levelPairing_markedSum (v w : Idx g → ℤ) :
    levelPairing c (markedSum i μ v) (markedSum i μ w) = v ⬝ᵥ markedForm i μ c *ᵥ w := by
  simp only [markedSum_apply, map_sum, map_zsmul, AddMonoidHom.coe_finsetSum, Finset.sum_apply,
    AddMonoidHom.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, markedForm,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [T2Space F] in
/-- A vanishing combination is in the kernel of the skew part. -/
theorem vecMul_skew_eq_zero {v : Idx g → ℤ} (hv : markedSum i μ v = 0) :
    v ᵥ* (markedForm i μ c - (markedForm i μ c)ᵀ) = 0 := by
  refine funext fun y => ?_
  have h₁ := levelPairing_markedSum i μ c v (Pi.single y 1)
  have h₂ := levelPairing_markedSum i μ c (Pi.single y 1) v
  rw [hv, map_zero, AddMonoidHom.zero_apply, dotProduct_mulVec, dotProduct_single_one] at h₁
  rw [hv, map_zero, single_one_dotProduct] at h₂
  rw [vecMul_sub, Pi.sub_apply, vecMul_transpose, ← h₁, ← h₂, sub_zero, Pi.zero_apply]

/-- Bands for the letters of the model: the twist along the band of a letter acts on the marked
classes as the letter, and its core has the class of the letter. -/
structure BandSystem [NeZero g] where
  /-- The band of a letter. -/
  band : MulAut (HandleFree g) × ℤˣ → Canon.SignedBand F
  core_eq : ∀ l, l.1 ∈ wordStabilizer g →
    (coreLoop (band l)).latticeClass = markedSum i μ (classOf l.1)
  twist_eq : ∀ l, l.1 ∈ wordStabilizer g → ∀ v,
    pushClass ⟨(band l).twist, (band l).twist.contMDiff.continuous⟩ (markedSum i μ v) =
      markedSum i μ (actMatrix g (letterAut l) *ᵥ v)

variable {i μ}

namespace BandSystem

variable [NeZero g] (R : BandSystem i μ)

include R in
/-- Comparison of the transvections of a letter and of its band. -/
theorem letter_relation (l : MulAut (HandleFree g) × ℤˣ) (hl : l.1 ∈ wordStabilizer g)
    (v : Idx g → ℤ) :
    ((l.2 : ℤ) * ((classOf l.1 ᵥ* -Matrix.J (Fin g) ℤ) ⬝ᵥ v) - (letterSign c (R.band l) : ℤ) *
      ((classOf l.1 ᵥ* (markedForm i μ c - (markedForm i μ c)ᵀ)) ⬝ᵥ v)) •
        markedSum i μ (classOf l.1) = 0 := by
  have h := actMatrix_letterAut (w := [l]) (isSeifertForm_upperForm (g := g)) (i := ⟨0, by simp⟩) hl
  rw [letterMatrix, isSeifertForm_upperForm (g := g)] at h
  have e := pushClass_twist_sum c (R.band l) (markedFamily i μ) (S := markedForm i μ c)
    (fun _ _ => rfl) (v := classOf l.1) (R.core_eq l hl) v
  rw [← markedSum_apply, ← markedSum_apply, R.twist_eq l hl v] at e
  have h' : actMatrix g (letterAut l) = 1 - (l.2 : ℤ) •
      vecMulVec (classOf l.1) (classOf l.1 ᵥ* -Matrix.J (Fin g) ℤ) := h
  rw [h', sub_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec,
    vecMulVec_mulVec, map_sub, map_sub, sub_right_inj] at e
  simp only [op_smul_eq_smul, smul_smul] at e
  rw [map_zsmul, map_zsmul] at e
  rw [sub_smul, e, sub_self]

/-- At the class of a letter the skew part is a multiple of the intersection pairing. -/
theorem exists_multiple {h : MulAut (HandleFree g)} (hh : h ∈ wordStabilizer g)
    (R : BandSystem i μ) :
    ∃ k : ℤ, (k = 1 ∨ k = -1 ∨ markedSum i μ (classOf h) = 0) ∧
      classOf h ᵥ* (markedForm i μ c - (markedForm i μ c)ᵀ) =
        k • (classOf h ᵥ* -Matrix.J (Fin g) ℤ) := by
  by_cases h0 : markedSum i μ (classOf h) = 0
  · exact ⟨0, .inr (.inr h0), by rw [vecMul_skew_eq_zero i μ c h0, zero_smul]⟩
  refine ⟨(letterSign c (R.band (h, 1)) : ℤ), ?_, funext fun y => ?_⟩
  · rcases Int.units_eq_one_or (letterSign c (R.band (h, 1))) with e | e <;> simp [e]
  have := eq_zero_of_smul_eq_zero (R.letter_relation c (h, 1) hh (Pi.single y 1)) h0
  simp only [Units.val_one, one_mul, dotProduct_single_one] at this
  rw [Pi.smul_apply, smul_eq_mul]
  have hu : (letterSign c (R.band (h, 1)) : ℤ) * (letterSign c (R.band (h, 1)) : ℤ) = 1 := by
    simp [← Units.val_mul]
  linear_combination (-(letterSign c (R.band (h, 1)) : ℤ)) * this -
    (classOf h ᵥ* (markedForm i μ c - (markedForm i μ c)ᵀ)) y * hu

include R in
/-- With transitivity the skew part is the intersection pairing up to one sign, and this sign
turns the signs of the letters into those of their bands. -/
theorem exists_sign (htr : Torelli.IsPairTransitive g) (hne : ∃ y, markedFamily i μ y ≠ 0) :
    ∃ τ : ℤˣ, IsSeifertForm ((τ : ℤ) • markedForm i μ c) ∧
      ∀ l : MulAut (HandleFree g) × ℤˣ, l.1 ∈ wordStabilizer g →
        letterSign c (R.band l) = τ * l.2 := by
  classical
  set Ω := markedForm i μ c - (markedForm i μ c)ᵀ with hΩ
  set J' := -Matrix.J (Fin g) ℤ with hJ'
  -- every vector with a partner is a class
  have horb : ∀ u w : Idx g → ℤ, (u ᵥ* J') ⬝ᵥ w = 1 →
      ∃ h ∈ wordStabilizer g, classOf h = u := fun u w huw => by
    obtain ⟨φ, hφ, -⟩ := htr 0 (Finsupp.equivFunOnFinite.symm u)
      (Finsupp.equivFunOnFinite.symm w) (by
      rw [form_eq_dotProduct, Finsupp.coe_equivFunOnFinite_symm,
        Finsupp.coe_equivFunOnFinite_symm]
      rw [hJ', vecMul_neg, neg_dotProduct] at huw
      linarith)
    refine ⟨φ.1, φ.2, funext fun y => ?_⟩
    have hy := DFunLike.congr_fun hφ y
    simp only [classOf, baseClass, mulVec_single_one, col_apply, actMatrix_apply] at hy ⊢
    rw [← Johnson.homAction_expo, Surface.Johnson.expo_of]
    exact hy
  have hrow : ∀ u w : Idx g → ℤ, (u ᵥ* J') ⬝ᵥ w = 1 → ∃ k : ℤ,
      (k = 1 ∨ k = -1 ∨ markedSum i μ u = 0) ∧ u ᵥ* Ω = k • (u ᵥ* J') := fun u w huw => by
    obtain ⟨h, hh, rfl⟩ := horb u w huw
    exact exists_multiple c hh R
  -- the multiples on generators agree
  let s : Idx g → ℤ := fun x => if x.isLeft then 1 else -1
  have hs : ∀ x, s x * s x = 1 := fun x => by simp only [s]; split_ifs <;> norm_num
  have hgen : ∀ x, ((Pi.single x 1 : Idx g → ℤ) ᵥ* J') ⬝ᵥ Pi.single (partner x) (s x) = 1 :=
    fun x => by
    rw [dotProduct_single, intersection_row, if_pos rfl]
    exact hs x
  have hsum : ∀ x y, x ≠ y → ((Pi.single x 1 + Pi.single y 1 : Idx g → ℤ) ᵥ* J') ⬝ᵥ
      Pi.single (partner x) (s x) = 1 := fun x y hxy => by
    have hne : partner x ≠ partner y := fun e =>
      hxy (by simpa [partner] using congrArg Sum.swap e)
    rw [dotProduct_single, add_vecMul, Pi.add_apply, intersection_row, intersection_row,
      if_pos rfl, if_neg (c := partner x = partner y) hne, add_zero]
    exact hs x
  choose k hk₁ hk₂ using fun x => hrow _ _ (hgen x)
  have hconst : ∀ x y, k x = k y := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    obtain ⟨m, -, hm⟩ := hrow _ _ (hsum x y hxy)
    rw [add_vecMul, hk₂, hk₂, add_vecMul] at hm
    have key : ∀ a b, a ≠ b → (((Pi.single b 1 : Idx g → ℤ) ᵥ* J')) (partner a) = 0 :=
      fun a b hab => by
      rw [intersection_row, if_neg fun e => hab (by simpa [partner] using congrArg Sum.swap e)]
    have hx := congrFun hm (partner x)
    have hy := congrFun hm (partner y)
    have hd : ∀ a, ((Pi.single a 1 : Idx g → ℤ) ᵥ* J') (partner a) = s a := fun a => by
      rw [intersection_row, if_pos rfl]
    have hs0 : ∀ a, s a ≠ 0 := fun a e => by simpa [e] using hs a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, key x y hxy, key y x hxy.symm,
      hd, mul_zero, add_zero, zero_add] at hx hy
    have e₁ : k x = m := mul_right_cancel₀ (hs0 x) hx
    have e₂ : k y = m := mul_right_cancel₀ (hs0 y) hy
    omega
  obtain ⟨y₀, hy₀⟩ := hne
  have hunit : k y₀ = 1 ∨ k y₀ = -1 := by
    rcases hk₁ y₀ with h | h | h
    exacts [.inl h, .inr h, absurd (by rwa [markedSum_single] at h) hy₀]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, (τ : ℤ) = k y₀ := by
    rcases hunit with h | h
    exacts [⟨1, by simp [h]⟩, ⟨-1, by simp [h]⟩]
  have hΩJ : Ω = (τ : ℤ) • J' := by
    refine Matrix.ext fun a b => ?_
    have := congrFun (hk₂ a) b
    simpa [single_one_vecMul, hτ, hconst a y₀] using this
  have hττ : (τ : ℤ) * τ = 1 := by simp [← Units.val_mul]
  have hseif : IsSeifertForm ((τ : ℤ) • markedForm i μ c) := by
    rw [IsSeifertForm, transpose_smul, ← smul_sub, ← hΩ, hΩJ, smul_smul, hττ, one_smul]
  refine ⟨τ, hseif, fun l hl => ?_⟩
  -- no class of a letter vanishes
  have hne' : markedSum i μ (classOf l.1) ≠ 0 := fun h0 => by
    have e := vecMul_skew_eq_zero i μ c h0
    rw [← hΩ, hΩJ, vecMul_smul] at e
    refine classOf_ne_zero (h := l.1) (Matrix.eq_zero_of_vecMul_eq_zero
      ((Matrix.isUnit_det_J (Fin g) ℤ).ne_zero) ?_)
    rcases Int.units_eq_one_or τ with h | h <;> simpa [h, hJ', vecMul_neg] using e
  refine Units.ext (mul_right_cancel₀ (b := (τ : ℤ)) τ.ne_zero ?_)
  rw [Units.val_mul, show (τ : ℤ) * (l.2 : ℤ) * τ = (l.2 : ℤ) by rw [mul_right_comm, hττ, one_mul]]
  -- compare at a vector meeting the class once
  obtain ⟨y, hy⟩ : ∃ y, (classOf l.1 ᵥ* J') y ≠ 0 := by
    by_contra hall
    push Not at hall
    refine classOf_ne_zero (h := l.1) (Matrix.eq_zero_of_vecMul_eq_zero
      ((Matrix.isUnit_det_J (Fin g) ℤ).ne_zero) (funext fun y => ?_))
    simpa [hJ', vecMul_neg] using hall y
  have h := eq_zero_of_smul_eq_zero (R.letter_relation c l hl (Pi.single y 1)) hne'
  rw [← hΩ, hΩJ, vecMul_smul, dotProduct_single_one, dotProduct_single_one, Pi.smul_apply,
    smul_eq_mul, ← hJ'] at h
  refine mul_right_cancel₀ hy ?_
  linarith

end BandSystem

end StableMappingClass
