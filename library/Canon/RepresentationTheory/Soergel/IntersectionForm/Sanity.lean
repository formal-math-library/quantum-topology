import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphSpan
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.Torsion
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.TwoElements
import Canon.RepresentationTheory.Soergel.IntersectionForm
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Sanity

universe u w

open Module TensorProduct CategoryTheory CategoryTheory.Limits MonoidalCategory
  LaurentPolynomial Idempotents Bimodule

noncomputable section

namespace IntersectionFormSanity

section Form

variable {k h : Type u} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [AddCommGroup h]
  [Module k h] [Module.Finite k h]
  {G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h))}
  {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The negative `-⟨-,-⟩` of an invariant form. -/
def negForm (F : InvariantForm (SymmetricAlgebra.evenGrading k (Dual k h)) G) :
    InvariantForm (SymmetricAlgebra.evenGrading k (Dual k h)) G where
  form := -F.form
  form_smul_left r b b' := by simp only [LinearMap.neg_apply, F.form_smul_left]
  form_mem hb hb' := by simpa only [LinearMap.neg_apply] using neg_mem (F.form_mem hb hb')

/-- The zero invariant form. -/
def zeroForm : InvariantForm (SymmetricAlgebra.evenGrading k (Dual k h)) G where
  form := 0
  form_smul_left _ _ _ := rfl
  form_mem _ _ := zero_mem _

/-- The zero form is never an intersection form. -/
theorem not_isIntersectionForm_zero (P : M.Realization k h) (cs : CoxeterSystem M W) (x : W)
    (ρ : Dual k h) : ¬(zeroForm (G := G)).IsIntersectionForm P cs x ρ := by
  rintro ⟨-, -, ⟨c, hc, hc'⟩, hpos⟩
  have := hpos c hc hc'
  simp only [zeroForm, LinearMap.zero_apply, map_zero, lt_self_iff_false] at this

/-- If `⟨-,-⟩` is an intersection form, `-⟨-,-⟩` is not (the sign is fixed). -/
theorem not_isIntersectionForm_neg (P : M.Realization k h) (cs : CoxeterSystem M W) (x : W)
    (ρ : Dual k h) (F : InvariantForm (SymmetricAlgebra.evenGrading k (Dual k h)) G)
    (hF : F.IsIntersectionForm P cs x ρ) : ¬(negForm F).IsIntersectionForm P cs x ρ := by
  rintro ⟨-, -, -, hpos⟩
  obtain ⟨-, -, ⟨c, hc, hc'⟩, hF'⟩ := hF
  have h1 := hF' c hc hc'
  have h2 := hpos c hc hc'
  simp only [negForm, LinearMap.neg_apply, map_neg] at h2
  linarith

/-- `ρ` is strictly dominant: if `F` is an intersection form for `ρ`, it is not one for `-ρ`
(some `s` exists), although `⟨c, (-ρ)^{ℓ(x)} c⟩ = ⟨c, ρ^{ℓ(x)} c⟩` for `ℓ(x)` even. -/
theorem not_isIntersectionForm_neg_rho [Nonempty B] (P : M.Realization k h)
    (cs : CoxeterSystem M W) (x : W) (ρ : Dual k h)
    (F : InvariantForm (SymmetricAlgebra.evenGrading k (Dual k h)) G)
    (hF : F.IsIntersectionForm P cs x ρ) : ¬F.IsIntersectionForm P cs x (-ρ) := by
  rintro ⟨hneg, -⟩
  obtain s := Classical.arbitrary B
  have h1 := hF.1 s
  have h2 := hneg s
  simp only [LinearMap.neg_apply, Left.neg_pos_iff] at h2
  exact lt_asymm h1 h2

end Form

section BottSamelsonNil

variable {k h : Type u} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] {B W : Type*} [Group W] {M : CoxeterMatrix B} (P : M.Realization k h)
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝒜" => SymmetricAlgebra.evenGrading k (Dual k h)
local notation "ε" => SymmetricAlgebra.algebraMapInv (R := k) (M := Dual k h)

omit [Module.Free k h] [Module.Finite k h] in
theorem algebraMapInv_eq_zero_of_mem {i : ℤ} (hi : i ≠ 0) {r : 𝓡}
    (hr : r ∈ SymmetricAlgebra.evenGrading k (Dual k h) i) : ε r = 0 := by
  rw [SymmetricAlgebra.evenGrading] at hr
  split_ifs at hr with hi'
  · have hn : i.toNat / 2 ≠ 0 := by obtain ⟨hi0, m, rfl⟩ := hi'; omega
    have hm := Submodule.mem_map_of_mem (f := (ε).toLinearMap) hr
    rw [Submodule.map_pow, ← LinearMap.range_comp] at hm
    have h0 : (ε).toLinearMap ∘ₗ SymmetricAlgebra.ι k (Dual k h) = 0 :=
      LinearMap.ext fun φ ↦ SymmetricAlgebra.algebraMapInv_ι φ
    rw [h0, LinearMap.range_zero, ← Submodule.zero_eq_bot, zero_pow hn, Submodule.zero_eq_bot,
      Submodule.mem_bot] at hm
    exact hm
  · rw [Submodule.mem_bot] at hr; rw [hr, map_zero]

omit [Module.Free k h] [Module.Finite k h] in
theorem mem_evenGrading_zero {r : 𝓡} (hr : r ∈ SymmetricAlgebra.evenGrading k (Dual k h) 0) :
    r = algebraMap k 𝓡 (ε r) := by
  rw [SymmetricAlgebra.evenGrading, if_pos ⟨le_rfl, 0, rfl⟩,
    show (0 : ℤ).toNat / 2 = 0 from rfl, pow_zero, Submodule.mem_one] at hr
  obtain ⟨c, rfl⟩ := hr
  simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- `1 ∈ W` acts trivially on `R`. -/
theorem polyAction_one : P.polyAction cs 1 = AlgHom.id k 𝓡 :=
  SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ ↦ by
    simp [CoxeterMatrix.Realization.polyAction, Module.End.one_eq_id, LinearMap.dualMap_id])

omit [Module.Free k h] [Module.Finite k h] in
/-- On one tensor factor, `f ↦ 1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1` is `f ↦ ⊗ f`, inverse to `subsingletonEquiv`. -/
theorem singleAlgHom_zero (f : 𝓡) :
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ 𝓡) 0 f =
      (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 ↦ 𝓡) 0).symm f := by
  rw [PiTensorProduct.subsingletonEquiv_symm_apply']
  change PiTensorProduct.tprod k (MonoidHom.mulSingle (fun _ : Fin 1 ↦ 𝓡) 0 f) = _
  congr 1
  funext j
  rw [Fin.fin_one_eq_zero j]
  simp

/-- `R → BS(∅)`, `f ↦ f` on the one tensor factor. -/
def nilRingHom : 𝓡 →+* P.BottSamelson cs [] :=
  (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [])).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ 𝓡) 0).toRingHom

/-- `R_1 → BS(∅)`, `f ↦ f`. -/
def toBottSamelsonNil :
    (P.gradedStandardBimodule cs 1 0).commBimod →ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs [] where
  toFun m := nilRingHom P cs (show 𝓡 from m)
  map_add' := fun (a b : 𝓡) ↦ map_add (nilRingHom P cs) a b
  map_smul' x m := by
    rw [RingHom.id_apply]
    induction x using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (nilRingHom P cs) (zero_smul (𝓡 ⊗[k] 𝓡) m)).trans
        ((map_zero (nilRingHom P cs)).trans (zero_smul (𝓡 ⊗[k] 𝓡)
          (nilRingHom P cs (show 𝓡 from m) : P.BottSamelson cs [])).symm)
    | tmul a b =>
      change nilRingHom P cs (a * P.polyAction cs 1 b * (show 𝓡 from m)) =
        (show P.BottSamelson cs [] from Ideal.Quotient.mk (P.bottSamelsonIdeal cs [])
          (Algebra.TensorProduct.productMap
          (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ 𝓡) 0)
          (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ 𝓡) 0) (a ⊗ₜ b))) *
        nilRingHom P cs (show 𝓡 from m)
      rw [polyAction_one, AlgHom.id_apply, Algebra.TensorProduct.productMap_apply_tmul,
        map_mul, map_mul]
      rfl
    | add x y hx hy =>
      exact (congrArg (nilRingHom P cs) (add_smul x y m)).trans
        ((map_add (nilRingHom P cs) _ _).trans
          ((congrArg₂ (· + ·) hx hy).trans (add_smul _ _ _).symm))

theorem toBottSamelsonNil_bijective : Function.Bijective (toBottSamelsonNil P cs) := by
  have hI : P.bottSamelsonIdeal cs [] = ⊥ :=
    Ideal.span_eq_bot.2 fun _ ⟨i, _⟩ ↦ absurd i.2 (Nat.not_lt_zero _)
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · have h := Ideal.Quotient.eq.1 hab
    rw [hI, Ideal.mem_bot, sub_eq_zero] at h
    change PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ 𝓡) 0 (show 𝓡 from a) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ 𝓡) 0 (show 𝓡 from b) at h
    rw [singleAlgHom_zero, singleAlgHom_zero] at h
    exact (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 ↦ 𝓡) 0).symm.injective h
  · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 ↦ 𝓡) 0 t, ?_⟩
    change Ideal.Quotient.mk _ (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 1 ↦ 𝓡) 0 _) = _
    rw [singleAlgHom_zero, LinearEquiv.symm_apply_apply]

/-- `R_1 = BS(∅)` as a degree-`0` graded summand. -/
theorem isGradedSummand_nil :
    P.IsGradedSummand cs (P.gradedStandardBimodule cs 1 0) [] 0 := by
  let e := LinearEquiv.ofBijective (toBottSamelsonNil P cs) (toBottSamelsonNil_bijective P cs)
  have he : ∀ f : 𝓡, nilRingHom P cs f =
      Ideal.Quotient.mk _ (PiTensorProduct.tprod k fun _ ↦ f) := fun f ↦ by
    change Ideal.Quotient.mk _ (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 1 ↦ 𝓡) 0 f) = _
    rw [singleAlgHom_zero, PiTensorProduct.subsingletonEquiv_symm_apply']
    rfl
  have hs : ∀ g : Fin (([] : List B).length + 1) → ℤ, ∑ j, g j = g 0 :=
    fun g ↦ Fin.sum_univ_one g
  refine ⟨e.toLinearMap, e.symm.toLinearMap, LinearMap.ext fun m ↦ e.symm_apply_apply m,
    fun i ↦ ⟨fun m hm ↦ ?_, fun b hb ↦ ?_⟩⟩
  · change (show 𝓡 from m) ∈ 𝒜 (i + 0) at hm
    change nilRingHom P cs (show 𝓡 from m) ∈ _
    rw [SymmetricAlgebra.evenGrading] at hm
    split_ifs at hm with hi
    · rw [he]
      refine AddSubgroup.subset_closure ⟨fun _ ↦ m, fun _ ↦ (i + 0).toNat / 2, fun _ ↦ hm, ?_, rfl⟩
      obtain ⟨hi0, n, hn⟩ := hi
      rw [hs]
      simp only [List.length_nil, Nat.cast_zero, sub_zero]
      omega
    · rw [Submodule.mem_bot] at hm
      rw [show nilRingHom P cs (show 𝓡 from m) = 0 from
        (congrArg (nilRingHom P cs) hm).trans (map_zero _)]
      exact zero_mem _
  · refine AddSubgroup.closure_induction (p := fun b _ ↦ e.symm b ∈ _) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨f, n, hf, hn, rfl⟩
      have hf0 : f = fun _ ↦ f 0 := funext fun j ↦ by rw [Fin.fin_one_eq_zero j]
      rw [hf0, ← he]
      have h0 : e.symm (nilRingHom P cs (f 0)) = f 0 := e.symm_apply_apply (f 0)
      rw [h0]
      change f 0 ∈ 𝒜 (i + 0)
      rw [hs] at hn
      simp only [List.length_nil, Nat.cast_zero, sub_zero] at hn
      rw [SymmetricAlgebra.evenGrading, if_pos ⟨by omega, n 0, by omega⟩,
        show (i + 0).toNat / 2 = n 0 by omega]
      exact hf 0
    · rw [map_zero]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x _ hx; rw [map_neg]; exact neg_mem hx

end BottSamelsonNil

section FormOne

variable {k h : Type u} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {B W : Type*} [Group W] {M : CoxeterMatrix B}
  (P : M.Realization k h) (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝒜" => SymmetricAlgebra.evenGrading k (Dual k h)
local notation "ε" => SymmetricAlgebra.algebraMapInv (R := k) (M := Dual k h)

/-- The multiplication form `⟨f, g⟩ = f g` on `R_1`. -/
def mulForm : InvariantForm 𝒜 (P.gradedStandardBimodule cs 1 0) where
  form := LinearMap.mk₂ 𝓡 (fun (a b : 𝓡) ↦ a * b) (fun (a a' b : 𝓡) ↦ add_mul a a' b)
    (fun (r a b : 𝓡) ↦ by
      change 1 * P.polyAction cs 1 r * a * b = r * (a * b)
      rw [polyAction_one, AlgHom.id_apply, one_mul, mul_assoc])
    (fun (a b b' : 𝓡) ↦ mul_add a b b')
    (fun (r a b : 𝓡) ↦ by
      change a * (1 * P.polyAction cs 1 r * b) = r * (a * b)
      rw [polyAction_one, AlgHom.id_apply, one_mul, mul_left_comm])
  form_smul_left r b b' := by
    change r * P.polyAction cs 1 1 * (show 𝓡 from b) * (show 𝓡 from b') =
      (show 𝓡 from b) * (r * P.polyAction cs 1 1 * (show 𝓡 from b'))
    rw [mul_comm _ (show 𝓡 from b), mul_assoc]
  form_mem {i j b b'} hb hb' := by
    change (show 𝓡 from b) ∈ 𝒜 (i + 0) at hb
    change (show 𝓡 from b') ∈ 𝒜 (j + 0) at hb'
    rw [add_zero] at hb hb'
    exact SetLike.GradedMul.mul_mem hb hb'

/-- Positive instance at `x = 1`: for `ρ` strictly dominant, the multiplication form on
`R_1 = B_1` is the intersection form (`BS(∅) = R`, `c = 1`, `⟨c, c⟩ = c² > 0`). -/
theorem isIntersectionForm_one (ρ : Dual k h) (hρ : ∀ s, 0 < ρ (P.coroot s)) :
    (mulForm P cs).IsIntersectionForm P cs 1 ρ := by
  have hpos : ∀ n ∈ (P.gradedStandardBimodule cs 1 0).rightPositive, ε (show 𝓡 from n) = 0 := by
    intro n hn
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨i, r, b, hi, hr, rfl⟩ := hn
      change ε (1 * P.polyAction cs 1 r * (show 𝓡 from b)) = 0
      rw [polyAction_one, AlgHom.id_apply, map_mul, map_mul,
        algebraMapInv_eq_zero_of_mem hi.ne' hr, mul_zero, zero_mul]
    | zero => exact map_zero _
    | add x y _ _ hx hy =>
      exact (map_add ε (show 𝓡 from x) (show 𝓡 from y)).trans (by rw [hx, hy, add_zero])
    | smul a x _ hx =>
      change ε (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) ((P.polyAction cs 1).comp
        (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom) a * (show 𝓡 from x)) = 0
      rw [map_mul, hx, mul_zero]
  refine ⟨hρ, ⟨inferInstanceAs (Nontrivial 𝓡), fun e he _ ↦ ?_, fun ω hω h1 ↦ ?_,
    fun ω d hω ↦ ?_⟩, ⟨show 𝓡 from 1, ?_, fun h ↦ ?_⟩, fun c hc hc' ↦ ?_⟩
  · have hsm : ∀ m : (P.gradedStandardBimodule cs 1 0).commBimod,
        e m = (show 𝓡 from m) * (show 𝓡 from e (show 𝓡 from 1)) := fun m ↦ by
      have h1 : m = ((show 𝓡 from m) ⊗ₜ[k] (1 : 𝓡)) •
          (show (P.gradedStandardBimodule cs 1 0).commBimod from (1 : 𝓡)) := by
        change (show 𝓡 from m) = (show 𝓡 from m) * P.polyAction cs 1 1 * 1
        rw [map_one, mul_one, mul_one]
      conv_lhs => rw [h1]
      rw [map_smul]
      change (show 𝓡 from m) * P.polyAction cs 1 1 * _ = _
      rw [map_one, mul_one]
    have hc : IsIdempotentElem (show 𝓡 from e (show 𝓡 from 1)) := by
      have := LinearMap.congr_fun he (show 𝓡 from 1)
      exact (hsm (e (show 𝓡 from 1))).symm.trans this
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with h0 | h0
    · exact Or.inl (LinearMap.ext fun m ↦ by rw [hsm, h0, mul_zero]; rfl)
    · exact Or.inr (LinearMap.ext fun m ↦ by rw [hsm, h0, mul_one]; rfl)
  · obtain rfl : ω = [] := List.eq_nil_of_length_eq_zero (hω.symm.trans (by rw [h1, cs.length_one]))
    exact isGradedSummand_nil P cs
  · rw [cs.length_one] at hω; exact absurd hω (Nat.not_lt_zero _)
  · change (1 : 𝓡) ∈ 𝒜 (-(cs.length 1 : ℤ) + 0)
    rw [cs.length_one, Nat.cast_zero, neg_zero, add_zero]
    exact SetLike.GradedOne.one_mem
  · exact one_ne_zero ((map_one ε).symm.trans (hpos _ h))
  · change (show 𝓡 from c) ∈ 𝒜 (-(cs.length 1 : ℤ) + 0) at hc
    rw [cs.length_one, Nat.cast_zero, neg_zero, add_zero] at hc
    have hne : ε (show 𝓡 from c) ≠ 0 := fun h0 ↦ hc' (by
      have hc0 : (show 𝓡 from c) = 0 := by rw [mem_evenGrading_zero hc, h0, map_zero]
      rw [show c = 0 from hc0]
      exact zero_mem _)
    rw [cs.length_one, pow_zero]
    change 0 < ε ((show 𝓡 from c) * (1 * P.polyAction cs 1 1 * (show 𝓡 from c)))
    rw [map_one, mul_one, one_mul, map_mul]
    exact mul_self_pos.2 hne

end FormOne

section FormOneA1

/-- The realization of `A₁` on `𝔥 = ℚ`: `α_s^∨ = 1`, `α_s = 2 · id`. -/
def realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by simp
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦ Module.involutive_preReflection (by simp) v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- Concrete positive instance: `A₁` over `ℚ`, `ρ = id` strictly dominant (`ρ(α_s^∨) = 1 > 0`);
the multiplication form on `R_1` is the intersection form on `B_1`. -/
theorem isIntersectionForm_one_A1 :
    (mulForm realA1 (CoxeterMatrix.A 1).toCoxeterSystem).IsIntersectionForm realA1
      (CoxeterMatrix.A 1).toCoxeterSystem 1 LinearMap.id :=
  isIntersectionForm_one _ _ _ fun _ ↦ by simp [realA1]

end FormOneA1

section Diagrammatic

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel.{_, w} cs)

local notation "𝓟" => CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1) fun _ _ _ ↦ rfl
local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "ε" => SymmetricAlgebra.algebraMapInv (R := k) (M := Dual k h)

open CoxeterMatrix.Realization.DiagrammaticHeckeModel

/-- A grading puts the boxes of `R_i` in degree `i`: `R_{2n}` is spanned by products of `n` linear
forms, whose boxes have degree `2`, and `R_i = 0` for `i` odd or negative. -/
theorem box_mem_deg (G : D.Grading) {i : ℤ} {f : 𝓡}
    (hf : f ∈ SymmetricAlgebra.evenGrading k (Dual k h) i) :
    (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ∈ G.deg _ _ i := by
  have key : ∀ n : ℕ, ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n,
      (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ∈ G.deg _ _ (2 * n) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      rw [pow_zero, Submodule.mem_one] at hf
      obtain ⟨c, rfl⟩ := hf
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Nat.cast_zero, mul_zero]
      exact Submodule.smul_mem _ c (G.id_mem (𝟙_ D.C))
    | succ n ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
      · obtain ⟨x, rfl⟩ := hb
        rw [map_mul, End.mul_def, show (2 * ((n + 1 : ℕ) : ℤ)) = 2 + 2 * n by push_cast; ring]
        exact G.comp_mem (G.box_mem x) (ih a ha)
      · rw [map_add]; exact add_mem ha hb
  rw [SymmetricAlgebra.evenGrading] at hf
  split_ifs at hf with hi
  · have hk := key _ _ hf
    rwa [show (2 * ((i.toNat / 2 : ℕ) : ℤ)) = i by obtain ⟨hi0, m, hm⟩ := hi; omega] at hk
  · rw [Submodule.mem_bot] at hf
    rw [hf, map_zero]
    exact zero_mem _

/-- `Σᵢ 0 · vⁱ = 0`. -/
theorem multiplicityPoly_zero : multiplicityPoly (fun _ : ℤ ↦ 0) = 0 := by
  unfold multiplicityPoly
  rw [dif_pos (by simp)]
  ext n
  rfl

/-- `grk_R(N / L) = 0` when `N ⊆ R₊ Hom + L`. -/
theorem gradedRank_eq_zero_of_le [Nontrivial k] (G : D.Grading) {X Y : D.C}
    {N L : Submodule k (X ⟶ Y)} (hN : N ≤ D.augmentationMultiples X Y ⊔ L) :
    D.gradedRank G N L = 0 := by
  have hz : ∀ i, finrank k (↥(N ⊓ G.deg X Y i) ⧸
      (D.augmentationMultiples X Y ⊔ L).comap (N ⊓ G.deg X Y i).subtype) = 0 := by
    intro i
    have htop : (D.augmentationMultiples X Y ⊔ L).comap (N ⊓ G.deg X Y i).subtype = ⊤ :=
      eq_top_iff.2 fun n _ ↦ hN (Submodule.mem_inf.1 n.2).1
    have := Submodule.Quotient.subsingleton_iff.2 htop
    rw [Module.finrank, rank_subsingleton', map_zero]
  simp only [gradedRank, hz, multiplicityPoly_zero, map_zero]

/-- A quotient `N / L` with `N ⊆ L` has graded rank `0`. -/
theorem gradedRank_eq_zero_of_le_right [Nontrivial k] (G : D.Grading) {X Y : D.C}
    {N L : Submodule k (X ⟶ Y)} (hN : N ≤ L) : D.gradedRank G N L = 0 :=
  gradedRank_eq_zero_of_le D G (hN.trans le_sup_right)

/-- `grk_R` kills `R₊`-multiples: `N ⊆ R₊ Hom` has graded rank `0` (not graded `k`-dimension). -/
theorem gradedRank_augmentation [Nontrivial k] (G : D.Grading) {X Y : D.C}
    {N : Submodule k (X ⟶ Y)} (hN : N ≤ D.augmentationMultiples X Y) :
    D.gradedRank G N ⊥ = 0 :=
  gradedRank_eq_zero_of_le D G (hN.trans le_sup_left)

/-- The zero object `(X(m), 0)` of `Kar(D)` has character `0`. -/
theorem diagrammaticCharacter_zero [Nontrivial k] (G : D.Grading) (X : D.C) (m : ℤ) :
    D.diagrammaticCharacter G ⟨(⟨X, m⟩ : G.Shifted), 0, by simp⟩ = 0 := by
  refine smul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_)
  rw [gradedRank_eq_zero_of_le_right D G, zero_smul]
  intro f hf
  rw [Submodule.mem_comap] at hf
  change (0 : X ⟶ X) ≫ f - f ∈ _ at hf
  simp only [zero_comp, zero_sub, neg_mem_iff] at hf
  exact hf

/-- The shift `(X(m + n), e)` of `(X(m), e)`. -/
def shiftKaroubi (G : D.Grading) (X : Karoubi G.Shifted) (n : ℤ) : Karoubi G.Shifted :=
  ⟨⟨X.X.obj, X.X.shift + n⟩, ⟨X.p.1, by
    have hp : X.p.1 ∈ G.deg X.X.obj X.X.obj 0 := by simpa using X.p.2
    simpa using hp⟩, Subtype.ext (show X.p.1 ≫ X.p.1 = X.p.1 from congrArg Subtype.val X.idem)⟩

/-- Shifts: `ch(B(n)) = vⁿ ch(B)`. -/
theorem diagrammaticCharacter_shift (G : D.Grading) (X : Karoubi G.Shifted) (n : ℤ) :
    D.diagrammaticCharacter G (shiftKaroubi D G X n) =
      (T n : ℤ[T;T⁻¹]) • D.diagrammaticCharacter G X := by
  simp only [diagrammaticCharacter, shiftKaroubi]
  rw [smul_smul, ← T_add, add_comm n]
  rfl

/-- The zero object `(X(m), 0)` of `Kar(D)` is not `B_w`. -/
theorem not_isIndecomposableSummand_zero (G : D.Grading) (w : W) (X : D.C) (m : ℤ) :
    ¬D.IsIndecomposableSummand G w ⟨(⟨X, m⟩ : G.Shifted), 0, by simp⟩ := by
  rintro ⟨⟨hz, -⟩, -⟩
  exact hz ((IsZero.iff_id_eq_zero _).2 (Karoubi.hom_ext _ _ rfl))

/-- The product is antilinear in the first variable: `(v b_i, b_j) = v⁻¹ (b_i, b_j)`. -/
theorem semilinearProduct_smul_left (G : D.Grading) (i j : FreeMonoid B) :
    D.semilinearProduct G (MonoidAlgebra.single i (T 1)) (MonoidAlgebra.single j 1) =
      T (-1) * D.semilinearProduct G (MonoidAlgebra.single i 1) (MonoidAlgebra.single j 1) := by
  simp only [semilinearProduct, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index, Finsupp.sum_single_index,
    Finsupp.sum_single_index]
  · rw [invert_T, map_one, mul_one, mul_one, one_mul]
  all_goals simp only [map_zero, zero_mul, mul_zero, Finsupp.sum, Finset.sum_const_zero]

/-- The product is linear in the second variable: `(b_i, v b_j) = v (b_i, b_j)`. -/
theorem semilinearProduct_smul_right (G : D.Grading) (i j : FreeMonoid B) :
    D.semilinearProduct G (MonoidAlgebra.single i 1) (MonoidAlgebra.single j (T 1)) =
      T 1 * D.semilinearProduct G (MonoidAlgebra.single i 1) (MonoidAlgebra.single j 1) := by
  simp only [semilinearProduct, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index, Finsupp.sum_single_index,
    Finsupp.sum_single_index]
  · rw [map_one]; ring
  all_goals simp only [map_zero, zero_mul, mul_zero, Finsupp.sum, Finset.sum_const_zero]

omit [Module.Free k h] [Module.Finite k h] in
/-- A reduced word of `1` is empty. -/
theorem eq_nil_of_isReduced_one {ω : List B} (hω : cs.IsReduced ω) (h1 : cs.wordProd ω = 1) :
    ω = [] :=
  List.eq_nil_of_length_eq_zero (hω.symm.trans (by rw [h1, cs.length_one]))

omit [Module.Free k h] [Module.Finite k h] in
/-- The chosen reduced word of `1` is empty. -/
theorem choose_isReduced_one : (cs.exists_isReduced 1).choose = [] := by
  obtain ⟨h1, h2⟩ := (cs.exists_isReduced 1).choose_spec
  exact eq_nil_of_isReduced_one h1 h2.symm

/-- `1 ≤ y` in the Bruhat order. -/
theorem one_bruhatLE (y : W) : cs.BruhatLE 1 y := by
  induction hn : cs.length y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
  by_cases hy : y = 1
  · subst hy; exact Relation.ReflTransGen.refl
  · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hy
    exact (ih _ (hn ▸ hi) (y * cs.simple i) rfl).tail
      ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], hi⟩

/-- `y ≤ 1` forces `y = 1`. -/
theorem eq_one_of_bruhatLE_one {y : W} (h : cs.BruhatLE y 1) : y = 1 := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨a, -, t, -, -, hlt⟩
  · exact h.symm
  · simp at hlt

/-- A left box on `𝟙` is the box. -/
theorem leftBox_unit (r : 𝓡) : (λ_ (𝟙_ D.C)).inv ≫ (D.gens.box r : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ 𝟙_ D.C ≫
    (λ_ (𝟙_ D.C)).hom = D.gens.box r := by
  rw [MonoidalCategory.whiskerRight_id, unitors_equal, unitors_inv_equal]
  simp

/-- Every degree-`i` endomorphism of `𝟙` is a box of degree `i`, when `box` is onto. -/
theorem exists_box_of_mem (G : D.Grading) (hbox : Function.Surjective D.gens.box)
    {i : ℤ} {φ : 𝟙_ D.C ⟶ 𝟙_ D.C} (hφ : φ ∈ G.deg _ _ i) :
    ∃ r ∈ SymmetricAlgebra.evenGrading k (Dual k h) i, D.gens.box r = φ := by
  let A : ℤ → Submodule k (𝟙_ D.C ⟶ 𝟙_ D.C) := fun j ↦
    (SymmetricAlgebra.evenGrading k (Dual k h) j).map (D.gens.box.toLinearMap : 𝓡 →ₗ[k] End _)
  have hAB : ∀ j, A j ≤ G.deg _ _ j := by
    rintro j _ ⟨r, hr, rfl⟩; exact box_mem_deg D G hr
  have hA : ⨆ j, A j = ⊤ := by
    rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal
      (SymmetricAlgebra.evenGrading k (Dual k h))).submodule_iSup_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 hbox
  have hφ' : φ ∈ A i ⊔ ⨆ (j) (_ : j ≠ i), A j := by
    rw [← iSup_split_single A i, hA]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hφ'
  have hb' : b ∈ G.deg _ _ i := by
    simpa using sub_mem hφ (hAB i ha)
  have hb'' : b ∈ ⨆ (j) (_ : j ≠ i), G.deg (𝟙_ D.C) (𝟙_ D.C) j :=
    iSup₂_mono (fun j _ ↦ hAB j) hb
  have h0 := ((G.isInternal _ _).submodule_iSupIndep i).le_bot ⟨hb', hb''⟩
  rw [Submodule.mem_bot] at h0
  obtain ⟨r, hr, rfl⟩ := ha
  exact ⟨r, hr, by rw [h0, add_zero]; rfl⟩

/-- `R₊ End(𝟙)` consists of boxes of augmentation `0`. -/
theorem exists_box_of_mem_augmentationMultiples (hbox : Function.Surjective D.gens.box)
    {φ : 𝟙_ D.C ⟶ 𝟙_ D.C} (hφ : φ ∈ D.augmentationMultiples _ _) :
    ∃ r, ε r = 0 ∧ D.gens.box r = φ := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨r, f, hr, rfl⟩ := hφ
    obtain ⟨s, rfl⟩ := hbox f
    refine ⟨s * r, by rw [map_mul, hr, mul_zero], ?_⟩
    have := congrArg (· ≫ D.gens.box s) (leftBox_unit D r)
    simp only [Category.assoc] at this
    rw [map_mul, End.mul_def, ← this]
  | zero => exact ⟨0, map_zero _, map_zero _⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨r, hr, rfl⟩ := hφ; obtain ⟨s, hs, rfl⟩ := hψ
    exact ⟨r + s, by rw [map_add, hr, hs, add_zero], map_add _ _ _⟩
  | smul c φ _ hφ =>
    obtain ⟨r, hr, rfl⟩ := hφ
    exact ⟨c • r, by rw [map_smul, hr, smul_zero], map_smul _ _ _⟩

/-- `Σᵢ δ_{i,0} vⁱ = 1`. -/
theorem multiplicityPoly_delta : multiplicityPoly (fun i : ℤ ↦ if i = 0 then 1 else 0) = 1 := by
  unfold multiplicityPoly
  rw [dif_pos ((Set.finite_singleton 0).subset fun i hi ↦ by
    by_contra h; exact hi (if_neg h))]
  ext n
  change (if n = 0 then 1 else 0) = _
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- Core case (`w = 1` summand of `ch(𝟙)`): `grk_R End(𝟙) = 1` when `box : R → End(𝟙)` is
bijective — degree `0` only, `End⁰(𝟙) = k`, positive degrees in `R₊ End(𝟙)`. -/
theorem gradedRank_unit [Nontrivial k] (G : D.Grading)
    (hbox : Function.Bijective D.gens.box) :
    D.gradedRank G (X := 𝟙_ D.C) (Y := 𝟙_ D.C) ⊤ ⊥ = 1 := by
  have hf : (fun i ↦ finrank k (↥(⊤ ⊓ G.deg (𝟙_ D.C) (𝟙_ D.C) i) ⧸
      (D.augmentationMultiples (𝟙_ D.C) (𝟙_ D.C) ⊔ ⊥).comap
        (⊤ ⊓ G.deg (𝟙_ D.C) (𝟙_ D.C) i).subtype)) = fun i ↦ if i = 0 then 1 else 0 := by
    funext i
    split_ifs with hi
    · subst hi
      set N := ⊤ ⊓ G.deg (𝟙_ D.C) (𝟙_ D.C) 0
      set L := (D.augmentationMultiples (𝟙_ D.C) (𝟙_ D.C) ⊔ ⊥).comap N.subtype
      have h1 : 𝟙 (𝟙_ D.C) ∈ N := ⟨Submodule.mem_top, G.id_mem _⟩
      have hbox1 : ∀ c : k, c • 𝟙 (𝟙_ D.C) = D.gens.box (algebraMap k 𝓡 c) := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, End.one_def]
      let f : k →ₗ[k] (↥N ⧸ L) := L.mkQ ∘ₗ LinearMap.toSpanSingleton k N ⟨_, h1⟩
      have hinj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro c hc
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, sup_bot_eq] at hc
        obtain ⟨r, hr, he⟩ := exists_box_of_mem_augmentationMultiples D hbox.2 hc
        have hrc : r = algebraMap k 𝓡 c := hbox.1 (he.trans (hbox1 c))
        rw [hrc, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hr
        exact hr
      have hsurj : Function.Surjective f := by
        intro q
        obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.mkQ_surjective L q
        obtain ⟨r, hr, rfl⟩ := exists_box_of_mem D G hbox.2 hφ.2
        refine ⟨ε r, congrArg L.mkQ (Subtype.ext ?_)⟩
        change ε r • 𝟙 (𝟙_ D.C) = _
        rw [hbox1, ← mem_evenGrading_zero hr]
      rw [← (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_self]
    · have htop : (D.augmentationMultiples (𝟙_ D.C) (𝟙_ D.C) ⊔ ⊥).comap
          (⊤ ⊓ G.deg (𝟙_ D.C) (𝟙_ D.C) i).subtype = ⊤ := by
        refine eq_top_iff.2 fun n _ ↦ ?_
        obtain ⟨r, hr, hn⟩ := exists_box_of_mem D G hbox.2 n.2.2
        rw [Submodule.mem_comap, sup_bot_eq, Submodule.coe_subtype, ← hn]
        exact Submodule.subset_span ⟨r, 𝟙 _, algebraMapInv_eq_zero_of_mem hi hr,
          by rw [Category.comp_id, leftBox_unit]⟩
      have := Submodule.Quotient.subsingleton_iff.2 htop
      rw [Module.finrank, rank_subsingleton', map_zero]
  unfold gradedRank
  rw [hf, multiplicityPoly_delta, map_one]

/-- Degenerate case (the empty monomial): `(b_∅, b_∅) = grk End(𝟙) = 1` when `k` is nontrivial
and `box : R → End(𝟙)` is bijective. Reaches the factor `grk Hom(B_i, B_j)` and the encoding
`b_∅ ↦ 𝟙`. -/
theorem semilinearProduct_one_one [Nontrivial k] (G : D.Grading)
    (hbox : Function.Bijective D.gens.box) :
    D.semilinearProduct G (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) = 1 := by
  simp only [semilinearProduct, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · rw [map_one, one_mul, one_mul]
    exact gradedRank_unit D G hbox
  all_goals simp only [map_zero, zero_mul, mul_zero, Finsupp.sum, Finset.sum_const_zero]

/-- Positive instance: `𝟙 = B_1` (`k` a domain, `box : R → End(𝟙)` onto, so `End⁰(𝟙) ⊆ R` is a
domain with idempotents `0`, `1`). -/
theorem isIndecomposableSummand_unit [IsDomain k] (G : D.Grading)
    (hbox : Function.Surjective D.gens.box) :
    D.IsIndecomposableSummand G 1 ((toKaroubi _).obj (⟨𝟙_ D.C, 0⟩ : G.Shifted)) := by
  have hid : ∀ {e : (toKaroubi G.Shifted).obj (⟨𝟙_ D.C, 0⟩ : G.Shifted) ⟶
      (toKaroubi G.Shifted).obj ⟨𝟙_ D.C, 0⟩} {r : 𝓡},
      D.gens.box r = e.f.1 → (r = 0 → e = 0) ∧ (r = 1 → e = 𝟙 _) := fun {e r} he ↦
    ⟨fun hr ↦ Karoubi.hom_ext _ _ (Subtype.ext (by rw [← he, hr, map_zero]; rfl)),
      fun hr ↦ Karoubi.hom_ext _ _ (Subtype.ext (by rw [← he, hr, map_one]; rfl))⟩
  refine ⟨⟨fun hz ↦ ?_, fun e he ↦ ?_⟩, fun ω hω h1 ↦ ?_, fun ω d hω ↦ ?_⟩
  · have h := congrArg (fun e ↦ e.f.1) (hz.eq_of_src (𝟙 _) 0)
    have h' : D.gens.box 1 = D.gens.box 0 := by rw [map_one, map_zero]; exact h
    exact one_ne_zero (D.box_injective h')
  · obtain ⟨r, hr⟩ := hbox e.f.1
    have hrr : r * r = r := D.box_injective (by
      rw [map_mul, End.mul_def, hr]; exact congrArg (fun e ↦ e.f.1) he)
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hrr with h0 | h0
    · exact Or.inl ((hid hr).1 h0)
    · exact Or.inr ((hid hr).2 h0)
  · obtain rfl := eq_nil_of_isReduced_one hω h1.symm
    exact ⟨Retract.refl _⟩
  · rw [cs.length_one] at hω; omega

omit [Module.Free k h] [Module.Finite k h] in
/-- `H_1 = 1`. -/
theorem iwahoriHeckeStandard_one : cs.iwahoriHeckeStandard 𝓟 1 = 1 := by
  unfold CoxeterSystem.iwahoriHeckeStandard
  obtain ⟨h1, h2⟩ := Classical.choose_spec (cs.exists_isReduced (1 : W))
  generalize Classical.choose (cs.exists_isReduced (1 : W)) = c at h1 h2 ⊢
  obtain rfl := eq_nil_of_isReduced_one h1 h2.symm
  rfl

/-- `ch(𝟙) = H_1 = 1`, in hypothesis form: `k` nontrivial, `box : R → End(𝟙)` bijective, and
every `𝟙 → B_w̲` (`w ≠ 1`) in `LL_{≱w}`, so only the summand `grk End(𝟙) = 1` survives. -/
theorem diagrammaticCharacter_unit [Nontrivial k] (G : D.Grading)
    (hbox : Function.Bijective D.gens.box)
    (hL : ∀ w : W, w ≠ 1 → ∀ f : 𝟙_ D.C ⟶ D.word (cs.exists_isReduced w).choose,
      f ∈ D.cellularIdeal {y | ¬cs.BruhatLE w y}
        (CoxeterMatrix.Realization.isBruhatIdeal_compl_ge cs w) _ _) :
    D.diagrammaticCharacter G ((toKaroubi _).obj (⟨𝟙_ D.C, 0⟩ : G.Shifted)) = 1 := by
  simp only [diagrammaticCharacter, toKaroubi_obj_X, toKaroubi_obj_p]
  rw [T_zero, one_smul, finsum_eq_single _ 1 fun w hw ↦ by
    rw [gradedRank_eq_zero_of_le_right D G (fun f _ ↦ hL w hw f), zero_smul],
    iwahoriHeckeStandard_one]
  obtain ⟨h1, h2⟩ := (cs.exists_isReduced (1 : W)).choose_spec
  generalize (cs.exists_isReduced (1 : W)).choose = c at h1 h2 ⊢
  obtain rfl := eq_nil_of_isReduced_one h1 h2.symm
  have hL1 : D.cellularIdeal {y | ¬cs.BruhatLE 1 y}
      (CoxeterMatrix.Realization.isBruhatIdeal_compl_ge cs 1) (𝟙_ D.C) (D.word []) = ⊥ :=
    Submodule.span_eq_bot.2 fun _ ⟨y, _, hy, _⟩ ↦ (hy (one_bruhatLE _)).elim
  have hN : (⊥ : Submodule k (𝟙_ D.C ⟶ D.word [])).comap
      (Linear.leftComp k (D.word []) (𝟙 (𝟙_ D.C)) - LinearMap.id) = ⊤ :=
    eq_top_iff.2 fun f _ ↦ by simp [Linear.leftComp]
  rw [hL1]
  erw [hN]
  have hg : D.gradedRank G (X := 𝟙_ D.C) (Y := D.word []) ⊤ ⊥ = 1 := gradedRank_unit D G hbox
  rw [hg]
  exact one_smul _ _

/-- The element torsion compares `ᵖH_s` with, at a simple `s`: `Σ_{y ≤ s} p̄_{y,s} H_y = H_s + v`
(`p_{1,s} = v⁻¹`, Canon's `klPolynomial_one_simple`, and `p_{s,s} = 1`), Soergel's `H̲_s`. -/
theorem klElement_simple (s : B) :
    ∑ᶠ y ∈ {y | cs.BruhatLE y (cs.simple s)},
      invert (cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y (cs.simple s)) •
        cs.iwahoriHeckeStandard 𝓟 y =
      cs.iwahoriHeckeStandard 𝓟 (cs.simple s) + (T 1 : ℤ[T;T⁻¹]) • 1 := by
  have hset : {y | cs.BruhatLE y (cs.simple s)} = {1, cs.simple s} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_cases h1 : y = 1
      · exact Or.inl h1
      · right
        have hy' : y ∈ {y | cs.BruhatLE 1 y ∧ 1 ≠ y ∧ cs.BruhatLE y (cs.simple s)} :=
          ⟨one_bruhatLE y, Ne.symm h1, hy⟩
        rwa [CoxeterSystem.KazhdanLusztigSanity.interval_one_simple] at hy'
    · rintro (rfl | rfl)
      · exact one_bruhatLE _
      · exact Relation.ReflTransGen.refl
  have hss : cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (cs.simple s) (cs.simple s) = 1 := by
    simp [CoxeterSystem.klPolynomial, CoxeterSystem.klPolynomialAux]
  rw [hset, finsum_mem_pair (CoxeterSystem.KazhdanLusztigSanity.simple_ne_one cs s).symm,
    CoxeterSystem.KazhdanLusztigSanity.klPolynomial_one_simple cs 1 one_pos, hss, invert_T,
    neg_neg, map_one, one_smul, iwahoriHeckeStandard_one, add_comm]

section PCanonical

variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {Q : M.Realization F V} {hb : Q.IsBalanced} {hd : Q.IsDemazureSurjective}

open CoxeterMatrix.Realization CoxeterMatrix.Realization.DiagrammaticHeckeModel ComplementaryLemmas
  ComplementaryLemmas.GraphCategory

/-- The Kazhdan–Lusztig element of `1` is `1`. -/
theorem klElement_one (cs : CoxeterSystem M W) : (∑ᶠ y ∈ {y | cs.BruhatLE y 1},
    invert (cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y 1) •
      cs.iwahoriHeckeStandard 𝓟 y) = 1 := by
  have hs : {y | cs.BruhatLE y 1} = {1} :=
    Set.ext fun y ↦ ⟨eq_one_of_bruhatLE_one, fun h ↦ h ▸ Relation.ReflTransGen.refl⟩
  have hkl : cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1 1 = 1 := by
    simp [CoxeterSystem.klPolynomial, CoxeterSystem.klPolynomialAux]
  rw [hs, finsum_mem_singleton, hkl, map_one, one_smul, iwahoriHeckeStandard_one]

/-- If every `ᵖH_x` equals `H̲_x`, `p` does not occur as torsion. -/
theorem not_hasTorsion_of_forall
    (h : ∀ (x : W) (b : cs.iwahoriHeckeAlgebra 𝓟), IsPCanonicalBasisElement Q cs hb hd x b →
      b = ∑ᶠ y ∈ {y | cs.BruhatLE y x},
        invert (cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y x) • cs.iwahoriHeckeStandard 𝓟 y) :
    ¬HasTorsion Q cs hb hd :=
  fun ⟨x, b, hb, hne⟩ ↦ hne (h x b hb)

/-- Torsion is witnessed by an object `B_x` with `ch(B_x) ≠ H̲_x`. -/
theorem hasTorsion_iff : HasTorsion Q cs hb hd ↔
    ∃ (x : W) (X : Karoubi (grading Q cs hd).Shifted),
      (model Q cs hd).IsIndecomposableSummand (grading Q cs hd) x X ∧
      (model Q cs hd).diagrammaticCharacter (grading Q cs hd) X ≠ ∑ᶠ y ∈ {y | cs.BruhatLE y x},
        invert (cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y x) • cs.iwahoriHeckeStandard 𝓟 y :=
  ⟨fun ⟨x, _, ⟨X, hX, rfl⟩, hne⟩ ↦ ⟨x, X, hX, hne⟩,
    fun ⟨x, X, hX, hne⟩ ↦ ⟨x, _, ⟨X, hX, rfl⟩, hne⟩⟩

/-- If the endomorphisms of `𝟙` are the polynomials, `ᵖH_1 = 1` and nothing else. -/
theorem isPCanonicalBasisElement_one (hbox : Function.Surjective (generators Q cs).box)
    (b : cs.iwahoriHeckeAlgebra 𝓟) : IsPCanonicalBasisElement Q cs hb hd 1 b ↔ b = 1 := by
  rw [← iwahoriHeckeStandard_one (cs := cs)]
  refine ⟨?_, ?_⟩
  · rintro ⟨X, hX, rfl⟩
    exact SoergelCalculus.diagrammaticCharacter_of_isIndecomposableSummand_one hbox hX
  · rintro rfl
    exact ⟨_, SoergelCalculus.isIndecomposableSummand_unit hbox _,
      SoergelCalculus.diagrammaticCharacter_unit hbox _⟩

/-- With at most one simple reflection, the endomorphisms of `𝟙` are the polynomials. -/
theorem box_surjective_of_subsingleton [Subsingleton B] (hd : Q.IsDemazureSurjective) :
    Function.Surjective (generators Q cs).box := by
  rcases isEmpty_or_nonempty B with h | ⟨⟨s⟩⟩
  · exact (GraphModel.box_bijective cs hd).2
  · exact SoergelCalculus.exists_box (D := model Q cs hd)
      (GraphModel.isSpannedByGraphs cs hd) hd s

/-- For the group with two elements, `ᵖH_s = H_s + v` and nothing else, in every characteristic. -/
theorem isPCanonicalBasisElement_simple [Subsingleton B] (s : B)
    (b : cs.iwahoriHeckeAlgebra 𝓟) : IsPCanonicalBasisElement Q cs hb hd (cs.simple s) b ↔
      b = cs.iwahoriHeckeStandard 𝓟 (cs.simple s) + (T 1 : ℤ[T;T⁻¹]) • 1 := by
  rw [← iwahoriHeckeStandard_one (cs := cs)]
  have hD : SoergelCalculus.IsSpannedByGraphs (model Q cs hd) := GraphModel.isSpannedByGraphs cs hd
  refine ⟨?_, ?_⟩
  · rintro ⟨X, hX, rfl⟩
    exact SoergelCalculus.diagrammaticCharacter_of_isIndecomposableSummand_simple hD hd s hX
  · rintro rfl
    exact ⟨_, SoergelCalculus.isIndecomposableSummand_strand hD hd s _,
      SoergelCalculus.diagrammaticCharacter_strand hD hd s _⟩

/-- The groups with one and with two elements have no torsion, whatever the characteristic. -/
theorem not_hasTorsion_of_subsingleton [Subsingleton B] : ¬HasTorsion Q cs hb hd := by
  refine not_hasTorsion_of_forall fun x b h ↦ ?_
  have h1 : IsPCanonicalBasisElement Q cs hb hd 1 b → b = 1 :=
    (isPCanonicalBasisElement_one (box_surjective_of_subsingleton hd) b).1
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced x
  match ω with
  | [] =>
    rw [cs.wordProd_nil] at h ⊢
    rw [h1 h, klElement_one]
  | s :: _ =>
    rcases SoergelCalculus.eq_one_or_eq_simple cs s (cs.wordProd (s :: _)) with hx | hx
    · rw [hx] at h ⊢
      rw [h1 h, klElement_one]
    · rw [hx] at h ⊢
      rw [(isPCanonicalBasisElement_simple s b).1 h, klElement_simple]

end PCanonical

end Diagrammatic

section PCanonicalA1

open CoxeterMatrix.Realization CoxeterMatrix.Realization.DiagrammaticHeckeModel

variable (k : Type) [Field k]

/-- The realization of `A₁` on `𝔥 = k²`: `α_s^∨ = (1, -1)`, `α_s = x - y`. -/
def realA1Plane : (CoxeterMatrix.A 1).Realization k (Fin 2 → k) where
  coroot _ := ![1, -1]
  root _ := LinearMap.proj (R := k) (φ := fun _ ↦ k) 0 - LinearMap.proj (φ := fun _ ↦ k) 1
  root_coroot _ := by simp; norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦ Module.involutive_preReflection (by simp; norm_num) v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

theorem isBalanced_realA1Plane : (realA1Plane k).IsBalanced :=
  fun s t hst ↦ (hst (Subsingleton.elim s t)).elim

theorem isDemazureSurjective_realA1Plane : (realA1Plane k).IsDemazureSurjective := fun _ ↦
  ⟨fun c ↦ ⟨Pi.single 0 c, by simp [realA1Plane]⟩,
    fun c ↦ ⟨c • LinearMap.proj (R := k) (φ := fun _ ↦ k) 0, by simp [realA1Plane]⟩⟩

/-- The group with two elements, over every field, also of characteristic `2`: `ᵖH_s = H_s + v` and
nothing else. -/
theorem isPCanonicalBasisElement_A1 (b : (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeAlgebra
      (CoxeterMatrix.HeckeParameters.lusztig (fun _ ↦ -1) fun _ _ _ ↦ rfl)) :
    IsPCanonicalBasisElement (realA1Plane k) (CoxeterMatrix.A 1).toCoxeterSystem
      (isBalanced_realA1Plane k) (isDemazureSurjective_realA1Plane k)
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) b ↔
      b = (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeStandard
        (CoxeterMatrix.HeckeParameters.lusztig (fun _ ↦ -1) fun _ _ _ ↦ rfl)
        ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) + (T 1 : ℤ[T;T⁻¹]) • 1 :=
  isPCanonicalBasisElement_simple 0 b

end PCanonicalA1

section Torsion

open CoxeterMatrix CoxeterMatrix.Realization CoxeterMatrix.Realization.DiagrammaticHeckeModel

/-- The affine Weyl group of `GL₂`, on the lattice of rank two, has torsion in characteristic `2`: the
object of `sts` is `B_s B_t B_s`, whose character is not `H̲_sts`. -/
theorem exists_hasTorsion (k : Type u) [Field k] [CharP k 2] :
    ∃ (P : infiniteDihedral.Realization k (Fin 2 → k)) (hb : P.IsBalanced)
      (hd : P.IsDemazureSurjective), P.coroot = ![![1, -1], ![-1, 1]] ∧
        (∀ v, P.root 0 v = v 0 - v 1 ∧ P.root 1 v = v 1 - v 0) ∧
          HasTorsion P infiniteDihedral.toCoxeterSystem hb hd :=
  ComplementaryLemmas.GraphModel.exists_hasTorsion k

end Torsion

section Localization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*}
  [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝓠" => FractionRing (SymmetricAlgebra k (Dual k h))

open CoxeterMatrix.Realization

omit [Module.Free k h] [Module.Finite k h] in
/-- Localization inverts the right action only: `f ⊗ g ↦ f ⊗ g/1`. -/
theorem localizationRingHom_tmul (f g : 𝓡) :
    localizationRingHom (k := k) (h := h) (f ⊗ₜ g) = f ⊗ₜ algebraMap 𝓡 𝓠 g :=
  rfl

/-- `BS(x) ⊗_R Q` (a one-term sum) lies in `BSBim_Q`. -/
theorem isLocalizedBottSamelson_extend (x : List B) :
    P.IsLocalizedBottSamelson cs
      ((ModuleCat.extendScalars (localizationRingHom (k := k) (h := h))).obj
        (ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs x))) :=
  ⟨1, fun _ ↦ x, ⟨(biproductUniqueIso fun _ : Fin 1 ↦
    (ModuleCat.extendScalars (localizationRingHom (k := k) (h := h))).obj
      (ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs x))).symm⟩⟩

/-- `Q_x = R_x ⊗_R Q` (a one-term sum) lies in `StdBim_Q`. -/
theorem isLocalizedStandard_extend (x : W) :
    P.IsLocalizedStandard cs
      ((ModuleCat.extendScalars (localizationRingHom (k := k) (h := h))).obj
        (P.gradedStandardBimodule cs x 0).commBimod) :=
  ⟨1, fun _ ↦ x, ⟨(biproductUniqueIso fun _ : Fin 1 ↦
    (ModuleCat.extendScalars (localizationRingHom (k := k) (h := h))).obj
      (P.gradedStandardBimodule cs x 0).commBimod).symm⟩⟩

/-- If `c` kills `M`, then `φ(c)` kills `S ⊗_R M`. -/
theorem extendScalars_smul_eq_zero {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : ModuleCat R) (c : R) (hc : ∀ m : M, c • m = 0) (n : (ModuleCat.extendScalars φ).obj M) :
    φ c • n = 0 := by
  let f : (ModuleCat.extendScalars φ).obj M →+ (ModuleCat.extendScalars φ).obj M :=
    DistribSMul.toAddMonoidHom _ (φ c)
  change f n = 0
  induction n using TensorProduct.induction_on with
  | zero => exact map_zero f
  | tmul s m =>
    exact (TensorProduct.smul_tmul c s m).trans
      ((congrArg _ (hc m)).trans (TensorProduct.tmul_zero _ _))
  | add a b ha hb => exact (map_add f a b).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))

/-- An `f` invariant under every simple reflection passes every tensor sign of
`BS(x) = R ⊗_{R^{s₁}} ⋯ ⊗_{R^{sₘ}} R`, so `f ⊗ 1 - 1 ⊗ f` kills `BS(x)`. -/
theorem smul_bottSamelson_eq_zero {f : 𝓡} (hf : ∀ s, f ∈ P.invariantSubalgebra cs s)
    (x : List B) (b : P.BottSamelson cs x) : (f ⊗ₜ[k] (1 : 𝓡) - 1 ⊗ₜ f) • b = 0 := by
  have hmem : ∀ (m : ℕ) (hm : m < x.length + 1),
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) 0 f -
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) ⟨m, hm⟩ f ∈
          P.bottSamelsonIdeal cs x := by
    intro m
    induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin (x.length + 1)) = 0 from rfl, sub_self]
              exact zero_mem _
    | succ m ih =>
      intro hm
      have hgen : PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) ⟨m, by omega⟩ f -
          PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) ⟨m + 1, hm⟩ f ∈
            P.bottSamelsonIdeal cs x :=
        Ideal.subset_span ⟨⟨m, by omega⟩, f, hf _, rfl⟩
      have := add_mem (ih (by omega)) hgen
      rwa [sub_add_sub_cancel] at this
  have h : PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) 0 f -
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) (Fin.last x.length) f ∈
        P.bottSamelsonIdeal cs x := hmem x.length (Nat.lt_succ_self _)
  change (show P.BottSamelson cs x from Ideal.Quotient.mk (P.bottSamelsonIdeal cs x)
    (Algebra.TensorProduct.productMap
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) (Fin.last x.length))
    (f ⊗ₜ[k] (1 : 𝓡) - 1 ⊗ₜ f))) * b = 0
  rw [map_sub, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, mul_one, one_mul,
    Ideal.Quotient.eq_zero_iff_mem.2 h]
  exact zero_mul b

/-- Hence `z = f ⊗ 1 - 1 ⊗ f/1` kills `BS(x) ⊗_R Q`. -/
theorem smul_extendScalars_eq_zero {f : 𝓡} (hf : ∀ s, f ∈ P.invariantSubalgebra cs s)
    (x : List B) (n : (ModuleCat.extendScalars (localizationRingHom (k := k) (h := h))).obj
      (ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs x))) :
    (f ⊗ₜ[k] (1 : 𝓠) - 1 ⊗ₜ algebraMap 𝓡 𝓠 f) • n = 0 := by
  have hz : f ⊗ₜ[k] (1 : 𝓠) - 1 ⊗ₜ algebraMap 𝓡 𝓠 f =
      localizationRingHom (k := k) (h := h) (f ⊗ₜ 1 - 1 ⊗ₜ f) := by
    rw [map_sub, localizationRingHom_tmul, localizationRingHom_tmul, map_one]
  rw [hz]
  exact extendScalars_smul_eq_zero _ _ _ (fun m ↦ smul_bottSamelson_eq_zero P cs hf x m) n

/-- Exclusion: `BSBim_Q` is not everything. For `f` invariant under every simple reflection,
`f ⊗ 1 - 1 ⊗ f/1` kills every `BS(x) ⊗_R Q`, hence every finite direct sum of them, so a module on
which it acts nontrivially is not in `BSBim_Q`. -/
theorem not_isLocalizedBottSamelson {f : 𝓡} (hf : ∀ s, f ∈ P.invariantSubalgebra cs s)
    {N : ModuleCat.{u} (𝓡 ⊗[k] 𝓠)} {n : N}
    (hn : (f ⊗ₜ[k] (1 : 𝓠) - 1 ⊗ₜ algebraMap 𝓡 𝓠 f) • n ≠ 0) :
    ¬P.IsLocalizedBottSamelson cs N := by
  rintro ⟨m, x, ⟨e⟩⟩
  let L := (e ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv
  refine hn (L.map_eq_zero_iff.1 ?_)
  rw [map_smul]
  funext i
  exact smul_extendScalars_eq_zero P cs hf (x i) _

/-- The empty sum (`n = 0`): every zero `(R, Q)`-bimodule lies in `BSBim_Q`. -/
theorem isLocalizedBottSamelson_of_isZero {N : ModuleCat.{u} (𝓡 ⊗[k] 𝓠)} (hN : IsZero N) :
    P.IsLocalizedBottSamelson cs N :=
  ⟨0, Fin.elim0, ⟨hN.iso ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j ↦ j.elim0))⟩⟩

/-- The empty sum (`n = 0`): every zero `(R, Q)`-bimodule lies in `StdBim_Q`. -/
theorem isLocalizedStandard_of_isZero {N : ModuleCat.{u} (𝓡 ⊗[k] 𝓠)} (hN : IsZero N) :
    P.IsLocalizedStandard cs N :=
  ⟨0, Fin.elim0, ⟨hN.iso ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j ↦ j.elim0))⟩⟩

/-- On (the Karoubi object of) an object `⨁ₐ BS(xₐ)(nₐ)` of `SC²`, localization is `- ⊗_R Q` of
the carrier `⨁ₐ BS(xₐ)` (the shifts are forgotten). -/
theorem localizationFunctor_obj (X : P.BottSamelsonSum cs) :
    ((P.localizationFunctor cs).obj ((toKaroubi _).obj X)).X.obj =
      (ModuleCat.extendScalars (localizationRingHom (k := k) (h := h))).obj
        (ModuleCat.of _ X.Carrier) :=
  rfl

end Localization

section Model

/-- The one-object category whose endomorphism ring is the commutative ring `A`. -/
structure PolyObj (A : Type) : Type where
  /-- The object. -/
  mk ::

variable {A : Type} [CommRing A]

instance : Category (PolyObj A) where
  Hom _ _ := A
  id _ := (1 : A)
  comp f g := (f * g : A)
  id_comp f := one_mul (f : A)
  comp_id f := mul_one (f : A)
  assoc f g h := mul_assoc (f : A) g h

instance : Preadditive (PolyObj A) where
  homGroup _ _ := inferInstanceAs (AddCommGroup A)
  add_comp _ _ _ f f' g := add_mul (f : A) f' g
  comp_add _ _ _ f g g' := mul_add (f : A) g g'

instance {K : Type} [CommRing K] [Algebra K A] : Linear K (PolyObj A) where
  homModule _ _ := inferInstanceAs (Module K A)
  smul_comp _ _ _ r f g := smul_mul_assoc r (f : A) g
  comp_smul _ _ _ f r g := mul_smul_comm r (f : A) g

instance : MonoidalCategory (PolyObj A) where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (f * g : A)
  tensorUnit := ⟨⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : A)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (f₁ : A) f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change (f₁ : A) * f₂ * f₃ * 1 = 1 * ((f₁ : A) * (f₂ * f₃)); ring
  leftUnitor_naturality f := by change (f : A) * 1 = 1 * f; ring
  rightUnitor_naturality f := by change (f : A) * 1 = 1 * f; ring
  pentagon _ _ _ _ := by change (1 : A) * (1 * 1) = 1 * 1; ring
  triangle _ _ := by change (1 : A) * 1 = 1; ring

instance : MonoidalPreadditive (PolyObj A) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance {K : Type} [CommRing K] [Algebra K A] : MonoidalLinear K (PolyObj A) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

/-- `R = Sym(ℚ^*) ≅ ℚ[x]`. -/
abbrev R0 : Type := SymmetricAlgebra ℚ (Dual ℚ ℚ)

/-- `Q = Frac(R)`. -/
abbrev Q0 : Type := FractionRing R0

/-- The realization of the rank-`0` Coxeter matrix `A₀` on `𝔥 = ℚ` (no roots; helper). -/
def realA0 : (CoxeterMatrix.A 0).Realization ℚ ℚ where
  coroot i := i.elim0
  root i := i.elim0
  root_coroot i := i.elim0
  isLiftable i := i.elim0
  twoColorQuantum_eq_zero i := i.elim0

/-- The Coxeter system of `A₀`. -/
abbrev csA0 : CoxeterSystem (CoxeterMatrix.A 0) (CoxeterMatrix.A 0).Group :=
  (CoxeterMatrix.A 0).toCoxeterSystem

/-- `W(A₀) = 1`. -/
theorem eq_one_A0 (w : (CoxeterMatrix.A 0).Group) : w = 1 := by
  obtain ⟨ω, -, rfl⟩ := csA0.exists_isReduced w
  match ω with
  | [] => rfl
  | a :: _ => exact a.elim0

/-- The generators: boxes `R → End(𝟙) = R` the identity, no colours. -/
def gensA0 : realA0.SoergelGenerators (PolyObj R0) where
  obj i := i.elim0
  box :=
    { toFun := fun r ↦ r
      map_one' := rfl
      map_mul' := fun a b ↦ by change (a * b : R0) = b * a; exact mul_comm a b
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun c ↦ by
        change algebraMap ℚ R0 c = c • (1 : R0); exact Algebra.algebraMap_eq_smul_one c }
  startDot i := i.elim0
  endDot i := i.elim0
  merge i := i.elim0
  split i := i.elim0
  vertex i := i.elim0

/-- The unlocalized diagrammatic category of `A₀` over `ℚ`: `End(𝟙) = R` (`box` bijective).
Degenerate (A4: rank `0`, `B = Fin 0`, `W = 1`); a hypothesis-satisfiability check only. -/
def heckeA0 : realA0.DiagrammaticHeckeModel csA0 where
  C := PolyObj R0
  gens := gensA0
  root_surjective i := i.elim0
  multiColour J hJ := absurd hJ (by
    have := J.card_le_univ
    simp only [Fintype.card_fin] at this
    omega)
  obj_iso _ := ⟨[], ⟨Iso.refl _⟩⟩
  box_injective _ _ h := h
  unit i := i.elim0
  unit' i := i.elim0
  counit i := i.elim0
  counit' i := i.elim0
  assoc i := i.elim0
  coassoc i := i.elim0
  frobenius i := i.elim0
  needle i := i.elim0
  barbell i := i.elim0
  forcing i := i.elim0

/-- `box : R → End(𝟙)` is bijective on `heckeA0`. -/
theorem box_bijective_A0 : Function.Bijective heckeA0.gens.box :=
  Function.bijective_id

/-- `1 ∈ R₀`. -/
theorem one_mem_evenGrading : (1 : R0) ∈ SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ) 0 :=
  SetLike.GradedOne.one_mem

/-- `Rᵢ Rⱼ ⊆ R_{i+j}`. -/
theorem mul_mem_evenGrading {i j : ℤ} {a b : R0}
    (ha : a ∈ SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ) i)
    (hb : b ∈ SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ) j) :
    a * b ∈ SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ) (i + j) :=
  SetLike.GradedMul.mul_mem ha hb

/-- The grading of `heckeA0`: `Homⁱ = R_i` (`evenGrading`, `x` in degree `2`). Degenerate
(A4: rank `0`); a hypothesis-satisfiability check only. -/
def gradingA0 : heckeA0.Grading where
  deg _ _ i := SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ) i
  id_mem _ := one_mem_evenGrading
  comp_mem hf hg := mul_mem_evenGrading hf hg
  isInternal _ _ := DirectSum.Decomposition.isInternal (SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ))
  tensor_mem hf hg := mul_mem_evenGrading hf hg
  associator_mem _ _ _ := ⟨one_mem_evenGrading, one_mem_evenGrading⟩
  unitors_mem _ := ⟨one_mem_evenGrading, one_mem_evenGrading, one_mem_evenGrading,
    one_mem_evenGrading⟩
  box_mem x := by
    change SymmetricAlgebra.ι ℚ (Dual ℚ ℚ) x ∈ SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ) 2
    rw [SymmetricAlgebra.evenGrading, if_pos ⟨by norm_num, 1, by norm_num⟩,
      show (2 : ℤ).toNat / 2 = 1 from rfl, pow_one]
    exact ⟨x, rfl⟩
  startDot_mem i := i.elim0
  endDot_mem i := i.elim0
  merge_mem i := i.elim0
  split_mem i := i.elim0
  vertex_mem i := i.elim0

/-- The equation `ch(𝟙) = H_1 = 1` on the unlocalized model (`diagrammaticCharacter_unit`; `W = 1`,
so the `LL_{≱w}` hypothesis is vacuous). -/
theorem diagrammaticCharacter_unit_A0 :
    heckeA0.diagrammaticCharacter gradingA0
      ((toKaroubi _).obj (⟨𝟙_ heckeA0.C, 0⟩ : gradingA0.Shifted)) = 1 :=
  diagrammaticCharacter_unit heckeA0 gradingA0 box_bijective_A0 fun w hw ↦ (hw (eq_one_A0 w)).elim

/-- `grk_R End(𝟙) = 1` on the model, where `End(𝟙) = ℚ[x]` is not `R₊`-torsion. -/
theorem gradedRank_unit_A0 :
    heckeA0.gradedRank gradingA0 (X := 𝟙_ heckeA0.C) (Y := 𝟙_ heckeA0.C) ⊤ ⊥ = 1 :=
  gradedRank_unit heckeA0 gradingA0 box_bijective_A0

/-- `𝟙 = B_1` on the model. -/
theorem isIndecomposableSummand_unit_A0 :
    heckeA0.IsIndecomposableSummand gradingA0 1
      ((toKaroubi _).obj (⟨𝟙_ heckeA0.C, 0⟩ : gradingA0.Shifted)) :=
  isIndecomposableSummand_unit heckeA0 gradingA0 box_bijective_A0.2

/-- The shift is pinned: `𝟙(1)` is not `B_1` on the model (a degree-`0` retraction
`𝟙(1) → 𝟙 → 𝟙(1)` would be a pair of maps of degree `∓1`, and `End(𝟙)` has none but `0`). -/
theorem not_isIndecomposableSummand_unit_shift_A0 :
    ¬heckeA0.IsIndecomposableSummand gradingA0 1
      ((toKaroubi _).obj (⟨𝟙_ heckeA0.C, 1⟩ : gradingA0.Shifted)) := by
  rintro ⟨-, hr, -⟩
  obtain ⟨r⟩ := hr [] (by simp [CoxeterSystem.IsReduced]) csA0.wordProd_nil.symm
  have hi : (show R0 from r.i.f.1) = 0 := by
    have h := r.i.f.2
    change (show R0 from r.i.f.1) ∈ SymmetricAlgebra.evenGrading ℚ (Dual ℚ ℚ) (0 - 1) at h
    rw [SymmetricAlgebra.evenGrading, if_neg (by omega)] at h
    exact (Submodule.mem_bot ℚ).1 h
  have h := congrArg (fun g ↦ (show R0 from g.f.1)) r.retract
  change (show R0 from r.i.f.1) * (show R0 from r.r.f.1) = 1 at h
  rw [hi, zero_mul] at h
  have h' := congrArg SymmetricAlgebra.algebraMapInv h
  rw [map_zero, map_one] at h'
  exact zero_ne_one h'

/-- `BSBim_Q` is not everything, on the model: `R ⊗ Q` itself is excluded (`f = x` is invariant,
there being no simple reflections, and `x ⊗ 1 - 1 ⊗ x/1 ≠ 0`: under `ε ⊗ id` it goes to `-x/1`). -/
theorem not_isLocalizedBottSamelson_A0 :
    ¬realA0.IsLocalizedBottSamelson csA0 (ModuleCat.of (R0 ⊗[ℚ] Q0) (R0 ⊗[ℚ] Q0)) := by
  refine not_isLocalizedBottSamelson realA0 csA0
    (f := SymmetricAlgebra.ι ℚ (Dual ℚ ℚ) LinearMap.id) (fun i ↦ i.elim0)
    (n := (1 : R0 ⊗[ℚ] Q0)) fun h0 ↦ ?_
  have h := congrArg (Algebra.TensorProduct.productMap
    ((Algebra.ofId ℚ Q0).comp SymmetricAlgebra.algebraMapInv) (AlgHom.id ℚ Q0)) h0
  rw [smul_eq_mul, mul_one, map_sub, map_zero, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
    SymmetricAlgebra.algebraMapInv_ι, map_zero, zero_mul, AlgHom.comp_apply, map_one,
    map_one, one_mul, AlgHom.id_apply, zero_sub, neg_eq_zero] at h
  have hx := IsFractionRing.injective R0 Q0 (h.trans (map_zero _).symm)
  have h1 := congrArg (SymmetricAlgebra.lift (R := ℚ)
    (LinearMap.applyₗ (R := ℚ) (1 : ℚ) : Dual ℚ ℚ →ₗ[ℚ] ℚ)) hx
  rw [SymmetricAlgebra.lift_ι_apply, map_zero] at h1
  exact one_ne_zero h1

end Model

end IntersectionFormSanity
