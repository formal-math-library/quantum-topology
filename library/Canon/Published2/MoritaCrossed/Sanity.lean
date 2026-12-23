import Canon.Lemmas.Links2.HeisenbergGroup
import Canon.Lemmas.Links2.SurfaceWord.Basic
import Canon.LinearAlgebra.TripleContraction
import Canon.Published2.MoritaCrossed
import Canon.Surface.JohnsonHomomorphism

/-!
# Tests for Morita's crossed homomorphism

The function `d` vanishes on the generators, and `d(x y) - d(x) - d(y)` is the intersection number
of `x` and `y`.  The mapping classes preserve the intersection form, and for the automorphisms that
do so `k(φ) · x = d(x) - d(φ⁻¹ x)` holds for all `x` and `k` is a crossed homomorphism.  On the
Torelli group it is the contraction of the Johnson homomorphism.  Its values at the twists about the
curves `b i` and at conjugations are computed.
-/

namespace Published2.MoritaCrossed.Tests

open Published2.HumphriesHomology commutatorElement Matrix

variable {g : ℕ}

/-- On the torus `d(a b) = a · b = 1`. -/
theorem letterPairing_value :
    letterPairing (FreeGroup.of (.inl 0) * FreeGroup.of (.inr 0) : FreeGroup (Fin 1 ⊕ Fin 1)) =
      1 := by
  decide

/-- On the torus the conjugation by `a` has the value `2 a`. -/
theorem crossedHom_value :
    crossedHom (MulAut.conj (FreeGroup.of (.inl 0) : FreeGroup (Fin 1 ⊕ Fin 1))) =
      Sum.elim ![2] ![0] := by
  decide

/-- The homology class of an element of the free group, in coordinates. -/
noncomputable def cls : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
  FreeGroup.lift fun i => .ofAdd (Pi.single i 1)

/-- The homology class is the first component in the Heisenberg group. -/
private theorem lift_fst (x : FreeGroup (Fin g ⊕ Fin g)) :
    (FreeGroup.lift (β := HeisenbergGroup (intersectionForm g)) (fun i => (Pi.single i 1, 0)) x).1 =
      (cls x).toAdd := by
  let p : HeisenbergGroup (intersectionForm g) →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
    { toFun := fun v => .ofAdd v.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h : p.comp (FreeGroup.lift fun i => (Pi.single i 1, 0)) = cls :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [cls, FreeGroup.lift_apply_of]
      exact congrArg p (FreeGroup.lift_apply_of (β := HeisenbergGroup (intersectionForm g)))
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

/-- The function `d` vanishes on the generators. -/
theorem letterPairing_of (i : Fin g ⊕ Fin g) : letterPairing (FreeGroup.of i) = 0 :=
  congrArg Prod.snd (FreeGroup.lift_apply_of (β := HeisenbergGroup (intersectionForm g)))

/-- For a product, `d(x y) = d(x) + d(y) + x · y`. -/
theorem letterPairing_mul (x y : FreeGroup (Fin g ⊕ Fin g)) :
    letterPairing (x * y) =
      letterPairing x + letterPairing y + intersectionForm g (cls x).toAdd (cls y).toAdd := by
  rw [← lift_fst, ← lift_fst]
  simp only [letterPairing, map_mul]
  rfl

/-- The formula for the intersection form. -/
private theorem form_apply (x y : Fin g ⊕ Fin g → ℤ) :
    intersectionForm g x y = ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := by
  rw [Finset.sum_sub_distrib]
  simp [intersectionForm, Matrix.toBilin'_apply', Matrix.J, dotProduct, Matrix.mulVec,
    Matrix.one_apply]
  ring

/-- The automorphism preserves the intersection form. -/
def Preserves (φ : MulAut (FreeGroup (Fin g ⊕ Fin g))) : Prop :=
  ∀ x y, intersectionForm g (cls (φ x)).toAdd (cls (φ y)).toAdd =
    intersectionForm g (cls x).toAdd (cls y).toAdd

/-- The sum of the commutators of a form at the images of the handles does not change when the
surface word is fixed. -/
private theorem sum_form_eq (B : LinearMap.BilinForm ℤ (Fin g ⊕ Fin g → ℤ))
    {φ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hφ : φ (SurfaceGroup.relator g) = SurfaceGroup.relator g) :
    let u (i : Fin g ⊕ Fin g) := (cls (φ (FreeGroup.of i))).toAdd
    let v (i : Fin g ⊕ Fin g) := (cls (FreeGroup.of i)).toAdd
    ∑ i, (B (u (.inl i)) (u (.inr i)) - B (u (.inr i)) (u (.inl i))) =
      ∑ i, (B (v (.inl i)) (v (.inr i)) - B (v (.inr i)) (v (.inl i))) := by
  let F : FreeGroup (Fin g ⊕ Fin g) →* HeisenbergGroup B :=
    FreeGroup.lift fun i => HeisenbergGroup.mk B (Pi.single i 1) 0
  have hF (x : FreeGroup (Fin g ⊕ Fin g)) : HeisenbergGroup.vector B (F x) = cls x := by
    have h : (HeisenbergGroup.vector B).comp F = cls := by
      ext i : 1
      simp [F, cls]
    exact DFunLike.congr_fun h x
  have h (f : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)) :
      F (f (SurfaceGroup.relator g)) = HeisenbergGroup.mk B 0
        (∑ i, (B (cls (f (FreeGroup.of (.inl i)))).toAdd (cls (f (FreeGroup.of (.inr i)))).toAdd -
          B (cls (f (FreeGroup.of (.inr i)))).toAdd (cls (f (FreeGroup.of (.inl i)))).toAdd)) := by
    simp only [← hF]
    rw [← HeisenbergGroup.prod_commutator_eq, SurfaceGroup.relator, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn]
    refine congrArg _ (congrArg _ (funext fun i => ?_))
    simp [map_commutatorElement]
  have h1 := h φ.toMonoidHom
  rw [show φ.toMonoidHom (SurfaceGroup.relator g) = SurfaceGroup.relator g from hφ] at h1
  exact congrArg (HeisenbergGroup.scalar B) (h1.symm.trans (h (MonoidHom.id _)))

/-- The mapping classes, the automorphisms that fix the surface word, preserve the intersection
form. -/
theorem preserves_of_relator {φ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hφ : φ (SurfaceGroup.relator g) = SurfaceGroup.relator g) : Preserves φ := by
  let U : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    .of fun r c => (cls (φ (FreeGroup.of c))).toAdd r
  have hU (x : FreeGroup (Fin g ⊕ Fin g)) : (cls (φ x)).toAdd = U *ᵥ (cls x).toAdd := by
    let f : Multiplicative (Fin g ⊕ Fin g → ℤ) →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
      AddMonoidHom.toMultiplicative U.mulVecLin.toAddMonoidHom
    have h : cls.comp φ.toMonoidHom = f.comp cls := by
      ext i : 1
      refine Multiplicative.toAdd.injective (funext fun r => ?_)
      simp [f, cls, U]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)
  have hJ : U ∈ symplecticGroup (Fin g) ℤ := by
    rw [SymplecticGroup.mem_iff]
    ext r s
    have h := sum_form_eq ((LinearMap.proj r : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] ℤ).smulRight
      (LinearMap.proj s : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] ℤ)) hφ
    have hA (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : (A * J (Fin g) ℤ * Aᵀ) r s =
        -∑ i, (A r (.inl i) * A s (.inr i) - A r (.inr i) * A s (.inl i)) := by
      simp [mul_apply, J, fromBlocks, one_apply, Finset.sum_sub_distrib]
      ring
    have h1 := hA 1
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one] at h1
    rw [hA, h1]
    have hB (v w : Fin g ⊕ Fin g → ℤ) : ((LinearMap.proj r : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] ℤ).smulRight
      (LinearMap.proj s : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] ℤ)) v w = v r * w s := rfl
    simp only [hB] at h
    refine congrArg Neg.neg (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    simp [cls, one_apply, Pi.single_apply]
  intro x y
  have h := LinearMap.congr_fun₂ (Matrix.toBilin'_comp (-J (Fin g) ℤ) U U) (cls x).toAdd
    (cls y).toAdd
  rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.1 hJ] at h
  rw [hU, hU]
  exact h

/-- The intersection number of `k(φ)` with a generator. -/
private theorem pair_of (φ : MulAut (FreeGroup (Fin g ⊕ Fin g))) (i : Fin g ⊕ Fin g) :
    intersectionForm g (crossedHom φ) (cls (FreeGroup.of i)).toAdd =
      letterPairing (FreeGroup.of i) - letterPairing (φ⁻¹ (FreeGroup.of i)) := by
  rw [form_apply]
  rcases i with i | i <;> simp [cls, crossedHom, Pi.single_apply]

/-- For every element `x` of the free group `k(φ) · x = d(x) - d(φ⁻¹ x)`, if `φ` preserves the
intersection form, as the mapping classes do. -/
theorem crossedHom_pairing {φ : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hφ : Preserves φ)
    (x : FreeGroup (Fin g ⊕ Fin g)) :
    intersectionForm g (crossedHom φ) (cls x).toAdd =
      letterPairing x - letterPairing (φ⁻¹ x) := by
  have h (x y : FreeGroup (Fin g ⊕ Fin g)) :
      intersectionForm g (cls (φ⁻¹ x)).toAdd (cls (φ⁻¹ y)).toAdd =
        intersectionForm g (cls x).toAdd (cls y).toAdd := by
    simpa using (hφ (φ⁻¹ x) (φ⁻¹ y)).symm
  let D : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x => .ofAdd (letterPairing x - letterPairing (φ⁻¹ x))) fun x y => by
      rw [← ofAdd_add, map_mul, letterPairing_mul, letterPairing_mul, h]
      congr 1
      ring
  let L : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative (intersectionForm g (crossedHom φ)).toAddMonoidHom).comp cls
  have hL : L = D := FreeGroup.ext_hom _ _ fun i => congrArg Multiplicative.ofAdd (pair_of φ i)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hL x)

/-- A class is determined by its intersection numbers with the elements of the free group. -/
private theorem eq_of_pairing {u v : Fin g ⊕ Fin g → ℤ}
    (h : ∀ x, intersectionForm g u (cls x).toAdd = intersectionForm g v (cls x).toAdd) : u = v := by
  ext (i | i)
  · simpa [form_apply, cls, Pi.single_apply] using h (FreeGroup.of (.inr i))
  · simpa [form_apply, cls, Pi.single_apply] using h (FreeGroup.of (.inl i))

/-- The map `k` is a **crossed homomorphism**: `k(φ ψ) = k(φ) + φ k(ψ)`. -/
theorem crossedHom_mul {φ ψ : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hφ : Preserves φ)
    (hψ : Preserves ψ) {y : FreeGroup (Fin g ⊕ Fin g)} (hy : (cls y).toAdd = crossedHom ψ) :
    crossedHom (φ * ψ) = crossedHom φ + (cls (φ y)).toAdd := by
  have hφψ : Preserves (φ * ψ) := fun x y => (hφ _ _).trans (hψ _ _)
  refine eq_of_pairing fun x => ?_
  have h : intersectionForm g (cls (φ y)).toAdd (cls x).toAdd =
      letterPairing (φ⁻¹ x) - letterPairing (ψ⁻¹ (φ⁻¹ x)) := by
    rw [← crossedHom_pairing hψ, ← hy]
    simpa using hφ y (φ⁻¹ x)
  rw [crossedHom_pairing hφψ, map_add, LinearMap.add_apply, crossedHom_pairing hφ, h]
  simp

/-- The form is alternating. -/
private theorem form_self (x : Fin g ⊕ Fin g → ℤ) : intersectionForm g x x = 0 := by
  simp [form_apply, mul_comm]

/-- The form is skew-symmetric. -/
private theorem form_swap (x y : Fin g ⊕ Fin g → ℤ) :
    intersectionForm g y x = -intersectionForm g x y := by
  simp only [form_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The value of `d` at the inverse. -/
theorem letterPairing_inv (x : FreeGroup (Fin g ⊕ Fin g)) :
    letterPairing x⁻¹ = -letterPairing x := by
  have h1 : letterPairing (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 := by
    simpa using letterPairing_mul (1 : FreeGroup (Fin g ⊕ Fin g)) 1
  have h := letterPairing_mul x x⁻¹
  rw [mul_inv_cancel, h1, map_inv, toAdd_inv, map_neg, form_self] at h
  linarith

/-- The value of `k` at the conjugation by `y` is twice the class of `y`. -/
theorem crossedHom_conj (y : FreeGroup (Fin g ⊕ Fin g)) :
    crossedHom (MulAut.conj y) = 2 • (cls y).toAdd := by
  have hc (x : FreeGroup (Fin g ⊕ Fin g)) : cls (MulAut.conj y x) = cls x := by simp
  refine eq_of_pairing fun x => ?_
  rw [crossedHom_pairing fun _ _ => by rw [hc, hc], ← map_inv, MulAut.conj_apply, inv_inv,
    letterPairing_mul, letterPairing_mul, letterPairing_inv]
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply, form_self, form_swap (cls y).toAdd (cls x).toAdd, map_nsmul,
    LinearMap.smul_apply]
  ring

/-- The twist about the curve `b i`, which sends `a i` to `a i * b i`. -/
noncomputable def twist (i : Fin g) : MulAut (FreeGroup (Fin g ⊕ Fin g)) :=
  let f (n : ℤ) : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) := FreeGroup.lift
    (Sum.elim (fun j => FreeGroup.of (.inl j) * if j = i then FreeGroup.of (.inr i) ^ n else 1)
      fun j => FreeGroup.of (.inr j))
  MonoidHom.toMulEquiv (f 1) (f (-1))
    (FreeGroup.ext_hom _ _ fun j => by rcases j with j | j <;> by_cases h : j = i <;> simp [f, h])
    (FreeGroup.ext_hom _ _ fun j => by rcases j with j | j <;> by_cases h : j = i <;> simp [f, h])

/-- The value of `k` at the twist about the curve `b i` is `-b i`. -/
theorem crossedHom_twist (i : Fin g) : crossedHom (twist i) = Pi.single (.inr i) (-1) := by
  have h (j : Fin g ⊕ Fin g) : (twist i)⁻¹ (FreeGroup.of j) =
      (Sum.elim (fun j => FreeGroup.of (.inl j) * if j = i then (FreeGroup.of (.inr i))⁻¹ else 1)
        (fun j => FreeGroup.of (.inr j)) : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g)) j := by
    change (twist i).symm _ = _
    rcases j with j | j <;> simp [twist]
  ext (j | j)
  · simp [crossedHom, h]
  · by_cases hj : j = i
    · subst hj
      simp [crossedHom, h, letterPairing_mul, letterPairing_of, letterPairing_inv, form_apply, cls,
        Pi.single_apply]
    · simp [crossedHom, h, hj]

/-- The value of `d` at a commutator. -/
theorem letterPairing_commutator (x y : FreeGroup (Fin g ⊕ Fin g)) :
    letterPairing ⁅x, y⁆ = 2 * intersectionForm g (cls x).toAdd (cls y).toAdd := by
  rw [commutatorElement_def, letterPairing_mul, letterPairing_mul, letterPairing_mul,
    letterPairing_inv, letterPairing_inv]
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply, form_self, form_swap (cls x).toAdd (cls y).toAdd]
  ring

/-- The function `d` vanishes on the triple commutators. -/
private theorem letterPairing_eq_zero {x : FreeGroup (Fin g ⊕ Fin g)}
    (hx : x ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) :
    letterPairing x = 0 ∧ cls x = 1 := by
  have h1 (p : FreeGroup (Fin g ⊕ Fin g))
      (hp : p ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1) : cls p = 1 := by
    rw [Subgroup.top_lowerCentralSeries_one] at hp
    exact Abelianization.commutator_subset_ker cls hp
  rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, q, -, rfl⟩ := hx
    rw [letterPairing_commutator, h1 p hp, map_commutatorElement, h1 p hp]
    simp
  | one => simpa using letterPairing_commutator (1 : FreeGroup (Fin g ⊕ Fin g)) 1
  | mul x y _ _ hx hy => simp [letterPairing_mul, hx, hy]
  | inv x _ hx => simp [letterPairing_inv, hx]

/-- Twice the intersection form, as an alternating map. -/
private noncomputable def formMap : (Fin g ⊕ Fin g → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ where
  toFun v := 2 * intersectionForm g (v 0) (v 1)
  map_update_add' {inst} v i x y := by
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals (simp [Function.update_of_ne]; ring)
  map_update_smul' {inst} v i r x := by
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals (simp [Function.update_of_ne, -zsmul_eq_mul]; ring)
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all [form_self]

/-- Twice the intersection form, as a linear function on the exterior algebra. -/
private noncomputable def formFun : ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] ℤ :=
  ExteriorAlgebra.liftAlternating fun i => match i with
    | 2 => formMap
    | _ => 0

private theorem formFun_mul (y z : Fin g ⊕ Fin g → ℤ) :
    formFun (ExteriorAlgebra.ι ℤ y * ExteriorAlgebra.ι ℤ z) = 2 * intersectionForm g y z := by
  have h : ExteriorAlgebra.ι ℤ y * ExteriorAlgebra.ι ℤ z = ExteriorAlgebra.ιMulti ℤ 2 ![y, z] := by
    simp [ExteriorAlgebra.ιMulti_apply]
  rw [h, formFun, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  rfl

/-- The contraction of a triple by the form, in terms of its contraction with a vector. -/
private theorem formFun_contractLeft (w : Fin g ⊕ Fin g → ℤ)
    (t : ⋀[ℤ]^3 (Fin g ⊕ Fin g → ℤ)) :
    formFun (CliffordAlgebra.contractLeft ((intersectionForm g).flip w)
        (t : ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ))) =
      intersectionForm g (exteriorPower.tripleContraction (intersectionForm g) t) w := by
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext
    (f := formFun ∘ₗ CliffordAlgebra.contractLeft ((intersectionForm g).flip w) ∘ₗ
      (⋀[ℤ]^3 (Fin g ⊕ Fin g → ℤ)).subtype)
    (g := (intersectionForm g).flip w ∘ₗ
      exteriorPower.tripleContraction (intersectionForm g)) ?_) t
  ext v
  have hv : ExteriorAlgebra.ιMulti ℤ 3 v = ExteriorAlgebra.ι ℤ (v 0) *
      (ExteriorAlgebra.ι ℤ (v 1) * ExteriorAlgebra.ι ℤ (v 2)) := by
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    rfl
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    exteriorPower.ιMulti_apply_coe, hv]
  rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι, mul_sub, map_sub, map_sub, map_smul, mul_smul_comm, map_smul,
    ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm, map_smul]
  change _ • formFun (ExteriorAlgebra.ι ℤ _ * ExteriorAlgebra.ι ℤ _) -
    (_ • formFun (ExteriorAlgebra.ι ℤ _ * ExteriorAlgebra.ι ℤ _) -
      _ • formFun (ExteriorAlgebra.ι ℤ _ * ExteriorAlgebra.ι ℤ _)) = _
  rw [formFun_mul, formFun_mul, formFun_mul]
  simp only [exteriorPower.tripleContraction, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change _ = intersectionForm g ((intersectionForm g (v 0) (v 1) - intersectionForm g (v 1) (v 0)) •
    v 2 + (intersectionForm g (v 1) (v 2) - intersectionForm g (v 2) (v 1)) • v 0 +
      (intersectionForm g (v 2) (v 0) - intersectionForm g (v 0) (v 2)) • v 1) w
  rw [form_swap (v 0) (v 1), form_swap (v 1) (v 2), form_swap (v 0) (v 2)]
  have hf (a : Fin g ⊕ Fin g → ℤ) : (intersectionForm g).flip w a = intersectionForm g a w := rfl
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf]
  ring

/-- The function `d` is additive on the elements of class zero. -/
private theorem letterPairing_list_prod (l : List (FreeGroup (Fin g ⊕ Fin g)))
    (h : ∀ x ∈ l, cls x = 1) : letterPairing l.prod = (l.map letterPairing).sum := by
  induction l with
  | nil => simpa using letterPairing_commutator (1 : FreeGroup (Fin g ⊕ Fin g)) 1
  | cons x l ih =>
    rw [List.prod_cons, letterPairing_mul, ih fun y hy => h y (List.mem_cons_of_mem x hy),
      h x List.mem_cons_self]
    simp

/-- On the automorphisms that act trivially on the homology `k` is the contraction of the Johnson
homomorphism. -/
theorem crossedHom_eq_tripleContraction {φ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hφ : ∀ x, cls (φ x) = cls x) {t : ⋀[ℤ]^3 (Fin g ⊕ Fin g → ℤ)}
    (ht : Surface.IsJohnsonValue (fun x => (cls x).toAdd) (intersectionForm g) φ t) :
    crossedHom φ = exteriorPower.tripleContraction (intersectionForm g) t := by
  refine eq_of_pairing fun x => ?_
  obtain ⟨x, rfl⟩ := φ.surjective x
  obtain ⟨n, y, z, h, h'⟩ := ht x
  rw [crossedHom_pairing fun _ _ => by rw [hφ, hφ], hφ, ← formFun_contractLeft, ← h', map_sum]
  have hyz (i : Fin n) : cls ⁅y i, z i⁆ = 1 := (map_commutatorElement cls _ _).trans
    (commutatorElement_eq_one_iff_commute.2 (Commute.all _ _))
  have hl : ∀ u ∈ List.ofFn fun i => ⁅y i, z i⁆, cls u = 1 := fun u hu => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hu
    exact hyz i
  have aux {r c : FreeGroup (Fin g ⊕ Fin g)} (hr : letterPairing r = 0 ∧ cls r = 1)
      (hc : cls c = 1) : letterPairing (r * c * x) = letterPairing c + letterPairing x := by
    rw [letterPairing_mul, letterPairing_mul, map_mul, hr.1, hr.2, hc]
    simp
  have hc : cls (List.ofFn fun i => ⁅y i, z i⁆).prod = 1 :=
    (map_list_prod cls _).trans (List.prod_eq_one fun u hu => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exact hl v hv)
  have hφx := aux (letterPairing_eq_zero h) hc
  rw [inv_mul_cancel_right, inv_mul_cancel_right, letterPairing_list_prod _ hl, List.map_ofFn,
    List.sum_ofFn] at hφx
  rw [hφx]
  simp [formFun_mul, letterPairing_commutator]

end Published2.MoritaCrossed.Tests
