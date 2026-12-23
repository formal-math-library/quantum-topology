import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstruction

/-!
# Maps out of a basic construction with a finite basis

Let `(P, ι, e)` be a basic construction of `N ⊂ M` and let `B` be a finite basis of `M` over `N`.
A homomorphism `φ` of `M` extends to `P`, with `e` sent to `F`, as soon as `F` is self-adjoint,
compresses `φ x` to `φ (E_N x) F` and satisfies `∑ φ b F φ b⋆ = 1`.

## Main results

* `Canon.Subfactor.IsBasicConstruction.exists_lift`
-/

noncomputable section

universe u w

namespace Canon.Subfactor.IsBasicConstruction

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {B : Finset M} {P : Type u} [CStarAlgebra P] {ι : M →⋆ₐ[ℂ] P} {e : P}
  {A : Type w} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A homomorphism of `M` and a self-adjoint `F` with the relations of the Jones projection extend
to the basic construction. The range of the extension contains every element whose compressions
lie in the image of `M` times `F`. -/
theorem exists_lift (hP : N.IsBasicConstruction ι e) (hB : N.IsPimsnerPopaBasis B)
    (φ : M →⋆ₐ[ℂ] A) {F : A} (hF : star F = F)
    (hcorner : ∀ x, F * φ x * F = φ (N.condExp x : M) * F)
    (hsum : ∑ b ∈ B, φ b * F * φ (star b) = 1) :
    ∃ Φ : P →⋆ₐ[ℂ] A, (∀ x, Φ (ι x) = φ x) ∧ Φ e = F ∧
      ∀ T, (∀ b ∈ B, ∀ b' ∈ B, ∃ v, F * (φ (star b) * T * φ b') * F = φ v * F) →
        T ∈ Set.range Φ := by
  classical
  have hrec : ∀ x, ∑ b ∈ B, b * (N.condExp (star b * x) : M) = x :=
    (isPimsnerPopaBasis_iff _ _).1 hB
  choose m hm using fun (y : P) (x : M) => hP.exists_mul_proj_eq hB (y * ι x)
  have m_eq : ∀ {y x z}, y * ι x * e = ι z * e → m y x = z := fun h =>
    hP.ι_mul_proj_injective ((hm _ _).symm.trans h)
  have m_add : ∀ y y' x, m (y + y') x = m y x + m y' x := fun y y' x => m_eq <| by
    rw [add_mul, add_mul, map_add, add_mul, hm, hm]
  have m_expand : ∀ y x, m y x = ∑ b ∈ B, m y b * (N.condExp (star b * x) : M) := fun y x =>
    m_eq <| by
      conv_lhs => rw [← hrec x]
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hP.proj_mul_ι, ← mul_assoc (ι b), ← mul_assoc y, ← mul_assoc y, hm]
      simp only [mul_assoc]
  -- the map, and its action on the products `φ x * F`
  let Φ₀ : P → A := fun y => ∑ b ∈ B, φ (m y b) * F * φ (star b)
  have key : ∀ y x, Φ₀ y * (φ x * F) = φ (m y x) * F := fun y x => by
    rw [m_expand y x, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc φ (m y b) * F * φ (star b) * (φ x * F) = φ (m y b) * (F * φ (star b * x) * F) := by
          rw [map_mul]; simp only [mul_assoc]
      _ = _ := by rw [hcorner, ← mul_assoc, ← map_mul]
  have hFN : ∀ a : N, F * φ (a : M) = φ (a : M) * F := fun a => by
    have h1 := hcorner ((star a : N) : M)
    rw [N.condExp_coe] at h1
    have h2 := congrArg star h1
    simp only [star_mul, hF, StarMemClass.coe_star, map_star, star_star, ← mul_assoc] at h2
    rw [← h2, hcorner, N.condExp_coe]
  have ext_right : ∀ {X Y : A}, (∀ x, X * (φ x * F) = Y * (φ x * F)) → X = Y := fun {X Y} h => by
    rw [← mul_one X, ← mul_one Y, ← hsum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, h, mul_assoc]
  have expand : ∀ X, ∑ b ∈ B, ∑ b' ∈ B,
      φ b * (F * (φ (star b) * X * φ b') * F) * φ (star b') = X := fun X => by
    conv_rhs => rw [← one_mul X, ← mul_one (1 * X), ← hsum]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  let Φ : P →⋆ₐ[ℂ] A :=
    { toFun := Φ₀
      map_one' := ext_right fun x => by
        rw [key, one_mul, m_eq (z := x) (by rw [one_mul])]
      map_mul' := fun y y' => ext_right fun x => by
        rw [mul_assoc, key, key, key, m_eq (z := m y (m y' x))]
        rw [mul_assoc y y', mul_assoc y, hm, ← mul_assoc, hm]
      map_zero' := ext_right fun x => by
        rw [key, m_eq (z := 0) (by rw [zero_mul, zero_mul, map_zero, zero_mul]), map_zero,
          zero_mul, zero_mul]
      map_add' := fun y y' => ext_right fun x => by
        rw [add_mul, key, key, key, m_add, map_add, add_mul]
      commutes' := fun c => ext_right fun x => by
        rw [key, m_eq (z := c • x) (by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, map_smul]), map_smul, smul_mul_assoc, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul]
      map_star' := fun y => by
        rw [← expand (Φ₀ (star y)), ← expand (star (Φ₀ y))]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        have hl : ∀ z a a', F * (φ (star a) * Φ₀ z * φ a') * F =
            φ (N.condExp (star a * m z a') : M) * F := fun z a a' => by
          rw [← hcorner, map_mul]
          simp only [mul_assoc, key]
        have hr : star (F * (φ (star b') * Φ₀ y * φ b) * F) =
            F * (φ (star b) * star (Φ₀ y) * φ b') * F := by
          simp only [star_mul, hF, ← map_star, star_star, mul_assoc]
        rw [← hr, hl, hl, star_mul, hF, ← map_star, ← StarMemClass.coe_star, hFN]
        have hE : ((star (N.condExp (star b' * m y b)) : N) : M) =
            (N.condExp (star b * m (star y) b') : M) := by
          refine hP.ι_mul_proj_injective ?_
          have h1 : ι (N.condExp (star b' * m y b) : M) * e = e * (ι (star b') * y * ι b) * e := by
            rw [← hP.proj_mul_ι_mul_proj, map_mul]
            simp only [mul_assoc]
            rw [← mul_assoc y, hm]
          have h2 : ι (N.condExp (star b * m (star y) b') : M) * e =
              e * (ι (star b) * star y * ι b') * e := by
            rw [← hP.proj_mul_ι_mul_proj, map_mul]
            simp only [mul_assoc]
            rw [← mul_assoc (star y), hm]
          have h3 := congrArg star h1
          simp only [star_mul, hP.proj_star, ← map_star, star_star] at h3
          rw [h2, ← hP.proj_mul_ι, StarMemClass.coe_star, h3]
          simp only [mul_assoc]
        rw [hE] }
  have hι : ∀ x, Φ (ι x) = φ x := fun x => ext_right fun z => by
    show Φ₀ _ * _ = _
    rw [key, m_eq (z := x * z) (by rw [map_mul]), map_mul, mul_assoc]
  have he : Φ e = F := ext_right fun x => by
    show Φ₀ _ * _ = _
    rw [key, m_eq (z := (N.condExp x : M)) (hP.proj_mul_ι_mul_proj x), ← hcorner, mul_assoc]
  refine ⟨Φ, hι, he, fun T hT => ?_⟩
  choose! v hv using hT
  refine ⟨∑ b ∈ B, ∑ b' ∈ B, ι b * (ι (v b b') * e) * ι (star b'), ?_⟩
  conv_rhs => rw [← expand T]
  simp only [map_sum, map_mul, hι, he]
  exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun b' hb' => by rw [hv b hb b' hb']

end Canon.Subfactor.IsBasicConstruction

end
