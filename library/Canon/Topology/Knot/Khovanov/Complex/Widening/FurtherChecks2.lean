import Canon.Topology.Knot.Khovanov.Complex

noncomputable section

open scoped TensorProduct

namespace Khovanov

namespace FurtherChecks2

/-- A finite product of pure tensors is the pure tensor of the pointwise product.
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem prod_tprod {ι κ : Type*} (v : κ → ι → DualNumber GroundRing) (F : Finset κ) :
    ∏ k ∈ F, PiTensorProduct.tprod GroundRing (v k) =
      PiTensorProduct.tprod GroundRing (∏ k ∈ F, v k) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; rfl
  | insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, PiTensorProduct.tprod_mul_tprod]

/-- `mulAlong` on a pure tensor: the factors over each `k` multiplied together.
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem mulAlong_tprod {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ)
    (w : ι → DualNumber GroundRing) :
    mulAlong GroundRing f (PiTensorProduct.tprod GroundRing w) =
      PiTensorProduct.tprod GroundRing fun k => ∏ i ∈ Finset.univ.filter (f · = k), w i := by
  simp only [mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
    PiTensorProduct.singleAlgHom_apply]
  rw [prod_tprod]
  congr 1
  funext k
  rw [Finset.prod_apply, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MonoidHom.mulSingle_apply, Pi.mulSingle_apply]
  by_cases h : f i = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- The deformed `Δ(a)` placed on the circles `p`, `q`, in the elements `X_p`, `X_q`:
`fst a • (X_q + X_p + c X_p X_q) + snd a • X_p X_q`.
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem lift_deformedComul {κ : Type*} [DecidableEq κ] (p q : κ) (a : DualNumber GroundRing) :
    TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          q).toLinearMap) (deformedComul GroundRing GroundRing.c a) =
      a.fst • (PiTensorProduct.singleAlgHom (R := GroundRing)
          (A := fun _ : κ => DualNumber GroundRing) q DualNumber.eps +
        PiTensorProduct.singleAlgHom (R := GroundRing)
          (A := fun _ : κ => DualNumber GroundRing) p DualNumber.eps +
        GroundRing.c • (PiTensorProduct.singleAlgHom (R := GroundRing)
          (A := fun _ : κ => DualNumber GroundRing) p DualNumber.eps *
          PiTensorProduct.singleAlgHom (R := GroundRing)
            (A := fun _ : κ => DualNumber GroundRing) q DualNumber.eps)) +
      a.snd • (PiTensorProduct.singleAlgHom (R := GroundRing)
          (A := fun _ : κ => DualNumber GroundRing) p DualNumber.eps *
        PiTensorProduct.singleAlgHom (R := GroundRing)
          (A := fun _ : κ => DualNumber GroundRing) q DualNumber.eps) := by
  simp only [deformedComul, comul, LinearMap.add_apply, LinearMap.smulRight_apply,
    AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.sndHom_apply,
    map_add, map_smul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    ← PiTensorProduct.mul_def, map_one, one_mul, mul_one]
  module

/-- `Δ(a) = Δ(1) · (a ⊗ 1)` on the circles `p`, `q`.
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem lift_deformedComul_eq_mul {κ : Type*} [DecidableEq κ] (p q : κ)
    (a : DualNumber GroundRing) :
    TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          q).toLinearMap) (deformedComul GroundRing GroundRing.c a) =
      TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          q).toLinearMap) (deformedComul GroundRing GroundRing.c 1) *
        PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          p a := by
  have ha : a = a.fst • (1 : DualNumber GroundRing) + a.snd • DualNumber.eps := by
    ext <;> simp
  have hAA : PiTensorProduct.singleAlgHom (R := GroundRing)
      (A := fun _ : κ => DualNumber GroundRing) p DualNumber.eps *
      PiTensorProduct.singleAlgHom (R := GroundRing)
        (A := fun _ : κ => DualNumber GroundRing) p DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  rw [lift_deformedComul, lift_deformedComul]
  conv_rhs => rw [ha, map_add, map_smul, map_smul, map_one]
  simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, Algebra.smul_def, map_one, map_zero,
    one_mul, mul_one]
  linear_combination (-(algebraMap GroundRing _ a.snd * (1 + algebraMap GroundRing _
        GroundRing.c * PiTensorProduct.singleAlgHom (R := GroundRing)
          (A := fun _ : κ => DualNumber GroundRing) q DualNumber.eps))) * hAA

/-- The deformed `Δ` placed on `(p, q)` or on `(q, p)` is the same: `Δ` is cocommutative.
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem lift_deformedComul_comm {κ : Type*} [DecidableEq κ] (p q : κ)
    (a : DualNumber GroundRing) :
    TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          q).toLinearMap) (deformedComul GroundRing GroundRing.c a) =
      TensorProduct.lift (PiTensorProduct.mul.compl₁₂
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          q).toLinearMap
        (PiTensorProduct.singleAlgHom (R := GroundRing) (A := fun _ : κ => DualNumber GroundRing)
          p).toLinearMap) (deformedComul GroundRing GroundRing.c a) := by
  rw [lift_deformedComul, lift_deformedComul,
    mul_comm (PiTensorProduct.singleAlgHom (R := GroundRing)
      (A := fun _ : κ => DualNumber GroundRing) q DualNumber.eps),
    add_comm (PiTensorProduct.singleAlgHom (R := GroundRing)
      (A := fun _ : κ => DualNumber GroundRing) q DualNumber.eps)]

/-- For a section `σ` of `f` with `#κ = #ι + 1`, exactly one `k₀` lies off the image of `σ`.
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem exists_off_section {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι) (σ : ι → κ)
    (h : Function.LeftInverse f σ) (hc : Fintype.card κ = Fintype.card ι + 1) :
    ∃ k₀, ∀ k, σ (f k) ≠ k ↔ k = k₀ := by
  classical
  have him : Finset.univ.filter (fun k => σ (f k) = k) = Finset.univ.image σ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk
      exact ⟨f k, hk⟩
    · rintro ⟨i, rfl⟩
      rw [h i]
  have hcard : (Finset.univ.filter (fun k => σ (f k) = k)).card = Fintype.card ι := by
    rw [him, Finset.card_image_of_injective _ h.injective, Finset.card_univ]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset κ)) (fun k => σ (f k) = k)
  rw [hcard, Finset.card_univ, hc] at hsum
  have h1 : (Finset.univ.filter (fun k => ¬ σ (f k) = k)).card = 1 := by omega
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1
  refine ⟨k₀, fun k => ?_⟩
  have := Finset.ext_iff.mp hk₀ k
  simpa using this

end FurtherChecks2

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- `splitAlong` on a pure tensor: for a section `σ` of `f` whose one circle off its image is
`k₀`, the deformed `Δ` of the factor `w (f k₀)`, placed on `(σ (f k₀), k₀)`, times the pure
tensor of the other factors (`1` on the two split circles).
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem splitAlong_tprod [DecidableEq ι] {f : κ → ι} {σ : ι → κ} {k₀ : κ}
    (h : Function.LeftInverse f σ) (hk : ∀ k, σ (f k) ≠ k ↔ k = k₀)
    (w : ι → DualNumber GroundRing) :
    splitAlong f σ (⨂ₜ[GroundRing] i, w i) =
      TensorProduct.lift (PiTensorProduct.mul.compl₁₂
          (PiTensorProduct.singleAlgHom (R := GroundRing)
            (A := fun _ : κ => DualNumber GroundRing) (σ (f k₀))).toLinearMap
          (PiTensorProduct.singleAlgHom (R := GroundRing)
            (A := fun _ : κ => DualNumber GroundRing) k₀).toLinearMap)
          (deformedComul GroundRing GroundRing.c (w (f k₀))) *
        ⨂ₜ[GroundRing] k, if f k = f k₀ then 1 else w (f k) := by
  have hσk₀ : σ (f k₀) ≠ k₀ := (hk k₀).mpr rfl
  have hoff : ∀ k, k ≠ k₀ → σ (f k) = k := fun k hne => by
    by_contra e
    exact hne ((hk k).mp e)
  have hf : Finset.univ.filter (fun k => σ (f k) ≠ k) = {k₀} := by
    ext k
    simp [hk]
  have hm : mulAlong GroundRing σ (⨂ₜ[GroundRing] i, w i) =
      ⨂ₜ[GroundRing] k, if k = k₀ then 1 else w (f k) := by
    rw [FurtherChecks2.mulAlong_tprod]
    congr 1
    funext k
    by_cases hk0 : k = k₀
    · rw [if_pos hk0]
      refine Finset.prod_eq_one fun i hi => ?_
      exfalso
      rw [Finset.mem_filter] at hi
      apply hσk₀
      rw [← hk0, ← hi.2, h i]
    · rw [if_neg hk0]
      have hfil : Finset.univ.filter (σ · = k) = {f k} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi
          rw [← hi, h i]
        · rintro rfl
          exact hoff k hk0
      rw [hfil, Finset.prod_singleton]
  simp only [splitAlong, LinearMap.comp_apply, hm, hf, Finset.sum_singleton,
    ← PiTensorProduct.mul_def]
  rw [FurtherChecks2.lift_deformedComul_eq_mul _ _ (w (f k₀)), mul_assoc]
  congr 1
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext k
  simp only [Pi.mul_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply]
  by_cases hkp : k = σ (f k₀)
  · have hfk : f k = f k₀ := by rw [hkp, h (f k₀)]
    rw [if_pos hkp, if_pos hfk, mul_one, if_neg (hkp ▸ hσk₀), hfk]
  · rw [if_neg hkp, one_mul]
    by_cases hk0 : k = k₀
    · rw [if_pos hk0, if_pos (by rw [hk0])]
    · have hfk : f k ≠ f k₀ := fun e => hkp (by rw [← e, hoff k hk0])
      rw [if_neg hk0, if_neg hfk]

/-- `splitAlong` is the deformed `Δ` on the split factor: on a pure tensor that is `1` off the
circle `f k₀`, it is `Δ(a)` placed on `(σ (f k₀), k₀)`.
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem splitAlong_tprod_update [DecidableEq ι] {f : κ → ι} {σ : ι → κ} {k₀ : κ}
    (h : Function.LeftInverse f σ) (hk : ∀ k, σ (f k) ≠ k ↔ k = k₀)
    (a : DualNumber GroundRing) :
    splitAlong f σ
        (⨂ₜ[GroundRing] i, Function.update (fun _ : ι => (1 : DualNumber GroundRing)) (f k₀) a i) =
      TensorProduct.lift (PiTensorProduct.mul.compl₁₂
          (PiTensorProduct.singleAlgHom (R := GroundRing)
            (A := fun _ : κ => DualNumber GroundRing) (σ (f k₀))).toLinearMap
          (PiTensorProduct.singleAlgHom (R := GroundRing)
            (A := fun _ : κ => DualNumber GroundRing) k₀).toLinearMap)
          (deformedComul GroundRing GroundRing.c a) := by
  rw [splitAlong_tprod h hk, Function.update_self]
  have h1 : (⨂ₜ[GroundRing] k, if f k = f k₀ then (1 : DualNumber GroundRing)
      else Function.update (fun _ => (1 : DualNumber GroundRing)) (f k₀) a (f k)) = 1 := by
    rw [PiTensorProduct.one_def]
    congr 1
    funext k
    by_cases hfk : f k = f k₀
    · rw [if_pos hfk]
      rfl
    · rw [if_neg hfk, Function.update_of_ne hfk]
      rfl
  rw [h1, mul_one]

/-- `splitAlong f σ` does not depend on the section `σ` of the two-to-one `f`.
See more: Khovanov, A categorification of the Jones polynomial, §4.2, unnumbered, eqs. (40)-(43).
Catalogue: qt-con-khovanov-cube-of-resolutions. -/
theorem splitAlong_section_indep (f : κ → ι) (σ σ' : ι → κ) (h : Function.LeftInverse f σ)
    (h' : Function.LeftInverse f σ') (hc : Fintype.card κ = Fintype.card ι + 1) :
    splitAlong f σ = splitAlong f σ' := by
  classical
  obtain ⟨k₀, hk⟩ := FurtherChecks2.exists_off_section f σ h hc
  obtain ⟨k₁, hk₁⟩ := FurtherChecks2.exists_off_section f σ' h' hc
  have hσk₀ : σ (f k₀) ≠ k₀ := (hk k₀).mpr rfl
  have hσ'k₁ : σ' (f k₁) ≠ k₁ := (hk₁ k₁).mpr rfl
  have hoff : ∀ k, k ≠ k₀ → σ (f k) = k := fun k hne => by
    by_contra e
    exact hne ((hk k).mp e)
  have hfib : ∀ k, f k = f k₀ → k = k₀ ∨ k = σ (f k₀) := fun k e => by
    by_cases hne : k = k₀
    · exact Or.inl hne
    · right
      rw [← e, hoff k hne]
  have hf1 : f k₁ = f k₀ := by
    by_cases e : k₁ = k₀
    · rw [e]
    · by_cases e' : σ' (f k₁) = k₀
      · rw [← e', h' (f k₁)]
      · exfalso
        apply hσ'k₁
        calc σ' (f k₁) = σ (f (σ' (f k₁))) := (hoff _ e').symm
          _ = σ (f k₁) := by rw [h' (f k₁)]
          _ = k₁ := hoff k₁ e
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  simp only [LinearMap.compMultilinearMap_apply]
  rw [splitAlong_tprod h hk, splitAlong_tprod h' hk₁, hf1]
  congr 1
  rw [hf1] at hσ'k₁
  have hp : f (σ' (f k₀)) = f k₀ := h' (f k₀)
  rcases hfib _ hp with hp' | hp' <;> rcases hfib _ hf1 with hq' | hq'
  · exact absurd (hp'.trans hq'.symm) hσ'k₁
  · rw [hp', hq', FurtherChecks2.lift_deformedComul_comm]
  · rw [hp', hq']
  · exact absurd (hp'.trans hq'.symm) hσ'k₁

end Khovanov
