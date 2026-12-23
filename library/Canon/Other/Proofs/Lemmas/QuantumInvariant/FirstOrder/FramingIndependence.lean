import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.AlternatingSum

/-!
# The alternating sums in colour two do not depend on the framing

Diagrams of two framings of one link have, for matchings of their components with those of the
link that carry the coloured brackets to threaded brackets, the same alternating sums in colour two.

## Main results

* `Canon.LinkDiagram.altTwo_eq_of_framings`
-/

noncomputable section

open Finset LaurentPolynomial Canon.KnotPolynomial

namespace Canon.LinkDiagram

variable {D E : LinkDiagram} {K : Link} {f g : Fin K.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hf : ∀ j, IsFraming (K.curve j) (f j)} {hg : ∀ j, IsFraming (K.curve j) (g j)}

/-- A component in colour two with its writhe taken off has the same factor in every framing. -/
private theorem framing_factor (w w' : ℤ) :
    T (-3 * w) * C ((w + 1).negOnePow : ℤ) * ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (1 : ℤ) *
        (isUnit_T (R := ℤ) 1).unit ^ ((1 : ℤ) * 1 + 2 * 1)) ^ (w - w') : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      T (-3 * w') * C ((w' + 1).negOnePow : ℤ) := by
  have hneg : (((-1 : ℤ[T;T⁻¹]ˣ) ^ (w - w') : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C ((w - w').negOnePow : ℤ) := by
    rw [Int.negOnePow_def, ← show Units.map ((C : ℤ →+* ℤ[T;T⁻¹]) : ℤ →* ℤ[T;T⁻¹]) (-1) = -1 from
      Units.ext (by simp), ← map_zpow, Units.coe_map]
    rfl
  rw [zpow_one, mul_zpow, Units.val_mul, hneg, ← zpow_mul, T_unit_zpow]
  rw [show T (-3 * w) * C ((w + 1).negOnePow : ℤ) * (C ((w - w').negOnePow : ℤ) *
      T ((1 * 1 + 2 * 1) * (w - w') * 1)) = T (-3 * w) * T ((1 * 1 + 2 * 1) * (w - w') * 1) *
      (C ((w + 1).negOnePow : ℤ) * C ((w - w').negOnePow : ℤ)) by ring, ← T_add, ← map_mul,
    ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  · ring
  · congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨w - w', by ring⟩

/-- Diagrams of two framings of one link have the same alternating sums in colour two. -/
theorem altTwo_eq_of_framings {κD : D.Component ≃ Fin K.numComponents}
    {κE : E.Component ≃ Fin K.numComponents}
    (hlkD : ∀ x y, D.doubledLinkingMatrix x y =
      2 * (⟨K, f, hf⟩ : SpatialFramedLink).linkingMatrix (κD x) (κD y))
    (hκD : ∀ c : Fin K.numComponents → ℤ,
      Skein.SpaceBracket.evalAt (isUnit_T (R := ℤ) 1).unit (D.coloredBracket (c ∘ κD)) =
        Skein.SpaceBracket.threadValue (isUnit_T (R := ℤ) 1).unit
          (⟨K, f, hf⟩ : SpatialFramedLink).toFramedLink
          (fun i : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i)))
    (hlkE : ∀ x y, E.doubledLinkingMatrix x y =
      2 * (⟨K, g, hg⟩ : SpatialFramedLink).linkingMatrix (κE x) (κE y))
    (hκE : ∀ c : Fin K.numComponents → ℤ,
      Skein.SpaceBracket.evalAt (isUnit_T (R := ℤ) 1).unit (E.coloredBracket (c ∘ κE)) =
        Skein.SpaceBracket.threadValue (isUnit_T (R := ℤ) 1).unit
          (⟨K, g, hg⟩ : SpatialFramedLink).toFramedLink
          (fun i : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i)))
    (S : Finset D.Component) :
    E.altTwo (S.map (κD.trans κE.symm).toEmbedding) = D.altTwo S := by
  classical
  set e := κD.trans κE.symm
  set F : SpatialFramedLink := ⟨K, f, hf⟩
  set G : SpatialFramedLink := ⟨K, g, hg⟩
  have hsD : ∀ x, D.selfWrithe x = F.framingNumber (κD x) := fun x =>
    mul_left_cancel₀ (two_ne_zero (α := ℤ))
      (by rw [← doubledLinkingMatrix_self, hlkD, SpatialFramedLink.linkingMatrix, dif_pos rfl])
  have hsE : ∀ y, E.selfWrithe y = G.framingNumber (κE y) := fun y =>
    mul_left_cancel₀ (two_ne_zero (α := ℤ))
      (by rw [← doubledLinkingMatrix_self, hlkE, SpatialFramedLink.linkingMatrix, dif_pos rfl])
  have key : ∀ U : Finset D.Component,
      T (-3 * ∑ y ∈ U.map e.toEmbedding, E.selfWrithe y) *
        E.framedColoredJones (fun y => if y ∈ U.map e.toEmbedding then 2 else 1) =
      T (-3 * ∑ x ∈ U, D.selfWrithe x) *
        D.framedColoredJones (fun x => if x ∈ U then 2 else 1) := by
    intro U
    set m : Fin K.numComponents → ℤ := fun i => if κD.symm i ∈ U then 1 else 0
    have eD : D.coloredBracket (m ∘ κD) = Skein.SpaceBracket.threadValue
        (isUnit_T (R := ℤ) 1).unit F.toFramedLink
        (fun i : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i)) :=
      (evalAt_variable _).symm.trans (hκD m)
    have eE : E.coloredBracket (m ∘ κE) = Skein.SpaceBracket.threadValue
        (isUnit_T (R := ℤ) 1).unit G.toFramedLink
        (fun i : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i)) :=
      (evalAt_variable _).symm.trans (hκE m)
    rw [Skein.SpaceBracket.threadValue_colour_of_framing K hf hg m, ← eD] at eE
    have hmem : ∀ y, y ∈ U.map e.toEmbedding ↔ κD.symm (κE y) ∈ U := fun y => by
      rw [mem_map_equiv]
      rfl
    have cD : (fun x => ((if x ∈ U then 2 else 1 : ℕ) : ℤ) - 1) = m ∘ κD := funext fun x => by
      by_cases h : x ∈ U <;> simp [m, h]
    have cE : (fun y => ((if y ∈ U.map e.toEmbedding then 2 else 1 : ℕ) : ℤ) - 1) = m ∘ κE :=
      funext fun y => by
        by_cases h : κD.symm (κE y) ∈ U
        · rw [if_pos ((hmem y).2 h), Function.comp_apply, show m (κE y) = 1 from if_pos h]
          norm_num
        · rw [if_neg fun hy => h ((hmem y).1 hy), Function.comp_apply,
            show m (κE y) = 0 from if_neg h]
          norm_num
    have h₁ : ∏ y, ((((if y ∈ U.map e.toEmbedding then 2 else 1 : ℕ) : ℤ) - 1) *
          (E.selfWrithe y + 1)).negOnePow =
        ∏ x ∈ U, (G.framingNumber (κD x) + 1).negOnePow := by
      rw [← prod_subset (subset_univ (U.map e.toEmbedding)) fun y _ hy => by
          rw [if_neg hy]; simp,
        prod_map]
      refine prod_congr rfl fun x hx => ?_
      rw [if_pos (mem_map_of_mem _ hx), hsE]
      simp [e]
    have h₂ : ∏ x, ((((if x ∈ U then 2 else 1 : ℕ) : ℤ) - 1) * (D.selfWrithe x + 1)).negOnePow =
        ∏ x ∈ U, (F.framingNumber (κD x) + 1).negOnePow := by
      rw [← prod_subset (subset_univ U) fun x _ hx => by simp [if_neg hx]]
      refine prod_congr rfl fun x hx => ?_
      rw [if_pos hx, hsD]
      norm_num
    have h₃ : (∏ j, ((((-1 : ℤ[T;T⁻¹]ˣ) ^ m j * (isUnit_T (R := ℤ) 1).unit ^
          (m j * m j + 2 * m j)) ^ (G.framingNumber j - F.framingNumber j) : ℤ[T;T⁻¹]ˣ) :
            ℤ[T;T⁻¹])) =
        ∏ x ∈ U, ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (1 : ℤ) * (isUnit_T (R := ℤ) 1).unit ^
          ((1 : ℤ) * 1 + 2 * 1)) ^ (G.framingNumber (κD x) - F.framingNumber (κD x)) :
            ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
      rw [← κD.prod_comp, ← prod_subset (subset_univ U) fun x _ hx => by simp [m, hx]]
      refine prod_congr rfl fun x hx => ?_
      simp [m, hx]
    have hT : ∀ (c : D.Component → ℤ) (t : Finset D.Component),
        (T (∑ x ∈ t, c x) : ℤ[T;T⁻¹]) = ∏ x ∈ t, T (c x) := fun c t => by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih => rw [sum_cons, prod_cons, T_add, ih]
    have h₁' := congrArg (fun z : ℤˣ => (C (z : ℤ) : ℤ[T;T⁻¹])) h₁
    have h₂' := congrArg (fun z : ℤˣ => (C (z : ℤ) : ℤ[T;T⁻¹])) h₂
    simp only [Units.coe_prod, map_prod] at h₁' h₂'
    rw [framedColoredJones, framedColoredJones, cD, cE, eE, map_prod, map_prod, h₁', h₂', h₃,
      sum_map, mul_sum, mul_sum, hT, hT]
    simp only [← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun x hx => ?_
    rw [hsD, hsE]
    simp only [e, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact framing_factor _ _
  rw [altTwo, altTwo]
  congr 1
  refine (sum_nbij' (fun U => U.map e.toEmbedding) (fun U => U.map e.symm.toEmbedding) ?_ ?_ ?_ ?_
    fun U hU => ?_).symm
  · intro U hU
    simpa using hU
  · intro U hU
    simp only [mem_powerset] at hU ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    obtain ⟨z, hz, rfl⟩ := mem_map.1 (hU hy)
    simpa using hz
  · intro U _
    ext x
    simp [mem_map_equiv]
  · intro U _
    ext x
    simp [mem_map_equiv]
  · rw [key, ← Finset.map_sdiff, card_map]

end Canon.LinkDiagram

end
