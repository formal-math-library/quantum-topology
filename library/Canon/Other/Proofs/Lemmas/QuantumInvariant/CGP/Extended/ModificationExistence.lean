import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveSplitting
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationBoxAt
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationGraph

/-!
# Local modifications exist

In every box of a modification on a compatible triple the strand can be broken through any
`V_α ⊗ W` that its colour splits through, if `W` has the remaining degree: there is a graph with
a compatible class that agrees with the old one outside the box. A projective colour splits
through `V_α ⊗ (V_α* ⊗ P)`, so every strand of projective colour can be modified.

## Main results

* `Canon.ColouredTriple.exists_modificationCoupons`
* `Canon.ColouredTriple.exists_isModificationWith`
* `Canon.ColouredTriple.IsModificationBox.exists_isModificationIn`
* `Canon.ColouredTriple.exists_isLocalModification`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {φ : E3 → X.manifold.carrier} {P W : UnrolledWeightModule r} {α : ℂ}

/-- A modification by given coupons exists in a box of a compatible triple when `W` has the value
on the strand through the box less the degree of `V_α`. -/
theorem exists_isModificationWith (hX : X.IsCompatible) (hφ : X.IsModificationBox P φ)
    (f : CouponColour (UnrolledWeightModule r) [(P, true)]
      [(highestWeightModule r α, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
      [(P, true)])
    (hα : ∀ n : ℤ, α ≠ n) (hfg : f ≫ g = 𝟙 _)
    (hW : ∀ (e : X.graph.Strand) (γ : C(Circle, ↥X.graph.imageᶜ)),
      φ !₂[1, 0, 1] ∈ X.graph.curve e '' X.graph.domain e →
        IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e) (X.graph.domain e)
          γ → weightDegree (X.omega (loopHomologyClass γ) -
            QuotientAddGroup.mk (α + r - 1)) W) :
    ∃ G ω', X.IsModificationWith φ f g G ω' := by
  obtain ⟨e, a, b, η, c, w, hb⟩ := hφ.exists_boxStrand
  obtain ⟨G, hG, hs, hc, hk⟩ := hφ.exists_graph hb f g
  have hmid : φ !₂[1, 0, 1] = boxCoordinates φ !₂[1, 0, 2] := by
    refine congrArg φ ?_
    ext i; fin_cases i <;> simp; norm_num
  obtain ⟨ω', hcomp, hag⟩ := hφ.exists_compatible_of_eq hs hc hk hX hG
    (weightDegree_highestWeightModule_iff.2 rfl) fun e γ he => hW e γ (hmid ▸ he)
  exact ⟨G, ω', hφ, hα, hfg, hs, hc, hk, hcomp, hag⟩

/-- A projective colour splits through `V_α` and a colour that has, for each of its degrees, that
degree less the degree of `V_α`. -/
theorem exists_modificationCoupons (α : ℂ) (P : UnrolledWeightModule r) [Projective P] :
    ∃ (W : UnrolledWeightModule r)
      (f : CouponColour (UnrolledWeightModule r) [(P, true)]
        [(highestWeightModule r α, true), (W, true)])
      (g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
        [(P, true)]),
      f ≫ g = 𝟙 _ ∧
        ∀ d, weightDegree d P → weightDegree (d - QuotientAddGroup.mk (α + r - 1)) W := by
  set V := highestWeightModule r α
  obtain ⟨f₀, g₀, h₀⟩ := exists_splitting_of_projective α P
  let f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (Vᘁ ⊗ P, true)] :=
    (ρ_ P).hom ≫ f₀ ≫ V ◁ (ρ_ (Vᘁ ⊗ P)).inv
  let g : CouponColour (UnrolledWeightModule r) [(V, true), (Vᘁ ⊗ P, true)] [(P, true)] :=
    (V ◁ (ρ_ (Vᘁ ⊗ P)).hom) ≫ g₀ ≫ (ρ_ P).inv
  have hfg : f ≫ g = 𝟙 _ := by
    show ((ρ_ P).hom ≫ f₀ ≫ V ◁ (ρ_ (Vᘁ ⊗ P)).inv) ≫
      (V ◁ (ρ_ (Vᘁ ⊗ P)).hom) ≫ g₀ ≫ (ρ_ P).inv = 𝟙 (P ⊗ 𝟙_ (UnrolledWeightModule r))
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← Category.assoc f₀, h₀, Category.id_comp, Iso.hom_inv_id]
  refine ⟨Vᘁ ⊗ P, f, g, hfg, fun d hd => ?_⟩
  have h := weightDegree_tensor
      (weightDegree_rightDual (weightDegree_highestWeightModule_iff (α := α) (r := r).2 rfl)) hd
  rwa [sub_eq_neg_add]

namespace IsModificationBox

variable (hφ : X.IsModificationBox P φ) (hX : X.IsCompatible)
include hφ hX

/-- The class takes a degree of the colour of the box on a meridian of the strand through it. -/
lemma weightDegree_omega {e : X.graph.Strand} {γ : C(Circle, ↥X.graph.imageᶜ)}
    (he : φ !₂[1, 0, 1] ∈ X.graph.curve e '' X.graph.domain e)
    (hγ : IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e) (X.graph.domain e)
      γ) : weightDegree (X.omega (loopHomologyClass γ)) P := by
  obtain ⟨t, ht, hte⟩ := he
  have hmid : φ !₂[1, 0, 1] = boxCoordinates φ !₂[1, 0, 2] := by
    refine congrArg φ ?_
    ext i; fin_cases i <;> simp; norm_num
  rw [← (hφ.of_curve_eq (z := 2) ht (by norm_num) (hte.trans hmid)).1]
  exact hX e γ hγ

/-- A modification by given coupons exists in a box when `W` has, for each degree of the colour
of the box, that degree less the degree of `V_α`. -/
theorem exists_isModificationWith_of_weightDegree
    (f : CouponColour (UnrolledWeightModule r) [(P, true)]
      [(highestWeightModule r α, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
      [(P, true)])
    (hα : ∀ n : ℤ, α ≠ n) (hfg : f ≫ g = 𝟙 _)
    (hW : ∀ d, weightDegree d P → weightDegree (d - QuotientAddGroup.mk (α + r - 1)) W) :
    ∃ G ω', X.IsModificationWith φ f g G ω' :=
  exists_isModificationWith hX hφ f g hα hfg fun _ _ he hγ =>
    hW _ (hφ.weightDegree_omega hX he hγ)

/-- Every box of a compatible triple holds a modification with any new degree that is no
integer. -/
theorem exists_isModificationIn (α : ℂ) (hα : ∀ n : ℤ, α ≠ n) :
    ∃ G ω', X.IsModificationIn φ G ω' := by
  have := hφ.projective
  obtain ⟨W, f, g, hfg, hW⟩ := exists_modificationCoupons α P
  obtain ⟨G, ω', hm⟩ := hφ.exists_isModificationWith_of_weightDegree hX f g hα hfg hW
  exact ⟨G, ω', P, W, α, f, g, hm⟩

end IsModificationBox

/-- A compatible triple with a strand of projective colour has a local modification. -/
theorem exists_isLocalModification (hX : X.IsCompatible) (hP : X.HasProjectiveEdge) :
    ∃ G ω', X.IsLocalModification G ω' := by
  obtain ⟨e, hP⟩ := hP
  obtain ⟨t, ht⟩ : (interior (X.graph.domain e)).Nonempty := by
    rcases e with i | i
    · exact ⟨0, by simp [EmbeddedRibbonGraph.domain]⟩
    · refine ⟨1 / 2, ?_⟩
      show (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1)
      rw [interior_Icc]
      constructor <;> norm_num
  obtain ⟨φ, hφ, -⟩ := X.exists_isModificationBox hP ht Filter.univ_mem
  obtain ⟨G, ω', hm⟩ := hφ.exists_isModificationIn hX (1 / 2) fun n hn => by
    have h2 : (2 : ℤ) * n = 1 := by
      have : (2 : ℂ) * n = 1 := by rw [← hn]; norm_num
      exact_mod_cast this
    omega
  exact ⟨G, ω', isLocalModification_iff.2 ⟨φ, hm⟩⟩

end Canon.ColouredTriple

end
