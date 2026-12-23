/-
The complex `C{j ≥ s}` of the surgery formulas in knot Floer homology.
-/
import Canon.KnotFloer.MappingCone

/-!
# The quotient complex on which the horizontal map depends

The surgery formulas in knot Floer homology are mapping cones of maps `vₛ` and `hₛ` from complexes
`A⁺ₛ` to `B⁺`.  The map `hₛ` is the projection of `A⁺ₛ` onto `C{j ≥ s}`, followed by multiplication
by `U ^ s`, which identifies this complex with `C{j ≥ 0}`, and by a chain homotopy equivalence from
`C{j ≥ 0}` to `B⁺`.

## Main definitions

* `Published2.KnotComplex.jComplex C s`: the complex `C{j ≥ s}`.
* `Published2.KnotComplex.shiftIso C s`: its identification with `C{j ≥ 0}`.

## Main results

* `Published2.KnotComplex.horizontalMap_eq`: the three steps of the map `hₛ`.
-/

noncomputable section

namespace Published2.KnotComplex

open Finsupp KnotFloer FurtherNotions.KnotFloer

variable {G : Type*}

/-- The region `j ≥ s` of the plane. -/
def jRegion (s : ℤ) : Set (ℤ × ℤ) :=
  {p | s ≤ p.2}

theorem isUpperSet_jRegion (s : ℤ) : IsUpperSet (jRegion s) := fun _ _ h ha =>
  le_trans (show s ≤ _ from ha) h.2

/-- The complex `C{j ≥ s}`, the quotient of the full knot complex on which `hₛ` depends.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9 -/
abbrev jComplex (C : KnotFloer.KnotComplex G) (s : ℤ) : GradedUComplex (G × ℤ) :=
  region C (jRegion s) (isUpperSet_jRegion s).ordConnected

/-- Multiplication by `U ^ s` is a bijection from the basis of `C{j ≥ s}` onto that of
`C{j ≥ 0}`. -/
def shiftBasis (C : KnotFloer.KnotComplex G) (s : ℤ) :
    (jComplex C s).basis ≃ (bComplex' C).basis where
  toFun p := ⟨(p.1.1, p.1.2 - s), by
    have h : s ≤ p.1.2 + C.alexander p.1.1 := p.2
    change 0 ≤ p.1.2 - s + C.alexander p.1.1
    omega⟩
  invFun q := ⟨(q.1.1, q.1.2 + s), by
    have h : 0 ≤ q.1.2 + C.alexander q.1.1 := q.2
    change s ≤ q.1.2 + s + C.alexander q.1.1
    omega⟩
  left_inv p := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv q := Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))

/-- The bijection of the bases is multiplication by `U ^ s` on the full complex. -/
theorem domLCongr_shiftBasis (C : KnotFloer.KnotComplex G) (s : ℤ) :
    (Finsupp.domLCongr (shiftBasis C s) : _ ≃ₗ[ZMod 2] _).toLinearMap =
      projection (infinityShift G s) (jComplex C s).basis (bComplex' C).basis := by
  refine lhom_ext fun p c => Finsupp.ext fun q => ?_
  have h : infinityShift G s (mapDomain Subtype.val (single p c)) =
      single (shiftBasis C s p).1 c := by
    rw [mapDomain_single]
    exact mapDomain_single
  refine (congrArg (· q) (Finsupp.domLCongr_single (R := ZMod 2) (shiftBasis C s) p c)).trans ?_
  exact (single_apply_left Subtype.val_injective _ _ _).symm.trans (congrArg (· q.1) h.symm)

/-- Multiplication by `U ^ s` takes what lies outside of `C{j ≥ s}` to what lies outside of
`C{j ≥ 0}`. -/
theorem infinityShift_eq_zero (C : KnotFloer.KnotComplex G) (s : ℤ) :
    ∀ p ∉ regionBasis C.alexander (jRegion s), ∀ r ∈ regionBasis C.alexander bRegion',
      infinityShift G s (single p 1) r = 0 := fun p hp r hr => by
  simp only [infinityShift, lmapDomain_apply, mapDomain_single]
  refine single_eq_of_ne fun e => hp ?_
  subst e
  have h : 0 ≤ p.2 - s + C.alexander p.1 := hr
  show s ≤ p.2 + C.alexander p.1
  omega

/-- It is a chain map of `F₂[U]`-modules of degree `-2 s`. -/
theorem isGradedChainMap_shiftBasis (C : KnotFloer.KnotComplex G) (s : ℤ) :
    IsGradedChainMap (jComplex C s) (bComplex' C) (-(2 * s))
      (Finsupp.domLCongr (shiftBasis C s) : _ ≃ₗ[ZMod 2] _).toLinearMap := by
  have hs := infinityShift_eq_zero C s
  refine ⟨?_, ?_, fun p q hq => ?_⟩
  · rw [domLCongr_shiftBasis,
      projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hs q hq r hr)),
      projection_comp _ _ _ _ _ fun _ _ p hp r hr => Or.inr ?_,
      C.infinityShift_comp_infinityDifferential]
    by_contra hne
    exact hp (isUpperSet_bRegion' (C.mem_support_infinityDifferential (mem_support_iff.2 hne)).1 hr)
  · rw [domLCongr_shiftBasis,
      projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hs q hq r hr)),
      projection_comp _ _ _ _ _ fun _ _ p hp r hr => Or.inr ?_]
    · congr 1
      exact Finsupp.lhom_ext fun p c => by simp [infinityShift, sub_right_comm]
    · by_contra hne
      exact hp (isUpperSet_bRegion' (level_le_of_infinityShift_ne_zero C.alexander hne) hr)
  · have h : q = shiftBasis C s p := by
      have hq' := Finsupp.support_single_subset
        ((Finsupp.domLCongr_single (R := ZMod 2) (shiftBasis C s) p (1 : ZMod 2)) ▸ hq)
      exact Finset.mem_singleton.1 hq'
    subst h
    show C.maslov p.1.1 + 2 * (p.1.2 - s) = C.maslov p.1.1 + 2 * p.1.2 + -(2 * s)
    ring

/-- **The identification of `C{j ≥ s}` with `C{j ≥ 0}`** by multiplication by `U ^ s`, for any
integer `s`: an isomorphism of complexes of `F₂[U]`-modules, which takes the basis element `[x, a]`
to `[x, a - s]` and has degree `-2 s`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9 -/
def shiftIso (C : KnotFloer.KnotComplex G) (s : ℤ) :
    {f : (jComplex C s).Chain ≃ₗ[ZMod 2] (bComplex' C).Chain //
      IsGradedChainMap (jComplex C s) (bComplex' C) (-(2 * s)) f.toLinearMap} :=
  ⟨Finsupp.domLCongr (shiftBasis C s), isGradedChainMap_shiftBasis C s⟩

/-- Regions with the same basis elements have the same complex. -/
theorem region_congr (C : KnotFloer.KnotComplex G) {S T : Set (ℤ × ℤ)} {hS : S.OrdConnected}
    {hT : T.OrdConnected} (h : regionBasis C.alexander S = regionBasis C.alexander T) :
    region C S hS = region C T hT := by
  have key : ∀ (P Q : Set (G × ℤ)), P = Q → ∀ h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄',
      GradedUComplex.mk P (projection (infinityDifferential C.differential) P P)
        (projection (infinityShift G 1) P P) (fun p => infinityGrading C.maslov p.1) h₁ h₂ h₃ h₄ =
      GradedUComplex.mk Q (projection (infinityDifferential C.differential) Q Q)
        (projection (infinityShift G 1) Q Q) (fun p => infinityGrading C.maslov p.1)
          h₁' h₂' h₃' h₄' := by
    rintro P _ rfl _ _ _ _ _ _ _ _
    rfl
  exact key _ _ h _ _ _ _ _ _ _ _

/-- For `s` at most the Alexander gradings of the generators `A⁺ₛ` is `C{j ≥ s}`. -/
theorem aComplex_eq_jComplex (C : KnotFloer.KnotComplex G) {s : ℤ} (hs : ∀ x, s ≤ C.alexander x) :
    aComplex C s = jComplex C s := by
  refine region_congr C (Set.ext fun p => ?_)
  have := hs p.1
  show 0 ≤ max p.2 (p.2 + C.alexander p.1 - s) ↔ s ≤ p.2 + C.alexander p.1
  omega

/-- The projection of `A⁺ₛ` onto `C{j ≥ s}` followed by the identification with `C{j ≥ 0}` is
multiplication by `U ^ s`. -/
theorem shiftIso_comp_projection (C : KnotFloer.KnotComplex G) (s : ℤ) :
    (shiftIso C s).1.toLinearMap ∘ₗ
        projection LinearMap.id (aComplex C s).basis (jComplex C s).basis =
      projection (infinityShift G s) (aComplex C s).basis (bComplex' C).basis := by
  have h : (shiftIso C s).1.toLinearMap = _ := domLCongr_shiftBasis C s
  rw [h, projection_comp _ _ _ _ _
      (fun _ _ q hq r hr => .inr (infinityShift_eq_zero C s q hq r hr)), LinearMap.comp_id]

/-- The three steps of the map `hₛ`: the projection onto `C{j ≥ s}`, the identification with
`C{j ≥ 0}`, and the canonical chain homotopy equivalence from `C{j ≥ 0}` to `B⁺`. -/
theorem horizontalMap_eq (C : KnotFloer.KnotComplex G) (s : ℤ) (e : FlipEquivalence C)
    (_he : IsCanonicalFlip C e.1) : (horizontalMap C s e).1 =
      e.1 ∘ₗ (shiftIso C s).1.toLinearMap ∘ₗ
        projection LinearMap.id (aComplex C s).basis (jComplex C s).basis := by
  rw [shiftIso_comp_projection]
  rfl

end Published2.KnotComplex

end
