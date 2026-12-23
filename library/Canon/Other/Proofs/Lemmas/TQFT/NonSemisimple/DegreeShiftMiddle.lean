import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShift

/-!
# Degree shifts at the middle surface

A shift of the lower part by one degree on all components of the middle surface passes through the
upper part: the composite is shifted by that degree.

## Main results

* `Canon.DecoratedCobordism.IsGluing.degreeShift_const`;
* `Canon.DecoratedCobordism.IsComposite.degreeShift_const`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- The degree of a constant function on the components is that constant. -/
private lemma topDegree_const_outFace (M : DecoratedCobordism S T)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (y : T.surface.carrier) :
    M.topDegree (fun _ ↦ a) (M.bordism.outFace y) = a :=
  M.topDegree_outFace _ y

/-- A gluing whose lower part is shifted by a constant degree is the gluing shifted by it. -/
theorem IsGluing.degreeShift_const {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} (h : IsGluing M₁ M₂ M) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsGluing (M₁.degreeShift fun _ ↦ a) M₂ (M.degreeShift fun _ ↦ a) := by
  obtain ⟨hw, j₁, j₂, e₁, e₂, hu, hi, hseam, hin, hout, himg, hcp, hst, c,
    ⟨f₁, h₁, p₁, c₁⟩, ⟨f₂, h₂, p₂, c₂⟩, c₃⟩ := h
  let d : M.Carrier → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := (range j₂).indicator fun _ ↦ a
  have hA : (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint)).Finite :=
    M.finite_basePoints.union (((finite_range _).image _).image _)
  let g : LocallyConstant ↥(Subtype.val ⁻¹'
      (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint)) : Set M.Complement)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
    ⟨fun p ↦ d p.1.1,
      have : Finite ↥(Subtype.val ⁻¹'
          (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint)) : Set M.Complement) :=
        (hA.preimage Subtype.val_injective.injOn).to_subtype
      IsLocallyConstant.of_discrete _⟩
  have hd₂ : ∀ p, d (j₂ p) = a := fun p ↦ indicator_of_mem (mem_range_self p) _
  have hd₀ : ∀ x, d (j₁ (M₁.bordism.inFace x)) = 0 := fun x ↦
    indicator_of_notMem (fun hx ↦ by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hi.subset ⟨mem_range_self _, hx⟩
      exact M₁.bordism.inFace_ne_outFace x y (e₁.2.1 hy).symm) _
  refine ⟨hw, j₁, j₂, e₁, e₂, hu, hi, hseam, hin, hout, himg, hcp, hst,
    c + RelativeCohomologyOne.connecting g, ⟨f₁, h₁, p₁, ?_⟩, ⟨f₂, h₂, p₂, ?_⟩, ?_⟩
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) c₁
      (RelativeCohomologyOne.map_connecting_eq f₁ h₁ _ _ fun p hp ↦ ?_))
    show d (f₁ p).1 = M₁.topDegree (fun _ ↦ a) p.1
    rw [p₁]
    rcases hp with ⟨x, -, hx⟩ | ⟨y, -, hy⟩
    · rw [← hx, hd₀, topDegree_inFace]
    · rw [← hy, hseam, hd₂, topDegree_const_outFace]
  · refine (map_add _ _ _).trans ((congrArg₂ (· + ·) c₂
      (RelativeCohomologyOne.map_connecting_eq_zero_of_extension f₂ h₂ _
        (LocallyConstant.const _ a) fun p _ ↦ ?_)).trans (add_zero M₂.omega))
    show d (f₂ p).1 = a
    rw [p₂, hd₂]
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) c₃
      (RelativeCohomologyOne.map_connecting_eq _ _ _ _ fun p hp ↦ ?_))
    show d p.1 = M.topDegree (fun _ ↦ a) p.1
    rcases hp with ⟨x, -, hx⟩ | ⟨z, -, hz⟩
    · have e : p.1 = M.bordism.inFace x := hx.symm
      rw [e, topDegree_inFace, ← hin, hd₀]
    · have e : p.1 = M.bordism.outFace z := hz.symm
      rw [e, topDegree_const_outFace, ← hout, hd₂]

/-- So is a composite. -/
theorem IsComposite.degreeShift_const {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} (h : IsComposite M₁ M₂ M)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsComposite (M₁.degreeShift fun _ ↦ a) M₂ (M.degreeShift fun _ ↦ a) :=
  let ⟨N₁, N₂, N, h₁, h₂, hN, hg⟩ := h
  ⟨N₁.degreeShift fun _ ↦ a, N₂, N.degreeShift fun _ ↦ a, h₁.degreeShift _, h₂,
    hN.degreeShift _, hg.degreeShift_const a⟩

end Canon.DecoratedCobordism

end
