import Canon.TangleGeneral.Higher.Proofs.Slots.SlotEquivalence

/-!
# Readings which do not see what is forgotten

Let a map forget data, by a weak equivalence over every subcomplex of its target, and let a part of
its source be all that lies over its image.  Then forgetting is a weak equivalence of the part onto
the image.  If the map has a section and a reading of the part does not see the data, the reading
is a weak equivalence as soon as the image deforms to families on which it is one.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_toRange_of_saturated`: the part and its image.
* `TangleGeneral.Higher.isWeakEquivalence_of_forgetting`: the readings.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Higher

variable {S F G : SSet.{0}} {j : S ⟶ F} {f : F ⟶ G}

/-- Simplices over the image come from the part when the part is saturated. -/
theorem exists_of_mem_range
    (hsat : ∀ (L : SimplexCategoryᵒᵖ) (x : F.obj L) (u : S.obj L),
      f.app L x = f.app L (j.app L u) → ∃ u', j.app L u' = x)
    {L : SimplexCategoryᵒᵖ} {x : F.obj L}
    (hx : f.app L x ∈ (SSet.Subcomplex.range (j ≫ f)).obj L) : ∃ u, j.app L u = x :=
  let ⟨u, hu⟩ := hx
  hsat L x u hu.symm

variable (hinj : ∀ L, Function.Injective (j.app L))
  (hsat : ∀ (L : SimplexCategoryᵒᵖ) (x : F.obj L) (u : S.obj L),
    f.app L x = f.app L (j.app L u) → ∃ u', j.app L u' = x)
  (hf : ∀ T : G.Subcomplex, Canon.IsWeakEquivalence (T.fromPreimage f))

include hinj hsat hf in
/-- **A saturated part maps onto its image by a weak equivalence.** -/
theorem isWeakEquivalence_toRange_of_saturated :
    Canon.IsWeakEquivalence (SSet.Subcomplex.toRange (j ≫ f)) := by
  let e : S ⟶ ((SSet.Subcomplex.range (j ≫ f)).preimage f : SSet.{0}) :=
    SSet.Subcomplex.lift j (by
      rintro L _ ⟨u, rfl⟩
      exact ⟨u, rfl⟩)
  have : ∀ L, IsIso (e.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun u u' h ↦ hinj L (congrArg Subtype.val h),
      fun x ↦ (exists_of_mem_range hsat x.2).imp fun _ h ↦ Subtype.ext h⟩
  have := NatIso.isIso_of_isIso_app e
  have he : SSet.Subcomplex.toRange (j ≫ f) =
      e ≫ (SSet.Subcomplex.range (j ≫ f)).fromPreimage f :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
  rw [he]
  exact (@Canon.IsWeakEquivalence.of_isIso _ _ e this).comp (hf _)

include hinj hsat hf in
/-- **Readings which do not see the data.** When the image deforms, after a weak equivalence onto
it, to families of the part on which the reading is a weak equivalence, so is the reading. -/
theorem isWeakEquivalence_of_forgetting {i : G ⟶ F} (hi : ∀ L x, f.app L (i.app L x) = x)
    {R : SSet.{0}} {r : S ⟶ R}
    (hr : ∀ (L : SimplexCategoryᵒᵖ) (u u' : S.obj L),
      f.app L (j.app L u) = f.app L (j.app L u') → r.app L u = r.app L u')
    {C : SSet.{0}} {m : C ⟶ S} (hρ : Canon.IsWeakEquivalence (m ≫ r)) {Z : SSet.{0}}
    {p : Z ⟶ (SSet.Subcomplex.range (j ≫ f) : SSet.{0})} {q : Z ⟶ C}
    (hp : Canon.IsWeakEquivalence p)
    (hq : HomotopyClass.mk (q ≫ m ≫ SSet.Subcomplex.toRange (j ≫ f)) = HomotopyClass.mk p) :
    Canon.IsWeakEquivalence r := by
  have hex : ∀ (L : SimplexCategoryᵒᵖ) (x : (SSet.Subcomplex.range (j ≫ f) : SSet.{0}).obj L),
      ∃ u, j.app L u = i.app L x.1 := fun L x ↦
    exists_of_mem_range hsat (by rw [hi]; exact x.2)
  let g : (SSet.Subcomplex.range (j ≫ f) : SSet.{0}) ⟶ S :=
    { app := fun L ↦ ↾fun x ↦ (hex L x).choose
      naturality := fun L L' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hinj L' <| by
        refine (hex L' _).choose_spec.trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply j a (hex L x).choose).symm
        refine (NatTrans.naturality_apply i a x.1).trans ?_
        exact (congrArg (F.map a) (hex L x).choose_spec).symm }
  have hg : SSet.Subcomplex.toRange (j ≫ f) ≫ g ≫ r = r :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ hr L _ u <| by
      show f.app L (j.app L (hex L _).choose) = _
      rw [(hex L _).choose_spec, hi]
      rfl
  rw [← hg]
  refine (isWeakEquivalence_toRange_of_saturated hinj hsat hf).comp
    (isWeakEquivalence_of_section ?_ hp hq)
  rwa [Category.assoc, hg]

end TangleGeneral.Higher
