/-
Adjoints of a 1-morphism and of its composite with another.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# Adjoints of composites with a fixed 1-morphism

Let `p : o ⟶ a` and `C : a ⟶ b` have adjoints. Transposing 2-morphisms between `p ≫ C` and a third
1-morphism `q : o ⟶ b` along the adjunction of `C` is pasted with the unit or counit of the
composite adjunction, and zigzags back to the given 2-morphism.

* `BraidedDualizability.AdjointPaste.exists_iso_unit`, `exists_iso_counit`: uniqueness of
  adjoints with their units and counits.
* `BraidedDualizability.AdjointPaste.unit_paste`, `counit_paste`: the pastings.
* `BraidedDualizability.AdjointPaste.unit_zigzag`, `counit_zigzag`: the zigzags.
-/

namespace BraidedDualizability.AdjointPaste

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two right adjoints are isomorphic compatibly with the units. -/
theorem exists_iso_unit {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (adj' : f ⊣ g') :
    ∃ ι : g ≅ g', adj.unit ≫ f ◁ ι.hom = adj'.unit := by
  refine ⟨conjugateIsoEquiv adj adj' (Iso.refl f), ?_⟩
  simpa using Adjunction.unit_conjugateEquiv adj adj' (𝟙 f)

/-- Two left adjoints are isomorphic compatibly with the counits. -/
theorem exists_iso_counit {a b : B} {f f' : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (adj' : f' ⊣ g) :
    ∃ ι : f ≅ f', g ◁ ι.hom ≫ adj'.counit = adj.counit := by
  refine ⟨(conjugateIsoEquiv adj' adj).symm (Iso.refl g), ?_⟩
  have h := Adjunction.conjugateEquiv_counit adj' adj ((conjugateEquiv adj' adj).symm (𝟙 g))
  rw [Equiv.apply_symm_apply, id_whiskerRight, Category.id_comp] at h
  exact h.symm

variable {o a b : B} {p : o ⟶ a} {C : a ⟶ b} {q : o ⟶ b} {G : b ⟶ a}

/-- The unit of a composite adjunction pasted with a 2-morphism out of the composite of the
left adjoints. -/
theorem unit_paste {p' : a ⟶ o} {D' : b ⟶ o} (adjC : C ⊣ G) (adjP : p ⊣ p')
    {η : 𝟙 o ⟶ (p ≫ C) ≫ D'} (ι : D' ≅ G ≫ p')
    (hι : η ≫ (p ≫ C) ◁ ι.hom = (adjP.comp adjC).unit) (rev : p ≫ C ⟶ q) :
    adjP.unit ≫ ((ρ_ p).inv ≫ p ◁ adjC.unit ≫ (α_ p C G).inv ≫ rev ▷ G) ▷ p' =
      (η ≫ rev ▷ D') ≫ q ◁ ι.hom ≫ (α_ q G p').inv := by
  rw [Category.assoc, ← whisker_exchange_assoc, reassoc_of% hι]
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit]
  bicategory

/-- A 2-morphism into the composite of the right adjoints pasted with the counit of a composite
adjunction. -/
theorem counit_paste {p' : a ⟶ o} {D' : b ⟶ o} (adjC : G ⊣ C) (adjP : p' ⊣ p)
    {δ : (p ≫ C) ≫ D' ⟶ 𝟙 o} (ι : D' ≅ G ≫ p')
    (hι : (p ≫ C) ◁ ι.hom ≫ (adjC.comp adjP).counit = δ) (gen : q ⟶ p ≫ C) :
    gen ▷ D' ≫ δ = q ◁ ι.hom ≫ (α_ q G p').inv ≫
      (gen ▷ G ≫ (α_ p C G).hom ≫ p ◁ adjC.counit ≫ (ρ_ p).hom) ▷ p' ≫ adjP.counit := by
  rw [← hι, ← whisker_exchange_assoc]
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit]
  bicategory

/-- A 2-morphism out of a composite with a left adjoint is its transpose followed by the
counit. -/
theorem unit_zigzag (adjC : C ⊣ G) (rev : p ≫ C ⟶ q) :
    ((ρ_ p).inv ≫ p ◁ adjC.unit ≫ (α_ p C G).inv ≫ rev ▷ G) ▷ C ≫
      (α_ q G C).hom ≫ q ◁ adjC.counit ≫ (ρ_ q).hom = rev := by
  calc _ = 𝟙 _ ⊗≫ p ◁ adjC.unit ▷ C ⊗≫ (rev ▷ (G ≫ C) ≫ q ◁ adjC.counit) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ p ◁ leftZigzag adjC.unit adjC.counit ⊗≫ rev := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = rev := by rw [adjC.left_triangle]; bicategory

/-- A 2-morphism into a composite with a right adjoint is the unit followed by its transpose. -/
theorem counit_zigzag (adjC : G ⊣ C) (gen : q ⟶ p ≫ C) :
    ((ρ_ q).inv ≫ q ◁ adjC.unit ≫ (α_ q G C).inv) ≫
      (gen ▷ G ≫ (α_ p C G).hom ≫ p ◁ adjC.counit ≫ (ρ_ p).hom) ▷ C = gen := by
  calc _ = 𝟙 _ ⊗≫ (q ◁ adjC.unit ≫ gen ▷ (G ≫ C)) ⊗≫ p ◁ adjC.counit ▷ C ⊗≫ 𝟙 _ := by
        bicategory
    _ = gen ⊗≫ p ◁ rightZigzag adjC.unit adjC.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [rightZigzag]; bicategory
    _ = gen := by rw [adjC.right_triangle]; bicategory

/-- The unit of a composite with an adjunction carried along its right adjoint. -/
theorem comp_unit_ofIsoRight {p' : a ⟶ o} {G' : b ⟶ a} (adjC : C ⊣ G) (adjP : p ⊣ p')
    (θ : G ≅ G') :
    (adjP.comp (adjC.ofIsoRight θ)).unit = (adjP.comp adjC).unit ≫ (p ≫ C) ◁ θ.hom ▷ p' := by
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, Adjunction.ofIsoRight]
  bicategory

/-- The counit of a composite with an adjunction carried along its left adjoint. -/
theorem comp_counit_ofIsoLeft {p' : a ⟶ o} {G' : b ⟶ a} (adjC : G ⊣ C) (adjP : p' ⊣ p)
    (θ : G ≅ G') :
    ((adjC.ofIsoLeft θ).comp adjP).counit = (p ≫ C) ◁ θ.inv ▷ p' ≫ (adjC.comp adjP).counit := by
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit,
      Adjunction.ofIsoLeft]
  bicategory

end BraidedDualizability.AdjointPaste
