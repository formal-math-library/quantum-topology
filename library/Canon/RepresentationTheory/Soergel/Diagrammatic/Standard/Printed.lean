import Canon.RepresentationTheory.Soergel.Diagrammatic.Standard

universe u u₁ u₂

open Module TensorProduct CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord)

noncomputable section

namespace CoxeterMatrix.StandardGraphs

variable {B : Type u} {M : CoxeterMatrix B} {C : Type*} [Category C] [MonoidalCategory C]
  (obj : B → C)

/-- Standard graphs with boxes: the standard graphs without polynomials, boxes labelled by
`f ∈ R` (maps `𝟙 → 𝟙`) placed in context, and their composites.
See more: Elias–Williamson, *Soergel calculus*, Definitions 4.2–4.3, pp. 31–32.
Catalogue: rt-def-diagrammatic-category-d-std-standard-bimodules. -/
inductive IsBoxedStandardGraph (cap : ∀ s : B, obj s ⊗ obj s ≅ 𝟙_ C)
    (vertex : ∀ s t : B, s ≠ t → M s t ≠ 0 →
      (wordOf obj (braidWord M s t) ≅ wordOf obj (braidWord M t s)))
    {R : Type*} (box : R → End (𝟙_ C)) :
    ∀ {x y : List B}, (wordOf obj x ⟶ wordOf obj y) → Prop
  | ofStandard {x y : List B} {f : wordOf obj x ⟶ wordOf obj y} :
      IsStandardGraph obj cap vertex f → IsBoxedStandardGraph cap vertex box f
  | boxCtx (x w : List B) (r : R) :
      IsBoxedStandardGraph cap vertex box
        (ctxOf obj x w (y := []) (z := []) (box r : wordOf obj [] ⟶ wordOf obj []))
  | comp {x y z : List B} {f : wordOf obj x ⟶ wordOf obj y} {g : wordOf obj y ⟶ wordOf obj z} :
      IsBoxedStandardGraph cap vertex box f → IsBoxedStandardGraph cap vertex box g →
        IsBoxedStandardGraph cap vertex box (f ≫ g)

end CoxeterMatrix.StandardGraphs

namespace CoxeterMatrix.Realization

open StandardGraphs

variable {B : Type u} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- `D^std` over any commutative ring `k`: the generators and relations of the auxiliary
`StandardDiagrammaticCategory` (boxes, sliding (4.1), cap and cup, `2m_st`-valent vertices,
(4.5)–(4.9), cyclicity), and every map `B_x → B_y` a `k`-linear combination of standard graphs
with boxes (`span_boxedStandardGraph`).
`box_injective`, a field of the auxiliary, is not a printed relation: in the source it is a
consequence (it follows from `F^std`, `StandardFunctor.coeff_box`). Not carried: that this is the
category presented by the generators and relations (initiality), the grading, and direct sums of
grading shifts.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.3, p. 32.
Catalogue: rt-def-diagrammatic-category-d-std-standard-bimodules. -/
structure StandardGraphCategory extends P.StandardDiagrammaticCategory cs where
  /-- Every map `B_x → B_y` is a `k`-linear combination of standard graphs with boxes. -/
  span_boxedStandardGraph (x y : List B) :
    Submodule.span k {f : wordOf obj x ⟶ wordOf obj y |
      IsBoxedStandardGraph obj cap vertex (fun r : 𝓡 ↦ box r) f} = ⊤

variable {P cs}

/-- `D_Q` is the localization of `D` at `Q`, for the functor `L : D → D_Q` that is the identity
on generators: every `ψ : L X → L Y` becomes some `L φ` after a box `r ∈ R⁰` (a non-zero-divisor
of `R`) in the leftmost region, and `L φ = 0` only when a box `r ∈ R⁰` in the leftmost region
kills `φ` (`φ` is zero modulo `R`-torsion). As `Q = Frac(R)` inverts exactly `R⁰`, this is the
elementwise form of the bijectivity of
`Q ⊗_R Hom_D(X, Y) → Hom_{D_Q}(L X, L Y)`, `q ⊗ φ ↦ q · L φ`.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.14, p. 46; §5.5, p. 54.
Catalogue: rt-con-d-q-localized-functor-f-q. -/
def LocalizedDiagrammaticCategory.IsLocalizationAtQ {D : P.DiagrammaticHeckeModel cs}
    {DQ : P.LocalizedDiagrammaticCategory cs}
    (L : GeneratorFunctor D.gens DQ.gens id (AlgHom.id k 𝓡)) : Prop :=
  (∀ (X Y : D.C) (ψ : L.functor.obj X ⟶ L.functor.obj Y), ∃ r : 𝓡, r ∈ nonZeroDivisors 𝓡 ∧
      ∃ φ : X ⟶ Y, (λ_ _).inv ≫ (DQ.gens.box r : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) ▷ _ ≫ (λ_ _).hom ≫ ψ =
        L.functor.map φ) ∧
    ∀ (X Y : D.C) (φ : X ⟶ Y), L.functor.map φ = 0 → ∃ r : 𝓡, r ∈ nonZeroDivisors 𝓡 ∧
      (λ_ _).inv ≫ (D.gens.box r : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ _ ≫ (λ_ _).hom ≫ φ = 0

end CoxeterMatrix.Realization

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
