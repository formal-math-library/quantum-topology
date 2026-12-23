/-
The pentagon defect of a lift to the Brauer–Picard categorical group.
-/
import Canon.TensorCat.GradedExtension.Realisation

/-!
# The fourth obstruction

For a monoidal functor `T` from a group `G` to a presentation of `BrPic(C)`, chosen isomorphisms
between the two bracketings of the equivalences `T g ⊠ T h ⊠ T l → T (g h l)` fail the pentagon by
a function of four elements of `G` with values in `k^×`.

* `TensorCat.BrauerPicardPresentation.HasScalarAutomorphisms S`: the automorphisms of each named
  equivalence are the nonzero scalars.
* `TensorCat.BrauerPicardPresentation.IsPentagonDefect S T x`: the class `x ∈ H⁴(G, k^×)` is that
  of such a defect.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]

/-- The third homotopy group of the Brauer–Picard 2-group presented by `S` is `k^×`: the
automorphisms, as bimodule functors, of every equivalence named in `S` are the multiples of the
identity by a unique element of `k^×`.

Convention: stated as a property of a presentation over any finite tensor category; it is the case for a fusion category over an algebraically closed field, the setting of the source, and not for the zero category.

See more: egno-tensor-categories p.282 -/
def BrauerPicardPresentation.HasScalarAutomorphisms (S : BrauerPicardPresentation k C P) : Prop :=
  ∀ {X Y : P} (f : X ⟶ Y) (η : S.map f ≅ S.map f), ∃! a : kˣ,
    ∀ m, η.hom.1.app m = (a : k) • 𝟙 ((S.map f).toFunctor.obj m)

/-- The class `x ∈ H⁴(G, k^×)`, trivial action, is a **pentagon defect** of the lift `T`: for some
presentations `t` of each `T (g h)` as the product of `T g` and `T h` that the tensorators of `T`
carry the products in `S` to, and some associativity isomorphisms `a` between the two bracketings
`T g ⊠ T h ⊠ T l → T (g h l)`, the pentagon on four degrees fails by a factor `z (g, h, l, n)`,
for a cocycle `z` in the class `x`.

Convention: the composite along the outer bracketings is `z` times the composite through the inner one, the opposite convention replacing the class by its inverse; the class is unique, so an invariant of `T`, when the automorphisms are scalars (`k` algebraically closed, `𝟙` simple), the setting of the source, and need not be otherwise.

See more: egno-tensor-categories p.282 -/
def BrauerPicardPresentation.IsPentagonDefect (S : BrauerPicardPresentation k C P)
    (T : MonoidalFunctor (Discrete G) P) (x : groupCohomology (unitsModule k G) 4) : Prop :=
  letI bm : G → FinBimodCat k C C := fun g =>
    (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))
  ∃ (t : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (bm g) (bm h) (bm m))
    (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m), BimodClass.AssocIso (t p) (t p') (t q) (t q'))
    (z : groupCohomology.cocycles (unitsModule k G) 4),
    groupCohomology.π (unitsModule k G) 4 z = x ∧
      (∀ {g h m : G} (p : g * h = m),
        (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).IsInduced (t p) (𝟙 (bm g)) (𝟙 (bm h))
          (S.map ((Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom ≫
            eqToHom (congrArg (fun j => T.obj ⟨j⟩) p)))) ∧
      ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl) (p₃ : l * n = ln)
        (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln) (p₇ : h * ln = hln)
        (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
        (u : (bm g).carrier) (v : (bm h).carrier) (r : (bm l).carrier) (s : (bm n).carrier),
        ((a p₄ p₃ p₈ p₉).iso (((t p₁).functor.functor.obj u).obj v) r s).hom ≫
            ((a p₁ p₇ p₉ p₁₀).iso u v (((t p₃).functor.functor.obj r).obj s)).hom =
          ((Additive.toMul (α := kˣ)
              (groupCohomology.iCocycles (unitsModule k G) 4 z ![g, h, l, n]) : kˣ) : k) •
            (((t p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso u v r).hom).app s ≫
              ((a p₅ p₆ p₈ p₁₀).iso u (((t p₂).functor.functor.obj v).obj r) s).hom ≫
                ((t p₁₀).functor.functor.obj u).map ((a p₂ p₃ p₆ p₇).iso v r s).hom)

end TensorCat

end
