import Canon.Topology.Category.CompactlyGenerated

universe u w

open CategoryTheory Topology TopologicalSpace

namespace CompactlyGenerated

/-- The minimal closed equivalence relation `E_min` of a k-space `X`: the intersection of all
equivalence relations `r` on `X` whose graph `{(x, y) | r x y}` is closed in the k-ified product
`k(X × X)` (the product `X × X` with Mathlib's `TopologicalSpace.compactlyGenerated` topology,
test spaces compact Hausdorff in universe `u`). Its graph is itself closed in `k(X × X)`, so it is
the least such relation; it is the equality relation exactly when `X` is weak Hausdorff.
Original citation: Riehl, Categorical Homotopy Theory, §6.1.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Proposition A.10 and following prose.
See more: Schwede, Global homotopy theory, App. A, unnumbered (p. 699, prose following Prop. A.10).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 64, unnumbered.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 422, prose).
Catalogue: ht-con-weak-hausdorffification. -/
def weakHausdorffSetoid (X : CompactlyGenerated.{u, w}) : Setoid X :=
  sInf {r : Setoid X | IsClosed[compactlyGenerated.{u} (X × X)] {p : X × X | r p.1 p.2}}

/-- The weak Hausdorffification functor `w : kTop → kTop`. It sends a k-space `X` to the quotient
`wX = X / E_min` by `weakHausdorffSetoid X`, with the quotient topology (a quotient of a k-space is
a k-space), and a continuous map `f : X → Y` to the induced map `wX → wY`, `[x] ↦ [f x]`; this is
well defined because `(f × f)⁻¹ E_min(Y)` is an equivalence relation closed in `k(X × X)`. The
usual codomain is the full subcategory `CGTop` of weak Hausdorff k-spaces; that `wX` lies in it
is a catalogued result, so the functor is recorded with codomain `kTop`.
Original citation: Riehl, Categorical Homotopy Theory, §6.1.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Proposition A.10.
See more: Schwede, Global homotopy theory, App. A, unnumbered (p. 699, prose following Prop. A.10).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 64, unnumbered.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 422, prose).
Catalogue: ht-con-weak-hausdorffification. -/
def weakHausdorffification : CompactlyGenerated.{u, w} ⥤ CompactlyGenerated.{u, w} where
  obj X := of.{u} (Quotient (weakHausdorffSetoid X))
  map {X Y} f := ConcreteCategory.ofHom (C := CompactlyGenerated.{u, w})
    ⟨Quotient.map' f fun a b hab => by
      have key : ∀ (Z : Type w) [TopologicalSpace Z] (s : Set Z),
          IsClosed[compactlyGenerated.{u} Z] s ↔
            ∀ (S : CompHaus.{u}) (g : C(S, Z)), IsClosed (g ⁻¹' s) := fun Z _ s => by
        rw [compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff, Sigma.forall]
        rfl
      refine Setoid.sInf_iff.1 hab
        ⟨fun x y => weakHausdorffSetoid Y (f x) (f y), fun x => Setoid.refl' _ (f x),
          fun h => Setoid.symm' _ h, fun h₁ h₂ => Setoid.trans' _ h₁ h₂⟩ ?_
      refine (key _ _).2 fun S g => ?_
      have hY : IsClosed[compactlyGenerated.{u} (Y × Y)]
          {q : Y × Y | weakHausdorffSetoid Y q.1 q.2} := by
        have : {q : Y × Y | weakHausdorffSetoid Y q.1 q.2} = ⋂ r ∈ {r : Setoid Y |
            IsClosed[compactlyGenerated.{u} (Y × Y)] {p : Y × Y | r p.1 p.2}},
            {p : Y × Y | r p.1 p.2} := by
          ext q; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; exact Setoid.sInf_iff
        rw [this]
        exact @isClosed_biInter _ _ (compactlyGenerated.{u} (Y × Y)) _ _ fun r hr => hr
      exact (key _ _).1 hY S
        ⟨Prod.map f f ∘ g, (f.hom.hom.continuous.prodMap f.hom.hom.continuous).comp g.continuous⟩,
      Continuous.quotient_map' f.hom.hom.continuous _⟩
  map_id X := by
    ext x
    induction x using Quotient.inductionOn'
    rfl
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn'
    rfl

/-- The unit `η : 𝟭 ⟶ w` of weak Hausdorffification: the quotient map `X → wX = X / E_min`,
`x ↦ [x]`. It is natural in continuous maps of k-spaces; the usual reflection of `X` into
`CGTop` is this map.
Original citation: Riehl, Categorical Homotopy Theory, §6.1.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Proposition A.10.
See more: Schwede, Global homotopy theory, App. A, unnumbered (p. 699, prose following Prop. A.10).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 64, unnumbered.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 422, prose).
Catalogue: ht-con-weak-hausdorffification. -/
def toWeakHausdorffification : 𝟭 CompactlyGenerated.{u, w} ⟶ weakHausdorffification.{u, w} where
  app X := ConcreteCategory.ofHom (C := CompactlyGenerated.{u, w})
    ⟨Quotient.mk (weakHausdorffSetoid X), continuous_quotient_mk'⟩
  naturality X Y f := by
    ext x
    rfl

/-- The underlying set of `wX` is the quotient of `X` by `E_min`.
Original citation: Riehl, Categorical Homotopy Theory, §6.1.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Proposition A.10 and following prose.
See more: Schwede, Global homotopy theory, App. A, unnumbered (p. 699, prose following Prop. A.10).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 64, unnumbered.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 422, prose).
Catalogue: ht-con-weak-hausdorffification. -/
@[simp]
lemma weakHausdorffification_obj_coe (X : CompactlyGenerated.{u, w}) :
    (weakHausdorffification.{u, w}.obj X : Type w) = Quotient (weakHausdorffSetoid X) :=
  rfl

/-- The map `w(f)` sends the class of `x` to the class of `f x`.
Original citation: Riehl, Categorical Homotopy Theory, §6.1.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Proposition A.10 and following prose.
See more: Schwede, Global homotopy theory, App. A, unnumbered (p. 699, prose following Prop. A.10).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 64, unnumbered.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 422, prose).
Catalogue: ht-con-weak-hausdorffification. -/
@[simp]
lemma weakHausdorffification_map_mk {X Y : CompactlyGenerated.{u, w}} (f : X ⟶ Y) (x : X) :
    weakHausdorffification.{u, w}.map f (Quotient.mk (weakHausdorffSetoid X) x) =
      Quotient.mk (weakHausdorffSetoid Y) (f x) :=
  rfl

/-- The unit `X → wX` sends `x` to its class.
Original citation: Riehl, Categorical Homotopy Theory, §6.1.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Proposition A.10 and following prose.
See more: Schwede, Global homotopy theory, App. A, unnumbered (p. 699, prose following Prop. A.10).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 64, unnumbered.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 422, prose).
Catalogue: ht-con-weak-hausdorffification. -/
@[simp]
lemma toWeakHausdorffification_app_apply (X : CompactlyGenerated.{u, w}) (x : X) :
    toWeakHausdorffification.{u, w}.app X x = Quotient.mk (weakHausdorffSetoid X) x :=
  rfl

end CompactlyGenerated
