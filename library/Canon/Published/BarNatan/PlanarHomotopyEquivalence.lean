/-
Planar composition of chain maps and of homotopy equivalences between complexes of cobordisms.
-/
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# Planar composition of homotopy equivalences

A planar arc diagram composes complexes of cobordisms like a tensor product, and so it composes
chain maps between them. A homotopy equivalence in each of its holes, such as one in the hole of a
strip and the identity in the hole of a fixed tangle, composes to a homotopy equivalence of the
composed complexes.

## Main definitions

* `Published.BarNatan.composeMap D f`: the chain map `D(f₁, …, f_d)`.
* `Published.BarNatan.composeHomotopyEquiv D e`: the homotopy equivalence `D(e₁, …, e_d)`.
-/

open CategoryTheory BarNatan

namespace Published.BarNatan

variable {d k : ℕ} {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks k)
variable {K L M : ∀ i, Kom (Mat_ (Cob3l (ks i)))}

/-- The planar composition `D(f₁, …, f_d)` of chain maps `f i` between complexes of cobordisms for
the holes of a planar arc diagram `D`: a chain map between the composed complexes, whose entry
between two choices of smoothings for the holes is `D` applied to the entries of the `f i`.

See more: bar-natan-tangles-cobordisms p.24
Convention: a chain map in each hole; the source has the identity in all holes but one. -/
noncomputable def composeMap (f : ∀ i, K i ⟶ L i) : D.complexOp K ⟶ D.complexOp L :=
  complexOperationMap (D.toArcDiagram.isSlotAdditive_coblOp D.planar) f

/-- The planar composition of identities is the identity. -/
theorem composeMap_id (K : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    composeMap D (fun i => 𝟙 (K i)) = 𝟙 (D.complexOp K) :=
  complexOperationMap_id _ K

/-- The planar composition of composites is the composite. -/
theorem composeMap_comp (f : ∀ i, K i ⟶ L i) (g : ∀ i, L i ⟶ M i) :
    composeMap D (fun i => f i ≫ g i) = composeMap D f ≫ composeMap D g :=
  complexOperationMap_comp _ f g

/-- The planar compositions of chain maps that are inverse to each other up to homotopy, on one
side, are so too. -/
theorem homotopic_composeMap_comp (f : ∀ i, K i ⟶ L i) (g : ∀ i, L i ⟶ K i)
    (h : ∀ i, Homotopy ((f i).hom ≫ (g i).hom) (𝟙 (K i).obj)) :
    Nonempty (Homotopy ((composeMap D f).hom ≫ (composeMap D g).hom) (𝟙 (D.complexOp K).obj)) := by
  have h1 := complexOperationMap_homotopic (D.toArcDiagram.isSlotAdditive_coblOp D.planar)
    (fun i => f i ≫ g i) (fun i => 𝟙 (K i)) fun i => ⟨h i⟩
  rw [complexOperationMap_id, complexOperationMap_comp] at h1
  exact h1

/-- **Planar composition preserves homotopy equivalence.** For homotopy equivalences `e i` between
complexes of cobordisms for the holes of a planar arc diagram `D`, the homotopy equivalence
`D(e₁, …, e_d)` between the composed complexes: its two chain maps are the planar compositions of
those of the `e i`. With the identity in all holes but one it glues fixed complexes to the two
complexes of a homotopy equivalence.

See more: bar-natan-tangles-cobordisms p.24
Convention: the two homotopies are any that exist; the source asks for no more of a homotopy equivalence than that they exist. -/
noncomputable def composeHomotopyEquiv (e : ∀ i, HomotopyEquiv (K i).obj (L i).obj) :
    HomotopyEquiv (D.complexOp K).obj (D.complexOp L).obj where
  hom := (composeMap D fun i => ObjectProperty.homMk (e i).hom).hom
  inv := (composeMap D fun i => ObjectProperty.homMk (e i).inv).hom
  homotopyHomInvId := (homotopic_composeMap_comp D _ _ fun i => (e i).homotopyHomInvId).some
  homotopyInvHomId := (homotopic_composeMap_comp D _ _ fun i => (e i).homotopyInvHomId).some

end Published.BarNatan
