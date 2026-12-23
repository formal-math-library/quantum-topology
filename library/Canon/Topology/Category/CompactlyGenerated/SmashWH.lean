import Canon.Topology.Category.CompactlyGenerated.Diagonal
import Canon.Topology.Category.CompactlyGenerated.SmashMonoidal

/-!
# The smash product of weak Hausdorff based k-spaces

A quotient of a k-space by a relation closed in the k-product is weak Hausdorff, so the smash
product of weak Hausdorff based k-spaces is weak Hausdorff and the full subcategory
`KTopStar.TObj` is symmetric monoidal.
-/

universe u

namespace KTop

open CategoryTheory Topology

/-- The Sierpiński k-space: `k` of the two-point space `Prop`, whose open point is `True`. -/
abbrev Sier : KTop.{u} := kify (ULift.{u} Prop)

/-- The indicator of the complement of `S`, into the Sierpiński k-space. -/
def outside {A : KTop.{u}} (S : Set A) : A → Sier.{u} := fun a ↦ toK (ULift.up (a ∉ S))

/-- A set of a k-space is closed once the indicator of its complement is continuous. -/
theorem isClosed_of_continuous_outside {A : KTop.{u}} {S : Set A}
    (h : Continuous (outside S)) : IsClosed S := by
  have ho : IsOpen {q : ULift.{u} Prop | q.down} := continuous_Prop.mp continuous_uliftDown
  have hf : Continuous fun a ↦ fromK (T := ULift.{u} Prop) (outside S a) :=
    (WithGeneratedByTopology.continuous_equiv (X := KTest.{u}) (Y := ULift.{u} Prop)).comp h
  have hc : IsOpen Sᶜ := ho.preimage hf
  exact isOpen_compl_iff.mp hc

/-- The indicator of the complement of a closed set is continuous. -/
theorem continuous_outside {A : KTop.{u}} {S : Set A} (h : IsClosed S) :
    Continuous (outside S) :=
  continuous_toK_comp (T := ULift.{u} Prop) _
    (continuous_uliftUp.comp (continuous_Prop.mpr h.isOpen_compl))

/-- A set of `k(X/r × X/r)` is closed once its preimage in `k(X × X)`
is closed. -/
theorem isClosed_of_quot {X : KTop.{u}} (r : X → X → Prop)
    (S : Set (Pr (GeneratedByTopCat.of (Quot r)) (GeneratedByTopCat.of (Quot r))))
    (h : IsClosed {x : Pr X X | ofP (A := GeneratedByTopCat.of (Quot r))
      (B := GeneratedByTopCat.of (Quot r)) (Quot.mk r (fromP x).1) (Quot.mk r (fromP x).2) ∈ S}) :
    IsClosed S := by
  refine isClosed_of_continuous_outside (KTopStar.tensorQuotLeft X _ Sier r _ ?_)
  refine KTopStar.tensorQuot X X Sier r
    (fun x ↦ outside S (ofP (Quot.mk r (fromP x).1) (fromP x).2)) ?_
  exact continuous_outside h

/-- A quotient `X/r` of a k-space is weak Hausdorff once the relation `[x] = [y]` is closed in
`k(X × X)`. -/
theorem wh_quot {X : KTop.{u}} (r : X → X → Prop)
    (h : IsClosed {x : Pr X X | Quot.mk r (fromP x).1 = Quot.mk r (fromP x).2}) :
    WeakHausdorffSpace.{u} (GeneratedByTopCat.of (Quot r) : KTop.{u}) :=
  wh_of_isClosed_diag _ (isClosed_of_quot r _ h)

end KTop

namespace KTopStar

open CategoryTheory MonoidalCategory KTop Topology

attribute [local instance] instMonoidal instBraided instSymmetric

/-- For weak Hausdorff `A`, `B` the wedge `A × {b₀} ∪ {a₀} × B` is closed in
`k(A × B)`. -/
theorem isClosed_wedge (A B : Obj.{u}) (hA : IsWH A) (hB : IsWH B) :
    IsClosed {z : Pr A.right B.right | InW A B z} := by
  have : WeakHausdorffSpace.{u} A.right := hA
  have : WeakHausdorffSpace.{u} B.right := hB
  exact ((isClosed_singleton_of_wh (base A)).preimage
      (continuous_fst.comp WithGeneratedByTopology.continuous_equiv)).union
    ((isClosed_singleton_of_wh (base B)).preimage
      (continuous_snd.comp WithGeneratedByTopology.continuous_equiv))

/-- The relation `[z] = [w]` of `A ∧ B` is closed in `k(k(A × B) × k(A × B))` for weak
Hausdorff `A`, `B`: it is the diagonal together with wedge × wedge. -/
theorem isClosed_smashRel (A B : Obj.{u}) (hA : IsWH A) (hB : IsWH B) :
    IsClosed {x : Pr (Pr A.right B.right) (Pr A.right B.right) |
      Quot.mk (wedgeRel A B) (fromP x).1 = Quot.mk (wedgeRel A B) (fromP x).2} := by
  have : WeakHausdorffSpace.{u} A.right := hA
  have : WeakHausdorffSpace.{u} B.right := hB
  have c₁ : Continuous fun x : Pr (Pr A.right B.right) (Pr A.right B.right) ↦ (fromP x).1 :=
    continuous_fst.comp WithGeneratedByTopology.continuous_equiv
  have c₂ : Continuous fun x : Pr (Pr A.right B.right) (Pr A.right B.right) ↦ (fromP x).2 :=
    continuous_snd.comp WithGeneratedByTopology.continuous_equiv
  have cA : Continuous fun z : Pr A.right B.right ↦ (fromP z).1 :=
    continuous_fst.comp WithGeneratedByTopology.continuous_equiv
  have cB : Continuous fun z : Pr A.right B.right ↦ (fromP z).2 :=
    continuous_snd.comp WithGeneratedByTopology.continuous_equiv
  have e : {x : Pr (Pr A.right B.right) (Pr A.right B.right) |
      Quot.mk (wedgeRel A B) (fromP x).1 = Quot.mk (wedgeRel A B) (fromP x).2} =
      ({x | (fromP (fromP x).1).1 = (fromP (fromP x).2).1} ∩
        {x | (fromP (fromP x).1).2 = (fromP (fromP x).2).2}) ∪
      {x | InW A B (fromP x).1 ∧ InW A B (fromP x).2} := by
    ext x
    exact smashMkEqIff A B _ _ _ _
  rw [e]
  refine (IsClosed.inter ?_ ?_).union ?_
  · exact (isClosed_diag_of_wh A.right).preimage
      (continuous_toK_comp (T := A.right × A.right) _ ((cA.comp c₁).prodMk (cA.comp c₂)))
  · exact (isClosed_diag_of_wh B.right).preimage
      (continuous_toK_comp (T := B.right × B.right) _ ((cB.comp c₁).prodMk (cB.comp c₂)))
  · exact ((isClosed_wedge A B hA hB).preimage c₁).inter ((isClosed_wedge A B hA hB).preimage c₂)

/-- The smash product of two weak Hausdorff based k-spaces is weak Hausdorff. -/
theorem smashWH (A B : Obj.{u}) (hA : IsWH A) (hB : IsWH B) : IsWH (smash A B) :=
  wh_quot (wedgeRel A B) (isClosed_smashRel A B hA hB)

/-- The weak Hausdorff based k-spaces contain `S⁰` and are closed under the smash product. -/
instance instIsMonoidalIsWH : IsWH.{u}.IsMonoidal :=
  { toContainsUnit := ⟨isWH_S0⟩
    toTensorLE := ⟨fun A B hA hB ↦ smashWH A B hA hB⟩ }

/-- Based weak Hausdorff k-spaces are monoidal under the smash product. -/
@[instance_reducible] def instMonoidalT : MonoidalCategory TObj.{u} :=
  ObjectProperty.fullMonoidalSubcategory IsWH

/-- Based weak Hausdorff k-spaces are symmetric monoidal under the smash product. -/
@[instance_reducible] def instSymmetricT : @SymmetricCategory TObj.{u} _ instMonoidalT :=
  ObjectProperty.fullSymmetricSubcategory IsWH

end KTopStar
