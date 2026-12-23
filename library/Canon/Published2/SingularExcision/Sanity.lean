import Canon.Models.SingularExcision
import Canon.Published2.SingularExcision
import Canon.Published2.SingularExcision.Chains.Sanity

/-!
# Tests for the chain maps in the proof of excision

* The chain map of a map of pairs is given on classes of chains, respects identities and composites,
  and induces the map of relative homology; for an excision it is a quasi-isomorphism.
* The simplices lying in `A` or in `B` generate the sum of the chains of `A` and of `B`.
* The map of quotient complexes is given on classes of chains, and it is an isomorphism.
-/

namespace Published2.SingularExcision.Tests

open CategoryTheory Limits AlgebraicTopology _root_.SingularExcision

universe v u w

section Pairs

variable (R : Type u) [CommRing R]

/-- The chain map of a map of pairs sends the class of a chain to the class of its image. -/
theorem π_comp_relativeChainMap {P Q : TopPair.{u}} (f : P ⟶ Q) :
    cokernel.π ((TopCat.singularChainComplex R).map P.map) ≫ relativeChainMap R f =
      (TopCat.singularChainComplex R).map (TopPair.Hom.fst f) ≫
        cokernel.π ((TopCat.singularChainComplex R).map Q.map) :=
  cokernel.π_desc _ _ _

/-- The chain map of the identity is the identity. -/
theorem relativeChainMap_id (P : TopPair.{u}) : relativeChainMap R (𝟙 P) = 𝟙 _ :=
  (cancel_epi (cokernel.π ((TopCat.singularChainComplex R).map P.map))).1
    ((π_comp_relativeChainMap R (𝟙 P)).trans
      ((congrArg (· ≫ cokernel.π ((TopCat.singularChainComplex R).map P.map))
        ((TopCat.singularChainComplex R).map_id P.fst)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)))

/-- The chain map of a composite is the composite of the chain maps. -/
theorem relativeChainMap_comp {P Q T : TopPair.{u}} (f : P ⟶ Q) (g : Q ⟶ T) :
    relativeChainMap R (f ≫ g) = relativeChainMap R f ≫ relativeChainMap R g := by
  refine (cancel_epi (cokernel.π ((TopCat.singularChainComplex R).map P.map))).1 ?_
  rw [π_comp_relativeChainMap, ← Category.assoc, π_comp_relativeChainMap, Category.assoc,
    π_comp_relativeChainMap, ← Category.assoc, ← Functor.map_comp]
  rfl

/-- The map of relative homology of a map of pairs comes from its chain map. -/
theorem homologyMap_relativeChainMap {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeChainMap R f) n = TopPair.singularHomologyMap R f n :=
  rfl

/-- Excision: if the interiors of `A` and `B` cover `X`, the chain map of the inclusion
`(B, A ∩ B) → (X, A)` is a quasi-isomorphism. -/
theorem quasiIso_relativeChainMap (X : TopCat.{u}) (A B : Set X)
    (h : interior A ∪ interior B = Set.univ) :
    QuasiIso (relativeChainMap R (pairIncl X A B)) :=
  quasiIso_relMap_pairIncl R X A B h

end Pairs

section Subobjects

variable {C : Type w} [Category.{v} C] {P S T W Z : C} {f : P ⟶ S} {g : P ⟶ T} {k : S ⟶ W}
  {l : T ⟶ W} {p : P ⟶ Z} {s : S ⟶ Z} {t : T ⟶ Z} {i : W ⟶ Z} [Mono s] [Mono t] [Mono i]

/-- A subobject that is a pushout of two others is their sum. -/
theorem mk_eq_sup [HasImages C] [HasBinaryCoproducts C] (sq : IsPushout f g k l) (hs : k ≫ i = s)
    (ht : l ≫ i = t) :
    Subobject.mk i = Subobject.mk s ⊔ Subobject.mk t := by
  refine le_antisymm (Subobject.mk_le_of_comm (sq.desc (Subobject.ofMkLE s _ le_sup_left)
    (Subobject.ofMkLE t _ le_sup_right) ?_) (sq.hom_ext ?_ ?_))
    (sup_le (Subobject.mk_le_mk_of_comm k hs) (Subobject.mk_le_mk_of_comm l ht))
  · rw [← cancel_mono (Subobject.mk s ⊔ Subobject.mk t).arrow, Category.assoc, Category.assoc,
      Subobject.ofMkLE_arrow, Subobject.ofMkLE_arrow, ← hs, ← ht, sq.w_assoc]
  · rw [sq.inl_desc_assoc, Subobject.ofMkLE_arrow, hs]
  · rw [sq.inr_desc_assoc, Subobject.ofMkLE_arrow, ht]

/-- A pushout square of subobjects. -/
theorem isPushout_ofLE [Mono p] (sq : IsPushout f g k l) (hs : k ≫ i = s) (ht : l ≫ i = t)
    (hp : f ≫ s = p)
    {p' s' t' i' : Subobject Z} (ep : Subobject.mk p = p') (es : Subobject.mk s = s')
    (et : Subobject.mk t = t') (ei : Subobject.mk i = i') (h₁ : p' ≤ s') (h₂ : p' ≤ t')
    (h₃ : s' ≤ i') (h₄ : t' ≤ i') :
    IsPushout (p'.ofLE s' h₁) (p'.ofLE t' h₂) (s'.ofLE i' h₃) (t'.ofLE i' h₄) := by
  subst ep es et ei
  refine sq.of_iso (Subobject.underlyingIso p).symm (Subobject.underlyingIso s).symm
    (Subobject.underlyingIso t).symm (Subobject.underlyingIso i).symm ?_ ?_ ?_ ?_
  · rw [← cancel_mono (Subobject.mk s).arrow]
    simp [hp]
  · rw [← cancel_mono (Subobject.mk t).arrow]
    simp [← hp, ← hs, ← ht, sq.w_assoc]
  · rw [← cancel_mono (Subobject.mk i).arrow]
    simp [hs]
  · rw [← cancel_mono (Subobject.mk i).arrow]
    simp [ht]

end Subobjects

variable {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (M : C) {X : TopCat.{u}}
  (A B : Set X)

/-- The chains of `A ∩ B`, seen as a subspace of `B`, map onto the chains of `A ∩ B`. -/
theorem mk_inclusion_inter :
    Subobject.mk (inclusion M (TopCat.of B) (interIn X A B) ≫ inclusion M X B) =
      chains M (A ∩ B) := by
  let F := (singularChainComplexFunctor C).obj M
  let φ : TopCat.of (interIn X A B) ⟶ TopCat.of (A ∩ B : Set X) :=
    TopCat.ofHom ⟨fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, by fun_prop⟩
  let ψ : TopCat.of (A ∩ B : Set X) ⟶ TopCat.of (interIn X A B) :=
    TopCat.ofHom ⟨fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩, by fun_prop⟩
  have h := F.map_comp (subspaceι (interIn X A B)) (subspaceι B)
  rw [chains_eq_mk]
  exact le_antisymm
    (Subobject.mk_le_mk_of_comm (F.map φ) ((F.map_comp φ (subspaceι (A ∩ B))).symm.trans h))
    (Subobject.mk_le_mk_of_comm (F.map ψ)
      ((congrArg (F.map ψ ≫ ·) h.symm).trans (F.map_comp ψ _).symm))

/-- The chains of simplices lying in `A` or in `B` are the sums of chains of `A` and of `B`. -/
theorem mk_smallChainsι [Mono (smallChainsι M X A B)] :
    Subobject.mk (smallChainsι M X A B) = chains M A ⊔ chains M B := by
  have := mono_chainsIncl M X A
  have := mono_chainsIncl M X B
  exact (mk_eq_sup ((isUnionSquare_smallSSet X A B).isPushout_chainComplexMap M)
    (chainsInr_comp_smallChainsι M X A B) (chainsInl_comp_smallChainsι M X A B)).trans
      ((congrArg₂ (· ⊔ ·) (chains_eq_mk M X B) (chains_eq_mk M X A)).symm.trans (sup_comm _ _))

/-- The map of quotient complexes sends the class of a chain of `B` to the class of the same
chain. -/
theorem π_comp_quotientMap :
    cokernel.π _ ≫ quotientMap M A B =
      (chains M B).ofLE (chains M A ⊔ chains M B) le_sup_right ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

/-- The map of quotient complexes is an isomorphism: a chain of `B` that is a chain of `A` is a
chain of `A ∩ B`. -/
theorem isIso_quotientMap : IsIso (quotientMap M A B) := by
  have := mono_chainsIncl M X A
  have := mono_chainsIncl M X B
  have := mono_chainsIncl M (TopCat.of B) (interIn X A B)
  have : Mono (smallChainsι M X A B) := mono_chainComplexMap M _ fun _ ↦ Subtype.val_injective
  exact isIso_cokernel_map_of_isPushout (isPushout_ofLE
    ((isUnionSquare_smallSSet X A B).isPushout_chainComplexMap M)
    (chainsInr_comp_smallChainsι M X A B) (chainsInl_comp_smallChainsι M X A B) rfl
    (mk_inclusion_inter M A B) (chains_eq_mk M X B).symm (chains_eq_mk M X A).symm
    (mk_smallChainsι M A B) _ (chains_mono M Set.inter_subset_left) _ _)

end Published2.SingularExcision.Tests
