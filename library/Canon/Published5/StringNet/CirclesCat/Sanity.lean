import Canon.Lemmas.LinearAlgebra.MultilinearQuotient
import Canon.Lemmas.Published5.StringNet.CirclesHom
import Canon.Published5.StringNet.CircleCat.Sanity

/-!
# Tests for the category of boundary values on several circles

* The morphisms are the string nets on the disjoint union of the annuli: they are the formal
  combinations of families of graphs, one on each annulus, modulo the local relations of the discs
  in one of the annuli (`ker_linearCombination`, `surjective_linearCombination`). Graphs are
  composed by stacking (`homMk_comp_homMk`, `id_eq_homMk`).
* For one circle the category is that of the boundary values on the circle
  (`exists_equivalence_circleCat`).
* The morphisms on the disjoint union of two families of circles are the tensor products of
  morphisms on the two families (`exists_equiv_tensorProduct`).
* For colours in the vector spaces graded by a finite group, the endomorphisms of the empty boundary
  value have the dimension `n ^ m` for `m` circles and a group of order `n` (`finrank_end_vecG`).
-/

namespace Published5.StringNet.CirclesCatSanity

universe w v u

open CategoryTheory MonoidalCategory TensorCat Function PiTensorProduct
open BordismPresentation.StringNet FurtherTheorems.AnnularNets
open scoped TensorProduct

section Graphs

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A B : Type}

/-- The composite of the classes of two graphs is the class of their stack. -/
theorem homMk_comp_homMk {U V W : A → CircleValue C} (F : ∀ a, AnnulusGraph (U a) (V a))
    (G : ∀ a, AnnulusGraph (V a) (W a)) :
    CirclesCat.homMk k F ≫ CirclesCat.homMk k G =
      CirclesCat.homMk k fun a => stackGraph (F a) (G a) :=
  StringNet.homMk_comp_homMk k F G

/-- The identity is the class of straight strands. -/
theorem id_eq_homMk (V : A → CircleValue C) :
    𝟙 (CirclesCat.obj k V) = CirclesCat.homMk k fun a => identityGraph (V a) :=
  rfl

variable (V W : A → CircleValue C)

/-- Every morphism is the class of a formal combination of families of graphs. -/
theorem surjective_linearCombination :
    Surjective (Finsupp.linearCombination k (CirclesCat.homMk k (V := V) (W := W))) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, span_homMk]

open scoped Classical in
/-- A formal combination of families of graphs is zero as a morphism if and only if it is a
consequence of the local relations of the discs in one of the annuli. -/
theorem ker_linearCombination [Finite A] :
    LinearMap.ker (Finsupp.linearCombination k (CirclesCat.homMk k (V := V) (W := W))) =
      Submodule.span k {d | ∃ (a : A) (F : ∀ a, AnnulusGraph (V a) (W a))
        (e : AnnulusGraph (V a) (W a) →₀ k), e ∈ nullWithLegs k _ _ (annulusValue (V a) (W a)) ∧
          d = e.mapDomain (update F a)} := by
  refine le_antisymm (fun d hd => ?_) (Submodule.span_le.2 ?_)
  · let N := Submodule.span k {d | ∃ (a : A) (F : ∀ a, AnnulusGraph (V a) (W a))
      (e : AnnulusGraph (V a) (W a) →₀ k), e ∈ nullWithLegs k _ _ (annulusValue (V a) (W a)) ∧
        d = e.mapDomain (update F a)}
    obtain ⟨g, hg⟩ := MultilinearMap.exists_of_relations
      (fun a => nullWithLegs k _ _ (annulusValue (V a) (W a))) (fun F => N.mkQ (Finsupp.single F 1))
      fun {h} F a e he => by
        obtain rfl : h = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
        have key : Finsupp.linearCombination k (fun x => N.mkQ (Finsupp.single (update F a x) 1)) =
            N.mkQ ∘ₗ Finsupp.lmapDomain k k (update F a) :=
          Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp)
        rw [key]
        exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨a, F, e, he, rfl⟩)
    have key : PiTensorProduct.lift g ∘ₗ Finsupp.linearCombination k (CirclesCat.homMk k) =
        N.mkQ := Finsupp.lhom_ext' fun F => LinearMap.ext_ring <|
      (congrArg (PiTensorProduct.lift g)
        ((Finsupp.linearCombination_single k 1 F).trans (one_smul k _))).trans
          ((lift.tprod _).trans (hg F))
    exact (Submodule.Quotient.mk_eq_zero N).1
      ((LinearMap.congr_fun key d).symm.trans ((congrArg _ hd).trans (map_zero _)))
  · rintro _ ⟨a, F, e, he, rfl⟩
    let φ := (PiTensorProduct.tprod k).toLinearMap (fun b => SpaceWithLegs.mk k (F b)) a
    have key : Finsupp.linearCombination k (CirclesCat.homMk k ∘ update F a) =
        φ ∘ₗ (nullWithLegs k _ _ (annulusValue (V a) (W a))).mkQ :=
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
        (Finsupp.linearCombination_single k 1 x).trans <| (one_smul k _).trans <|
          congrArg (PiTensorProduct.tprod k) (funext fun b => by
            rcases eq_or_ne b a with rfl | hb
            · simp only [update_self]
              rfl
            · simp only [update_of_ne hb]
              rfl)
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_mapDomain, key]
    exact (congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 he)).trans (map_zero φ)

omit V W in
/-- On the disjoint union of two families of circles the morphisms are the tensor products of
morphisms on the two families. -/
theorem exists_equiv_tensorProduct (V W : A ⊕ B → CircleValue C) :
    ∃ e : (CirclesCat.obj k (fun a => V (.inl a)) ⟶ CirclesCat.obj k fun a => W (.inl a)) ⊗[k]
        (CirclesCat.obj k (fun b => V (.inr b)) ⟶ CirclesCat.obj k fun b => W (.inr b)) ≃ₗ[k]
          (CirclesCat.obj k V ⟶ CirclesCat.obj k W),
      ∀ F : ∀ i, AnnulusGraph (V i) (W i),
        e (CirclesCat.homMk k (fun a => F (.inl a)) ⊗ₜ CirclesCat.homMk k fun b => F (.inr b)) =
          CirclesCat.homMk k F :=
  ⟨tmulEquivDep k fun i => CircleCat.obj k (V i) ⟶ CircleCat.obj k (W i), fun F =>
    (tmulEquivDep_apply ..).trans (congrArg _ (funext fun i => by cases i <;> rfl))⟩

end Graphs

/-- For colours in the vector spaces graded by a finite group the endomorphisms of the empty
boundary value are strands around the annuli, one element of the group for each circle. -/
theorem finrank_end_vecG (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G]
    [Fintype G] {A : Type} [Fintype A]
    {V : A → CircleValue (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))}
    (hV : ∀ a, (V a).points = []) :
    Module.finrank k (CirclesCat.obj k V ⟶ CirclesCat.obj k V) =
      Fintype.card G ^ Fintype.card A := by
  classical
  have h a : Module.finrank k (CircleCat.obj k (V a) ⟶ CircleCat.obj k (V a)) = Fintype.card G := by
    refine (CircleCatSanity.finrank_hom_vecG k (L := []) (M := []) ?_ ?_).trans ?_ <;> simp [hV]
  have : ∀ a, Module.Finite k (CircleCat.obj k (V a) ⟶ CircleCat.obj k (V a)) := fun a =>
    Module.finite_of_finrank_pos ((h a).symm ▸ Fintype.card_pos)
  rw [finrank_circlesHom k, Finset.prod_congr rfl fun a _ => h a, Finset.prod_const,
    Finset.card_univ]

section OneCircle

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

/-- Boundary values on the circle as boundary values on one circle. -/
noncomputable def oneCircle : CircleCat k C ⥤ CirclesCat k C Unit where
  obj V := CirclesCat.obj k fun _ => V
  map f := tprod k fun _ => f
  map_comp _ _ := (map₂_tprod_tprod ..).symm

/-- For one circle the category is that of the boundary values on the circle. -/
theorem isEquivalence_oneCircle : (oneCircle k C).IsEquivalence :=
  have h (V W : CircleCat k C) : Bijective ((oneCircle k C).map (X := V) (Y := W)) :=
    (congrArg Bijective (funext (subsingletonEquiv_symm_apply' (R := k) (M := V ⟶ W) ()))).mp
      (subsingletonEquiv (R := k) (s := fun _ : Unit => V ⟶ W) ()).symm.bijective
  { faithful := ⟨fun {V W} _ _ e => (h V W).1 e⟩
    full := ⟨fun {V W} f => (h V W).2 f⟩
    essSurj := ⟨fun V => ⟨V (), ⟨Iso.refl _⟩⟩⟩ }

/-- It carries the class of a graph to the class of this graph. -/
theorem oneCircle_map {V W : CircleValue C} (G : AnnulusGraph V W) :
    (oneCircle k C).map (CircleCat.homMk k G) = CirclesCat.homMk k fun _ => G :=
  rfl

end OneCircle

end Published5.StringNet.CirclesCatSanity
