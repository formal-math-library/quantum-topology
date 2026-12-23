/-
Tests for Weiss cosheaves and codescent for Weiss covers.
-/
import Canon.FactorizationHomology.LocallyConstant
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Published2.WeissCodescent
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for Weiss cosheaves

For a functor to a partially ordered set the colimits are least upper bounds.  The finite sets of
points of an open set form a Weiss cosheaf, which is not determined by ordinary covers; being the
whole space is no Weiss cosheaf.  The values of a factorization algebra form a Weiss cosheaf.
-/

namespace Published2.WeissCodescent.Sanity

universe u

open CategoryTheory Set TopologicalSpace InfinityCat Published2.WeissBasis

section Order

variable {X : Type*} [TopologicalSpace X] {P D : Type u} [PartialOrder P] [Preorder D]
  {j : P ↪o Opens X} {𝔅 : Set P}

/-- A functor to a preordered set has Weiss codescent along `𝔅` exactly when its value at `U` is
the least upper bound of its values at the members of `𝔅` that lie inside the members of any Weiss
cover of `U`. -/
theorem hasWeissCodescent_nerveMap_iff (G : P ⥤ D) : HasWeissCodescent j 𝔅 (nerveMap G) ↔
    ∀ (U : P) (𝒱 : Set (Set X)), IsWeissCover 𝒱 (j U) →
      IsLUB (G.obj '' {B ∈ 𝔅 | ∃ V ∈ 𝒱, (j B : Set X) ⊆ V}) (G.obj U) := by
  refine forall₂_congr fun U 𝒱 => forall_congr' fun h => ?_
  rw [nerveCocone_comp_nerveMap]
  refine (isColimitCocone_nerveCocone_iff _).trans ?_
  have e : range (Monotone.functor (Subtype.mono_coe fun B : P =>
      B ∈ 𝔅 ∧ ∃ V ∈ 𝒱, (j B : Set X) ⊆ V) ⋙ G).obj =
      G.obj '' {B ∈ 𝔅 | ∃ V ∈ 𝒱, (j B : Set X) ⊆ V} := by
    ext d
    constructor
    · rintro ⟨B, rfl⟩
      exact ⟨B, B.2, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨⟨B, hB⟩, rfl⟩
  rw [← e]
  exact ⟨fun ⟨hc⟩ => Preorder.isLUB_of_isColimit _ hc, fun hc => ⟨Preorder.isColimitOfIsLUB _ _ hc⟩⟩

/-- A functor on all open sets, with values in a preordered set, is a Weiss cosheaf exactly when its
value at `U` is the least upper bound of its values at the open subsets of the members of any Weiss
cover of `U`. -/
theorem isWeissCosheaf_nerveMap_iff {X : Type u} [TopologicalSpace X] (G : Opens X ⥤ D) :
    IsWeissCosheaf (nerveMap G) ↔ ∀ (U : Opens X) (𝒱 : Set (Set X)), IsWeissCover 𝒱 U →
      IsLUB (G.obj '' {W | ∃ V ∈ 𝒱, (W : Set X) ⊆ V}) (G.obj U) :=
  (hasWeissCodescent_nerveMap_iff G).trans <| forall₃_congr fun U 𝒱 _ => by
    simp only [mem_univ, true_and]
    rfl

end Order

section FiniteSets

variable {X : Type u} [TopologicalSpace X]

/-- The finite sets of points of the open subsets of any space form a Weiss cosheaf, with values in
the partially ordered set of all families of subsets. -/
theorem isWeissCosheaf_finiteSets : IsWeissCosheaf (nerveMap (Monotone.functor
    (f := fun U : Opens X => {S : Set X | S.Finite ∧ S ⊆ U})
    fun _ _ h _ hS => ⟨hS.1, hS.2.trans h⟩)) := by
  refine (isWeissCosheaf_nerveMap_iff _).2 fun U 𝒱 h => ⟨?_, fun T hT S hS => ?_⟩
  · rintro _ ⟨W, ⟨V, hV, hWV⟩, rfl⟩ S hS
    exact ⟨hS.1, hS.2.trans (hWV.trans (h.1 V hV).2)⟩
  · obtain ⟨V, hV, hSV⟩ := h.2 S hS.1 hS.2
    exact hT ⟨⟨V, (h.1 V hV).1⟩, ⟨V, hV, subset_rfl⟩, rfl⟩ ⟨hS.1, hSV⟩

/-- The same functor has codescent along every family of open sets that is a basis for the Weiss
topology, such as the finite unions of intervals of the line. -/
theorem hasWeissCodescent_finiteSets {𝔅 : Set (Opens X)}
    (h𝔅 : IsWeissBasis ((fun B : Opens X => (B : Set X)) '' 𝔅)) :
    HasWeissCodescent (OrderIso.refl (Opens X)).toOrderEmbedding 𝔅 (nerveMap (Monotone.functor
      (f := fun U : Opens X => {S : Set X | S.Finite ∧ S ⊆ U})
      fun _ _ h _ hS => ⟨hS.1, hS.2.trans h⟩)) := by
  refine (hasWeissCodescent_nerveMap_iff _).2 fun U 𝒱 h => ⟨?_, fun T hT S hS => ?_⟩
  · rintro _ ⟨W, ⟨-, V, hV, hWV⟩, rfl⟩ S hS
    exact ⟨hS.1, hS.2.trans (Subset.trans hWV (h.1 V hV).2)⟩
  · obtain ⟨V, hV, hSV⟩ := h.2 S hS.1 hS.2
    obtain ⟨_, ⟨⟨B, hB, rfl⟩, hBV⟩, hSB⟩ := (h𝔅 V (h.1 V hV).1).2 S hS.1 hSV
    exact hT ⟨B, ⟨hB, V, hV, hBV⟩, rfl⟩ ⟨hS.1, hSB⟩

/-- A Weiss cosheaf need not be determined by ordinary covers: two half-lines cover the line, but no
open subset of one of them contains both `-1` and `1`. -/
theorem not_isLUB_finiteSets : ¬ IsLUB ((fun U : Opens ℝ => {S : Set ℝ | S.Finite ∧ S ⊆ U}) ''
    {W | ∃ V ∈ ({Iio 1, Ioi (-1)} : Set (Set ℝ)), (W : Set ℝ) ⊆ V}) {S : Set ℝ | S.Finite} := by
  intro h
  have h1 : {S : Set ℝ | S.Finite} ⊆ {S | S ⊆ Iio 1 ∨ S ⊆ Ioi (-1)} := h.2 (by
    rintro _ ⟨W, ⟨V, rfl | rfl, hWV⟩, rfl⟩ S hS
    · exact Or.inl (hS.2.trans hWV)
    · exact Or.inr (hS.2.trans hWV))
  rcases h1 (show ({-1, 1} : Set ℝ).Finite by simp) with h2 | h2
  · exact lt_irrefl (1 : ℝ) (h2 (by simp))
  · exact lt_irrefl (-1 : ℝ) (h2 (by simp))

end FiniteSets

/-- A failure. On an infinite space whose points are closed, such as the line, being the whole space
is no Weiss cosheaf of truth values: the proper open subsets are a Weiss cover. -/
theorem not_isWeissCosheaf_eq_top {X : Type u} [TopologicalSpace X] [T1Space X] [Infinite X] :
    ¬ IsWeissCosheaf (nerveMap (Monotone.functor
      (f := fun U : Opens X => {_x : PUnit.{u + 1} | U = ⊤})
      fun _ _ h _ hx => top_le_iff.1 (hx.ge.trans h))) := by
  intro h
  have h1 := (isWeissCosheaf_nerveMap_iff _).1 h ⊤ {V | IsOpen V ∧ V ≠ univ}
    ⟨fun V hV => ⟨hV.1, subset_univ V⟩, fun S hS _ => ?_⟩
  · have h2 : {_x : PUnit.{u + 1} | (⊤ : Opens X) = ⊤} ⊆ (∅ : Set PUnit.{u + 1}) := h1.2 (by
      rintro _ ⟨W, ⟨V, hV, hWV⟩, rfl⟩ _ (rfl : W = ⊤)
      exact hV.2 (univ_subset_iff.1 hWV))
    exact h2 (show PUnit.unit ∈ {_x : PUnit.{u + 1} | (⊤ : Opens X) = ⊤} from rfl)
  · obtain ⟨x, hx⟩ := hS.exists_notMem
    exact ⟨{x}ᶜ, ⟨isOpen_compl_singleton, fun h => by simpa using h.ge (mem_univ x)⟩,
      subset_compl_singleton_iff.2 hx⟩

section FactorizationAlgebras

open FactorizationHomology MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-- The map between the nerves of two categories given by a functor, where the morphisms may lie in
different universes. -/
def mapNerve {J K : Type u} [Category.{u} J] [Category.{0} K] (Φ : J ⥤ K) : nerve J ⟶ nerve K where
  app _ := ↾fun x => x ⋙ Φ
  naturality _ _ _ := rfl

/-- The map between nerves given by an isomorphism of categories is an isomorphism. -/
theorem isIso_mapNerve {J K : Type u} [Category.{u} J] [Category.{0} K] (Φ : J ⥤ K) (Ψ : K ⥤ J)
    (h : Φ ⋙ Ψ = 𝟭 J) (h' : Ψ ⋙ Φ = 𝟭 K) : IsIso (mapNerve Φ) :=
  ⟨{ app := fun _ => ↾fun x => x ⋙ Ψ
     naturality := fun _ _ _ => rfl },
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => congrArg (x ⋙ ·) h,
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => congrArg (x ⋙ ·) h'⟩

/-- An isomorphism of simplicial sets is cofinal. -/
theorem isCofinal_of_isIso {S T : SSet.{u}} (p : S ⟶ T) [IsIso p] : InfinityCat.IsCofinal p :=
  isCofinal_of_retraction p (inv p) (IsIso.hom_inv_id p) (fst _ _) (by simp) (by simp) (by simp)

/-- The values of a factorization algebra at the open sets form a Weiss cosheaf `F`: this is the
gluing axiom in the library's definition of factorization algebras. -/
theorem isWeissCosheaf_of_isFactorizationAlgebra {X : Type u} [TopologicalSpace X]
    {C : SymmetricMonoidalInfinityCategory.{u}}
    {A : nerve (OpenFam X) ⟶ C.total} (hA : IsFactorizationAlgebra C A)
    {F : nerve (Opens X) ⟶ (underlying C.proj : SSet.{u})}
    (hF : F ≫ (underlying C.proj).ι = mapNerve OpenFam.single ≫ A) :
    IsWeissCosheaf F := by
  intro U 𝒱 h𝒱
  let S : Set (Opens X) := (fun W : Opens X => (W : Set X)) ⁻¹' 𝒱
  have hS : ∀ W ∈ S, W ≤ U := fun W hW => (h𝒱.1 _ hW).2
  obtain ⟨h, c, hh, hc, hcol⟩ := hA.2.2 U S hS fun t ht => by
    obtain ⟨V, hV, htV⟩ := h𝒱.2 t t.finite_toSet ht
    exact ⟨⟨V, (h𝒱.1 V hV).1⟩, hV, htV⟩
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre _ _
  let J := Subtype fun B : Opens X => B ∈ univ ∧ ∃ V ∈ 𝒱, (B : Set X) ⊆ V
  let Φ : J ⥤ OpenFam.Sieve S :=
    { obj := fun B => ⟨B.1, by
        obtain ⟨V, hV, hBV⟩ := B.2.2
        exact ⟨⟨V, (h𝒱.1 V hV).1⟩, hV, hBV⟩⟩
      map := fun f => ⟨leOfHom f⟩ }
  let Ψ : OpenFam.Sieve S ⥤ J :=
    { obj := fun W => ⟨W.open', mem_univ _, by
        obtain ⟨V, hV, hWV⟩ := W.exists_le
        exact ⟨V, hV, hWV⟩⟩
      map := fun f => homOfLE f.down }
  have : IsIso (mapNerve Φ) := isIso_mapNerve Φ Ψ rfl rfl
  let c₀ := Preorder.coconeOfUpperBound (Monotone.functor (Subtype.mono_coe fun B : Opens X =>
    B ∈ univ ∧ ∃ V ∈ 𝒱, (B : Set X) ⊆ V)) (x := U) (by
      rintro _ ⟨⟨B, -, V, hV, hBV⟩, rfl⟩
      exact Subset.trans hBV (h𝒱.1 V hV).2)
  have e : (𝟭 (Fin 2)).prod Φ ⋙ transformationFunctor (OpenFam.toTop hS) =
      transformationFunctor c₀.ι ⋙ OpenFam.single := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, B⟩
      fin_cases i <;> rfl
    · rintro ⟨i, B⟩ ⟨i', B'⟩ ⟨f, g⟩
      fin_cases i <;> fin_cases i'
      · exact heq_of_eq (Subtype.ext rfl)
      · exact heq_of_eq (Subtype.ext rfl)
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
      · exact heq_of_eq (Subtype.ext rfl)
  have e' : mapNerve Φ ▷ Δ[1] ≫ nerveHomotopy (OpenFam.toTop hS) =
      nerveCocone c₀ ≫ mapNerve OpenFam.single :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => congrArg
      ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙ ·) e
  have key : mapNerve Φ ▷ Δ[1] ≫ h = nerveCocone c₀ ≫ F := by
    rw [← cancel_mono (underlying C.proj).ι, Category.assoc, hh, Category.assoc, hF,
      ← Category.assoc, e', Category.assoc]
  have hU : c = F.app (op ⦋0⦌) (nerveEquiv.symm U) := Subtype.ext (hc.trans
    (ConcreteCategory.congr_hom (congr_app hF (op ⦋0⦌)) (nerveEquiv.symm U)).symm)
  obtain ⟨h₁, -⟩ := id hcol
  rw [← hU]
  exact key ▸ (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
    (isCofinal_of_isIso (mapNerve Φ)) h₁).2 hcol

end FactorizationAlgebras

end Published2.WeissCodescent.Sanity
