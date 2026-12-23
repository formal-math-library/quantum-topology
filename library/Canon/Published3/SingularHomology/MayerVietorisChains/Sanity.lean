import Canon.Published3.SingularHomology.MayerVietorisChains
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.MayerVietoris
import Canon.Lemmas.SingularHomology.PairTools
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Tests for the chain maps of the Mayer–Vietoris sequence

The small chains are the submodule of the singular chains spanned by the small simplices. They have
the homology of the space if the interiors of the collection cover it, and this fails for the line
and the collection of `(-∞, 0]` and `(0, ∞)`. The Mayer–Vietoris sequence of chain complexes of any
two subsets is short exact.
-/

namespace Published3.MayerVietorisChainsSanity

open CategoryTheory Limits Opposite Simplicial

universe u

section Chains

variable (R : Type u) [CommRing R]

/-- For a simplicial subset `A` of `S` the image of the chains of `A` in those of `S` is spanned by
the simplices of `A`. -/
theorem range_chainComplexMap_ι {S : SSet.{u}} (A : S.Subcomplex) (n : ℕ) :
    LinearMap.range ((SSet.chainComplexMap A.ι (ModuleCat.of R R)).f n).hom =
      Submodule.span R {c | ∃ σ ∈ A.obj (op ⦋n⦌),
        c = (S.ιChainComplex (R := ModuleCat.of R R) σ).hom (1 : R)} := by
  apply le_antisymm
  · set T := Submodule.span R {c | ∃ σ ∈ A.obj (op ⦋n⦌),
        c = (S.ιChainComplex (R := ModuleCat.of R R) σ).hom (1 : R)} with hT
    obtain ⟨q, hq⟩ : ∃ q : (S.chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R (_ ⧸ T),
        ∀ c, q.hom c = 0 ↔ c ∈ T :=
      ⟨ModuleCat.ofHom T.mkQ, fun c => Submodule.Quotient.mk_eq_zero T⟩
    have h : (SSet.chainComplexMap A.ι (ModuleCat.of R R)).f n ≫ q = 0 := by
      refine SSet.chainComplex_hom_ext fun σ => ?_
      rw [SSet.ι_chainComplexMap_f_assoc, comp_zero]
      ext
      exact (hq _).2 (Submodule.subset_span ⟨σ.1, σ.2, rfl⟩)
    rintro _ ⟨c, rfl⟩
    exact (hq _).1 (congrArg (fun φ => φ.hom c) h)
  · rw [Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨(A.toSSet.ιChainComplex (R := ModuleCat.of R R) ⟨σ, hσ⟩).hom (1 : R),
      congrArg (fun φ => φ.hom (1 : R))
        (SSet.ι_chainComplexMap_f _ _ A.ι (ModuleCat.of R R) ⟨σ, hσ⟩)⟩

/-- For a simplicial subset `A` of `S` the chains of `A` inject into those of `S`. -/
theorem injective_chainComplexMap_ι {S : SSet.{u}} (A : S.Subcomplex) (n : ℕ) :
    Function.Injective ((SSet.chainComplexMap A.ι (ModuleCat.of R R)).f n).hom := by
  have := SingularHomology.mono_chainComplexMap (ModuleCat.of R R) A.ι
    (fun n => Subtype.val_injective)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

variable {X : TopCat.{u}} (𝒰 : Set (Set X))

/-- The small chains inject into the singular chains. -/
theorem injective_smallChainsInclusion (n : ℕ) :
    Function.Injective ((smallChainsInclusion R 𝒰).f n).hom :=
  injective_chainComplexMap_ι R _ n

/-- The singular chains that are small are the linear combinations of small simplices. -/
theorem range_smallChainsInclusion (n : ℕ) :
    LinearMap.range ((smallChainsInclusion R 𝒰).f n).hom =
      Submodule.span R {c | ∃ σ ∈ (smallSimplices 𝒰).obj (op ⦋n⦌),
        c = ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ).hom (1 : R)} :=
  range_chainComplexMap_ι R _ n

/-- The theorem on small simplices: if the interiors of the members of `𝒰` cover the space, the
small chains have the homology of the space. -/
theorem quasiIso_smallChainsInclusion (h : ⋃ V ∈ 𝒰, interior V = Set.univ) :
    QuasiIso (smallChainsInclusion R 𝒰) :=
  (SingularHomology.smallSimplicesHomotopyEquiv X 𝒰 h (ModuleCat.of R R)).quasiIso_hom

/-- The chains of a member of the collection, seen as small chains and then as chains of the space,
are their images under the inclusion of the member. -/
theorem memberChainsInclusion_comp {V : Set X} (hV : V ∈ 𝒰) :
    memberChainsInclusion R hV ≫ smallChainsInclusion R 𝒰 =
      (TopCat.singularChainComplex R).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X) :=
  ((SSet.chainComplexFunctor _).obj (ModuleCat.of R R)).map_comp _ _ |>.symm

end Chains

section MayerVietoris

/-- A short exact sequence of a diagonal map and a difference map gives one with the other signs. -/
theorem shortExact_of_neg {C : Type*} [Category C] [Abelian C] {P K L T : C} {a : P ⟶ K}
    {b : P ⟶ L} {c : K ⟶ T} {d : L ⟶ T} (w : biprod.lift a b ≫ biprod.desc c (-d) = 0)
    (h : (ShortComplex.mk _ _ w).ShortExact) :
    ∃ w' : biprod.lift a (-b) ≫ biprod.desc c d = 0, (ShortComplex.mk _ _ w').ShortExact := by
  have w' : biprod.lift a (-b) ≫ biprod.desc c d = 0 := by
    rw [biprod.lift_desc] at w ⊢
    simpa using w
  let e : K ⊞ L ≅ K ⊞ L := ⟨biprod.map (𝟙 K) (-𝟙 L), biprod.map (𝟙 K) (-𝟙 L), by ext <;> simp,
    by ext <;> simp⟩
  let i : ShortComplex.mk _ _ w ≅ ShortComplex.mk _ _ w' :=
    ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by ext <;> simp [e]) (by ext <;> simp [e])
  exact ⟨w', ShortComplex.shortExact_of_iso i h⟩

variable (R : Type u) [CommRing R] {X : TopCat.{u}} (A B : Set X)

/-- The sequence `0 → C_*(A ∩ B) → C_*(A) ⊕ C_*(B) → C_*(A + B) → 0` is short exact. -/
theorem shortExact_mayerVietoris :
    ∃ w : mayerVietorisDiagonal R A B ≫ mayerVietorisSum R A B = 0,
      (ShortComplex.mk _ _ w).ShortExact :=
  shortExact_of_neg _
    ((SingularHomology.isUnionSquare_cover A B).shortComplex_shortExact (ModuleCat.of R R))

/-- The sum map, followed by the inclusion in the chains of the space, adds the images of a chain
of `A` and a chain of `B`. -/
theorem mayerVietorisSum_comp :
    mayerVietorisSum R A B ≫ smallChainsInclusion R {A, B} =
      biprod.desc
        ((TopCat.singularChainComplex R).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X))
        ((TopCat.singularChainComplex R).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of B ⟶ X)) := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.inl_desc, mayerVietorisSum, biprod.inl_desc_assoc, memberChainsInclusion_comp]
  · rw [biprod.inr_desc, mayerVietorisSum, biprod.inr_desc_assoc, memberChainsInclusion_comp]

/-- For disjoint `A` and `B` the chains of `A` and of `B` make up the sums. -/
theorem isIso_mayerVietorisSum (h : A ∩ B = ∅) : IsIso (mayerVietorisSum R A B) := by
  obtain ⟨w, hS⟩ := shortExact_mayerVietoris R A B
  refine hS.isIso_g_iff.2 ?_
  have : IsEmpty ↥(A ∩ B) := Set.isEmpty_coe_sort.2 h
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  exact (AlgebraicTopology.isZero_singularChainComplexFunctor_X_of_isEmpty (ModuleCat.of R R)
    (TopCat.of ↥(A ∩ B)) i).eq_of_src _ _

/-- For disjoint path-connected `A` and `B` the small chains of `{A, B}` have `H_0 ≅ R ⊕ R`. -/
theorem nonempty_homology_smallChains_zero_linearEquiv [PathConnectedSpace A] [PathConnectedSpace B]
    (h : A ∩ B = ∅) : Nonempty ((smallChains R {A, B}).homology 0 ≃ₗ[R] R × R) := by
  have := isIso_mayerVietorisSum R A B h
  let e₁ := (HomologicalComplex.homologyFunctor _ _ 0).mapIso (asIso (mayerVietorisSum R A B))
  let e₂ := SingularHomology.homologyBiprodIso ((TopCat.singularChainComplex R).obj (TopCat.of A))
    ((TopCat.singularChainComplex R).obj (TopCat.of B)) 0
  exact ⟨((e₁.symm ≪≫ e₂ ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv).trans
    (LinearEquiv.prodCongr
      (AlgebraicTopology.singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of R R) A)
      (AlgebraicTopology.singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of R R) B))⟩

/-- The half-lines `(-∞, 0]` and `(0, ∞)` cover the line, but their interiors do not, and the small
chains do not have the homology of the line. -/
theorem not_quasiIso_smallChainsInclusion :
    ¬ QuasiIso (smallChainsInclusion ℤ ({Set.Iic 0, Set.Ioi 0} : Set (Set (TopCat.of ℝ)))) := by
  intro h
  have hA : PathConnectedSpace (Set.Iic (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Iic (0 : ℝ)).isPathConnected ⟨0, by simp⟩)
  have hB : PathConnectedSpace (Set.Ioi (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1, by simp⟩)
  obtain ⟨e⟩ := nonempty_homology_smallChains_zero_linearEquiv ℤ (X := TopCat.of ℝ)
    (Set.Iic 0) (Set.Ioi 0) (by ext; simp)
  let i := asIso (HomologicalComplex.homologyMap
    (smallChainsInclusion ℤ ({Set.Iic 0, Set.Ioi 0} : Set (Set (TopCat.of ℝ)))) 0)
  have e' : (ℤ × ℤ) ≃ₗ[ℤ] ℤ := e.symm.trans (i.toLinearEquiv.trans
    (AlgebraicTopology.singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℤ ℤ) ℝ))
  have h2 : Module.finrank ℤ (ℤ × ℤ) = Module.finrank ℤ ℤ := e'.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h2
  omega

end MayerVietoris

end Published3.MayerVietorisChainsSanity
