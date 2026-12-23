import Canon.Topology.Sheaves.Classical.Cohomology
import Mathlib.Algebra.Category.Grp.Zero

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat.Sanity

/-- Agreement in degree `0`: `H⁰(X, F)` is the group `F(X)` of global sections (the global
sections functor is left exact). Catches the cohomology of sections over the wrong open (e.g. `∅`)
and a degree shift `H^r := R^{r+1}Γ`. Catalogue: nt-con-sheaf-cohomology. -/
theorem cohomology_zero_iso_sections {X : TopCat.{u}}
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Nonempty ((Sheaf.cohomology X 0).obj F ≅ F.obj.obj (op ⊤)) :=
  ⟨(Functor.rightDerivedZeroIsoSelf _).app F⟩

/-- Characterisation: injective sheaves are acyclic, `H^{n+1}(X, I) = 0`. Catches the
underived functor (`H^r(X, F) := F(X)` in every degree). Catalogue: nt-con-sheaf-cohomology. -/
theorem isZero_cohomology_succ_of_injective {X : TopCat.{u}}
    (I : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective I]
    (n : ℕ) :
    IsZero ((Sheaf.cohomology X (n + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ _ n I

/-- Characterisation: for a family of pairwise disjoint opens the Čech coboundary
`C⁰ → C¹` is zero, since every `1`-simplex `(i, j)` of the nerve has `i = j`
(so `Ȟ⁰ = ∏ Γ`). Catches coefficients `Γ` on the empty intersections too (the full simplex on `ι`,
where `(dc)(i, j) = c(j) - c(i)`). Catalogue: nt-con-ech-cohomology. -/
theorem cech_d_zero_of_pairwise_disjoint {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (Γ : Type u) [AddCommGroup Γ] (hU : Pairwise fun i j => U i ⊓ U j = ⊥) :
    ((cechComplexFunctor U).obj (Presheaf.constOnNonempty X Γ)).d 0 1 = 0 := by
  show (CochainComplex.of _ (AlgebraicTopology.AlternatingCofaceMapComplex.objD _)
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared _)).d 0 (0 + 1) = 0
  refine (CochainComplex.of_d (V := AddCommGrpCat.{u}) _
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD _) 0).trans ?_
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← sub_eq_add_neg]
  refine sub_eq_zero.2 ?_
  refine Pi.hom_ext _ _ fun σ => ?_
  dsimp only [CosimplicialObject.δ, FormalCoproduct.cosimplicialObjectFunctor_obj_map]
  erw [Pi.lift_π, Pi.lift_π]
  by_cases h : σ (0 : Fin 2) = σ (1 : Fin 2)
  · have key : ∀ (a b : ToType (SimplexCategory.mk 0) → ι) (e : a = b)
        (ga : op (∏ᶜ (U ∘ a)) ⟶ op (∏ᶜ (U ∘ σ))) (gb : op (∏ᶜ (U ∘ b)) ⟶ op (∏ᶜ (U ∘ σ))),
        Pi.π (fun i => (Presheaf.constOnNonempty X Γ).obj (op (∏ᶜ (U ∘ i)))) a ≫
            (Presheaf.constOnNonempty X Γ).map ga =
          Pi.π (fun i => (Presheaf.constOnNonempty X Γ).obj (op (∏ᶜ (U ∘ i)))) b ≫
            (Presheaf.constOnNonempty X Γ).map gb := by
      rintro a b rfl ga gb
      obtain rfl : ga = gb := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      rfl
    refine key _ _ ?_ _ _
    funext k
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
    exact h.symm
  · have hV : ¬ ((∏ᶜ (U ∘ σ) : Opens X) : Set X).Nonempty := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ ((U (σ (0 : Fin 2)) ⊓ U (σ (1 : Fin 2)) : Opens X) : Set X) :=
        ⟨(Pi.π (U ∘ σ) (0 : Fin 2)).le hx, (Pi.π (U ∘ σ) (1 : Fin 2)).le hx⟩
      rw [hU h] at hx'
      simp at hx'
    have hz : IsZero ((Presheaf.constOnNonempty X Γ).obj (op (∏ᶜ (U ∘ σ)))) :=
      AddCommGrpCat.isZero_of_iff_subsingleton.2
        ⟨fun f g => funext fun p => (hV p.down).elim⟩
    exact hz.eq_of_tgt _ _

/-- Degenerate case: the empty space covered by one open (itself, empty) has all Čech groups
zero, in every degree. Catches coefficients `Γ` over the empty set. Catalogue:
nt-con-ech-cohomology. -/
theorem isZero_cechCohomology_empty (r : ℕ) :
    IsZero (cechCohomology (X := TopCat.of PEmpty.{1}) (fun _ : PUnit.{1} => ⊤) ℤ r) := by
  unfold cechCohomology
  apply ShortComplex.isZero_homology_of_isZero_X₂
  refine (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun j => ?_)
  have hz : IsZero ((Presheaf.constOnNonempty (TopCat.of PEmpty.{1}) ℤ).obj
      (op (∏ᶜ ((fun _ : PUnit.{1} => (⊤ : Opens (TopCat.of PEmpty.{1}))) ∘ j)))) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.2
      ⟨fun f g => funext fun p => by obtain ⟨x, -⟩ := p.down; exact PEmpty.elim x⟩
  exact hz.eq_of_tgt _ _

/-- Computation: the point covered by itself has `Ȟ⁰ = ℤ ≠ 0` with coefficients
`ℤ`. Catches a degree shift (`Ȟ^r := H^{r+1}`, which vanishes here) and the zero complex.
Catalogue: nt-con-ech-cohomology. -/
theorem not_isZero_cechCohomology_zero_point :
    ¬ IsZero (cechCohomology (X := TopCat.of PUnit.{1}) (fun _ : PUnit.{1} => ⊤) ℤ 0) := by
  intro h
  unfold cechCohomology at h
  set K := (cechComplexFunctor (fun _ : PUnit.{1} => (⊤ : Opens (TopCat.of PUnit.{1})))).obj
    (Presheaf.constOnNonempty (TopCat.of PUnit.{1}) ℤ)
  have hd : K.d 0 1 = 0 :=
    cech_d_zero_of_pairwise_disjoint _ ℤ fun i j hij => (hij (Subsingleton.elim i j)).elim
  have h0 : IsZero (K.X 0) :=
    h.of_iso ((K.iCyclesIso 0 1 (by simp) hd).symm ≪≫ K.isoHomologyπ₀)
  let V : Opens (TopCat.of PUnit.{1}) := ∏ᶜ fun _ : ToType (SimplexCategory.mk 0) => ⊤
  let W := (Presheaf.constOnNonempty (TopCat.of PUnit.{1}) ℤ).obj (op V)
  have h1 : IsZero W := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have e : (Pi.lift (fun _ => 𝟙 W) : W ⟶ K.X 0) ≫ Pi.π _ (fun _ => PUnit.unit) = 𝟙 W :=
      Pi.lift_π _ _
    rw [← e, h0.eq_of_tgt (Pi.lift (fun _ => 𝟙 W) : W ⟶ K.X 0) 0]
    exact zero_comp
  have hW : (V : Set (TopCat.of PUnit.{1})).Nonempty :=
    ⟨PUnit.unit, (Pi.lift fun _ => 𝟙 _ : (⊤ : Opens (TopCat.of PUnit.{1})) ⟶ V).le (by simp)⟩
  have hs := AddCommGrpCat.subsingleton_of_isZero h1
  have := congrFun (hs.elim (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ))) ⟨hW⟩
  simp at this

end TopCat.Sanity
