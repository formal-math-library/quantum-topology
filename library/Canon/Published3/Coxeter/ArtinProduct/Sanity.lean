/-
Tests for the projections of an Artin group onto its factors.
-/
import Canon.Lemmas.Coxeter.ArtinKPiOne.Subsystem
import Canon.Published3.Coxeter.ArtinProduct
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Tests for the projections of an Artin group

* The projection is the identity on the factor and trivial on the other factor.
* The Artin group is the direct product of the two factors: the two projections together are an
  isomorphism.
-/

namespace Published3.ArtinProductSanity

open CoxeterMatrix Coxeter

variable {B : Type*} {M : CoxeterMatrix B} {T : Set B}

/-- The projection is the identity on the factor. -/
theorem artinProjection_restrictBraidHom (hT : ∀ s ∈ T, ∀ t ∉ T, M s t = 2)
    (x : (M.restrict T).BraidGroup) : artinProjection M T hT (M.restrictBraidHom T x) = x := by
  refine DFunLike.congr_fun (f := (artinProjection M T hT).comp (M.restrictBraidHom T))
    (g := MonoidHom.id _) (BraidGroup.hom_ext fun s => ?_) x
  simp [restrictBraidHom_braidGenerator, artinProjection]

/-- The projection is trivial on the part of the other indices. -/
theorem artinProjection_restrictBraidHom_of_disjoint (hT : ∀ s ∈ T, ∀ t ∉ T, M s t = 2) {S : Set B}
    (hS : Disjoint S T) (x : (M.restrict S).BraidGroup) :
    artinProjection M T hT (M.restrictBraidHom S x) = 1 := by
  refine DFunLike.congr_fun (f := (artinProjection M T hT).comp (M.restrictBraidHom S))
    (g := 1) (BraidGroup.hom_ext fun s => ?_) x
  have hs : (s : B) ∉ T := Set.disjoint_left.1 hS s.2
  simp [restrictBraidHom_braidGenerator, artinProjection, hs]

/-- A homomorphism of Artin groups has values in a subgroup when the generators have. -/
theorem apply_mem_of_forall {N : CoxeterMatrix B} {G : Type*} [Group G] (f : N.BraidGroup →* G)
    (H : Subgroup G) (h : ∀ s, f (N.braidGenerator s) ∈ H) (x : N.BraidGroup) : f x ∈ H := by
  have h1 : Subgroup.map f ⊤ ≤ H := by
    rw [← N.closure_range_braidGenerator, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact h s
  exact h1 ⟨x, trivial, rfl⟩

/-- The Artin group is the direct product of the two factors. -/
theorem bijective_artinProjection_prod (hT : ∀ s ∈ T, ∀ t ∉ T, M s t = 2)
    (hT' : ∀ s ∈ Tᶜ, ∀ t ∉ Tᶜ, M s t = 2) :
    Function.Bijective ((artinProjection M T hT).prod (artinProjection M Tᶜ hT')) := by
  have hc (x : (M.restrict T).BraidGroup) (y : (M.restrict Tᶜ).BraidGroup) :
      Commute (M.restrictBraidHom T x) (M.restrictBraidHom Tᶜ y) := by
    refine Subgroup.mem_centralizer_singleton_iff.1 (apply_mem_of_forall (M.restrictBraidHom T)
      (Subgroup.centralizer {M.restrictBraidHom Tᶜ y}) (fun s => ?_) x)
    refine Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_singleton_iff.1
      (apply_mem_of_forall (M.restrictBraidHom Tᶜ) (Subgroup.centralizer
        {M.restrictBraidHom T ((M.restrict T).braidGenerator s)}) (fun t => ?_) y)).symm
    rw [restrictBraidHom_braidGenerator, restrictBraidHom_braidGenerator]
    exact Subgroup.mem_centralizer_singleton_iff.2
      (M.braidGenerator_commute (hT s s.2 t t.2)).symm.eq
  refine Function.bijective_iff_has_inverse.2
    ⟨MonoidHom.noncommCoprod (M.restrictBraidHom T) (M.restrictBraidHom Tᶜ) hc, fun x => ?_,
      fun x => ?_⟩
  · refine DFunLike.congr_fun (f := (MonoidHom.noncommCoprod (M.restrictBraidHom T)
      (M.restrictBraidHom Tᶜ) hc).comp ((artinProjection M T hT).prod (artinProjection M Tᶜ hT')))
      (g := MonoidHom.id _) (BraidGroup.hom_ext fun s => ?_) x
    by_cases hs : s ∈ T <;> simp [artinProjection, hs, restrictBraidHom_braidGenerator]
  · refine Prod.ext ?_ ?_
    · simp [artinProjection_restrictBraidHom,
        artinProjection_restrictBraidHom_of_disjoint hT disjoint_compl_left]
    · simp [artinProjection_restrictBraidHom,
        artinProjection_restrictBraidHom_of_disjoint hT' disjoint_compl_right]

end Published3.ArtinProductSanity
