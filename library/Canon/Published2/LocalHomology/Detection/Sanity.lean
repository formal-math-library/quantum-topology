import Canon.Lemmas.Links2.LocalHomologyExamples
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Canon.Published2.LocalHomology.Detection

/-!
# Tests for the restriction of local homology to points

* Along a single point the restriction is the identity, and it passes to smaller subsets.
* Along a finite set of points it is bijective, as it is so along two disjoint closed sets together
  when it is along each of them.
* Along a compact subset of a manifold of dimension `n` it is injective in degree `n`, and the local
  homology vanishes above this degree.
* In degree `0` it is not injective for the whole line.
-/

namespace Published2.LocalHomology.DetectionSanity

open CategoryTheory Limits TopCat RelativeMayerVietoris

section General

universe u

variable (R : Type u) [CommRing R]

/-- Along a single point the restriction is the identity. -/
theorem restrictToPoints_singleton (M : TopCat.{u}) (n : ℤ) (x : M)
    (a : (relativeSingularHomologyFunctor R n).obj (pair M {x}ᶜ)) :
    restrictToPoints R M n {x} a ⟨x, rfl⟩ = a := by
  have h : localHomologyRestrict R M (Set.Subset.refl {x}) n = 𝟙 _ :=
    (congrArg _ (Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl))).trans
      ((relativeSingularHomologyFunctor R n).map_id _)
  exact congrArg (fun φ => φ.hom a) h

/-- The restriction to the points passes to smaller subsets. -/
theorem restrictToPoints_restrict (M : TopCat.{u}) (n : ℤ) {K L : Set M} (h : K ⊆ L)
    (a : (relativeSingularHomologyFunctor R n).obj (pair M Lᶜ)) (x : K) :
    restrictToPoints R M n K (localHomologyRestrict R M h n a) x =
      restrictToPoints R M n L a ⟨x.1, h x.2⟩ :=
  localHomologyRestrict_localHomologyRestrict R M _ _ n a

/-- If the restriction to the points is bijective along two disjoint closed sets, then it is along
their union. -/
theorem bijective_restrictToPoints_union (M : TopCat.{u}) (n : ℤ) {K L : Set M} (hK : IsClosed K)
    (hL : IsClosed L) (h : Disjoint K L) (dK : Function.Bijective (restrictToPoints R M n K))
    (dL : Function.Bijective (restrictToPoints R M n L)) :
    Function.Bijective (restrictToPoints R M n (K ∪ L)) := by
  have hb := bijective_prod_localHomologyRestrict R M hK hL h n
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => hb.1 (Eq.trans (Prod.ext ?_ ?_)
      (map_zero _).symm)
    · refine dK.1 (Eq.trans (funext fun x => ?_) (map_zero _).symm)
      exact (restrictToPoints_restrict R M n _ a x).trans (congrFun ha _)
    · refine dL.1 (Eq.trans (funext fun x => ?_) (map_zero _).symm)
      exact (restrictToPoints_restrict R M n _ a x).trans (congrFun ha _)
  · intro f
    obtain ⟨a, ha⟩ := dK.2 fun x => f ⟨x.1, .inl x.2⟩
    obtain ⟨b, hb'⟩ := dL.2 fun x => f ⟨x.1, .inr x.2⟩
    obtain ⟨c, hc⟩ := hb.2 (a, b)
    refine ⟨c, funext fun x => ?_⟩
    obtain ⟨x, hx | hx⟩ := x
    · exact (restrictToPoints_restrict R M n Set.subset_union_left c ⟨x, hx⟩).symm.trans
        ((congrArg (restrictToPoints R M n K · ⟨x, hx⟩) (congrArg Prod.fst hc)).trans
          (congrFun ha ⟨x, hx⟩))
    · exact (restrictToPoints_restrict R M n Set.subset_union_right c ⟨x, hx⟩).symm.trans
        ((congrArg (restrictToPoints R M n L · ⟨x, hx⟩) (congrArg Prod.snd hc)).trans
          (congrFun hb' ⟨x, hx⟩))

variable {Y : Type u} [TopologicalSpace Y]

/-- With homology of all singular chains in natural degrees. -/
theorem injective_restrictToPoints_iff_isDetectedAlong (n : ℕ) (K : Set Y) :
    Function.Injective (restrictToPoints R (of Y) n K) ↔
      AlgebraicTopology.IsDetectedAlong R n K := by
  let e (S : Set Y) := (relativeSingularHomologyPairIso R (of Y) Sᶜ n).toLinearEquiv
  have he {S : Set Y} (h : S ⊆ K) (a : (relativeSingularHomologyFunctor R n).obj (pair (of Y) Kᶜ)) :
      e S (localHomologyRestrict R (of Y) h n a) =
        (AlgebraicTopology.homologyAlong.restrict R h n).hom (e K a) :=
    congrArg (fun φ => φ.hom a) (relativeSingularHomologyPairIso_hom_naturality R (of Y)
      (Set.compl_subset_compl.2 h) n)
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h α hα
    refine (e K).symm.injective ((h _ (funext fun x => (e {x.1}).injective ?_)).trans
      (map_zero _).symm)
    refine (he (Set.singleton_subset_iff.2 x.2) _).trans ?_
    rw [(e K).apply_symm_apply]
    exact (hα x.1 x.2).trans (map_zero _).symm
  · intro h a ha
    refine (e K).injective ((h _ fun x hx => ?_).trans (map_zero _).symm)
    rw [← he]
    exact (congrArg (e {x}) (congrFun ha ⟨x, hx⟩)).trans (map_zero _)

/-- **Hatcher's lemma.** Along a compact subset of a manifold of dimension `n`, with or without
boundary, the local homology vanishes above degree `n`, and in degree `n` its classes are
determined by their restrictions to the points. -/
theorem isZero_and_injective_restrictToPoints [T2Space Y] {n : ℕ} [NeZero n]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ) {K : Set Y} (hK : IsCompact K) :
    (∀ i : ℕ, n < i → IsZero ((relativeSingularHomologyFunctor R i).obj (pair (of Y) Kᶜ))) ∧
      Function.Injective (restrictToPoints R (of Y) n K) := by
  have h := AlgebraicTopology.vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R hY hK
  refine ⟨fun i hi => ?_, (injective_restrictToPoints_iff_isDetectedAlong R n K).2 h.2⟩
  have : Subsingleton (AlgebraicTopology.homologyAlong R K i) :=
    subsingleton_of_forall_eq 0 (h.1 i hi)
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (relativeSingularHomologyPairIso R (of Y) Kᶜ i)

end General

section Line

open Set

variable (R : Type) [CommRing R] [Nontrivial R]

/-- A class of the homology of the line in degree `0` is not determined by its restrictions to the
points, as these are zero. -/
theorem not_injective_restrictToPoints_univ_line :
    ¬ Function.Injective (restrictToPoints R (of ℝ) 0 univ) := by
  intro h
  obtain ⟨e⟩ := nonempty_linearEquiv_of_eq_univ R (S := univ) rfl
  refine one_ne_zero (e.injective ((h (funext fun x => ?_)).trans (map_zero e).symm))
  have := ModuleCat.subsingleton_of_isZero (isZero_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl ℝ) (x := x.1) (mem_univ _) (A := {x.1}ᶜ) rfl (i := 0) (by simp))
  exact Subsingleton.elim _ _

end Line

end Published2.LocalHomology.DetectionSanity
