import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Reflections of spheres

A reflection of a sphere of positive dimension is minus the identity on top homology: it exchanges
the two punctured spheres of the Mayer–Vietoris cover and fixes their overlap up to homotopy.
-/

noncomputable section

open Metric Set Module
open scoped RealInnerProductSpace

namespace Canon

/-- A map exchanging two open sets that cover a space anticommutes with the connecting map. -/
theorem connectingMap_reducedMap_of_swap {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) {n : ℕ} (f : C(X, X))
    (hUV : MapsTo f U V) (hVU : MapsTo f V U)
    (g : C(↥(U ∩ V), ↥(U ∩ V))) (hg : ∀ x, (g x : X) = f x) (a : ReducedHomology X (n + 1)) :
    connectingMap hU hV hcover n (reducedMap f (n + 1) a) =
      -reducedMap g n (connectingMap hU hV hcover n a) := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  obtain ⟨y, hzy⟩ := exists_isConnectingPair hU hV hcover z
  rw [connectingMap_reducedClass hU hV hcover hzy, reducedMap_reducedClass,
    reducedMap_reducedClass, ← map_neg]
  obtain ⟨p, hp, q, hq, ⟨w, hw⟩, hy⟩ := hzy
  have h0 : singularBoundary X n p + singularBoundary X n q = 0 := by
    have := congrArg (singularBoundary X n) hw
    rw [singularBoundary_boundary, map_sub, show singularBoundary X n z.1 = 0 from z.2,
      zero_sub, eq_comm, neg_eq_zero, map_add] at this
    exact this
  refine connectingMap_reducedClass hU hV hcover ⟨pushChain f (n + 1) q,
    pushChain_mem_chainsWithin f hVU hq, pushChain f (n + 1) p,
    pushChain_mem_chainsWithin f hUV hp, ⟨pushChain f (n + 2) w, ?_⟩, ?_⟩
  · rw [← pushChain_singularBoundary, hw, map_sub, map_add, add_comm (pushChain f (n + 1) q)]
    rfl
  · show pushChain _ n (-(pushChain g n y.1)) = _
    rw [map_neg, ← pushChain_comp, show (subtypeInclusion (U ∩ V)).comp g =
      f.comp (subtypeInclusion (U ∩ V)) from ContinuousMap.ext hg, pushChain_comp, hy,
      ← pushChain_singularBoundary, eq_neg_of_add_eq_zero_left h0, map_neg, neg_neg]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A reflection of a sphere of positive dimension moves a top homology class. -/
theorem exists_singularHomologyMap_reflection_ne [FiniteDimensional ℝ E] {m : ℕ}
    (hE : finrank ℝ E = m + 2) {v : E} (hv : ‖v‖ = 1)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ x : sphere (0 : E) 1, (f x : E) = (ℝ ∙ v)ᗮ.reflection (x : E)) :
    ∃ a, singularHomologyMap (m + 1) f a ≠ a := by
  have : Fact (finrank ℝ E = (m + 1) + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  set U : Set (sphere (0 : E) 1) := {⟨v, by simp [hv]⟩}ᶜ
  set V : Set (sphere (0 : E) 1) := {⟨-v, by simp [hv]⟩}ᶜ
  have hcover : U ∪ V = Set.univ := by
    refine eq_univ_of_forall fun x => ?_
    simp only [U, V, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, ← not_and_or]
    rintro ⟨h1, h2⟩
    exact ne_neg_self hv0 (congrArg Subtype.val (h1.symm.trans h2))
  have hRv : (ℝ ∙ v)ᗮ.reflection v = -v :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have hUV : MapsTo f U V := fun x hx h => hx (Subtype.ext <| by
    have := congrArg Subtype.val h
    rw [hf] at this
    refine (ℝ ∙ v)ᗮ.reflection.injective ?_
    rw [this, hRv])
  have hVU : MapsTo f V U := fun x hx h => hx (Subtype.ext <| by
    have := congrArg Subtype.val h
    rw [hf] at this
    refine (ℝ ∙ v)ᗮ.reflection.injective ?_
    rw [this, map_neg, hRv, neg_neg])
  let g : C(↥(U ∩ V), ↥(U ∩ V)) :=
    ⟨fun x => ⟨f x.1, hVU x.2.2, hUV x.2.1⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : ∀ k (y : ReducedHomology ↥(U ∩ V) k), reducedMap g k y = y := fun k y => by
    refine (reducedEquivOfHomotopyEquiv (equatorHomotopyEquiv v hv) k).injective ?_
    show reducedMap _ k (reducedMap g k y) = reducedMap _ k y
    rw [← reducedMap_comp]
    congr 2
    refine ContinuousMap.ext fun x => ?_
    refine congrArg (unitSphereRetraction (ℝ ∙ v)ᗮ) (Subtype.ext ?_)
    show (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (f x.1 : E) =
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (x.1 : E)
    rw [hf, Submodule.reflection_apply, two_smul, map_sub, map_add, Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact add_sub_cancel_right _ _
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_equiv (E := E) (m := m) hE
  refine ⟨e.symm 1, fun h => ?_⟩
  have : ContractibleSpace U := contractibleSpace_sphere_compl hv
  have : ContractibleSpace V := contractibleSpace_sphere_compl (v := -v) (by simp [hv])
  have hU' : ∀ k, Subsingleton (ReducedHomology U k) :=
    fun _ => subsingleton_reducedHomology_of_contractible
  have hV' : ∀ k, Subsingleton (ReducedHomology V k) :=
    fun _ => subsingleton_reducedHomology_of_contractible
  have := hU' m
  have := hV' m
  have := hU' (m + 1)
  have := hV' (m + 1)
  let r := (reducedHomologyEquiv (sphere (0 : E) 1) m).symm (e.symm 1)
  have hr : reducedMap f (m + 1) r = r := (reducedHomologyEquiv _ m).injective <| by
    rw [reducedHomologyEquiv_naturality, AddEquiv.apply_symm_apply, h]
  have key : reducedMap f (m + 1) r = -r :=
    (connectingMap_bijective isOpen_compl_singleton isOpen_compl_singleton hcover).1 <| by
      rw [connectingMap_reducedMap_of_swap isOpen_compl_singleton isOpen_compl_singleton hcover f
        hUV hVU g (fun _ => rfl), hg, map_neg]
  have h2 := congrArg (fun z => e (reducedHomologyEquiv _ m z)) (hr.symm.trans key)
  simp [r] at h2

end Canon

end
