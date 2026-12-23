import Canon.Published2.ModTwoHomology.LinkClass
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Skein.ModTwoGrading
import Canon.Manifold.Orientation.Euclidean

/-!
# Tests for the mod-two homology class of a link

* The class is the product of the classes of any loops that are freely homotopic to the components,
  and it is the class by which the skein module is graded.
* It is an isotopy invariant, additive for disjoint unions, the same for the links of a skein
  triple, and trivial for the empty link.
* In a three-manifold every class is the class of a knot; in the solid torus some are not trivial.
-/

namespace Published2.ModTwoLinkClassTests

open Skein ModTwoHomology
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M] (x : M)

/-- The class does not depend on the loops that represent the components: it is the product of the
classes of any of them. -/
theorem linkClass_eq_prod {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (hc : L.HasCores c) {γ : Fin n → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    linkClass x L = ∏ i, ModTwoClass.of (γ i) := by
  obtain ⟨n', c', γ', hc', hγ', h⟩ := Classical.choose_spec (p := fun v => ∃ (n : ℕ)
    (c : Fin n → C(Circle, M)) (γ : Fin n → FundamentalGroup M x), L.HasCores c ∧
      (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) ∧ ∏ i, ModTwoClass.of (γ i) = v)
    (by obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
        exact ⟨_, n, c, γ, hc, hγ, rfl⟩)
  exact h.symm.trans ((SkeinModule.prod_modTwoClassOf_eq x hc' hγ').trans
    (SkeinModule.prod_modTwoClassOf_eq x hc hγ).symm)

/-- The class of a knot is the class of a loop that is freely homotopic to it. -/
theorem linkClass_knot {L : FramedLink I M} {c : C(Circle, M)} (hc : L.HasCores fun _ : Fin 1 => c)
    {g : FundamentalGroup M x} (hg : FundamentalGroup.RepresentsLoop g c) :
    linkClass x L = ModTwoClass.of g :=
  (linkClass_eq_prod x hc (γ := fun _ => g) fun _ => hg).trans (Fin.prod_univ_one _)

/-- It is the class whose value at a character of the fundamental group is the value of the
character on the link. -/
theorem linkClass_eq_modTwoClass (L : FramedLink I M) : linkClass x L = L.modTwoClass x := by
  obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
  exact (linkClass_eq_prod x hc hγ).trans (SkeinModule.prod_modTwoClassOf_eq x hc hγ)

/-- The part of degree `v` of the skein module is spanned by the links with the class `v`. -/
theorem gradedPart_eq (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
    (v : ModTwoClass M x) :
    SkeinModule.gradedPart o R A x v =
      Submodule.span R (SkeinModule.mk o R A '' {L : FramedLink I M | linkClass x L = v}) := by
  simp only [linkClass_eq_modTwoClass, SkeinModule.gradedPart_eq]

/-- The empty link has the trivial class. -/
theorem linkClass_empty : linkClass x (∅ : FramedLink I M) = 1 := by
  rw [linkClass_eq_modTwoClass, FramedLink.modTwoClass_empty]

/-- The class of a disjoint union is the product of the classes. -/
theorem linkClass_union {L L' L'' : FramedLink I M} (hd : Disjoint (L : Set M) L')
    (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) :
    linkClass x L'' = linkClass x L * linkClass x L' := by
  simp only [linkClass_eq_modTwoClass, FramedLink.modTwoClass_union hd hu]

/-- Isotopic framed links have the same class. -/
theorem linkClass_eq_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    linkClass x L = linkClass x L' := by
  simp only [linkClass_eq_modTwoClass, FramedLink.modTwoClass_eq_of_isotopic h]

/-- The three links of a skein triple have the same class. -/
theorem linkClass_skeinTriple {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    linkClass x L0 = linkClass x Lp ∧ linkClass x Li = linkClass x Lp := by
  simpa only [linkClass_eq_modTwoClass] using FramedLink.modTwoClass_skeinTriple h x

/-! ### The solid torus -/

/-- The solid torus has a loop whose class modulo two is not trivial. -/
theorem exists_class_ne_one :
    ∃ g : FundamentalGroup (EuclideanSpace ℝ (Fin 2) × Circle) (0, 1), ModTwoClass.of g ≠ 1 := by
  let i : C(Circle, EuclideanSpace ℝ (Fin 2) × Circle) := ⟨fun z => (0, z), by fun_prop⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.map_surjective_of_comp_eq_id ContinuousMap.snd i rfl 1
    ((Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1))
  let α : FundamentalGroup (EuclideanSpace ℝ (Fin 2) × Circle) (0, 1) →* ℤˣ :=
    (zpowersHom ℤˣ (-1)).comp ((Circle.fundamentalGroupEquiv 1).toMonoidHom.comp
      (FundamentalGroup.map ContinuousMap.snd ((0 : EuclideanSpace ℝ (Fin 2)), 1)))
  have hα : α g = -1 := by
    change zpowersHom ℤˣ (-1) (Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.snd (i 1) g)) = -1
    rw [hg, MulEquiv.apply_symm_apply]
    rfl
  refine ⟨g, fun h => ?_⟩
  have h₁ : α g = 1 := congrArg (fun v : ModTwoClass _ _ => (v : (_ →* ℤˣ) → ℤˣ) α) h
  exact absurd (hα.symm.trans h₁) (by decide)

/-- The solid torus has a framed knot whose class modulo two is not trivial. -/
theorem exists_linkClass_ne_one :
    ∃ L : FramedLink ((𝓡 2).prod (𝓡 1)) (EuclideanSpace ℝ (Fin 2) × Circle),
      linkClass (0, 1) L ≠ 1 := by
  obtain ⟨g, hg⟩ := exists_class_ne_one
  obtain ⟨b, hb, hv⟩ := FramedLink.exists_band_modTwoClass_eq (I := (𝓡 2).prod (𝓡 1))
    (by simp) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : Circle)) (ModTwoClass.of g)
  refine ⟨⟨bandSet b, 1, b, hb, rfl⟩, ?_⟩
  rw [linkClass_eq_modTwoClass, hv _ rfl]
  exact hg

end

end Published2.ModTwoLinkClassTests
