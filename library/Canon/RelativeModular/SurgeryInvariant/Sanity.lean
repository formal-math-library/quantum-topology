/-
Tests for `Canon.RelativeModular.SurgeryInvariant`.
-/
import Canon.RelativeModular.SurgeryInvariant
import Canon.RelativeModular.Sanity
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RelativeModular.UnrolledSetting
import Canon.Lemmas.RelativeModular.UnrolledStabilisation
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace

/-!
# Tests for relative modular categories with their data and the surgery invariant `N`

* The modified dimension and the Kirby colours: values.
* `RelativeModular.IsRelativeModular`: generic degrees exist; the twist is a ribbon structure;
  the objects `σ z` are invertible and act on the simple objects of each degree; the
  representatives lie in different orbits, are there in every generic degree,
  and support the Kirby colour; the trace is not zero, and the modularity parameter is
  determined. The relative modular categories of De Renzi are relative modular with a trace on
  the projective objects and sets of representatives: the toric code, with trivial groups or
  graded by the magnetic charge, and the weight modules of the unrolled quantum group of
  `sl(2)`. Conversely a relative modular category with a trace on any ideal is one of De Renzi's
  when the evaluations of its representatives are epimorphisms. There, for odd `r`, the modified trace and the modules of the Kirby colours of
  Costantino, Geer and Patureau-Mirand are such data, with modularity parameter `r³`. Failing
  examples: every degree singular; a zero unit object; a realisation that is not free; for
  even `r`, the modules of the Kirby colours, which meet every orbit twice; classes that are
  not closed under tensor products; the zero trace; a symmetric category with two simple objects,
  both of the same degree, singular or not.
* The normalisation `Δ₊^p Δ₋^s`, the stabilisation coefficients, which are determined, and the
  values of `F'` on formal linear combinations: values, and the constants of the unrolled quantum
  group.
* `RelativeModular.IsSurgeryValue`: values of `F'` in the 3-sphere are values of `N`; the
  surgery on the unknot with framing `0`; invariance under diffeomorphisms of triples; for the
  unrolled quantum group of `sl(2)` at odd `r` the values are values of the invariant `N_r`
  of Costantino, Geer and Patureau-Mirand, and the unknot coloured `V_0` has the value `1`.
  Failing examples: vanishing coefficients, every degree singular, Euclidean space, `r`
  divisible by `4`, a triple that is not compatible.
-/

namespace RelativeModular

universe u

open CategoryTheory MonoidalCategory Set QuantumGroup UnrolledSl2 AlgebraicTopology Metric
open scoped Manifold ContDiff Topology

section Dim

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-! ### The modified dimension -/

/-- Value. On an object `V` of the class `A` the modified dimension is the value of the linear
form `t_V` on the identity of `V`. -/
theorem modifiedDim_of_mem (A : ObjectProperty C)
    (t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) {V : C} (h : A V) :
    modifiedDim A t V = t ⟨V, h⟩ (𝟙 V) := by
  unfold modifiedDim
  exact dif_pos h

/-- Value. Outside the class `A` the modified dimension is `0`. -/
theorem modifiedDim_of_not_mem (A : ObjectProperty C)
    (t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) {V : C} (h : ¬ A V) :
    modifiedDim A t V = 0 := by
  unfold modifiedDim
  exact dif_neg h

end Dim

/-- Value, the unrolled quantum group of `sl(2)`. For the modified trace `t` on the projective
weight modules, the modified dimension of the module `V_α`, `α` not an integer or an integer
multiple of `r`, is `d(α)`. -/
theorem modifiedDim_typicalModule {r : ℕ} [NeZero r]
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    modifiedDim (isProjective (WeightModuleB r)) t (typicalModule r α) =
      CGP.modifiedDim r α := by
  rw [modifiedDim_of_mem _ _ (WeightModuleB.projective_typicalModule hα)]
  exact ht.2 α _ hα

section KirbyColour

variable {k : Type*} [Field k] {C : Type*}

/-! ### Kirby colours -/

/-- Value. An object of the set `s` has the coefficient `d(V)` in the formal sum. -/
theorem kirbyColour_apply_of_mem (d : C → k) {s : Finset C} {V : C}
    (h : V ∈ s) : kirbyColour d s V = d V := by
  classical
  unfold kirbyColour
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single V]
  · exact Finsupp.single_eq_same
  · intro U _ hU
    exact Finsupp.single_eq_of_ne hU.symm
  · intro hV
    exact absurd h hV

/-- Value. An object outside the set `s` has the coefficient `0` in the formal sum. -/
theorem kirbyColour_apply_of_not_mem (d : C → k) {s : Finset C} {V : C}
    (h : V ∉ s) : kirbyColour d s V = 0 := by
  classical
  unfold kirbyColour
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun U hU => Finsupp.single_eq_of_ne fun e => h (e ▸ hU)

/-- Value. The formal sum over one object `V` is `d(V) V`. -/
theorem kirbyColour_singleton (d : C → k) (V : C) :
    kirbyColour d {V} = Finsupp.single V (d V) := by
  unfold kirbyColour
  exact Finset.sum_singleton _ _

/-- Value. The formal sum over no object is `0`. -/
theorem kirbyColour_empty (d : C → k) :
    kirbyColour d (∅ : Finset C) = 0 := by
  unfold kirbyColour
  exact Finset.sum_empty

/-- A sum over the formal sum of a function that is additive in the coefficient is the sum over
the objects `V` of `s` of its values with the coefficients `d(V)`. -/
theorem kirbyColour_sum (d : C → k) (s : Finset C) {N : Type*}
    [AddCommMonoid N] (h : C → k → N) (h0 : ∀ U, h U 0 = 0)
    (hadd : ∀ U c₁ c₂, h U (c₁ + c₂) = h U c₁ + h U c₂) :
    (kirbyColour d s).sum h = ∑ V ∈ s, h V (d V) := by
  unfold kirbyColour
  rw [← Finsupp.sum_finsetSum_index h0 hadd]
  exact Finset.sum_congr rfl fun V _ => Finsupp.sum_single_index (h0 _)

end KirbyColour

/-- Value, the unrolled quantum group of `sl(2)`: the Kirby colour of Costantino, Geer and
Patureau-Mirand. For the modified trace `t` on the projective weight modules and `α` not an
integer, the formal sum over the modules `V_{α + k}`, `k ∈ H_r`, with their modified dimensions
is the Kirby colour `Ω_α = ∑_{k ∈ H_r} d(α + k) V_{α + k}`. -/
theorem kirbyColour_kirbySet {r : ℕ} [NeZero r]
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    kirbyColour (modifiedDim (isProjective (WeightModuleB r)) t)
      (WeightModuleB.kirbySet r α) = CGP.kirbyColor r α := by
  unfold kirbyColour CGP.kirbyColor
  rw [WeightModuleB.sum_kirbySet]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [modifiedDim_typicalModule ht (Or.inl fun n h =>
    hα (n - k) (by push_cast; linear_combination h))]

section Setting

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type*} [AddCommGroup G] {Z : Type*} [AddCommGroup Z]
  {θ : 𝟭 C ≅ 𝟭 C} {𝒞 : G → ObjectProperty C} {X : Set G} {σ : Z → C} {A : ObjectProperty C}
  {t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {S : G → Finset C}

/-! ### Relative modular categories -/

/-- Property: a relative modular category has generic degrees, the set `X` is not everything. -/
theorem IsRelativeModular.exists_notMem (h : IsRelativeModular θ 𝒞 X σ A t S) : ∃ g, g ∉ X := by
  obtain ⟨-, hsm, -⟩ := h
  by_contra hall
  refine hsm.2 {0} (Set.eq_univ_of_forall fun g => ?_)
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  exact Set.mem_vadd_set.2 ⟨g, by_contra fun hg => hall ⟨g, hg⟩, zero_add g⟩

/-- Failing example: the set of all degrees is not small, so no data make a category relative
modular with every degree singular. -/
theorem not_isRelativeModular_setUniv :
    ¬ IsRelativeModular θ 𝒞 (Set.univ : Set G) σ A t S := fun h => by
  obtain ⟨g, hg⟩ := h.exists_notMem
  exact hg (Set.mem_univ g)

/-- Property: the objects `σ z` are invertible, with inverse `σ (-z)`. -/
theorem IsRelativeModular.nonempty_sigma_tensor_neg_iso (h : IsRelativeModular θ 𝒞 X σ A t S)
    (z : Z) : Nonempty (σ z ⊗ σ (-z) ≅ 𝟙_ C) := by
  obtain ⟨-, -, -, -, ⟨e0⟩, hadd, -⟩ := h
  obtain ⟨e⟩ := hadd z (-z)
  rw [add_neg_cancel] at e
  exact ⟨e ≪≫ e0⟩

/-- Property: the class `A` of a relative modular category is an ideal, closed under retracts
and under tensor products with arbitrary objects. -/
theorem IsRelativeModular.isIdeal (h : IsRelativeModular θ 𝒞 X σ A t S) :
    ModifiedTrace.IsIdeal A := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htr, -⟩ := h
  exact htr.2.1

/-- Property from the source: the group `Z` acts on the simple objects of each degree. For a
simple object `V` of degree `g`, the object `V ⊗ σ z` is simple of degree `g`. -/
theorem IsRelativeModular.isSimple_tensor_sigma (h : IsRelativeModular θ 𝒞 X σ A t S) {g : G}
    {V : C} (hV : 𝒞 g V) (hs : ModifiedTrace.IsSimple k V) (z : Z) :
    𝒞 g (V ⊗ σ z) ∧ ModifiedTrace.IsSimple k (V ⊗ σ z) := by
  obtain ⟨e⟩ := h.nonempty_sigma_tensor_neg_iso z
  obtain ⟨e'⟩ := h.nonempty_sigma_tensor_neg_iso (-z)
  obtain ⟨hgr, -, -, hmem, -⟩ := h
  rw [neg_neg] at e'
  refine ⟨?_, isSimple_of_iso (β_ (σ z) V) (ModifiedTrace.IsSimple.tensor_of_iso k e' e hs)⟩
  have h1 := hgr.tensor_mem hV (hmem z)
  rwa [add_zero] at h1

/-- Failing example: the realisation must be free. If the group `Z` is not trivial and some
object `V` is simple, the constant family `σ z = 𝟙` does not make the category relative
modular: `V ⊗ 𝟙` is isomorphic to `V`. -/
theorem not_isRelativeModular_const_unit [Nontrivial Z] {V : C}
    (hV : ModifiedTrace.IsSimple k V) :
    ¬ IsRelativeModular θ 𝒞 X (fun _ : Z => 𝟙_ C) A t S := fun h => by
  obtain ⟨-, -, -, -, -, -, -, hfree, -⟩ := h
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  exact (hfree z hz V hV).false (ρ_ V)

/-- Property: the representatives of a generic degree lie in different orbits. If `U` and `U'`
are in `S g`, `g ∉ X`, and `U'` is isomorphic to `U ⊗ σ z`, then `U' = U`. -/
theorem IsRelativeModular.eq_of_iso_tensor_sigma (h : IsRelativeModular θ 𝒞 X σ A t S) {g : G}
    (hg : g ∉ X) {U U' : C} (hU : U ∈ S g) (hU' : U' ∈ S g) {z : Z} (e : U' ≅ U ⊗ σ z) :
    U' = U := by
  obtain ⟨-, -, -, -, ⟨e0⟩, -, -, -, -, -, -, -, hrep, -⟩ := h
  obtain ⟨h1, h2⟩ := hrep g hg
  exact (h2 U' (h1 U' hU').1 (h1 U' hU').2).unique
    ⟨hU', 0, ⟨(ρ_ U').symm ≪≫ whiskerLeftIso U' e0.symm⟩⟩ ⟨hU, z, ⟨e⟩⟩

/-- Property: the set of representatives of a generic degree that has a simple object is not
empty; so an empty set `S g` is excluded there. -/
theorem IsRelativeModular.nonempty_of_isSimple (h : IsRelativeModular θ 𝒞 X σ A t S) {g : G}
    (hg : g ∉ X) {V : C} (hV : 𝒞 g V) (hs : ModifiedTrace.IsSimple k V) : (S g).Nonempty := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hrep, -⟩ := h
  obtain ⟨U, ⟨hU, -⟩, -⟩ := (hrep g hg).2 V hV hs
  exact ⟨U, hU⟩

/-- Property: the simple objects of a generic degree have non-zero modified dimension on the
representatives, so the Kirby colour `Ω_g = ∑_{V ∈ S g} d(V) V` of a generic degree has the set
`S g` as support. -/
theorem IsRelativeModular.support_kirbyColour (h : IsRelativeModular θ 𝒞 X σ A t S) {g : G}
    (hg : g ∉ X) : (kirbyColour (modifiedDim A t) (S g)).support = S g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ζ, -, hζ⟩ := h
  ext U
  rw [Finsupp.mem_support_iff]
  constructor
  · intro hU
    by_contra hmem
    exact hU (kirbyColour_apply_of_not_mem _ hmem)
  · intro hU
    rw [kirbyColour_apply_of_mem _ hU]
    exact (hζ g g hg hg U hU).1

/-- Property: the trace of a relative modular category is not zero. -/
theorem IsRelativeModular.trace_ne_zero (h : IsRelativeModular θ 𝒞 X σ A t S) : t ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨⟨g, hg, V, hV, hs⟩, hss⟩, hrep, ζ, -, hζ⟩ := id h
  obtain ⟨U, hU⟩ := h.nonempty_of_isSimple hg hV hs
  obtain ⟨h1, -⟩ := hrep g hg
  have hA : A U := (hss g hg).2.2 U (h1 U hU).1 (h1 U hU).2
  intro h0
  refine (hζ g g hg hg U hU).1 ?_
  rw [modifiedDim_of_mem A t hA, h0]
  rfl

/-- Property: the twist of a relative modular category is a ribbon structure. -/
theorem IsRelativeModular.isRibbon (h : IsRelativeModular θ 𝒞 X σ A t S) :
    TensorCat.IsRibbon θ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htr, -⟩ := h
  exact htr.1

/-- Failing example: a category whose unit object is zero, such as the category with one object
and only the zero morphism, is not relative modular: the endomorphisms of the unit object of a
`k`-linear category are the scalars. -/
theorem not_isRelativeModular_of_id_unit_eq_zero (h0 : 𝟙 (𝟙_ C) = 0) :
    ¬ IsRelativeModular θ 𝒞 X σ A t S := fun h =>
  one_ne_zero (h.2.2.1.1 (by simp [h0]) : (1 : k) = 0)

/-- Property: the modularity parameter `ζ` is determined by the data. If the circle coloured by
the formal sum `∑_{W ∈ S g'} d(W) W` around `U ⊗ U^*`, for a representative `U` of a generic
degree, is `ζ / d(U)` and also `ζ' / d(U)` times evaluation followed by coevaluation, then
`ζ = ζ'`. -/
theorem IsRelativeModular.modularity_unique (h : IsRelativeModular θ 𝒞 X σ A t S) {g g' : G}
    (hg : g ∉ X) {U : C} (hU : U ∈ S g) {ζ ζ' : k}
    (h1 : ∑ W ∈ S g', modifiedDim A t W • encircle θ W (U ⊗ Uᘁ) =
      (ζ / modifiedDim A t U) • (ModifiedTrace.twistedEvaluation θ U ≫ η_ U Uᘁ))
    (h2 : ∑ W ∈ S g', modifiedDim A t W • encircle θ W (U ⊗ Uᘁ) =
      (ζ' / modifiedDim A t U) • (ModifiedTrace.twistedEvaluation θ U ≫ η_ U Uᘁ)) : ζ = ζ' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hrep, ζ₀, -, hζ⟩ := h
  have hd := (hζ g g hg hg U hU).1
  have hs := ((hrep g hg).1 U hU).2
  have hU0 : 𝟙 U ≠ 0 := fun h0 => one_ne_zero (hs.1 (by simp [h0]) : (1 : k) = 0)
  have hf := ModifiedTrace.twistedEvaluation_comp_coevaluation_ne_zero θ hU0
  have h3 : (ζ / modifiedDim A t U - ζ' / modifiedDim A t U) •
      (ModifiedTrace.twistedEvaluation θ U ≫ η_ U Uᘁ) = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · field_simp at h4
    linear_combination h4
  · exact absurd h4 hf

/-- The notion of De Renzi gives this one back: a category that is relative modular in the
sense of De Renzi is relative modular with a trace on the ideal of projective objects and
finite sets of representatives. -/
theorem IsDeRenziRelativeModular.exists_isRelativeModular
    (h : IsDeRenziRelativeModular k θ 𝒞 X σ) :
    ∃ (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
      (S : G → Finset C), IsRelativeModular θ 𝒞 X σ (isProjective C) t S := by
  classical
  obtain ⟨t, n, S, hS, ζ, ht, -, hζ, h1, h2, h3⟩ := h.exists_trace
  obtain ⟨e0⟩ := h.nonempty_unit_iso
  -- the representatives of a generic degree are distinct objects
  have hinj : ∀ g, g ∉ X → Function.Injective (S g) := by
    intro g hg i j hij
    obtain ⟨hi, hs⟩ := (h1 g hg).1 i
    have hu := (h1 g hg).2 (S g i) hi hs.1
    refine hu.unique ⟨0, ⟨(λ_ (S g i)).symm ≪≫ whiskerRightIso e0 (S g i)⟩⟩ ⟨0, ⟨?_⟩⟩
    rw [← hij]
    exact (λ_ (S g i)).symm ≪≫ whiskerRightIso e0 (S g i)
  have hd : ∀ g i, modifiedDim (isProjective C) t (S g i) = t ⟨S g i, hS g i⟩ (𝟙 (S g i)) :=
    fun g i => modifiedDim_of_mem _ _ (hS g i)
  refine ⟨t, fun g => Finset.univ.image (S g), h.grading, h.small, h.unit_simple, h.sigma_mem,
    ⟨e0.symm⟩, h.nonempty_tensor_iso, h.sigma_twist, fun z hz V hV => ⟨fun e => ?_⟩,
    h.exists_pairing, h.ribbon, ht, ⟨h.exists_generic_isSimple,
      fun g hg => ⟨(h.generic_semisimple g hg).1, (h.generic_semisimple g hg).2,
        fun V hV hs => h.projective_of_isSimple hg hV hs⟩⟩, fun g hg => ⟨?_, fun V hV hs => ?_⟩,
    ζ, hζ, fun g g' hg hg' U hU => ?_⟩
  · exact (h.sigma_free z hz V hV).2.false ((β_ (σ z) V) ≪≫ e)
  · intro U hU
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU
    exact ⟨((h1 g hg).1 i).1, ((h1 g hg).1 i).2.1⟩
  · obtain ⟨i, ⟨z, ⟨e⟩⟩, hi⟩ := (h1 g hg).2 V hV hs
    refine ⟨S g i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), z,
      ⟨e ≪≫ β_ (σ z) (S g i)⟩⟩, ?_⟩
    rintro U ⟨hU, z', ⟨e'⟩⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hU
    rw [hi j ⟨z', ⟨e' ≪≫ β_ (S g j) (σ z')⟩⟩]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU
    have hsum : ∀ f : C → (S g i ⊗ (S g i)ᘁ ⟶ S g i ⊗ (S g i)ᘁ),
        ∑ W ∈ Finset.univ.image (S g'), f W = ∑ l, f (S g' l) := fun f =>
      Finset.sum_image fun a _ b _ hab => hinj g' hg' hab
    refine ⟨?_, ?_, fun V hV hUV => ?_⟩
    · rw [hd]
      exact ((h1 g hg).1 i).2.2.2
    · rw [hsum, hd]
      simp only [hd]
      exact h2 g g' hg hg' i
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hV
      have hsum' : ∀ f : C → (S g i ⊗ (S g j)ᘁ ⟶ S g i ⊗ (S g j)ᘁ),
          ∑ W ∈ Finset.univ.image (S g'), f W = ∑ l, f (S g' l) := fun f =>
        Finset.sum_image fun a _ b _ hab => hinj g' hg' hab
      rw [hsum']
      simp only [hd]
      exact h3 g g' hg hg' i j fun hij => hUV (by rw [hij])

/-- This notion gives De Renzi's back, whatever the ideal `A` of the trace: a relative modular
category in which every object is a finite direct sum of homogeneous ones, `σ` is a monoidal
functor, some generic degree has a representative and the evaluations of the representatives are
epimorphisms is relative modular in the sense of De Renzi. The representatives are projective, the
ideal `A` contains all projective objects, and the trace restricts to them. -/
theorem IsRelativeModular.isDeRenziRelativeModular (h : IsRelativeModular θ 𝒞 X σ A t S)
    (hdec : ∀ V : C, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (b : Limits.Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (g i) (W i))
    (hσ : Nonempty (Discrete.functor σ).Monoidal) {g₀ : G} (hg₀ : g₀ ∉ X) (hne : (S g₀).Nonempty)
    (hepi : ∀ g ∉ X, ∀ U ∈ S g, Epi (ε_ U Uᘁ)) : IsDeRenziRelativeModular k θ 𝒞 X σ := by
  classical
  have hsig := h.nonempty_sigma_tensor_neg_iso
  have htr := h.isRibbon
  obtain ⟨hgr, hsm, hun, hmem, -, -, htw, hfree, hψ, hrib, ht, ⟨-, hss⟩, hrep, ζ, hζ, hmod⟩ := h
  obtain ⟨U₀, hU₀⟩ := hne
  have hU₀' := (hrep g₀ hg₀).1 U₀ hU₀
  -- the ideal contains the projective objects
  have hA : ∀ P : C, Projective P → A P := fun P hP =>
    mem_of_projective ht.2.1 ((hss g₀ hg₀).2.2 U₀ hU₀'.1 hU₀'.2) (hepi g₀ hg₀ U₀ hU₀) hP
  -- the representatives as families of projective objects, empty for the degrees in `X`
  have hfam : ∀ g, ∃ (n : ℕ) (R : Fin n → C), (∀ i, isProjective C (R i)) ∧
      (g ∉ X → Function.Injective R ∧ Finset.univ.image R = S g) := by
    intro g
    by_cases hg : g ∈ X
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun hg' => absurd hg hg'⟩
    · refine ⟨(S g).card, fun i => ((S g).equivFin.symm i : C), fun i => ?_, fun _ => ⟨?_, ?_⟩⟩
      · have h1 := (hrep g hg).1 _ ((S g).equivFin.symm i).2
        exact projective_of_semisimple hgr.eq_zero_of_ne hdec
          ⟨(hss g hg).1, (hss g hg).2.1⟩ h1.1 h1.2
      · exact Subtype.val_injective.comp (S g).equivFin.symm.injective
      · ext U
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact ((S g).equivFin.symm i).2
        · intro hU
          exact ⟨(S g).equivFin ⟨U, hU⟩, by simp⟩
  choose n R hR hR' using hfam
  have hRS : ∀ g, g ∉ X → ∀ i, R g i ∈ S g := fun g hg i => by
    rw [← (hR' g hg).2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hd : ∀ g i, t ⟨R g i, hA _ (hR g i)⟩ (𝟙 (R g i)) = modifiedDim A t (R g i) := fun g i =>
    (modifiedDim_of_mem A t (hA _ (hR g i))).symm
  have hsum : ∀ {U V : C} (g : G), g ∉ X → ∀ f : C → (U ⟶ V),
      ∑ l, f (R g l) = ∑ W ∈ S g, f W := fun g hg f => by
    rw [← (hR' g hg).2]
    exact (Finset.sum_image fun a _ b _ hab => (hR' g hg).1 hab).symm
  exact
    { small := hsm
      grading := hgr
      ribbon := hrib
      unit_simple := hun
      exists_decomposition := hdec
      monoidal := hσ
      sigma_mem := hmem
      sigma_twist := htw
      sigma_free := fun z hz V hV => by
        obtain ⟨e⟩ := hsig z
        obtain ⟨e'⟩ := hsig (-z)
        rw [neg_neg] at e'
        exact ⟨ModifiedTrace.IsSimple.tensor_of_iso k e' e hV,
          ⟨fun a => (hfree z hz V hV).false (β_ V (σ z) ≪≫ a)⟩⟩
      exists_pairing := hψ
      generic_semisimple := fun g hg => ⟨(hss g hg).1, (hss g hg).2.1⟩
      exists_generic_isSimple := ⟨g₀, hg₀, U₀, hU₀'⟩
      exists_trace := by
        refine ⟨fun P => t ⟨P.obj, hA _ P.property⟩, n, R, hR, ζ,
          ⟨hrib, ModifiedTrace.isIdeal_isProjective, fun V W f g => ht.2.2.1 ⟨_, _⟩ ⟨_, _⟩ f g,
            fun V W h f => ht.2.2.2 ⟨V.obj, _⟩ W _ f⟩, fun h0 => ?_, hζ,
          fun g hg => ⟨fun i => ⟨((hrep g hg).1 _ (hRS g hg i)).1,
            ((hrep g hg).1 _ (hRS g hg i)).2, hepi g hg _ (hRS g hg i), ?_⟩, fun V hV hs => ?_⟩,
          fun g g' hg hg' i => ?_, fun g g' hg hg' i j hij => ?_⟩
        · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((hR' g₀ hg₀).2 ▸ hU₀)
          refine (hmod g₀ g₀ hg₀ hg₀ U₀ hU₀).1 ?_
          rw [← hi, ← hd]
          exact LinearMap.congr_fun (congrFun h0 ⟨R g₀ i, hR g₀ i⟩) (𝟙 (R g₀ i))
        · rw [hd]
          exact (hmod g g hg hg _ (hRS g hg i)).1
        · obtain ⟨U, ⟨hU, z, ⟨e⟩⟩, hu⟩ := (hrep g hg).2 V hV hs
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ((hR' g hg).2 ▸ hU)
          exact ⟨i, ⟨z, ⟨e ≪≫ β_ (R g i) (σ z)⟩⟩, fun j ⟨z', ⟨e'⟩⟩ => (hR' g hg).1
            (hu _ ⟨hRS g hg j, z', ⟨e' ≪≫ β_ (σ z') (R g j)⟩⟩)⟩
        · simp only [hd]
          rw [hsum g' hg' fun W => modifiedDim A t W • encircle θ W (R g i ⊗ (R g i)ᘁ)]
          exact (hmod g g' hg hg' _ (hRS g hg i)).2.1
        · simp only [hd]
          rw [hsum g' hg' fun W => modifiedDim A t W • encircle θ W (R g i ⊗ (R g j)ᘁ)]
          exact (hmod g g' hg hg' _ (hRS g hg i)).2.2 _ (hRS g hg j)
            fun e => hij ((hR' g hg).1 e) }

end Setting

section SettingExamples

open TensorCat TensorCat.Pointed

/-- Real example with trivial groups: a modular category. The toric code, the pointed category
of the bicharacter `(-1)^(x₁ y₂)` on `ℤ/2 × ℤ/2` over the rationals, is relative modular for the
trivial grading group, the trivial periodicity group and no singular degree, with a trace on
its projective objects and a set of representatives of its simple objects. -/
theorem exists_isRelativeModular_toric :
    ∃ (t : ∀ P : (isProjective (Pointed (toricBicharacter ℚ))).FullSubcategory,
        (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ) (S : Unit → Finset (Pointed (toricBicharacter ℚ))),
      IsRelativeModular (quadraticTwist (toricBicharacter ℚ))
        (fun (g : Unit) (x : Pointed (toricBicharacter ℚ)) =>
          (0 : ZMod 2 × ZMod 2 →+ Unit) x.deg = g) ∅
        (fun z : Unit => (⟨(0 : Unit →+ ZMod 2 × ZMod 2) z⟩ : Pointed (toricBicharacter ℚ)))
        (isProjective (Pointed (toricBicharacter ℚ))) t S :=
  isRelativeModular_toric.exists_isRelativeModular

/-- Real example with a periodicity group: the toric code graded by the magnetic charge
`x₂ ∈ ℤ/2`, with the powers of the electric charge `(1, 0)` as the objects `σ z`, `z ∈ ℤ/2`, is
relative modular, with a trace on its projective objects and representatives of the orbits of
its simple objects. -/
theorem exists_isRelativeModular_toric_snd :
    ∃ (t : ∀ P : (isProjective (Pointed (toricBicharacter ℚ))).FullSubcategory,
        (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ) (S : ZMod 2 → Finset (Pointed (toricBicharacter ℚ))),
      IsRelativeModular (quadraticTwist (toricBicharacter ℚ))
        (fun (g : ZMod 2) (x : Pointed (toricBicharacter ℚ)) =>
          AddMonoidHom.snd (ZMod 2) (ZMod 2) x.deg = g) ∅
        (fun z : ZMod 2 =>
          (⟨AddMonoidHom.inl (ZMod 2) (ZMod 2) z⟩ : Pointed (toricBicharacter ℚ)))
        (isProjective (Pointed (toricBicharacter ℚ))) t S :=
  isRelativeModular_toric_snd.exists_isRelativeModular

end SettingExamples

section SettingUnrolled

open WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The class modulo `2ℤ` of `1/2 + r - 1`, the degree of the module `V_{1/2}`, is not the class
of an integer. -/
theorem IsSurgeryValue.half_degree_not_mem (r : ℕ) :
    (((1 / 2 + r - 1 : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉
      Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  refine WeightModuleB.not_mem_range_intCast fun n h => ?_
  have h1 : ((2 * (n - r + 1) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    linear_combination -2 * h
  have h2 : 2 * (n - (r : ℤ) + 1) = 1 := by exact_mod_cast h1
  omega

/-- Real example, the source's: the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, `r ≥ 3`
odd. The weight modules, with their twist and their grading by `ℂ/2ℤ`, are modular relative to
the classes of the integers and the one-dimensional modules `σ ^ z`, with the modified trace `t`
on the projective modules and, as representatives of a degree `g`, the `r` modules
`V_{s(g) + k}`, `k ∈ H_r`, of the Kirby colour of Costantino, Geer and Patureau-Mirand (`s` a
section of the degrees); the modularity parameter is `r³`. -/
theorem isRelativeModular_weightModule (hr : 2 ≤ r) (hodd : Odd r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) :
    IsRelativeModular (WeightModuleB.twist r) (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) (isProjective (WeightModuleB r)) t (fun g => kirbySet r (s g)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := relativeModular_setting (r := r)
    fun h => hodd.not_two_dvd_nat (dvd_trans (by norm_num) h)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ht.1.1, ht.1, h10,
    representatives_kirbySet hodd s hs,
    (r : ℂ) ^ 3, pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne r)),
    modularity_kirbySet hr hodd _ (fun β hβ => modifiedDim_typicalModule ht (Or.inl hβ)) s hs⟩

/-- Real example, the source's, for every `r ≥ 2` not divisible by `4`: the weight modules of
the unrolled quantum group of `sl(2)` are relative modular, with a trace on the projective
modules and sets of representatives. -/
theorem exists_isRelativeModular_weightModule (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ∃ (t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ)
      (S : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → Finset (WeightModuleB r)),
      IsRelativeModular (WeightModuleB.twist r) (hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (sigmaModule r) (isProjective (WeightModuleB r)) t S :=
  (isRelativeModular_unrolledSl2 r hr h4).exists_isRelativeModular

/-- Failing example: the representatives must be one for each orbit. For even `r` the modules
`V_α` and `V_{α + r}` differ by the module `σ`, and both are among the `r` modules
`V_{s(g) + k}`, `k ∈ H_r`; so these sets do not make the weight modules relative modular,
whatever the trace. -/
theorem not_isRelativeModular_weightModule_of_even (he : Even r)
    (t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ)
    (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ) :
    ¬ IsRelativeModular (WeightModuleB.twist r) (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) (isProjective (WeightModuleB r)) t (fun g => kirbySet r (s g)) := by
  intro h
  have hg := IsSurgeryValue.half_degree_not_mem r
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  obtain ⟨c, hc⟩ := id he
  have hrc : (r : ℂ) = 2 * c := by
    rw [hc]
    push_cast
    ring
  set α := s (((1 / 2 + r - 1 : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) with hα
  have hU : typicalModule r (α + 1 - r) ∈ kirbySet r α :=
    mem_kirbySet_iff.2 ⟨⟨0, Nat.pos_of_neZero r⟩, by simp⟩
  have hU' : typicalModule r (α + 1 - r + r) ∈ kirbySet r α := by
    refine mem_kirbySet_iff.2 ⟨⟨c, by have := Nat.pos_of_neZero r; omega⟩, ?_⟩
    congr 1
    linear_combination hrc
  obtain ⟨e⟩ := nonempty_sigmaModule_tensor_typicalModule_iso (r := r) (α + 1 - r) 1
    (β := α + 1 - r + r) (by
      rw [if_pos he]
      push_cast
      ring)
  have heq := h.eq_of_iso_tensor_sigma hg hU hU' (e.symm ≪≫ β_ _ _)
  have h2 := typicalModule_injective (NeZero.ne r) heq
  exact hr0 (by linear_combination h2)

/-- Failing example: the classes of objects must be closed under tensor products. With the
modules of the degree of the odd integers left out of their class, the weight modules are not
relative modular, whatever the trace and the representatives: the tensor square of the module
`V_{1/2}`, of degree `1/2 + r - 1`, has the degree of the odd integers. -/
theorem not_isRelativeModular_weightModule_of_degree_ne
    (t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ)
    (S : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → Finset (WeightModuleB r)) :
    ¬ IsRelativeModular (WeightModuleB.twist r)
      (fun g V => hasDegree r g V ∧ g ≠ ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) (isProjective (WeightModuleB r)) t S := by
  intro h
  have hV : hasDegree r (((1 / 2 + r - 1 : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (typicalModule r (1 / 2)) := (WeightModuleB.hasDegree_typicalModule_iff _ _).2 rfl
  have hne : (((1 / 2 + r - 1 : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun e =>
    IsSurgeryValue.half_degree_not_mem r ⟨1, by
      simp only [Int.cast_one]
      exact e.symm⟩
  refine (h.1.tensor_mem ⟨hV, hne⟩ ⟨hV, hne⟩).2 ?_
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1 - (r : ℤ), by
    rw [zsmul_eq_mul]
    push_cast
    ring⟩

/-- Failing example: the modified dimensions of the representatives must be invertible. With
the zero family in place of the modified trace the weight modules are not relative modular,
whatever the representatives. -/
theorem not_isRelativeModular_weightModule_zero
    (S : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → Finset (WeightModuleB r)) :
    ¬ IsRelativeModular (WeightModuleB.twist r) (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) (isProjective (WeightModuleB r))
      (0 : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ) S :=
  fun h => h.trace_ne_zero rfl

end SettingUnrolled

section Normalization

variable {k : Type*} [Field k]

/-! ### The normalisation factor -/

/-- Value. A link with no component has the factor `1`. -/
theorem IsSurgeryValue.normalization_of_isEmpty (Δp Δm : k) (B : Matrix (Fin 0) (Fin 0) ℤ) :
    IsSurgeryValue.normalization Δp Δm B = 1 := by
  rw [IsSurgeryValue.normalization, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]
  simp

/-- Value. A framed knot with framing `f` has the factor `Δ₊` when `f > 0`, `Δ₋` when `f < 0`
and `1` when `f = 0`: the signature of the linking matrix `(f)` is `(1, 0)`, `(0, 1)` or
`(0, 0)`. -/
theorem IsSurgeryValue.normalization_linkingMatrix_knot (Δp Δm : k)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (f : Fin 1 → ℤ) :
    IsSurgeryValue.normalization Δp Δm (L.linkingMatrix f) =
      if 0 < f 0 then Δp else if f 0 < 0 then Δm else 1 := by
  have hB : (L.linkingMatrix f).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (f 0 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Knot.Link.linkingMatrix]
  rw [IsSurgeryValue.normalization, hB, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  rcases lt_trichotomy (f 0) 0 with h | h | h
  · have h1 : ¬ (0 : ℝ) < (f 0 : ℝ) := by exact_mod_cast not_lt.2 h.le
    have h2 : (f 0 : ℝ) < 0 := by exact_mod_cast h
    simp [Fintype.card_subtype, h1, h2, not_lt.2 h.le, h]
  · simp [h]
  · have h1 : (0 : ℝ) < (f 0 : ℝ) := by exact_mod_cast h
    have h2 : ¬ (f 0 : ℝ) < 0 := by exact_mod_cast not_lt.2 h.le
    simp [Fintype.card_subtype, h1, h2, h]

/-- Value. A knot with framing `1` has the factor `Δ₊`: the signature is `(1, 0)`. -/
theorem IsSurgeryValue.normalization_one (Δp Δm : k) :
    IsSurgeryValue.normalization Δp Δm (1 : Matrix (Fin 1) (Fin 1) ℤ) = Δp := by
  have e : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (1 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [IsSurgeryValue.normalization, e, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  norm_num [Fintype.card_subtype]

/-- Value. A knot with framing `-1` has the factor `Δ₋`: the signature is `(0, 1)`. -/
theorem IsSurgeryValue.normalization_neg_one (Δp Δm : k) :
    IsSurgeryValue.normalization Δp Δm (-1 : Matrix (Fin 1) (Fin 1) ℤ) = Δm := by
  have e : (-1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (-1 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [IsSurgeryValue.normalization, e, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  norm_num [Fintype.card_subtype]

/-- Value. A knot with framing `0` has the factor `1`: the signature is `(0, 0)`. -/
theorem IsSurgeryValue.normalization_zero (Δp Δm : k) :
    IsSurgeryValue.normalization Δp Δm (0 : Matrix (Fin 1) (Fin 1) ℤ) = 1 := by
  have e : (0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (0 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [IsSurgeryValue.normalization, e, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  simp

/-- Value, a linking matrix that is not diagonal. The linking matrix `((0, 1), (1, 0))` of the
Hopf link with framings `0` has the signature `(1, 1)` and the factor `Δ₊ Δ₋`. -/
theorem IsSurgeryValue.normalization_hopf (Δp Δm : k) :
    IsSurgeryValue.normalization Δp Δm !![0, 1; 1, 0] = Δp * Δm := by
  have hH : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdet : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).det < 0 := by
    simp [Matrix.det_fin_two]
  obtain ⟨hp, hn⟩ := Matrix.posInertia_negInertia_of_card_two_of_det_neg hH (by simp) hdet
  rw [IsSurgeryValue.normalization, hp, hn, pow_one, pow_one]

end Normalization

/-- Value, the unrolled quantum group of `sl(2)`: with the constants `Δ₊`, `Δ₋` of Costantino,
Geer and Patureau-Mirand the factor is their normalisation `Δ₊^p Δ₋^s`. -/
theorem IsSurgeryValue.normalization_deltaPlus_deltaMinus (r : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) :
    IsSurgeryValue.normalization (CGP.deltaPlus r) (CGP.deltaMinus r) B =
      CGP.surgeryNormalization r B :=
  rfl

section Stabilisation

/-! ### The stabilisation coefficients -/

/-- Real example, the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`. With the twist of the
weight modules, their grading by `ℂ/2ℤ`, the classes of the integers as singular degrees, the
modified dimension of the modified trace `t` and the modules `V_{s(g) + k}`, `k ∈ H_r`, as
representatives of the degree `g` (`s` a section of the degrees), the constants `Δ₊` and `Δ₋`
of Costantino, Geer and Patureau-Mirand are the stabilisation coefficients: a circle with
framing `±1` coloured by a Kirby colour of a non-integral degree acts on a strand coloured by
any weight module `V` of that degree as `Δ_± θ_V^{∓1}`. -/
theorem IsSurgeryValue.isStabilisation_weightModule {r : ℕ} [NeZero r]
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) :
    IsSurgeryValue.IsStabilisation (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (modifiedDim (isProjective (WeightModuleB r)) t)
      (fun g => WeightModuleB.kirbySet r (s g)) (CGP.deltaPlus r) (CGP.deltaMinus r) :=
  fun g hg V hV => WeightModuleB.stabilisation_kirbySet _ CGP.ribbonSum_twist _
    (fun _ hβ => modifiedDim_typicalModule ht (Or.inl hβ)) s hs g hg V hV

/-- Property, the unrolled quantum group of `sl(2)`: the stabilisation coefficients are
determined. With the data of the weight modules, two scalars are stabilisation coefficients
exactly when they are the constants `Δ₊` and `Δ₋` of Costantino, Geer and Patureau-Mirand: the
twist of the module `V_{1/2}`, of non-integral degree, is an invertible scalar. -/
theorem IsSurgeryValue.isStabilisation_weightModule_iff {r : ℕ} [NeZero r]
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) (Δp Δm : ℂ) :
    IsSurgeryValue.IsStabilisation (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (modifiedDim (isProjective (WeightModuleB r)) t)
        (fun g => WeightModuleB.kirbySet r (s g)) Δp Δm ↔
      Δp = CGP.deltaPlus r ∧ Δm = CGP.deltaMinus r := by
  constructor
  · intro h
    have hV : WeightModuleB.hasDegree r
        (((1 / 2 + r - 1 : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (typicalModule r (1 / 2)) := (WeightModuleB.hasDegree_typicalModule_iff _ _).2 rfl
    have h1 := h _ (IsSurgeryValue.half_degree_not_mem r) _ hV
    have h2 := IsSurgeryValue.isStabilisation_weightModule ht s hs _
      (IsSurgeryValue.half_degree_not_mem r) _ hV
    exact ⟨WeightModuleB.smul_inv_app_typicalModule_injective _ CGP.ribbonSum_twist _
        (h1.1.symm.trans h2.1),
      WeightModuleB.smul_hom_app_typicalModule_injective _ CGP.ribbonSum_twist _
        (h1.2.symm.trans h2.2)⟩
  · rintro ⟨rfl, rfl⟩
    exact IsSurgeryValue.isStabilisation_weightModule ht s hs

/-- Failing example, the unrolled quantum group of `sl(2)` at `r` divisible by `4`: there the
circles coloured by Kirby colours act by zero, so two non-zero scalars are never stabilisation
coefficients. -/
theorem IsSurgeryValue.not_isStabilisation_weightModule_of_four_dvd {r : ℕ} [NeZero r]
    (h4 : 4 ∣ r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) {Δp Δm : ℂ}
    (hp : Δp ≠ 0) :
    ¬ IsSurgeryValue.IsStabilisation (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (modifiedDim (isProjective (WeightModuleB r)) t)
      (fun g => WeightModuleB.kirbySet r (s g)) Δp Δm := fun h =>
  hp (((IsSurgeryValue.isStabilisation_weightModule_iff ht s hs Δp Δm).1 h).1.trans
    (CGP.deltaPlus_of_four_dvd h4))

end Stabilisation

section FormalValue

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C]

/-! ### The renormalised invariant on formal linear combinations -/

/-- Property: with no ribbon recoloured the value is `F'(Λ) = d(P) ⟨T_P⟩`. The values on `Λ`
are the values `d(P) ⟨T_P⟩` computed on the expressions `F` in elementary graphs that present
`Λ` up to isotopy, cut on an edge coloured by a simple object `P` of `A`. -/
theorem IsSurgeryValue.isFormalValue_zero_iff (θ : 𝟭 C ≅ 𝟭 C) (A : ObjectProperty C)
    (d : C → k)
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    (κ : Fin 0 → Fin Λ.graph.ribbons) (c : Fin 0 → C →₀ k) (x : k) :
    IsSurgeryValue.IsFormalValue θ A d Λ κ c x ↔
      ∃ (F : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (P : C)
        (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
          RibbonGraphB.Boundary.empty),
        D.figure = F.figure ∧ D.IsDeformableTo Λ ∧ A P ∧ ModifiedTrace.IsSimple k P ∧
          RibbonDiagramB.IsRenormalizedValueAt θ P (d P) F x := by
  have hpi : (Fintype.piFinset fun i => (c i).support) = {fun i => i.elim0} := by
    rw [Fintype.piFinset_of_isEmpty]
    ext V
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨Λ', F, P, hrec, ⟨D, hD, hiso⟩, hA, hs, hval⟩ := hv (fun i => i.elim0)
      (by rw [hpi]; exact Finset.mem_singleton_self _)
    refine ⟨F, P, D, hD, ?_, hA, hs, ?_⟩
    · exact hiso.trans (RibbonGraphB.Diagram.isDeformableTo_of_figure_eq
        ((RibbonGraphB.Diagram.isRecolouring_zero_iff Λ Λ' κ _).1 hrec))
    · rw [hpi, Finset.sum_singleton]
      simpa using hval
  · rintro ⟨F, P, D, hD, hiso, hA, hs, hval⟩
    refine ⟨fun _ => x, fun V _ => ⟨Λ, F, P,
      (RibbonGraphB.Diagram.isRecolouring_zero_iff Λ Λ κ V).2 rfl, ⟨D, hD, hiso⟩, hA, hs, hval⟩,
      ?_⟩
    rw [hpi, Finset.sum_singleton]
    simp

/-- Value: the cutting formula `F'(Λ) = d(P) ⟨T_P⟩`. In a ribbon category, a graph `Λ` with the
figure of the closure of an expression `T` with both ends coloured by a simple object `P` of
`A`, on which the Reshetikhin–Turaev functor is `a` times the identity, has the value
`d(P) a`. -/
theorem IsSurgeryValue.isFormalValue_of_figure_eq_closure {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {A : ObjectProperty C} (d : C → k) {P : C} (hP : A P)
    (hs : ModifiedTrace.IsSimple k P)
    {T : RibbonDiagramB C (FreeMonoidalCategory.of (P, true))
      (FreeMonoidalCategory.of (P, true))}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    (hΛ : Λ.figure = T.closure.figure) {a : k} (hT : RibbonDiagramB.eval θ T = a • 𝟙 P)
    (κ : Fin 0 → Fin Λ.graph.ribbons) (c : Fin 0 → C →₀ k) :
    IsSurgeryValue.IsFormalValue θ A d Λ κ c (d P * a) :=
  (IsSurgeryValue.isFormalValue_zero_iff θ A d κ c _).2 ⟨T.closure, P, Λ, hΛ,
    Relation.EqvGen.refl _, hP, hs, hθ, hs, T, a, RibbonDiagramB.IsotopicB.refl _, hT, rfl⟩

/-- Failing example: `F'` is not defined without a simple object of `A`. If no object of `A`
is simple, a graph has no value. -/
theorem IsSurgeryValue.not_isFormalValue_of_forall_not_isSimple (θ : 𝟭 C ≅ 𝟭 C)
    {A : ObjectProperty C} (d : C → k) (hA : ∀ P, A P → ¬ ModifiedTrace.IsSimple k P)
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    (κ : Fin 0 → Fin Λ.graph.ribbons) (c : Fin 0 → C →₀ k) (x : k) :
    ¬ IsSurgeryValue.IsFormalValue θ A d Λ κ c x := by
  rw [IsSurgeryValue.isFormalValue_zero_iff]
  rintro ⟨F, P, D, -, -, hP, hs, -⟩
  exact hA P hP hs

/-- Property: colouring ribbons by formal linear combinations means taking the linear
combination of the values. The scalar `x` is a value for the combinations `c i` exactly when it
is the combination, with the products of the coefficients, of values of the graphs recoloured
by the objects of the supports. -/
theorem IsSurgeryValue.isFormalValue_iff_exists_values (θ : 𝟭 C ≅ 𝟭 C) (A : ObjectProperty C)
    (d : C → k) {n : ℕ}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    (κ : Fin n → Fin Λ.graph.ribbons) (c : Fin n → C →₀ k) (x : k) :
    IsSurgeryValue.IsFormalValue θ A d Λ κ c x ↔ ∃ y : (Fin n → C) → k,
      (∀ V ∈ Fintype.piFinset fun i => (c i).support,
        ∃ Λ' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
            RibbonGraphB.Boundary.empty,
          Λ.IsRecolouring κ V Λ' ∧ IsSurgeryValue.IsFormalValue θ A d Λ'
            (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (y V)) ∧
      x = ∑ V ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (V i)) * y V := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, fun V hV => ?_, rfl⟩
    obtain ⟨Λ', F, P, hrec, ⟨D, hD, hiso⟩, hA, hs, hval⟩ := hv V hV
    exact ⟨Λ', hrec, (IsSurgeryValue.isFormalValue_zero_iff θ A d _ _ _).2
      ⟨F, P, D, hD, hiso, hA, hs, hval⟩⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, fun V hV => ?_, rfl⟩
    obtain ⟨Λ', hrec, hval⟩ := hy V hV
    obtain ⟨F, P, D, hD, hiso, hA, hs, hval'⟩ :=
      (IsSurgeryValue.isFormalValue_zero_iff θ A d _ _ _).1 hval
    exact ⟨Λ', F, P, hrec, ⟨D, hD, hiso⟩, hA, hs, hval'⟩

/-- Value: a ribbon coloured by the zero combination. If one of the ribbons is coloured by the
formal combination `0`, the only value is `0`. -/
theorem IsSurgeryValue.isFormalValue_iff_eq_zero (θ : 𝟭 C ≅ 𝟭 C) (A : ObjectProperty C)
    (d : C → k) {n : ℕ}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    (κ : Fin n → Fin Λ.graph.ribbons) (c : Fin n → C →₀ k) {i : Fin n} (hi : c i = 0) (x : k) :
    IsSurgeryValue.IsFormalValue θ A d Λ κ c x ↔ x = 0 := by
  have hpi : (Fintype.piFinset fun i => (c i).support) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun V hV => ?_
    have h := Fintype.mem_piFinset.1 hV i
    rw [hi, Finsupp.support_zero] at h
    exact absurd h (Finset.notMem_empty _)
  constructor
  · rintro ⟨v, -, rfl⟩
    rw [hpi, Finset.sum_empty]
  · rintro rfl
    refine ⟨fun _ => 0, fun V hV => ?_, ?_⟩
    · rw [hpi] at hV
      exact absurd hV (Finset.notMem_empty _)
    · rw [hpi, Finset.sum_empty]

end FormalValue

/-- Property, the unrolled quantum group of `sl(2)`: the renormalised invariant of Costantino,
Geer and Patureau-Mirand. For `r ≥ 2`, the modified trace `t` on the projective weight modules
and its modified dimension, every value on a graph with ribbons coloured by formal linear
combinations is a value of their invariant `F'`: on a simple projective module `P` the
modified trace of `⟨T_P⟩ id_P` is `d(P) ⟨T_P⟩`. -/
theorem IsSurgeryValue.isRenormalizedValue_of_isFormalValue {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) {n : ℕ}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} {c : Fin n → WeightModuleB r →₀ ℂ} {x : ℂ}
    (h : IsSurgeryValue.IsFormalValue (WeightModuleB.twist r) (isProjective (WeightModuleB r))
      (modifiedDim (isProjective (WeightModuleB r)) t) Λ κ c x) :
    CGP.IsColouredValue r Λ κ c x := by
  obtain ⟨v, hv, rfl⟩ := h
  refine ⟨hr, v, fun V hV => ?_, rfl⟩
  obtain ⟨Λ', F, P, hrec, hD, hA, -, -, -, T, a, hiso, hT, hx⟩ := hv V hV
  refine ⟨Λ', hrec, hr, t, ht, F, hD, ht.1, P, hA, T, hiso, ?_⟩
  rw [hT, map_smul, hx, modifiedDim_of_mem _ _ hA, smul_eq_mul, mul_comm]

section General

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type*} [AddCommGroup G] {Z : Type*} [AddCommGroup Z]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {θ : 𝟭 C ≅ 𝟭 C} {𝒞 : G → ObjectProperty C} {X : Set G} {σ : Z → C}
  {A : ObjectProperty C}
  {t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {S : G → Finset C} {Δp Δm : k}

/-! ### The invariant in a graded ribbon category -/

/-- Property: a triple has a value of `N` only in a relative modular category: with the data
of the value, the category is modular relative to the grading, the singular degrees and the
periodicity group, and the stabilisation coefficients are those of its Kirby colours. -/
theorem IsSurgeryValue.isRelativeModular {T : RibbonGraphB.InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {x : k}
    (h : IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T w x) :
    IsRelativeModular θ 𝒞 X σ A t S ∧
      IsSurgeryValue.IsStabilisation θ 𝒞 X (modifiedDim A t) S Δp Δm :=
  ⟨h.1, h.2.2.2.1⟩

/-- Property: a triple with a value of `N` is compatible, with non-zero stabilisation
coefficients. The colour of every edge has the degree that the class takes on its
meridians. -/
theorem IsSurgeryValue.isCompatible {T : RibbonGraphB.InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {x : k}
    (h : IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T w x) {e : Set M} {V : C}
    (he : T.IsEdge e V) {μ : C(Circle, ↥(T.support)ᶜ)} (hμ : T.IsMeridian e μ) :
    𝒞 (singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w) V ∧ Δp ≠ 0 ∧ Δm ≠ 0 :=
  ⟨h.2.2.2.2.1 e V μ he hμ, h.2.1, h.2.2.1⟩

/-- Property: in the 3-sphere with the zero class, the values of `F'` are values of `N`. Let
the category be relative modular and `Δ₊`, `Δ₋` non-zero stabilisation coefficients.  Every
value of `F'` on a closed ribbon diagram of the cube whose colours have degree `0`, one of them
a simple object of `A`, is a value of `N` on the graph that the diagram draws in the 3-sphere:
the triple is compatible, the empty link presents it, and the normalisation is `1`. -/
theorem isSurgeryValue_sphereGraph (hC : IsRelativeModular θ 𝒞 X σ A t S) (hp : Δp ≠ 0)
    (hm : Δm ≠ 0)
    (hstab : IsSurgeryValue.IsStabilisation θ 𝒞 X (modifiedDim A t) S Δp Δm)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty)
    (hdeg : ∀ ρ, 𝒞 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, A (Λ.colouring.ribbon ρ) ∧ ModifiedTrace.IsSimple k (Λ.colouring.ribbon ρ))
    {x : k}
    (hx : IsSurgeryValue.IsFormalValue θ A (modifiedDim A t) Λ
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) x) :
    IsSurgeryValue θ 𝒞 X σ A t S Δp Δm (RibbonGraphB.sphereGraph Λ) 0 x := by
  refine ⟨hC, hp, hm, hstab, fun e V μ he hμ => ?_, 0, CGP.emptyLink, CGP.emptyTube, id, Λ,
    fun i => i.elim0, 0, x,
    CGP.isPresentationColouring_zero (CGP.isSurgeryPresentation_sphereGraph Λ _),
    fun i => i.elim0, Or.inr hΛ, ?_, ?_⟩
  · obtain ⟨ρ, rfl⟩ := he.exists_ribbon (P := RibbonGraphB.sphereDrawing Λ)
    rw [map_zero]
    exact hdeg ρ
  · rwa [Subsingleton.elim (fun i : Fin 0 => kirbyColour
      (modifiedDim A t) (S ((0 : Fin Λ.graph.ribbons → G) (i.elim0)))) fun i => i.elim0]
  · rw [IsSurgeryValue.normalization_of_isEmpty, div_one]

/-- Failing example: scalars that are not stabilisation coefficients. No triple has a value
when `Δ₊` or `Δ₋` is zero. -/
theorem not_isSurgeryValue_of_eq_zero (h0 : Δp = 0 ∨ Δm = 0) (T : RibbonGraphB.InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) (x : k) :
    ¬ IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T w x := fun h =>
  h0.elim h.2.1 h.2.2.1

/-- Failing example: the singular degrees must form a small set. With every degree singular no
triple has a value of `N`. -/
theorem not_isSurgeryValue_setUniv (T : RibbonGraphB.InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) (x : k) :
    ¬ IsSurgeryValue θ 𝒞 (Set.univ : Set G) σ A t S Δp Δm T w x := fun h =>
  not_isRelativeModular_setUniv h.1

/-- A triple with a value of `N` has a Hausdorff manifold. -/
theorem IsSurgeryValue.t2Space {T : RibbonGraphB.InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {x : k}
    (h : IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T w x) : T2Space M := by
  obtain ⟨-, -, -, -, -, n, L, Tb, φ, Λ, κ, g, v, hP, -⟩ := h
  exact hP.1.1.1

/-- A triple with a value of `N` has a compact manifold: it is obtained by surgery on the
3-sphere. -/
theorem IsSurgeryValue.compactSpace {T : RibbonGraphB.InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {x : k}
    (h : IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T w x) : CompactSpace M := by
  obtain ⟨-, -, -, -, -, n, L, Tb, φ, Λ, κ, g, v, hP, -⟩ := h
  obtain ⟨hN, -, h, r', s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := hP.1.1
  exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Failing example. A triple of Euclidean space has no value of `N`: the invariant is defined
for closed manifolds. -/
theorem not_isSurgeryValue_euclideanSpace
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (T : RibbonGraphB.InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) (x : k) :
    ¬ IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T w x := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 h.compactSpace)

/-- Real example with a surgery link: the surgery on the unknot with framing `0`. Let the
category be relative modular, `Δ₊`, `Δ₋` non-zero stabilisation coefficients and `a` a degree
outside `X`.  The round annulus of
the cube with its vertical framing, taken as the surgery link, presents the empty graph of a
closed oriented 3-manifold `M`, and `M` carries a class `ω` with the value `a` on the meridian
of the annulus.  The triple `(M, ∅, ω)` is compatible, and its linking matrix is `(0)`, of
signature `(0, 0)`: every value of `F'` on the round annulus coloured by the Kirby colour
`Ω_a` is a value of `N(M, ∅, ω)`, with no normalisation. -/
theorem exists_isSurgeryValue_roundAnnulus_link (hC : IsRelativeModular θ 𝒞 X σ A t S)
    (hp : Δp ≠ 0) (hm : Δm ≠ 0)
    (hstab : IsSurgeryValue.IsStabilisation θ 𝒞 X (modifiedDim A t) S Δp Δm) {a : G}
    (ha : a ∉ X) (Y : C) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : RibbonGraphB.InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1),
      T.support = ∅ ∧
        ∀ v : k, IsSurgeryValue.IsFormalValue θ A (modifiedDim A t)
            (RibbonGraphB.Diagram.roundAnnulus Y true) (fun _ : Fin 1 => (0 : Fin 1))
            (fun _ : Fin 1 => kirbyColour (modifiedDim A t) (S a)) v →
          IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T w v := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, hrib, hP, hw⟩ :=
    CGP.exists_isSurgeryPresentation_roundLinkTube_evalLoop Y a
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, T, w, hT, fun v hv => ?_⟩
  refine ⟨hC, hp, hm, hstab, fun e _ μ _ hμ => absurd hμ
    (RibbonGraphB.InManifold.not_isMeridian_of_strands_eq_empty hrib e μ), 1, _, _, φ, _, _,
    fun _ => a, v, ⟨hP, hw⟩, fun _ => ha, Or.inl one_ne_zero, hv, ?_⟩
  rw [IsSurgeryValue.normalization_linkingMatrix_knot,
    CGP.sphereLinkingNumber_corePair_roundLinkTube, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0),
    div_one]

/-- Property from the source: `N` is an invariant of diffeomorphism classes of triples, on the
level of its values. If `f` is an orientation-preserving diffeomorphism of triples from
`(M, T, ω)` to `(M', T', ω')`, then the values of `N(M', T', ω')` are the values of
`N(M, T, ω)`: the two triples are compatible together, and a surgery presentation of the first
through the surgery map `φ` is one of the second through `f ∘ φ`, with the same link, diagram
and induced colouring, and conversely through `f⁻¹ ∘ φ`. -/
theorem isSurgeryValue_iff_of_isTripleDiffeomorphism {M' : Type u} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {T : RibbonGraphB.InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {T' : RibbonGraphB.InManifold C o'}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1} {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'}
    (hw : CGP.IsTripleDiffeomorphism f T w T' w') (x : k) :
    IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T' w' x ↔
      IsSurgeryValue θ 𝒞 X σ A t S Δp Δm T w x := by
  constructor
  · rintro ⟨hC, hp, hm, hstab, hc, n, L, Tb, φ, Λ, κ, g, v, hP, hX, h3, hv, rfl⟩
    refine ⟨hC, hp, hm, hstab, fun e V μ he hV => ?_, n, L, Tb, fun y => f.symm (φ y), Λ, κ, g, v,
      hw.symm.isPresentationColouring hP, hX, h3, hv, rfl⟩
    obtain ⟨μ', -, hμ'⟩ := hw.symm.exists_comp_eq μ
    have hμf : ∀ z, (μ' z : M') = f (μ z) := fun z => by
      rw [hμ' z]
      exact (f.apply_symm_apply _).symm
    rw [← hw.evalLoop_eq μ μ' hμf]
    exact hc _ V μ' (hw.isEdge he) (hw.isMeridian hV μ' hμf)
  · rintro ⟨hC, hp, hm, hstab, hc, n, L, Tb, φ, Λ, κ, g, v, hP, hX, h3, hv, rfl⟩
    refine ⟨hC, hp, hm, hstab, fun e V μ' he hV => ?_, n, L, Tb, fun y => f (φ y), Λ, κ, g, v,
      hw.isPresentationColouring hP, hX, h3, hv, rfl⟩
    obtain ⟨μ, hμ, hμf⟩ := hw.exists_comp_eq μ'
    rw [hw.evalLoop_eq μ μ' hμf]
    exact hc _ V μ (hw.symm.isEdge he) (hw.symm.isMeridian hV μ hμ)

end General

section Unrolled

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-! ### The invariant of the unrolled quantum group of `sl(2)` -/

/-- The source's notion for the unrolled quantum group of `sl(2)` is given back. Take the
weight modules at `q = e^{iπ/r}`, `r ≥ 2`, with their twist and their grading by `ℂ/2ℤ`, the
classes of the integers as singular degrees, the modified trace `t` on the projective modules,
the modules `V_{s(g) + k}`, `k ∈ H_r`, as representatives of the degree `g` (`s` a section of
the degrees) and the constants `Δ₊`, `Δ₋` of Costantino, Geer and Patureau-Mirand.  Then every
value of `N(M, T, ω)` is a value of their invariant `N_r(M, T, ω)`: the Kirby colours are
their `Ω_α`, `F'` is their renormalised invariant, and `r` is not divisible by `4` because
`Δ₊` is not zero. -/
theorem IsSurgeryValue.isSurgeryValue_weightModule {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g)
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) (isProjective (WeightModuleB r)) t
      (fun g => WeightModuleB.kirbySet r (s g))
      (CGP.deltaPlus r) (CGP.deltaMinus r) T w x) :
    CGP.IsSurgeryValue r T w x := by
  obtain ⟨-, hp, -, -, hc, n, L, Tb, φ, Λ, κ, g, v, hP, hX, h3, hv, rfl⟩ := h
  have h4 : ¬ 4 ∣ r := fun h4 => hp (CGP.deltaPlus_of_four_dvd h4)
  have hα : ∀ i, ∀ m : ℤ, s (g (κ i)) ≠ m := fun i =>
    WeightModuleB.ne_intCast_of_not_mem_range (by rw [hs]; exact hX i)
  have hcol : (fun i => kirbyColour
      (modifiedDim (isProjective (WeightModuleB r)) t)
      (WeightModuleB.kirbySet r (s (g (κ i))))) = fun i => CGP.kirbyColor r (s (g (κ i))) :=
    funext fun i => kirbyColour_kirbySet ht (hα i)
  rw [hcol] at hv
  refine ⟨h4, fun e X he μ hμ => hc e X μ he hμ, n, L, Tb, φ, Λ, κ, g, fun i => s (g (κ i)), v, ⟨hP, ?_⟩, fun i => hs _,
    IsSurgeryValue.isRenormalizedValue_of_isFormalValue hr ht hv, rfl⟩
  by_cases hn : n = 0
  · obtain ⟨ρ, hA, -⟩ := h3.resolve_left (not_not.2 hn)
    exact Or.inr ⟨hn, ρ, hA⟩
  · exact Or.inl ⟨hn, fun i m hm => hX i ⟨m, hm.symm⟩⟩

/-- Real example, for odd `r ≥ 3`. The unknot of the 3-sphere with framing `0`, coloured by a
typical module `V_α` of the unrolled quantum group of `sl(2)`, `α` an integer multiple of `r`,
that is homogeneous of degree `0` (so `α` is an even multiple of `r`), with the zero class, is
a compatible triple; the empty link presents it, and the modified dimension `d(α)` is a value
of `N`. -/
theorem isSurgeryValue_unknot {r : ℕ} [NeZero r] (hr : 2 ≤ r) (hodd : Odd r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) {α : ℂ}
    (hα : ∃ n : ℤ, α = n * r) (hdeg : WeightModuleB.hasDegree r 0 (typicalModule r α)) :
    ∃ Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty,
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))) ∧
      IsSurgeryValue (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (sigmaModule r) (isProjective (WeightModuleB r)) t
        (fun g => WeightModuleB.kirbySet r (s g))
        (CGP.deltaPlus r) (CGP.deltaMinus r) (RibbonGraphB.sphereGraph Λ) 0
        (CGP.modifiedDim r α) := by
  obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn_closure_id (typicalModule r α)
  refine ⟨Λ, hΛ, ?_⟩
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule r α) (typicalModule r α) true)))
  have hP := WeightModuleB.projective_typicalModule (Or.inr hα)
  have hv := IsSurgeryValue.isFormalValue_of_figure_eq_closure
    (WeightModuleB.isRibbon_of_ribbonSum _ CGP.ribbonSum_twist)
    (modifiedDim (isProjective (WeightModuleB r)) t) hP
    (WeightModuleB.isSimple_typicalModule α) hΛ (a := 1) (by rw [one_smul]; rfl)
    (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)
  rw [mul_one, modifiedDim_typicalModule ht (Or.inr hα)] at hv
  have h4 : ¬ 4 ∣ r := fun h => hodd.not_two_dvd_nat (dvd_trans (by norm_num) h)
  exact isSurgeryValue_sphereGraph (isRelativeModular_weightModule hr hodd ht s hs)
    (CGP.deltaPlus_ne_zero_of_not_four_dvd h4) (CGP.deltaMinus_ne_zero_of_not_four_dvd h4)
    (IsSurgeryValue.isStabilisation_weightModule ht s hs) Λ (fun ρ => (hcol ρ).symm ▸ hdeg)
    ⟨ρ, (hcol ρ).symm ▸ hP, (hcol ρ).symm ▸ WeightModuleB.isSimple_typicalModule α⟩ hv

/-- Real example, a compatible triple with the value `1`. For odd `r ≥ 3` the module `V_0` of
the unrolled quantum group of `sl(2)` is homogeneous of degree `0`, so the unknot of the
3-sphere coloured by `V_0`, with framing `0` and the zero class, is a compatible triple; the
empty link presents it, and `1 = d(0)` is a value of `N`. -/
theorem isSurgeryValue_unknot_zero {r : ℕ} [NeZero r] (hr : 2 ≤ r) (hodd : Odd r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) :
    ∃ Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty,
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r 0, true)))) ∧
      IsSurgeryValue (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (sigmaModule r) (isProjective (WeightModuleB r)) t
        (fun g => WeightModuleB.kirbySet r (s g))
        (CGP.deltaPlus r) (CGP.deltaMinus r) (RibbonGraphB.sphereGraph Λ) 0 1 := by
  obtain ⟨Λ, hΛ, hv⟩ := isSurgeryValue_unknot (r := r) hr hodd ht s hs (α := 0) ⟨0, by simp⟩
    (hasDegree_zero_typicalModule_zero hodd)
  have h1 : CGP.modifiedDim r 0 = 1 := by
    have h : CGP.modifiedDim r 0 = (-1) ^ (r - 1) := CGP.ModifiedDim.zero r
    obtain ⟨m, hm⟩ := hodd
    rw [h, hm, Nat.add_sub_cancel, pow_mul]
    norm_num
  rw [h1] at hv
  exact ⟨Λ, hΛ, hv⟩

/-- Real example, with nothing assumed. For odd `r` the unrolled quantum group of `sl(2)` has a
modified trace `t` on its projective modules and its degrees have a section `s`; with these,
the unknot of the 3-sphere coloured by `V_0`, with framing `0` and the zero class, is drawn by
a diagram and has the value `1` of `N`. -/
theorem exists_isSurgeryValue_unknot_zero {r : ℕ} [NeZero r] (hr : 2 ≤ r) (hodd : Odd r) :
    ∃ (t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ)
      (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
      (Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty),
      CGP.IsModifiedTrace r t ∧ (∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) ∧
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r 0, true)))) ∧
      IsSurgeryValue (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (sigmaModule r) (isProjective (WeightModuleB r)) t
        (fun g => WeightModuleB.kirbySet r (s g))
        (CGP.deltaPlus r) (CGP.deltaMinus r) (RibbonGraphB.sphereGraph Λ) 0 1 := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have hs : ∀ g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      ((Quotient.out g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g :=
    fun g => QuotientAddGroup.out_eq' g
  obtain ⟨Λ, hΛ, hv⟩ := isSurgeryValue_unknot_zero hr hodd ht (fun g => Quotient.out g) hs
  exact ⟨t, fun g => Quotient.out g, Λ, ht, hs, hΛ, hv⟩

/-- Property, the unrolled quantum group of `sl(2)`: the stabilisation coefficients are not a
choice. With the data of the weight modules, a triple has a value of `N` only for the constants
`Δ₊` and `Δ₋` of Costantino, Geer and Patureau-Mirand. -/
theorem IsSurgeryValue.eq_deltaPlus_deltaMinus {r : ℕ} [NeZero r]
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) {Δp Δm : ℂ}
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) (isProjective (WeightModuleB r)) t
      (fun g => WeightModuleB.kirbySet r (s g)) Δp Δm T w x) :
    Δp = CGP.deltaPlus r ∧ Δm = CGP.deltaMinus r :=
  (IsSurgeryValue.isStabilisation_weightModule_iff ht s hs Δp Δm).1 h.2.2.2.1

/-- Failing example, the unrolled quantum group of `sl(2)` at `r` divisible by `4`: no triple
has a value of `N`, whatever the scalars `Δ₊`, `Δ₋`: there the circles coloured by Kirby colours
act by zero, and the stabilisation coefficients must not vanish. -/
theorem not_isSurgeryValue_weightModule_of_four_dvd {r : ℕ} [NeZero r] (h4 : 4 ∣ r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ)
    (hs : ∀ g, ((s g : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) (Δp Δm : ℂ)
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    ¬ IsSurgeryValue (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) (isProjective (WeightModuleB r)) t
      (fun g => WeightModuleB.kirbySet r (s g)) Δp Δm T w x :=
  fun h =>
    IsSurgeryValue.not_isStabilisation_weightModule_of_four_dvd h4 ht s hs h.2.1 h.2.2.2.1

/-- Failing example: a triple that is not compatible has no value of `N`. For `α` not an
integer the module `V_α` of the unrolled quantum group of `sl(2)` is not homogeneous of degree
`0`; so the unknot of the 3-sphere coloured `V_α`, with the zero class, has no value of `N`,
whichever diagram draws it. -/
theorem not_isSurgeryValue_unknot_of_not_integer {r : ℕ} [NeZero r]
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (hΛ : Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
      (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true))))) (x : ℂ) :
    ¬ IsSurgeryValue (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) (isProjective (WeightModuleB r)) t
      (fun g => WeightModuleB.kirbySet r (s g))
      (CGP.deltaPlus r) (CGP.deltaMinus r) (RibbonGraphB.sphereGraph Λ) 0 x := by
  intro h
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hcol : Λ.colouring.ribbon ρ = typicalModule r α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule r α) (typicalModule r α) true))) ρ
  obtain ⟨μ, hμ⟩ := (RibbonGraphB.sphereDrawing Λ).exists_isMeridian ρ
  have h0 : WeightModuleB.hasDegree r (singularCohomologyB.evalLoop ℤ _
      (FundamentalGroup.circleLoop μ) 0) (Λ.colouring.ribbon ρ) := (h.isCompatible ((RibbonGraphB.sphereDrawing Λ).isEdge ρ) hμ).1
  rw [map_zero, hcol, hasDegree_typicalModule_iff] at h0
  obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0.symm
  refine hα (2 * m - r + 1) ?_
  have hm' : (m : ℂ) * 2 = α + r - 1 := by simpa using hm
  push_cast
  linear_combination -hm'

end Unrolled

end RelativeModular

namespace ComplementaryLemmas.SurgeryInvariant

open CategoryTheory MonoidalCategory RelativeModular TensorCat TensorCat.Pointed

/-! ### Degrees with simple objects -/

section General

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type*} [AddCommGroup G] {Z : Type*} [AddCommGroup Z]
  {θ : 𝟭 C ≅ 𝟭 C} {𝒞 : G → ObjectProperty C} {X : Set G} {σ : Z → C} {A : ObjectProperty C}
  {t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {S : G → Finset C}

/-- Property: no Kirby colour of a relative modular category is an empty sum. Some degree outside
`X` has a simple object, and so a representative `U`; for `g ∉ X` the circle coloured by the Kirby
colour of degree `g` around `U ⊗ U^*` is not zero, so `S g` is not empty. -/
theorem nonempty_representatives (h : IsRelativeModular θ 𝒞 X σ A t S) {g : G} (hg : g ∉ X) :
    (S g).Nonempty := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨⟨g₀, hg₀, V, hV, hs⟩, -⟩, hrep, ζ, hζ0, hζ⟩ := id h
  obtain ⟨U, hU⟩ := h.nonempty_of_isSimple hg₀ hV hs
  obtain ⟨hd, h1, -⟩ := hζ g₀ g hg₀ hg U hU
  have hU0 : 𝟙 U ≠ 0 := fun h0 =>
    one_ne_zero (((hrep g₀ hg₀).1 U hU).2.1 (by simp [h0]) : (1 : k) = 0)
  refine Finset.nonempty_iff_ne_empty.2 fun he => smul_ne_zero (div_ne_zero hζ0 hd)
    (ModifiedTrace.twistedEvaluation_comp_coevaluation_ne_zero θ hU0) ?_
  rw [← h1, he, Finset.sum_empty]

/-- Property: the stabilisation coefficients of a relative modular category are determined, by
their action on a simple object of a degree outside `X`. -/
theorem isStabilisation_unique (h : IsRelativeModular θ 𝒞 X σ A t S) {d : C → k} {Δp Δm Δp' Δm' : k}
    (h1 : IsSurgeryValue.IsStabilisation θ 𝒞 X d S Δp Δm)
    (h2 : IsSurgeryValue.IsStabilisation θ 𝒞 X d S Δp' Δm') : Δp = Δp' ∧ Δm = Δm' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨⟨g, hg, V, hV, hs⟩, -⟩, -⟩ := h
  have key {a b : k} {f f' : V ⟶ V} (hf : f ≫ f' = 𝟙 V) (hab : a • f = b • f) : a = b := by
    have h3 := congrArg (· ≫ f') hab
    simp only [Linear.smul_comp, hf] at h3
    exact hs.1 h3
  exact ⟨key (θ.inv_hom_id_app V) ((h1 g hg V hV).1.symm.trans (h2 g hg V hV).1),
    key (θ.hom_inv_id_app V) ((h1 g hg V hV).2.symm.trans (h2 g hg V hV).2)⟩

end General

/-- Failing example, a symmetric category. The lines graded by `ℤ/2` with the trivial braiding, the
irreducible representations of a group of order two, are not relative modular for the trivial
periodicity group when all of them are put in degree `0`, whatever the group of degrees, the
singular degrees, the trace and the representatives. -/
theorem not_isRelativeModular_line {G : Type*} [AddCommGroup G] (X : Set G)
    (A : ObjectProperty (Pointed (trivialBicharacter ℚ (ZMod 2))))
    (t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ)
    (S : G → Finset (Pointed (trivialBicharacter ℚ (ZMod 2)))) :
    ¬ IsRelativeModular (quadraticTwist (trivialBicharacter ℚ (ZMod 2))) (fun g _ => g = 0) X
      (fun _ : Unit => 𝟙_ (Pointed (trivialBicharacter ℚ (ZMod 2)))) A t S := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨⟨_, h0, -, rfl, -⟩, -⟩, hrep, ζ, hζ0, hζ⟩ := h
  have hU (x : ZMod 2) : (⟨x⟩ : Pointed (trivialBicharacter ℚ (ZMod 2))) ∈ S 0 := by
    obtain ⟨U, ⟨hU, _, ⟨e⟩⟩, -⟩ := (hrep 0 h0).2 ⟨x⟩ rfl (isSimple _)
    have hx : x = U.deg + 0 := deg_eq_of_iso e
    rw [add_zero] at hx
    exact hx ▸ hU
  have hsum (x : Pointed (trivialBicharacter ℚ (ZMod 2))) :
      scalar (∑ W ∈ S 0, modifiedDim A t W • encircle (quadraticTwist _) W x) =
        ∑ W ∈ S 0, modifiedDim A t W := by
    rw [scalar_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [scalar_smul, encircle, scalar_rightPartialTrace_quadraticTwist, scalar_comp,
      scalar_braiding_hom, scalar_braiding_hom]
    exact (congrArg (modifiedDim A t W * ·) (one_mul 1)).trans (mul_one _)
  obtain ⟨hd, h1, h2⟩ := hζ 0 0 h0 h0 ⟨0⟩ (hU 0)
  have h3 := (hsum _).symm.trans (congrArg scalar (h2 ⟨1⟩ (hU 1) fun e =>
    zero_ne_one (congrArg Pointed.deg e)))
  have h4 := (hsum _).symm.trans (congrArg scalar h1)
  rw [scalar_smul, scalar_comp, scalar_twistedEvaluation_quadraticTwist, scalar_coevaluation,
    h3, scalar_zero, smul_eq_mul, mul_one, mul_one] at h4
  exact div_ne_zero hζ0 hd h4.symm

end ComplementaryLemmas.SurgeryInvariant
