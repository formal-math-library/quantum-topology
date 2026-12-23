/-
Categories whose identity is a finite sum of functors through finite semisimple categories.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.OfGenerators
import Canon.Other.Proofs.Lemmas.Category.Split.Abelian

/-!
# Splittings of the identity through finite semisimple categories

Let finitely many cocontinuous functors `f i : M ⥤ D` and `g i : D ⥤ M`, with `D` the
ind-completion of a finite semisimple category, have natural `a i : 𝟭 ⟶ f i ⋙ g i` and
`b i : f i ⋙ g i ⟶ 𝟭` with the identity as the sum of the `a i ≫ b i`. Then every morphism of `M`
has a generalised inverse, so `M` is abelian, and compact objects have finite-dimensional spaces
of morphisms. If the `g i` preserve compact objects, `M` is finite semisimple.

* `BraidedDualizability.FFT.exists_generalisedInverse_of_splitting`: generalised inverses.
* `BraidedDualizability.FFT.isFiniteSemisimple_of_splitting`: semisimplicity.
-/

universe u

namespace BraidedDualizability.FFT

open CategoryTheory Limits

variable (k : Type u) [Field k] {D : Type (u + 1)} [Category.{u} D] [Abelian D] [Linear k D]
  [Canon.IsIndFiniteSemisimple k D]

include k in
/-- In the ind-completion of a finite semisimple category every morphism has a generalised
inverse. -/
theorem exists_generalisedInverse_of_ind {x y : D} (t : x ⟶ y) : ∃ g, t ≫ g ≫ t = t := by
  have := Canon.IsIndFiniteSemisimple.projective k (Abelian.image t)
  obtain ⟨r, hr⟩ := Canon.IsIndFiniteSemisimple.exists_retraction_of_mono k (Abelian.image.ι t)
  refine ⟨r ≫ Projective.factorThru (𝟙 _) (Abelian.factorThruImage t), ?_⟩
  have ht := Abelian.image.fac t
  calc t ≫ (r ≫ Projective.factorThru (𝟙 _) (Abelian.factorThruImage t)) ≫ t
      = (Abelian.factorThruImage t ≫ Abelian.image.ι t) ≫
          (r ≫ Projective.factorThru (𝟙 _) (Abelian.factorThruImage t)) ≫
            Abelian.factorThruImage t ≫ Abelian.image.ι t := by rw [ht]
    _ = t := by
        simp only [Category.assoc]
        rw [reassoc_of% hr, Projective.factorThru_comp_assoc, Category.id_comp, ht]

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] {ι : Type} [Fintype ι]
  (f : ι → M ⥤ D) (g : ι → D ⥤ M) [∀ i, (g i).Additive]
  (a : ∀ i, 𝟭 M ⟶ f i ⋙ g i) (b : ∀ i, f i ⋙ g i ⟶ 𝟭 M)
  (hab : ∀ x, ∑ i, (a i).app x ≫ (b i).app x = 𝟙 x)

include hab

omit [Abelian D] [∀ i, (g i).Additive] in
/-- A morphism is the sum of its images under the splitting. -/
theorem eq_sum_of_splitting {x y : M} (t : x ⟶ y) :
    t = ∑ i, (a i).app x ≫ (g i).map ((f i).map t) ≫ (b i).app y := by
  calc t = t ≫ ∑ i, (a i).app y ≫ (b i).app y := by rw [hab, Category.comp_id]
    _ = _ := by
      rw [Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun i _ => (a i).naturality_assoc t _

include k in
omit [∀ i, (g i).Additive] in
/-- Every morphism of `M` has a generalised inverse. -/
theorem exists_generalisedInverse_of_splitting {x y : M} (t : x ⟶ y) :
    ∃ s, t ≫ s ≫ t = t := by
  choose s hs using fun i => exists_generalisedInverse_of_ind k ((f i).map t)
  refine ⟨∑ i, (a i).app y ≫ (g i).map (s i) ≫ (b i).app x, ?_⟩
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (eq_sum_of_splitting f g a b hab t).symm
  have ha : t ≫ (a i).app y = (a i).app x ≫ (g i).map ((f i).map t) := (a i).naturality t
  have hb : (b i).app x ≫ t = (g i).map ((f i).map t) ≫ (b i).app y :=
    ((b i).naturality t).symm
  simp only [Category.assoc]
  rw [reassoc_of% ha, hb, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hs]

variable [HasColimitsOfSize.{u, u} M]

include k in
omit [∀ i, (g i).Additive] in
/-- `M` is abelian. -/
theorem isAbelianCategory_of_splitting : Canon.IsAbelianCategory M := by
  have : HasColimitsOfSize.{0, 0} M := hasSmallestColimitsOfHasColimits M
  have : HasFiniteBiproducts M := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : IsIdempotentComplete M := PrTensorLemmas.isIdempotentComplete_of_hasColimits
  let A : Abelian M := Canon.abelianOfGeneralisedInverse _ fun t =>
    exists_generalisedInverse_of_splitting k f g a b hab t
  exact { toIsNormalMonoCategory := A.toIsNormalMonoCategory
          toIsNormalEpiCategory := A.toIsNormalEpiCategory
          hasFiniteProducts := inferInstance
          hasKernels := inferInstance
          hasCokernels := inferInstance }

variable [∀ i, PreservesColimitsOfSize.{u, u} (g i)]

omit hab [Fintype ι] in
include k in
/-- A morphism from a compact object into a value of `g i` factors through finitely many simple
summands. -/
theorem exists_cut (i : ι) {G : M} [IsFinitelyPresentable.{u} G] (x : D)
    (h : G ⟶ (g i).obj x) : ∃ (m : ℕ) (S : Fin m → D) (p : ∀ j, x ⟶ S j) (q : ∀ j, S j ⟶ x),
      (∀ j, Simple (S j)) ∧ h ≫ (g i).map (∑ j, p j ≫ q j) = h := by
  classical
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := D)
  have : HasColimitsOfSize.{0, 0} M := hasSmallestColimitsOfHasColimits M
  obtain ⟨J, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ :=
    Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) x
  let hG : IsColimit (Cofan.mk ((g i).obj c.pt) fun j => (g i).map (c.inj j)) :=
    isColimitCofanMkObjOfIsColimit (g i) S c.inj
      (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _)))
  obtain ⟨s, hs⟩ := Canon.exists_finset_eq_sum_cofanProj hG (h ≫ (g i).map e.inv)
  have hproj : ∀ j, Canon.cofanProj hG j = (g i).map (Canon.cofanProj hc j) := fun j =>
    Cofan.IsColimit.hom_ext hG _ _ fun j' => by
      by_cases hj : j' = j
      · subst hj
        refine (Canon.inj_cofanProj_self hG _).trans ?_
        change 𝟙 _ = (g i).map (c.inj j') ≫ (g i).map _
        rw [← Functor.map_comp, Canon.inj_cofanProj_self]
        exact ((g i).map_id _).symm
      · refine (Canon.inj_cofanProj_ne hG hj).trans ?_
        change 0 = (g i).map (c.inj j') ≫ (g i).map _
        rw [← Functor.map_comp, Canon.inj_cofanProj_ne hc hj, Functor.map_zero]
  refine ⟨s.card, fun j => S (s.equivFin.symm j).1,
    fun j => e.inv ≫ Canon.cofanProj hc _, fun j => c.inj _ ≫ e.hom, fun j => hS _, ?_⟩
  rw [Equiv.sum_comp s.equivFin.symm
    (fun j : s => (e.inv ≫ Canon.cofanProj hc j.1) ≫ c.inj j.1 ≫ e.hom),
    Finset.sum_coe_sort s fun j => (e.inv ≫ Canon.cofanProj hc j) ≫ c.inj j ≫ e.hom,
    Functor.map_sum, Preadditive.comp_sum]
  have h' : h = (h ≫ (g i).map e.inv) ≫ (g i).map e.hom := by simp [← Functor.map_comp]
  conv_rhs => rw [h']; erw [hs]
  erw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hproj]
  simp only [Functor.map_comp, Category.assoc]
  rfl

variable [Linear k M] [∀ i, (g i).Linear k]

/-- Compact objects of `M` have finite-dimensional spaces of morphisms. -/
theorem finite_hom_of_splitting (G G' : M) [IsFinitelyPresentable.{u} G]
    [IsFinitelyPresentable.{u} G'] : Module.Finite k (G ⟶ G') := by
  choose m S p q hS hq using fun i => exists_cut k g i _ ((a i).app G)
  choose m' S' p' q' hS' hq' using fun i => exists_cut k g i _ ((a i).app G')
  let φ (i : ι) (j : Fin (m i)) (j' : Fin (m' i)) : (S i j ⟶ S' i j') →ₗ[k] (G ⟶ G') :=
    { toFun := fun z => (a i).app G ≫ (g i).map (p i j ≫ z ≫ q' i j') ≫ (b i).app G'
      map_add' := fun z z' => by
        simp [Preadditive.comp_add, Preadditive.add_comp, Functor.map_add]
      map_smul' := fun r z => by simp [Functor.map_smul] }
  let Φ : (∀ i (j : Fin (m i)) (j' : Fin (m' i)), S i j ⟶ S' i j') →ₗ[k] (G ⟶ G') :=
    { toFun := fun z => ∑ i, ∑ j, ∑ j', φ i j j' (z i j j')
      map_add' := fun z z' => by simp [Finset.sum_add_distrib]
      map_smul' := fun r z => by simp [Finset.smul_sum] }
  have := fun i j j' => Canon.IsIndFiniteSemisimple.finiteDimensional_hom (k := k) _ _
    (hS i j) (hS' i j')
  refine Module.Finite.of_surjective Φ fun l => ⟨fun i j j' => q i j ≫ (f i).map l ≫ p' i j', ?_⟩
  conv_rhs => rw [eq_sum_of_splitting f g a b hab l]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : l ≫ (a i).app G' = (a i).app G ≫ (g i).map ((f i).map l) := (a i).naturality l
  calc ∑ j, ∑ j', φ i j j' (q i j ≫ (f i).map l ≫ p' i j')
      = ((a i).app G ≫ (g i).map (∑ j, p i j ≫ q i j)) ≫ (g i).map ((f i).map l) ≫
          (g i).map (∑ j', p' i j' ≫ q' i j') ≫ (b i).app G' := by
        simp [φ, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_comm
    _ = ((a i).app G ≫ (g i).map ((f i).map l)) ≫
          (g i).map (∑ j', p' i j' ≫ q' i j') ≫ (b i).app G' := by
        rw [hq i]; simp only [Category.assoc]
    _ = l ≫ (a i).app G' ≫ (b i).app G' := by
        rw [← hl, Category.assoc]
        exact congrArg (fun t => l ≫ t) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (b i).app G') (hq' i)))
    _ = _ := by rw [reassoc_of% hl]

/-- If the functors `g i` send compact objects to compact ones, `M` is finite semisimple. -/
theorem isFiniteSemisimple_of_splitting
    (hg : ∀ i, Canon.IsCompactPreserving (g i)) : PrTensor.IsFiniteSemisimple k M := by
  classical
  have hA := isAbelianCategory_of_splitting k f g a b hab
  refine Closure.isFiniteSemisimple_of_ind ⟨hA, ?_⟩
  let _ := hA.abelian
  have hsc := Canon.IsIndFiniteSemisimple.finite_simpleClass (k := k) (M := D)
  have hc : ∀ c : Canon.SimpleClass D, IsFinitelyPresentable.{u} c.rep := fun c =>
    Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ inferInstance
  refine Canon.isIndFiniteSemisimple_of_generators k
    (fun j : ι × Canon.SimpleClass D => (g j.1).obj j.2.rep) (fun j => hg _ _ (hc _))
    (fun j j' => ?_) (fun {x y} t ht => ?_)
    (fun t => exists_generalisedInverse_of_splitting k f g a b hab t)
  · have := hg j.1 _ (hc j.2)
    have := hg j'.1 _ (hc j'.2)
    exact finite_hom_of_splitting k f g a b hab _ _
  by_contra hall
  push Not at hall
  refine ht ((eq_sum_of_splitting f g a b hab t).trans (Finset.sum_eq_zero fun i _ => ?_))
  obtain ⟨J, S, c, hS, ⟨hcl⟩, ⟨e⟩⟩ :=
    Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) ((f i).obj x)
  have h0 : (g i).map e.hom ≫ (g i).map ((f i).map t) ≫ (b i).app y = 0 :=
    Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (g i) S c.inj
      (IsColimit.ofIsoColimit hcl (Cofan.ext (Iso.refl _)))) _ _ fun j => by
      have := hS j
      obtain ⟨r⟩ := Canon.IsIndFiniteSemisimple.nonempty_iso_rep (S j)
      have h := hall (i, Canon.SimpleClass.mk (S j))
        ((g i).map (r.hom ≫ c.inj j ≫ e.hom) ≫ (b i).app x)
      rw [Category.assoc,
        show (b i).app x ≫ t = (g i).map ((f i).map t) ≫ (b i).app y from
          ((b i).naturality t).symm, Functor.map_comp, Category.assoc,
        Functor.map_comp, Category.assoc] at h
      refine ((cancel_epi ((g i).map r.hom)).1 (h.trans comp_zero.symm)).trans ?_
      rw [comp_zero]
  have hft : (g i).map ((f i).map t) ≫ (b i).app y = 0 :=
    (cancel_epi ((g i).map e.hom)).1 (h0.trans comp_zero.symm)
  rw [hft, comp_zero]

end BraidedDualizability.FFT
