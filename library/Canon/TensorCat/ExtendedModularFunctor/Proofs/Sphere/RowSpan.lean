/-
Upper bounds for the spaces of spheres with a row of points.
-/
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Substitution
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory

/-!
# Spheres with a row are spanned by dual families

The identity of a sphere with a row decomposes through the empty surface by dual families of
morphisms between the unit and the row, so the space of the sphere has at most the dimension of
the morphisms from the unit into the row.

## Main results

* `BordismPresentation.ModularFunctor.GraphTheory.finrank_le_of_decomposition`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.finrank_sphere_le`.
-/

open scoped ContDiff
open Set CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning DGGPR.Universal TensorCat
open BordismB AlgebraicTopology

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

namespace GraphTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (Th : GraphTheory C) {X Y : Cob (cobordismLaws C)}

/-- The value is multiplicative. -/
theorem value_comp (f g : 𝟙_ (Cob (cobordismLaws C)) ⟶ 𝟙_ (Cob (cobordismLaws C))) :
    Th.value (f ≫ g) = Th.value f * Th.value g := by
  have hne : (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (congrArg (fun φ : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _ => φ (1 : ℂ)) h)
  refine smul_left_injective ℂ hne ?_
  show Th.value (f ≫ g) • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = (Th.value f * Th.value g) • _
  rw [← Th.map_closed, Functor.map_comp, mul_smul,
    show Th.monoidal.εIso.hom ≫ (Th.functor.map f ≫ Th.functor.map g) ≫ Th.monoidal.εIso.inv =
      (Th.monoidal.εIso.hom ≫ Th.functor.map f ≫ Th.monoidal.εIso.inv) ≫
        (Th.monoidal.εIso.hom ≫ Th.functor.map g ≫ Th.monoidal.εIso.inv) by simp,
    Th.map_closed, Th.map_closed, Linear.smul_comp, Category.id_comp]

/-- **A decomposition of the identity through the unit bounds the space.** -/
theorem finrank_le_of_decomposition {n : ℕ} {f : Fin n → (X ⟶ 𝟙_ (Cob (cobordismLaws C)))}
    {G : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ X)} {c : Fin n → ℂ}
    (h : IsUnitDecomposition Th.value f G c) : Module.finrank ℂ (Th.functor.obj X) ≤ n := by
  set p := Submodule.span ℂ (range fun a => Th.vector (G a)) with hp
  have key : ∀ x : 𝟙_ (Cob (cobordismLaws C)) ⟶ X,
      Th.vector x = ∑ a, (c a * Th.value (x ≫ f a)) • Th.vector (G a) := fun x => by
    refine sub_eq_zero.1 (Th.separates X _ fun g => ?_)
    simp only [map_sub, map_sum, map_smul, Th.map_vector, Th.vector_closed, smul_smul,
      ← Finset.sum_smul, ← sub_smul]
    have e := h (𝟙_ _) (x ≫ (ρ_ X).inv) ((ρ_ X).hom ≫ g)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, rightUnitor_naturality_assoc] at e
    refine (smul_eq_zero_of_left ?_ _)
    rw [e, sub_eq_zero]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, ← Th.value_comp, Category.assoc]
  have htop : p = ⊤ := by
    rw [eq_top_iff, ← Th.span X, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    show Th.vector x ∈ p
    rw [key x]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self a))
  have := (finrank_range_le_card (R := ℂ) fun a => Th.vector (G a)).trans (Fintype.card_fin n).le
  rwa [Set.finrank, ← hp, htop, finrank_top] at this

/-- Isomorphic objects have spaces of one dimension. -/
theorem finrank_obj_congr (e : X ≅ Y) :
    Module.finrank ℂ (Th.functor.obj X) = Module.finrank ℂ (Th.functor.obj Y) :=
  (FGModuleCat.isoToLinearEquiv (Th.functor.mapIso e)).finrank_eq

end GraphTheory

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

/-- **The cut relation of dual families** for the values of the theory. -/
theorem HasInvariantValue.exists_decomposition_rowSphere (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} {T : GraphTheory C} (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D T) (row : List (C × Bool)) (hrow : row ≠ []) :
    ∃ (f : Fin (Module.finrank ℂ (𝟙_ C ⟶ rowObj row)) →
        ((⟨rowSphere row⟩ : Cob (cobordismLaws C)) ⟶ 𝟙_ _))
      (G : Fin (Module.finrank ℂ (𝟙_ C ⟶ rowObj row)) →
        (𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨rowSphere row⟩))
      (c : Fin (Module.finrank ℂ (𝟙_ C ⟶ rowObj row)) → ℂ),
      IsUnitDecomposition T.value f G c := by
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hC := isFiniteTensorCategory_of_isFusion (C := C)
  have hu := isDistinguishedInvertible_unit h
  obtain ⟨hΛ, hΛi⟩ := I.isIntegral
  have hdp := regularElement_twist h.1 I.isCounit I.leg_twist
  have hdm := regularElement_inv_twist h.1 I.isCounit I.leg_twist
  have hmulN := h.gaussSum_mul_gaussSum ℂ
  have hd : gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) ≠ 0 := hmulN ▸ h.premodularDim_ne_zero
  have hD' : D ^ 2 = gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) := by rw [hmulN, hD]
  have hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
      I.leg P ≫ (λ_ I.coend).inv ≫ regularElement ℂ θ I.leg ▷ I.coend ≫ I.pairing =
        L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P →
      I.modTrace ⟨P, hp.projective⟩ L = gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) := fun P p hp L hL =>
    (I.normalised P p hp L hL).trans hmulN.symm
  obtain ⟨Z, hZ, hval⟩ := hT
  have hr : ∃ a ∈ row, Projective a.1 := by
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hrow
    exact ⟨a, List.mem_cons_self, projective_of_isSemisimple_of_isLocallyFinite ℂ _⟩
  obtain ⟨m, x, y, hxy⟩ := exists_row_dualFamily hC h1 hu I.isTrace
    (normalised_ne_zero hu hd hN) row hr
  obtain rfl : m = Module.finrank ℂ (𝟙_ C ⟶ rowObj row) :=
    ((Module.finrank_eq_card_basis x).trans (Fintype.card_fin _)).symm
  have hrel := SphereSum.isCutRelation_of_models hZ.congr hZ.mul
    (fun X X' hX hX' hwt hXc M N _ _ f hf g hg TX T φ₁ φ₂ e hTX hT hcut =>
      SphereSum.eq_sum_of_selfFigureCuts hC h1 h.1.2 hu I.isCoend I.isPairing
        I.isNondegenerate I.isMul I.isCounit I.leg_twist hΛ hΛi hdp hdm hd hD' I.isTrace hN hZ row
        hr hrow x y hxy X X' hX hX' hwt hXc M N f hf g hg TX T φ₁ φ₂ e hTX hT hcut)
    (fun X X' hX hX' hXc ι e φ φ' hcut hι hcomp =>
      SphereSum.eq_sum_of_separatingCuts hC h1 h.1.2 hu I.isCoend I.isMul
        I.isCounit I.leg_twist hΛ hΛi hdp hdm hd hD' I.isTrace hN hZ row hr hrow x y hxy X X' hX
        hX' hXc ι e φ φ' hcut hι hcomp)
  obtain ⟨f, G, hfG⟩ := exists_rowSphere_decomposition (hcongr := hZ.congr) hrow
    (isCutThroughUnit_rowSphere row hrow hr) x y hrel
  exact ⟨f, G, fun _ => D, hval ▸ hfG⟩

/-- **A sphere with finitely many points** has at most as many dimensions as there are morphisms
from the unit into a row of their colours and signs. -/
theorem HasInvariantValue.finrank_sphere_le (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} {T : GraphTheory C} (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D T) (S : DecoratedSurface C)
    [ConnectedSpace S.surface.carrier]
    [Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)]
    (row : List (C × Bool)) (hrow : row ≠ []) (p : Fin row.length → MarkedPoint C S.surface)
    (hp : Function.Injective p) (hmarks : S.marks = range p)
    (hcol : ∀ j, row.get j = ((p j).colour, (p j).positive)) :
    Module.finrank ℂ (T.functor.obj ⟨S⟩) ≤ Module.finrank ℂ (𝟙_ C ⟶ rowObj row) := by
  obtain ⟨f, G, c, hfG⟩ := hT.exists_decomposition_rowSphere h hD row hrow
  have hpt : Function.Injective fun j => (p j).pt := fun a b e =>
    hp (S.injOn_pt (hmarks ▸ mem_range_self a) (hmarks ▸ mem_range_self b) e)
  obtain ⟨d, hd, hdq⟩ := exists_diffeomorph_sphere_vectors_of_subsingleton S.surface
    (p := fun j => ⟨(p j).pt, (p j).vec⟩)
    (q := fun j => ⟨(rowPoint row j).pt, (rowPoint row j).vec⟩) hpt (injective_rowPoint_pt row)
    (fun j => (p j).vec_ne_zero) fun j => (rowPoint row j).vec_ne_zero
  have hmap : ∀ j, MarkedPoint.map d (p j) = rowPoint row j := fun j =>
    MarkedPoint.ext_of (congrArg Bundle.TotalSpace.proj (hdq j)).symm
      (congrArg Prod.snd (hcol j)).symm (eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hdq j)).2).symm
      (congrArg Prod.fst (hcol j)).symm
  have : Subsingleton (singularCohomologyB ℝ (rowSphere row).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let e : SurfaceIso S (rowSphere row) :=
    { toDiffeomorph := d
      preserves := hd
      image_marks := by
        rw [hmarks, ← range_comp]
        exact congrArg range (funext hmap)
      comap_lagrangian := Subsingleton.elim _ _ }
  rw [T.finrank_obj_congr (Cob.isoMk (S := ⟨S⟩) (T := ⟨rowSphere row⟩) e)]
  exact T.finrank_le_of_decomposition hfG

end BordismPresentation.ModularFunctor

end
