import Canon.Lemmas.Published5.StringNet.BoxProduct
import Canon.Lemmas.Published5.StringNet.CirclesRetract
import Canon.Lemmas.Published5.StringNet.CollarExamples
import Canon.Lemmas.TensorCat.TubeVecG
import Canon.Published5.StringNet.BoundarySpace
import Canon.Published5.StringNet.Legs.Sanity

/-!
# Tests for string nets with an object on the boundary

* For a boundary value as object the space is the string-net space with this boundary value, where
  a pair `(f, Γ)` is the graph `f Γ` (`exists_equiv_spaceWithLegs`).
* The space is functorial in the object (`existsUnique_map`). The class of a pair is linear in the
  morphism and in the string net (`exists_linearMap`), and as soon as there is a boundary circle its
  additivity in the morphism follows from the other relations (`isSumRelation_mem_span`).
* If there is a boundary circle, every object is the image of an idempotent string net on annuli,
  and the space is the image of the action of this string net (`exists_equiv_range`).
* For the product of a family of objects on the single circles, the space is spanned by the pairs of
  a family of morphisms and a graph (`span_families`).
* Without boundary circles the space is the string-net space of the surface
  (`exists_equiv_netSpace`). For the annulus with empty boundary values and colours in the vector
  spaces graded by a finite group its dimension is the order of the group (`finrank_annulus`).
-/

namespace Published5.StringNet.BoundarySpaceSanity

universe w s v u

open CategoryTheory MonoidalCategory TensorCat Idempotents Set
open BordismPresentation.StringNet FurtherTheorems.AnnularNets
open scoped Manifold

section Space

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {c : Collars σ A} {Y Y' : Karoubi (Mat_ (CirclesCat k C A))}

/-- For a boundary value as object the space is the string-net space with this boundary value: the
pair of the identity and `Γ` is the graph `Γ`, and the pair of graphs `F a` on annuli and `Γ` is the
graph composed of them. -/
theorem exists_equiv_spaceWithLegs (W : A → CircleValue C) :
    ∃ e : BoundarySpace k c ((circlesEmbedding k C A).obj (CirclesCat.obj k W)) ≃ₗ[k]
        SpaceWithLegs k σ c.interior (c.value W),
      (∀ Γ : GraphWithLegs σ c.interior (c.value W),
        e (BoundarySpace.mk k ⟨W, 𝟙 _, Γ⟩) = SpaceWithLegs.mk k Γ) ∧
        ∀ (V : A → CircleValue C) (F : ∀ a, AnnulusGraph (V a) (W a))
          (Γ : GraphWithLegs σ c.interior (c.value V)),
          e (BoundarySpace.mk k ⟨V, (circlesEmbedding k C A).map (CirclesCat.homMk k F), Γ⟩) =
            SpaceWithLegs.mk k (collarInsertion Γ F) := by
  refine ⟨BoundarySpace.valueEquiv k W, fun Γ => ?_, fun V F Γ => ?_⟩
  · rw [← LinearEquiv.eq_symm_apply, BoundarySpace.valueEquiv_symm, BoundarySpace.pair_mk]
  · rw [← BoundarySpace.pair_mk, BoundarySpace.valueEquiv_pair, c.act_homMk k]

/-- The string-net space is functorial in the object. -/
theorem existsUnique_map (g : Y ⟶ Y') :
    ∃! f : BoundarySpace k c Y →ₗ[k] BoundarySpace k c Y', ∀ V φ Γ,
      f (BoundarySpace.mk k ⟨V, φ, Γ⟩) = BoundarySpace.mk k ⟨V, φ ≫ g, Γ⟩ :=
  ⟨BoundarySpace.map k g, BoundarySpace.map_mk k g, fun _ h =>
    BoundarySpace.hom_ext k fun _ => (h _ _ _).trans (BoundarySpace.map_mk k g _ _ _).symm⟩

/-- The class of a pair is linear in the morphism and in the string net. -/
theorem exists_linearMap (V : A → CircleValue C) :
    ∃ m : BoundaryHom k Y V →ₗ[k] SpaceWithLegs k σ c.interior (c.value V) →ₗ[k]
      BoundarySpace k c Y, ∀ φ Γ, m φ (SpaceWithLegs.mk k Γ) = BoundarySpace.mk k ⟨V, φ, Γ⟩ :=
  ⟨BoundarySpace.pair k V, BoundarySpace.pair_mk k⟩

/-- If there is a boundary circle, the additivity of the pairs in the morphism follows from the
relations of the source. -/
theorem isSumRelation_mem_span [Nonempty A] {d : BoundaryGraph k c Y →₀ k}
    (hd : IsSumRelation k d) :
    d ∈ Submodule.span k {d | IsDiscRelation k d ∨ IsCollarRelation k d} := by
  obtain ⟨V, φ, ψ, Γ, rfl⟩ := hd
  obtain ⟨W, i, r, h, h'⟩ := CirclesCat.exists_sum k fun _ : Bool => V
  let E := circlesEmbedding k C A
  let Φ : BoundaryHom k Y W := E.map (r true) ≫ φ + E.map (r false) ≫ ψ
  have hΦ (j : Bool) : E.map (i j) ≫ Φ = if j then φ else ψ := by
    have e (j') : E.map (i j) ≫ E.map (r j') = if j = j' then 𝟙 _ else 0 := by
      rw [← E.map_comp]
      split_ifs with hj
      · rw [← hj, h, E.map_id]
      · rw [h' _ _ hj, E.map_zero]
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, e, e]
    cases j <;> simp
  have surj : ∀ g : CirclesCat.obj k V ⟶ CirclesCat.obj k W,
      ∃ f, Finsupp.linearCombination k (CirclesCat.homMk k) f = g := fun g =>
    LinearMap.mem_range.1 (by
      rw [Finsupp.range_linearCombination, span_homMk]
      trivial)
  choose f hf using fun j => surj (i j)
  have mem (f : (∀ a, AnnulusGraph (V a) (W a)) →₀ k) := Submodule.subset_span (R := k)
    (s := {d | IsDiscRelation k d ∨ IsCollarRelation k d}) (.inr ⟨V, W, Φ, f, Γ, rfl⟩)
  have := sub_mem (sub_mem (mem (f true + f false)) (mem (f true))) (mem (f false))
  rw [map_add, hf, hf, E.map_add, Preadditive.add_comp, hΦ, hΦ, Finsupp.mapDomain_add] at this
  convert this using 1
  simp only [if_true, Bool.false_eq_true, if_false]
  abel

variable (c Y) in
/-- If there is a boundary circle, every object `Y` is the image of an idempotent string net `p` on
annuli, and the space is the image of the action of this string net. -/
theorem exists_equiv_range [Nonempty A] : ∃ (W : A → CircleValue C)
    (p : CirclesCat.obj k W ⟶ CirclesCat.obj k W)
    (i : Y ⟶ (circlesEmbedding k C A).obj (CirclesCat.obj k W))
    (r : (circlesEmbedding k C A).obj (CirclesCat.obj k W) ⟶ Y),
    i ≫ r = 𝟙 Y ∧ r ≫ i = (circlesEmbedding k C A).map p ∧
      Nonempty (BoundarySpace k c Y ≃ₗ[k] LinearMap.range (c.act k p)) := by
  obtain ⟨W, i, r, h⟩ := CirclesCat.exists_retract k Y
  have h' := ((circlesEmbedding k C A).map_preimage (r ≫ i)).symm
  exact ⟨W, _, i, r, h, h', ⟨BoundarySpace.rangeEquiv h h'⟩⟩

/-- For the product of a family of objects `Y a` on the single circles, the space is spanned by the
pairs of a family of morphisms `φ a` to these objects and a graph. -/
theorem span_families (Y : A → Karoubi (Mat_ (CircleCat k C))) :
    Submodule.span k {z : BoundarySpace k c (boxProduct k Y) | ∃ (V : A → CircleValue C)
      (φ : ∀ a, (circleEmbedding k C).obj (CircleCat.obj k (V a)) ⟶ Y a)
      (Γ : GraphWithLegs σ c.interior (c.value V)),
        z = BoundarySpace.mk k ⟨V, boxIn k φ, Γ⟩} = ⊤ := by
  choose W i r h using fun a => exists_retract k (Y a)
  refine (Submodule.ker_mkQ _).symm.trans (LinearMap.ker_eq_top.2 ?_)
  refine BoundarySpace.hom_ext k fun ⟨V, ψ, Γ⟩ => ?_
  obtain ⟨f, hf⟩ := (circlesEmbedding k C A).map_surjective (ψ ≫ boxOut k i)
  have hψ : (circlesEmbedding k C A).map f ≫ boxIn k r = ψ := by
    rw [hf, Category.assoc, boxOut_comp_boxIn k h, Category.comp_id]
  rw [← BoundarySpace.pair_mk, ← hψ, ← BoundarySpace.pair_act]
  refine LinearMap.congr_fun (f := Submodule.mkQ _ ∘ₗ BoundarySpace.pair k W (boxIn k r) ∘ₗ
    LinearMap.applyₗ (SpaceWithLegs.mk k Γ) ∘ₗ c.act k) (g := 0)
      (LinearMap.ext_on_range (span_homMk k) fun F => ?_) f
  refine (congrArg (fun z => Submodule.mkQ _ (BoundarySpace.pair k W (boxIn k r) z))
    (c.act_homMk k F Γ)).trans ?_
  rw [BoundarySpace.pair_mk]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨W, r, _, rfl⟩)

/-- Without boundary circles the space is the string-net space of the surface. -/
theorem exists_equiv_netSpace [IsEmpty A] (W : A → CircleValue C) :
    ∃ e : BoundarySpace k c ((circlesEmbedding k C A).obj (CirclesCat.obj k W)) ≃ₗ[k]
        NetSpace k C σ univ,
      ∀ (Γ : GraphWithLegs σ c.interior (c.value W)) (G : ColouredGraph C σ univ),
        G.toGraphData = Γ.toGraphData →
          e (BoundarySpace.mk k ⟨W, 𝟙 _, Γ⟩) = netClass k σ (Finsupp.single G 1) := by
  have hU : c.interior = univ := by simp [Collars.interior]
  have hW : (c.value W).1 = [] := by simp [Collars.legs]
  obtain ⟨e, he, -⟩ := exists_equiv_spaceWithLegs k (c := c) W
  obtain ⟨e', he'⟩ := LegsSanity.exists_equiv_netSpace k (σ := σ) hW
  obtain ⟨e'', he''⟩ : ∃ e : NetSpace k C σ c.interior ≃ₗ[k] NetSpace k C σ univ,
      ∀ (G : ColouredGraph C σ c.interior) (G' : ColouredGraph C σ univ),
        G.toGraphData = G'.toGraphData →
          e (netClass k σ (Finsupp.single G 1)) = netClass k σ (Finsupp.single G' 1) := by
    generalize c.interior = U at hU
    subst hU
    exact ⟨.refl k _, fun G G' h => by
      rw [BordismPresentation.StringNets.colouredGraph_ext h]
      rfl⟩
  refine ⟨e.trans (e'.trans e''), fun Γ G hG => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he,
    he' Γ (G.ofSubset hU.superset) hG.symm, he'' _ G rfl]

end Space

/-- For the annulus with empty boundary values and colours in the vector spaces graded by a finite
group the dimension is the order of the group. -/
theorem finrank_annulus (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G]
    [Fintype G] {V : CircleValue (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))}
    (hV : V.points = []) :
    Module.finrank k (BoundarySpace k annulusCollars
      ((circlesEmbedding k _ _).obj (CirclesCat.obj k fun _ => V))) = Fintype.card G := by
  classical
  obtain ⟨e, -⟩ := exists_equiv_spaceWithLegs k (c := annulusCollars) fun _ => V
  obtain ⟨e', -⟩ := LegsSanity.exists_equiv_netSpace k (σ := orientation)
    (V := annulusCollars.value fun _ => V) (by simp [Collars.legs, hV])
  obtain ⟨e'', -⟩ := LegsSanity.exists_equiv_netSpace k (σ := orientation) (V := annulusValue V V)
    (by simp [annulusLegs, hV])
  rw [(e.trans e').finrank_eq, interior_annulusCollars, ← e''.finrank_eq,
    (cutAnnulus k (isUnitCentral_of_isFusion k _) V V).finrank_eq, CircleValue.colours, hV]
  refine (TubeCat.finrank_hom_vecG (k := k) ([] : List G) []).trans ?_
  simp

end Published5.StringNet.BoundarySpaceSanity
