import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.WittGroup.SuperPairs
import Canon.Lemmas.TensorCat.WittGroup.SuperProduct
import Canon.Lemmas.TensorCat.WittGroup.Superization
import Canon.TensorCat.OverSuperVec
import Canon.TensorCat.SuperVec.Sanity
import Canon.TensorCat.SuperWittGroup

/-!
# Tests for braided fusion categories over super vector spaces

`TensorCat.IsOverSuperVec k e` says that the braided functor `e` from the category `sVec` of super
vector spaces over `k` makes its target a braided fusion category over `sVec`.

* Examples: `sVec` with its identity, the product of `sVec` and the toric code, which is not
  symmetric, and `C ⊠ sVec` for every non-degenerate braided fusion category `C`.
* Non-examples: the toric code with `sVec` embedded along the diagonal, whose odd line is not
  transparent; `sVec ⊠ sVec` with `sVec` embedded as the first factor, whose image is transparent
  but not the whole Müger centre; and every functor to a non-degenerate category.
* Properties: the odd line goes to a transparent fermion, the only simple transparent object
  besides the unit object, so that two embeddings in the same category agree on it.
* Links: a braided fusion category has such an embedding exactly when it is slightly degenerate
  (`TensorCat.IsSlightlyDegenerate`), and the categories from which the super Witt group is built
  (`TensorCat.SuperBraidedFusionCat`) are those with such an embedding.
-/

namespace TensorCat

namespace OverSuperVecSanity

open CategoryTheory MonoidalCategory groupCohomology VecG

universe w v u

section Models

variable (k : Type u) [Field k]

/-- Super vector spaces form a fusion category; used as an instance in the tests below. -/
local instance isFusion_superVec : IsFusion k (SuperVec k).1 := SuperVecSanity.isFusion k

/-- Example. The category `sVec` is a braided fusion category over itself. -/
theorem isOverSuperVec_id : IsOverSuperVec k (𝟭 (SuperVec k).1) where
  essImage_eq_mugerCenter := by
    rw [SuperVecSanity.mugerCenter_eq_top]
    exact top_unique fun X _ => ⟨X, ⟨Iso.refl _⟩⟩

/-- The embedding of super vector spaces as the first factor of the product with the toric code. -/
noncomputable def toSVecToric :
    (SuperVec k).1 ⥤ VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)) :=
  pushforward (sVecToSVecToric k).toCocycleHom

/-- The embedding in the product with the toric code is braided. -/
noncomputable local instance toSVecToric_braided : (toSVecToric k).Braided :=
  pushforward_braided (sVecToSVecToric k)

/-- Example. The product of `sVec` and the toric code, with `sVec` embedded as the first factor,
is a braided fusion category over `sVec`, and not all its objects are transparent. -/
theorem isOverSuperVec_toSVecToric (h2 : (2 : k) ≠ 0) :
    IsOverSuperVec k (toSVecToric k) ∧
      mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))) ≠ ⊤ :=
  ⟨{  toAdditive := pushforward_additive (sVecToSVecToric k).toCocycleHom
      toLinear := pushforward_linear (sVecToSVecToric k).toCocycleHom
      toFull := pushforward_sVecToSVecToric_full k
      toFaithful := pushforward_faithful (sVecToSVecToric k).toCocycleHom
      essImage_eq_mugerCenter := essImage_sVecToSVecToric k h2 },
    fun h => not_mugerCenter_sVecToric_single k h2 (h ▸ trivial)⟩

/-- The diagonal embedding of super vector spaces in the toric code: the odd line goes to the
fermion `(1, 1)`. -/
noncomputable def toToric :
    (SuperVec k).1 ⥤ VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k)) :=
  pushforward (sVecToToric k).toCocycleHom

/-- The diagonal embedding in the toric code is braided. -/
noncomputable local instance toToric_braided : (toToric k).Braided :=
  pushforward_braided (sVecToToric k)

/-- Non-example. The toric code, with `sVec` embedded along the diagonal, is no category over
`sVec`: its fermion has double braiding `-1` with the line `(1, 0)`. -/
theorem not_isOverSuperVec_toToric (h2 : (2 : k) ≠ 0) : ¬ IsOverSuperVec k (toToric k) := by
  intro h
  have : Nontrivial k := ⟨⟨2, 0, h2⟩⟩
  have h0 : mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k)))
      ((toToric k).obj (SuperVec.fermionLine k)) :=
    h.essImage_eq_mugerCenter ▸ Functor.obj_mem_essImage _ _
  have h1 := (VecG.mugerCenter_iff _).1 h0 PUnit.unit
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
  rw [toricCocycle_pairing, zsign_eq_one_iff k h2] at h1
  exact absurd (show (1 : ZMod 2) * 0 + 1 * 1 = 0 from h1) (by decide)

end Models

section Square

/-- The embedding of complex super vector spaces as the first factor of `sVec ⊠ sVec`, the
category of `ℤ/2 × ℤ/2`-graded vector spaces with braiding `(-1)^(a a' + b b')`. -/
noncomputable def toSVecSq : (SuperVec ℂ).1 ⥤ SVecSq :=
  pushforward sVecSqFst.toCocycleHom

/-- The embedding in `sVec ⊠ sVec` is braided. -/
noncomputable local instance toSVecSq_braided : toSVecSq.Braided :=
  pushforward_braided sVecSqFst

/-- Non-example. The category `sVec ⊠ sVec`, with `sVec` embedded as the first factor, is no
category over `sVec`: all its objects are transparent, but the line `(0, 1)` does not lie in the
image of `sVec`. -/
theorem not_isOverSuperVec_toSVecSq :
    toSVecSq.essImage ≤ mugerCenter SVecSq ∧ ¬ IsOverSuperVec ℂ toSVecSq := by
  have hc : ∀ X : SVecSq, mugerCenter SVecSq X :=
    fun X => (TensorCat.mugerCenter_iff SVecSq).2 fun Y => centralize_sVecSq X Y
  refine ⟨fun X _ => hc X, fun h => ?_⟩
  have h1 : toSVecSq.essImage (single ℂ _ (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))) :=
    h.essImage_eq_mugerCenter ▸ hc _
  obtain ⟨a, ha⟩ := (essImage_pushforward_iff (φ := sVecSqFst.toCocycleHom) _).1 h1 PUnit.unit
  have h2 : (0 : ZMod 2) = 1 :=
    congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.2) ha
  exact absurd h2 (by decide)

end Square

section Fusion

variable (k : Type w) [Field k] (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] [IsFusion k D]

/-- Link. A braided fusion category can be made a category over `sVec` exactly when it is slightly
degenerate, that is, when its Müger centre is braided equivalent to `sVec`. -/
theorem exists_isOverSuperVec_iff :
    (∃ (e : (SuperVec k).1 ⥤ D) (_ : e.Braided), IsOverSuperVec k e) ↔
      IsSlightlyDegenerate k D := by
  constructor
  · rintro ⟨e, _, h⟩
    exact (isBraidedEquivalent_mugerCenter_of_essImage k e h.essImage_eq_mugerCenter).symm
  · intro h
    obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h.symm
    refine ⟨F ⋙ (mugerCenter D).ι, inferInstance, { essImage_eq_mugerCenter := ?_ }⟩
    ext X
    constructor
    · rintro ⟨V, ⟨i⟩⟩
      exact (mugerCenter D).prop_of_iso i (F.obj V).property
    · intro hX
      exact ⟨F.objPreimage ⟨X, hX⟩, ⟨(mugerCenter D).ι.mapIso (F.objObjPreimageIso ⟨X, hX⟩)⟩⟩

variable {k D} in
/-- Non-example. When `2 ≠ 0`, no functor makes a non-degenerate braided fusion category one over
`sVec`. -/
theorem not_isOverSuperVec_of_hasTrivialMugerCenter (h2 : (2 : k) ≠ 0)
    (hD : HasTrivialMugerCenter D) (e : (SuperVec k).1 ⥤ D) [e.Braided] : ¬ IsOverSuperVec k e :=
  fun h => ((exists_isOverSuperVec_iff k D).1 ⟨e, ‹_›, h⟩).not_hasTrivialMugerCenter h2 hD

end Fusion

section SuperWitt

variable {k : Type w} [Field k]

/-- Link. The categories over `sVec` from which the super Witt group is built are braided fusion
categories over `sVec` in the present sense. -/
theorem isOverSuperVec_emb (D : SuperBraidedFusionCat.{w, v} k) :
    letI := D.category
    letI := D.preadditive
    letI := D.linear
    letI := D.monoidalCategory
    letI := D.braidedCategory
    letI := D.embBraided
    haveI := D.isFusion
    IsOverSuperVec k D.emb :=
  letI := D.category
  letI := D.preadditive
  letI := D.linear
  letI := D.monoidalCategory
  letI := D.braidedCategory
  letI := D.embBraided
  haveI := D.isFusion
  { toAdditive := D.embAdditive
    toLinear := D.embLinear
    toFull := D.embFull
    toFaithful := D.embFaithful
    essImage_eq_mugerCenter := D.2.2.2.2.2.2.2.2.2.2.2.2.2 }

/-- Link. Every braided fusion category over `sVec` in the present sense, with objects in the
universe above that of the morphisms, is one of those from which the super Witt group is built. -/
theorem exists_superBraidedFusionCat {D : Type (v + 1)} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [BraidedCategory D] [hD : IsFusion k D]
    (e : (SuperVec k).1 ⥤ D) [e.Braided] [h : IsOverSuperVec k e] :
    ∃ E : SuperBraidedFusionCat.{w, v} k, E = ⟨D, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, e, ‹_›, hD,
      h.toAdditive, h.toLinear, h.toFull, h.toFaithful, h.essImage_eq_mugerCenter⟩ :=
  ⟨_, rfl⟩

end SuperWitt

section AlgClosed

variable (k : Type v) [Field k] [IsAlgClosed k]

/-- Example. For every non-degenerate braided fusion category `C` the category `C ⊠ sVec`, with
`sVec` embedded as the second factor, exists and is a braided fusion category over `sVec`. -/
theorem exists_isOverSuperVec_isSuperization (C : Type (v + 1)) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
    (hC : HasTrivialMugerCenter C) :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion k P)
      (e : (SuperVec k).1 ⥤ P) (_ : e.Braided), IsOverSuperVec k e ∧ IsSuperization k C e := by
  obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, e, i₇, _, _, _, _, h, hT⟩ := exists_superization k C hC
  exact ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, e, i₇, { essImage_eq_mugerCenter := h }, hT⟩

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D] (e e' : (SuperVec k).1 ⥤ D) [e.Braided] [e'.Braided]

/-- Property. The odd line of `sVec` goes to a transparent object `x` with `x ⊗ x ≅ 𝟙` and
self-braiding `-1`, and the unit object and `x` are the only simple transparent objects. -/
theorem mugerCenter_map_oddLine [h : IsOverSuperVec k e] :
    mugerCenter D (e.obj (SuperVec.fermionLine k)) ∧
      Nonempty (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k) ≅ 𝟙_ D) ∧
      (β_ (e.obj (SuperVec.fermionLine k)) (e.obj (SuperVec.fermionLine k))).hom =
        (-1 : k) • 𝟙 (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k)) ∧
      ∀ x : D, Simple x → mugerCenter D x →
        Nonempty (x ≅ 𝟙_ D) ∨ Nonempty (x ≅ e.obj (SuperVec.fermionLine k)) :=
  ⟨h.essImage_eq_mugerCenter ▸ Functor.obj_mem_essImage _ _,
    SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e, SuperVec.braiding_map_fermionLine k e,
    fun _ _ hx => iso_unit_or_iso_map_fermionLine k e h.essImage_eq_mugerCenter hx⟩

/-- Property. Two embeddings that make the same braided fusion category one over `sVec` send the
odd line to isomorphic objects. -/
theorem nonempty_map_oddLine_iso [IsOverSuperVec k e] [h : IsOverSuperVec k e'] :
    Nonempty (e.obj (SuperVec.fermionLine k) ≅ e'.obj (SuperVec.fermionLine k)) := by
  obtain ⟨hx, ⟨t⟩, -, -⟩ := mugerCenter_map_oddLine k e
  have : Simple (e.obj (SuperVec.fermionLine k)) := simple_of_tensor_self_iso_unit k t
  refine (iso_unit_or_iso_map_fermionLine k e' h.essImage_eq_mugerCenter hx).resolve_left
    fun ⟨j⟩ => id_nonzero (e.obj (SuperVec.fermionLine k)) ?_
  rw [← j.hom_inv_id, SuperVec.hom_map_fermionLine_unit_eq_zero k e j.hom, Limits.zero_comp]

end AlgClosed

end OverSuperVecSanity

end TensorCat
