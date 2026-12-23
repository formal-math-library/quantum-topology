import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Topology.CompactOpen

open CategoryTheory MonoidalCategory SimplicialCategory
open scoped unitInterval

/-- An object of `Vectinj`: the real vector space `ℝⁿ` (the skeleton; every finite-dimensional real
vector space is isomorphic to exactly one `ℝⁿ`). The structure records only the dimension `n`.
Definition 2.10 of Ayala–Francis, The cobordism hypothesis (p. 10), uses `Vectinj` as a notion
already in use, and Theorem 2.9 on the same page also refers to it, so Definition 2.10 is not
where the source introduces it. The type `VectInj` is the type of objects of the model of
`Vectinj` used here. This formalization differs from the printed text.
See more: Ayala–Francis, The cobordism hypothesis, §2.2, p. 9.
Catalogue: qt-def-tangential-structure. -/
structure VectInj : Type where
  /-- The dimension `n` of `ℝⁿ`. -/
  dim : ℕ

namespace VectInj

/-- The underlying vector space `ℝⁿ = EuclideanSpace ℝ (Fin n)` of an object of `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10
(auxiliary; the printed notion is TangentialStructure).
Catalogue: qt-def-tangential-structure. -/
abbrev space (V : VectInj) : Type := EuclideanSpace ℝ (Fin V.dim)

/-- `Vectinj` as a topological category: the hom-space `V ↪ W` is the space of injective linear
maps `V → W` (subspace of `V →L[ℝ] W`), composition is composition of maps.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10.
(auxiliary; the printed notion is TangentialStructure)
Catalogue: qt-def-tangential-structure. -/
noncomputable instance instEnrichedCategory : EnrichedCategory TopCat.{0} VectInj where
  Hom V W := TopCat.of {f : V.space →L[ℝ] W.space // Function.Injective f}
  id V := TopCat.ofHom ⟨fun _ => ⟨ContinuousLinearMap.id ℝ V.space, Function.injective_id⟩,
    continuous_const⟩
  comp U V W := TopCat.ofHom ⟨fun p => ⟨p.2.1.comp p.1.1, p.2.2.comp p.1.2⟩,
    (isBoundedBilinearMap_comp.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩
  id_comp _ _ := by ext; rfl
  comp_id _ _ := by ext; rfl
  assoc _ _ _ _ := by ext; rfl

/-- `Vectinj` as a simplicially enriched category: the hom-simplicial sets are the singular
complexes of the hom-spaces of the topological category `VectInj`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10
(auxiliary; the printed notion is TangentialStructure).
Catalogue: qt-def-tangential-structure. -/
abbrev Simplicial : Type := TransportEnrichment TopCat.toSSet.{0} VectInj

/-- An object of `Vectinj^I`, the path object of `Vectinj`: it has the objects of `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
structure PathObj : Type where
  /-- The space `ℝⁿ`. -/
  obj : VectInj

namespace PathObj

/-- The hom-space `V → W` of `Vectinj^I` is the space of paths of linear injections `V ↪ W`;
paths compose pointwise.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
noncomputable instance instEnrichedCategory : EnrichedCategory TopCat.{0} PathObj where
  Hom V W := TopCat.of C(I, {f : V.obj.space →L[ℝ] W.obj.space // Function.Injective f})
  id V := TopCat.ofHom ⟨fun _ => ContinuousMap.const I ⟨ContinuousLinearMap.id ℝ V.obj.space,
    Function.injective_id⟩, continuous_const⟩
  comp U V W := TopCat.ofHom (ContinuousMap.curry
    ⟨fun x => ⟨(x.1.2 x.2).1.comp (x.1.1 x.2).1, (x.1.2 x.2).2.comp (x.1.1 x.2).2⟩,
      (isBoundedBilinearMap_comp.continuous.comp
        ((continuous_subtype_val.comp (continuous_eval.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).prodMk
          (continuous_subtype_val.comp (continuous_eval.comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))).subtype_mk _⟩)
  id_comp _ _ := by ext; rfl
  comp_id _ _ := by ext; rfl
  assoc _ _ _ _ := by ext; rfl

/-- `Vectinj^I` as a simplicially enriched category.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
abbrev Simplicial : Type := TransportEnrichment TopCat.toSSet.{0} PathObj

/-- Evaluation `Vectinj^I → Vectinj` at the time `t` (topological level).
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
noncomputable def evalTop (t : I) : EnrichedFunctor TopCat.{0} PathObj VectInj where
  obj V := V.obj
  map V W := TopCat.ofHom
    ⟨fun γ : C(I, V.obj ⟶[TopCat.{0}] W.obj) => γ t,
      continuous_eval_const t⟩
  map_id _ := by ext; rfl
  map_comp _ _ _ := by ext; rfl

/-- The inclusion `Vectinj → Vectinj^I` of the constant paths (topological level).
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
noncomputable def constTop : EnrichedFunctor TopCat.{0} VectInj PathObj where
  obj V := ⟨V⟩
  map V W := TopCat.ofHom
    ⟨fun f : (V ⟶[TopCat.{0}] W) => ContinuousMap.const I f,
      ContinuousMap.continuous_const'⟩
  map_id _ := by ext; rfl
  map_comp _ _ _ := by ext; rfl

/-- Evaluation `Vectinj^I → Vectinj` at the time `t`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
noncomputable def eval (t : I) :
    EnrichedFunctor SSet.{0} Simplicial VectInj.Simplicial :=
  EnrichedFunctor.transportEnrichment TopCat.toSSet (evalTop t)

/-- The inclusion `Vectinj → Vectinj^I` of the constant paths.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
noncomputable def const : EnrichedFunctor SSet.{0} VectInj.Simplicial Simplicial :=
  EnrichedFunctor.transportEnrichment TopCat.toSSet constTop

/-- A constant path is constant: its value at every time is the map it came from.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
theorem const_map_eval (t : I) (V W : VectInj.Simplicial) :
    const.map V W ≫ (eval t).map (const.obj V) (const.obj W) = 𝟙 _ := by
  change TopCat.toSSet.map (constTop.map _ _) ≫ TopCat.toSSet.map ((evalTop t).map _ _) = _
  rw [← Functor.map_comp]
  exact (congrArg TopCat.toSSet.map (show _ = 𝟙 _ from by ext; rfl)).trans
    (CategoryTheory.Functor.map_id _ _)

end PathObj

end VectInj

/-- A tangential structure: an ∞-category `τ`, presented by a simplicially enriched category, with
a functor `τ → Vectinj`. Carriers may be empty.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10.
Catalogue: qt-def-tangential-structure. -/
structure TangentialStructure : Type 1 where
  /-- The objects of the ∞-category `τ`. -/
  carrier : Type
  /-- The simplicial enrichment of `τ`. -/
  [enriched : EnrichedCategory SSet.{0} carrier]
  /-- The structure functor `τ → Vectinj`. -/
  toVectInj : EnrichedFunctor SSet.{0} carrier VectInj.Simplicial

namespace TangentialStructure

/-- The simplicial enrichment of the carrier of a tangential structure.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10.
Catalogue: qt-def-tangential-structure. -/
instance instEnrichedCarrier (τ : TangentialStructure) : EnrichedCategory SSet.{0} τ.carrier :=
  τ.enriched

/-- The one-object simplicially enriched category `∗`, whose endomorphism object is the point.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10
(auxiliary; the printed notion is TangentialStructure).
Catalogue: qt-def-tangential-structure. -/
abbrev pointEnriched : EnrichedCategory SSet.{0} Unit where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  comp_id _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  assoc _ _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The `n`-framing tangential structure `∗ → Vectinj`, selecting `ℝⁿ`. It is not fibrant over
`Vectinj` for `n ≥ 1`; an `n`-framing of `T` is a homotopy lift (`Lift`) along it.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (first sentence), p. 10
(the source's notion is TangentialStructure).
Catalogue: qt-def-tangential-structure. -/
noncomputable def framed (n : ℕ) : TangentialStructure where
  carrier := Unit
  enriched := pointEnriched
  toVectInj := letI := pointEnriched
    { obj _ := (⟨n⟩ : VectInj)
      map _ _ := eId SSet.{0} (C := VectInj.Simplicial) (.mk n)
      map_id _ := Category.id_comp _
      map_comp _ _ _ := by
        have h : eId SSet.{0} (C := VectInj.Simplicial) (.mk n) ▷ _ ≫
            eComp SSet.{0} (C := VectInj.Simplicial) (.mk n) (.mk n) (.mk n) =
            (λ_ _).hom := by
          exact ((Iso.inv_comp_eq _).1
            (e_id_comp (V := SSet.{0}) (C := VectInj.Simplicial) (.mk n) (.mk n))).trans
            (Category.comp_id _)
        rw [tensorHom_def', Category.assoc, h]
        exact (leftUnitor_naturality _).symm }

/-- A `τ`-framing of the tangent functor `T : E → Vectinj`: a lift of `T` along
`τ → Vectinj` up to homotopy. It consists of a Dwyer–Kan equivalence `proj : E' → E` (so that any
functor of ∞-categories out of `E` can be represented on `E'`), a functor `E' → τ`, and a homotopy
from its composite with `τ → Vectinj` to the restriction of `T`: a functor into the path object
`Vectinj^I` that starts at the composite, followed by a natural isomorphism of its end with the
restriction of `T`.

Only `E` is replaced by an equivalent simplicial category, and `τ` is not.  So this is the source's
notion if the mapping spaces of `τ` are Kan complexes, as they are for `framed n` and for
vari-framings.  For another `τ` the type can be empty where the source has a framing; such a `τ` has
to be replaced by an equivalent one first.  The functor `T` is arbitrary; the source takes the
fiberwise constructible tangent bundle of a constructible bundle.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (remaining sentences), p. 10.
Catalogue: qt-def-tangential-structure-framing. -/
structure Lift (τ : TangentialStructure) {E : Type} [EnrichedCategory SSet.{0} E]
    (T : EnrichedFunctor SSet.{0} E VectInj.Simplicial) : Type 1 where
  /-- The objects of the model `E'` of the ∞-category `E`. -/
  source : Type
  /-- The simplicial enrichment of `E'`. -/
  [enrichedSource : EnrichedCategory SSet.{0} source]
  /-- The functor `E' → E`. -/
  proj : EnrichedFunctor SSet.{0} source E
  /-- `E' → E` is an equivalence of ∞-categories. -/
  isDwyerKanEquivalence_proj : proj.IsDwyerKanEquivalence
  /-- The lifted functor `E' → τ`. -/
  functor : EnrichedFunctor SSet.{0} source τ.carrier
  /-- The homotopy, as a functor to the path object of `Vectinj`. -/
  homotopy : EnrichedFunctor SSet.{0} source VectInj.PathObj.Simplicial
  /-- The homotopy starts at the composite `E' → τ → Vectinj`. -/
  homotopy_zero : EnrichedFunctor.comp SSet.{0} homotopy (VectInj.PathObj.eval 0) =
    EnrichedFunctor.comp SSet.{0} functor τ.toVectInj
  /-- The natural transformation from the end of the homotopy to the restriction of `T`. -/
  hom : GradedNatTrans (𝟙_ (Center SSet.{0}))
    (EnrichedFunctor.comp SSet.{0} homotopy (VectInj.PathObj.eval 1))
    (EnrichedFunctor.comp SSet.{0} proj T)
  /-- The natural transformation back. -/
  inv : GradedNatTrans (𝟙_ (Center SSet.{0})) (EnrichedFunctor.comp SSet.{0} proj T)
    (EnrichedFunctor.comp SSet.{0} homotopy (VectInj.PathObj.eval 1))
  /-- `hom` followed by `inv` is the identity at every object of `E'`. -/
  hom_inv_id (X : source) :
    (λ_ _).inv ≫ (hom.app X ⊗ₘ inv.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _
  /-- `inv` followed by `hom` is the identity at every object of `E'`. -/
  inv_hom_id (X : source) :
    (λ_ _).inv ≫ (inv.app X ⊗ₘ hom.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _

/-- The simplicial enrichment of the source of a lift.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.
Catalogue: qt-def-tangential-structure-framing. -/
instance Lift.instEnrichedSource {τ : TangentialStructure} {E : Type}
    [EnrichedCategory SSet.{0} E] {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial}
    (L : Lift τ T) : EnrichedCategory SSet.{0} L.source :=
  L.enrichedSource

variable {τ : TangentialStructure} {E : Type} [EnrichedCategory SSet.{0} E]
  {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial}

/-- Evaluating the constant homotopy at a functor gives the functor back.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
theorem comp_const_eval (t : I) (G : EnrichedFunctor SSet.{0} E VectInj.Simplicial) :
    EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.comp SSet.{0} G VectInj.PathObj.const)
      (VectInj.PathObj.eval t) = G := by
  obtain ⟨obj, map, _, _⟩ := G
  simp only [EnrichedFunctor.comp]
  congr 1

/-- On mapping spaces the constant homotopy ends where it starts.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
theorem congr_map_eval_one (F : EnrichedFunctor SSet.{0} E τ.carrier) (X Y : E) :
    (EnrichedFunctor.comp SSet.{0}
      (EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.comp SSet.{0} F τ.toVectInj)
        VectInj.PathObj.const) (VectInj.PathObj.eval 1)).map X Y =
      (EnrichedFunctor.comp SSet.{0} F τ.toVectInj).map X Y :=
  (Category.assoc _ _ _).trans ((congrArg ((EnrichedFunctor.comp SSet.{0} F τ.toVectInj).map X Y ≫ ·)
    (VectInj.PathObj.const_map_eval 1 _ _)).trans (Category.comp_id _))

/-- The identity of a simplicial category is a Dwyer–Kan equivalence.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
theorem isDwyerKanEquivalence_id :
    (EnrichedFunctor.id SSet.{0} E).IsDwyerKanEquivalence where
  essSurj := ⟨fun X => ⟨X, ⟨Iso.refl _⟩⟩⟩
  isWeakEquivalence X Y := by
    change SSet.IsWeakEquivalence (𝟙 (X ⟶[SSet.{0}] Y))
    intro K _
    exact ⟨fun g => ⟨g, by rw [Category.id_comp]; exact .refl _⟩,
      fun h h' hh => by simpa only [Category.id_comp] using hh⟩

/-- Precomposition with the identity changes nothing.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
theorem comp_id_left {C : Type} [EnrichedCategory SSet.{0} C]
    (G : EnrichedFunctor SSet.{0} E C) :
    EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.id SSet.{0} E) G = G := by
  obtain ⟨obj, map, _, _⟩ := G
  simp only [EnrichedFunctor.comp, EnrichedFunctor.id, Category.id_comp]

/-- A strict lift is a lift: a functor `F : E → τ` with a natural isomorphism of `E → τ → Vectinj`
with `T` gives the lift with `E' = E` and the constant homotopy.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
noncomputable def Lift.ofStrict (F : EnrichedFunctor SSet.{0} E τ.carrier)
    (hom : GradedNatTrans (𝟙_ (Center SSet.{0})) (EnrichedFunctor.comp SSet.{0} F τ.toVectInj) T)
    (inv : GradedNatTrans (𝟙_ (Center SSet.{0})) T (EnrichedFunctor.comp SSet.{0} F τ.toVectInj))
    (hom_inv_id : ∀ X : E,
      (λ_ _).inv ≫ (hom.app X ⊗ₘ inv.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _)
    (inv_hom_id : ∀ X : E,
      (λ_ _).inv ≫ (inv.app X ⊗ₘ hom.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _) :
    Lift τ T where
  source := E
  proj := EnrichedFunctor.id SSet.{0} E
  isDwyerKanEquivalence_proj := isDwyerKanEquivalence_id
  functor := F
  homotopy := EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.comp SSet.{0} F τ.toVectInj)
    VectInj.PathObj.const
  homotopy_zero := comp_const_eval 0 _
  hom :=
    { app := hom.app
      naturality X Y := by
        have e₁ := congr_map_eval_one F X Y
        have e₂ : (EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.id SSet.{0} E) T).map X Y =
          T.map X Y := Category.id_comp _
        erw [e₁, e₂]
        exact hom.naturality X Y }
  inv :=
    { app := inv.app
      naturality X Y := by
        have e₁ := congr_map_eval_one F X Y
        have e₂ : (EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.id SSet.{0} E) T).map X Y =
          T.map X Y := Category.id_comp _
        erw [e₁, e₂]
        exact inv.naturality X Y }
  hom_inv_id := hom_inv_id
  inv_hom_id := inv_hom_id

/-- Objectwise, a lift matches dimensions: the space that `τ` gives to the lifted object has the
dimension of the tangent space.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10, p. 10.

Catalogue: qt-def-tangential-structure-framing. -/
theorem Lift.dim_eq (L : Lift τ T) (X : L.source) :
    (τ.toVectInj.obj (L.functor.obj X)).dim = (T.obj (L.proj.obj X)).dim := by
  have h₀ : (L.homotopy.obj X).obj = τ.toVectInj.obj (L.functor.obj X) :=
    congrArg (fun G : EnrichedFunctor SSet.{0} L.source VectInj.Simplicial => G.obj X)
      L.homotopy_zero
  let z : stdSimplex ℝ (Fin 1) := default
  let b := TopCat.toSSetObjEquiv _ (Opposite.op (SimplexCategory.mk 0))
    ((L.hom.app X).app _ PUnit.unit) z
  let c := TopCat.toSSetObjEquiv _ (Opposite.op (SimplexCategory.mk 0))
    ((L.inv.app X).app _ PUnit.unit) z
  have hb := LinearMap.finrank_le_finrank_of_injective (f := b.1.toLinearMap) b.2
  have hc := LinearMap.finrank_le_finrank_of_injective (f := c.1.toLinearMap) c.2
  simp only [finrank_euclideanSpace_fin] at hb hc
  exact (congrArg VectInj.dim h₀.symm).trans (le_antisymm hb hc)

end TangentialStructure
