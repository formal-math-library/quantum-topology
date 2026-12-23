import Canon.Topology.Stratified.Tangential

open CategoryTheory MonoidalCategory

namespace CategoryTheory.EnrichedFunctor

variable {V W : Type*} [Category V] [MonoidalCategory V] [Category W] [MonoidalCategory W]

noncomputable def transport (F : V ⥤ W) [F.LaxMonoidal] {C D : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] (G : EnrichedFunctor V C D) :
    EnrichedFunctor W (TransportEnrichment F C) (TransportEnrichment F D) where
  obj := G.obj
  map X Y := F.map (G.map X Y)
  map_id X := by
    rw [TransportEnrichment.eId_eq, TransportEnrichment.eId_eq F (C := D) (G.obj X),
      Category.assoc, ← F.map_comp]
    exact congrArg (fun f => Functor.LaxMonoidal.ε F ≫ F.map f) (G.map_id (X : C))
  map_comp X Y Z := by
    rw [TransportEnrichment.eComp_eq,
      TransportEnrichment.eComp_eq F (C := D) (G.obj X) (G.obj Y) (G.obj Z), Category.assoc,
      ← F.map_comp, Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp]
    exact congrArg (fun f => Functor.LaxMonoidal.μ F _ _ ≫ F.map f) (G.map_comp (X : C) Y Z)

end CategoryTheory.EnrichedFunctor

structure NatPoset : Type where
  val : ℕ

namespace NatPoset

noncomputable instance : EnrichedCategory TopCat.{0} NatPoset where
  Hom m n := TopCat.of {_u : Unit // m.val ≤ n.val}
  id _ := TopCat.ofHom ⟨fun _ => ⟨(), le_rfl⟩, continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => ⟨(), p.1.2.trans p.2.2⟩, continuous_of_const fun _ _ => rfl⟩
  id_comp _ _ := by ext
  comp_id _ _ := by ext
  assoc _ _ _ _ := by ext

abbrev Simplicial : Type := TransportEnrichment TopCat.toSSet.{0} NatPoset

noncomputable def inclusion {m n : ℕ} (h : m ≤ n) :
    {f : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) // Function.Injective f} :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun j => if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0
      map_add' x y := by
        ext j; by_cases hj : (j : ℕ) < m <;> simp only [hj, ↓reduceDIte, PiLp.add_apply, add_zero]
      map_smul' c x := by
        ext j; by_cases hj : (j : ℕ) < m <;>
          simp only [hj, ↓reduceDIte, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_zero] },
    fun x y hxy => PiLp.ext fun i => by
      simpa only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Fin.val_castLE, Fin.is_lt, ↓reduceDIte, Fin.eta] using
        congrArg (fun v : EuclideanSpace ℝ (Fin n) => v (Fin.castLE h i)) hxy⟩

@[simp] theorem inclusion_apply {m n : ℕ} (h : m ≤ n) (x : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (inclusion h).1 x j = if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0 := rfl

noncomputable def euclideanTop : EnrichedFunctor TopCat.{0} NatPoset VectInj where
  obj n := ⟨n.val⟩
  map _ _ := TopCat.ofHom ⟨fun h => inclusion h.2, continuous_of_const fun _ _ => rfl⟩
  map_id n := by
    ext x
    exact Subtype.ext (ContinuousLinearMap.ext fun v => PiLp.ext fun j => dif_pos j.2)
  map_comp l m n := by
    ext ⟨a, b⟩
    refine Subtype.ext (ContinuousLinearMap.ext fun v => PiLp.ext fun j => ?_)
    have := a.2
    have := b.2
    change (if hj : (j : ℕ) < l.val then v ⟨j, hj⟩ else 0) =
      if hj : (j : ℕ) < m.val then (if hj' : (j : ℕ) < l.val then v ⟨j, hj'⟩ else 0) else 0
    split_ifs <;> first | rfl | omega

noncomputable abbrev euclidean : EnrichedFunctor SSet.{0} Simplicial VectInj.Simplicial :=
  EnrichedFunctor.transport TopCat.toSSet euclideanTop

end NatPoset

namespace VectInj

noncomputable def dimensionTop : EnrichedFunctor TopCat.{0} VectInj NatPoset where
  obj V := ⟨V.dim⟩
  map V W := TopCat.ofHom ⟨fun f => ⟨(), by
      simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective
        (f := (f : {f : V.space →L[ℝ] W.space // Function.Injective f}).1.toLinearMap) f.2⟩,
    continuous_of_const fun _ _ => rfl⟩
  map_id _ := by ext; rfl
  map_comp _ _ _ := by ext; rfl

noncomputable abbrev dimension : EnrichedFunctor SSet.{0} Simplicial NatPoset.Simplicial :=
  EnrichedFunctor.transport TopCat.toSSet dimensionTop

end VectInj

namespace Stratified

variable {E : Type} [EnrichedCategory SSet.{0} E]

noncomputable def stratumDimension (T : EnrichedFunctor SSet.{0} E VectInj.Simplicial) :
    EnrichedFunctor SSet.{0} E NatPoset.Simplicial :=
  EnrichedFunctor.comp SSet.{0} T VectInj.dimension

noncomputable def dimensionBundle (T : EnrichedFunctor SSet.{0} E VectInj.Simplicial) :
    EnrichedFunctor SSet.{0} E VectInj.Simplicial :=
  EnrichedFunctor.comp SSet.{0} (stratumDimension T) NatPoset.euclidean

structure StrictVariFraming (T : EnrichedFunctor SSet.{0} E VectInj.Simplicial) where
  hom : GradedNatTrans (𝟙_ (Center SSet.{0})) (dimensionBundle T) T
  inv : GradedNatTrans (𝟙_ (Center SSet.{0})) T (dimensionBundle T)
  hom_inv_id (X : E) :
    (λ_ _).inv ≫ (hom.app X ⊗ₘ inv.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _
  inv_hom_id (X : E) :
    (λ_ _).inv ≫ (inv.app X ⊗ₘ hom.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _

end Stratified
