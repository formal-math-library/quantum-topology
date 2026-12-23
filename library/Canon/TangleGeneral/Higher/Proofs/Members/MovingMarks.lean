import Canon.TangleGeneral.Higher.Proofs.Members.BasisMarks

/-!
# Marks moving with the parameters

A map from parameters to families of values gives every point of a family of tangles with these
parameters the value of its parameter, naturally.  A condition on the marks reads one parameter at
a time, so it holds as soon as at each one it holds with the constant value there, in some basis.

## Main definitions

* `TangleGeneral.Continuous.movingValue g σ`: the tangles with values moving with the parameter.
* `TangleGeneral.Continuous.movingMark Φ g`: **the map with moving marks.**

## Main results

* `TangleGeneral.Higher.Member.tangle_movingMark_mem_of_bases`: conditions from one parameter at a
  time.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherTangle Function
open HigherCat (extSimplexTop)
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap ofTang)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {V : Type} [TopologicalSpace V]

/-- **The tangles with values moving with the parameter.** -/
def movingValue {kk : Fin (k + n) → ℕ} (g : C(ExtSimplex l, V))
    (σ : LabelledSimplex (r := 0) (pathStart π) kk l) :
    LabelledSimplex (r := 0) (pathStart (markProj π V)) kk l where
  toPBordSimplex := σ.toPBordSimplex
  isSubmanifold := σ.isSubmanifold
  label := ⟨fun q ↦ ⟨(((σ.label q).1.1, g q.1.2), (σ.label q).1.2), (σ.label q).2⟩,
    (((continuous_fst.comp (continuous_subtype_val.comp σ.label.continuous)).prodMk
      (g.continuous.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp σ.label.continuous))).subtype_mk _⟩
  toSubmodule_label q := σ.toSubmodule_label q

/-- **A family of tangles with parameters and marks moving with them.** -/
def movingMark {Y : Local.Diagram (k + n)} {S : SSet.{0}}
    (Φ : Y ⋙ tensorRight S ⟶ Tang 0 k n)
    (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop V) :
    Y ⋙ tensorRight S ⟶ markedTangles (baseMap 0 k n) V where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        movingValue (g.app L z.2) (((Φ ≫ ofTang 0 k n).app K).app L z)
      naturality := fun L L' φ ↦ by
        ext z
        change movingValue (g.app L' (S.map φ z.2)) (((Φ ≫ ofTang 0 k n).app K).app L'
            (((Y ⋙ tensorRight S).obj K).map φ z)) =
          (movingValue (g.app L z.2)
            (((Φ ≫ ofTang 0 k n).app K).app L z)).spatial φ.unop.toOrderHom
        rw [NatTrans.naturality_apply ((Φ ≫ ofTang 0 k n).app K) φ z,
          NatTrans.naturality_apply g φ z.2]
        rfl }
  naturality K K' b := by
    ext L z
    change movingValue (g.app L z.2) (((Φ ≫ ofTang 0 k n).app K').app L
        (((Y ⋙ tensorRight S).map b).app L z)) =
      (movingValue (g.app L z.2) (((Φ ≫ ofTang 0 k n).app K).app L z)).reindex
        fun i ↦ (b.unop i).toOrderHom
    exact congrArg (movingValue (g.app L z.2))
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((Φ ≫ ofTang 0 k n).naturality b) L) z)

/-- Families of tangles with moving marks restrict along maps of diagrams. -/
theorem whiskerRight_movingMark {N n : ℕ} {V : Type} [TopologicalSpace V]
    {X Y : Local.Diagram (N + n)} (φ : X ⟶ Y) {S : SSet.{0}}
    (Φ : Y ⋙ tensorRight S ⟶ Tang 0 N n)
    (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop V) :
    Functor.whiskerRight φ (tensorRight S) ≫ movingMark Φ μ =
      movingMark (Functor.whiskerRight φ (tensorRight S) ≫ Φ) μ :=
  rfl

end TangleGeneral.Continuous

namespace TangleGeneral.Higher.Member

open TangleGeneral.Continuous

variable {k n : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k n L.unop.len} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  {V : Type} [TopologicalSpace V]

/-- **A condition on a tangle with moving marks, from one parameter at a time.** -/
theorem tangle_movingMark_mem_of_bases (hI : M.sheet.IsPlaced I)
    (g : C(ExtSimplex L.unop.len, V)) {G : MarkCondition k (n + 1) V}
    (hM : ∀ s : ExtSimplex L.unop.len, ∃ (M' : Member k n L.unop.len)
      (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (hI' : M'.sheet.IsPlaced I), Surjective A ∧
        (∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1)) ∧
        (markedSub G (baseMap 0 k (n + 1))).Mem
          (((constMark k (n + 1) (g s)).app d).app L (M'.sheet.tangle hI'))) :
    (markedSub G (baseMap 0 k (n + 1))).Mem (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI))) := by
  intro s e z hz
  obtain ⟨M', A, hI', hA, h, hM'⟩ := hM s
  let σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
    movingValue g (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI))
  let σ' : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
    ((constMark k (n + 1) (g s)).app d).app L (M'.sheet.tangle hI')
  have hu : (simplexMembers σ s).base.union = (simplexMembers σ' s).base.union := by
    ext q
    refine mem_union_stableTuple.trans (Iff.trans ?_ mem_union_stableTuple.symm)
    exact and_congr_right fun _ ↦ mem_carrier_iff_basis (s := s) hA h rfl
  have he := (isTangFamily_simplexMembers σ).mem_union hz
  have he' : e ∈ (simplexMembers σ' s).base.union := hu ▸ he
  have hz' := label_simplexMembers_of_mem σ' he'
  have hv : z.1.1.2 = g s := by
    rw [label_simplexMembers_of_mem σ he] at hz
    rw [← Option.some_injective _ hz]
    rfl
  have hgood := hM' s e _ hz'
  rw [hv]
  show G.Good (simplexMembers σ s).base.union e (g s)
  rw [hu]
  exact hgood

end TangleGeneral.Higher.Member
