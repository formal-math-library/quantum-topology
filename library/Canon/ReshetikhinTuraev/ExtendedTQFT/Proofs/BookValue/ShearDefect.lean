/-
The signature defect of a vertical composite whose two sides differ by a shear.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.BordismPresentation.Signature.Model.ClosedBoundary
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodWeights
import Canon.Lemmas.BordismPresentation.Signature.TargetInclusion
import Canon.Lemmas.BordismPresentation.Signature.Wall.Defect
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.ShearIndex
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurfaceRank

/-!
# The defect of a shear

Let the middle 1-morphism of a vertical composite have a closed surface of genus `g` as its
closed-up surface, with `g` maps `q j` and `g` maps `a j` to the circle whose classes are dual to
each other.  If the classes of the `a j` extend over the bounding 3-manifold, those of the `q j`
outside the piece of the first factor and those of the `q j + ∑ k, A j k • a k` outside the piece
of the second one, then the signature of the composite is the sum of the two signatures minus the
signature of `A`.

## Main results

* `FurtherProofs.BookValue.signature_eq_sub_signature`.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology BordismB BordismB.CSig
open Manifold (IsFundamentalCycle)
open BordismPresentation.Signature BordismPresentation.SignatureLayer

noncomputable section

namespace FurtherProofs.BookValue

/-- The cup form of a cycle of dimension two is skew-symmetric. -/
theorem cupForm_skew {X : Type} [TopologicalSpace X] {σ : singularChain X 2}
    (hσ : singularChainBoundary X 2 σ = 0)
    {C : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1)}
    (hC : ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ)
    (u v : singularCohomologyB ℝ X ℝ 1) : C u v = -C v u := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq u
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq v
  have hadd : ∀ f g : singularCochain X ℝ 2, Finsupp.linearCombination ℤ (f + g) σ =
      Finsupp.linearCombination ℤ f σ + Finsupp.linearCombination ℤ g σ := fun f g => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  have hneg : ∀ f : singularCochain X ℝ 2, Finsupp.linearCombination ℤ (-f) σ =
      -Finsupp.linearCombination ℤ f σ := fun f => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hC, hC, eq_neg_iff_add_eq_zero, ← hadd, cochainCup_add_cochainCup_swap φ ψ, hneg,
    linearCombination_singularCoboundary_eq 1 _ σ, hσ, map_zero, neg_zero]

/-- **The defect of a shear.** -/
theorem signature_eq_sub_signature {A B : Obj} {f g h : CSig.Hom A B} {x : TwoHom f g}
    {y : TwoHom g h} {z : TwoHom f h} (hv : x.IsVerticalGluing y z) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hg : Surface.IsOfType g.closed.carrier (Fintype.card ι) 0 0)
    {q q' a : ι → C(g.closed.carrier, UnitAddCircle)} (S : Matrix ι ι ℝ)
    (hq' : ∀ j, circleClass (q' j) = circleClass (q j) + ∑ k, S j k • circleClass (a k))
    (hG : ∀ j, ∃ G : C(↥(closure (range x.inclTarget)ᶜ), UnitAddCircle),
      ∀ p hp, G ⟨x.inclTarget (g.boundaryIncl p), hp⟩ = q j p)
    (hG' : ∀ j, ∃ G : C(↥(closure (range y.inclSource)ᶜ), UnitAddCircle),
      ∀ p hp, G ⟨y.inclSource (g.boundaryIncl p), hp⟩ = q' j p)
    (ha : ∀ j, circleClass (a j) ∈
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap g)))
    (hval : ∀ {σ : singularChain g.closed.carrier 2}, IsFundamentalCycle g.closed.orientation σ →
      singularChainBoundary g.closed.carrier 2 σ = 0 →
      ∀ {C : LinearMap.BilinForm ℝ (singularCohomologyB ℝ g.closed.carrier ℝ 1)},
        (∀ φ ψ : singularCocyclesB ℝ g.closed.carrier ℝ 1,
          C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
        ∀ j k, C (circleClass (a j)) (circleClass (q k)) = if j = k then 1 else 0)
    {s t u : ℤ} (hs : Manifold.IsSignature 1 x.bounding.orientation s)
    (ht : Manifold.IsSignature 1 y.bounding.orientation t)
    (hu : Manifold.IsSignature 1 z.bounding.orientation u) :
    S.IsSymm ∧ u = s + t - S.signature := by
  obtain ⟨-, -, i₁, i₂, -, -, -, hgl, -⟩ := hv
  have hx := x.isRetractiblePiece_inclTarget
  have hy := y.isRetractiblePiece_inclSource
  have hedge := hx.mapsTo_closure_compl x.bounding
  have hedge' := hy.mapsTo_closure_compl y.bounding
  obtain ⟨k, hk⟩ := exists_boundaryHomeomorph g
  set D := ↥(((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier)
  let kS : C(D, g.closed.carrier) := ⟨k.symm, k.symm.continuous⟩
  have hkS : ∀ p : D, g.boundaryIncl (kS p) = (p : g.bounding.carrier) := fun p =>
    (hk (k.symm p)).symm.trans (congrArg Subtype.val (k.apply_symm_apply p))
  obtain ⟨hfd, hdim⟩ := finrank_le_of_isOfType (hg.of_homeomorph k)
  obtain ⟨zF, σ, C, hzF, hσ, hC, hiso, hform⟩ := hgl.exists_signature_eq_sub_maslovIndexB
    finrank_closedModel finrank_closedModel hx hy hedge hedge' (-g.bounding.orientation)
    (preservesAt_neg_inclTarget x)
  -- the same cycle on the closed-up surface
  set σ' := singularChainPush 2 kS σ
  have hσ' : singularChainPush 2 (boundaryMap g) σ' =
      singularChainBoundary g.bounding.carrier (2 + 1) zF := by
    rw [← singularChainPush_comp]
    exact (congrArg (fun ι => singularChainPush 2 ι σ) (ContinuousMap.ext hkS)).trans hσ
  have hσ0 : singularChainBoundary D 2 σ = 0 := by
    refine singularChainPush_injective _ (f := (ContinuousMap.id g.bounding.carrier).restrict
      (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier)) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, map_zero]
    exact (congrArg _ hσ).trans (singularChainBoundary_pred_singularChainBoundary (2 + 1) zF)
  have hσ'0 : singularChainBoundary g.closed.carrier 2 (-σ') = 0 := by
    rw [map_neg, singularChainBoundary_singularChainPush, hσ0, map_zero, neg_zero]
  have hC' : ∀ φ ψ : singularCocyclesB ℝ D ℝ 1,
      C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ :=
    fun φ ψ => (hC φ ψ).trans (by rw [cochainCup_eq_cochainCupAux])
  -- the values of the form of the boundary
  let P : singularCohomologyB ℝ g.closed.carrier ℝ 1 →ₗ[ℝ] singularCohomologyB ℝ D ℝ 1 :=
    singularCohomologyB.map ℝ ℝ 1 kS
  let C₀ : LinearMap.BilinForm ℝ (singularCohomologyB ℝ g.closed.carrier ℝ 1) :=
    -(C.compl₁₂ P P)
  have hC₀ : ∀ j l, C₀ (circleClass (a j)) (circleClass (q l)) = if j = l then 1 else 0 := by
    refine hval (isFundamentalCycle_closed_of_boundary g hzF hσ') hσ'0 fun φ ψ => ?_
    show -C (singularCohomologyB.map ℝ ℝ 1 kS _) (singularCohomologyB.map ℝ ℝ 1 kS _) = _
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, hC, coe_singularCocycleMap,
      coe_singularCocycleMap, map_neg, cochainCup_eq_cochainCupAux,
      ← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq]
  have hrange : ∀ {p : C(g.closed.carrier, UnitAddCircle)} {Y : Type} [TopologicalSpace Y]
      {e : C(D, Y)} {G : C(Y, UnitAddCircle)}, (∀ w, G (e w) = p (kS w)) →
      P (circleClass p) ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 e) := fun h => by
    rw [← circleClass_comp]
    exact circleClass_mem_range h
  obtain ⟨hsymm, hμ⟩ := maslovIndexB_of_shear (β := C) (cupForm_skew hσ0 hC')
    (a := fun j => -P (circleClass (a j))) (q := fun j => P (circleClass (q j)))
    (hiso _ (Or.inl rfl)) (hiso _ (Or.inr (Or.inl rfl))) (hiso _ (Or.inr (Or.inr rfl))) (-S)
    (fun j => by
      obtain ⟨G, hG⟩ := hG j
      refine hrange (G := G) fun w => Eq.trans ?_ (hG (kS w) (by rw [hkS]; exact hedge w.2))
      exact congrArg G (Subtype.ext (congrArg x.inclTarget (hkS w).symm)))
    (fun j => by
      obtain ⟨G, hG⟩ := hG' j
      have h := hrange (p := q' j) (e := ⟨hedge'.restrict, hy.1.continuous.restrict hedge'⟩)
        (G := G) fun w => by
          refine Eq.trans ?_ (hG (kS w) (by rw [hkS]; exact hedge' w.2))
          exact congrArg G (Subtype.ext (congrArg y.inclSource (hkS w).symm))
      rw [hq', map_add, map_sum] at h
      simpa using h)
    (fun j => by
      obtain ⟨v, hv⟩ := ha j
      refine Submodule.neg_mem _ ⟨v, ?_⟩
      rw [← hv]
      change _ = singularCohomologyB.map ℝ ℝ 1 kS (singularCohomologyB.map ℝ ℝ 1 _ v)
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      congr 2
      exact ContinuousMap.ext fun p => (hkS p).symm)
    (fun j l => by
      rw [map_neg, LinearMap.neg_apply]
      exact hC₀ j l)
    hdim
  refine ⟨by simpa using hsymm.neg, ?_⟩
  rw [hform hs ht hu, hμ, Matrix.signature_neg]
  ring

end FurtherProofs.BookValue

end
