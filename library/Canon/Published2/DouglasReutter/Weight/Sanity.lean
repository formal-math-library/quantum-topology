import Canon.Lemmas.Bicategory.GradedWords.Dimension
import Canon.Lemmas.DouglasReutter.LineStateSum
import Canon.Published2.DouglasReutter.Weight

/-!
# Tests for the weights of the simplices

* The product of the weights of all simplices of a finite complex is the product of the factors of
  the vertices, edges and triangles and of the 10j symbols of the 4-simplices.
* The values for the words of finite sets graded by a finite group, with a bicharacter as braiding.
-/

namespace Published2.DouglasReutter.WeightSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open _root_.DouglasReutter

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The product of the weights of all simplices. -/
theorem finprod_weight [Finite K.faces] (oK : K.realization.Orientation 4) (Γ : State M K)
    (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) :
    ∏ᶠ s, weight h S oK Γ x y s =
      ((Bicategory.dim B k)⁻¹) ^ Nat.card K.vertices *
        (∏ᶠ e : K.OrdEdge, (h.simpleDim S ⟨Γ.obj e, Γ.isSimple_obj e⟩)⁻¹) *
        (∏ᶠ s : K.OrdTriangle, h.dim S (Γ.hom s)) *
        ∏ᶠ μ : K.OrdFourSimplex,
          if oK.toFun (fun i => Finsupp.single (μ.toFun i) 1) = 1 then
            Γ.tenJOfSign h S μ true (x μ.face0) (y μ.face1) (x μ.face2) (y μ.face3) (x μ.face4)
          else
            Γ.tenJOfSign h S μ false (y μ.face0) (x μ.face1) (y μ.face2) (x μ.face3)
              (y μ.face4) := by
  have := Finite.of_injective (OrdSimplex.vertex (K := K)) fun _ _ => by simp
  have := Fintype.ofFinite K.vertices
  have hv : ∏ᶠ _ : K.vertices, (Bicategory.dim B k)⁻¹ =
      ((Bicategory.dim B k)⁻¹) ^ Nat.card K.vertices := by
    rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [OrdSimplex.finprod_eq]
  simp only [weight, hv, finprod_one, one_mul, mul_assoc]

section Words

open GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] [Fintype G] {k : Type v} [Field k]
  [IsAlgClosed k] (c : Bichar G k) (oK : K.realization.Orientation 4)

/-- Values for the words graded by a finite group `G`.  For a state of lines the weight of a vertex
is the order of `G`, that of an edge is its inverse, and that of a triangle is one. -/
theorem weight_lineState (g : K.OrdTriangle → G) (x : ∀ κ, (lineState c K g).AssocSpace true κ)
    (y : ∀ κ, (lineState c K g).AssocSpace false κ) (v : K.vertices) (e : K.OrdEdge)
    (s : K.OrdTriangle) :
    weight (isPrefusion c) (pivotal c) oK _ x y (.vertex v) = Fintype.card G ∧
      weight (isPrefusion c) (pivotal c) oK _ x y (.edge e) = (Fintype.card G : k)⁻¹ ∧
      weight (isPrefusion c) (pivotal c) oK _ x y (.triangle s) = 1 :=
  ⟨by rw [weight, dim_deloop, inv_inv], by rw [weight, simpleDim_eq_card],
    dim_hom_lineState c (isPrefusion c) g s⟩

/-- Values for the words graded by `G` at a 4-simplex, for equal labels `g` of the triangles and the
identity matrices at the tetrahedra: the braiding of `g` with itself, or its inverse, by the
orientation. -/
theorem weight_lineState_const (g : G) (μ : K.OrdFourSimplex) :
    weight (isPrefusion c) (pivotal c) oK (lineState c K fun _ => g)
      (fun κ => eqToHom (leftAssoc_lineState_const c g κ))
      (fun κ => eqToHom (leftAssoc_lineState_const c g κ).symm) (.fourSimplex μ) =
        if oK.toFun (fun i => Finsupp.single (μ.toFun i) 1) = 1 then c g g else (c g g)⁻¹ := by
  have hl := fun κ : K.OrdTetrahedron =>
    toFun_eqToHom_self (leftAssoc_lineState_const c g κ) (mem_Ix_leftAssoc_lineState_const c g κ)
  have hr := fun κ : K.OrdTetrahedron =>
    toFun_eqToHom_self (leftAssoc_lineState_const c g κ).symm
      (mem_Ix_rightAssoc_lineState_const c g κ)
  refine if_congr Iff.rfl ?_ ?_
  · refine (tenJ_true_lineState c (isPrefusion c) (fun _ => g) μ _ _ _ _ _).trans ?_
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (hl _) (hl _)) (hl _)) (hr _)) rfl) (hr _)).trans ?_
    simp only [one_mul, mul_one]
  · refine (tenJ_false_lineState c (isPrefusion c) (fun _ => g) μ _ _ _ _ _).trans ?_
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (hl _) rfl) (hl _)) (hr _)) (hr _)) (hr _)).trans ?_
    simp only [one_mul, mul_one]

end Words

end Published2.DouglasReutter.WeightSanity
