import Canon.CraneYetter.InvariantValue.Sanity
import Canon.Lemmas.SharedLemmasB.CraneYetterForms
import Canon.Published2.CraneYetter.FifteenJ
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

/-!
# Tests for fusion spaces and the 15j symbols of basis vectors

The fusion space of a tetrahedron is computed for graded lines, where it is a line or zero; the two
orientations of a tetrahedron have dual fusion spaces in a ribbon fusion category, and different
ones in the category of all vector spaces. The 15j symbol is computed for a bicharacter that is not
symmetric, and the state sum of Crane, Kauffman and Yetter is the sum of its products. For the bases
that their colourings give it is the generalised 15j symbol `CraneYetter.fifteenJ`, divided by
dimensions of labels.
-/

namespace Published2.CraneYetter.FifteenJSanity

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Cardinal

universe w v u w'

section Spaces

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*}

/-- With the orientation of the vertex order, the fusion space is the one whose vectors the states
of the sum `CraneYetter.IsInvariantValue` pick. -/
theorem fusionSpace_one (S : I → C) (l : K.OrdTriangle → I) (τ : K.OrdTetrahedron) :
    fusionSpace k S l τ 1 = ModuleCat.of k (CraneYetter.IsInvariantValue.FusionSpace S l τ) :=
  if_pos rfl

/-- In a braided category the fusion space of a tetrahedron `a < b < c < d` with the orientation
opposite to the vertex order is, up to the braidings of the two factors, the space of morphisms from
the objects of `bcd` and `abd` to those of `acd` and `abc`: the order in which Crane, Kauffman and
Yetter couple the faces to the label of the tetrahedron. -/
theorem fusionSpace_neg_one [BraidedCategory C] (S : I → C) (l : K.OrdTriangle → I)
    (τ : K.OrdTetrahedron) :
    Nonempty (fusionSpace k S l τ (-1) ≃ₗ[k]
      (S (l τ.face0) ⊗ S (l τ.face2) ⟶ S (l τ.face1) ⊗ S (l τ.face3))) := by
  unfold fusionSpace
  rw [if_neg (by decide)]
  exact ⟨Linear.homCongr k (β_ _ _) (β_ _ _)⟩

/-- In a ribbon fusion category whose simple objects have the scalars as endomorphisms, dual vectors
of a basis are linearly independent. -/
private theorem finrank_hom_le [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPremodular k θ) (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) (X Y : C) :
    Module.finrank k (X ⟶ Y) ≤ Module.finrank k (Y ⟶ X) := by
  classical
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := hF.finite_hom
  have b := Module.finBasis k (X ⟶ Y)
  choose g hg _ using fun i => CraneYetter.existsUnique_trace_comp_eq hθ hend b i
  have hli : LinearIndependent k g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h1 : endScalar k (ribbonTrace θ (b j ≫ ∑ i, c i • g i)) = c j := by
      simp only [Preadditive.comp_sum, Linear.comp_smul,
        CraneYetter.endScalar_ribbonTrace_sum hF.unit_end,
        CraneYetter.endScalar_ribbonTrace_smul hF.unit_end, hg]
      simp
    rw [← h1, hc, Limits.comp_zero, ← zero_smul k (𝟙 X),
      CraneYetter.endScalar_ribbonTrace_smul hF.unit_end, zero_mul]
  simpa using hli.fintype_card_le_finrank

/-- In a ribbon fusion category whose simple objects have the scalars as endomorphisms, the two
orientations of a tetrahedron have dual fusion spaces. -/
theorem fusionSpace_neg [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPremodular k θ) (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1)
    (S : I → C) (l : K.OrdTriangle → I) (τ : K.OrdTetrahedron) (ε : ℤˣ) :
    Nonempty (fusionSpace k S l τ (-ε) ≃ₗ[k] Module.Dual k (fusionSpace k S l τ ε)) := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := hθ.1.finite_hom
  have h : ∀ X Y : C, Nonempty ((X ⟶ Y) ≃ₗ[k] Module.Dual k (Y ⟶ X)) := fun X Y =>
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (((finrank_hom_le hθ hend X Y).antisymm (finrank_hom_le hθ hend Y X)).trans
        Subspace.dual_finrank_eq.symm)
  unfold fusionSpace
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_neg (by decide), if_pos rfl]
    exact h _ _
  · rw [if_pos (by decide), if_neg (by decide)]
    exact h _ _

end Spaces

section Pointed

variable {G : Type u} {k : Type w} [AddCommGroup G] [DecidableEq G] [Field k] {b : Bicharacter G k}
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- For graded lines the fusion space of a tetrahedron `a < b < c < d` is a line when the labels
satisfy `l(abc) + l(acd) = l(abd) + l(bcd)`, and zero otherwise. -/
theorem finrank_fusionSpace_pointed (l : K.OrdTriangle → G) (τ : K.OrdTetrahedron) (ε : ℤˣ) :
    Module.finrank k (fusionSpace k (TensorCat.Pointed.mk : G → TensorCat.Pointed b) l τ ε) =
      if l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0 then 1 else 0 := by
  classical
  have h : ∀ x y : TensorCat.Pointed b,
      Module.finrank k (x ⟶ y) = if x.deg = y.deg then 1 else 0 := by
    intro x y
    rw [Module.finrank_eq_nat_card_basis (TensorCat.Pointed.homBasis x y)]
    split_ifs with hxy
    · have : Unique (PLift (x.deg = y.deg)) := ⟨⟨⟨hxy⟩⟩, fun _ => rfl⟩
      exact Nat.card_unique
    · have : IsEmpty (PLift (x.deg = y.deg)) := ⟨fun p => hxy p.down⟩
      exact Nat.card_of_isEmpty
  unfold fusionSpace
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl]
    exact h _ _
  · rw [if_neg (by decide)]
    exact (h _ _).trans (if_congr eq_comm rfl rfl)

end Pointed

section Direction

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The two orientations of a tetrahedron have different fusion spaces: for vector spaces of any
dimension, with the space `E` of finite sequences on the triangle `bcd` of a tetrahedron
`a < b < c < d` and lines on the other triangles, the fusion space is `E` itself, of countable
dimension, for the orientation of the vertex order, and the dual space of `E`, of a larger
dimension, for the opposite one. -/
theorem rank_fusionSpace (l : K.OrdTriangle → ModuleCat ℚ) (τ : K.OrdTetrahedron)
    (h₃ : l τ.face3 = 𝟙_ _) (h₁ : l τ.face1 = 𝟙_ _) (h₂ : l τ.face2 = 𝟙_ _)
    (h₀ : l τ.face0 = ModuleCat.of ℚ (ℕ →₀ ℚ)) :
    Module.rank ℚ (fusionSpace ℚ id l τ 1) = ℵ₀ ∧
      ℵ₀ < Module.rank ℚ (fusionSpace ℚ id l τ (-1)) := by
  have hE : Module.rank ℚ (ℕ →₀ ℚ) = ℵ₀ := by simp
  have key : ∀ X₃ X₁ X₂ X₀ : ModuleCat ℚ, X₃ = 𝟙_ _ → X₁ = 𝟙_ _ → X₂ = 𝟙_ _ →
      X₀ = ModuleCat.of ℚ (ℕ →₀ ℚ) → Module.rank ℚ (X₃ ⊗ X₁ ⟶ X₂ ⊗ X₀) = ℵ₀ ∧
        ℵ₀ < Module.rank ℚ (X₂ ⊗ X₀ ⟶ X₃ ⊗ X₁) := by
    rintro _ _ _ _ rfl rfl rfl rfl
    constructor
    · rw [← hE]
      exact ((Linear.homCongr ℚ (λ_ _) (λ_ _)).trans (ModuleCat.homLinearEquiv.trans
        (LinearMap.ringLmapEquivSelf ℚ ℚ _))).rank_eq
    · refine (hE.symm.trans_lt (rank_lt_rank_dual (K := ℚ) (V := ℕ →₀ ℚ) hE.ge)).trans_eq ?_
      exact ((Linear.homCongr ℚ (λ_ _) (λ_ _)).trans ModuleCat.homLinearEquiv).rank_eq.symm
  unfold fusionSpace
  rw [if_pos rfl, if_neg (by decide)]
  exact key _ _ _ _ h₃ h₁ h₂ h₀

end Direction

section Symbol

/-- The 15j symbol of a state of basis vectors is the symbol of the sum
`CraneYetter.IsInvariantValue` over states. -/
theorem fifteenJ_eq_symbol {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {V : Type*}
    [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*} (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
    {ι : (K.OrdTriangle → I) → K.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (CraneYetter.IsInvariantValue.FusionSpace S l τ))
    (l : K.OrdTriangle → I) (b : ∀ τ, ι l τ) (σ : K.OrdFourSimplex) (ε : ℤˣ) :
    fifteenJ k θ S B l b σ ε = CraneYetter.IsInvariantValue.symbol k θ S B l b σ (ε = 1) :=
  rfl

/-- The sum of Crane, Kauffman and Yetter over the states of a triangulation with signs on its
4-simplices is the sum of the products of the dimensions of the labels and of the 15j symbols, each
4-simplex with its sign. -/
theorem stateSum_eq {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {X : Type w'}
    [TopologicalSpace X] {T : TriangulationB X} {I : Type*} (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (CraneYetter.IsInvariantValue.FusionSpace S l τ))
    (oT : T.Orientation 4) :
    CraneYetter.IsInvariantValue.stateSum k θ S B oT =
      (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^ ((T.numVertices : ℤ) -
          (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
        ∑ᶠ s : (Σ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I, ∀ τ, ι l τ),
          (∏ᶠ f, ribbonScalarDim k θ (S (s.1 f))) *
            ∏ᶠ t : T.Simplex 4, fifteenJ k θ S B s.1 s.2 (CraneYetter.ordFourSimplexEquiv t)
              (oT.sign t) := by
  unfold CraneYetter.IsInvariantValue.stateSum
  congr 1
  refine finsum_congr fun s => ?_
  congr 1
  rw [← finprod_comp_equiv CraneYetter.ordFourSimplexEquiv]
  refine finprod_congr fun t => ?_
  rw [fifteenJ_eq_symbol]
  congr 1
  exact propext (CraneYetter.ordFourSimplexEquiv_mem_iff oT
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun _ => Iff.rfl) t)

/-- In a ribbon fusion category whose simple objects have the scalars as endomorphisms, the 15j
symbol of a 4-simplex `0 < 1 < 2 < 3 < 4` with the orientation of its vertex order is the trace of
one endomorphism of `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`. It applies the basis vectors of the tetrahedra `0123`,
`0134`, `1234`, between which the strand `X₁₂₃` crosses two others, and returns by the morphisms
`g₃` and `g₁` that are dual, for the trace, to the basis vectors of `0124` and `0234`. -/
theorem fifteenJ_smul_id {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {V : Type*}
    [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*} {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPremodular k θ) (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1)
    (S : I → C) {ι : (K.OrdTriangle → I) → K.OrdTetrahedron → Type*}
    [∀ l τ, DecidableEq (ι l τ)]
    (B : ∀ l τ, Module.Basis (ι l τ) k (CraneYetter.IsInvariantValue.FusionSpace S l τ))
    (l : K.OrdTriangle → I) (b : ∀ τ, ι l τ) (σ : K.OrdFourSimplex)
    {g₃ : S (l σ.face3.face2) ⊗ S (l σ.face3.face0) ⟶ S (l σ.face3.face3) ⊗ S (l σ.face3.face1)}
    {g₁ : S (l σ.face1.face2) ⊗ S (l σ.face1.face0) ⟶ S (l σ.face1.face3) ⊗ S (l σ.face1.face1)}
    (h₃ : ∀ j, endScalar k (ribbonTrace θ (B l σ.face3 j ≫ g₃)) = if j = b σ.face3 then 1 else 0)
    (h₁ : ∀ j, endScalar k (ribbonTrace θ (B l σ.face1 j ≫ g₁)) = if j = b σ.face1 then 1 else 0) :
    fifteenJ k θ S B l b σ 1 • 𝟙 (𝟙_ C) =
      ribbonTrace θ
        ((α_ (S (l σ.face4.face3)) (S (l σ.face4.face1)) (S (l σ.face2.face1))).inv ≫
          B l σ.face4 (b σ.face4) ▷ S (l σ.face2.face1) ≫
          (α_ (S (l σ.face4.face2)) (S (l σ.face4.face0)) (S (l σ.face2.face1))).hom ≫
          S (l σ.face4.face2) ◁ (β_ (S (l σ.face4.face0)) (S (l σ.face2.face1))).hom ≫
          (α_ (S (l σ.face4.face2)) (S (l σ.face2.face1)) (S (l σ.face4.face0))).inv ≫
          B l σ.face2 (b σ.face2) ▷ S (l σ.face4.face0) ≫
          (α_ (S (l σ.face2.face2)) (S (l σ.face2.face0)) (S (l σ.face4.face0))).hom ≫
          S (l σ.face2.face2) ◁ (β_ (S (l σ.face4.face0)) (S (l σ.face2.face0))).inv ≫
          S (l σ.face2.face2) ◁ B l σ.face0 (b σ.face0) ≫
          (α_ (S (l σ.face2.face2)) (S (l σ.face0.face2)) (S (l σ.face0.face0))).inv ≫
          g₃ ▷ S (l σ.face0.face0) ≫
          (α_ (S (l σ.face4.face3)) (S (l σ.face3.face1)) (S (l σ.face0.face0))).hom ≫
          S (l σ.face4.face3) ◁ g₁) := by
  have hg : ∀ (τ : K.OrdTetrahedron)
      (g : S (l τ.face2) ⊗ S (l τ.face0) ⟶ S (l τ.face3) ⊗ S (l τ.face1)),
      (∀ j, endScalar k (ribbonTrace θ (B l τ j ≫ g)) = if j = b τ then 1 else 0) →
        g = CraneYetter.IsInvariantValue.dualVector k θ (B l τ) (b τ) := fun τ g h => by
    refine (CraneYetter.IsInvariantValue.eq_dualVector_iff_of_isPremodular hθ hend _ _ _).2
      fun j => (h j).trans ?_
    congr
  obtain rfl := hg _ _ h₃
  obtain rfl := hg _ _ h₁
  rw [fifteenJ_eq_symbol,
    CraneYetter.IsInvariantValue.symbol_of_positive θ S B l b σ (positive := ((1 : ℤˣ) = 1)) rfl]
  exact endScalar_smul_id_eq hθ.1.unit_end _

variable {G : Type u} {k : Type w} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {ι : (K.OrdTriangle → G) → K.OrdTetrahedron → Type*}
  (B : ∀ l τ, Module.Basis (ι l τ) k
    (CraneYetter.IsInvariantValue.FusionSpace (TensorCat.Pointed.mk : G → TensorCat.Pointed b) l τ))

/-- For graded lines with the braiding of a bicharacter `b`, a ribbon structure for which every line
has the dimension `1` and basis vectors of scalar `1`, the 15j symbol of a 4-simplex
`0 < 1 < 2 < 3 < 4` is the value `b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹` of its two crossings for `ε = 1`,
and the inverse for `ε = -1`. -/
theorem fifteenJ_pointed {θ : 𝟭 (TensorCat.Pointed b) ≅ 𝟭 (TensorCat.Pointed b)}
    (hθ : IsRibbon θ) (hd : ∀ x : TensorCat.Pointed b, ribbonScalarDim k θ x = 1)
    (l : K.OrdTriangle → G) (s : ∀ τ, ι l τ)
    (hs : ∀ τ, TensorCat.Pointed.scalar (B l τ (s τ)) = 1) (σ : K.OrdFourSimplex) (ε : ℤˣ) :
    fifteenJ k θ TensorCat.Pointed.mk B l s σ ε =
      (((b.toFun (l σ.face0.face3) (l σ.face2.face1) *
        (b.toFun (l σ.face0.face3) (l σ.face0.face1))⁻¹) ^ (ε : ℤ) : kˣ) : k) := by
  rw [fifteenJ_eq_symbol]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [eq_self, CraneYetter.IsInvariantValue.symbol_pointed_of_positive B hθ hd l s hs]
    simp
  · rw [show ((-1 : ℤˣ) = 1) = False from eq_false (by decide),
      CraneYetter.IsInvariantValue.symbol_pointed_of_not_positive B hθ hd l s hs]
    simp [mul_comm]

attribute [local instance] TensorCat.Pointed.fact_prime_seven

open CraneYetter.IsInvariantValue in
/-- For the bicharacter `2 ^ (x y)` on `ℤ/3` over `ℤ/7`, which is not symmetric, a state with the
labels `1`, `1`, `0` on the triangles `123`, `034`, `134` has the symbol `2` on the 4-simplex with
the orientation of its vertex order and `4` with the opposite one. -/
theorem fifteenJ_bicharThree :
    fifteenJ (ZMod 7) (TensorCat.Pointed.quadraticTwist Pointed.bicharThree) TensorCat.Pointed.mk
        unitBases coboundaryLabel coboundaryState fullFourSimplex 1 = 2 ∧
      fifteenJ (ZMod 7) (TensorCat.Pointed.quadraticTwist Pointed.bicharThree)
        TensorCat.Pointed.mk unitBases coboundaryLabel coboundaryState fullFourSimplex (-1) =
          4 := by
  rw [fifteenJ_eq_symbol, fifteenJ_eq_symbol, eq_self,
    show ((-1 : ℤˣ) = 1) = False from eq_false (by decide)]
  exact symbol_bicharThree_coboundaryState

end Symbol

section Colouring

open _root_.CraneYetter _root_.CraneYetter.IsInvariantValue SharedLemmasB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

open Classical in
/-- The symbol of a 4-simplex is linear in each of the morphisms that stand for dual vectors. -/
theorem symbolHom_smul [MonoidalPreadditive C] [MonoidalLinear k C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hθ : IsRibbon θ) {V I : Type*}
    [LinearOrder V] {K : PreAbstractSimplicialComplex V} (S : I → C) (l : K.OrdTriangle → I)
    (ξ : K.OrdFourSimplex) (positive : Prop) (u : ∀ τ, FusionSpace S l τ)
    (g : ∀ τ, CoFusionSpace S l τ) (r : K.OrdTetrahedron → k) :
    symbolHom k θ S l ξ positive u (fun τ => r τ • g τ) =
      (if positive then r ξ.face1 * r ξ.face3 else r ξ.face0 * r ξ.face2 * r ξ.face4) *
        symbolHom k θ S l ξ positive u g := by
  unfold symbolHom
  split_ifs
  · refine ((fifteenJ.isLinearMap_network₃ hunit θ _ _ _ _).map_smul _ _).trans ?_
    rw [mul_comm (r ξ.face1), mul_assoc]
    exact congrArg _ ((fifteenJ.isLinearMap_network₁ hunit θ _ _ _ _).map_smul _ _)
  · refine ((fifteenJ.isLinearMap_networkMirror₀ hunit hθ _ _ _ _).map_smul _ _).trans ?_
    rw [mul_assoc, mul_assoc]
    refine congrArg _ (((fifteenJ.isLinearMap_networkMirror₂ hunit hθ _ _ _ _).map_smul _ _).trans
      (congrArg _ ?_))
    exact (fifteenJ.isLinearMap_networkMirror₄ hunit hθ _ _ _ _).map_smul _ _

variable (hθ : IsPremodular k θ) {S : SimpleClass C → C}
  (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
  (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)
  {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
  (B : ∀ a b c, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))

include hθ hS hend

open Classical in
/-- The dumbbells of a tetrahedron in the two directions are dual for the trace, up to the dimension
of the label. -/
theorem trace_dumbbell {a₀ a₁ a₂ a₃ : SimpleClass C} (m n : Σ j, ι a₀ a₂ j × ι a₁ a₃ j) :
    endScalar k (ribbonTrace θ (dumbbell S B m ≫
      ((ribbonScalarDim k θ (S n.1))⁻¹ • dumbbellBack S B n))) = if m = n then 1 else 0 := by
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have := IsLocallyFinite.hasKernels k C
  have h0 : ∀ X : C, endScalar k (ribbonTrace θ (0 : X ⟶ X)) = 0 := fun X => by
    rw [← zero_smul k (0 : X ⟶ X), endScalar_ribbonTrace_smul hF.unit_end, zero_mul]
  obtain ⟨a, i, j⟩ := m
  obtain ⟨a', i', j'⟩ := n
  have h : dumbbell S B ⟨a, i, j⟩ ≫ dumbbellBack S B ⟨a', i', j'⟩ =
      (β_ (S a₃) (S a₁)).hom ≫ (B _ _ _ j ≫ (fifteenJ.splitting k (B a₀ a₂ a) i ≫ B _ _ _ i') ≫
        fifteenJ.splitting k (B _ _ _) j') ≫ (β_ (S a₃) (S a₁)).inv := by
    simp [dumbbell, dumbbellBack]
  rw [Linear.comp_smul, endScalar_ribbonTrace_smul hF.unit_end, h, ribbonTrace_comm,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  by_cases ha : a = a'
  · subst ha
    rw [splitting_comp_basis hS hend]
    by_cases hi : i' = i
    · subst hi
      rw [if_pos rfl, Category.id_comp, ribbonTrace_comm, splitting_comp_basis hS hend]
      by_cases hj : j = j'
      · subst hj
        rw [if_pos rfl, if_pos rfl]
        exact inv_mul_cancel₀ (ribbonScalarDim_simple_ne_zero hS hend hθ a)
      · rw [if_neg hj, h0, mul_zero, if_neg (by simpa using hj)]
    · rw [if_neg hi, Limits.zero_comp, Limits.comp_zero, h0, mul_zero,
        if_neg (by simp [Ne.symm hi])]
  · rw [simple_hom_eq_zero hS ha (fifteenJ.splitting k (B a₀ a₂ a) i ≫ B a₀ a₂ a' i'),
      Limits.zero_comp, Limits.comp_zero, h0, mul_zero, if_neg (by simp [ha])]

/-- The dumbbells of a tetrahedron form a basis of its fusion space, and up to the dimensions of the
labels those in the other direction are the dual vectors. -/
theorem exists_basis_dumbbell (a₀ a₁ a₂ a₃ : SimpleClass C) :
    ∃ D : Module.Basis (Σ j, ι a₀ a₂ j × ι a₁ a₃ j) k (S a₃ ⊗ S a₁ ⟶ S a₂ ⊗ S a₀),
      ∀ n, D n = dumbbell S B n ∧
        dualVector k θ D n = (ribbonScalarDim k θ (S n.1))⁻¹ • dumbbellBack S B n := by
  classical
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hfin := fun X Y : C => hF.finite_hom X Y
  have : ∀ a b c, Fintype (ι a b c) := fun a b c => by
    have := Module.Finite.finite_basis (B a b c)
    exact Fintype.ofFinite _
  have h : Module.DualBases (dumbbell S B (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)) fun n =>
      (tracePairing hF.unit_end θ _ _).flip
        ((ribbonScalarDim k θ (S n.1))⁻¹ • dumbbellBack S B n) := by
    refine ⟨fun n => ?_, fun n m hnm => ?_, fun {f g} hfg => ?_, fun _ => Set.toFinite _⟩
    · exact (trace_dumbbell hθ hS hend B n n).trans (if_pos rfl)
    · exact (trace_dumbbell hθ hS hend B m n).trans (if_neg hnm.symm)
    · rw [← sum_trace_smul_dumbbell hθ hS hend B f, ← sum_trace_smul_dumbbell hθ hS hend B g]
      exact Finset.sum_congr rfl fun n _ => congrArg (· • dumbbell S B n) (hfg n)
  refine ⟨h.basis, fun n => ⟨congrFun h.coe_basis n, Eq.symm ?_⟩⟩
  refine (eq_dualVector_iff_of_isPremodular hθ
    (fun X _ => finrank_end_eq_one_of_simple hS hend X) _ _ _).2 fun m => ?_
  rw [h.coe_basis]
  convert trace_dumbbell hθ hS hend B m n

/-- **The 15j symbol of Crane, Kauffman and Yetter.** In their colourings a tetrahedron has a label
and two basis vectors, which make a dumbbell. The dumbbells of a tetrahedron form a basis of its
fusion space, and for these bases the symbol of a 4-simplex is that of Crane, Kauffman and Yetter
divided by the dimensions of the labels of the tetrahedra that carry dual vectors. -/
theorem fifteenJ_colouring {X : Type*} [TopologicalSpace X] {T : TriangulationB X} :
    ∃ D : ∀ (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C)
        (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
        Module.Basis (Σ j, ι (l τ.face0) (l τ.face2) j × ι (l τ.face1) (l τ.face3) j) k
          (FusionSpace S l τ),
      (∀ l τ n, D l τ n = dumbbell S B n) ∧ ∀ (o : T.Orientation 4)
        (c : Colouring T.complex.toPreAbstractSimplicialComplex (SimpleClass C) ι)
        (σ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex),
        _root_.CraneYetter.fifteenJ k θ S B o c σ =
          (if o.sign (ordFourSimplexEquiv.symm σ) = 1 then
            ribbonScalarDim k θ (S (c.tet σ.face1)) * ribbonScalarDim k θ (S (c.tet σ.face3))
          else ribbonScalarDim k θ (S (c.tet σ.face0)) * ribbonScalarDim k θ (S (c.tet σ.face2)) *
            ribbonScalarDim k θ (S (c.tet σ.face4))) *
          fifteenJ k θ S D c.face (fun τ => ⟨c.tet τ, c.plus τ, c.minus τ⟩) σ
            (o.sign (ordFourSimplexEquiv.symm σ)) := by
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have hd := ribbonScalarDim_simple_ne_zero hS hend hθ
  have hout : ∀ (c : Colouring T.complex.toPreAbstractSimplicialComplex (SimpleClass C) ι) τ,
      fifteenJ.outward k S B c τ = (dumbbellBack S B ⟨c.tet τ, c.plus τ, c.minus τ⟩)ᘁ :=
    fun c τ => by
      simp only [fifteenJ.outward, dumbbellBack, comp_rightAdjointMate, Category.assoc]
  choose D hD hD' using exists_basis_dumbbell hθ hS hend B
  refine ⟨fun l τ => D _ _ _ _, fun l τ n => hD _ _ _ _ n, fun o c σ => ?_⟩
  obtain ⟨t, rfl⟩ := ordFourSimplexEquiv.surjective σ
  rw [_root_.CraneYetter.fifteenJ_eq_symbol S B hθ.2, Equiv.symm_apply_apply]
  have hsign : (∃ s : T.Simplex 4, (∀ i, s.vertex i = (ordFourSimplexEquiv t).toFun i) ∧
      o.sign s = 1) = (o.sign t = 1) :=
    propext (ordFourSimplexEquiv_mem_iff o
      {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1} (fun _ => Iff.rfl) t)
  have hu := fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
    hD (c.face τ.face0) (c.face τ.face1) (c.face τ.face2) (c.face τ.face3)
      ⟨c.tet τ, c.plus τ, c.minus τ⟩
  have hg := fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
    hD' (c.face τ.face0) (c.face τ.face1) (c.face τ.face2) (c.face τ.face3)
      ⟨c.tet τ, c.plus τ, c.minus τ⟩
  unfold fifteenJ
  rw [hsign, symbol_eq_symbolHom, funext hu, funext hg, symbolHom_smul hF.unit_end hθ.2]
  have h : fifteenJ.symbol k θ S B c (ordFourSimplexEquiv t) (o.sign t = 1) =
      symbolHom k θ S c.face (ordFourSimplexEquiv t) (o.sign t = 1)
        (fun τ => dumbbell S B ⟨c.tet τ, c.plus τ, c.minus τ⟩)
        fun τ => dumbbellBack S B ⟨c.tet τ, c.plus τ, c.minus τ⟩ := by
    unfold fifteenJ.symbol symbolHom
    simp only [hout]
    rfl
  rw [h, ← mul_assoc]
  refine (one_mul _).symm.trans (congrArg (· * _) ?_)
  split_ifs <;> field_simp [hd]

end Colouring

end Published2.CraneYetter.FifteenJSanity
