/-
The sum over states with bases of the fusion spaces as the sum over networks.
-/
import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.CraneYetter.InvariantValue
import Canon.Lemmas.CategoryTheory.AdjointMate
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.Network
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterNetworks

/-!
# The states with fusion spaces and the invariant of the combinatorial manifold

A basis vector of the fusion space of a tetrahedron `abcd`, conjugated by the braidings of the two
pairs of faces, is a map `acd ⊗ abc ⟶ bcd ⊗ abd`, and its dual vector becomes the trace dual of
this map.  The symbol of a 4-simplex is the value of the network on these maps, so the sum over
states is the sum over networks and does not depend on the objects or the bases.

## Main results

* `HandleCalculus.ChainMail.symbol_eq_networkValue`: one symbol.
* `HandleCalculus.ChainMail.stateSum_eq_craneYetterInvariant`: the sum over states.
* `HandleCalculus.ChainMail.exists_eq_craneYetterInvariant_of_isInvariantValue`: every value.
-/

noncomputable section

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex Module
open CraneYetter.Bridge (combinatorialFourManifold orderedComplex triangleEquiv tetrahedronEquiv
  fourSimplexEquiv simplexEquiv)
open CraneYetter.IsInvariantValue (FusionSpace dualVector)

namespace HandleCalculus.ChainMail

universe w v u i j w'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)

include hθ in
/-- The dual vectors for the trace of the twist are the dual basis of the trace pairing. -/
theorem dualVector_eq_pairingDualBasis {X Y : C} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis κ k (X ⟶ Y)) (i : κ) :
    dualVector k θ b i = Canon.pairingDualBasis (Canon.StateSum.homTracePairing k X Y)
      (Canon.StateSum.homTracePairing_flip_bijective k X Y) b i := by
  have hp : ∀ (g : Y ⟶ X) (j : κ), TensorCat.endScalar k (TensorCat.ribbonTrace θ (b j ≫ g)) =
      Canon.StateSum.homTracePairing k X Y (b j) g := fun g j => by
    rw [← CraneYetter.Bridge.catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
    rfl
  have hd := fun g : Y ⟶ X => Canon.eq_pairingDualBasis (Canon.StateSum.homTracePairing k X Y)
    (Canon.StateSum.homTracePairing_flip_bijective k X Y) b i g
  have h : ∃! g : Y ⟶ X, ∀ j, TensorCat.endScalar k (TensorCat.ribbonTrace θ (b j ≫ g)) =
      if j = i then 1 else 0 :=
    ⟨_, fun j => (hp _ j).trans (Canon.pairing_pairingDualBasis _ _ _ _ _),
      fun g hg => hd g fun j => (hp g j).symm.trans (hg j)⟩
  unfold dualVector
  split
  case isFalse h' => exact absurd (by convert h) h'
  case isTrue h' =>
    exact hd _ fun j => (hp _ j).symm.trans (by convert h'.choose_spec.1 j)

/-- The map `b' ⊗ a' ⟶ d' ⊗ c'` of a map `a' ⊗ b' ⟶ c' ⊗ d'`: conjugate by the braidings. -/
def upEquiv (a b c d : C) : (a ⊗ b ⟶ c ⊗ d) ≃ₗ[k] (b ⊗ a ⟶ d ⊗ c) :=
  Linear.homCongr k (β_ a b) (β_ c d)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C] in
theorem upEquiv_apply {a b c d : C} (g : a ⊗ b ⟶ c ⊗ d) :
    upEquiv (k := k) a b c d g = (β_ a b).inv ≫ g ≫ (β_ c d).hom := by
  simp [upEquiv, Linear.homCongr_apply]

include hθ in
/-- Conjugation by the braidings takes dual vectors to dual vectors. -/
theorem pairingDualBasis_upEquiv {a b c d : C} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Basis κ k (a ⊗ b ⟶ c ⊗ d)) (i : κ) :
    Canon.pairingDualBasis (Canon.StateSum.homTracePairing k (b ⊗ a) (d ⊗ c))
        (Canon.StateSum.homTracePairing_flip_bijective k _ _) (B.map (upEquiv a b c d)) i =
      (β_ c d).inv ≫ dualVector k θ B i ≫ (β_ a b).hom := by
  rw [dualVector_eq_pairingDualBasis hθ]
  refine (Canon.eq_pairingDualBasis _ _ _ _ _ fun j => ?_).symm
  rw [← Canon.pairing_pairingDualBasis (Canon.StateSum.homTracePairing k (a ⊗ b) (c ⊗ d))
    (Canon.StateSum.homTracePairing_flip_bijective k _ _) B j i, Basis.map_apply, upEquiv_apply]
  show Canon.endScalar k (Canon.catTrace _) = Canon.endScalar k (Canon.catTrace _)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [Canon.catTrace_comp_comm]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

section Network

variable {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

include hθ in
/-- The closed network is the positive network on the conjugated maps. -/
theorem endScalar_network_eq (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃)
    (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄) (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄)
    (d₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) (d₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) :
    TensorCat.endScalar k (CraneYetter.fifteenJ.network θ u₄ u₂ u₀ (d₃ᘁ) (d₁ᘁ)) =
      Canon.StateSum.fifteenJPos k ((β_ _ _).inv ≫ u₄ ≫ (β_ _ _).hom)
        ((β_ _ _).inv ≫ u₂ ≫ (β_ _ _).hom) ((β_ _ _).inv ≫ u₀ ≫ (β_ _ _).hom)
        ((β_ _ _).inv ≫ d₃ ≫ (β_ _ _).hom) ((β_ _ _).inv ≫ d₁ ≫ (β_ _ _).hom) := by
  rw [CraneYetter.network_eq_ribbonTrace θ u₄ u₂ u₀ (d₃ᘁ) (d₁ᘁ) ((β_ _ _).inv ≫ u₄)
      ((β_ _ _).inv ≫ u₂) ((β_ _ _).inv ≫ u₀) (d₃ ≫ (β_ _ _).hom) (d₁ ≫ (β_ _ _).hom)
      (by simp) (by simp) (by simp) (by rw [leftAdjointMate_rightAdjointMate]; simp)
      (by rw [leftAdjointMate_rightAdjointMate]; simp),
    ← CraneYetter.Bridge.catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
  change Canon.StateSum.tenJPos k _ _ _ _ _ = _
  simp only [Canon.StateSum.tenJPos_eq_fifteenJPos, Category.assoc]

include hθ in
/-- The mirror image of the closed network is the negative network on the conjugated maps. -/
theorem endScalar_networkMirror_eq (hr : TensorCat.IsRibbon θ)
    (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄) (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄)
    (d₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) (d₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄)
    (d₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) :
    TensorCat.endScalar k (CraneYetter.fifteenJ.networkMirror θ u₁ u₃ (d₀ᘁ) (d₂ᘁ) (d₄ᘁ)) =
      Canon.StateSum.fifteenJNeg k ((β_ _ _).inv ≫ u₁ ≫ (β_ _ _).hom)
        ((β_ _ _).inv ≫ u₃ ≫ (β_ _ _).hom) ((β_ _ _).inv ≫ d₀ ≫ (β_ _ _).hom)
        ((β_ _ _).inv ≫ d₂ ≫ (β_ _ _).hom) ((β_ _ _).inv ≫ d₄ ≫ (β_ _ _).hom) := by
  rw [CraneYetter.networkMirror_eq_ribbonTrace θ hr u₁ u₃ (d₀ᘁ) (d₂ᘁ) (d₄ᘁ) ((β_ _ _).inv ≫ u₁)
      ((β_ _ _).inv ≫ u₃) (d₀ ≫ (β_ _ _).hom) (d₂ ≫ (β_ _ _).hom) (d₄ ≫ (β_ _ _).hom)
      (by simp) (by simp) (by rw [leftAdjointMate_rightAdjointMate]; simp)
      (by rw [leftAdjointMate_rightAdjointMate]; simp)
      (by rw [leftAdjointMate_rightAdjointMate]; simp),
    ← CraneYetter.Bridge.catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
  change Canon.StateSum.tenJNeg k _ _ _ _ _ = _
  simp only [Canon.StateSum.tenJNeg_eq_fifteenJNeg, Category.assoc]

end Network

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)
  {I : Type i} {S : I → C}
  {κ : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
    T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type j}
  (B : ∀ l τ, Basis (κ l τ) k (FusionSpace S l τ))

include hθ in
/-- The symbol of a 4-simplex in a state is the value of the network on the conjugated basis
vectors of the state and their trace duals. -/
theorem symbol_eq_networkValue (hr : TensorCat.IsRibbon θ) [∀ l τ, Fintype (κ l τ)]
    [∀ l τ, DecidableEq (κ l τ)]
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) (p : ∀ τ, κ l τ)
    (η : (orderedComplex T).Simplex 4) :
    CraneYetter.IsInvariantValue.symbol k θ S B l p (fourSimplexEquiv η)
        (∃ t : T.Simplex 4, (∀ i, t.vertex i = (fourSimplexEquiv η).toFun i) ∧ oT.sign t = 1) =
      Canon.StateSum.networkValue k S (M := combinatorialFourManifold T hT oT)
        (fun σ => l (triangleEquiv σ))
        (fun τ => (B l (tetrahedronEquiv τ)).map (upEquiv _ _ _ _) (p (tetrahedronEquiv τ)))
        (fun τ => Canon.pairingDualBasis (Canon.StateSum.homTracePairing k _ _)
          (Canon.StateSum.homTracePairing_flip_bijective k _ _)
          ((B l (tetrahedronEquiv τ)).map (upEquiv _ _ _ _)) (p (tetrahedronEquiv τ))) η := by
  have hP : (∃ t : T.Simplex 4, (∀ i, t.vertex i = (fourSimplexEquiv η).toFun i) ∧
      oT.sign t = 1) ↔ (combinatorialFourManifold T hT oT).sign η = 1 := by
    have hv : ∀ i, (simplexEquiv T 4 η).vertex i = (fourSimplexEquiv η).toFun i := fun i => by
      rw [CraneYetter.Bridge.vertex_simplexEquiv]
      fin_cases i <;> rfl
    exact ⟨fun ⟨s, hs, h⟩ => ((congrArg oT.sign (CraneYetter.simplex_eq_of_vertex_eq
      fun i => (hs i).trans (hv i).symm)).symm.trans h), fun h => ⟨_, hv, h⟩⟩
  simp only [pairingDualBasis_upEquiv hθ, Basis.map_apply, upEquiv_apply]
  unfold CraneYetter.IsInvariantValue.symbol
  by_cases h : (combinatorialFourManifold T hT oT).sign η = 1
  · rw [if_pos (hP.2 h)]
    refine (endScalar_network_eq hθ _ _ _ _ _).trans ?_
    unfold Canon.StateSum.networkValue
    exact (if_pos h).symm
  · rw [if_neg fun h' => h (hP.1 h')]
    refine (endScalar_networkMirror_eq hθ hr _ _ _ _ _).trans ?_
    unfold Canon.StateSum.networkValue
    exact (if_neg h).symm

include hθ in
open Classical in
/-- For a complete family, the sum over states is the sum of Crane, Yetter and Kauffman. -/
theorem stateSum_eq_craneYetterSum [Fintype I] (hJ : Canon.IsCompleteSimpleFamily k S)
    (hr : TensorCat.IsRibbon θ) [∀ l τ, Fintype (κ l τ)] [∀ l τ, DecidableEq (κ l τ)]
    (B₀ : Canon.StateSum.VertexBases k S) :
    CraneYetter.IsInvariantValue.stateSum k θ S B oT =
      Canon.StateSum.craneYetterSum k S (combinatorialFourManifold T hT oT) B₀ := by
  let M := combinatorialFourManifold T hT oT
  let : Fintype T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Fintype.ofEquiv _ (triangleEquiv (T := T))
  let : Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    Fintype.ofEquiv _ (tetrahedronEquiv (T := T))
  let E : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) ≃ (M.Simplex 2 → I) :=
    triangleEquiv.symm.arrowCongr (Equiv.refl I)
  rw [Canon.StateSum.craneYetterSum_eq_sum_networkValue hJ B₀ fun f τ =>
    Module.finBasis k (Canon.StateSum.UpSpace S f τ)]
  unfold CraneYetter.IsInvariantValue.stateSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma, Finset.mul_sum,
    ← E.sum_comp]
  refine Finset.sum_congr (Finset.ext fun l => iff_of_true (Finset.mem_univ _)
    (Finset.mem_univ _)) fun l _ => ?_
  let b : ∀ τ : M.Simplex 3, Basis (κ l (tetrahedronEquiv τ)) k
      (Canon.StateSum.UpSpace S (E l) τ) := fun τ =>
    (B l (tetrahedronEquiv τ)).map (upEquiv _ _ _ _)
  let : ∀ τ : M.Simplex 3, Fintype (κ l (tetrahedronEquiv τ)) := fun _ => inferInstance
  let : ∀ τ : M.Simplex 3, DecidableEq (κ l (tetrahedronEquiv τ)) := fun _ => inferInstance
  have hb := (Canon.pairingContraction_eq_sum (κ := fun τ : M.Simplex 3 => κ l (tetrahedronEquiv τ)) (fun τ => Canon.StateSum.homTracePairing k _ _)
      (fun τ => Canon.StateSum.homTracePairing_flip_bijective k _ _)
      (Canon.StateSum.networkMultilinear k S (E l)) b).symm.trans
    (Canon.pairingContraction_eq_sum (fun τ => Canon.StateSum.homTracePairing k _ _)
      (fun τ => Canon.StateSum.homTracePairing_flip_bijective k _ _)
      (Canon.StateSum.networkMultilinear k S (E l))
      fun τ => Module.finBasis k (Canon.StateSum.UpSpace S (E l) τ))
  have hexp : ((T.numVertices : ℤ) -
      (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) =
      (Fintype.card (M.Simplex 0) : ℤ) - Fintype.card (M.Simplex 1) := by
    rw [← Nat.card_congr CraneYetter.Bridge.edgeEquiv, Nat.card_eq_fintype_card,
      Canon.StateSum.card_simplex_zero, Fintype.card_fin]
    rfl
  have hdim : ∑ a, TensorCat.ribbonScalarDim k θ (S a) ^ 2 =
      Canon.StateSum.familyDimension k S := by
    simp only [Canon.StateSum.familyDimension,
      ← CraneYetter.Bridge.qdim_eq_ribbonScalarDim hθ]
  rw [hexp, hdim, mul_assoc]
  refine congrArg (_ * ·) ?_
  dsimp only
  have hl : (∏ᶠ f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        TensorCat.ribbonScalarDim k θ (S (l f))) = ∏ σ, Canon.qdim k (S (E l σ)) := by
    rw [← finprod_comp_equiv triangleEquiv, finprod_eq_prod_of_fintype]
    exact Finset.prod_congr (Finset.ext fun _ => iff_of_true (Finset.mem_univ _)
      (Finset.mem_univ _)) fun σ _ => (CraneYetter.Bridge.qdim_eq_ribbonScalarDim hθ _).symm
  simp only [hl, ← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  let P : (∀ τ, κ l τ) ≃ ∀ τ : M.Simplex 3, κ l (tetrahedronEquiv τ) :=
    (Equiv.piCongrLeft (κ l) tetrahedronEquiv).symm
  refine Eq.trans ?_ hb
  refine Fintype.sum_equiv P _ _ fun p => ?_
  rw [← finprod_comp_equiv fourSimplexEquiv, finprod_eq_prod_of_fintype]
  exact Finset.prod_congr (Finset.ext fun _ => iff_of_true (Finset.mem_univ _)
    (Finset.mem_univ _)) fun η _ => symbol_eq_networkValue hθ hT oT B hr l p η

end HandleCalculus.ChainMail

namespace HandleCalculus.ChainMail

universe w v u j w'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.IsFusionCategory k C] [Finite (Canon.SimpleClass C)]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] {θ : 𝟭 C ≅ 𝟭 C}
  {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)

/-- **The sum over states with fusion spaces is the invariant of the combinatorial manifold**,
whatever simple objects, one from each class, and whatever bases. -/
theorem stateSum_eq_craneYetterInvariant (hr : TensorCat.IsRibbon θ)
    {S : TensorCat.SimpleClass C → C}
    (hS : ∀ a, ∃ _ : Simple (S a), TensorCat.SimpleClass.mk (S a) = a)
    {κ : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → TensorCat.SimpleClass C) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type j}
    [hκ : ∀ l τ, Fintype (κ l τ)]
    (B : ∀ l τ, Basis (κ l τ) k (FusionSpace S l τ)) :
    letI := TensorCat.toOtherRibbonCategory θ hr
    ∀ [NeZero (Canon.sphericalDim k C)], CraneYetter.IsInvariantValue.stateSum k θ S B oT =
      Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) := by
  classical
  let _ := TensorCat.toOtherRibbonCategory θ hr
  intro _
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  let : ∀ (l : _ → Canon.SimpleClass C) τ, Fintype (κ l τ) := hκ
  have hJ := CraneYetter.Bridge.isCompleteSimpleFamily_of_mk_eq (k := k) hS
  refine (stateSum_eq_craneYetterSum (S := fun a : Canon.SimpleClass C => S a) (fun _ => rfl) hT oT
    B hJ hr fun _ _ _ => Module.finBasis k _).trans ?_
  unfold Canon.craneYetterInvariant
  convert! Canon.StateSum.craneYetterSum_eq_of_isCompleteSimpleFamily
    hJ (Canon.isCompleteSimpleFamily_rep k) _ _

section Manifold

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {K : TriangulationB M}
  (hK : Canon.SimplicialComplex.IsCombinatorialFourManifold K.complex)

/-- Every value of the sum over states is the invariant of the combinatorial manifold, for signs
that give a fundamental cycle. -/
theorem exists_eq_craneYetterInvariant_of_isInvariantValue (hr : TensorCat.IsRibbon θ) {z : k}
    (h : CraneYetter.IsInvariantValue k θ M o K z) :
    letI := TensorCat.toOtherRibbonCategory θ hr
    ∀ [NeZero (Canon.sphericalDim k C)],
      ∃ oK : K.Orientation 4, Manifold.IsFundamentalCycle o oK.singularChain ∧
        z = Canon.craneYetterInvariant k C (combinatorialFourManifold K hK oK) := by
  let _ := TensorCat.toOtherRibbonCategory θ hr
  intro _
  obtain ⟨S, B, oK, -, hS, -, -, hoK, rfl⟩ := h
  exact ⟨oK, hoK, stateSum_eq_craneYetterInvariant hK oK hr hS B⟩

end Manifold

end HandleCalculus.ChainMail

end
