import Canon.StandardForms.AnySize.Algebras.Proofs.AdjointDualBasis
import Canon.StandardForms.AnySize.Algebras.Proofs.BarCells
import Canon.StandardForms.AnySize.Algebras.Proofs.BasisSplitting
import Canon.StandardForms.AnySize.Algebras.Proofs.FamilyAdjoints
import Canon.StandardForms.AnySize.Algebras.Proofs.Objects
import Canon.StandardForms.AnySize.Algebras.Proofs.VertexReading
import Canon.Lemmas.Frobenius.SeparableFinite
import Canon.Lemmas.HigherCat.AdjunctionNamed

/-!
# The algebra of duality data with adjointable unit and counit

An adjunction of the bar construction of the families is a family over four labels with four
families of one step over two labels.  When the bimodules of the unit and of the counit are
projective on the right, respectively on the left, the composite of the two whiskerings in a
triangle identity is split over the algebra and its copy, and the copy is carried back to the
algebra by an invertible bimodule.  So the algebra is separable, hence finite dimensional.

## Main results

* `StandardForms.AnySize.Algebras.finite_and_isSeparableAlgebra_of_unitCounitCellOf`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat Bicategory Morita

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

open Labels

variable {k : Type u} [Field k]

namespace Chain

/-- Equal chains without steps have the same unit vector. -/
theorem one_coe_of_atVertex {p : ℕ} {C : Chain k p} {i : Fin (p + 1)} {D : Chain k 0}
    (h : C.atVertex i = D) : vec (C.one i) = vec (D.one 0) := by
  subst h
  rfl

/-- A chain of one step marked by equal chains at its ends. -/
abbrev castEdge (C : Chain k 1) {X Y : Chain k 0} (hX : C.atVertex 0 = X) (hY : C.atVertex 1 = Y) :
    MarkedEdge (X.vertexAlg 0) (Y.vertexAlg 0) :=
  ⟨C, vertexCast hX, vertexCast hY⟩

/-- An isomorphism that keeps the vectors at the ends is one of marked edges. -/
def castEdgeIso {C D : Chain k 1} (φ : C ≅ D)
    (hφ : ∀ (i : Fin 2) (x : C.car i i le_rfl),
      vec (Hom.app φ.hom le_rfl x) = vec x)
    {X Y : Chain k 0} (hX : C.atVertex 0 = X) (hY : C.atVertex 1 = Y)
    (hX' : D.atVertex 0 = X) (hY' : D.atVertex 1 = Y) :
    C.castEdge hX hY ≅ D.castEdge hX' hY' :=
  MarkedEdge.isoMk φ (app_vertexCast φ.hom (hφ 0) hX hX') (app_vertexCast φ.hom (hφ 1) hY hY')

/-- The vertices of a constant edge are its chain. -/
theorem atVertex_const (X : Chain k 0) (i : Fin 2) :
    ((Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X).atVertex i = X := by
  have h : ((SimplexCategory.σ (0 : Fin 1)).toOrderHom.comp
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom : Fin 1 →o Fin 1) = OrderHom.id :=
    OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  exact (congrArg (fun θ => (Chain.restrict θ).obj X) h).trans rfl

/-- The constant edge, marked by its chain. -/
def constCastIso (X : Chain k 0) :
    ((Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X).castEdge
      (X.atVertex_const 0) (X.atVertex_const 1) ≅ X.constEdge :=
  MarkedEdge.isoMk (Iso.refl _) (fun a => vec_injective (vertexCast_coe (X.atVertex_const 0) a))
    fun a => vec_injective (vertexCast_coe (X.atVertex_const 1) a)

end Chain

/-- The product with the unit at the empty set does nothing. -/
theorem Family.mul_one_empty {m p : ℕ} (G : Family k m p) {S : Labels m} {i : Fin (p + 1)}
    (x : (G.chain S).car i i le_rfl) :
    G.mul (isPartition_empty S) le_rfl x ((G.chain (Labels.empty m)).one i) = x := by
  rw [← G.gen_self, G.mul_gen]

/-- The product with the unit at a set that is empty keeps the vector. -/
theorem Family.coe_mul_one {m p : ℕ} (G : Family k m p) {S T U : Labels m}
    (h : IsPartition S T U) (hT : T = Labels.empty m) {i : Fin (p + 1)}
    (x : (G.chain S).car i i le_rfl) :
    vec (G.mul h le_rfl x ((G.chain T).one i)) = vec x := by
  subst hT
  obtain rfl : U = S := Labels.ext fun l => (h.2 l).trans ⟨fun e => e.resolve_right id, Or.inl⟩
  exact congrArg vec (G.mul_one_empty x)

/-- The product of the unit at a set that is empty keeps the vector. -/
theorem Family.coe_one_mul {m p : ℕ} (G : Family k m p) {S T U : Labels m}
    (h : IsPartition T S U) (hT : T = Labels.empty m) {i : Fin (p + 1)}
    (x : (G.chain S).car i i le_rfl) :
    vec (G.mul h le_rfl ((G.chain T).one i) x) = vec x := by
  rw [G.mul_comm h]
  exact G.coe_mul_one h.symm hT x

/-- An operator of the first direction acts on an arrow by pulling back the family. -/
theorem barColumns_map_columnArrow {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (E : Family k b 1) :
    HoArrow.map ((barColumns (familyFunctor k)).map θ.op)
        (columnArrow (S := (familyFunctor k).obj (b : ℕ)) E) =
      columnArrow (S := (familyFunctor k).obj (a : ℕ))
        ((Family.pull OrderHom.id (cutIndex θ.toOrderHom) (cutIndex_zero _)).obj E) :=
  map_columnArrow ((familyFunctor k).map (SegalGamma.ofSimplex.map θ.op)) E

/-- The labels of the edge from `a` to `b` of a 4-simplex. -/
abbrev pairLabels (a b : Fin 5) : Labels 4 :=
  Labels.preimage (cutIndex (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).toOrderHom)
    (cutIndex_zero _) (single (0 : Fin 1))

/-- The labels of a face of a triangle. -/
abbrev faceLabels (j : Fin 3) : Labels 2 :=
  Labels.preimage (cutIndex (SimplexCategory.δ j).toOrderHom) (cutIndex_zero _) (single (0 : Fin 1))

/-- The labels of a triangle of a 4-simplex. -/
abbrev triangleMap (a b c : Fin 5) : Fin 5 → Fin 3 :=
  cutIndex (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left).toOrderHom

/-- The edge of a family on four labels. -/
abbrev edgeFamily (F : Family k 4 0) (a b : Fin 5) : Family k 1 0 :=
  (Family.pull OrderHom.id
    (cutIndex (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).toOrderHom) (cutIndex_zero _)).obj F

/-- The triangle of a family on four labels. -/
abbrev triangleFamily (F : Family k 4 0) (a b c : Fin 5) : Family k 2 0 :=
  (Family.pull OrderHom.id (triangleMap a b c) (cutIndex_zero _)).obj F

/-- The two outer faces part the labels of a triangle. -/
theorem isPartition_faceLabels : IsPartition (faceLabels 2) (faceLabels 0) (faceLabels 1) := by
  simp only [IsPartition, Labels.preimage, Labels.single]
  decide

/-- Consecutive edges part the labels of the long edge. -/
theorem isPartition_pairLabels (a b c : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) :
    IsPartition (pairLabels a b) (pairLabels b c) (pairLabels a c) := by
  revert a b c
  simp only [IsPartition, Labels.preimage, Labels.single]
  decide

/-- The labels of the faces of the triangles of a 4-simplex. -/
theorem preimage_faceLabels (a b c : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) :
    Labels.preimage (triangleMap a b c) (cutIndex_zero _) (faceLabels 2) = pairLabels a b ∧
    Labels.preimage (triangleMap a b c) (cutIndex_zero _) (faceLabels 0) = pairLabels b c ∧
    Labels.preimage (triangleMap a b c) (cutIndex_zero _) (faceLabels 1) = pairLabels a c := by
  refine ⟨Labels.ext ?_, Labels.ext ?_, Labels.ext ?_⟩ <;>
  · revert a b c
    simp only [Labels.preimage, Labels.single]
    decide

/-- A repeated vertex gives no labels. -/
theorem pairLabels_self (a : Fin 5) : pairLabels a a = Labels.empty 4 := by
  refine Labels.ext ?_
  revert a
  simp only [Labels.preimage, Labels.single, Labels.empty]
  decide

/-- The algebra of an edge of a 4-simplex. -/
abbrev edgeAlg (F : Family k 4 0) (a b : Fin 5) : Alg2 k :=
  (F.chain (pairLabels a b)).vertexAlg 0

/-- Multiplication by the unit on the right into a longer edge. -/
abbrev edgeLeft (F : Family k 4 0) (a b c : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) :
    (edgeAlg F a b).carrier →ₗ[k] (F.chain (pairLabels a c)).car 0 0 le_rfl :=
  (F.mul (isPartition_pairLabels a b c hab hbc) le_rfl).flip
    ((F.chain (pairLabels b c)).one 0)

/-- Multiplication by the unit on the left into a longer edge. -/
abbrev edgeRight (F : Family k 4 0) (a b c : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) :
    (edgeAlg F b c).carrier →ₗ[k] (F.chain (pairLabels a c)).car 0 0 le_rfl :=
  F.mul (isPartition_pairLabels a b c hab hbc) le_rfl ((F.chain (pairLabels a b)).one 0)

section Whiskering

variable {F : Family k 4 0} {W : Family k 2 1}

/-- At a vertex equal to a triangle, the chains of the faces are those of the edges. -/
theorem atVertex_of_triangle (i : Fin 2) {a b c : Fin 5} (hab : a ≤ b) (hbc : b ≤ c)
    (h : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 i).obj W = triangleFamily F a b c) :
    (W.chain (faceLabels 2)).atVertex i = F.chain (pairLabels a b) ∧
    (W.chain (faceLabels 0)).atVertex i = F.chain (pairLabels b c) ∧
    (W.chain (faceLabels 1)).atVertex i = F.chain (pairLabels a c) := by
  obtain ⟨h2, h0, h1⟩ := preimage_faceLabels a b c hab hbc
  exact ⟨(congrArg (fun G : Family k 2 0 => G.chain (faceLabels 2)) h).trans
      (congrArg F.chain h2),
    (congrArg (fun G : Family k 2 0 => G.chain (faceLabels 0)) h).trans (congrArg F.chain h0),
    (congrArg (fun G : Family k 2 0 => G.chain (faceLabels 1)) h).trans (congrArg F.chain h1)⟩

variable
  (hC0 : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 0).obj W = triangleFamily F 0 1 1)
  (hC1 : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 1).obj W = triangleFamily F 0 1 3)

include hC0 hC1 in
/-- The whiskering of the unit has a compatible dual basis on the right. -/
theorem hasRightBasis_unitWhiskering
    (hid : columnArrow (S := (familyFunctor k).obj (1 : ℕ))
        ((Family.pull OrderHom.id (cutIndex (SimplexCategory.δ (2 : Fin 3)).toOrderHom)
          (cutIndex_zero _)).obj W) =
      HoArrow.id (X := column ((familyFunctor k).obj (1 : ℕ)))
        (isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) (edgeFamily F 0 1)))
    (hT : ∃ (n : ℕ) (y : Fin n → (W.chain (faceLabels 0)).car 0 1 (Fin.zero_le 1))
      (g : Fin n → ((W.chain (faceLabels 0)).car 0 1 (Fin.zero_le 1) →ₗ[k]
        (W.chain (faceLabels 0)).car 1 1 le_rfl)),
      (∀ s x b, g s ((W.chain (faceLabels 0)).comp (Fin.zero_le 1) le_rfl x b) =
          (W.chain (faceLabels 0)).comp le_rfl le_rfl (g s x) b) ∧
        ∀ x, ∑ s, (W.chain (faceLabels 0)).comp (Fin.zero_le 1) le_rfl (y s) (g s x) = x)
    (h₀ : (W.chain (faceLabels 1)).atVertex 0 = F.chain (pairLabels 0 1))
    (h₁ : (W.chain (faceLabels 1)).atVertex 1 = F.chain (pairLabels 0 3)) :
    (W.chain (faceLabels 1)).HasRightBasis (R := (edgeAlg F 0 1).carrier) (Fin.zero_le 1)
      (Chain.vertexCast h₀).toLinearMap
      ((Chain.vertexCast h₁).toLinearMap ∘ₗ edgeLeft F 0 1 3 (by decide) (by decide)) := by
  obtain ⟨-, φ, hφ⟩ := exists_chainIso_of_columnArrow_eq
    ((id_eq_columnArrow _).symm.trans hid.symm) (single (0 : Fin 1))
  let X : Chain k 0 := F.chain (pairLabels 0 1)
  let φ' : (Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X ≅
      W.chain (faceLabels 2) := φ
  obtain ⟨-, hTr₀, -⟩ := atVertex_of_triangle 0 (show (0 : Fin 5) ≤ 1 by decide) le_rfl hC0
  obtain ⟨-, hTr₁, -⟩ := atVertex_of_triangle 1 (show (0 : Fin 5) ≤ 1 by decide)
    (show (1 : Fin 5) ≤ 3 by decide) hC1
  refine Family.hasRightBasis_mul W isPartition_faceLabels φ' hT (fun a => vec_injective ?_)
    (fun a => vec_injective ?_)
  · refine (Chain.vertexCast_coe h₀ a).trans ?_
    refine Eq.trans ?_ (coe_mul_of_vertex F _ _ W 0 hC0 isPartition_faceLabels
      (isPartition_pairLabels 0 1 1 (by decide) le_rfl)
      (preimage_faceLabels 0 1 1 (by decide) le_rfl).1
      (preimage_faceLabels 0 1 1 (by decide) le_rfl).2.1 _ _ a
      ((F.chain (pairLabels 1 1)).one 0) (hφ 0 a) (Chain.one_coe_of_atVertex hTr₀)).symm
    exact (F.coe_mul_one _ (pairLabels_self 1) a).symm
  · refine (Chain.vertexCast_coe h₁ _).trans ?_
    exact (coe_mul_of_vertex F _ _ W 1 hC1 isPartition_faceLabels
      (isPartition_pairLabels 0 1 3 (by decide) (by decide))
      (preimage_faceLabels 0 1 3 (by decide) (by decide)).1
      (preimage_faceLabels 0 1 3 (by decide) (by decide)).2.1 _ _ a
      ((F.chain (pairLabels 1 3)).one 0) (hφ 1 a) (Chain.one_coe_of_atVertex hTr₁)).symm

variable
  (hD0 : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 0).obj W = triangleFamily F 0 2 3)
  (hD1 : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 1).obj W = triangleFamily F 2 2 3)

include hD0 hD1 in
/-- The whiskering of the counit has a compatible dual basis on the left. -/
theorem hasLeftBasis_counitWhiskering
    (hid : columnArrow (S := (familyFunctor k).obj (1 : ℕ))
        ((Family.pull OrderHom.id (cutIndex (SimplexCategory.δ (0 : Fin 3)).toOrderHom)
          (cutIndex_zero _)).obj W) =
      HoArrow.id (X := column ((familyFunctor k).obj (1 : ℕ)))
        (isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) (edgeFamily F 2 3)))
    (hT : ∃ (n : ℕ) (y : Fin n → (W.chain (faceLabels 2)).car 0 1 (Fin.zero_le 1))
      (g : Fin n → ((W.chain (faceLabels 2)).car 0 1 (Fin.zero_le 1) →ₗ[k]
        (W.chain (faceLabels 2)).car 0 0 le_rfl)),
      (∀ s b x, g s ((W.chain (faceLabels 2)).comp le_rfl (Fin.zero_le 1) b x) =
          (W.chain (faceLabels 2)).comp le_rfl le_rfl b (g s x)) ∧
        ∀ x, ∑ s, (W.chain (faceLabels 2)).comp le_rfl (Fin.zero_le 1) (g s x) (y s) = x)
    (h₀ : (W.chain (faceLabels 1)).atVertex 0 = F.chain (pairLabels 0 3))
    (h₁ : (W.chain (faceLabels 1)).atVertex 1 = F.chain (pairLabels 2 3)) :
    (W.chain (faceLabels 1)).HasLeftBasis (R := (edgeAlg F 2 3).carrier) (Fin.zero_le 1)
      ((Chain.vertexCast h₀).toLinearMap ∘ₗ edgeRight F 0 2 3 (by decide) (by decide))
      (Chain.vertexCast h₁).toLinearMap := by
  obtain ⟨-, φ, hφ⟩ := exists_chainIso_of_columnArrow_eq
    ((id_eq_columnArrow _).symm.trans hid.symm) (single (0 : Fin 1))
  let X : Chain k 0 := F.chain (pairLabels 2 3)
  let φ' : (Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X ≅
      W.chain (faceLabels 0) := φ
  obtain ⟨hTr₀, -, -⟩ := atVertex_of_triangle 0 (show (0 : Fin 5) ≤ 2 by decide)
    (show (2 : Fin 5) ≤ 3 by decide) hD0
  obtain ⟨hTr₁, -, -⟩ := atVertex_of_triangle 1 (le_refl (2 : Fin 5))
    (show (2 : Fin 5) ≤ 3 by decide) hD1
  refine Family.hasLeftBasis_mul W isPartition_faceLabels φ' hT (fun a => vec_injective ?_)
    (fun a => vec_injective ?_)
  · refine (Chain.vertexCast_coe h₀ _).trans ?_
    exact (coe_mul_of_vertex F _ _ W 0 hD0 isPartition_faceLabels
      (isPartition_pairLabels 0 2 3 (by decide) (by decide))
      (preimage_faceLabels 0 2 3 (by decide) (by decide)).1
      (preimage_faceLabels 0 2 3 (by decide) (by decide)).2.1 _ _
      ((F.chain (pairLabels 0 2)).one 0) a (Chain.one_coe_of_atVertex hTr₀) (hφ 0 a)).symm
  · refine (Chain.vertexCast_coe h₁ a).trans ?_
    refine Eq.trans ?_ (coe_mul_of_vertex F _ _ W 1 hD1 isPartition_faceLabels
      (isPartition_pairLabels 2 2 3 le_rfl (by decide))
      (preimage_faceLabels 2 2 3 le_rfl (by decide)).1
      (preimage_faceLabels 2 2 3 le_rfl (by decide)).2.1 _ _
      ((F.chain (pairLabels 2 2)).one 0) a (Chain.one_coe_of_atVertex hTr₁) (hφ 1 a)).symm
    exact (F.coe_one_mul _ (pairLabels_self 2) a).symm

end Whiskering

/-- Two edges that compose to the constant edge have composable bimodules with composite the
algebra. -/
theorem nonempty_compIso_id {T : Family k 1 2} {U V : Family k 1 1} {X Y : Chain k 0}
    {E : Family k 1 0} (hE : E.chain (single (0 : Fin 1)) = X)
    (h₂ : columnArrow (S := (familyFunctor k).obj (1 : ℕ)) U =
      columnArrow ((((familyFunctor k).obj (1 : ℕ)).map
        (SimplexCategory.δ (2 : Fin 3)).op).toFunctor.obj T))
    (h₀ : columnArrow (S := (familyFunctor k).obj (1 : ℕ)) V =
      columnArrow ((((familyFunctor k).obj (1 : ℕ)).map
        (SimplexCategory.δ (0 : Fin 3)).op).toFunctor.obj T))
    (h₁ : HoArrow.id (X := column ((familyFunctor k).obj (1 : ℕ)))
        (isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) E) =
      columnArrow ((((familyFunctor k).obj (1 : ℕ)).map
        (SimplexCategory.δ (1 : Fin 3)).op).toFunctor.obj T))
    (hU₀ : (U.chain (single (0 : Fin 1))).atVertex 0 = X)
    (hU₁ : (U.chain (single (0 : Fin 1))).atVertex 1 = Y)
    (hV₀ : (V.chain (single (0 : Fin 1))).atVertex 0 = Y)
    (hV₁ : (V.chain (single (0 : Fin 1))).atVertex 1 = X) :
    Nonempty (((U.chain (single (0 : Fin 1))).castEdge hU₀ hU₁).bimodule ≫
      ((V.chain (single (0 : Fin 1))).castEdge hV₀ hV₁).bimodule ≅ 𝟙 (X.vertexAlg 0)) := by
  subst hE
  obtain ⟨v2, φ2, e2⟩ := exists_chainIso_of_columnArrow_eq h₂ (single (0 : Fin 1))
  obtain ⟨v0, φ0, e0⟩ := exists_chainIso_of_columnArrow_eq h₀ (single (0 : Fin 1))
  obtain ⟨v1, φ1, e1⟩ := exists_chainIso_of_columnArrow_eq ((id_eq_columnArrow _).symm.trans h₁)
    (single (0 : Fin 1))
  let C : Chain k 2 := T.chain (single (0 : Fin 1))
  have t0 : C.atVertex 0 = E.chain (single (0 : Fin 1)) := (v2 0).symm.trans hU₀
  have t1 : C.atVertex 1 = Y := (v2 1).symm.trans hU₁
  have t2 : C.atVertex 2 = E.chain (single (0 : Fin 1)) := (v0 1).symm.trans hV₁
  obtain ⟨i2⟩ := Chain.nonempty_bimoduleIso (Chain.castEdgeIso φ2 e2 hU₀ hU₁ t0 t1)
  obtain ⟨i0⟩ := Chain.nonempty_bimoduleIso (Chain.castEdgeIso φ0 e0 hV₀ hV₁ t1 t2)
  obtain ⟨i1⟩ := Chain.nonempty_bimoduleIso ((Chain.constCastIso _).symm ≪≫
    Chain.castEdgeIso φ1 e1 (Chain.atVertex_const _ 0) (Chain.atVertex_const _ 1) t0 t2)
  let c := markedCompIso C (i := (0 : Fin 3)) (j := 1) (l := 2) (by decide) (by decide)
    (Chain.vertexCast t0) (Chain.vertexCast t1) (Chain.vertexCast t2)
  exact ⟨(whiskerRightIso i2 _ ≪≫ whiskerLeftIso _ i0) ≪≫ c.symm ≪≫ i1.symm ≪≫
    Chain.constEdgeIso _⟩

/-- The chain of the edge between two vertices of a point, read off an arrow at it. -/
theorem vertex_eq_of_src {m : ℕ} {E : Family k m 1} {G : Family k m 0}
    (h : (columnArrow (S := (familyFunctor k).obj (m : ℕ)) E).src =
      isoNervePoint (C := ((familyFunctor k).obj (m : ℕ)).obj (op ⦋0⦌)) G) :
    (vertexPull ((familyFunctor k).obj (m : ℕ)) 1 0).obj E = G :=
  isoNervePoint_injective ((src_columnArrow (S := (familyFunctor k).obj (m : ℕ)) E).symm.trans h)

/-- The chain at the end of an arrow. -/
theorem vertex_eq_of_tgt {m : ℕ} {E : Family k m 1} {G : Family k m 0}
    (h : (columnArrow (S := (familyFunctor k).obj (m : ℕ)) E).tgt =
      isoNervePoint (C := ((familyFunctor k).obj (m : ℕ)).obj (op ⦋0⦌)) G) :
    (vertexPull ((familyFunctor k).obj (m : ℕ)) 1 1).obj E = G :=
  isoNervePoint_injective ((tgt_columnArrow (S := (familyFunctor k).obj (m : ℕ)) E).symm.trans h)

/-- The composite of the two whiskerings of a triangle identity is split over the algebra of the
first edge and that of the third, when their outer faces have dual bases. -/
theorem nonempty_splitBy_whiskerings {G : Family k 4 0} {WC WD : Family k 2 1}
    (vC0 : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 0).obj WC = triangleFamily G 0 1 1)
    (vC1 : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 1).obj WC = triangleFamily G 0 1 3)
    (vD0 : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 0).obj WD = triangleFamily G 0 2 3)
    (vD1 : (vertexPull ((familyFunctor k).obj (2 : ℕ)) 1 1).obj WD = triangleFamily G 2 2 3)
    (hC2 : columnArrow (S := (familyFunctor k).obj (1 : ℕ))
        ((Family.pull OrderHom.id (cutIndex (SimplexCategory.δ (2 : Fin 3)).toOrderHom)
          (cutIndex_zero _)).obj WC) =
      HoArrow.id (X := column ((familyFunctor k).obj (1 : ℕ)))
        (isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) (edgeFamily G 0 1)))
    (hD0 : columnArrow (S := (familyFunctor k).obj (1 : ℕ))
        ((Family.pull OrderHom.id (cutIndex (SimplexCategory.δ (0 : Fin 3)).toOrderHom)
          (cutIndex_zero _)).obj WD) =
      HoArrow.id (X := column ((familyFunctor k).obj (1 : ℕ)))
        (isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) (edgeFamily G 2 3)))
    (hP : ∃ (n : ℕ) (y : Fin n → (WC.chain (faceLabels 0)).car 0 1 (Fin.zero_le 1))
      (g : Fin n → ((WC.chain (faceLabels 0)).car 0 1 (Fin.zero_le 1) →ₗ[k]
        (WC.chain (faceLabels 0)).car 1 1 le_rfl)),
      (∀ s x b, g s ((WC.chain (faceLabels 0)).comp (Fin.zero_le 1) le_rfl x b) =
          (WC.chain (faceLabels 0)).comp le_rfl le_rfl (g s x) b) ∧
        ∀ x, ∑ s, (WC.chain (faceLabels 0)).comp (Fin.zero_le 1) le_rfl (y s) (g s x) = x)
    (hQ : ∃ (n : ℕ) (y : Fin n → (WD.chain (faceLabels 2)).car 0 1 (Fin.zero_le 1))
      (g : Fin n → ((WD.chain (faceLabels 2)).car 0 1 (Fin.zero_le 1) →ₗ[k]
        (WD.chain (faceLabels 2)).car 0 0 le_rfl)),
      (∀ s b x, g s ((WD.chain (faceLabels 2)).comp le_rfl (Fin.zero_le 1) b x) =
          (WD.chain (faceLabels 2)).comp le_rfl le_rfl b (g s x)) ∧
        ∀ x, ∑ s, (WD.chain (faceLabels 2)).comp le_rfl (Fin.zero_le 1) (g s x) (y s) = x)
    {Tz : Family k 1 2}
    (hz2 : columnArrow (S := (familyFunctor k).obj (1 : ℕ))
        ((Family.pull OrderHom.id (cutIndex (SimplexCategory.δ (1 : Fin 3)).toOrderHom)
          (cutIndex_zero _)).obj WC) =
      columnArrow ((((familyFunctor k).obj (1 : ℕ)).map
        (SimplexCategory.δ (2 : Fin 3)).op).toFunctor.obj Tz))
    (hz0 : columnArrow (S := (familyFunctor k).obj (1 : ℕ))
        ((Family.pull OrderHom.id (cutIndex (SimplexCategory.δ (1 : Fin 3)).toOrderHom)
          (cutIndex_zero _)).obj WD) =
      columnArrow ((((familyFunctor k).obj (1 : ℕ)).map
        (SimplexCategory.δ (0 : Fin 3)).op).toFunctor.obj Tz)) :
    ∃ (z0 : (Tz.chain (single (0 : Fin 1))).atVertex 0 = G.chain (pairLabels 0 1))
      (z2 : (Tz.chain (single (0 : Fin 1))).atVertex 2 = G.chain (pairLabels 2 3)),
      Nonempty ((Tz.chain (single (0 : Fin 1))).SplitBy (R := (edgeAlg G 0 1).carrier)
        (R' := (edgeAlg G 2 3).carrier) (show (0 : Fin 3) ≤ 2 by decide)
        (Chain.vertexCast z0).toLinearMap (Chain.vertexCast z2).toLinearMap) := by
  obtain ⟨-, -, cC0⟩ := atVertex_of_triangle 0 (show (0 : Fin 5) ≤ 1 by decide) le_rfl vC0
  obtain ⟨-, -, cC1⟩ := atVertex_of_triangle 1 (show (0 : Fin 5) ≤ 1 by decide)
    (show (1 : Fin 5) ≤ 3 by decide) vC1
  obtain ⟨-, -, cD0⟩ := atVertex_of_triangle 0 (show (0 : Fin 5) ≤ 2 by decide)
    (show (2 : Fin 5) ≤ 3 by decide) vD0
  obtain ⟨-, -, cD1⟩ := atVertex_of_triangle 1 (le_refl (2 : Fin 5))
    (show (2 : Fin 5) ≤ 3 by decide) vD1
  have bP := hasRightBasis_unitWhiskering vC0 vC1 hC2 hP cC0 cC1
  have bQ := hasLeftBasis_counitWhiskering vD0 vD1 hD0 hQ cD0 cD1
  obtain ⟨a2, φ2, e2⟩ := exists_chainIso_of_columnArrow_eq hz2 (single (0 : Fin 1))
  obtain ⟨a0, φ0, e0⟩ := exists_chainIso_of_columnArrow_eq hz0 (single (0 : Fin 1))
  let Z : Chain k 2 := Tz.chain (single (0 : Fin 1))
  have z0 : Z.atVertex 0 = G.chain (pairLabels 0 1) := (a2 0).symm.trans cC0
  have z1 : Z.atVertex 1 = G.chain (pairLabels 0 3) := (a2 1).symm.trans cC1
  have z2 : Z.atVertex 2 = G.chain (pairLabels 2 3) := (a0 1).symm.trans cD1
  have bP' : Z.HasRightBasis (R := (edgeAlg G 0 1).carrier) (show (0 : Fin 3) ≤ 1 by decide)
      (Chain.vertexCast z0).toLinearMap
      ((Chain.vertexCast z1).toLinearMap ∘ₗ edgeLeft G 0 1 3 (by decide) (by decide)) :=
    bP.congr φ2 (fun a => Chain.app_vertexCast φ2.hom (e2 0) cC0 z0 a)
      (fun a => Chain.app_vertexCast φ2.hom (e2 1) cC1 z1 _)
  have bQ' : Z.HasLeftBasis (R := (edgeAlg G 2 3).carrier) (show (1 : Fin 3) ≤ 2 by decide)
      ((Chain.vertexCast z1).toLinearMap ∘ₗ edgeRight G 0 2 3 (by decide) (by decide))
      (Chain.vertexCast z2).toLinearMap :=
    bQ.congr φ0 (fun a => Chain.app_vertexCast φ0.hom (e0 0) cD0 z1 _)
      (fun a => Chain.app_vertexCast φ0.hom (e0 1) cD1 z2 a)
  have bS : Nonempty (Z.SplitBy (R := (edgeAlg G 0 1).carrier) (R' := (edgeAlg G 2 3).carrier)
      (le_refl (1 : Fin 3))
      ((Chain.vertexCast z1).toLinearMap ∘ₗ edgeLeft G 0 1 3 (by decide) (by decide))
      ((Chain.vertexCast z1).toLinearMap ∘ₗ edgeRight G 0 2 3 (by decide) (by decide))) :=
    Chain.nonempty_splitBy_congr (C := G.chain (pairLabels 0 3)) (D := Z.atVertex 1)
      (eqToIso z1.symm) (Family.nonempty_splitBy G
        (isPartition_pairLabels 0 1 2 (by decide) (by decide))
        (isPartition_pairLabels 1 2 3 (by decide) (by decide))
        (isPartition_pairLabels 0 2 3 (by decide) (by decide))
        (isPartition_pairLabels 0 1 3 (by decide) (by decide)) 0
        (v := edgeLeft G 0 1 3 (by decide) (by decide))
        (v' := edgeRight G 0 2 3 (by decide) (by decide)) (fun _ => rfl) fun _ => rfl)
      (fun _ => rfl) fun _ => rfl
  exact ⟨z0, z2, Chain.nonempty_splitBy_trans Z (show (0 : Fin 3) ≤ 1 by decide)
    (show (1 : Fin 3) ≤ 2 by decide) bP' bQ' bS⟩

/-- An invertible arrow between the first and the last triangle of a point restricts on the first
edges of the triangles to an edge whose bimodule has a dual basis. -/
theorem exists_dualBasis_of_inverseTriangles {G : Family k 4 0}
    {T T' : HoArrow ((barColumns (familyFunctor k)) _⦋2⦌)}
    (hTs : T.src = triangleOf (barColumns (familyFunctor k))
      (isoNervePoint (C := ((familyFunctor k).obj (4 : ℕ)).obj (op ⦋0⦌)) G) 0 1 2)
    (hTt : T.tgt = triangleOf (barColumns (familyFunctor k))
      (isoNervePoint (C := ((familyFunctor k).obj (4 : ℕ)).obj (op ⦋0⦌)) G) 2 3 4)
    (hT : T.IsComposite T' (HoArrow.id T.src)) (hT' : T'.IsComposite T (HoArrow.id T.tgt))
    {U : Family k 1 1} (hU : T'.map ((barColumns (familyFunctor k)).δ 2) =
      columnArrow (S := (familyFunctor k).obj (1 : ℕ)) U)
    (u0 : (U.chain (single (0 : Fin 1))).atVertex 0 = G.chain (pairLabels 2 3))
    (u1 : (U.chain (single (0 : Fin 1))).atVertex 1 = G.chain (pairLabels 0 1)) :
    ∃ (n : ℕ) (y : Fin n → (U.chain (single (0 : Fin 1))).car 0 1 (Fin.zero_le 1))
      (g : Fin n → ((U.chain (single (0 : Fin 1))).car 0 1 (Fin.zero_le 1) →ₗ[k]
        (U.chain (single (0 : Fin 1))).car 1 1 le_rfl)),
      (∀ s m b, g s ((U.chain (single (0 : Fin 1))).comp (Fin.zero_le 1) le_rfl m b) =
          (U.chain (single (0 : Fin 1))).comp le_rfl le_rfl (g s m) b) ∧
        ∀ m, ∑ s, (U.chain (single (0 : Fin 1))).comp (Fin.zero_le 1) le_rfl (y s) (g s m) = m := by
  have h1 := liftsVertices_familyFunctor k (1 : ℕ) 1
  have h2 := liftsVertices_familyFunctor k (1 : ℕ) 2
  have hedge : ∀ a b, edgeOf (barColumns (familyFunctor k))
      (isoNervePoint (C := ((familyFunctor k).obj (4 : ℕ)).obj (op ⦋0⦌)) G) a b =
        isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) (edgeFamily G a b) :=
    fun a b => barColumns_map_point (G := familyFunctor k) _ G
  obtain ⟨V, hV⟩ := exists_eq_columnArrow h1 (T.map ((barColumns (familyFunctor k)).δ 2))
  have eV₀ := (congrArg _ hTs).trans ((δ_two_triangleOf _ 0 1 2).trans (hedge 0 1))
  have eV₁ := (congrArg _ hTt).trans ((δ_two_triangleOf _ 2 3 4).trans (hedge 2 3))
  have hVs : (columnArrow (S := (familyFunctor k).obj (1 : ℕ)) V).src =
      isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) (edgeFamily G 0 1) :=
    (congrArg (·.src) hV).symm.trans
      ((HoArrow.src_map ((barColumns (familyFunctor k)).δ 2) T).trans eV₀)
  have hVt : (columnArrow (S := (familyFunctor k).obj (1 : ℕ)) V).tgt =
      isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) (edgeFamily G 2 3) :=
    (congrArg (·.tgt) hV).symm.trans
      ((HoArrow.tgt_map ((barColumns (familyFunctor k)).δ 2) T).trans eV₁)
  have mT := (CobordismLow.DualLink.isComposite_congr hV hU
    ((HoArrow.map_id_arrow ((barColumns (familyFunctor k)).δ 2) T.src).trans
      (congrArg HoArrow.id eV₀))).1 (hT.map ((barColumns (familyFunctor k)).δ 2))
  have mT' := (CobordismLow.DualLink.isComposite_congr hU hV
    ((HoArrow.map_id_arrow ((barColumns (familyFunctor k)).δ 2) T.tgt).trans
      (congrArg HoArrow.id eV₁))).1 (hT'.map ((barColumns (familyFunctor k)).δ 2))
  obtain ⟨T₁, hT₁2, hT₁0, hT₁1⟩ := (isComposite_column_iff h2 _ _ _).1 mT
  obtain ⟨T₂, hT₂2, hT₂0, hT₂1⟩ := (isComposite_column_iff h2 _ _ _).1 mT'
  have v0 : (V.chain (single (0 : Fin 1))).atVertex 0 = G.chain (pairLabels 0 1) :=
    congrArg (fun E : Family k 1 0 => E.chain (single (0 : Fin 1))) (vertex_eq_of_src hVs)
  have v1 : (V.chain (single (0 : Fin 1))).atVertex 1 = G.chain (pairLabels 2 3) :=
    congrArg (fun E : Family k 1 0 => E.chain (single (0 : Fin 1))) (vertex_eq_of_tgt hVt)
  obtain ⟨i₁⟩ := nonempty_compIso_id (E := edgeFamily G 2 3) (X := G.chain (pairLabels 2 3)) rfl
    hT₂2 hT₂0 hT₂1 u0 u1 v0 v1
  obtain ⟨i₂⟩ := nonempty_compIso_id (E := edgeFamily G 0 1) (X := G.chain (pairLabels 0 1)) rfl
    hT₁2 hT₁0 hT₁1 v0 v1 u0 u1
  exact Chain.exists_dualBasis_of_inverse i₁ i₂

/-- When a chain of two steps is split over the algebras of its first two vertices, its last edge
has a dual basis and its long edge is constant, the algebra at its first vertex is separable. -/
theorem Chain.isSeparableAlgebra_of_constIso {N : Chain k 2} {X Y : Chain k 0}
    (n0 : N.atVertex 0 = X) (n1 : N.atVertex 1 = Y) (n2 : N.atVertex 2 = X)
    (hsplit : Nonempty (N.SplitBy (R := (X.vertexAlg 0).carrier) (R' := (Y.vertexAlg 0).carrier)
      (show (0 : Fin 3) ≤ 1 by decide) (Chain.vertexCast n0).toLinearMap
      (Chain.vertexCast n1).toLinearMap))
    (hbasis : ∃ (n : ℕ) (y : Fin n → N.car 1 2 (show (1 : Fin 3) ≤ 2 by decide))
      (g : Fin n → (N.car 1 2 (show (1 : Fin 3) ≤ 2 by decide) →ₗ[k] N.car 2 2 le_rfl)),
      (∀ s m b, g s (N.comp (show (1 : Fin 3) ≤ 2 by decide) le_rfl m b) =
          N.comp le_rfl le_rfl (g s m) b) ∧
        ∀ m, ∑ s, N.comp (show (1 : Fin 3) ≤ 2 by decide) le_rfl (y s) (g s m) = m)
    (ψ : (Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X ≅
      (Chain.restrict (SimplexCategory.δ (1 : Fin 3)).toOrderHom).obj N)
    (hψ : ∀ (i : Fin 2)
      (x : ((Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X).car i i le_rfl),
      vec (Chain.Hom.app ψ.hom le_rfl x) = vec x) :
    Frobenius.IsSeparableAlgebra k (X.vertexAlg 0).carrier := by
  let Φ : (X.vertexAlg 0).carrier ≃ₗ[k] N.car 0 2 (show (0 : Fin 3) ≤ 2 by decide) :=
    { Chain.Hom.app ψ.hom (Fin.zero_le (1 : Fin 2)) with
      invFun := Chain.Hom.app ψ.inv (Fin.zero_le (1 : Fin 2))
      left_inv := fun a => Chain.inv_app_hom_app ψ (Fin.zero_le (1 : Fin 2)) a
      right_inv := fun a => Chain.hom_app_inv_app ψ (Fin.zero_le (1 : Fin 2)) a }
  exact Chain.isSeparableAlgebra_of_composite N (show (0 : Fin 3) ≤ 1 by decide)
    (show (1 : Fin 3) ≤ 2 by decide) (Chain.vertexCast n0).toLinearMap (Chain.vertexCast n1)
    (Chain.vertexCast n2) hsplit hbasis Φ
    (fun a b => (ψ.hom.map_comp (le_refl (0 : Fin 2)) (Fin.zero_le (1 : Fin 2)) a b).trans
      (congrArg (fun t : N.car 0 0 le_rfl => N.comp le_rfl (show (0 : Fin 3) ≤ 2 by decide)
        t (Φ b))
        (vec_injective ((hψ 0 a).trans (Chain.vertexCast_coe n0 a).symm))))
    (fun a b => (ψ.hom.map_comp (Fin.zero_le (1 : Fin 2)) (le_refl (1 : Fin 2)) a b).trans
      (congrArg (fun t : N.car 2 2 le_rfl => N.comp (show (0 : Fin 3) ≤ 2 by decide) le_rfl
        (Φ a) t)
        (vec_injective ((hψ 1 b).trans (Chain.vertexCast_coe n2 b).symm))))

/-- **The algebra of duality data with adjointable unit and counit is finite dimensional and
separable.** -/
theorem finite_and_isSeparableAlgebra_of_unitCounitCellOf
    {ω : (((barColumns (familyFunctor k)) _⦋4⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow ((barColumns (familyFunctor k)) _⦋1⦌)}
    (h : UnitCounitCellOf (barColumns (familyFunctor k)) ω η ε) {F : Family k 1 0}
    (hF : edgeOf (barColumns (familyFunctor k)) ω 0 1 =
      isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) F)
    (hη : ∀ E : Family k 1 1, columnArrow (S := (familyFunctor k).obj (1 : ℕ)) E = η →
      ∃ (n : ℕ) (y : Fin n → ((onlyChain k 1).obj E).car 0 1 (Fin.zero_le 1))
        (g : Fin n → (((onlyChain k 1).obj E).car 0 1 (Fin.zero_le 1) →ₗ[k]
          ((onlyChain k 1).obj E).car 1 1 le_rfl)),
        (∀ s m b, g s (((onlyChain k 1).obj E).comp (Fin.zero_le 1) le_rfl m b) =
          ((onlyChain k 1).obj E).comp le_rfl le_rfl (g s m) b) ∧
        ∀ m, ∑ s, ((onlyChain k 1).obj E).comp (Fin.zero_le 1) le_rfl (y s) (g s m) = m)
    (hε : ∀ E : Family k 1 1, columnArrow (S := (familyFunctor k).obj (1 : ℕ)) E = ε →
      ∃ (n : ℕ) (x : Fin n → ((onlyChain k 1).obj E).car 0 1 (Fin.zero_le 1))
        (f : Fin n → (((onlyChain k 1).obj E).car 0 1 (Fin.zero_le 1) →ₗ[k]
          ((onlyChain k 1).obj E).car 0 0 le_rfl)),
        (∀ s a m, f s (((onlyChain k 1).obj E).comp le_rfl (Fin.zero_le 1) a m) =
          ((onlyChain k 1).obj E).comp le_rfl le_rfl a (f s m)) ∧
        ∀ m, ∑ s, ((onlyChain k 1).obj E).comp le_rfl (Fin.zero_le 1) (f s m) (x s) = m) :
    Module.Finite k F.objAlg.carrier ∧ Frobenius.IsSeparableAlgebra k F.objAlg.carrier := by
  have h1 := liftsVertices_familyFunctor k (1 : ℕ) 1
  have h2 := liftsVertices_familyFunctor k (1 : ℕ) 2
  have h1' := liftsVertices_familyFunctor k (2 : ℕ) 1
  obtain ⟨G, rfl⟩ : ∃ G, isoNervePoint (C := ((familyFunctor k).obj (4 : ℕ)).obj (op ⦋0⦌)) G = ω :=
    ⟨_, isoNervePoint_isoNerveObj ω⟩
  have hedge : ∀ a b, edgeOf (barColumns (familyFunctor k))
      (isoNervePoint (C := ((familyFunctor k).obj (4 : ℕ)).obj (op ⦋0⦌)) G) a b =
        isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) (edgeFamily G a b) :=
    fun a b => barColumns_map_point (G := familyFunctor k) _ G
  have htri : ∀ a b c, triangleOf (barColumns (familyFunctor k))
      (isoNervePoint (C := ((familyFunctor k).obj (4 : ℕ)).obj (op ⦋0⦌)) G) a b c =
        isoNervePoint (C := ((familyFunctor k).obj (2 : ℕ)).obj (op ⦋0⦌))
          (triangleFamily G a b c) :=
    fun a b c => barColumns_map_point (G := familyFunctor k) _ G
  obtain rfl : edgeFamily G 0 1 = F := isoNervePoint_injective ((hedge 0 1).symm.trans hF)
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, hT, hT', -, -, -, -, -, -,
    ⟨WC, hCs, hCt, hC2, hC0, hC1⟩, ⟨WD, hDs, hDt, hD2, hD0, hD1⟩, -, -, -, z, hz, hw⟩ := h
  obtain ⟨WC, rfl⟩ := exists_eq_columnArrow h1' WC
  obtain ⟨WD, rfl⟩ := exists_eq_columnArrow h1' WD
  subst hC0 hC1 hD2 hD1
  -- the two whiskerings, with compatible bases
  replace hC2 := (barColumns_map_columnArrow (SimplexCategory.δ (2 : Fin 3)) WC).symm.trans
    (hC2.trans (congrArg HoArrow.id (hedge 0 1)))
  replace hD0 := (barColumns_map_columnArrow (SimplexCategory.δ (0 : Fin 3)) WD).symm.trans
    (hD0.trans (congrArg HoArrow.id (hedge 2 3)))
  have vC0 := vertex_eq_of_src (hCs.trans (htri 0 1 1))
  have vC1 := vertex_eq_of_tgt (hCt.trans (htri 0 1 3))
  have vD0 := vertex_eq_of_src (hDs.trans (htri 0 2 3))
  have vD1 := vertex_eq_of_tgt (hDt.trans (htri 2 2 3))
  -- their composite is split
  erw [barColumns_map_columnArrow, barColumns_map_columnArrow] at hz
  obtain ⟨Tz, hz2, hz0, rfl⟩ := (isComposite_column_iff h2 _ _ _).1 hz
  obtain ⟨z0, z2, bZ⟩ := nonempty_splitBy_whiskerings vC0 vC1 vD0 vD1 hC2 hD0
    (hη _ (barColumns_map_columnArrow _ WC).symm) (hε _ (barColumns_map_columnArrow _ WD).symm)
    hz2 hz0
  -- the invertible bimodule back to the algebra
  obtain ⟨U, hU⟩ := exists_eq_columnArrow h1 (T'.map ((barColumns (familyFunctor k)).δ 2))
  replace hw :=
    (CobordismLow.DualLink.isComposite_congr rfl hU (congrArg HoArrow.id (hedge 0 1))).1 hw
  obtain ⟨Tw, hw2, hw0, hw1⟩ := (isComposite_column_iff h2 _ _ _).1 hw
  obtain ⟨b2, ψ2, f2⟩ := exists_chainIso_of_columnArrow_eq hw2 (single (0 : Fin 1))
  obtain ⟨b0, ψ0, f0⟩ := exists_chainIso_of_columnArrow_eq hw0 (single (0 : Fin 1))
  obtain ⟨b1, ψ1, f1⟩ := exists_chainIso_of_columnArrow_eq ((id_eq_columnArrow _).symm.trans hw1)
    (single (0 : Fin 1))
  let N : Chain k 2 := Tw.chain (single (0 : Fin 1))
  let X : Chain k 0 := G.chain (pairLabels 0 1)
  have n0 : N.atVertex 0 = X := (b2 0).symm.trans z0
  have n1 : N.atVertex 1 = G.chain (pairLabels 2 3) := (b2 1).symm.trans z2
  have n2 : N.atVertex 2 = X := (b1 1).symm.trans (Chain.atVertex_const X 1)
  have hsplit : Nonempty (N.SplitBy (R := (edgeAlg G 0 1).carrier) (R' := (edgeAlg G 2 3).carrier)
      (show (0 : Fin 3) ≤ 1 by decide) (Chain.vertexCast n0).toLinearMap
      (Chain.vertexCast n1).toLinearMap) :=
    Chain.nonempty_splitBy_congr (i := (0 : Fin 2)) (j := 1) (hij := Fin.zero_le (1 : Fin 2)) ψ2 bZ
      (fun a => Chain.app_vertexCast ψ2.hom (f2 0) z0 n0 a)
      (fun a => Chain.app_vertexCast ψ2.hom (f2 1) z2 n1 a)
  have hbasis := Chain.exists_dualBasis_of_iso ψ0.symm (exists_dualBasis_of_inverseTriangles
    hTs hTt hT hT' hU ((b0 0).trans n1) ((b0 1).trans n2))
  -- separability
  have hsep := Chain.isSeparableAlgebra_of_constIso n0 n1 n2 hsplit hbasis ψ1 f1
  exact ⟨hsep.finite_of_projective, hsep⟩

end StandardForms.AnySize.Algebras
