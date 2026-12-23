import Canon.Other.Proofs.Lemmas.Category.Ribbon.StrandRotation
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterBasis

/-!
# Turning the maps of a tetrahedron

The moves that reverse a strand of a map between products of two labels are linear and exchange
the two mapping spaces of a tetrahedron compatibly with the trace pairing, so they carry a basis
and its dual basis to such a pair. The networks only depend on their labels and maps.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

namespace TraceDualPair

variable {P Q nP nQ X Y : C} (p : TraceDualPair P nP) (q : TraceDualPair Q nQ)

variable (k) in
/-- The click as a linear equivalence. -/
noncomputable def rotateLinearEquiv : (X ⊗ P ⟶ Q ⊗ Y) ≃ₗ[k] (nQ ⊗ X ⟶ Y ⊗ nP) where
  toFun := rotate p q
  invFun := unrotate p q
  map_add' _ _ := by simp [rotate, monoidalComp]
  map_smul' _ _ := by simp [rotate, monoidalComp]
  left_inv _ := unrotate_rotate p q _
  right_inv _ := rotate_unrotate p q _

variable (k) in
/-- Right reversal as a linear equivalence. -/
noncomputable def crossRightLinearEquiv : (X ⊗ P ⟶ Y ⊗ Q) ≃ₗ[k] (X ⊗ nQ ⟶ Y ⊗ nP) where
  toFun := crossRight p q
  invFun := crossRight' q.symm p.symm
  map_add' _ _ := by simp [crossRight, rotate, monoidalComp]
  map_smul' _ _ := by simp [crossRight, rotate, monoidalComp]
  left_inv _ := crossRight'_crossRight p q _
  right_inv _ := crossRight_crossRight' q.symm p.symm _

variable (k) in
/-- Left reversal as a linear equivalence. -/
noncomputable def crossLeftLinearEquiv : (P ⊗ X ⟶ Q ⊗ Y) ≃ₗ[k] (nQ ⊗ X ⟶ nP ⊗ Y) where
  toFun := crossLeft p q
  invFun := crossLeft' q.symm p.symm
  map_add' _ _ := by simp [crossLeft, unrotate, monoidalComp]
  map_smul' _ _ := by simp [crossLeft, unrotate, monoidalComp]
  left_inv _ := crossLeft'_crossLeft p q _
  right_inv _ := crossLeft_crossLeft' q.symm p.symm _

end TraceDualPair

namespace StateSum

variable [IsFiniteSemisimpleSpherical k C] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {X Y X₁ Y₁ X₂ Y₂ : C}

/-- A pair of trace-preserving moves carries a basis and its dual basis to a basis and its dual
basis of the maps between objects equal to the targets. -/
theorem exists_moved_basis (hX : X₂ = X₁) (hY : Y₂ = Y₁) (b : Basis κ k (X ⟶ Y))
    (T : (Y ⟶ X) ≃ₗ[k] (X₁ ⟶ Y₁)) (T' : (X ⟶ Y) ≃ₗ[k] (Y₁ ⟶ X₁))
    (htr : ∀ F g, catTrace (T F ≫ T' g) = catTrace (g ≫ F)) :
    ∃ b₂ : Basis κ k (X₂ ⟶ Y₂), ∀ j,
      HEq (b₂ j) (T (pairingDualBasis (homTracePairing k X Y)
        (homTracePairing_flip_bijective k _ _) b j)) ∧
      HEq (pairingDualBasis (homTracePairing k X₂ Y₂)
        (homTracePairing_flip_bijective k _ _) b₂ j) (T' (b j)) := by
  subst hX hY
  refine ⟨(pairingDualBasis (homTracePairing k X Y)
    (homTracePairing_flip_bijective k _ _) b).map T, fun j => ⟨?_, ?_⟩⟩
  · exact heq_of_eq rfl
  · refine heq_of_eq (eq_pairingDualBasis _ _ _ _ _ fun i => ?_).symm
    rw [Basis.map_apply, show (if i = j then (1 : k) else 0) = if j = i then 1 else 0 by
      split_ifs <;> simp_all]
    refine Eq.trans ?_ (pairing_pairingDualBasis (homTracePairing k X Y)
      (homTracePairing_flip_bijective k _ _) b j i)
    exact congrArg (endScalar k) (htr _ _)

/-- A basis and its dual basis as maps between equal objects. -/
theorem exists_same_basis (hX : X₂ = X) (hY : Y₂ = Y) (b : Basis κ k (X ⟶ Y)) :
    ∃ b₂ : Basis κ k (X₂ ⟶ Y₂), ∀ j, HEq (b₂ j) (b j) ∧
      HEq (pairingDualBasis (homTracePairing k X₂ Y₂)
        (homTracePairing_flip_bijective k _ _) b₂ j)
      (pairingDualBasis (homTracePairing k X Y) (homTracePairing_flip_bijective k _ _) b j) := by
  subst hX hY
  exact ⟨b, fun j => ⟨HEq.rfl, HEq.rfl⟩⟩

section Congr

variable {ι : Type i} {J : ι → C}
  {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : ι}
  {b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : ι}

/-- Equal labels and maps give equal positive networks. -/
theorem fifteenJPos_heq {g0123 : J a023 ⊗ J a012 ⟶ J a123 ⊗ J a013}
    {g0134 : J a034 ⊗ J a013 ⟶ J a134 ⊗ J a014} {g1234 : J a134 ⊗ J a123 ⟶ J a234 ⊗ J a124}
    {f0124 : J a124 ⊗ J a014 ⟶ J a024 ⊗ J a012} {f0234 : J a234 ⊗ J a024 ⟶ J a034 ⊗ J a023}
    {g0123' : J b023 ⊗ J b012 ⟶ J b123 ⊗ J b013}
    {g0134' : J b034 ⊗ J b013 ⟶ J b134 ⊗ J b014} {g1234' : J b134 ⊗ J b123 ⟶ J b234 ⊗ J b124}
    {f0124' : J b124 ⊗ J b014 ⟶ J b024 ⊗ J b012} {f0234' : J b234 ⊗ J b024 ⟶ J b034 ⊗ J b023}
    (h012 : a012 = b012) (h013 : a013 = b013) (h014 : a014 = b014) (h023 : a023 = b023)
    (h024 : a024 = b024) (h034 : a034 = b034) (h123 : a123 = b123) (h124 : a124 = b124)
    (h134 : a134 = b134) (h234 : a234 = b234) (e₁ : HEq g0123 g0123') (e₂ : HEq g0134 g0134')
    (e₃ : HEq g1234 g1234') (e₄ : HEq f0124 f0124') (e₅ : HEq f0234 f0234') :
    fifteenJPos k g0123 g0134 g1234 f0124 f0234 =
      fifteenJPos k g0123' g0134' g1234' f0124' f0234' := by
  subst_vars
  rfl

/-- Equal labels and maps give equal negative networks. -/
theorem fifteenJNeg_heq {g0234 : J a034 ⊗ J a023 ⟶ J a234 ⊗ J a024}
    {g0124 : J a024 ⊗ J a012 ⟶ J a124 ⊗ J a014} {f1234 : J a234 ⊗ J a124 ⟶ J a134 ⊗ J a123}
    {f0134 : J a134 ⊗ J a014 ⟶ J a034 ⊗ J a013} {f0123 : J a123 ⊗ J a013 ⟶ J a023 ⊗ J a012}
    {g0234' : J b034 ⊗ J b023 ⟶ J b234 ⊗ J b024}
    {g0124' : J b024 ⊗ J b012 ⟶ J b124 ⊗ J b014} {f1234' : J b234 ⊗ J b124 ⟶ J b134 ⊗ J b123}
    {f0134' : J b134 ⊗ J b014 ⟶ J b034 ⊗ J b013} {f0123' : J b123 ⊗ J b013 ⟶ J b023 ⊗ J b012}
    (h012 : a012 = b012) (h013 : a013 = b013) (h014 : a014 = b014) (h023 : a023 = b023)
    (h024 : a024 = b024) (h034 : a034 = b034) (h123 : a123 = b123) (h124 : a124 = b124)
    (h134 : a134 = b134) (h234 : a234 = b234) (e₁ : HEq g0234 g0234') (e₂ : HEq g0124 g0124')
    (e₃ : HEq f1234 f1234') (e₄ : HEq f0134 f0134') (e₅ : HEq f0123 f0123') :
    fifteenJNeg k g0234 g0124 f1234 f0134 f0123 =
      fifteenJNeg k g0234' g0124' f1234' f0134' f0123' := by
  subst_vars
  rfl

end Congr

end StateSum

end Canon
