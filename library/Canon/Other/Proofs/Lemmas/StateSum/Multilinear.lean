import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The simplicial invariant in arbitrary bases

The product of the tetrahedral functionals is multilinear in the states and the dual states of
the triangles, each triangle entering one tetrahedron with each sign; so the simplicial invariant
does not depend on the bases in which it is computed.
-/

open CategoryTheory MonoidalCategory

namespace Canon.StateSum

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C]

theorem scalar_catTrace_add {X : C} (f g : X ⟶ X) :
    endScalar k (catTrace (f + g)) = endScalar k (catTrace f) + endScalar k (catTrace g) := by
  rw [catTrace_add]; exact endScalar_add _ _

theorem scalar_catTrace_smul {X : C} (c : k) (f : X ⟶ X) :
    endScalar k (catTrace (c • f)) = c * endScalar k (catTrace f) := by
  rw [catTrace_smul]; exact endScalar_smul _ _

variable {a b c d e f : C}

theorem tetrahedronPos_linear₁ (δ : triangleSpace c b a) (α : dualTriangleSpace d e c)
    (γ : dualTriangleSpace e f a) :
    IsLinearMap k fun β : triangleSpace d f b => tetrahedronPos k β δ α γ := by
  constructor <;> intros <;> simp only [tetrahedronPos, Preadditive.add_comp, Linear.smul_comp,
    scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

theorem tetrahedronPos_linear₂ (β : triangleSpace d f b) (α : dualTriangleSpace d e c)
    (γ : dualTriangleSpace e f a) :
    IsLinearMap k fun δ : triangleSpace c b a => tetrahedronPos k β δ α γ := by
  constructor <;> intros <;> simp only [tetrahedronPos, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

theorem tetrahedronPos_linear₃ (β : triangleSpace d f b) (δ : triangleSpace c b a)
    (γ : dualTriangleSpace e f a) :
    IsLinearMap k fun α : dualTriangleSpace d e c => tetrahedronPos k β δ α γ := by
  constructor <;> intros <;> simp only [tetrahedronPos, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

theorem tetrahedronPos_linear₄ (β : triangleSpace d f b) (δ : triangleSpace c b a)
    (α : dualTriangleSpace d e c) :
    IsLinearMap k fun γ : dualTriangleSpace e f a => tetrahedronPos k β δ α γ := by
  constructor <;> intros <;> simp only [tetrahedronPos, Preadditive.comp_add, Linear.comp_smul,
    scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

theorem tetrahedronNeg_linear₁ (γ : triangleSpace e f a) (β : dualTriangleSpace d f b)
    (δ : dualTriangleSpace c b a) :
    IsLinearMap k fun α : triangleSpace d e c => tetrahedronNeg k α γ β δ := by
  constructor <;> intros <;> simp only [tetrahedronNeg, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

theorem tetrahedronNeg_linear₂ (α : triangleSpace d e c) (β : dualTriangleSpace d f b)
    (δ : dualTriangleSpace c b a) :
    IsLinearMap k fun γ : triangleSpace e f a => tetrahedronNeg k α γ β δ := by
  constructor <;> intros <;> simp only [tetrahedronNeg, Preadditive.add_comp, Linear.smul_comp,
    scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

theorem tetrahedronNeg_linear₃ (α : triangleSpace d e c) (γ : triangleSpace e f a)
    (δ : dualTriangleSpace c b a) :
    IsLinearMap k fun β : dualTriangleSpace d f b => tetrahedronNeg k α γ β δ := by
  constructor <;> intros <;> simp only [tetrahedronNeg, Preadditive.comp_add, Linear.comp_smul,
    scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

theorem tetrahedronNeg_linear₄ (α : triangleSpace d e c) (γ : triangleSpace e f a)
    (β : dualTriangleSpace d f b) :
    IsLinearMap k fun δ : dualTriangleSpace c b a => tetrahedronNeg k α γ β δ := by
  constructor <;> intros <;> simp only [tetrahedronNeg, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

variable {V : Type t} [DecidableEq V] [Fintype V] (M : OrientedSingularManifold V)
  (l : M.Simplex 1 → C)

theorem face_injective (τ : M.Simplex 3) : Function.Injective τ.face := fun i j h => by
  have hv := congrArg OrderedSimplicialComplex.Simplex.vertices h
  simp only [OrderedSimplicialComplex.Simplex.vertices_face] at hv
  refine τ.injective ((Finset.erase_inj _ ?_).1 hv)
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem face_ne (τ : M.Simplex 3) {i j : Fin 4} (h : i ≠ j) : τ.face i ≠ τ.face j :=
  (face_injective M τ).ne h

variable (k)

/-- The product of the values of all tetrahedra. -/
noncomputable def totalValue (x : ∀ s, faceSpace M l s) (y : ∀ s, dualFaceSpace M l s) : k :=
  ∏ τ, tetrahedronValue k M l x y τ

variable {k}

theorem value_update_left_of_ne [DecidableEq (M.Simplex 2)] (x : ∀ s, faceSpace M l s)
    (y : ∀ s, dualFaceSpace M l s) (s : M.Simplex 2) (a : faceSpace M l s) (τ : M.Simplex 3)
    (h : ∀ i, M.inducedSign (τ, i) = -1 → τ.face i ≠ s) :
    tetrahedronValue k M l (Function.update x s a) y τ = tetrahedronValue k M l x y τ := by
  unfold tetrahedronValue
  rcases Int.units_eq_one_or (M.sign τ) with e | e <;> rw [e]
  · rw [if_pos rfl, if_pos rfl, Function.update_of_ne
      (h 1 (by simp [OrientedSingularManifold.inducedSign, e])), Function.update_of_ne
      (h 3 (by simp [OrientedSingularManifold.inducedSign, e]; rfl))]
  · rw [if_neg (by decide), if_neg (by decide), Function.update_of_ne
      (h 0 (by simp [OrientedSingularManifold.inducedSign, e])), Function.update_of_ne
      (h 2 (by simp [OrientedSingularManifold.inducedSign, e]))]

theorem value_update_right_of_ne [DecidableEq (M.Simplex 2)] (x : ∀ s, faceSpace M l s)
    (y : ∀ s, dualFaceSpace M l s) (s : M.Simplex 2) (a : dualFaceSpace M l s) (τ : M.Simplex 3)
    (h : ∀ i, M.inducedSign (τ, i) = 1 → τ.face i ≠ s) :
    tetrahedronValue k M l x (Function.update y s a) τ = tetrahedronValue k M l x y τ := by
  unfold tetrahedronValue
  rcases Int.units_eq_one_or (M.sign τ) with e | e <;> rw [e]
  · rw [if_pos rfl, if_pos rfl, Function.update_of_ne
      (h 0 (by simp [OrientedSingularManifold.inducedSign, e])), Function.update_of_ne
      (h 2 (by simp [OrientedSingularManifold.inducedSign, e]))]
  · rw [if_neg (by decide), if_neg (by decide), Function.update_of_ne
      (h 1 (by simp [OrientedSingularManifold.inducedSign, e])), Function.update_of_ne
      (h 3 (by simp [OrientedSingularManifold.inducedSign, e]; rfl))]

theorem value_update_left_linear [DecidableEq (M.Simplex 2)] (x : ∀ s, faceSpace M l s)
    (y : ∀ s, dualFaceSpace M l s) (τ : M.Simplex 3) (i : Fin 4)
    (hi : M.inducedSign (τ, i) = -1) :
    IsLinearMap k fun a : faceSpace M l (τ.face i) =>
      tetrahedronValue k M l (Function.update x (τ.face i) a) y τ := by
  unfold tetrahedronValue
  rcases Int.units_eq_one_or (M.sign τ) with e | e <;> rw [e]
  · have hi' : i = 1 ∨ i = 3 := by
      simp only [OrientedSingularManifold.inducedSign, e] at hi
      revert hi; fin_cases i <;> decide
    rcases hi' with rfl | rfl
    · simp only [if_true, Function.update_self, Function.update_of_ne
        (face_ne M τ (show (3 : Fin 4) ≠ 1 by decide))]
      exact tetrahedronPos_linear₁ _ _ _
    · simp only [if_true, Function.update_self, Function.update_of_ne
        (face_ne M τ (show (1 : Fin 4) ≠ 3 by decide))]
      exact tetrahedronPos_linear₂ _ _ _
  · have hi' : i = 0 ∨ i = 2 := by
      simp only [OrientedSingularManifold.inducedSign, e] at hi
      revert hi; fin_cases i <;> decide
    rcases hi' with rfl | rfl
    · simp only [show ¬ ((-1 : ℤˣ) = 1) by decide, if_false, Function.update_self,
        Function.update_of_ne
        (face_ne M τ (show (2 : Fin 4) ≠ 0 by decide))]
      exact tetrahedronNeg_linear₁ _ _ _
    · simp only [show ¬ ((-1 : ℤˣ) = 1) by decide, if_false, Function.update_self,
        Function.update_of_ne
        (face_ne M τ (show (0 : Fin 4) ≠ 2 by decide))]
      exact tetrahedronNeg_linear₂ _ _ _

theorem value_update_right_linear [DecidableEq (M.Simplex 2)] (x : ∀ s, faceSpace M l s)
    (y : ∀ s, dualFaceSpace M l s) (τ : M.Simplex 3) (i : Fin 4)
    (hi : M.inducedSign (τ, i) = 1) :
    IsLinearMap k fun a : dualFaceSpace M l (τ.face i) =>
      tetrahedronValue k M l x (Function.update y (τ.face i) a) τ := by
  unfold tetrahedronValue
  rcases Int.units_eq_one_or (M.sign τ) with e | e <;> rw [e]
  · have hi' : i = 0 ∨ i = 2 := by
      simp only [OrientedSingularManifold.inducedSign, e] at hi
      revert hi; fin_cases i <;> decide
    rcases hi' with rfl | rfl
    · simp only [if_true, Function.update_self, Function.update_of_ne
        (face_ne M τ (show (2 : Fin 4) ≠ 0 by decide))]
      exact tetrahedronPos_linear₃ _ _ _
    · simp only [if_true, Function.update_self, Function.update_of_ne
        (face_ne M τ (show (0 : Fin 4) ≠ 2 by decide))]
      exact tetrahedronPos_linear₄ _ _ _
  · have hi' : i = 1 ∨ i = 3 := by
      simp only [OrientedSingularManifold.inducedSign, e] at hi
      revert hi; fin_cases i <;> decide
    rcases hi' with rfl | rfl
    · simp only [show ¬ ((-1 : ℤˣ) = 1) by decide, if_false, Function.update_self,
        Function.update_of_ne
        (face_ne M τ (show (3 : Fin 4) ≠ 1 by decide))]
      exact tetrahedronNeg_linear₃ _ _ _
    · simp only [show ¬ ((-1 : ℤˣ) = 1) by decide, if_false, Function.update_self,
        Function.update_of_ne
        (face_ne M τ (show (1 : Fin 4) ≠ 3 by decide))]
      exact tetrahedronNeg_linear₄ _ _ _

theorem isLinearMap_totalValue_left [DecidableEq (M.Simplex 2)] (x : ∀ s, faceSpace M l s)
    (y : ∀ s, dualFaceSpace M l s) (s : M.Simplex 2) :
    IsLinearMap k fun a => totalValue k M l (Function.update x s a) y := by
  classical
  obtain ⟨⟨τ₀, i⟩, ⟨rfl, hi⟩, huniq⟩ := M.existsUnique_coface s (-1)
  have hrest : ∀ a, ∀ τ ∈ Finset.univ.erase τ₀,
      tetrahedronValue k M l (Function.update x (τ₀.face i) a) y τ =
        tetrahedronValue k M l x y τ := fun a τ hτ =>
    value_update_left_of_ne M l x y _ a τ fun j hj hs =>
      (Finset.mem_erase.1 hτ).1 (congrArg Prod.fst (huniq (τ, j) ⟨hs, hj⟩))
  have hsplit : (fun a => totalValue k M l (Function.update x (τ₀.face i) a) y) = fun a =>
      tetrahedronValue k M l (Function.update x (τ₀.face i) a) y τ₀ *
        ∏ τ ∈ Finset.univ.erase τ₀, tetrahedronValue k M l x y τ := funext fun a => by
    rw [totalValue, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ₀),
      Finset.prod_congr rfl (hrest a)]
  have h := value_update_left_linear (k := k) M l x y τ₀ i hi
  rw [hsplit]
  exact ⟨fun a b => by rw [h.map_add, add_mul],
    fun c a => by rw [h.map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

theorem isLinearMap_totalValue_right [DecidableEq (M.Simplex 2)] (x : ∀ s, faceSpace M l s)
    (y : ∀ s, dualFaceSpace M l s) (s : M.Simplex 2) :
    IsLinearMap k fun a => totalValue k M l x (Function.update y s a) := by
  classical
  obtain ⟨⟨τ₀, i⟩, ⟨rfl, hi⟩, huniq⟩ := M.existsUnique_coface s 1
  have hrest : ∀ a, ∀ τ ∈ Finset.univ.erase τ₀,
      tetrahedronValue k M l x (Function.update y (τ₀.face i) a) τ =
        tetrahedronValue k M l x y τ := fun a τ hτ =>
    value_update_right_of_ne M l x y _ a τ fun j hj hs =>
      (Finset.mem_erase.1 hτ).1 (congrArg Prod.fst (huniq (τ, j) ⟨hs, hj⟩))
  have hsplit : (fun a => totalValue k M l x (Function.update y (τ₀.face i) a)) = fun a =>
      tetrahedronValue k M l x (Function.update y (τ₀.face i) a) τ₀ *
        ∏ τ ∈ Finset.univ.erase τ₀, tetrahedronValue k M l x y τ := funext fun a => by
    rw [totalValue, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ₀),
      Finset.prod_congr rfl (hrest a)]
  have h := value_update_right_linear (k := k) M l x y τ₀ i hi
  rw [hsplit]
  exact ⟨fun a b => by rw [h.map_add, add_mul],
    fun c a => by rw [h.map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

variable (k)

/-- The product of the values of the tetrahedra as a multilinear map in states and dual states. -/
noncomputable def totalValueMultilinear :
    MultilinearMap k (faceSpace M l) (MultilinearMap k (dualFaceSpace M l) k) where
  toFun x :=
    { toFun := totalValue k M l x
      map_update_add' := fun y s => (isLinearMap_totalValue_right M l x y s).map_add
      map_update_smul' := fun y s => (isLinearMap_totalValue_right M l x y s).map_smul }
  map_update_add' x s a b := MultilinearMap.ext fun y =>
    (isLinearMap_totalValue_left M l x y s).map_add a b
  map_update_smul' x s c a := MultilinearMap.ext fun y =>
    (isLinearMap_totalValue_left M l x y s).map_smul c a

open Classical in
/-- The simplicial invariant may be computed in any bases of the states of the triangles. -/
theorem simplicialInvariant_eq_sum {κ : M.Simplex 2 → Type i} [∀ s, Fintype (κ s)]
    [∀ s, DecidableEq (κ s)] (b : ∀ s, Module.Basis (κ s) k (faceSpace M l s)) :
    simplicialInvariant k M l = ∑ j : ∀ s, κ s, ∏ τ, tetrahedronValue k M l (fun s => b s (j s))
      (fun s => pairingDualBasis
        (homTracePairing k (l (s.edge 0 2 (by decide)))
          (l (s.edge 1 2 (by decide)) ⊗ l (s.edge 0 1 (by decide))))
        (homTracePairing_flip_bijective k _ _) (b s) (j s)) τ :=
  pairingContraction_eq_sum _ _ (totalValueMultilinear k M l) b

end Canon.StateSum
