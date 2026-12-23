import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFourManifold
import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Lemmas.StateSum.Multilinear
import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter

/-!
# The state sum of Crane, Yetter and Kauffman in arbitrary bases

As every tetrahedron is a face of exactly one 4-simplex with each induced sign, the product of
the networks is multilinear in the vectors and covectors at the tetrahedra, so that summing over a
basis and its dual is a contraction, independent of the bases.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

namespace StateSum

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {V : Type t} [DecidableEq V] [Fintype V] {M : OrientedCombinatorialFourManifold V}

omit [Fintype V] in
theorem face_injective_four {K : OrderedSimplicialComplex V} (ξ : K.Simplex 4) :
    Function.Injective ξ.face := fun i j h => by
  have hv := congrArg OrderedSimplicialComplex.Simplex.vertices h
  simp only [OrderedSimplicialComplex.Simplex.vertices_face] at hv
  exact ξ.injective ((Finset.erase_inj _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1 hv)

section Linearity

variable {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}
  (g0123 : a023 ⊗ a012 ⟶ a123 ⊗ a013) (g0134 : a034 ⊗ a013 ⟶ a134 ⊗ a014)
  (g1234 : a134 ⊗ a123 ⟶ a234 ⊗ a124) (f0124 : a124 ⊗ a014 ⟶ a024 ⊗ a012)
  (f0234 : a234 ⊗ a024 ⟶ a034 ⊗ a023)
  (h0234 : a034 ⊗ a023 ⟶ a234 ⊗ a024) (h0124 : a024 ⊗ a012 ⟶ a124 ⊗ a014)
  (e1234 : a234 ⊗ a124 ⟶ a134 ⊗ a123) (e0134 : a134 ⊗ a014 ⟶ a034 ⊗ a013)
  (e0123 : a123 ⊗ a013 ⟶ a023 ⊗ a012)

theorem fifteenJPos_linear :
    IsLinearMap k (fun g => fifteenJPos k g g0134 g1234 f0124 f0234) ∧
    IsLinearMap k (fun g => fifteenJPos k g0123 g g1234 f0124 f0234) ∧
    IsLinearMap k (fun g => fifteenJPos k g0123 g0134 g f0124 f0234) ∧
    IsLinearMap k (fun f => fifteenJPos k g0123 g0134 g1234 f f0234) ∧
    IsLinearMap k (fun f => fifteenJPos k g0123 g0134 g1234 f0124 f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intros <;>
    simp only [fifteenJPos, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

theorem fifteenJNeg_linear :
    IsLinearMap k (fun g => fifteenJNeg k g h0124 e1234 e0134 e0123) ∧
    IsLinearMap k (fun g => fifteenJNeg k h0234 g e1234 e0134 e0123) ∧
    IsLinearMap k (fun f => fifteenJNeg k h0234 h0124 f e0134 e0123) ∧
    IsLinearMap k (fun f => fifteenJNeg k h0234 h0124 e1234 f e0123) ∧
    IsLinearMap k (fun f => fifteenJNeg k h0234 h0124 e1234 e0134 f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intros <;>
    simp only [fifteenJNeg, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      scalar_catTrace_add, scalar_catTrace_smul, smul_eq_mul]

end Linearity

section Network

variable (J) (f : M.Simplex 2 → ι)

/-- The maps from `acd ⊗ abc` to `bcd ⊗ abd` of a tetrahedron. -/
abbrev UpSpace (τ : M.Simplex 3) : Type v :=
  J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide))) ⟶
    J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide)))

/-- The maps from `bcd ⊗ abd` to `acd ⊗ abc` of a tetrahedron. -/
abbrev DownSpace (τ : M.Simplex 3) : Type v :=
  J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide))) ⟶
    J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide)))

variable (k) in
/-- The network of a 4-simplex on given maps of its tetrahedra. -/
noncomputable def networkValue (U : ∀ τ, UpSpace J f τ) (D : ∀ τ, DownSpace J f τ)
    (ξ : M.Simplex 4) : k :=
  if M.sign ξ = 1 then
    fifteenJPos k
      (a012 := J (f (ξ.triangle 0 1 2 (by decide)))) (a013 := J (f (ξ.triangle 0 1 3 (by decide))))
      (a014 := J (f (ξ.triangle 0 1 4 (by decide)))) (a023 := J (f (ξ.triangle 0 2 3 (by decide))))
      (a024 := J (f (ξ.triangle 0 2 4 (by decide)))) (a034 := J (f (ξ.triangle 0 3 4 (by decide))))
      (a123 := J (f (ξ.triangle 1 2 3 (by decide)))) (a124 := J (f (ξ.triangle 1 2 4 (by decide))))
      (a134 := J (f (ξ.triangle 1 3 4 (by decide)))) (a234 := J (f (ξ.triangle 2 3 4 (by decide))))
      (U (ξ.face 4)) (U (ξ.face 2)) (U (ξ.face 0)) (D (ξ.face 3)) (D (ξ.face 1))
  else
    fifteenJNeg k
      (a012 := J (f (ξ.triangle 0 1 2 (by decide)))) (a013 := J (f (ξ.triangle 0 1 3 (by decide))))
      (a014 := J (f (ξ.triangle 0 1 4 (by decide)))) (a023 := J (f (ξ.triangle 0 2 3 (by decide))))
      (a024 := J (f (ξ.triangle 0 2 4 (by decide)))) (a034 := J (f (ξ.triangle 0 3 4 (by decide))))
      (a123 := J (f (ξ.triangle 1 2 3 (by decide)))) (a124 := J (f (ξ.triangle 1 2 4 (by decide))))
      (a134 := J (f (ξ.triangle 1 3 4 (by decide)))) (a234 := J (f (ξ.triangle 2 3 4 (by decide))))
      (U (ξ.face 1)) (U (ξ.face 3)) (D (ξ.face 0)) (D (ξ.face 2)) (D (ξ.face 4))

variable {J f} (U : ∀ τ, UpSpace J f τ) (D : ∀ τ, DownSpace J f τ)

theorem fourSimplexValue_eq_networkValue (B : VertexBases k J) (l : CSBColouring k J M)
    (ξ : M.Simplex 4) :
    fourSimplexValue B l ξ = networkValue k J l.face (upMap B l) (downMap B l) ξ := rfl

theorem networkValue_update_up_of_ne [DecidableEq (M.Simplex 3)] (τ : M.Simplex 3)
    (a : UpSpace J f τ) (ξ : M.Simplex 4)
    (h : ∀ i, M.sign ξ * (-1) ^ ((i : Fin 5) : ℕ) = 1 → ξ.face i ≠ τ) :
    networkValue k J f (Function.update U τ a) D ξ = networkValue k J f U D ξ := by
  unfold networkValue
  rcases Int.units_eq_one_or (M.sign ξ) with e | e
  · rw [if_pos e, if_pos e, Function.update_of_ne (h 4 (by simp [e]; decide)),
      Function.update_of_ne (h 2 (by simp [e])), Function.update_of_ne (h 0 (by simp [e]))]
  · rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide),
      Function.update_of_ne (h 1 (by simp [e])),
      Function.update_of_ne (h 3 (by simp [e]; decide))]

theorem networkValue_update_down_of_ne [DecidableEq (M.Simplex 3)] (τ : M.Simplex 3)
    (a : DownSpace J f τ) (ξ : M.Simplex 4)
    (h : ∀ i, M.sign ξ * (-1) ^ ((i : Fin 5) : ℕ) = -1 → ξ.face i ≠ τ) :
    networkValue k J f U (Function.update D τ a) ξ = networkValue k J f U D ξ := by
  unfold networkValue
  rcases Int.units_eq_one_or (M.sign ξ) with e | e
  · rw [if_pos e, if_pos e, Function.update_of_ne (h 3 (by simp [e]; decide)),
      Function.update_of_ne (h 1 (by simp [e]))]
  · rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide),
      Function.update_of_ne (h 0 (by simp [e])), Function.update_of_ne (h 2 (by simp [e])),
      Function.update_of_ne (h 4 (by simp [e]; decide))]

theorem networkValue_update_up_linear [DecidableEq (M.Simplex 3)] (ξ : M.Simplex 4) (i : Fin 5)
    (hi : M.sign ξ * (-1) ^ (i : ℕ) = 1) :
    IsLinearMap k fun a : UpSpace J f (ξ.face i) =>
      networkValue k J f (Function.update U (ξ.face i) a) D ξ := by
  have ne := fun {i j : Fin 5} (h : i ≠ j) => (face_injective_four ξ).ne h
  unfold networkValue
  rcases Int.units_eq_one_or (M.sign ξ) with e | e <;> rw [e] at hi
  · simp only [e, if_true]
    rcases (show i = 0 ∨ i = 2 ∨ i = 4 by revert hi; revert i; decide) with rfl | rfl | rfl
    · simp only [Function.update_self, ne (show (4 : Fin 5) ≠ 0 by decide),
        ne (show (2 : Fin 5) ≠ 0 by decide), Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJPos_linear _ _ 0 _ _).2.2.1
    · simp only [Function.update_self, ne (show (4 : Fin 5) ≠ 2 by decide),
        ne (show (0 : Fin 5) ≠ 2 by decide), Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJPos_linear _ 0 _ _ _).2.1
    · simp only [Function.update_self, ne (show (2 : Fin 5) ≠ 4 by decide),
        ne (show (0 : Fin 5) ≠ 4 by decide), Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJPos_linear 0 _ _ _ _).1
  · simp only [show ¬ M.sign ξ = 1 by rw [e]; decide, if_false]
    rcases (show i = 1 ∨ i = 3 by revert hi; revert i; decide) with rfl | rfl
    · simp only [Function.update_self, ne (show (3 : Fin 5) ≠ 1 by decide),
        Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJNeg_linear 0 _ _ _ _).1
    · simp only [Function.update_self, ne (show (1 : Fin 5) ≠ 3 by decide),
        Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJNeg_linear _ 0 _ _ _).2.1

theorem networkValue_update_down_linear [DecidableEq (M.Simplex 3)] (ξ : M.Simplex 4) (i : Fin 5)
    (hi : M.sign ξ * (-1) ^ (i : ℕ) = -1) :
    IsLinearMap k fun a : DownSpace J f (ξ.face i) =>
      networkValue k J f U (Function.update D (ξ.face i) a) ξ := by
  have ne := fun {i j : Fin 5} (h : i ≠ j) => (face_injective_four ξ).ne h
  unfold networkValue
  rcases Int.units_eq_one_or (M.sign ξ) with e | e <;> rw [e] at hi
  · simp only [e, if_true]
    rcases (show i = 1 ∨ i = 3 by revert hi; revert i; decide) with rfl | rfl
    · simp only [Function.update_self, ne (show (3 : Fin 5) ≠ 1 by decide),
        Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJPos_linear _ _ _ _ 0).2.2.2.2
    · simp only [Function.update_self, ne (show (1 : Fin 5) ≠ 3 by decide),
        Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJPos_linear _ _ _ 0 _).2.2.2.1
  · simp only [show ¬ M.sign ξ = 1 by rw [e]; decide, if_false]
    rcases (show i = 0 ∨ i = 2 ∨ i = 4 by revert hi; revert i; decide) with rfl | rfl | rfl
    · simp only [Function.update_self, ne (show (2 : Fin 5) ≠ 0 by decide),
        ne (show (4 : Fin 5) ≠ 0 by decide), Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJNeg_linear _ _ 0 _ _).2.2.1
    · simp only [Function.update_self, ne (show (0 : Fin 5) ≠ 2 by decide),
        ne (show (4 : Fin 5) ≠ 2 by decide), Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJNeg_linear _ _ _ 0 _).2.2.2.1
    · simp only [Function.update_self, ne (show (0 : Fin 5) ≠ 4 by decide),
        ne (show (2 : Fin 5) ≠ 4 by decide), Function.update_of_ne, ne_eq, not_false_eq_true]
      exact (fifteenJNeg_linear _ _ _ _ 0).2.2.2.2

/-- The product of the networks is linear in the map of each tetrahedron. -/
theorem prod_networkValue_linear [DecidableEq (M.Simplex 3)]
    (τ : M.Simplex 3) :
    IsLinearMap k (fun a => ∏ ξ, networkValue k J f (Function.update U τ a) D ξ) ∧
      IsLinearMap k (fun a => ∏ ξ, networkValue k J f U (Function.update D τ a) ξ) := by
  classical
  constructor
  · obtain ⟨⟨ξ₀, i⟩, ⟨rfl, hi⟩, huniq⟩ := M.existsUnique_coface τ 1
    have hrest : ∀ a, ∀ ξ ∈ Finset.univ.erase ξ₀,
        networkValue k J f (Function.update U (ξ₀.face i) a) D ξ = networkValue k J f U D ξ :=
      fun a ξ hξ => networkValue_update_up_of_ne U D _ a ξ fun j hj hs =>
        (Finset.mem_erase.1 hξ).1 (congrArg Prod.fst (huniq (ξ, j) ⟨hs, hj⟩))
    have h := networkValue_update_up_linear (k := k) U D ξ₀ i hi
    have hsplit := fun a => (Finset.mul_prod_erase Finset.univ
      (fun ξ => networkValue k J f (Function.update U (ξ₀.face i) a) D ξ)
      (Finset.mem_univ ξ₀)).symm.trans (congrArg _ (Finset.prod_congr rfl (hrest a)))
    exact ⟨fun a b => by rw [hsplit, hsplit, hsplit, h.map_add, add_mul],
      fun c a => by rw [hsplit, hsplit, h.map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  · obtain ⟨⟨ξ₀, i⟩, ⟨rfl, hi⟩, huniq⟩ := M.existsUnique_coface τ (-1)
    have hrest : ∀ a, ∀ ξ ∈ Finset.univ.erase ξ₀,
        networkValue k J f U (Function.update D (ξ₀.face i) a) ξ = networkValue k J f U D ξ :=
      fun a ξ hξ => networkValue_update_down_of_ne U D _ a ξ fun j hj hs =>
        (Finset.mem_erase.1 hξ).1 (congrArg Prod.fst (huniq (ξ, j) ⟨hs, hj⟩))
    have h := networkValue_update_down_linear (k := k) U D ξ₀ i hi
    have hsplit := fun a => (Finset.mul_prod_erase Finset.univ
      (fun ξ => networkValue k J f U (Function.update D (ξ₀.face i) a) ξ)
      (Finset.mem_univ ξ₀)).symm.trans (congrArg _ (Finset.prod_congr rfl (hrest a)))
    exact ⟨fun a b => by rw [hsplit, hsplit, hsplit, h.map_add, add_mul],
      fun c a => by rw [hsplit, hsplit, h.map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

end Network

section Contraction

variable (k J) (f : M.Simplex 2 → ι) (t : M.Simplex 3 → ι)

/-- The first factor of a colour: `bcd` for a positive, `acd` for a negative one. -/
abbrev firstFace (p : M.Simplex 3 × Bool) : ι :=
  f (cond p.2 (p.1.triangle 1 2 3 (by decide)) (p.1.triangle 0 2 3 (by decide)))

/-- The second factor of a colour: `abd` for a positive, `abc` for a negative one. -/
abbrev secondFace (p : M.Simplex 3 × Bool) : ι :=
  f (cond p.2 (p.1.triangle 0 1 3 (by decide)) (p.1.triangle 0 1 2 (by decide)))

/-- The space of the colours of a tetrahedron. -/
abbrev ColourSpace (p : M.Simplex 3 × Bool) : Type v :=
  J (firstFace f p) ⊗ J (secondFace f p) ⟶ J (t p.1)

/-- The space dual to the colours of a tetrahedron. -/
abbrev CocolourSpace (p : M.Simplex 3 × Bool) : Type v :=
  J (t p.1) ⟶ J (firstFace f p) ⊗ J (secondFace f p)

variable {k J f t}

variable (k) in
/-- The map towards `bcd ⊗ abd` of vectors and covectors. -/
noncomputable def upOf (x : ∀ p, ColourSpace J f t p) (y : ∀ p, CocolourSpace J f t p)
    (τ : M.Simplex 3) : UpSpace J f τ :=
  x (τ, false) ≫ (qdim k (J (t τ)) • y (τ, true))

variable (k) in
/-- The map towards `acd ⊗ abc` of vectors and covectors. -/
noncomputable def downOf (x : ∀ p, ColourSpace J f t p) (y : ∀ p, CocolourSpace J f t p)
    (τ : M.Simplex 3) : DownSpace J f τ :=
  x (τ, true) ≫ (qdim k (J (t τ)) • y (τ, false))

variable (k f t) in
/-- The product of the networks of vectors and covectors at the tetrahedra. -/
noncomputable def totalNetwork (x : ∀ p, ColourSpace J f t p) (y : ∀ p, CocolourSpace J f t p) :
    k :=
  ∏ ξ, networkValue k J f (upOf k x y) (downOf k x y) ξ

theorem isLinearMap_totalNetwork_left [DecidableEq (M.Simplex 3 × Bool)] (x : ∀ p, ColourSpace J f t p) (y : ∀ p, CocolourSpace J f t p)
    (p : M.Simplex 3 × Bool) :
    IsLinearMap k fun a => totalNetwork k f t (Function.update x p a) y := by
  classical
  obtain ⟨τ, s⟩ := p
  cases s
  · have h := (prod_networkValue_linear (k := k) (upOf k x y) (downOf k x y) τ).1
    have e : ∀ a, totalNetwork k f t (Function.update x (τ, false) a) y =
        ∏ ξ, networkValue k J f (Function.update (upOf k x y) τ
          (a ≫ (qdim k (J (t τ)) • y (τ, true)))) (downOf k x y) ξ := fun a => by
      have e1 : upOf k (Function.update x (τ, false) a) y =
          Function.update (upOf k x y) τ (a ≫ (qdim k (J (t τ)) • y (τ, true))) := funext fun σ => by
        rcases eq_or_ne σ τ with rfl | hne
        · simp [upOf]
        · simp [upOf, hne]
      have e2 : downOf k (Function.update x (τ, false) a) y = downOf k x y := funext fun σ => by
        simp [downOf]
      rw [totalNetwork, e1, e2]
    exact ⟨fun a b => by rw [e, e, e, Preadditive.add_comp]; exact h.map_add _ _,
      fun c a => by rw [e, e, Linear.smul_comp]; exact h.map_smul _ _⟩
  · have h := (prod_networkValue_linear (k := k) (upOf k x y) (downOf k x y) τ).2
    have e : ∀ a, totalNetwork k f t (Function.update x (τ, true) a) y =
        ∏ ξ, networkValue k J f (upOf k x y) (Function.update (downOf k x y) τ
          (a ≫ (qdim k (J (t τ)) • y (τ, false)))) ξ := fun a => by
      have e1 : downOf k (Function.update x (τ, true) a) y =
          Function.update (downOf k x y) τ (a ≫ (qdim k (J (t τ)) • y (τ, false))) :=
        funext fun σ => by
          rcases eq_or_ne σ τ with rfl | hne
          · simp [downOf]
          · simp [downOf, hne]
      have e2 : upOf k (Function.update x (τ, true) a) y = upOf k x y := funext fun σ => by
        simp [upOf]
      rw [totalNetwork, e1, e2]
    exact ⟨fun a b => by rw [e, e, e, Preadditive.add_comp]; exact h.map_add _ _,
      fun c a => by rw [e, e, Linear.smul_comp]; exact h.map_smul _ _⟩

theorem isLinearMap_totalNetwork_right [DecidableEq (M.Simplex 3 × Bool)] (x : ∀ p, ColourSpace J f t p) (y : ∀ p, CocolourSpace J f t p)
    (p : M.Simplex 3 × Bool) :
    IsLinearMap k fun a => totalNetwork k f t x (Function.update y p a) := by
  classical
  obtain ⟨τ, s⟩ := p
  cases s
  · have h := (prod_networkValue_linear (k := k) (upOf k x y) (downOf k x y) τ).2
    have e : ∀ a, totalNetwork k f t x (Function.update y (τ, false) a) =
        ∏ ξ, networkValue k J f (upOf k x y) (Function.update (downOf k x y) τ
          (x (τ, true) ≫ (qdim k (J (t τ)) • a))) ξ := fun a => by
      have e1 : downOf k x (Function.update y (τ, false) a) =
          Function.update (downOf k x y) τ (x (τ, true) ≫ (qdim k (J (t τ)) • a)) :=
        funext fun σ => by
          rcases eq_or_ne σ τ with rfl | hne
          · simp [downOf]
          · simp [downOf, hne]
      have e2 : upOf k x (Function.update y (τ, false) a) = upOf k x y := funext fun σ => by
        simp [upOf]
      rw [totalNetwork, e1, e2]
    exact ⟨fun a b => by rw [e, e, e, smul_add, Preadditive.comp_add]; exact h.map_add _ _,
      fun c a => by rw [e, e, smul_comm, Linear.comp_smul]; exact h.map_smul _ _⟩
  · have h := (prod_networkValue_linear (k := k) (upOf k x y) (downOf k x y) τ).1
    have e : ∀ a, totalNetwork k f t x (Function.update y (τ, true) a) =
        ∏ ξ, networkValue k J f (Function.update (upOf k x y) τ
          (x (τ, false) ≫ (qdim k (J (t τ)) • a))) (downOf k x y) ξ := fun a => by
      have e1 : upOf k x (Function.update y (τ, true) a) =
          Function.update (upOf k x y) τ (x (τ, false) ≫ (qdim k (J (t τ)) • a)) :=
        funext fun σ => by
          rcases eq_or_ne σ τ with rfl | hne
          · simp [upOf]
          · simp [upOf, hne]
      have e2 : downOf k x (Function.update y (τ, true) a) = downOf k x y := funext fun σ => by
        simp [downOf]
      rw [totalNetwork, e1, e2]
    exact ⟨fun a b => by rw [e, e, e, smul_add, Preadditive.comp_add]; exact h.map_add _ _,
      fun c a => by rw [e, e, smul_comm, Linear.comp_smul]; exact h.map_smul _ _⟩

variable (k f t) in
/-- The product of the networks as a multilinear map. -/
noncomputable def totalNetworkMultilinear :
    MultilinearMap k (ColourSpace J f t) (MultilinearMap k (CocolourSpace J f t) k) where
  toFun x :=
    { toFun := totalNetwork k f t x
      map_update_add' := fun y s => (isLinearMap_totalNetwork_right x y s).map_add
      map_update_smul' := fun y s => (isLinearMap_totalNetwork_right x y s).map_smul }
  map_update_add' x s a b := MultilinearMap.ext fun y =>
    (isLinearMap_totalNetwork_left x y s).map_add a b
  map_update_smul' x s c a := MultilinearMap.ext fun y =>
    (isLinearMap_totalNetwork_left x y s).map_smul c a

variable (k J f t) in
/-- The contraction over all tetrahedra of the networks with given labels. -/
noncomputable def networkContraction : k :=
  pairingContraction
    (fun p : M.Simplex 3 × Bool =>
      homTracePairing k (J (firstFace f p) ⊗ J (secondFace f p)) (J (t p.1)))
    (fun _ => homTracePairing_flip_bijective k _ _) (totalNetwork k f t)

/-- Summing the networks over the colours with given labels gives the contraction. -/
theorem sum_colours_eq (B : VertexBases k J)
    [Fintype (∀ τ : M.Simplex 3, Fin (finrank k
      (J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide))) ⟶ J (t τ))))]
    [Fintype (∀ τ : M.Simplex 3, Fin (finrank k
      (J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide))) ⟶ J (t τ))))] :
    ∑ pn : (∀ τ : M.Simplex 3, Fin (finrank k
        (J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide))) ⟶ J (t τ)))) ×
      (∀ τ : M.Simplex 3, Fin (finrank k
        (J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide))) ⟶ J (t τ)))),
      ∏ ξ, fourSimplexValue B ⟨f, t, pn.1, pn.2⟩ ξ = networkContraction k J f t := by
  classical
  rw [networkContraction, show (totalNetwork k f t : (∀ p, ColourSpace J f t p) →
      (∀ p, CocolourSpace J f t p) → k) = fun x y => totalNetworkMultilinear k f t x y from rfl,
    pairingContraction_eq_sum (κ := fun p => Fin (finrank k (ColourSpace J f t p))) _ _
      (totalNetworkMultilinear k f t)
      fun p => B (firstFace f p) (secondFace f p) (t p.1)]
  let e : ((∀ τ : M.Simplex 3, Fin (finrank k
        (J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide))) ⟶ J (t τ)))) ×
      (∀ τ : M.Simplex 3, Fin (finrank k
        (J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide))) ⟶ J (t τ))))) ≃
      (∀ p : M.Simplex 3 × Bool, Fin (finrank k (ColourSpace J f t p))) :=
    { toFun := fun pn p => match p with
        | (τ, true) => pn.1 τ
        | (τ, false) => pn.2 τ
      invFun := fun j => (fun τ => j (τ, true), fun τ => j (τ, false))
      left_inv := fun _ => rfl
      right_inv := fun j => funext fun p => by
        rcases p with ⟨τ, _ | _⟩ <;> rfl }
  refine Finset.sum_bij' (fun pn _ => e pn) (fun j _ => e.symm j) (fun _ _ => @Finset.mem_univ _ (_) _)
    (fun _ _ => @Finset.mem_univ _ (_) _) (fun pn _ => e.symm_apply_apply pn)
    (fun j _ => e.apply_symm_apply j) fun pn _ => ?_
  exact Finset.prod_congr rfl fun ξ _ => fourSimplexValue_eq_networkValue B _ ξ

end Contraction

variable [Fintype ι]

/-- The state sum as a sum of contractions over the labellings. -/
theorem craneYetterSum_eq_contraction (B : VertexBases k J)
    [Fintype (M.Simplex 2 → ι)] [Fintype (M.Simplex 3 → ι)] :
    craneYetterSum k J M B =
      ∑ f : M.Simplex 2 → ι, ∑ t : M.Simplex 3 → ι,
        familyDimension k J ^ ((Fintype.card V : ℤ) - Fintype.card (M.Simplex 1)) *
          (∏ σ, qdim k (J (f σ))) * (∏ τ, (qdim k (J (t τ)))⁻¹) * networkContraction k J f t := by
  classical
  let e : (Σ f : M.Simplex 2 → ι, Σ t : M.Simplex 3 → ι,
      (∀ τ : M.Simplex 3, Fin (finrank k
        (J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide))) ⟶
          J (t τ)))) ×
      (∀ τ : M.Simplex 3, Fin (finrank k
        (J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide))) ⟶
          J (t τ))))) ≃ CSBColouring k J M :=
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun c => ⟨c.face, c.tet, c.pos, c.neg⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [craneYetterSum, ← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr (by ext; simp) fun f _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr (by ext; simp) fun t _ => ?_
  rw [← sum_colours_eq B, Finset.mul_sum]
  simp only [colouringWeight, card_simplex_zero]
  rfl

/-- The state sum does not depend on the bases. -/
theorem craneYetterSum_eq_of_bases (B B' : VertexBases k J) :
    craneYetterSum k J M B = craneYetterSum k J M B' := by
  classical
  rw [craneYetterSum_eq_contraction B, craneYetterSum_eq_contraction B']

end StateSum

end Canon
