import Canon.Published2.LieSuper.TripleSystem
import Canon.Published2.LieSuper.EvenPart
import Canon.Lemmas.LieSuper.DTwoOneOsp
import Canon.Lemmas.LieSuper.OspDim
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Tactic

/-!
# Tests for Lie superalgebras from orthogonal triple systems
-/

namespace Published2.LieSuper.TripleSystemSanity

open LieSuperalgebraB LieAlgebra.SpecialLinear Matrix

section General

variable {R K V : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [AddCommGroup V] [Module R V]
  [LieRingModule K V] [LieModule R K V] {b : LinearMap.BilinForm R V} {φ : V →ₗ[R] V →ₗ[R] K}
  (h1 : ∀ x y, b x y = b y x) (h2 : ∀ (X : K) (x y : V), b ⁅X, x⁆ y + b x ⁅X, y⁆ = 0)
  (h3 : ∀ x y, φ x y = -φ y x)
  (h4 : ∀ (X : K) (x y : V), ⁅X, φ x y⁆ = φ ⁅X, x⁆ y + φ x ⁅X, y⁆)
  (h5 : ∀ x y z : V, ⁅φ x y, z⁆ + ⁅φ x z, y⁆ = b x y • z + b x z • y - (2 * b y z) • x)

/-- The `sl(2)`-part of a bracket. -/
theorem bracket_sl (p q : (sl (Fin 2) R × K) × (Fin 2 → V)) :
    ((ofTripleSystem b φ h1 h2 h3 h4 h5).bracket p q).1.1.1 =
      p.1.1.1 * q.1.1.1 - q.1.1.1 * p.1.1.1 +
        !![b (p.2 0) (q.2 1) + b (p.2 1) (q.2 0), -2 * b (p.2 0) (q.2 0);
          2 * b (p.2 1) (q.2 1), -(b (p.2 0) (q.2 1) + b (p.2 1) (q.2 0))] := rfl

/-- The `K`-part of a bracket. -/
theorem bracket_K (p q : (sl (Fin 2) R × K) × (Fin 2 → V)) :
    ((ofTripleSystem b φ h1 h2 h3 h4 h5).bracket p q).1.2 =
      ⁅p.1.2, q.1.2⁆ + (φ (p.2 0) (q.2 1) - φ (p.2 1) (q.2 0)) := rfl

/-- The odd part of a bracket. -/
theorem bracket_odd (p q : (sl (Fin 2) R × K) × (Fin 2 → V)) (i : Fin 2) :
    ((ofTripleSystem b φ h1 h2 h3 h4 h5).bracket p q).2 i =
      p.1.1.1 i 0 • q.2 0 + p.1.1.1 i 1 • q.2 1 + ⁅p.1.2, q.2 i⁆ -
        (q.1.1.1 i 0 • p.2 0 + q.1.1.1 i 1 • p.2 1 + ⁅q.1.2, p.2 i⁆) := rfl

/-- The even elements are the pairs of a matrix of trace zero and an element of `K`, with the
bracket of the two Lie algebras. -/
theorem bracket_even (A B : sl (Fin 2) R) (X Y : K) :
    (ofTripleSystem b φ h1 h2 h3 h4 h5).bracket ((A, X), 0) ((B, Y), 0) =
      ((⁅A, B⁆, ⁅X, Y⁆), 0) := by
  simp [ofTripleSystem, ofPairing]

/-- A matrix acts on the plane and an element of `K` on `V`. -/
theorem bracket_even_odd (A : sl (Fin 2) R) (X : K) (u : Fin 2 → R) (x : V) :
    (ofTripleSystem b φ h1 h2 h3 h4 h5).bracket ((A, X), 0) (0, fun i => u i • x) =
      (0, fun i => (A.1 *ᵥ u) i • x + u i • ⁅X, x⁆) := by
  refine Prod.ext (by simp [ofTripleSystem, ofPairing]) (funext fun i => ?_)
  simp [bracket_odd, mulVec, dotProduct, add_smul, mul_smul]

/-- The `sl(2)`-part of the bracket of two odd elements. -/
theorem bracket_odd_fst (u v w : Fin 2 → R) (x y : V) :
    ((ofTripleSystem b φ h1 h2 h3 h4 h5).bracket (0, fun i => u i • x)
      (0, fun i => v i • y)).1.1.1 *ᵥ w =
      b x y • ((w 0 * u 1 - w 1 * u 0) • v + (w 0 * v 1 - w 1 * v 0) • u) := by
  rw [bracket_sl]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct] <;> ring

/-- The `K`-part of the bracket of two odd elements. -/
theorem bracket_odd_snd (u v : Fin 2 → R) (x y : V) :
    ((ofTripleSystem b φ h1 h2 h3 h4 h5).bracket (0, fun i => u i • x) (0, fun i => v i • y)).1.2 =
      (u 0 * v 1 - u 1 * v 0) • φ x y := by
  simp only [bracket_K, Prod.snd_zero, lie_self, map_smul, LinearMap.smul_apply]
  module

/-- The even part is the sum of `sl(2)` and `K`. -/
theorem hasEvenPart_ofTripleSystem :
    HasEvenPart (ofTripleSystem b φ h1 h2 h3 h4 h5) (sl (Fin 2) R × K) := by
  have h0 : ∀ p : (ofTripleSystem b φ h1 h2 h3 h4 h5).part 0, p.1.2 = 0 := fun p => by
    simpa [ofTripleSystem, ofPairing] using p.2
  refine ⟨{ toFun := fun p => p.1.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨(x, 0), by simp [ofTripleSystem, ofPairing]⟩
            left_inv := fun p => Subtype.ext (Prod.ext rfl (h0 p).symm)
            right_inv := fun _ => rfl }, fun p q r h => ?_⟩
  change r.1.1 = ⁅p.1.1, q.1.1⁆
  simpa [ofTripleSystem, ofPairing, h0 p] using congrArg Prod.fst h

end General

section Line

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The triple system of the line with the form `x y` and an abelian Lie algebra that acts by zero:
the square of the odd element `e₀` is the matrix `w ↦ 2 ω(w, e₀) e₀`. -/
theorem ofTripleSystem_line (h1 : ∀ X x y : ℚ, LinearMap.mul ℚ ℚ ⁅X, x⁆ y +
      LinearMap.mul ℚ ℚ x ⁅X, y⁆ = 0)
    (h2 : ∀ x y, (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) x y = -(0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) y x)
    (h3 : ∀ X x y : ℚ, ⁅X, (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) x y⁆ =
      (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) ⁅X, x⁆ y + (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) x ⁅X, y⁆)
    (h4 : ∀ x y z : ℚ, ⁅(0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) x y, z⁆ + ⁅(0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) x z, y⁆ =
      LinearMap.mul ℚ ℚ x y • z + LinearMap.mul ℚ ℚ x z • y - (2 * LinearMap.mul ℚ ℚ y z) • x) :
    ((ofTripleSystem (LinearMap.mul ℚ ℚ) 0 mul_comm h1 h2 h3 h4).bracket (0, ![1, 0])
      (0, ![1, 0])).1.1.1 = !![0, -2; 0, 0] := by
  refine (bracket_sl _ _ _ _ _ _ _).trans ?_
  simp

end Line

/-! ### The orthosymplectic Lie superalgebras `osp(n|2)` -/

section Orthogonal

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {b : LinearMap.BilinForm R V}

/-- The endomorphism `z ↦ b(x, z) y - b(y, z) x` of a module with a symmetric form `b` preserves the
form infinitesimally. -/
theorem orthogonal_mem (hb : ∀ x y, b x y = b y x) (x y : V) :
    (b x).smulRight y - (b y).smulRight x ∈ skewAdjointLieSubalgebra b := by
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun z w => ?_
  simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Pi.neg_apply, map_neg]
  rw [hb z x, hb z y]
  ring

/-- The pairing of the module `V` with values in the Lie algebra `so(V)` of a symmetric form. -/
def orthogonalPairing (hb : ∀ x y, b x y = b y x) : V →ₗ[R] V →ₗ[R] skewAdjointLieSubalgebra b :=
  LinearMap.mk₂ R (fun x y => ⟨_, orthogonal_mem hb x y⟩)
    (fun x x' y => Subtype.ext (LinearMap.ext fun w => by simp; module))
    (fun c x y => Subtype.ext (LinearMap.ext fun w => by simp; module))
    (fun x y y' => Subtype.ext (LinearMap.ext fun w => by simp; module))
    (fun c x y => Subtype.ext (LinearMap.ext fun w => by simp; module))

/-- The Lie superalgebra `sl(2) ⊕ so(V) ⊕ (R² ⊗ V)` of a module with a symmetric form. -/
def orthogonal (hb : ∀ x y, b x y = b y x) :
    LieSuperalgebraB R ((sl (Fin 2) R × skewAdjointLieSubalgebra b) × (Fin 2 → V)) :=
  ofTripleSystem b (orthogonalPairing hb) hb
    (fun X x y => by
      have h := (LinearMap.mem_skewAdjointSubmodule _).1 X.2 x y
      rw [Pi.neg_apply, map_neg] at h
      exact add_eq_zero_iff_eq_neg.2 h)
    (fun x y => Subtype.ext (neg_sub _ _).symm)
    (fun X x y => Subtype.ext (LinearMap.ext fun w => by
      have h1 := (LinearMap.mem_skewAdjointSubmodule _).1 X.2 x w
      have h2 := (LinearMap.mem_skewAdjointSubmodule _).1 X.2 y w
      rw [Pi.neg_apply, map_neg] at h1 h2
      change X.1 (b x w • y - b y w • x) - (b x (X.1 w) • y - b y (X.1 w) • x) =
        (b (X.1 x) w • y - b y w • X.1 x) + (b x w • X.1 y - b (X.1 y) w • x)
      rw [h1, h2, map_sub, map_smul, map_smul]
      module))
    fun x y z => by
      change (b x z • y - b y z • x) + (b x y • z - b z y • x) = _
      rw [hb z y]
      module

/-- The dot product of `n`-space, as a bilinear form. -/
abbrev dot (R : Type*) [CommRing R] (n : ℕ) : LinearMap.BilinForm R (Fin n → R) :=
  dotProductBilin R R

/-- The entries of a matrix of `osp(n|2)`. -/
theorem mem_osp_iff {n : ℕ} {X : Matrix (Fin n ⊕ (Fin 1 ⊕ Fin 1)) (Fin n ⊕ (Fin 1 ⊕ Fin 1)) R} :
    X ∈ ospSubmodule R n 1 ↔ (∀ i j, X (.inl j) (.inl i) = -X (.inl i) (.inl j)) ∧
      (∀ i, X (.inl i) (.inr (.inl 0)) = -X (.inr (.inr 0)) (.inl i) ∧
        X (.inl i) (.inr (.inr 0)) = X (.inr (.inl 0)) (.inl i)) ∧
      X (.inr (.inl 0)) (.inr (.inl 0)) = -X (.inr (.inr 0)) (.inr (.inr 0)) := by
  rw [← fromBlocks_toBlocks X, fromBlocks_mem_ospSubmodule_iff]
  simp [← Matrix.ext_iff, Matrix.mul_apply, Matrix.J, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁,
    toBlocks₂₂]
  exact fun _ _ h => h.symm

/-- The even and the odd blocks of a matrix of `osp(n|2)`, as an element of `orthogonal`. -/
def ospBlocks (n : ℕ) : ospSubmodule R n 1 →ₗ[R]
    (sl (Fin 2) R × skewAdjointLieSubalgebra (dot R n)) × (Fin 2 → Fin n → R) where
  toFun X := ((⟨!![X.1 (.inr (.inl 0)) (.inr (.inl 0)), -X.1 (.inr (.inl 0)) (.inr (.inr 0));
          -X.1 (.inr (.inr 0)) (.inr (.inl 0)), X.1 (.inr (.inr 0)) (.inr (.inr 0))],
        LinearMap.mem_ker.2 (by simp [Matrix.trace_fin_two, (mem_osp_iff.1 X.2).2.2])⟩,
      ⟨X.1.toBlocks₁₁.mulVecLin, (LinearMap.mem_skewAdjointSubmodule _).2 fun v w => by
        have h : X.1.toBlocks₁₁ᵀ = -X.1.toBlocks₁₁ :=
          Matrix.ext fun i j => (mem_osp_iff.1 X.2).1 i j
        change (X.1.toBlocks₁₁ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ -(X.1.toBlocks₁₁ *ᵥ w)
        rw [dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct,
          neg_neg]⟩),
    ![fun j => X.1 (.inr (.inl 0)) (.inl j), fun j => -X.1 (.inr (.inr 0)) (.inl j)])
  map_add' X Y := by
    refine Prod.ext (Prod.ext (Subtype.ext (Matrix.ext fun i j => ?_)) (Subtype.ext
      (LinearMap.ext fun v => add_mulVec X.1.toBlocks₁₁ Y.1.toBlocks₁₁ v))) (funext fun i => ?_)
    · fin_cases i <;> fin_cases j
      exacts [rfl, neg_add _ _, neg_add _ _, rfl]
    · fin_cases i
      exacts [rfl, funext fun j => neg_add _ _]
  map_smul' c X := by
    refine Prod.ext (Prod.ext (Subtype.ext (Matrix.ext fun i j => ?_)) (Subtype.ext
      (LinearMap.ext fun v => smul_mulVec c X.1.toBlocks₁₁ v))) (funext fun i => ?_)
    · fin_cases i <;> fin_cases j
      exacts [rfl, (mul_neg _ _).symm, (mul_neg _ _).symm, rfl]
    · fin_cases i
      exacts [rfl, funext fun j => (mul_neg _ _).symm]

/-- The Lie superalgebra of `n`-space with the dot product is `osp(n|2)`. -/
theorem isOsp_orthogonal (n : ℕ) : (orthogonal (b := dot R n) dotProduct_comm).IsOsp n 2 := by
  refine ⟨1, rfl, ospSubmodule_closed R n 1, ospSubmodule_graded R n 1, ospBlocks n, ?_,
    fun X => ?_, fun i X hX => ?_, fun X Y Z hZ => ?_⟩
  · rintro ⟨⟨D, A⟩, f⟩
    have hD : D.1 0 0 = -D.1 1 1 := eq_neg_of_add_eq_zero_left (by
      simpa [Matrix.trace_fin_two] using LinearMap.mem_ker.1 D.2)
    have hA : ∀ i j, LinearMap.toMatrix' A.1 j i = -LinearMap.toMatrix' A.1 i j := fun i j => by
      have h := (LinearMap.mem_skewAdjointSubmodule _).1 A.2 (Pi.single i 1) (Pi.single j 1)
      simpa using h
    refine ⟨⟨fromBlocks (LinearMap.toMatrix' A.1)
      (of fun i => Sum.elim (fun _ => f 1 i) fun _ => f 0 i)
      (of (Sum.elim (fun _ => f 0) fun _ => -f 1))
      (of (Sum.elim (fun _ => Sum.elim (fun _ => D.1 0 0) fun _ => -D.1 0 1)
        fun _ => Sum.elim (fun _ => -D.1 1 0) fun _ => D.1 1 1)),
      mem_osp_iff.2 ⟨hA, fun i => by simp, hD⟩⟩, Prod.ext (Prod.ext (Subtype.ext
        (Matrix.ext fun i j => ?_)) (Subtype.ext ?_)) (funext fun i => ?_)⟩
    · fin_cases i <;> fin_cases j <;> simp [ospBlocks]
    · exact Matrix.toLin'_toMatrix' A.1
    · fin_cases i <;> simp [ospBlocks]
  · refine ⟨fun h => ?_, fun h => by rw [show X = 0 from Subtype.ext h, map_zero]⟩
    have hD : ∀ i j, (ospBlocks n X).1.1.1 i j = 0 := fun i j => by rw [h]; rfl
    have hA : ∀ i j, X.1 (.inl i) (.inl j) = 0 := fun i j => by
      have h1 : (ospBlocks n X).1.2.1 (Pi.single j 1) i = 0 := by rw [h]; rfl
      rwa [show (ospBlocks n X).1.2.1 (Pi.single j 1) = X.1.toBlocks₁₁ *ᵥ Pi.single j 1 from rfl,
        mulVec_single_one] at h1
    have hC : ∀ i j, (ospBlocks n X).2 i j = 0 := fun i j => by rw [h]; rfl
    have h1 := (mem_osp_iff.1 X.2).2.1
    have h2 : ∀ j, X.1 (.inr (.inl 0)) (.inl j) = 0 := hC 0
    have h3 : ∀ j, X.1 (.inr (.inr 0)) (.inl j) = 0 := fun j => neg_eq_zero.1 (hC 1 j)
    have h4 : ∀ i j, X.1 i j = 0 := by
      simp only [Sum.forall, Fin.forall_fin_one]
      exact ⟨fun i => ⟨hA i, (h1 i).1.trans (neg_eq_zero.2 (h3 i)), (h1 i).2.trans (h2 i)⟩,
        ⟨h2, hD 0 0, neg_eq_zero.1 (hD 0 1)⟩, h3, neg_eq_zero.1 (hD 1 0), hD 1 1⟩
    exact (Submodule.mem_bot R).2 (Matrix.ext h4)
  · have h10 : (1 : ZMod 2) + 0 ≠ 0 := by decide
    have h00 : (0 : ZMod 2) + 0 ≠ 1 := by decide
    have h11 : (1 : ZMod 2) + 1 ≠ 1 := by decide
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · have h : (ospBlocks n X).2 = 0 := by
        ext i j
        fin_cases i
        exacts [hX (.inr (.inl 0)) (.inl j) h10, neg_eq_zero.2 (hX (.inr (.inr 0)) (.inl j) h10)]
      simpa [orthogonal, ofTripleSystem, ofPairing] using h
    · have h : (ospBlocks n X).1 = 0 := by
        refine Prod.ext (Subtype.ext (Matrix.ext fun i j => ?_))
          (Subtype.ext (LinearMap.ext fun v => ?_))
        · fin_cases i <;> fin_cases j
          exacts [hX _ _ h11, neg_eq_zero.2 (hX _ _ h11), neg_eq_zero.2 (hX _ _ h11), hX _ _ h11]
        · have h1 : X.1.toBlocks₁₁ = 0 := Matrix.ext fun i j => hX _ _ h00
          change X.1.toBlocks₁₁ *ᵥ v = 0
          rw [h1, zero_mulVec]
      simpa [orthogonal, ofTripleSystem, ofPairing] using h
  · obtain ⟨hX, h1, -⟩ := mem_osp_iff.1 X.2
    obtain ⟨hY, h2, -⟩ := mem_osp_iff.1 Y.2
    have hZ' : Z.1 = LieSuper.superCommutator _ X.1 Y.1 := hZ
    rw [← fromBlocks_toBlocks X.1, ← fromBlocks_toBlocks Y.1, superCommutator_fromBlocks] at hZ'
    have hs : ∀ i j, ∑ x, Y.1 (.inr i) (.inl x) * X.1 (.inr j) (.inl x) =
        ∑ x, X.1 (.inr j) (.inl x) * Y.1 (.inr i) (.inl x) := fun i j => by simp only [mul_comm]
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext (LinearMap.ext fun v => ?_)))
      (funext fun i => ?_)
    · refine Eq.trans ?_ (bracket_sl _ _ _ _ _ _ _).symm
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ospBlocks, hZ', Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, h1,
          h2, dotProduct, hs] <;> ring
    · refine Eq.trans ?_ (congrArg (fun A : skewAdjointLieSubalgebra (dot R n) => A.1 v)
        (bracket_K _ _ _ _ _ _ _)).symm
      change Z.1.toBlocks₁₁ *ᵥ v = X.1.toBlocks₁₁ *ᵥ (Y.1.toBlocks₁₁ *ᵥ v) -
        Y.1.toBlocks₁₁ *ᵥ (X.1.toBlocks₁₁ *ᵥ v) +
          (((ospBlocks n X).2 0 ⬝ᵥ v) • (ospBlocks n Y).2 1 -
            ((ospBlocks n Y).2 1 ⬝ᵥ v) • (ospBlocks n X).2 0 -
            (((ospBlocks n X).2 1 ⬝ᵥ v) • (ospBlocks n Y).2 0 -
              ((ospBlocks n Y).2 0 ⬝ᵥ v) • (ospBlocks n X).2 1))
      simp only [hZ', toBlocks_fromBlocks₁₁, add_mulVec, sub_mulVec, ← mulVec_mulVec]
      congr 1
      ext i
      simp [-mulVec_mulVec, mulVec, dotProduct, toBlocks₁₂, toBlocks₂₁, h1, h2, ospBlocks]
      ring
    · refine Eq.trans ?_ (bracket_odd _ _ _ _ _ _ _ i).symm
      ext j
      have hXj := fun k => hX j k
      have hYj := fun k => hY j k
      have hc : ∀ i, ∑ k, X.1 (.inr i) (.inl k) * Y.1 (.inl j) (.inl k) =
          ∑ k, Y.1 (.inl j) (.inl k) * X.1 (.inr i) (.inl k) := fun i => by simp only [mul_comm]
      have hc' : ∀ i, ∑ k, Y.1 (.inr i) (.inl k) * X.1 (.inl j) (.inl k) =
          ∑ k, X.1 (.inl j) (.inl k) * Y.1 (.inr i) (.inl k) := fun i => by simp only [mul_comm]
      fin_cases i <;>
        simp [ospBlocks, hZ', Matrix.mul_apply, toBlocks₁₁, toBlocks₂₁, toBlocks₂₂, mulVec,
          dotProduct, hXj, hYj, hc, hc'] <;> ring

end Orthogonal

end Published2.LieSuper.TripleSystemSanity
