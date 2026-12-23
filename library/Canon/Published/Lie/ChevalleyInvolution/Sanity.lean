/-
Tests for the Chevalley involution.
-/
import Canon.Algebra.Lie.TraceForm
import Canon.Lemmas.Gauge.Serre
import Canon.Published.Lie.ChevalleyInvolution
import Canon.QuantumGroup.SymmetricPairClassical

/-!
# The Chevalley involution: values, uniqueness and examples

The values on the generators determine the Chevalley involution. It is its own inverse, it exchanges
the eigenspaces for opposite weights, and it agrees with the Chevalley involutions that occur
elsewhere in the library. For the types `A₁` and `A₂` it is the map `X ↦ -Xᵀ` of matrices of trace
zero.
-/

namespace Published.Lie

open CartanMatrix CartanMatrix.Relations

/-- The generators `H i`, `E i` and `F i` of the Lie algebra of a Cartan matrix. -/
noncomputable def chevalleyGen (R : Type*) [CommRing R] {B : Type*} [DecidableEq B]
    (A : Matrix B B ℤ) (x : Generators B) : Matrix.ToLieAlgebra R A :=
  LieSubmodule.Quotient.mk (N := toIdeal R A) (FreeLieAlgebra.of R x)

variable {R : Type*} [CommRing R] {B : Type*} [DecidableEq B] {A : Matrix B B ℤ}

/-- `ω (H i) = -H i`. -/
theorem chevalleyInvolution_H (i : B) :
    chevalleyInvolution R A (chevalleyGen R A (.H i)) = -chevalleyGen R A (.H i) :=
  congrArg (LieSubmodule.Quotient.mk (N := toIdeal R A)) (by simp [chevalleySubst])

/-- `ω (E i) = -F i`. -/
theorem chevalleyInvolution_E (i : B) :
    chevalleyInvolution R A (chevalleyGen R A (.E i)) = -chevalleyGen R A (.F i) :=
  congrArg (LieSubmodule.Quotient.mk (N := toIdeal R A)) (by simp [chevalleySubst])

/-- `ω (F i) = -E i`. -/
theorem chevalleyInvolution_F (i : B) :
    chevalleyInvolution R A (chevalleyGen R A (.F i)) = -chevalleyGen R A (.E i) :=
  congrArg (LieSubmodule.Quotient.mk (N := toIdeal R A)) (by simp [chevalleySubst])

/-- A homomorphism of Lie algebras from the Lie algebra of a Cartan matrix is determined by its
values on the generators. -/
theorem hom_ext_chevalleyGen {L : Type*} [LieRing L] [LieAlgebra R L]
    {f g : Matrix.ToLieAlgebra R A →ₗ⁅R⁆ L}
    (h : ∀ x, f (chevalleyGen R A x) = g (chevalleyGen R A x)) : f = g := by
  let p : FreeLieAlgebra R (Generators B) →ₗ⁅R⁆ Matrix.ToLieAlgebra R A :=
    { (LieSubmodule.Quotient.mk' (toIdeal R A)).toLinearMap with map_lie' := rfl }
  have hp : f.comp p = g.comp p := FreeLieAlgebra.hom_ext h
  ext x
  obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (toIdeal R A) x
  exact LieHom.congr_fun hp x

/-- The Chevalley involution is the only homomorphism with its values on the generators. -/
theorem eq_chevalleyInvolution (ω : Matrix.ToLieAlgebra R A →ₗ⁅R⁆ Matrix.ToLieAlgebra R A)
    (hH : ∀ i, ω (chevalleyGen R A (.H i)) = -chevalleyGen R A (.H i))
    (hE : ∀ i, ω (chevalleyGen R A (.E i)) = -chevalleyGen R A (.F i))
    (hF : ∀ i, ω (chevalleyGen R A (.F i)) = -chevalleyGen R A (.E i)) :
    ω = (chevalleyInvolution R A).toLieHom := by
  refine hom_ext_chevalleyGen fun x => ?_
  rcases x with i | i | i
  · exact (hH i).trans (chevalleyInvolution_H i).symm
  · exact (hE i).trans (chevalleyInvolution_E i).symm
  · exact (hF i).trans (chevalleyInvolution_F i).symm

/-- The Chevalley involution is its own inverse. -/
theorem chevalleyInvolution_involutive : Function.Involutive (chevalleyInvolution R A) :=
  (chevalleyInvolution R A).left_inv

/-- The Chevalley involution exchanges the eigenspaces of `H i` for `c` and `-c`. -/
theorem lie_H_chevalleyInvolution_iff (i : B) (c : R) (x : Matrix.ToLieAlgebra R A) :
    ⁅chevalleyGen R A (.H i), chevalleyInvolution R A x⁆ = -c • chevalleyInvolution R A x ↔
      ⁅chevalleyGen R A (.H i), x⁆ = c • x := by
  have h : chevalleyInvolution R A ⁅chevalleyGen R A (.H i), x⁆ =
      -⁅chevalleyGen R A (.H i), chevalleyInvolution R A x⁆ := by
    rw [LieEquiv.map_lie, chevalleyInvolution_H, neg_lie]
  refine ⟨fun hx => (chevalleyInvolution R A).injective ?_, fun hx => ?_⟩
  · change chevalleyInvolution R A _ = chevalleyInvolution R A _
    rw [h, hx, map_smul, neg_smul, neg_neg]
  · rw [← neg_neg ⁅chevalleyGen R A (.H i), chevalleyInvolution R A x⁆, ← h, hx, map_smul, neg_smul]

/-- The involution has the values that Kolb's construction of quantum symmetric pairs asks of the
Chevalley involution. -/
theorem isChevalleyInvolution_chevalleyInvolution {I : Type*} [Fintype I] [DecidableEq I]
    (C : QuantumGroup.CartanDatum I) :
    C.IsChevalleyInvolution (chevalleyInvolution ℂ C.cartan).toLieHom := fun i =>
  ⟨chevalleyInvolution_E i, chevalleyInvolution_F i, chevalleyInvolution_H i⟩

/-- The involution is a Chevalley involution relative to the subalgebra spanned by the `H i`. -/
theorem isChevalleyInvolution_span (H : LieSubalgebra R (Matrix.ToLieAlgebra R A))
    (hH : H.toSubmodule = Submodule.span R (Set.range fun i => chevalleyGen R A (.H i))) :
    LieAlgebra.IsChevalleyInvolution H (chevalleyInvolution R A) where
  involutive := chevalleyInvolution_involutive
  apply_eq_neg h hh := by
    replace hh : h ∈ Submodule.span R (Set.range fun i => chevalleyGen R A (.H i)) := hH ▸ hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact chevalleyInvolution_H i
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
    | smul c x _ hx => rw [map_smul, hx, smul_neg]

/-- Let `φ` be a representation by matrices in which each `H i` is symmetric and `E i` and `F i` are
transposes of each other. Then `ω` becomes the map `X ↦ -Xᵀ`. -/
theorem map_chevalleyInvolution_eq_neg_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (φ : Matrix.ToLieAlgebra R A →ₗ[R] Matrix n n R)
    (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x)
    (hH : ∀ i, (φ (chevalleyGen R A (.H i))).transpose = φ (chevalleyGen R A (.H i)))
    (hE : ∀ i, (φ (chevalleyGen R A (.E i))).transpose = φ (chevalleyGen R A (.F i)))
    (x : Matrix.ToLieAlgebra R A) : φ (chevalleyInvolution R A x) = -(φ x).transpose := by
  let := LieRing.ofAssociativeRing (A := Matrix n n R)
  let f : Matrix.ToLieAlgebra R A →ₗ⁅R⁆ Matrix n n R :=
    { φ with map_lie' := fun {x y} => hφ x y }
  let g : Matrix.ToLieAlgebra R A →ₗ⁅R⁆ Matrix n n R :=
    { -((Matrix.transposeLinearEquiv n n R R).toLinearMap ∘ₗ φ) with
      map_lie' := fun {x y} => by
        simp [hφ, Ring.lie_def] }
  refine LieHom.congr_fun (f := f.comp (chevalleyInvolution R A).toLieHom) (g := g)
    (hom_ext_chevalleyGen fun x => ?_) x
  rcases x with i | i | i
  · change φ (chevalleyInvolution R A _) = -(φ _).transpose
    rw [chevalleyInvolution_H, map_neg, hH]
  · change φ (chevalleyInvolution R A _) = -(φ _).transpose
    rw [chevalleyInvolution_E, map_neg, hE]
  · change φ (chevalleyInvolution R A _) = -(φ _).transpose
    rw [chevalleyInvolution_F, map_neg, ← hE, Matrix.transpose_transpose]

/-- On the standard generators of type `A₁`, `ω e = -f`. -/
theorem chevalleyInvolution_serreE_A_one :
    chevalleyInvolution ℂ (CartanMatrix.A 1) (serreE (CartanMatrix.A 1) 0) =
      -serreF (CartanMatrix.A 1) 0 :=
  chevalleyInvolution_E 0

/-- For type `A₁` the Lie algebra is that of the complex `2 × 2` matrices of trace zero, and `ω` is
`X ↦ -Xᵀ`. -/
theorem chevalleyInvolution_A_one :
    ∃ φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ Function.Injective φ ∧
        φ (chevalleyGen ℂ (CartanMatrix.A 1) (.H 0)) = !![1, 0; 0, -1] ∧
          φ (chevalleyGen ℂ (CartanMatrix.A 1) (.E 0)) = !![0, 1; 0, 0] ∧
            ∀ x, φ (chevalleyInvolution ℂ (CartanMatrix.A 1) x) = -(φ x).transpose := by
  obtain ⟨φ, hφ, hH, hE, hF⟩ := Gauge.exists_serre_lift_sl2
  refine ⟨φ, hφ, Gauge.injective_of_serre_lift_sl2 φ hH hE hF, hH, hE,
    map_chevalleyInvolution_eq_neg_transpose φ hφ (fun i => ?_) fun i => ?_⟩
  · rw [Subsingleton.elim i 0]
    refine (congrArg Matrix.transpose hH).trans (Eq.trans ?_ hH.symm)
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Gauge.sl2H]
  · rw [Subsingleton.elim i 0]
    refine (congrArg Matrix.transpose hE).trans (Eq.trans ?_ hF.symm)
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Gauge.sl2E, Gauge.sl2F]

/-- For type `A₂` the involution is `X ↦ -Xᵀ` on the complex `3 × 3` matrices of trace zero. -/
theorem chevalleyInvolution_A_two :
    ∃ φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 2) →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ Function.Injective φ ∧
        ∀ x, φ (chevalleyInvolution ℂ (CartanMatrix.A 2) x) = -(φ x).transpose := by
  obtain ⟨φ, hφ, hH, hE, hF⟩ := Gauge.exists_serre_lift_sl3
  refine ⟨φ, hφ, Gauge.injective_of_serre_lift_sl3 φ hφ hH hE hF,
    map_chevalleyInvolution_eq_neg_transpose φ hφ (fun i => ?_) fun i => ?_⟩
  · refine (congrArg Matrix.transpose (hH i)).trans (Eq.trans ?_ (hH i).symm)
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Gauge.sl3H]
  · refine (congrArg Matrix.transpose (hE i)).trans (Eq.trans ?_ (hF i).symm)
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Gauge.sl3E, Gauge.sl3F]

/-- The identity is not the Chevalley involution for type `A₁`. -/
theorem chevalleyInvolution_ne_refl :
    chevalleyInvolution ℂ (CartanMatrix.A 1) ≠ LieEquiv.refl := by
  intro h
  obtain ⟨φ, -, -, -, hE, hω⟩ := chevalleyInvolution_A_one
  have h1 := hω (chevalleyGen ℂ (CartanMatrix.A 1) (.E 0))
  rw [h] at h1
  have h2 := congrFun (congrFun ((hE.symm.trans h1).trans (by rw [hE])) 0) 1
  simp at h2

end Published.Lie
