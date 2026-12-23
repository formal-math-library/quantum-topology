/-
The torus of the adjoint group of a Lie algebra of finite type.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.InvariantForm

/-!
# The adjoint torus

For values `c` at the simple roots exactly one endomorphism is a torus element in the sense of
`CartanMatrix.IsTorusElement`: the automorphism that multiplies the root space of `γ` by
`∏ i, c i ^ γ i`.  It is multiplicative in `c` and preserves the two nilradicals.
-/

noncomputable section

open Canon.SerreAlgebra Finsupp

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
/-- An iterated bracket of multiples is a multiple of the iterated bracket. -/
theorem iterate_lie_smul {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a b : ℂ) (x y : L) (n : ℕ) :
    (fun z => ⁅a • x, z⁆)^[n] (b • y) = (a ^ n * b) • (fun z => ⁅x, z⁆)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, smul_lie, lie_smul,
      smul_smul, ← mul_assoc, ← pow_succ']

/-- The generators scaled by `c` have Serre's relations. -/
theorem isSerreFamily_torus (c : I → ℂˣ) :
    IsSerreFamily C.cartan (Matrix.ToLieAlgebra ℂ C.cartan) (genH ℂ C.cartan)
      (fun i => (c i : ℂ) • genE ℂ C.cartan i)
      (fun i => ((c i)⁻¹ : ℂˣ).val • genF ℂ C.cartan i) := by
  have hs := isSerreFamily_gen (k := ℂ) (A := C.cartan)
  refine ⟨hs.lie_H_H, fun i => ?_, fun i j h => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_⟩
  · rw [smul_lie, lie_smul, smul_smul, Units.mul_inv, one_smul, hs.lie_E_F_self]
  · rw [smul_lie, lie_smul, hs.lie_E_F_ne i j h, smul_zero, smul_zero]
  · rw [lie_smul, hs.lie_H_E, smul_comm]
  · rw [lie_smul, hs.lie_H_F, smul_neg, smul_comm]
  · rw [smul_lie, lie_smul, smul_smul, iterate_lie_smul, hs.serre_E, smul_zero]
  · rw [smul_lie, lie_smul, smul_smul, iterate_lie_smul, hs.serre_F, smul_zero]

/-- The torus element with the values `c` at the simple roots. -/
def torusAut (c : I → ℂˣ) : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  (Canon.SerreAlgebra.lift (C.isSerreFamily_torus c)).toLinearMap

/-- The values on the generators. -/
theorem torusAut_gen (c : I → ℂˣ) (i : I) :
    C.torusAut c (CartanMatrix.serreH C.cartan i) = CartanMatrix.serreH C.cartan i ∧
      C.torusAut c (CartanMatrix.serreE C.cartan i) = (c i : ℂ) • CartanMatrix.serreE C.cartan i ∧
        C.torusAut c (CartanMatrix.serreF C.cartan i) =
          ((c i)⁻¹ : ℂˣ).val • CartanMatrix.serreF C.cartan i :=
  lift_gen (C.isSerreFamily_torus c) i

/-- The torus element takes brackets to brackets. -/
theorem torusAut_lie (c : I → ℂˣ) (x y : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.torusAut c ⁅x, y⁆ = ⁅C.torusAut c x, C.torusAut c y⁆ :=
  LieHom.map_lie _ x y

/-- `torusAut c` is a torus element with the values `c`. -/
theorem isTorusElement_torusAut (c : I → ℂˣ) :
    CartanMatrix.IsTorusElement C.cartan c (C.torusAut c) :=
  ⟨C.torusAut_lie c, fun i => (C.torusAut_gen c i).2⟩

/-- **A torus element is determined by its values at the simple roots.** -/
theorem eq_torusAut {c : I → ℂˣ} {t : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (ht : CartanMatrix.IsTorusElement C.cartan c t) : t = C.torusAut c := by
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
    { LinearMap.eqLocus t (C.torusAut c) with
      lie_mem' := fun {a b} ha hb => by
        change t ⁅a, b⁆ = C.torusAut c ⁅a, b⁆
        change t a = C.torusAut c a at ha
        change t b = C.torusAut c b at hb
        rw [ht.1, C.torusAut_lie, ha, hb] }
  exact LinearMap.ext fun x => eq_top_of_genE_genF_mem C.cartan S
    (fun i => (ht.2 i).1.trans (C.torusAut_gen c i).2.1.symm)
    (fun i => (ht.2 i).2.trans (C.torusAut_gen c i).2.2.symm) x

/-- The torus elements multiply as their values. -/
theorem torusAut_mul (c d : I → ℂˣ) :
    C.torusAut (c * d) = C.torusAut c * C.torusAut d := by
  refine (C.eq_torusAut ⟨fun x y => ?_, fun i => ⟨?_, ?_⟩⟩).symm
  · simp only [Module.End.mul_apply, C.torusAut_lie]
  · rw [Module.End.mul_apply, (C.torusAut_gen d i).2.1, map_smul, (C.torusAut_gen c i).2.1,
      smul_smul, Pi.mul_apply, Units.val_mul, mul_comm]
  · rw [Module.End.mul_apply, (C.torusAut_gen d i).2.2, map_smul, (C.torusAut_gen c i).2.2,
      smul_smul, Pi.mul_apply, mul_inv, Units.val_mul, mul_comm]

/-- The trivial values give the identity. -/
theorem torusAut_one : C.torusAut 1 = 1 :=
  (C.eq_torusAut ⟨fun _ _ => rfl, fun i => by simp⟩).symm

/-- The inverse values give the inverse. -/
theorem torusAut_mul_inv (c : I → ℂˣ) :
    C.torusAut c * C.torusAut c⁻¹ = 1 ∧ C.torusAut c⁻¹ * C.torusAut c = 1 := by
  rw [← torusAut_mul, ← torusAut_mul, mul_inv_cancel, inv_mul_cancel, torusAut_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq I] in
/-- The character of the values `c` at a degree. -/
def torusCharacter (c : I → ℂˣ) (γ : I →₀ ℤ) : ℂˣ :=
  γ.prod fun i n => c i ^ n

omit [DecidableEq I] in
/-- The character is multiplicative. -/
theorem torusCharacter_add (c : I → ℂˣ) (γ δ : I →₀ ℤ) :
    torusCharacter c (γ + δ) = torusCharacter c γ * torusCharacter c δ := by
  classical
  exact prod_add_index' (fun i => zpow_zero (c i)) fun i => zpow_add (c i)

omit [DecidableEq I] in
/-- The character at zero is one. -/
theorem torusCharacter_zero (c : I → ℂˣ) : torusCharacter c 0 = 1 :=
  prod_zero_index

omit [DecidableEq I] in
/-- The character at an opposite degree is the inverse. -/
theorem torusCharacter_neg (c : I → ℂˣ) (γ : I →₀ ℤ) :
    torusCharacter c (-γ) = (torusCharacter c γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← torusCharacter_add, neg_add_cancel, torusCharacter_zero])

omit [DecidableEq I] in
/-- The character at a simple root is its value. -/
theorem torusCharacter_single (c : I → ℂˣ) (i : I) : torusCharacter c (single i 1) = c i := by
  simp [torusCharacter]

omit [DecidableEq I] in
/-- The opposite of the degree of a word. -/
theorem sum_map_neg_single (l : List I) :
    (l.map fun i => -single i (1 : ℤ)).sum = -content l := by
  induction l with
  | nil => simp [content]
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; simp [content, add_comm]

/-- **A torus element is scalar on each root space.** -/
theorem torusAut_of_mem (c : I → ℂˣ) {γ : I →₀ ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace γ) : C.torusAut c x = (torusCharacter c γ : ℂ) • x := by
  have hword : ∀ (g : I → Matrix.ToLieAlgebra ℂ C.cartan) (ε : I → I →₀ ℤ),
      (∀ i, C.torusAut c (g i) = (torusCharacter c (ε i) : ℂ) • g i) → ∀ l : List I,
      C.torusAut c (wordBracket g l) =
        (torusCharacter c (l.map ε).sum : ℂ) • wordBracket g l := by
    intro g ε hg l
    induction l with
    | nil => simp [wordBracket]
    | cons i l ih =>
      rcases l with _ | ⟨j, l⟩
      · simpa [wordBracket] using hg i
      · rw [wordBracket, C.torusAut_lie, hg, ih, smul_lie, lie_smul, smul_smul]
        simp only [List.map_cons, List.sum_cons, torusCharacter_add, Units.val_mul]
  suffices h : C.rootSpace γ ≤
      LinearMap.eqLocus (C.torusAut c) ((torusCharacter c γ : ℂ) • LinearMap.id) from h hx
  refine Submodule.span_le.2 ?_
  rintro _ (⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨rfl, j, rfl⟩)
  · exact hword (CartanMatrix.serreE C.cartan) (fun i => single i 1)
      (fun i => by rw [torusCharacter_single]; exact (C.torusAut_gen c i).2.1) l
  · have h := hword (CartanMatrix.serreF C.cartan) (fun i => -single i 1)
      (fun i => by
        rw [torusCharacter_neg, torusCharacter_single]; exact (C.torusAut_gen c i).2.2) l
    rwa [sum_map_neg_single] at h
  · rw [torusCharacter_zero, Units.val_one, one_smul]
    exact (C.torusAut_gen c j).1

/-- A torus element preserves every root space. -/
theorem torusAut_mem_rootSpace (c : I → ℂˣ) {γ : I →₀ ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace γ) : C.torusAut c x ∈ C.rootSpace γ := by
  rw [C.torusAut_of_mem c hx]
  exact Submodule.smul_mem _ _ hx

variable [Fintype I] (hC : C.IsFiniteType)

include hC in
/-- A torus element preserves `𝔫₊`. -/
theorem torusAut_mem_pos (c : I → ℂˣ) {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.posNilradical C.cartan) :
    C.torusAut c x ∈ CartanMatrix.posNilradical C.cartan := by
  suffices h : (CartanMatrix.posNilradical C.cartan).toSubmodule ≤
      (CartanMatrix.posNilradical C.cartan).toSubmodule.comap (C.torusAut c) from h hx
  conv_lhs => rw [C.posNilradical_eq_iSup hC]
  exact iSup₂_le fun γ hγ y hy =>
    C.rootSpace_le_posNilradical hγ (C.torusAut_mem_rootSpace c hy)

include hC in
/-- A torus element preserves `𝔫₋`. -/
theorem torusAut_mem_neg (c : I → ℂˣ) {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.negNilradical C.cartan) :
    C.torusAut c x ∈ CartanMatrix.negNilradical C.cartan := by
  suffices h : (CartanMatrix.negNilradical C.cartan).toSubmodule ≤
      (CartanMatrix.negNilradical C.cartan).toSubmodule.comap (C.torusAut c) from h hx
  conv_lhs => rw [C.negNilradical_eq_iSup hC]
  exact iSup₂_le fun γ hγ y hy =>
    C.rootSpace_le_negNilradical hγ (C.torusAut_mem_rootSpace c hy)

end QuantumGroup.CartanDatum

end
