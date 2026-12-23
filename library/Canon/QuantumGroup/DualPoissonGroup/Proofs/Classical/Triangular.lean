/-
The triangular decomposition of the Lie algebra of a Cartan datum of finite type.
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Canon.QuantumGroup.DualPoissonGroup

/-!
# Root spaces and the triangular decomposition

For a Cartan datum `C` of finite type the Lie algebra `𝔤` of its Cartan matrix is the direct sum
of its root spaces.  The root spaces of positive degree make up `CartanMatrix.posNilradical`,
those of negative degree `CartanMatrix.negNilradical`, and the one of degree zero is
`CartanMatrix.cartanSpan`.

* `QuantumGroup.CartanDatum.rootSpace`: the root space of a degree in the root lattice.
* `QuantumGroup.CartanDatum.rootSpace_induction`: a property stable under sums that holds on the
  root spaces holds everywhere.
* `QuantumGroup.CartanDatum.posNilradical_eq_iSup`, `QuantumGroup.CartanDatum.cartanSpan_eq`,
  `QuantumGroup.CartanDatum.negNilradical_eq_iSup`: the three parts as sums of root spaces.
-/

noncomputable section

open Canon.SerreAlgebra Finsupp

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The root space of degree `γ` in the Lie algebra of the Cartan matrix. -/
def rootSpace (γ : I →₀ ℤ) : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  piece C.toOther ℂ γ

/-- `E i` has the degree of the simple root. -/
theorem serreE_mem_rootSpace (i : I) :
    CartanMatrix.serreE C.cartan i ∈ C.rootSpace (single i 1) :=
  genE_mem (D := C.toOther) (k := ℂ) i

/-- `F i` has the degree of the opposite of the simple root. -/
theorem serreF_mem_rootSpace (i : I) :
    CartanMatrix.serreF C.cartan i ∈ C.rootSpace (-single i 1) :=
  genF_mem (D := C.toOther) (k := ℂ) i

/-- `H i` has degree zero. -/
theorem serreH_mem_rootSpace (i : I) : CartanMatrix.serreH C.cartan i ∈ C.rootSpace 0 :=
  genH_mem (D := C.toOther) (k := ℂ) i

/-- `H i` acts on the root space of `γ` by the value of its coroot at `γ`. -/
theorem lie_serreH_of_mem {γ : I →₀ ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace γ) (i : I) :
    ⁅CartanMatrix.serreH C.cartan i, x⁆ = (C.simpleCoroot i γ : ℂ) • x := by
  rw [← coroot_rootLattice_toOther, Int.cast_smul_eq_zsmul]
  exact lie_genH_of_mem (D := C.toOther) (k := ℂ) hx i

/-- A root space that is not zero has a non-negative or a non-positive degree. -/
theorem nonneg_or_nonpos_of_rootSpace_ne_bot {γ : I →₀ ℤ} (h : C.rootSpace γ ≠ ⊥) :
    0 ≤ γ ∨ γ ≤ 0 :=
  nonneg_or_nonpos_of_piece_ne_bot (D := C.toOther) (k := ℂ) h

/-- The root spaces span. -/
theorem iSup_rootSpace : ⨆ γ, C.rootSpace γ = ⊤ :=
  iSup_piece (D := C.toOther) (k := ℂ)

/-- A property stable under sums that holds on every root space holds everywhere. -/
theorem rootSpace_induction {p : Matrix.ToLieAlgebra ℂ C.cartan → Prop}
    (x : Matrix.ToLieAlgebra ℂ C.cartan) (mem : ∀ γ, ∀ x ∈ C.rootSpace γ, p x) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  Submodule.iSup_induction _ (motive := p)
    (C.iSup_rootSpace.symm ▸ Submodule.mem_top : x ∈ ⨆ γ, C.rootSpace γ) mem zero add

/-- Two linear maps that agree on every root space are equal. -/
theorem linearMap_ext_rootSpace {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] M}
    (h : ∀ γ, ∀ x ∈ C.rootSpace γ, f x = g x) : f = g :=
  LinearMap.ext fun x => C.rootSpace_induction (p := fun x => f x = g x) x h (by simp)
    fun a b ha hb => by rw [map_add, map_add, ha, hb]

/-- The bracket adds degrees. -/
theorem lie_mem_rootSpace [Fintype I] (hC : C.IsFiniteType) {γ δ : I →₀ ℤ}
    {x y : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ C.rootSpace γ) (hy : y ∈ C.rootSpace δ) :
    ⁅x, y⁆ ∈ C.rootSpace (γ + δ) :=
  lie_mem_piece (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC) hx hy

/-- Every element of `𝔫₊` is a sum of elements of positive degree. -/
theorem posNilradical_le_iSup [Fintype I] (hC : C.IsFiniteType) :
    (CartanMatrix.posNilradical C.cartan).toSubmodule ≤
      ⨆ (γ : I →₀ ℤ) (_ : 0 < γ), C.rootSpace γ := by
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
    { (⨆ (γ : I →₀ ℤ) (_ : 0 < γ), C.rootSpace γ : Submodule ℂ _) with
      lie_mem' := fun {x y} hx hy => by
        change ⁅x, y⁆ ∈ ⨆ (γ : I →₀ ℤ) (_ : 0 < γ), C.rootSpace γ
        change x ∈ ⨆ (γ : I →₀ ℤ) (_ : 0 < γ), C.rootSpace γ at hx
        change y ∈ ⨆ (γ : I →₀ ℤ) (_ : 0 < γ), C.rootSpace γ at hy
        rw [iSup_subtype'] at hx hy ⊢
        induction hx using Submodule.iSup_induction' with
        | mem γ x hx =>
          induction hy using Submodule.iSup_induction' with
          | mem δ y hy =>
            exact Submodule.mem_iSup_of_mem ⟨γ.1 + δ.1, add_pos γ.2 δ.2⟩
              (C.lie_mem_rootSpace hC hx hy)
          | zero => simp
          | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
        | zero => simp
        | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb }
  refine fun x hx => (LieSubalgebra.lieSpan_le (K := S)).2 ?_ hx
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (single i 1) (Submodule.mem_iSup_of_mem
    (lt_of_le_of_ne (single_nonneg.2 zero_le_one) (single_ne_zero.2 one_ne_zero).symm)
    (C.serreE_mem_rootSpace i))

/-- Every element of `𝔫₋` is a sum of elements of negative degree. -/
theorem negNilradical_le_iSup [Fintype I] (hC : C.IsFiniteType) :
    (CartanMatrix.negNilradical C.cartan).toSubmodule ≤
      ⨆ (γ : I →₀ ℤ) (_ : γ < 0), C.rootSpace γ := by
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
    { (⨆ (γ : I →₀ ℤ) (_ : γ < 0), C.rootSpace γ : Submodule ℂ _) with
      lie_mem' := fun {x y} hx hy => by
        change ⁅x, y⁆ ∈ ⨆ (γ : I →₀ ℤ) (_ : γ < 0), C.rootSpace γ
        change x ∈ ⨆ (γ : I →₀ ℤ) (_ : γ < 0), C.rootSpace γ at hx
        change y ∈ ⨆ (γ : I →₀ ℤ) (_ : γ < 0), C.rootSpace γ at hy
        rw [iSup_subtype'] at hx hy ⊢
        induction hx using Submodule.iSup_induction' with
        | mem γ x hx =>
          induction hy using Submodule.iSup_induction' with
          | mem δ y hy =>
            exact Submodule.mem_iSup_of_mem ⟨γ.1 + δ.1, Left.add_neg γ.2 δ.2⟩
              (C.lie_mem_rootSpace hC hx hy)
          | zero => simp
          | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
        | zero => simp
        | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb }
  refine fun x hx => (LieSubalgebra.lieSpan_le (K := S)).2 ?_ hx
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (-single i 1) (Submodule.mem_iSup_of_mem
    (neg_lt_zero.2 (lt_of_le_of_ne (single_nonneg.2 zero_le_one)
      (single_ne_zero.2 one_ne_zero).symm))
    (C.serreF_mem_rootSpace i))

/-- A word in elements of a Lie subalgebra lies in it. -/
theorem wordBracket_mem {S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    {g : I → Matrix.ToLieAlgebra ℂ C.cartan} (hg : ∀ i, g i ∈ S) :
    ∀ l : List I, wordBracket g l ∈ S
  | [] => zero_mem S
  | [i] => hg i
  | i :: j :: l => S.lie_mem (hg i) (wordBracket_mem hg (j :: l))

/-- A root space of positive degree lies in `𝔫₊`. -/
theorem rootSpace_le_posNilradical {γ : I →₀ ℤ} (hγ : 0 < γ) :
    C.rootSpace γ ≤ (CartanMatrix.posNilradical C.cartan).toSubmodule := by
  refine Submodule.span_le.2 ?_
  rintro x (⟨l, -, rfl⟩ | ⟨l, hl, -⟩ | ⟨h0, -⟩)
  · exact wordBracket_mem C (S := CartanMatrix.posNilradical C.cartan)
      (g := CartanMatrix.serreE C.cartan) (fun i => LieSubalgebra.subset_lieSpan ⟨i, rfl⟩) l
  · exact absurd (hl ▸ neg_nonpos.2 (content_nonneg l)) (not_le_of_gt hγ)
  · exact absurd h0 hγ.ne'

/-- A root space of negative degree lies in `𝔫₋`. -/
theorem rootSpace_le_negNilradical {γ : I →₀ ℤ} (hγ : γ < 0) :
    C.rootSpace γ ≤ (CartanMatrix.negNilradical C.cartan).toSubmodule := by
  refine Submodule.span_le.2 ?_
  rintro x (⟨l, hl, -⟩ | ⟨l, -, rfl⟩ | ⟨h0, -⟩)
  · exact absurd (hl ▸ content_nonneg l) (not_le_of_gt hγ)
  · exact wordBracket_mem C (S := CartanMatrix.negNilradical C.cartan)
      (g := CartanMatrix.serreF C.cartan) (fun i => LieSubalgebra.subset_lieSpan ⟨i, rfl⟩) l
  · exact absurd h0 hγ.ne

/-- The root space of degree zero is the span of the `H i`. -/
theorem cartanSpan_eq : CartanMatrix.cartanSpan C.cartan = C.rootSpace 0 :=
  le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 C.serreH_mem_rootSpace))
    (piece_zero_le (D := C.toOther) (k := ℂ))

/-- Two elements of degree zero commute. -/
theorem lie_eq_zero_of_mem_zero {x y : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ C.rootSpace 0)
    (hy : y ∈ C.rootSpace 0) : ⁅x, y⁆ = 0 := by
  rw [← C.cartanSpan_eq] at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    rw [C.lie_serreH_of_mem hy, map_zero, Int.cast_zero, zero_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [add_lie, ha, hb, add_zero]
  | smul r a _ ha => rw [smul_lie, ha, smul_zero]

/-- `𝔫₊` is the sum of the root spaces of positive degree. -/
theorem posNilradical_eq_iSup [Fintype I] (hC : C.IsFiniteType) :
    (CartanMatrix.posNilradical C.cartan).toSubmodule =
      ⨆ (γ : I →₀ ℤ) (_ : 0 < γ), C.rootSpace γ :=
  le_antisymm (C.posNilradical_le_iSup hC)
    (iSup₂_le fun _ hγ => C.rootSpace_le_posNilradical hγ)

/-- `𝔫₋` is the sum of the root spaces of negative degree. -/
theorem negNilradical_eq_iSup [Fintype I] (hC : C.IsFiniteType) :
    (CartanMatrix.negNilradical C.cartan).toSubmodule =
      ⨆ (γ : I →₀ ℤ) (_ : γ < 0), C.rootSpace γ :=
  le_antisymm (C.negNilradical_le_iSup hC)
    (iSup₂_le fun _ hγ => C.rootSpace_le_negNilradical hγ)

/-- A root space lies in one of the three parts. -/
theorem rootSpace_trichotomy (γ : I →₀ ℤ) :
    C.rootSpace γ ≤ (CartanMatrix.posNilradical C.cartan).toSubmodule ∨
      C.rootSpace γ ≤ CartanMatrix.cartanSpan C.cartan ∨
        C.rootSpace γ ≤ (CartanMatrix.negNilradical C.cartan).toSubmodule := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact Or.inr (Or.inl C.cartanSpan_eq.ge)
  by_cases hne : C.rootSpace γ = ⊥
  · exact Or.inl (hne ▸ bot_le)
  rcases C.nonneg_or_nonpos_of_rootSpace_ne_bot hne with h | h
  · exact Or.inl (C.rootSpace_le_posNilradical (lt_of_le_of_ne h h0.symm))
  · exact Or.inr (Or.inr (C.rootSpace_le_negNilradical (lt_of_le_of_ne h h0)))

end QuantumGroup.CartanDatum

end
