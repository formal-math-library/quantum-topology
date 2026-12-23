import Canon.Other.Proofs.Lemmas.Category.Frobenius.Pairing
import Canon.Other.Proofs.TQFT.Morse.ElementaryOperator
import Mathlib.GroupTheory.Perm.Sign

/-!
# Elementary operators are unique

For a commutative Frobenius algebra the operator of a slab does not depend on the labellings used
to compute it: a change of labellings permutes the cylinders and, on the remaining component, the
two legs of a pair of pants, and multiplication and comultiplication do not see this.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped TensorProduct MonObj ComonObj Manifold ContDiff

namespace Canon.TQFT

universe u v

variable {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V] {r p q : ℕ}

/-- The permutation of `r + p` numbers given by one of the first `r` and one of the last `p`. -/
def blockPerm (γ : Equiv.Perm (Fin r)) (α : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (r + p)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr γ α)

theorem reindex_mulEquiv (γ : Equiv.Perm (Fin r)) (α : Equiv.Perm (Fin p))
    (z : (⨂[k]^r V) ⊗[k] (⨂[k]^p V)) :
    PiTensorProduct.reindex k (fun _ => V) (blockPerm γ α) (TensorPower.mulEquiv z) =
      TensorPower.mulEquiv (TensorProduct.map
        (PiTensorProduct.reindex k (fun _ => V) γ).toLinearMap
        (PiTensorProduct.reindex k (fun _ => V) α).toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x y =>
    induction x using PiTensorProduct.induction_on with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | smul_tprod c f =>
      induction y using PiTensorProduct.induction_on with
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | smul_tprod d g =>
        simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
          TensorProduct.map_tmul, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
          TensorPower.mulEquiv, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply]
        congr 3
        funext i
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i <;>
          simp [blockPerm, Equiv.permCongr, Equiv.equivCongr]

/-- `id ⊗ op` read on the tensor powers of `r + p` and `r + q` factors. -/
def padded (r : ℕ) (op : ⨂[k]^p V →ₗ[k] ⨂[k]^q V) : ⨂[k]^(r + p) V →ₗ[k] ⨂[k]^(r + q) V :=
  TensorPower.mulEquiv.toLinearMap ∘ₗ LinearMap.lTensor (⨂[k]^r V) op ∘ₗ
    TensorPower.mulEquiv.symm.toLinearMap

theorem padded_reindex {op : ⨂[k]^p V →ₗ[k] ⨂[k]^q V} (γ : Equiv.Perm (Fin r))
    {α : Equiv.Perm (Fin p)} {β : Equiv.Perm (Fin q)}
    (hop : ∀ y, op (PiTensorProduct.reindex k (fun _ => V) α y) =
      PiTensorProduct.reindex k (fun _ => V) β (op y)) (x : ⨂[k]^(r + p) V) :
    padded r op (PiTensorProduct.reindex k (fun _ => V) (blockPerm γ α) x) =
      PiTensorProduct.reindex k (fun _ => V) (blockPerm γ β) (padded r op x) := by
  obtain ⟨z, rfl⟩ := TensorPower.mulEquiv.surjective x
  simp only [padded, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    reindex_mulEquiv]
  congr 1
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [hop]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- A map of `r + p` numbers which keeps the first `r` among themselves is a block
permutation. -/
theorem exists_blockPerm (π : Equiv.Perm (Fin (r + p))) (h : ∀ x : Fin (r + p), (x : ℕ) < r →
    (π x : ℕ) < r) :
    ∃ γ α, π = blockPerm γ α ∧
      ∀ x : Fin r, (γ x : ℕ) = (π (Fin.castAdd p x) : ℕ) := by
  obtain ⟨⟨γ, α⟩, hγ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := finSumFinEquiv.symm.permCongr π) (by
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨π (Fin.castAdd p x), h _ x.2⟩, ?_⟩
      rw [Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
        Equiv.eq_symm_apply, finSumFinEquiv_apply_left]
      rfl)
  have hπ : π = blockPerm γ α := by
    refine Equiv.ext fun x => ?_
    have := congrArg (fun e : Equiv.Perm _ => finSumFinEquiv (e (finSumFinEquiv.symm x))) hγ
    simpa [blockPerm, Equiv.permCongr_apply] using this.symm
  refine ⟨γ, α, hπ, fun x => ?_⟩
  rw [hπ]
  simp [blockPerm, Equiv.permCongr_apply]

section Pieces

variable (C : CommFrobeniusAlgebra k)

theorem mulPower_reindex (α : Equiv.Perm (Fin 2)) (β : Equiv.Perm (Fin 1))
    (y : ⨂[k]^2 C.obj.X) :
    mulPower C (PiTensorProduct.reindex k (fun _ => C.obj.X) α y) =
      PiTensorProduct.reindex k (fun _ => C.obj.X) β (mulPower C y) := by
  obtain rfl : β = Equiv.refl _ := Subsingleton.elim _ _
  rw [PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
  obtain ⟨z, rfl⟩ := (tensorPowerTwo (k := k) C.obj.X).surjective y
  rcases (show α = Equiv.refl _ ∨ α = Equiv.swap 0 1 by revert α; decide) with rfl | rfl
  · rw [PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
  · have hswap : PiTensorProduct.reindex k (fun _ => C.obj.X) (Equiv.swap (0 : Fin 2) 1)
        (tensorPowerTwo C.obj.X z) =
          tensorPowerTwo C.obj.X (TensorProduct.comm k C.obj.X C.obj.X z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul a b =>
        simp only [TensorProduct.comm_tmul, tensorPowerTwo, LinearEquiv.trans_apply,
          TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_symm_apply,
          TensorPower.mulEquiv, PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]
        congr 1
        funext i
        fin_cases i <;> rfl
    rw [hswap]
    simp only [mulPower, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    refine congrArg _ ?_
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsCommMonObj.mul_comm C.obj.X)) z

theorem comulPower_reindex (α : Equiv.Perm (Fin 1)) (β : Equiv.Perm (Fin 2))
    (y : ⨂[k]^1 C.obj.X) :
    comulPower C (PiTensorProduct.reindex k (fun _ => C.obj.X) α y) =
      PiTensorProduct.reindex k (fun _ => C.obj.X) β (comulPower C y) := by
  obtain rfl : α = Equiv.refl _ := Subsingleton.elim _ _
  rw [PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
  rcases (show β = Equiv.refl _ ∨ β = Equiv.swap 0 1 by revert β; decide) with rfl | rfl
  · rw [PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
  · have := FrobeniusAlgebra.isCommComonObj (A := C.obj)
    have hswap : ∀ z, PiTensorProduct.reindex k (fun _ => C.obj.X) (Equiv.swap (0 : Fin 2) 1)
        (tensorPowerTwo C.obj.X z) =
          tensorPowerTwo C.obj.X (TensorProduct.comm k C.obj.X C.obj.X z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul a b =>
        simp only [TensorProduct.comm_tmul, tensorPowerTwo, LinearEquiv.trans_apply,
          TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_symm_apply,
          TensorPower.mulEquiv, PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]
        congr 1
        funext i
        fin_cases i <;> rfl
    simp only [comulPower, LinearMap.comp_apply, LinearEquiv.coe_coe, hswap]
    refine congrArg _ ?_
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsCommComonObj.comul_comm C.obj.X))
      _).symm

variable {M N S : Type v} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S]
  [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]
  {i : M → S} {j : N → S} {hi : Continuous i} {hj : Continuous j}
  {U U' : labelledTensor k C.obj.X M →ₗ[k] labelledTensor k C.obj.X N}

/-- A permutation of the components of the slab, compatible with the labellings at one end,
sends no cylinder to the remaining component, unless that component is a cylinder. -/
theorem lt_of_min_eq {n m : ℕ} (π : Equiv.Perm (Fin (r + p))) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ (x : Fin (r + p)) (z : Fin n), (z : ℕ) = min (x : ℕ) r →
      (τ z : ℕ) = min (π x : ℕ) r)
    (hn : ∀ x : Fin (r + p), min (x : ℕ) r < n) (z : Fin n) (hzm : (z : ℕ) = m) (hm : m < r)
    (hz : (τ z : ℕ) = r) : p = 1 := by
  have hx : r ≤ (π ⟨m, by omega⟩ : ℕ) := by
    have := hτ ⟨m, by omega⟩ z (by simp only [hzm]; omega)
    omega
  have hp1 : 1 ≤ p := by
    have := (π ⟨m, by omega⟩).2
    omega
  by_contra hp
  have key : ∀ y : Fin (r + p), r ≤ (y : ℕ) → (π.symm y : ℕ) = m := fun y hy => by
    have := hτ (π.symm y) ⟨_, hn _⟩ rfl
    rw [Equiv.apply_symm_apply, min_eq_right hy] at this
    have h' := congrArg Fin.val (τ.injective (Fin.ext (this.trans hz.symm)))
    simp only [hzm] at h'
    omega
  have h0 := key ⟨r, by omega⟩ le_rfl
  have h1 := key ⟨r + 1, by omega⟩ (Nat.le_succ r)
  have h2 := π.symm.injective (Fin.ext (h0.trans h1.symm))
  simp [Fin.ext_iff] at h2

theorem ActsByPiece.unique {op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X}
    (hop : ∀ (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) y,
      op (PiTensorProduct.reindex k (fun _ => C.obj.X) α y) =
        PiTensorProduct.reindex k (fun _ => C.obj.X) β (op y))
    (hpq : ¬ (p = 1 ∧ q = 1)) (h : ActsByPiece C hi hj r p q op U)
    (h' : ActsByPiece C hi hj r p q op U') : U = U' := by
  obtain ⟨hS, hM, hN, φ, ψ, σ, hφ, hψ, hU⟩ := h
  obtain ⟨-, _, _, φ', ψ', σ', hφ', hψ', hU'⟩ := h'
  set π : Equiv.Perm (Fin (r + p)) := (finCongr hM).permCongr (φ.change φ') with hπ
  set ρ : Equiv.Perm (Fin (r + q)) := (finCongr hN).permCongr (ψ.change ψ') with hρ
  set τ : Equiv.Perm (Fin (componentCount S)) := σ.change σ' with hτdef
  have hτπ : ∀ (x : Fin (r + p)) (z : Fin (componentCount S)), (z : ℕ) = min (x : ℕ) r →
      (τ z : ℕ) = min (π x : ℕ) r := fun x z hz => by
    have h1 : z = σ.symm (hi.connectedComponentsMap (φ ((finCongr hM).symm x))) :=
      Fin.ext (by rw [hφ]; simpa using hz)
    rw [h1, hτdef]
    simp only [Labelling.change, Equiv.trans_apply, Equiv.apply_symm_apply, hπ,
      Equiv.permCongr_apply]
    have h2 := hφ' (φ'.symm (φ ((finCongr hM).symm x)))
    rw [Equiv.apply_symm_apply] at h2
    simpa using h2
  have hτρ : ∀ (x : Fin (r + q)) (z : Fin (componentCount S)), (z : ℕ) = min (x : ℕ) r →
      (τ z : ℕ) = min (ρ x : ℕ) r := fun x z hz => by
    have h1 : z = σ.symm (hj.connectedComponentsMap (ψ ((finCongr hN).symm x))) :=
      Fin.ext (by rw [hψ]; simpa using hz)
    rw [h1, hτdef]
    simp only [Labelling.change, Equiv.trans_apply, Equiv.apply_symm_apply, hρ,
      Equiv.permCongr_apply]
    have h2 := hψ' (ψ'.symm (ψ ((finCongr hN).symm x)))
    rw [Equiv.apply_symm_apply] at h2
    simpa using h2
  have hnM : ∀ x : Fin (r + p), min (x : ℕ) r < componentCount S := fun x => by
    have h := (σ.symm (hi.connectedComponentsMap (φ ((finCongr hM).symm x)))).isLt
    rw [hφ] at h
    simpa using h
  have hnN : ∀ x : Fin (r + q), min (x : ℕ) r < componentCount S := fun x => by
    have h := (σ.symm (hj.connectedComponentsMap (ψ ((finCongr hN).symm x)))).isLt
    rw [hψ] at h
    simpa using h
  have hτr : ∀ z : Fin (componentCount S), (z : ℕ) < r → (τ z : ℕ) < r := by
    intro z hz
    have hle : (τ z : ℕ) ≤ r := by
      have := hτπ ⟨z, by omega⟩ z (by simp; omega)
      omega
    rcases hle.lt_or_eq with h | h
    · exact h
    · exact absurd ⟨lt_of_min_eq π τ hτπ hnM z rfl hz h, lt_of_min_eq ρ τ hτρ hnN z rfl hz h⟩ hpq
  have hπr : ∀ x : Fin (r + p), (x : ℕ) < r → (π x : ℕ) < r := fun x hx => by
    have h1 := hτπ x ⟨x, by have := hnM x; omega⟩ (by simp; omega)
    have h2 := hτr ⟨x, by have := hnM x; omega⟩ (by simpa using hx)
    omega
  have hρr : ∀ x : Fin (r + q), (x : ℕ) < r → (ρ x : ℕ) < r := fun x hx => by
    have h1 := hτρ x ⟨x, by have := hnN x; omega⟩ (by simp; omega)
    have h2 := hτr ⟨x, by have := hnN x; omega⟩ (by simpa using hx)
    omega
  obtain ⟨γ, α, hα, hγ⟩ := exists_blockPerm π hπr
  obtain ⟨γ', β, hβ, hγ'⟩ := exists_blockPerm ρ hρr
  obtain rfl : γ' = γ := Equiv.ext fun x => Fin.ext <| by
    have hx : min (x : ℕ) r = x := min_eq_left x.2.le
    have hlt : (x : ℕ) < componentCount S := hx ▸ hnM (Fin.castAdd p x)
    have h1 := hτπ (Fin.castAdd p x) ⟨x, hlt⟩ (by simp)
    have h2 := hτρ (Fin.castAdd q x) ⟨x, hlt⟩ (by simp)
    have h3 := hπr (Fin.castAdd p x) x.2
    have h4 := hρr (Fin.castAdd q x) x.2
    rw [hγ, hγ']
    omega
  refine LinearMap.ext fun a => labelledTensor.ext_of_apply ψ' ?_
  rw [labelledTensor.apply_eq_reindex (U a) ψ ψ', hU, hU' a,
    labelledTensor.apply_eq_reindex a φ φ']
  have key := padded_reindex γ' (hop α β) (TensorPower.cast k C.obj.X hM (a.1 φ))
  rw [← hα, ← hβ] at key
  simp only [padded, LinearMap.comp_apply, LinearEquiv.coe_coe] at key
  have eM : ∀ w : ⨂[k]^(componentCount M) C.obj.X,
      TensorPower.cast k C.obj.X hM (PiTensorProduct.reindex k (fun _ => C.obj.X) (φ.change φ') w) =
        PiTensorProduct.reindex k (fun _ => C.obj.X) π (TensorPower.cast k C.obj.X hM w) :=
    fun w => by
      simp only [TensorPower.cast]
      refine (PiTensorProduct.reindex_reindex _ _ w).trans
        (Eq.trans ?_ (PiTensorProduct.reindex_reindex _ _ w).symm)
      refine congrArg (fun e => PiTensorProduct.reindex k (fun _ => C.obj.X) e w) ?_
      exact Equiv.ext fun i => by simp [hπ, Equiv.permCongr_apply]
  have eN : ∀ w : ⨂[k]^(r + q) C.obj.X,
      PiTensorProduct.reindex k (fun _ => C.obj.X) (ψ.change ψ')
          (TensorPower.cast k C.obj.X hN.symm w) =
        TensorPower.cast k C.obj.X hN.symm (PiTensorProduct.reindex k (fun _ => C.obj.X) ρ w) :=
    fun w => by
      simp only [TensorPower.cast]
      refine (PiTensorProduct.reindex_reindex _ _ w).trans
        (Eq.trans ?_ (PiTensorProduct.reindex_reindex _ _ w).symm)
      refine congrArg (fun e => PiTensorProduct.reindex k (fun _ => C.obj.X) e w) ?_
      exact Equiv.ext fun i => Fin.ext (by simp [hρ, Equiv.permCongr_apply])
  rw [eM, key, eN]

theorem ActsByPiece.counts {p' q' r' : ℕ} {op : ⨂[k]^p C.obj.X →ₗ[k] ⨂[k]^q C.obj.X}
    {op' : ⨂[k]^p' C.obj.X →ₗ[k] ⨂[k]^q' C.obj.X} (h : ActsByPiece C hi hj r p q op U)
    (h' : ActsByPiece C hi hj r' p' q' op' U') :
    r + p = r' + p' ∧ r + q = r' + q' ∧
      r + (if p + q = 0 then 0 else 1) = r' + (if p' + q' = 0 then 0 else 1) :=
  ⟨h.2.1.symm.trans h'.2.1, h.2.2.1.symm.trans h'.2.2.1, h.1.symm.trans h'.1⟩

theorem IsPieceOperator.unique (h : IsPieceOperator C hi hj U)
    (h' : IsPieceOperator C hi hj U') : U = U' := by
  have hs : ∀ {n : ℕ} [Subsingleton (Fin n)] (e : Equiv.Perm (Fin n)) (y : ⨂[k]^n C.obj.X),
      PiTensorProduct.reindex k (fun _ => C.obj.X) e y = y := fun e y => by
    rw [Subsingleton.elim e (Equiv.refl _), PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
  obtain ⟨r, h⟩ := h
  obtain ⟨r', h'⟩ := h'
  rcases h with h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h' <;>
    obtain ⟨c₁, c₂, c₃⟩ := ActsByPiece.counts C h h' <;> norm_num at c₁ c₂ c₃ <;>
    first
      | omega
      | (obtain rfl : r = r' := by omega
         refine ActsByPiece.unique C ?_ (by omega) h h'
         first
           | exact mulPower_reindex C
           | exact comulPower_reindex C
           | exact fun α β y => by simp only [hs, LinearMap.id_apply])

theorem IsElementaryOperator.unique {W : Type v} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) W]
    [CompactSpace W] [T2Space W] [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ W] {f : W →
        ℝ} {a b : ℝ} [Finite (ConnectedComponents (f ⁻¹' {a}))]
    [Finite (ConnectedComponents (f ⁻¹' {b}))]
    {U U' : labelledTensor k C.obj.X (f ⁻¹' {a}) →ₗ[k] labelledTensor k C.obj.X (f ⁻¹' {b})}
    (h : IsElementaryOperator C f a b U) (h' : IsElementaryOperator C f a b U') : U = U' := by
  obtain ⟨-, -, -, -, -, _, h⟩ := h
  obtain ⟨-, -, -, -, -, _, h'⟩ := h'
  exact IsPieceOperator.unique C h h'

end Pieces

end Canon.TQFT
