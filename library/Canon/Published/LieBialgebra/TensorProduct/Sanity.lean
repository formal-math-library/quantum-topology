/-
Tests of the tensor product of Drinfeld–Yetter modules.
-/
import Canon.Published.LieBialgebra.DrinfeldYetter.Sanity
import Canon.Published.LieBialgebra.TensorProduct

/-!
# Tests of the tensor product of Drinfeld–Yetter modules

* The dual Lie algebra acts on a tensor product by the Leibniz rule, as the Lie algebra does, so the
  tensor product is that of modules of the Drinfeld double.
* The tensor product of morphisms is a morphism, and so are the associativity and the flip.
* With a trivial factor the structure is that of the other factor.
* The lines on which `x` acts by `c` and by `d` have the line for `c + d` as tensor product.
-/

noncomputable section

open TensorProduct

namespace Published.LieBialgebra.TensorSanity

open DrinfeldYetterModule Sanity

variable {R L U V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {B : LieBialgebra R L}
  [LieRingModule L U] [LieModule R L U] [LieRingModule L V] [LieModule R L V] [LieRingModule L W]
  [LieModule R L W]

omit [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W] in
/-- Property. The coaction of a tensor product obeys the Leibniz rule: its contraction with a linear
form `φ` on the Lie algebra is the sum of the contractions of the coactions of the factors. -/
theorem lid_rTensor_tensorCoaction (ρ : V →ₗ[R] L ⊗[R] V) (σ : W →ₗ[R] L ⊗[R] W)
    (φ : Module.Dual R L) (v : V) (w : W) :
    TensorProduct.lid R (V ⊗[R] W) (φ.rTensor (V ⊗[R] W) (tensorCoaction ρ σ (v ⊗ₜ w))) =
      TensorProduct.lid R V (φ.rTensor V (ρ v)) ⊗ₜ w +
        v ⊗ₜ TensorProduct.lid R W (φ.rTensor W (σ w)) := by
  have h₁ (s : L ⊗[R] V) : TensorProduct.lid R (V ⊗[R] W)
      (φ.rTensor (V ⊗[R] W) (TensorProduct.assoc R L V W (s ⊗ₜ w))) =
        TensorProduct.lid R V (φ.rTensor V s) ⊗ₜ w := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul a v => simp [smul_tmul']
  have h₂ (t : L ⊗[R] W) : TensorProduct.lid R (V ⊗[R] W)
      (φ.rTensor (V ⊗[R] W) (TensorProduct.leftComm R V L W (v ⊗ₜ t))) =
        v ⊗ₜ TensorProduct.lid R W (φ.rTensor W t) := by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul a w => simp
  rw [tensorCoaction_tmul, map_add, map_add, h₁, h₂]

/-- Property. A linear form `φ` on the Lie algebra acts on a tensor product by the Leibniz rule, as
the elements of the Lie algebra do: `φ · (v ⊗ w) = (φ · v) ⊗ w + v ⊗ (φ · w)`. -/
theorem dualAct_tensor (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W)
    (φ : Module.Dual R L) (v : V) (w : W) :
    dualAct (M.tensor N) φ (v ⊗ₜ w) = dualAct M φ v ⊗ₜ w + v ⊗ₜ dualAct N φ w :=
  lid_rTensor_tensorCoaction M.coaction N.coaction φ v w

/-- The coaction of a tensor product on `v ⊗ w`. -/
theorem tensor_coaction_tmul (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) (v : V)
    (w : W) : (M.tensor N).coaction (v ⊗ₜ w) = TensorProduct.assoc R L V W (M.coaction v ⊗ₜ w) +
      TensorProduct.leftComm R V L W (v ⊗ₜ N.coaction w) :=
  rfl

/-- Property. The flip `v ⊗ w ↦ w ⊗ v` is a morphism. -/
theorem isHom_comm (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) :
    IsHom LieHom.id (M.tensor N) (N.tensor M) (TensorProduct.comm R V W).toLinearMap := by
  refine (isHom_id_iff _ _ _).2 ⟨fun x t => ?_, fun t => ?_⟩
  · induction t with
    | zero => simp
    | add a b ha hb => simp only [lie_add, map_add, ha, hb]
    | tmul v w => simp [TensorProduct.LieModule.lie_tmul_right, add_comm]
  · induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul v w =>
      have h₁ (s : L ⊗[R] V) : (TensorProduct.comm R V W).toLinearMap.lTensor L
          (TensorProduct.assoc R L V W (s ⊗ₜ w)) = TensorProduct.leftComm R W L V (w ⊗ₜ s) := by
        induction s with
        | zero => simp
        | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
        | tmul a v => simp
      have h₂ (s : L ⊗[R] W) : (TensorProduct.comm R V W).toLinearMap.lTensor L
          (TensorProduct.leftComm R V L W (v ⊗ₜ s)) = TensorProduct.assoc R L W V (s ⊗ₜ v) := by
        induction s with
        | zero => simp
        | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
        | tmul a v => simp
      rw [tensor_coaction_tmul, map_add, h₁, h₂, LinearEquiv.coe_coe, comm_tmul,
        tensor_coaction_tmul, add_comm]

/-- Property. The associativity `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)` is a morphism. -/
theorem isHom_assoc (K : DrinfeldYetterModule B U) (M : DrinfeldYetterModule B V)
    (N : DrinfeldYetterModule B W) :
    IsHom LieHom.id ((K.tensor M).tensor N) (K.tensor (M.tensor N))
      (TensorProduct.assoc R U V W).toLinearMap := by
  refine (isHom_id_iff _ _ _).2 ⟨fun x t => ?_, fun t => ?_⟩
  · induction t with
    | zero => simp
    | add a b ha hb => simp only [lie_add, map_add, ha, hb]
    | tmul t w =>
      induction t with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, lie_add, map_add, ha, hb]
      | tmul u v =>
        simp only [TensorProduct.LieModule.lie_tmul_right, add_tmul, tmul_add, map_add,
          LinearEquiv.coe_coe, assoc_tmul, add_assoc]
  · induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul t w =>
      induction t with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
      | tmul u v =>
        let f := (TensorProduct.assoc R U V W).toLinearMap.lTensor L
        have h₁ (s : L ⊗[R] U) : f (TensorProduct.assoc R L (U ⊗[R] V) W
            (TensorProduct.assoc R L U V (s ⊗ₜ v) ⊗ₜ w)) =
              TensorProduct.assoc R L U (V ⊗[R] W) (s ⊗ₜ (v ⊗ₜ w)) := by
          induction s with
          | zero => simp
          | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
          | tmul a u => simp [f]
        have h₂ (s : L ⊗[R] V) : f (TensorProduct.assoc R L (U ⊗[R] V) W
            (TensorProduct.leftComm R U L V (u ⊗ₜ s) ⊗ₜ w)) =
              TensorProduct.leftComm R U L (V ⊗[R] W)
                (u ⊗ₜ TensorProduct.assoc R L V W (s ⊗ₜ w)) := by
          induction s with
          | zero => simp
          | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
          | tmul a u => simp [f]
        have h₃ (s : L ⊗[R] W) : f (TensorProduct.leftComm R (U ⊗[R] V) L W ((u ⊗ₜ v) ⊗ₜ s)) =
              TensorProduct.leftComm R U L (V ⊗[R] W)
                (u ⊗ₜ TensorProduct.leftComm R V L W (v ⊗ₜ s)) := by
          induction s with
          | zero => simp
          | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
          | tmul a u => simp [f]
        change f _ = _
        rw [tensor_coaction_tmul, tensor_coaction_tmul, add_tmul, map_add, map_add, map_add, h₁, h₂,
          h₃, LinearEquiv.coe_coe, assoc_tmul, tensor_coaction_tmul, tensor_coaction_tmul, tmul_add,
          map_add, add_assoc]

/-- Property. The tensor product of two morphisms is a morphism. -/
theorem isHom_map {V' W' : Type*} [AddCommGroup V'] [Module R V'] [LieRingModule L V']
    [LieModule R L V'] [AddCommGroup W'] [Module R W'] [LieRingModule L W'] [LieModule R L W']
    {M : DrinfeldYetterModule B V} {M' : DrinfeldYetterModule B V'} {N : DrinfeldYetterModule B W}
    {N' : DrinfeldYetterModule B W'} {f : V →ₗ[R] V'} {g : W →ₗ[R] W'}
    (hf : IsHom LieHom.id M M' f) (hg : IsHom LieHom.id N N' g) :
    IsHom LieHom.id (M.tensor N) (M'.tensor N') (TensorProduct.map f g) := by
  rw [isHom_id_iff] at hf hg
  refine (isHom_id_iff _ _ _).2 ⟨fun x t => ?_, fun t => ?_⟩
  · induction t with
    | zero => simp
    | add a b ha hb => simp only [lie_add, map_add, ha, hb]
    | tmul v w => simp [TensorProduct.LieModule.lie_tmul_right, hf.1, hg.1]
  · induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul v w =>
      have h₁ (s : L ⊗[R] V) : (TensorProduct.map f g).lTensor L
          (TensorProduct.assoc R L V W (s ⊗ₜ w)) =
            TensorProduct.assoc R L V' W' (f.lTensor L s ⊗ₜ g w) := by
        induction s with
        | zero => simp
        | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
        | tmul a v => simp
      have h₂ (s : L ⊗[R] W) : (TensorProduct.map f g).lTensor L
          (TensorProduct.leftComm R V L W (v ⊗ₜ s)) =
            TensorProduct.leftComm R V' L W' (f v ⊗ₜ g.lTensor L s) := by
        induction s with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
        | tmul a v => simp
      rw [tensor_coaction_tmul, map_add, h₁, h₂, map_tmul, tensor_coaction_tmul, hf.2, hg.2]

/-- Example. For a module `V` with zero action and zero coaction, a plain vector space, the structure
on `V ⊗ W` is that of the second factor: the action is `x · (v ⊗ w) = v ⊗ (x · w)` and the coaction
sends `v ⊗ w` to `∑ w₁ ⊗ (v ⊗ w₀)`. -/
theorem tensor_trivial_left [LieModule.IsTrivial L V] (N : DrinfeldYetterModule B W) (x : L) (v : V)
    (w : W) : ⁅x, v ⊗ₜ[R] w⁆ = v ⊗ₜ[R] ⁅x, w⁆ ∧
      ((DrinfeldYetterModule.trivial B V).tensor N).coaction (v ⊗ₜ w) =
        TensorProduct.leftComm R V L W (v ⊗ₜ N.coaction w) := by
  have h : (DrinfeldYetterModule.trivial B V).coaction v = 0 := rfl
  rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero, zero_tmul, zero_add,
    tensor_coaction_tmul, h, zero_tmul, map_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- Example. For a plain vector space `W` the structure on `V ⊗ W` is that of the first factor. -/
theorem tensor_trivial_right [LieModule.IsTrivial L W] (M : DrinfeldYetterModule B V) (x : L) (v : V)
    (w : W) : ⁅x, v ⊗ₜ[R] w⁆ = ⁅x, v⁆ ⊗ₜ[R] w ∧
      (M.tensor (DrinfeldYetterModule.trivial B W)).coaction (v ⊗ₜ w) =
        TensorProduct.assoc R L V W (M.coaction v ⊗ₜ w) := by
  have h : (DrinfeldYetterModule.trivial B W).coaction w = 0 := rfl
  have h' : ⁅x, w⁆ = 0 := trivial_lie_zero L W x w
  rw [TensorProduct.LieModule.lie_tmul_right, h', tmul_zero, add_zero, tensor_coaction_tmul, h,
    tmul_zero, map_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- The multiplication of numbers, as a map from the tensor product of two lines to a line. -/
def lineMul (c d : ℚ) : Line c ⊗[ℚ] Line d →ₗ[ℚ] Line (c + d) :=
  TensorProduct.lift (LinearMap.mul ℚ ℚ : Line c →ₗ[ℚ] Line d →ₗ[ℚ] Line (c + d))

/-- Value. Over the affine Lie algebra the line on which `x` acts by `c`, tensored with the line on
which it acts by `d`, is the line on which it acts by `c + d`: the multiplication of numbers is a
morphism, and it is bijective. -/
theorem isHom_lineMul (c d : ℚ) :
    IsHom LieHom.id ((Line.dy c).tensor (Line.dy d)) (Line.dy (c + d)) (lineMul c d) ∧
      Function.Bijective (lineMul c d) := by
  refine ⟨(isHom_id_iff _ _ _).2 ⟨fun a t => ?_, fun t => ?_⟩, ?_⟩
  · induction t with
    | zero => simp
    | add s t hs ht => simp only [lie_add, map_add, hs, ht]
    | tmul v w =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add]
      have h (p q : ℚ) : a.fst * c * p * q + p * (a.fst * d * q) = a.fst * (c + d) * (p * q) := by
        ring
      exact h v w
  · induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
      have h₁ : (Line.dy c).coaction v = (c • AffineDerivationExample.AffineLie.x) ⊗ₜ v := rfl
      have h₂ : (Line.dy d).coaction w = (d • AffineDerivationExample.AffineLie.x) ⊗ₜ w := rfl
      rw [tensor_coaction_tmul, h₁, h₂, map_add, assoc_tmul, leftComm_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, ← add_tmul, ← add_smul]
      rfl
  · have h : (TensorProduct.lift (LinearMap.mul ℚ ℚ)) = (TensorProduct.lid ℚ ℚ).toLinearMap :=
      TensorProduct.ext' fun v w => by simp
    have h' : Function.Bijective (TensorProduct.lift (LinearMap.mul ℚ ℚ)) :=
      h ▸ (TensorProduct.lid ℚ ℚ).bijective
    exact h'

end Published.LieBialgebra.TensorSanity

end
