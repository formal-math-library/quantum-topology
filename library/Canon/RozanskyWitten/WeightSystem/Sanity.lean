import Canon.RozanskyWitten.WeightSystem
import Canon.Jacobi.Operations
import Canon.Lemmas.RozanskyWitten.Representatives
import Canon.Manifold.AtiyahClass.Sanity
import Canon.Manifold.Dolbeault.Sanity
import Canon.Manifold.HolomorphicSymplecticForm.Sanity
import Canon.Lemmas.RozanskyWitten.Existence
import Canon.Lemmas.RozanskyWitten.Ihx
import Canon.Lemmas.RozanskyWitten.TwoTorus

/-!
# Tests for the Rozansky–Witten weight system

The lists of half-edges of the theta graph, with their signs; the forms of type `(0, 1)` on `ℂ²`
representing `Θ` of `dz₁ ∧ dz₂` and one that does not; the value `-2` of the theta graph for
`dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³`, the same for both directions of its edges; the sign `(-1)^k` against
the contraction of tensors in `S³T` with `σ` itself; the weight system of the point, with the value
`1` on the empty diagram.  For a symmetric representative the form does not
depend on the orderings or the isomorphism class, changes sign under AS and satisfies IHX up to
exact forms; `Θ` does not depend on the connection and has a symmetric representative; a form
representing it on the plane does not on a torus, and for a form that is not holomorphic the lowered
curvature need not be closed.  On a compact manifold the weight system is unique
and puts a diagram with `2 k` vertices in degree `k`; on a complex torus of dimension two it kills
the diagrams with vertices and not the empty one.
-/

namespace RozanskyWitten.WeightSystemSanity

open Manifold
open scoped Manifold ContDiff DirectSum
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

/-- The plane `ℂ²`. -/
abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

/-- The constant form `dz₁ ∧ dz₂` on the plane. -/
def detForm : C2 [⋀^Fin 2]→L[ℂ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((EuclideanSpace.proj (0 : Fin 2)).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℂ C2 ℂ (0 : Fin 1) (EuclideanSpace.proj (1 : Fin 2))))

/-- The value of `dz₁ ∧ dz₂`. -/
theorem detForm_apply (u v : C2) : detForm ![u, v] = u 0 * v 1 - v 0 * u 1 := by
  simp [detForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth_apply]
  ring

/-- The form `dz₁ ∧ dz₂` is nondegenerate. -/
theorem nondegenerate_detForm (v : C2) (hv : ∀ w, detForm ![v, w] = 0) : v = 0 := by
  have h0 := hv (EuclideanSpace.single 1 1)
  have h1 := hv (EuclideanSpace.single 0 1)
  simp [detForm_apply] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The cube of the `a`-th coordinate as a tensor. -/
def cube (a : Fin 2) : CovariantTensor C2 3 :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compContinuousLinearMap
    fun _ => EuclideanSpace.proj a

/-- The form `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³`. -/
def cubes : C2 [⋀^Fin 1]→L[ℝ] CovariantTensor C2 3 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ C2 (CovariantTensor C2 3) (0 : Fin 1)
    ((Complex.conjCLE.toContinuousLinearMap.comp
        ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)).smulRight (cube 0) +
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ)).smulRight (cube 1))

/-- The edge `j` of the theta graph from slot `j` of the first vertex to slot `-j` of the
second. -/
def forwardEdge : Fin (3 * 1) × Fin 2 ≃ Fin (2 * 1) × Fin 3 where
  toFun p := if p.2 = 0 then (0, p.1) else (1, -(p.1 : Fin 3))
  invFun p := if p.1 = 0 then (p.2, 0) else (-p.2, 1)
  left_inv := by decide
  right_inv := by decide

/-- The same edges from the second vertex to the first. -/
def backwardEdge : Fin (3 * 1) × Fin 2 ≃ Fin (2 * 1) × Fin 3 where
  toFun p := if p.2 = 0 then (1, -(p.1 : Fin 3)) else (0, p.1)
  invFun p := if p.1 = 0 then (p.2, 1) else (-p.2, 0)
  left_inv := by decide
  right_inv := by decide

/-- The theta graph written with its edges leaving the first vertex. -/
def forward : Choices (k := 1) Jacobi.Diagram.theta where
  vertex := 1
  start _ := 0
  edge := forwardEdge
  pair_edge := by decide

/-- The theta graph written with its edges leaving the second vertex. -/
def backward : Choices (k := 1) Jacobi.Diagram.theta where
  vertex := 1
  start _ := 0
  edge := backwardEdge
  pair_edge := by decide

/-- The bivector of `dz₁ ∧ dz₂`. -/
theorem poissonBivector_detForm (x : C2) :
    poissonBivector (Y := C2) (fun _ => detForm) x = !![0, -1; 1, 0] := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, detForm_apply]
  fin_cases a <;> fin_cases b <;> simp

/-- The value on two vectors of the theta graph written with given choices, as a sum. -/
theorem weightForm_two (c : Choices (k := 1) Jacobi.Diagram.theta) (x u v : C2) :
    weightForm (Y := C2) (fun _ => detForm) (fun _ => cubes) (k := 1) Jacobi.Diagram.theta c x
      (![u, v] : Fin (2 * 1) → C2) =
      ((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) *
        ∑ τ : Equiv.Perm (Fin (2 * 1)), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∑ a : Fin (2 * 1) × Fin 3 → Fin 2,
            (∏ j : Fin (3 * 1), poissonBivector (Y := C2) (fun _ => detForm) x
                (a (c.edge (j, 0))) (a (c.edge (j, 1)))) *
              ∏ i : Fin (2 * 1), cubes (fun _ => (![u, v] : Fin (2 * 1) → C2) (τ i))
                (fun s => EuclideanSpace.single (a (c.vertexSlot (i, s))) (1 : ℂ)) := by
  show ((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) •
    (ContinuousMultilinearMap.alternatization (M := C2) (R := ℝ) (N := ℂ)
      (ι := Fin (2 * 1)) _) _ = _
  rw [smul_eq_mul, ContinuousMultilinearMap.alternatization_apply_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, sum_apply]
  congr 1

/-- On basis vectors the form `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³` has values `0` and `1`. -/
theorem cubes_single (b : Fin 2) (w : Fin 3 → Fin 2) :
    cubes (fun _ => EuclideanSpace.single b (1 : ℂ))
      (fun s => EuclideanSpace.single (w s) (1 : ℂ)) = if ∀ s, w s = b then 1 else 0 := by
  fin_cases b <;> simp [cubes, cube, Finset.prod_boole, eq_comm]

/-- The sum over the labellings for the vectors `e_{b 0}, e_{b 1}` is one term. -/
theorem labelling_sum (b : Fin (2 * 1) → Fin 2) (P : (Fin (2 * 1) × Fin 3 → Fin 2) → ℂ) :
    (∑ a : Fin (2 * 1) × Fin 3 → Fin 2, P a * ∏ i : Fin (2 * 1),
        cubes (fun _ => EuclideanSpace.single (b i) (1 : ℂ))
          (fun s => EuclideanSpace.single (a (i, s)) (1 : ℂ))) = P fun q => b q.1 := by
  simp only [cubes_single]
  rw [Finset.sum_eq_single (fun q : Fin (2 * 1) × Fin 3 => b q.1)]
  · simp
  · intro a _ ha
    obtain ⟨⟨i, s⟩, h⟩ := Function.ne_iff.1 ha
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun hall => h (hall s)), mul_zero]
  · simp

/-- The theta graph of the plane with `dz₁ ∧ dz₂` and `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³` is
`-2 dz̄₁ ∧ dz̄₂`, whichever way its edges are directed. -/
theorem weightForm_theta (x : C2) :
    weightForm (Y := C2) (fun _ => detForm) (fun _ => cubes) (k := 1) Jacobi.Diagram.theta
        forward x (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin (2 * 1) → C2) =
          -2 ∧
    weightForm (Y := C2) (fun _ => detForm) (fun _ => cubes) (k := 1) Jacobi.Diagram.theta
        backward x (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin (2 * 1) → C2) =
          -2 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (2 * 1)))) = {1, Equiv.swap 0 1} := by decide
  have hv : ∀ (τ : Equiv.Perm (Fin (2 * 1))) (i : Fin (2 * 1)),
      (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin (2 * 1) → C2) (τ i) =
        EuclideanSpace.single ((![0, 1] : Fin (2 * 1) → Fin 2) (τ i)) 1 := fun τ i =>
    (by intro k; fin_cases k <;> rfl : ∀ k : Fin (2 * 1),
      (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin (2 * 1) → C2) k =
        EuclideanSpace.single ((![0, 1] : Fin (2 * 1) → Fin 2) k) 1) (τ i)
  have hs : ∀ (c : Choices (k := 1) Jacobi.Diagram.theta), c.vertex = 1 → (∀ v, c.start v = 0) →
      ∀ q, c.vertexSlot q = q := fun c hc hc' q => by
    simp [Choices.vertexSlot, hc, hc']
  have h1 : Equiv.Perm.sign forward.shuffle = 1 := by decide
  have h2 : Equiv.Perm.sign backward.shuffle = -1 := by decide
  constructor <;>
  · rw [weightForm_two, hu, Finset.sum_pair (by decide)]
    simp only [hv, hs forward rfl (fun _ => rfl), hs backward rfl (fun _ => rfl), h1, h2,
      poissonBivector_detForm]
    rw [labelling_sum (fun i => (![0, 1] : Fin (2 * 1) → Fin 2) ((1 : Equiv.Perm (Fin (2 * 1))) i)),
      labelling_sum (fun i => (![0, 1] : Fin (2 * 1) → Fin 2) (Equiv.swap (0 : Fin (2 * 1)) 1 i))]
    simp [forward, backward, forwardEdge, backwardEdge]
    try norm_num

open AtiyahClassSanity (atiyahForm_self isConnectionOneZero_self_iff tensorDolbeault_self
  isSmoothTensorForm_self_iff)

/-- The bilinear map `(v, w) ↦ v_a w_b e_c` of the plane. -/
def symbol (a b c : Fin 2) : C2 →L[ℂ] C2 →L[ℂ] C2 :=
  (EuclideanSpace.proj a).smulRight
    ((EuclideanSpace.proj b).smulRight (EuclideanSpace.single c (1 : ℂ)))

/-- The conjugate of the `a`-th coordinate as a real linear map. -/
def conjCoord (a : Fin 2) : C2 →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj a).restrictScalars ℝ)

/-- The connection with symbols `z̄_a ⊗ R`, summed. -/
def symbols (R R' : C2 →L[ℂ] C2 →L[ℂ] C2) : C2 →L[ℝ] C2 →L[ℂ] C2 →L[ℂ] C2 :=
  (conjCoord 0).smulRight R + (conjCoord 1).smulRight R'

/-- The curvature of `z̄₁ R + z̄₂ R'` is `u ↦ ū₁ R + ū₂ R'`. -/
theorem atiyahForm_symbols (R R' : C2 →L[ℂ] C2 →L[ℂ] C2) (z u : C2) :
    atiyahForm (X := C2) (symbols R R') z (fun _ => u) =
      Complex.conjCLE (u 0) • R + Complex.conjCLE (u 1) • R' := by
  rw [atiyahForm_self, ContinuousLinearMap.fderiv]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  refine PiLp.ext fun i => ?_
  simp [symbols, conjCoord, ← mul_assoc]
  ring

/-- The vector index is lowered into the first slot, with `σ (u, R)`: for `σ = dz₁ ∧ dz₂` and
`R (v, w) = v₁ w₂ e₂` the value on `(a, b, c)` is `ū₁ a₁ b₁ c₂`. -/
theorem thetaForm_values (z u a b c : C2) :
    (show C2 [⋀^Fin 1]→L[ℝ] CovariantTensor C2 3 from
      thetaForm (X := C2) (fun _ => detForm) (symbols (symbol 0 1 1) 0) z) (fun _ => u) ![a, b, c] =
      Complex.conjCLE (u 0) * (a 0 * b 0 * c 1) := by
  change lowerIndex detForm (atiyahForm (X := C2) (symbols (symbol 0 1 1) 0) z (fun _ => u))
    ![a, b, c] = _
  rw [atiyahForm_symbols, lowerIndex_apply, detForm_apply]
  simp [symbol]
  ring

/-- The form `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³` is a representative for `dz₁ ∧ dz₂` on the plane, and so
is zero. -/
theorem isThetaRepresentative_plane :
    IsThetaRepresentative (X := C2) (fun _ => detForm) (fun _ => cubes) ∧
    IsThetaRepresentative (X := C2) (fun _ => detForm) (fun _ => 0) := by
  have hd : ∀ {q : ℕ} (η : C2 [⋀^Fin q]→L[ℝ] CovariantTensor C2 3) (z : C2),
      antilinearPart (E := C2) (_root_.extDeriv (fun _ : C2 => η) z) = 0 := fun η z => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [antilinearPart_apply, _root_.extDeriv,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hψ : IsSmoothTensorForm (X := C2) (fun _ : C2 => (0 : C2 [⋀^Fin 0]→L[ℝ]
      CovariantTensor C2 3)) :=
    (isSmoothTensorForm_self_iff _).2 ⟨fun _ _ j => j.elim0, contDiff_const⟩
  have hψ0 : tensorDolbeault (X := C2) _ hψ = 0 := by
    funext z
    exact (tensorDolbeault_self _ hψ z).trans (hd 0 z)
  have key : ∀ (Φ : C2 [⋀^Fin 1]→L[ℝ] CovariantTensor C2 3) (R R' : C2 →L[ℂ] C2 →L[ℂ] C2),
      (∀ u : C2, Φ (fun _ => u) =
        lowerIndex detForm (Complex.conjCLE (u 0) • R + Complex.conjCLE (u 1) • R')) →
      IsThetaRepresentative (X := C2) (fun _ => detForm) (fun _ => Φ) := by
    intro Φ R R' hΦ
    refine ⟨⟨(isSmoothTensorForm_self_iff _).2 ⟨fun _ v j => ?_, contDiff_const⟩, ?_⟩,
      symbols R R', fun _ => 0, (isConnectionOneZero_self_iff _).2 (ContinuousLinearMap.contDiff _),
      hψ, ?_⟩
    · have hc : ∀ w : Fin 1 → C2, w = fun _ => w 0 := fun w =>
        funext fun i => congrArg w (Subsingleton.elim i 0)
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [hc (Function.update v 0 (I • v 0)), Function.update_self, hc v]
      refine (hΦ (I • v 0)).trans (Eq.trans ?_ (congrArg (fun T => -(I • T)) (hΦ (v 0))).symm)
      simp [map_add, map_smul, smul_smul, ← neg_smul, add_comm]
    · funext z
      exact (tensorDolbeault_self _ _ z).trans (hd Φ z)
    · refine Eq.trans ?_ (Eq.trans (add_zero _).symm (congrArg _ hψ0.symm))
      funext z
      refine ContinuousAlternatingMap.ext (M := C2) fun v => ?_
      rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0)]
      refine (hΦ (v 0)).trans ?_
      rw [← atiyahForm_symbols R R' z (v 0)]
      rfl
  refine ⟨key _ (symbol 0 0 1) (-symbol 1 1 0) fun u => ?_, key 0 0 0 fun u => by simp⟩
  ext a
  simp [cubes, cube, symbol, detForm_apply, lowerIndex_apply, Fin.prod_univ_three]
  ring

/-- A form that is not of type `(0, 1)` is no representative. -/
theorem not_isThetaRepresentative_dz :
    ¬ IsThetaRepresentative (X := C2) (fun _ => detForm) fun _ =>
      ContinuousAlternatingMap.ofSubsingleton ℝ C2 (CovariantTensor C2 3) (0 : Fin 1)
        (((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ).smulRight (cube 0)) := by
  rintro ⟨⟨⟨h, -⟩, -⟩, -⟩
  have h1 := DFunLike.congr_fun (h 0 (fun _ => EuclideanSpace.single 0 (1 : ℂ)) (0 : Fin 1))
    (fun _ => EuclideanSpace.single 0 (1 : ℂ))
  simp [cube, Function.update_self] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2


/-- Both halves of an edge listed are the halves of one edge of the diagram, and in the theta
graph they lie at different vertices. -/
theorem choices_edge (c : Choices (k := 1) Jacobi.Diagram.theta) (j : Fin (3 * 1)) :
    Jacobi.Diagram.theta.pair (Sum.inl (c.edge (j, 1))) = Sum.inl (c.edge (j, 0)) ∧
      (c.edge (j, 0)).1 ≠ (c.edge (j, 1)).1 := by
  refine ⟨(Jacobi.Diagram.theta.pair_eq_iff).2 (c.pair_edge j).symm, fun h => ?_⟩
  have key : ∀ a b : Fin 2 × Fin 3,
      Jacobi.Diagram.theta.pair (Sum.inl a) = Sum.inl b → a.1 ≠ b.1 := by decide
  exact key _ _ (c.pair_edge j) h

/-- The half-edges listed at a vertex follow each other in its cyclic order. -/
theorem vertexSlot_add {k : ℕ} {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D)
    (i : Fin (2 * k)) (s : Fin 3) :
    c.vertexSlot (i, s + 1) = ((c.vertexSlot (i, s)).1, (c.vertexSlot (i, s)).2 + 1) ∧
      (c.vertexSlot (i, s)).1 = c.vertex i :=
  ⟨Prod.ext rfl (add_right_comm _ _ _), rfl⟩

/-- The signs of the two lists of the theta graph are opposite. -/
theorem sign_shuffle_theta :
    Equiv.Perm.sign forward.shuffle = 1 ∧ Equiv.Perm.sign backward.shuffle = -1 :=
  ⟨by decide, by decide⟩

/-- `dz₁ ∧ dz₂` is a holomorphic symplectic form on the plane. -/
theorem isHolomorphicSymplecticForm_detForm :
    IsHolomorphicSymplecticForm (X := C2) fun _ => detForm := by
  refine ⟨⟨fun x₀ => ?_, fun x (v : C2) hv => ?_⟩, fun x => ?_⟩
  · rw [HolomorphicSymplecticFormSanity.twoFormInChart_self]
    exact contDiffOn_const
  · have h1 : detForm ![v, EuclideanSpace.single 1 1] = 0 := hv _
    have h2 : detForm ![v, EuclideanSpace.single 0 1] = 0 := hv _
    rw [detForm_apply] at h1 h2
    simp at h1 h2
    show v = 0
    ext i
    fin_cases i <;> simp_all
  · rw [HolomorphicSymplecticFormSanity.twoFormInChart_self]
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- For the symplectic form `dz₁ ∧ dz₂` and the connection with curvature `R (v, w) = v₁ w₂ e₂`
along `dz̄₁` the representative of `Θ` is `dz̄₁ ⊗ dz₁ ⊗ dz₁ ⊗ dz₂`: the vector index is the first
slot of the tensor and the first argument of `σ`. -/
theorem isThetaRepresentative_symbols :
    IsHolomorphicSymplecticForm (X := C2) (fun _ => detForm) ∧
    IsThetaRepresentative (X := C2) (fun _ => detForm)
      (thetaForm (X := C2) (fun _ => detForm) (symbols (symbol 0 1 1) 0)) ∧
    ∀ z u a b c : C2,
      (show C2 [⋀^Fin 1]→L[ℝ] CovariantTensor C2 3 from
        thetaForm (X := C2) (fun _ => detForm) (symbols (symbol 0 1 1) 0) z) (fun _ => u)
          ![a, b, c] =
        Complex.conjCLE (u 0) * (a 0 * b 0 * c 1) :=
  ⟨isHolomorphicSymplecticForm_detForm,
    isThetaRepresentative_thetaForm isHolomorphicSymplecticForm_detForm.1
      ((isConnectionOneZero_self_iff _).2 (ContinuousLinearMap.contDiff _)),
    thetaForm_values⟩

/-- Where the form is not holomorphic the lowered curvature need not be `∂̄`-closed, and then it
represents nothing: for `(1 + z̄₂) dz₁ ∧ dz₂` and the connection before. -/
theorem not_isThetaRepresentative_antiholomorphic :
    ¬ IsThetaRepresentative (X := C2) (fun z => (1 + Complex.conjCLE (z 1)) • detForm)
      (thetaForm (X := C2) (fun z => (1 + Complex.conjCLE (z 1)) • detForm)
        (symbols (symbol 0 1 1) 0)) := by
  rintro ⟨⟨hΦ, h0⟩, -⟩
  let Φ : C2 → C2 [⋀^Fin 1]→L[ℝ] CovariantTensor C2 3 :=
    thetaForm (X := C2) (fun z => (1 + Complex.conjCLE (z 1)) • detForm)
      (symbols (symbol 0 1 1) 0)
  have hval (z u a b c : C2) : Φ z (fun _ => u) ![a, b, c] =
      (1 + conjCoord 1 z) * (conjCoord 0 u * (a 0 * b 0 * c 1)) := by
    change lowerIndex _ (atiyahForm (X := C2) (symbols (symbol 0 1 1) 0) z (fun _ => u))
      ![a, b, c] = _
    rw [atiyahForm_symbols, lowerIndex_apply, ContinuousAlternatingMap.smul_apply, detForm_apply]
    simp [symbol, conjCoord]
    exact Or.inl (by ring)
  have hΦ0 : Φ = fun z => (1 + conjCoord 1 z) • Φ 0 := by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun a => ?_
    rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0),
      show a = ![a 0, a 1, a 2] from funext fun i => by fin_cases i <;> rfl]
    rw [hval, ContinuousAlternatingMap.smul_apply, smul_apply, hval]
    simp
  have hd : HasFDerivAt Φ ((conjCoord 1).smulRight (Φ 0)) 0 := by
    rw [hΦ0]
    simpa using ((conjCoord 1).hasFDerivAt.const_add 1).smul_const (Φ 0)
  have he (v : Fin 2 → C2) : _root_.extDeriv Φ 0 v =
      conjCoord 1 (v 0) • Φ 0 (fun _ => v 1) - conjCoord 1 (v 1) • Φ 0 (fun _ => v 0) := by
    have e0 : Fin.removeNth (0 : Fin 2) v = fun _ => v 1 :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have e1 : Fin.removeNth (1 : Fin 2) v = fun _ => v 0 :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [_root_.extDeriv, hd.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_two, e0, e1]
    simp [sub_eq_add_neg]
  have hanti : IsAntilinearForm (_root_.extDeriv Φ 0) := by
    intro v j
    refine ContinuousMultilinearMap.ext fun a => ?_
    rw [show a = ![a 0, a 1, a 2] from funext fun i => by fin_cases i <;> rfl]
    rw [he, he]
    fin_cases j <;> simp [hval, conjCoord] <;> ring
  have h1 : _root_.extDeriv Φ 0 = (0 : C2 [⋀^Fin 2]→L[ℝ] CovariantTensor C2 3) :=
    hanti.antilinearPart_eq.symm.trans
      ((tensorDolbeault_self Φ hΦ 0).symm.trans (congrFun h0 0))
  have h2 := he ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1]
  rw [h1] at h2
  have h3 := DFunLike.congr_fun h2
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  simp [hval, conjCoord] at h3

/-- The signs of two lists that run through the edges alike differ by the sign of the order of the
vertices; in particular the half-edge with which the cyclic order at a vertex starts to be listed
does not matter, as a cyclic order of three is an orientation of their span. -/
theorem sign_shuffle_vertex {k : ℕ} {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c c' : Choices D)
    (he : c'.edge = c.edge) :
    Equiv.Perm.sign c'.shuffle =
      Equiv.Perm.sign c'.vertex * Equiv.Perm.sign c.vertex * Equiv.Perm.sign c.shuffle := by
  let R : Equiv.Perm (Fin (2 * k) × Fin 3) :=
    { toFun := fun q => (q.1, q.2 + (c.start (c.vertex (c'.vertex.symm q.1)) - c'.start q.1))
      invFun := fun q => (q.1, q.2 - (c.start (c.vertex (c'.vertex.symm q.1)) - c'.start q.1))
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  let P : Equiv.Perm (Fin (2 * k) × Fin 3) :=
    Equiv.prodCongrLeft fun _ => c'.vertex.symm.trans c.vertex
  have hR : Equiv.Perm.sign R = 1 := by
    have h3 : R ^ 3 = 1 := by
      refine Equiv.ext fun q => Prod.ext rfl ?_
      have key : ∀ a d : Fin 3, a + d + d + d = a := by decide
      exact key _ _
    have hs : Equiv.Perm.sign R ^ 3 = 1 := by rw [← map_pow, h3, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign R) with h | h
    · exact h
    · rw [h] at hs
      exact absurd hs (by decide)
  have hP : Equiv.Perm.sign P = Equiv.Perm.sign c'.vertex * Equiv.Perm.sign c.vertex := by
    have h3 : ∀ u : ℤˣ, u ^ 3 = u := by decide
    rw [Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h3,
      Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, mul_comm]
  have h : c'.shuffle = c.shuffle * R.trans P := by
    refine Equiv.ext fun q => ?_
    have hq : c.vertexSlot (c'.vertexSlot.symm q) = R.trans P q :=
      Prod.ext rfl (by
        change q.2 - c'.start q.1 + c.start (c.vertex (c'.vertex.symm q.1)) =
          q.2 + (c.start (c.vertex (c'.vertex.symm q.1)) - c'.start q.1)
        abel)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, ← hq, Choices.shuffle, he,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [h, map_mul, Equiv.Perm.sign_trans, hR, hP, mul_one, mul_comm]

/-- The theta graph has three edges, each between the two vertices, so a list of them differs from
the forward one by a permutation of the edges, which is even on the half-edges, and by reversals:
the sign of the list is that of the order of the vertices times `-1` for each edge that is listed
from the second vertex. -/
theorem sign_shuffle_theta_choices (c : Choices (k := 1) Jacobi.Diagram.theta) :
    Equiv.Perm.sign c.shuffle = Equiv.Perm.sign c.vertex *
        ∏ j : Fin (3 * 1), (if (c.edge (j, 0)).1 = 0 then 1 else -1) ∧
      ∀ j, (c.edge (j, 1)).1 = (c.edge (j, 0)).1 + 1 := by
  let p : Equiv.Perm (Fin (3 * 1) × Fin 2) := c.edge.trans forwardEdge.symm
  have hpair : ∀ q : Fin (3 * 1) × Fin 2, Jacobi.Diagram.theta.pair (Sum.inl (forwardEdge q)) =
      Sum.inl (forwardEdge (q.1, q.2 + 1)) := by decide
  have hp1 : ∀ j, p (j, 1) = ((p (j, 0)).1, (p (j, 0)).2 + 1) := fun j => by
    have h := (hpair (p (j, 0))).symm.trans
      ((congrArg (fun q => Jacobi.Diagram.theta.pair (Sum.inl q))
        (forwardEdge.apply_symm_apply (c.edge (j, 0)))).trans (c.pair_edge j))
    exact (forwardEdge.symm_apply_eq).2 (Sum.inl_injective h).symm
  have hp : ∀ j s, p (j, s) = ((p (j, 0)).1, s + (p (j, 0)).2) := fun j s => by
    fin_cases s
    · exact Prod.ext rfl (zero_add _).symm
    · exact (hp1 j).trans (Prod.ext rfl (add_comm _ _))
  have hinj : Function.Injective fun j => (p (j, 0)).1 := fun i j h => by
    have h' : p (i, (p (j, 0)).2 - (p (i, 0)).2) = p (j, 0) :=
      (hp _ _).trans (Prod.ext h (sub_add_cancel _ _))
    exact congrArg Prod.fst (p.injective h')
  let e : Equiv.Perm (Fin (3 * 1)) := Equiv.ofBijective _ hinj.bijective_of_finite
  let A : Equiv.Perm (Fin (3 * 1) × Fin 2) := Equiv.prodCongrLeft fun _ => e
  let B : Equiv.Perm (Fin (3 * 1) × Fin 2) :=
    Equiv.prodCongrRight fun j => Equiv.addRight (p (j, 0)).2
  have hAB : p = B.trans A := Equiv.ext fun q => hp q.1 q.2
  have hA : Equiv.Perm.sign A = 1 := by
    rw [Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two]
    exact Int.units_mul_self _
  have hv : ∀ j, (c.edge (j, 0)).1 = (p (j, 0)).2 := fun j =>
    ((congrArg Prod.fst (forwardEdge.apply_symm_apply (c.edge (j, 0)))).symm).trans
      ((by decide : ∀ q, (forwardEdge q).1 = q.2) (p (j, 0)))
  have hB : Equiv.Perm.sign B = ∏ j : Fin (3 * 1), (if (c.edge (j, 0)).1 = 0 then 1 else -1) := by
    rw [Equiv.Perm.sign_prodCongrRight]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hv]
    exact (by decide : ∀ d : Fin 2, Equiv.Perm.sign (Equiv.addRight d) =
      if d = 0 then 1 else -1) _
  refine ⟨?_, fun j => ?_⟩
  · let d : Choices (k := 1) Jacobi.Diagram.theta :=
      { vertex := 1, start := fun _ => 0, edge := c.edge, pair_edge := c.pair_edge }
    have hd : d.shuffle = (forwardEdge.permCongr p) * forward.shuffle := by
      refine Equiv.ext fun q => ?_
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, Choices.shuffle,
        Equiv.trans_apply, forward, p, d, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rfl
    rw [sign_shuffle_vertex d c rfl, hd, map_mul, Equiv.Perm.sign_permCongr, hAB,
      Equiv.Perm.sign_trans, hA, hB, sign_shuffle_theta.1]
    simp [d]
  · have h1 : (c.edge (j, 1)).1 = (p (j, 1)).2 :=
      ((congrArg Prod.fst (forwardEdge.apply_symm_apply (c.edge (j, 1)))).symm).trans
        ((by decide : ∀ q, (forwardEdge q).1 = q.2) (p (j, 1)))
    rw [h1, hv, hp1]

/-- The value of the theta graph does not depend on the choices: in every order of the vertices,
with every start at a vertex and every list and direction of the three edges it is `-2`. -/
theorem weightForm_theta_choices (c : Choices (k := 1) Jacobi.Diagram.theta) (x : C2) :
    weightForm (Y := C2) (fun _ => detForm) (fun _ => cubes) (k := 1) Jacobi.Diagram.theta
        c x (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin (2 * 1) → C2) = -2 := by
  obtain ⟨hsign, hedge⟩ := sign_shuffle_theta_choices c
  have hv : ∀ k : Fin (2 * 1),
      (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin (2 * 1) → C2) k =
        EuclideanSpace.single (k : Fin 2) 1 := by
    intro k; fin_cases k <;> rfl
  have key : ∀ g : Equiv.Perm (Fin 2), ∀ s : Fin 2,
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) (g s) (g (s + 1)) =
        -((Equiv.Perm.sign g : ℤ) * ((if s = 0 then 1 else -1 : ℤˣ) : ℤ)) := by decide
  have hπ : ∀ a b : Fin 2, (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) a b =
      (((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) a b : ℤ) : ℂ) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp
  rw [weightForm_two, poissonBivector_detForm]
  simp only [hv]
  have hterm : ∀ τ : Equiv.Perm (Fin (2 * 1)),
      (∑ a : Fin (2 * 1) × Fin 3 → Fin 2,
        (∏ j : Fin (3 * 1), (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
            (a (c.edge (j, 0))) (a (c.edge (j, 1)))) *
          ∏ i : Fin (2 * 1), cubes (fun _ => EuclideanSpace.single (τ i : Fin 2) (1 : ℂ))
            (fun s => EuclideanSpace.single (a (c.vertexSlot (i, s))) (1 : ℂ))) =
        ((-((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign c.shuffle : ℤ)) : ℤ) : ℂ) := fun τ => by
    simp only [cubes_single]
    rw [Finset.sum_eq_single (fun q : Fin (2 * 1) × Fin 3 => τ (c.vertex.symm q.1))
      (fun a _ ha => ?_) (by simp)]
    · let g : Equiv.Perm (Fin 2) := τ * c.vertex.symm
      have hj : ∀ j : Fin (3 * 1), (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
          (τ (c.vertex.symm (c.edge (j, 0)).1)) (τ (c.vertex.symm (c.edge (j, 1)).1)) =
          ((-((Equiv.Perm.sign g : ℤ) *
            ((if (c.edge (j, 0)).1 = 0 then 1 else -1 : ℤˣ) : ℤ)) : ℤ) : ℂ) := fun j => by
        rw [hedge, hπ]
        exact congrArg _ (key g _)
      rw [Finset.prod_congr rfl fun j _ => hj j]
      simp only [Choices.vertexSlot, Equiv.coe_fn_mk, Equiv.symm_apply_apply, implies_true,
        if_true, Finset.prod_const_one, mul_one]
      rw [← Int.cast_prod]
      congr 1
      rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hsign]
      have h3 : ∀ u : ℤˣ, (u : ℤ) ^ 3 = u := by decide
      simp only [show 3 * 1 = 3 from rfl, g, map_mul, Equiv.Perm.sign_symm, Units.val_mul,
        Units.coe_prod, mul_pow, h3]
      ring
    · obtain ⟨q, h⟩ := Function.ne_iff.1 ha
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (c.vertex.symm q.1))
        (if_neg fun hall => h ?_))
      have := hall (c.vertexSlot.symm q).2
      rwa [show (c.vertex.symm q.1, (c.vertexSlot.symm q).2) = c.vertexSlot.symm q from rfl,
        Equiv.apply_symm_apply] at this
  rw [Finset.sum_congr rfl fun τ _ => congrArg _ (hterm τ)]
  have hsq : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have ht : ∀ τ : Equiv.Perm (Fin (2 * 1)), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      ((-((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign c.shuffle : ℤ)) : ℤ) : ℂ) =
        -((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) := fun τ => by
    rw [← Int.cast_mul, ← Int.cast_neg]
    congr 1
    linear_combination -(Equiv.Perm.sign c.shuffle : ℤ) * hsq (Equiv.Perm.sign τ)
  rw [Finset.sum_congr rfl fun τ _ => ht τ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have := congrArg (fun z : ℤ => (z : ℂ)) (hsq (Equiv.Perm.sign c.shuffle))
  push_cast [Nat.factorial] at this ⊢
  linear_combination -2 * this

/-- Scaling `σ` by `a ≠ 0` with the tensor fixed divides the form of a diagram with `2 k` vertices
by `a ^ (3 k)`: each of the `3 k` edges is contracted with `σ⁻¹`. -/
theorem weightForm_smul_detForm (a : ℂ) (ha : a ≠ 0)
    (Φ : (x : C2) → TangentSpace 𝓘(ℝ, C2) x [⋀^Fin 1]→L[ℝ] CovariantTensor C2 3)
    {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) (x : C2)
    (v : Fin (2 * k) → C2) :
    weightForm (Y := C2) (fun _ => a • detForm) Φ D c x v =
      a⁻¹ ^ (3 * k) * weightForm (Y := C2) (fun _ => detForm) Φ D c x v := by
  have hπ : poissonBivector (Y := C2) (fun _ => a • detForm) x =
      a⁻¹ • poissonBivector (Y := C2) (fun _ => detForm) x := by
    rw [poissonBivector_detForm]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply,
      ContinuousAlternatingMap.smul_apply, detForm_apply]
    fin_cases i <;> fin_cases j <;> simp [ha]
  show ((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) • (ContinuousMultilinearMap.alternatization
      (M := C2) (R := ℝ) (N := ℂ) (ι := Fin (2 * k)) _) v =
    a⁻¹ ^ (3 * k) * (((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) •
      (ContinuousMultilinearMap.alternatization
        (M := C2) (R := ℝ) (N := ℂ) (ι := Fin (2 * k)) _) v)
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm]
  congr 1
  rw [ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
  congr 1
  rw [sum_apply, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [hπ, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, _root_.smul_apply, mul_assoc]

/-- Only the derivative of the symbols along `dz̄` enters: the holomorphic connection with symbols
`z₁ R` has the representative zero, although its symbols are not constant. -/
theorem thetaForm_holomorphic (R : C2 →L[ℂ] C2 →L[ℂ] C2) (z : C2) :
    thetaForm (X := C2) (fun _ => detForm)
      ((((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)).smulRight R) z = 0 := by
  refine ContinuousAlternatingMap.ext (M := C2) fun v => ?_
  change lowerIndex detForm (atiyahForm (X := C2)
    ((((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ)).smulRight R) z v) = 0
  rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0), atiyahForm_self,
    ContinuousLinearMap.fderiv]
  refine (congrArg _ ?_).trans (map_zero _)
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  refine PiLp.ext fun i => ?_
  simp [← mul_assoc]

section Point

/-- The point `ℂ⁰`. -/
abbrev C0 : Type := EuclideanSpace ℂ (Fin 0)

/-- The zero form of degree two on the point; it is nondegenerate. -/
def sigma0 : C0 → C0 [⋀^Fin 2]→L[ℂ] ℂ := fun _ => 0

/-- The constant `1` on the point. -/
def one0 : (x : C0) → TangentSpace 𝓘(ℝ, C0) x [⋀^Fin (2 * 0)]→L[ℝ] ℂ := fun _ =>
  show C0 [⋀^Fin (2 * 0)]→L[ℝ] ℂ from ContinuousAlternatingMap.constOfIsEmpty ℝ C0 (Fin 0) 1

/-- The zero form represents `Θ` on the point. -/
theorem isThetaRepresentative_point :
    IsThetaRepresentative (X := C0) sigma0 fun _ =>
      (0 : C0 [⋀^Fin 1]→L[ℝ] CovariantTensor C0 3) := by
  have hz : ∀ (q : ℕ) (η : C0 [⋀^Fin (q + 1)]→L[ℝ] CovariantTensor C0 3), η = 0 := fun q η =>
    ContinuousAlternatingMap.ext fun v =>
      η.toAlternatingMap.map_coord_zero (0 : Fin (q + 1)) (Subsingleton.elim _ _)
  refine ⟨⟨(isSmoothTensorForm_self_iff _).2 ⟨fun _ => isAntilinearForm_zero, contDiff_const⟩,
    funext fun z => hz 1 _⟩, 0, fun _ => (0 : C0 [⋀^Fin 0]→L[ℝ] CovariantTensor C0 3),
    (isConnectionOneZero_self_iff _).2 contDiff_const,
    (isSmoothTensorForm_self_iff _).2 ⟨fun _ _ j => j.elim0, contDiff_const⟩, funext fun z => ?_⟩
  exact (hz 0 _).trans (hz 0 _).symm

/-- The form `1` of degree zero on the point has a class, and it is not zero. -/
theorem exists_class_one0 :
    ∃ a : DolbeaultCohomology C0 C0 (2 * 0), DolbeaultCohomology.IsClassOf one0 a ∧ a ≠ 0 := by
  have h1 : one0 ∈ antilinearForms C0 C0 (2 * 0) :=
    ⟨(isSmoothForm_self_iff (E := C0) (V := ℂ) _).2 contDiff_const, fun _ _ j => j.elim0⟩
  have h2 : dolbeaultLinear C0 C0 (2 * 0) ⟨one0, h1⟩ = 0 := funext fun z =>
    ContinuousAlternatingMap.ext (M := C0) fun v =>
      (show C0 [⋀^Fin (2 * 0 + 1)]→L[ℝ] ℂ from dolbeault one0 z).toAlternatingMap.map_coord_zero
        (0 : Fin (2 * 0 + 1)) (Subsingleton.elim _ _)
  refine ⟨DolbeaultCohomology.mk ⟨⟨one0, h1⟩, LinearMap.mem_ker.2 h2⟩, ⟨h1, h2, rfl⟩, fun h => ?_⟩
  have h3 : one0 = 0 := DolbeaultSanity.isClassOf_zero_degree_zero one0 ⟨h1, h2, h⟩
  exact one_ne_zero (DFunLike.congr_fun (congrFun h3 0) fun i => i.elim0 : (1 : ℂ) = 0)

/-- On the point the map with the class of `1` on the empty diagram and zero on the others is the
weight system, and the zero map is not. -/
theorem isWeightSystem_point :
    (∃ W, IsWeightSystem (Y := C0) sigma0 W) ∧ ¬ IsWeightSystem (Y := C0) sigma0 0 := by
  obtain ⟨a, ha, ha0⟩ := exists_class_one0
  have hempty : ∀ (D : Jacobi.Diagram (Fin (2 * 0)) Empty)
      (Φ : (x : C0) → TangentSpace 𝓘(ℝ, C0) x [⋀^Fin 1]→L[ℝ] CovariantTensor C0 3)
      (c : Choices D), weightForm (Y := C0) sigma0 Φ D c = one0 := by
    intro D Φ c
    funext x
    refine ContinuousAlternatingMap.ext (M := C0) fun v => ?_
    have h : c.shuffle = 1 := Equiv.ext fun y => absurd y.1.isLt (by omega)
    change ((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) • (ContinuousMultilinearMap.alternatization
      (M := C0) (R := ℝ) (N := ℂ) (ι := Fin (2 * 0)) _) v = 1
    rw [h, ContinuousMultilinearMap.alternatization_apply_apply]
    simp
  constructor
  · refine ⟨Jacobi.Space.lift (fun n _ => if n = 0 then DirectSum.lof ℂ ℕ
        (fun k => DolbeaultCohomology C0 C0 (2 * k)) 0 a else 0) (fun _ _ _ => rfl)
        (fun n D v i j _ => ?_) (fun n D v w _ _ => ?_), fun k D Φ c _ => ?_⟩
    · simp [show n ≠ 0 from Nat.pos_iff_ne_zero.1 (Fin.pos v)]
    · simp [show n ≠ 0 from Nat.pos_iff_ne_zero.1 (Fin.pos v)]
    rcases k with _ | k
    · refine ⟨a, ?_, (Jacobi.Space.lift_of _ _ _ _ _ D).trans (if_pos rfl)⟩
      rw [hempty]
      exact ha
    · have hw : weightForm (Y := C0) sigma0 Φ D c = 0 := funext fun x =>
        ContinuousAlternatingMap.ext (M := C0) fun v =>
          (show C0 [⋀^Fin (2 * (k + 1))]→L[ℝ] ℂ from
            weightForm (Y := C0) sigma0 Φ D c x).toAlternatingMap.map_coord_zero
              (⟨0, by omega⟩ : Fin (2 * (k + 1))) (Subsingleton.elim _ _)
      refine ⟨0, ?_, (Jacobi.Space.lift_of _ _ _ _ _ D).trans ?_⟩
      · rw [hw]
        exact ⟨Submodule.zero_mem _, map_zero _, map_zero _⟩
      · rw [if_neg (by omega), map_zero]
  · intro hW
    obtain ⟨b, hb, hb'⟩ := hW 0
      (Jacobi.Diagram.nil (Fin 0) Empty : Jacobi.Diagram (Fin (2 * 0)) Empty) _
      ⟨1, fun i => i.elim0,
        ⟨fun p => p.1.elim0, fun p => p.1.elim0, fun p => p.1.elim0, fun p => p.1.elim0⟩,
        fun j => j.elim0⟩
      isThetaRepresentative_point
    have hb0 : b = 0 := DirectSum.of_injective 0 (hb'.symm.trans (map_zero _).symm)
    replace hb := Eq.mp (congrArg (fun η => DolbeaultCohomology.IsClassOf η b) (hempty _ _ _)) hb
    rw [hb0] at hb
    obtain ⟨_, _, hmk⟩ := hb
    obtain ⟨_, _, hmk'⟩ := ha
    exact ha0 (hmk'.symm.trans hmk)

/-- On the point a weight system takes the empty diagram to the class of `1`, without a factor. -/
theorem isWeightSystem_point_value
    (W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology C0 C0 (2 * k))
    (hW : IsWeightSystem (Y := C0) sigma0 W) (a : DolbeaultCohomology C0 C0 (2 * 0))
    (ha : DolbeaultCohomology.IsClassOf one0 a) :
    W (Jacobi.Space.of ℂ (2 * 0) (Jacobi.Diagram.nil (Fin 0) Empty)) =
      DirectSum.lof ℂ ℕ (fun k => DolbeaultCohomology C0 C0 (2 * k)) 0 a := by
  let c : Choices (k := 0) (Jacobi.Diagram.nil (Fin 0) Empty) := ⟨1, fun i => i.elim0,
    ⟨fun p => p.1.elim0, fun p => p.1.elim0, fun p => p.1.elim0, fun p => p.1.elim0⟩,
    fun j => j.elim0⟩
  obtain ⟨b, hb, hb'⟩ := hW 0 _ _ c isThetaRepresentative_point
  refine hb'.trans (congrArg _ ?_)
  have e : weightForm (Y := C0) sigma0 (fun _ => (0 : C0 [⋀^Fin 1]→L[ℝ] CovariantTensor C0 3))
      _ c = one0 := by
    funext x
    refine ContinuousAlternatingMap.ext (M := C0) fun v => ?_
    have h : c.shuffle = 1 := Equiv.ext fun y => absurd y.1.isLt (by omega)
    change ((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) • (ContinuousMultilinearMap.alternatization
      (M := C0) (R := ℝ) (N := ℂ) (ι := Fin (2 * 0)) _) v = 1
    rw [h, ContinuousMultilinearMap.alternatization_apply_apply]
    simp
  exact DolbeaultSanity.isClassOf_unique
    (Eq.mp (congrArg (fun η => DolbeaultCohomology.IsClassOf η b) e) hb) ha

end Point

/-- Feeding a matrix into both ends of every edge of a contraction multiplies the matrices. -/
theorem sum_contraction {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S W : Matrix (Fin m) (Fin m) ℂ) (e : Fin n × Fin 2 ≃ ι) (b : ι → Fin m) :
    ∑ l : ι → Fin m, (∏ j, S (l (e (j, 0))) (l (e (j, 1)))) * ∏ q, W (l q) (b q) =
      ∏ j, (W.transpose * S * W) (b (e (j, 0))) (b (e (j, 1))) := by
  have h : ∀ x y, (W.transpose * S * W) x y =
      ∑ r : Fin 2 → Fin m, S (r 0) (r 1) * (W (r 0) x * W (r 1) y) := fun x y => by
    rw [← (finTwoArrowEquiv (Fin m)).symm.sum_comp, Fintype.sum_prod_type_right, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp [finTwoArrowEquiv]
    ring
  simp only [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv ((e.arrowCongr (Equiv.refl (Fin m))).symm.trans
    (Equiv.curry (Fin n) (Fin 2) (Fin m))) _ _ fun l => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← e.prod_comp, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, Finset.prod_mul_distrib]

section Invariance

open Manifold.DolbeaultCohomology

variable {m k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}

/-- For a symmetric `Φ` the form of a diagram is the same for all orders of the vertices, all
starts at the vertices, all lists and directions of the edges, and all isomorphic diagrams. -/
theorem weightForm_eq_of_iso (hΦ : IsSymmetricSlot (slotOfForm Φ))
    {D D' : Jacobi.Diagram (Fin (2 * k)) Empty} (hD : D.IsIsomorphicTo D') (c : Choices D)
    (c' : Choices D') : weightForm σ Φ D' c' = weightForm σ Φ D c := by
  rw [weightForm_eq_orderedField, weightForm_eq_orderedField,
    orderedField_eq_of_iso _ hΦ hD c c']

/-- The source moves `Φ` to `S³T` and contracts with `σ` itself: that gives `(-1) ^ k` times the
form.  The slots move by the vectors `w a` for which `σ (w a, ·)` is the `a`-th coordinate; on the
covectors of `u` and `v` the bivector `σ⁻¹` has the value `-σ (u, v)`, and there are `3 k` edges. -/
theorem weightForm_raised (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) (x : X)
    (w : Fin m → Coord m)
    (hw : ∀ a u, (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![w a, u] = u a)
    (v : Fin (2 * k) → Coord m) :
    (show Coord m [⋀^Fin (2 * k)]→L[ℝ] ℂ from weightForm σ Φ D c x) v =
      (-1) ^ k * (((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) * ∑ g : Equiv.Perm (Fin (2 * k)),
        Equiv.Perm.sign g • ∑ l : Fin (2 * k) × Fin 3 → Fin m,
          (∏ j : Fin (3 * k), (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)
            ![EuclideanSpace.single (l (c.edge (j, 0))) 1,
              EuclideanSpace.single (l (c.edge (j, 1))) 1]) *
          ∏ i, (show Coord m [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3 from Φ x)
            (fun _ => v (g i)) fun s => w (l (c.vertexSlot (i, s)))) := by
  obtain ⟨S, hS⟩ : ∃ S, S = twoFormMatrix (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin m) (Fin m) ℂ, W = Matrix.of fun a b => w a b := ⟨_, rfl⟩
  have hexp : ∀ a, w a = ∑ b, W a b • EuclideanSpace.single b (1 : ℂ) := fun a => by
    rw [hW]
    exact (euclidean_sum_single (w a)).symm
  have hWS : W * S = 1 := by
    ext a b
    have h := hw a (EuclideanSpace.single b 1)
    rw [twoForm_apply_eq] at h
    simpa [hW, hS, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply] using h
  have hinv : poissonBivector σ x = W := by
    rw [hS] at hWS
    exact Matrix.inv_eq_left_inv hWS
  have hanti : W.transpose = -W := by
    have h : W.transpose * S.transpose = 1 := by
      rw [← Matrix.transpose_mul, mul_eq_one_comm.1 hWS, Matrix.transpose_one]
    rw [hS, transpose_twoFormMatrix, ← hS, Matrix.mul_neg] at h
    rw [← mul_one W.transpose, ← mul_eq_one_comm.1 hWS, ← mul_assoc, ← neg_eq_iff_eq_neg,
      ← Matrix.neg_mul, h, one_mul]
  have hWSW : W.transpose * S * W = -W := by
    rw [mul_assoc, mul_eq_one_comm.1 hWS, mul_one, hanti]
  have hprod : ∀ (φ : Coord m →L[ℝ] CovariantTensor (Coord m) 3) (u : Fin (2 * k) → Coord m)
      (l : Fin (2 * k) × Fin 3 → Fin m),
      ∏ i, φ (u i) (fun s => w (l (c.vertexSlot (i, s)))) =
        ∑ b : Fin (2 * k) × Fin 3 → Fin m, (∏ q, W (l q) (b q)) *
          ∏ i, φ (u i) fun s => EuclideanSpace.single (b (c.vertexSlot (i, s))) (1 : ℂ) := by
    intro φ u l
    have h : ∀ i, φ (u i) (fun s => w (l (c.vertexSlot (i, s)))) =
        ∑ r : Fin 3 → Fin m, (∏ s, W (l (c.vertexSlot (i, s))) (r s)) *
          φ (u i) fun s => EuclideanSpace.single (r s) (1 : ℂ) := fun i => by
      simp only [hexp]
      rw [ContinuousMultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun r _ => ContinuousMultilinearMap.map_smul_univ _ _ _
    simp only [h]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine (Fintype.sum_equiv ((c.vertexSlot.arrowCongr (Equiv.refl (Fin m))).symm.trans
      (Equiv.curry (Fin (2 * k)) (Fin 3) (Fin m))) _ _ fun b => ?_).symm
    rw [Finset.prod_mul_distrib, ← c.vertexSlot.prod_comp, Fintype.prod_prod_type]
    rfl
  have key : ∀ u : Fin (2 * k) → Coord m,
      ∑ l : Fin (2 * k) × Fin 3 → Fin m, (∏ j, S (l (c.edge (j, 0))) (l (c.edge (j, 1)))) *
        ∏ i, slotOfForm Φ x (u i) (fun s => w (l (c.vertexSlot (i, s)))) =
      (-1) ^ k * ∑ b : Fin (2 * k) × Fin 3 → Fin m,
        (∏ j, W (b (c.edge (j, 0))) (b (c.edge (j, 1)))) *
          ∏ i, slotOfForm Φ x (u i) fun s =>
            EuclideanSpace.single (b (c.vertexSlot (i, s))) (1 : ℂ) := by
    intro u
    simp only [hprod (slotOfForm Φ x) u, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, sum_contraction, hWSW]
    simp only [Matrix.neg_apply, Finset.prod_neg]
    congr 2
    simp [pow_mul, pow_succ]
  rw [weightForm_eq_orderedField]
  refine (orderedField_apply (slotOfForm Φ) c.edge c.vertexSlot x v).trans ?_
  rw [bivectorInChart_center, hinv, mul_left_comm]
  refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm]
  congr 1
  rw [hS] at key
  refine Eq.trans ?_ (congrArg (fun t : ℂ => (-1) ^ k * t) (key fun i => v (g i)).symm)
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- For a nondegenerate `σ` there are vectors `w a` for which `σ (w a, ·)` is the `a`-th
coordinate. -/
theorem exists_dual (hσ : IsNondegenerateHolomorphicTwoForm σ) (x : X) :
    ∃ w : Fin m → Coord m, ∀ a u, (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![w a, u] = u a := by
  obtain ⟨s, hs⟩ : ∃ s : Coord m [⋀^Fin 2]→L[ℂ] ℂ, s = σ x := ⟨_, rfl⟩
  refine ⟨fun a => WithLp.toLp 2 ((twoFormMatrix s)⁻¹ a), fun a u => ?_⟩
  have h : (twoFormMatrix s)⁻¹ * twoFormMatrix s = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_twoFormMatrix fun v hv => by
      subst hs
      exact hσ.2 x v hv)
  rw [← hs, twoForm_apply_eq, Finset.sum_comm]
  simp only [← Finset.sum_mul]
  simp [← Matrix.mul_apply, h, Matrix.one_apply]

/-- AS: exchanging two half-edges at a vertex changes the sign of the form. -/
theorem weightForm_swap (hΦ : IsSymmetricSlot (slotOfForm Φ))
    {D : Jacobi.Diagram (Fin (2 * k)) Empty} (v : Fin (2 * k)) {a b : Fin 3} (hab : a ≠ b)
    (c : Choices D) (c' : Choices (D.conj (Equiv.swap (Sum.inl (v, a)) (Sum.inl (v, b))))) :
    weightForm σ Φ _ c' = -weightForm σ Φ D c := by
  rw [weightForm_eq_orderedField, weightForm_eq_orderedField]
  exact orderedField_swap_slots _ hΦ v hab c c'

/-- IHX: for a symmetric curvature representative the forms of `I`, `H` and `X` satisfy
`I - H - X` exact, the cyclic orders being those of the exchanges of half-edges. -/
theorem weightForm_ihx (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m} (hΓ : IsConnectionOneZero Γ)
    (hsym : IsSymmetricSlot (slotOfForm (thetaForm σ Γ)))
    {D : Jacobi.Diagram (Fin (2 * k)) Empty} {v w : Fin (2 * k)} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (c : Choices D)
    (c' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))))
    (c'' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))) :
    weightForm σ (thetaForm σ Γ) D c - weightForm σ (thetaForm σ Γ) _ c' -
        weightForm σ (thetaForm σ Γ) _ c'' ∈ dolbeaultExactForms (Coord m) X (2 * k) := by
  rw [weightForm_eq_orderedField, weightForm_eq_orderedField, weightForm_eq_orderedField]
  exact orderedField_ihx hσ hΓ hsym D hvw h c c' c''

/-- The class `Θ` does not depend on the connection: the lowered curvature of every connection of
type `(1, 0)` is closed and represents it, and two of them differ by `∂̄` of a smooth tensor
field. -/
theorem thetaForm_independent (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Γ Γ' : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m} (hΓ : IsConnectionOneZero Γ)
    (hΓ' : IsConnectionOneZero Γ') :
    IsThetaRepresentative σ (thetaForm σ Γ') ∧
      ∃ ψ, ∃ hψ : IsSmoothTensorForm ψ,
        thetaForm σ Γ' = thetaForm σ Γ + tensorDolbeault ψ hψ :=
  ⟨isThetaRepresentative_thetaForm hσ hΓ',
    _, _, thetaForm_eq_add_tensorDolbeault hσ hΓ hΓ'⟩

/-- On a compact manifold the class of the form of a diagram does not depend on the representative
of `Θ`, on the choices, or on the diagram in its isomorphism class, in every degree. -/
theorem class_weightForm_independent [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Φ' : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (h : IsThetaRepresentative σ Φ) (h' : IsThetaRepresentative σ Φ')
    {D D' : Jacobi.Diagram (Fin (2 * k)) Empty} (hD : D.IsIsomorphicTo D') (c : Choices D)
    (c' : Choices D') :
    ∃! a, IsClassOf (weightForm σ Φ D c) a ∧ IsClassOf (weightForm σ Φ' D' c') a := by
  obtain ⟨a, ha⟩ := exists_class_weightForm hσ h c
  obtain ⟨a', ha'⟩ := exists_class_weightForm hσ h' c'
  obtain rfl := class_weightForm_unique hσ hD h h' c c' ha ha'
  exact ⟨a, ⟨ha, ha'⟩, fun b hb => (class_weightForm_unique hσ hD h h' c c' hb.1 ha')⟩

/-- A weight system exists on every compact manifold with such a form, and it is the only one. -/
theorem existsUnique_isWeightSystem [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ) : ∃! W, IsWeightSystem σ W := by
  obtain ⟨W, hW⟩ := exists_isWeightSystem_of_ihx hσ fun Γ hΓ hsym {k} D {v w} hvw h c c' c'' =>
    orderedField_ihx hσ hΓ hsym D hvw h c c' c''
  obtain ⟨Φ, hΦ⟩ := exists_isThetaRepresentative (σ := σ) hσ
  refine ⟨W, hW, fun W' hW' => Jacobi.Space.hom_ext fun n D => ?_⟩
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
  obtain ⟨c⟩ := nonempty_choices D
  obtain ⟨a, ha, hWa⟩ := hW k D Φ c hΦ
  obtain ⟨b, hb, hWb⟩ := hW' k D Φ c hΦ
  rw [hWa, hWb, class_weightForm_unique hσ (isIsomorphicTo_refl D) hΦ hΦ c c hb ha]

/-- On a compact manifold some representative is symmetric in its three slots, and permuting the
slots of any representative gives a representative. -/
theorem isThetaRepresentative_symmetric [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ) :
    (∃ Φ', IsThetaRepresentative σ Φ' ∧ IsSymmetricSlot (slotOfForm Φ')) ∧
    (IsThetaRepresentative σ Φ → ∀ p : Equiv.Perm (Fin 3), IsThetaRepresentative σ fun x =>
      ((ContinuousMultilinearMap.domDomCongrₗᵢ ℂ (Coord m) ℂ
          p).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
            ℝ).compContinuousAlternatingMap (Φ x)) := by
  refine ⟨?_, fun h p => h.perm hσ p⟩
  obtain ⟨Γ, hΓ⟩ := exists_isConnectionOneZero (E := Coord m) (X := X)
  obtain ⟨Γ', hΓ', hsym⟩ := exists_symmetric_representative hσ hΓ
  exact ⟨_, isThetaRepresentative_thetaForm hσ hΓ', hsym⟩

/-- A weight system puts a diagram with `2 k` vertices in degree `k` alone, where it is the class
of the form of the diagram for a symmetric representative; with more vertices than half the real
dimension allows it is zero. -/
theorem isWeightSystem_degree [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ j : ℕ, DolbeaultCohomology (Coord m) X (2 * j)}
    (hW : IsWeightSystem σ W) (D : Jacobi.Diagram (Fin (2 * k)) Empty) :
    (∃ Φ' c, IsSymmetricSlot (slotOfForm Φ') ∧
      IsClassOf (weightForm σ Φ' D c) (W (Jacobi.Space.of ℂ (2 * k) D) k)) ∧
    (∀ j ≠ k, W (Jacobi.Space.of ℂ (2 * k) D) j = 0) := by
  classical
  obtain ⟨⟨Φ', hΦ', hsym⟩, -⟩ := isThetaRepresentative_symmetric (Φ := 0) hσ
  obtain ⟨c⟩ := nonempty_choices D
  obtain ⟨a, ha, hWa⟩ := hW k D Φ' c hΦ'
  refine ⟨⟨Φ', c, hsym, ?_⟩, fun j hj => ?_⟩
  · rw [hWa, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    exact ha
  · rw [hWa, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]

end Invariance

/-- A closed form is in general no representative.  No function on the plane with the periods `1`
and `i` has `∂̄` equal to `dz̄`. -/
theorem false_of_periodic_dbar {f : ℂ → ℂ} (hper : ∀ (n k : ℤ) z, f (z + (n + k * I)) = f z)
    (hd : ∀ z, DifferentiableAt ℝ f z ∧
      ∀ v, fderiv ℝ f z v + I * fderiv ℝ f z (I * v) = 2 * (starRingEnd ℂ) v) : False := by
  let g : ℂ → ℂ := fun z => f z - (starRingEnd ℂ) z
  have hg : Differentiable ℂ g := fun z => by
    obtain ⟨hD, hv⟩ := hd z
    have hgR : HasFDerivAt g (fderiv ℝ f z - Complex.conjCLE.toContinuousLinearMap) z :=
      hD.hasFDerivAt.sub Complex.conjCLE.hasFDerivAt
    rw [differentiableAt_complex_iff_differentiableAt_real]
    refine ⟨hgR.differentiableAt, ?_⟩
    rw [hgR.fderiv]
    have h1 := hv 1
    simp at h1
    simp [smul_eq_mul]
    linear_combination (-I) * h1 + fderiv ℝ f z I * Complex.I_sq
  have hgp : ∀ (n k : ℤ) z, g (z + (n + k * I)) = g z - (n - k * I) := fun n k z => by
    simp only [g, hper, map_add, map_mul, map_intCast, Complex.conj_I]
    ring
  have hd' : ∀ (n k : ℤ) z, deriv g (z + (n + k * I)) = deriv g z := fun n k z => by
    rw [← deriv_comp_add_const, show (fun w => g (w + (n + k * I))) = fun w => g w - (n - k * I)
      from funext (hgp n k), deriv_sub_const]
  have hcd : Differentiable ℂ (deriv g) := (hg.contDiff (n := 2)).differentiable_deriv_two
  have hbdd : Bornology.IsBounded (Set.range (deriv g)) := by
    refine ((isCompact_closedBall (0 : ℂ) 2).image hcd.continuous).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨z + ((-⌊z.re⌋ : ℤ) + (-⌊z.im⌋ : ℤ) * I), ?_, hd' _ _ z⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have r := Int.fract_nonneg z.re
    have r' := (Int.fract_lt_one z.re).le
    have i := Int.fract_nonneg z.im
    have i' := (Int.fract_lt_one z.im).le
    rw [Int.fract] at r r' i i'
    simp [add_comm]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have haff : ∀ z, g z = g 0 + deriv g 0 * z := fun z => by
    have hh : Differentiable ℂ fun w => g w - deriv g 0 * w :=
      hg.sub (differentiable_id.const_mul _)
    have hz : ∀ w, deriv (fun w => g w - deriv g 0 * w) w = 0 := fun w => by
      have := ((hg w).hasDerivAt.sub ((hasDerivAt_id w).const_mul (deriv g 0))).deriv
      simpa [Pi.sub_def, hcd.apply_eq_apply_of_bounded hbdd w 0] using this
    have := is_const_of_deriv_eq_zero hh hz z 0
    simp at this
    linear_combination this
  have h1 := hgp 1 0 0
  have hI := hgp 0 1 0
  simp [haff 1] at h1
  simp [haff I] at hI
  have : (2 : ℂ) = 0 := by linear_combination h1 - hI
  exact two_ne_zero this

/-- On the torus `ℂ² / ℤ[i]²` the constant closed form `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³`, which represents
`Θ` on the plane, does not: it is not `∂̄` of a tensor field. -/
theorem not_isThetaRepresentative_torus :
    ¬ IsThetaRepresentative (X := TwoTorus) (fun _ => detForm)
      (show (x : TwoTorus) → C2 [⋀^Fin 1]→L[ℝ] CovariantTensor C2 3 from fun _ => cubes) := by
  intro h
  have hσ := (TwoTorus.isHolomorphicSymplecticForm_const (s := detForm) nondegenerate_detForm).1
  have h0 : IsThetaRepresentative (fun _ : TwoTorus => detForm) 0 :=
    TwoTorus.thetaForm_zero detForm ▸
      isThetaRepresentative_thetaForm hσ TwoTorus.isConnectionOneZero_zero
  obtain ⟨ψ, hψ, hd⟩ := h0.exists_primitive hσ h
  let e : Fin 3 → C2 := fun _ => EuclideanSpace.single 0 1
  let S : ℂ →L[ℂ] C2 := (1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  let f : ℂ → ℂ := fun z => ψ (TwoTorus.proj (S z)) e
  have hper : ∀ (n k : ℤ) z, f (z + (n + k * I)) = f z := fun n k z => by
    refine congrArg (fun q => ψ q e) (funext fun i => ?_)
    fin_cases i
    · refine Prod.ext ?_ ?_
      · simp [S, TwoTorus.proj]
      · simp [S, TwoTorus.proj]
    · simp [S, TwoTorus.proj]
  refine false_of_periodic_dbar hper fun z => ?_
  let x := TwoTorus.proj (S z)
  let c := extChartAt 𝓘(ℂ, C2) x x
  have hc : TwoTorus.proj c = x := by
    rw [← TwoTorus.extChartAt_symm_apply x]
    exact (extChartAt 𝓘(ℂ, C2) x).left_inv (mem_extChartAt_source x)
  have hread : ∀ w ∈ (extChartAt 𝓘(ℂ, C2) x).target,
      tensorFieldInChart x ψ w = ψ (TwoTorus.proj w) := fun w hw => by
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [tensorFieldInChart_apply]
    erw [funext fun i => TwoTorus.tangentCoordChange_eq (mem_chartOverlap_self hw) (v i)]
    rw [TwoTorus.extChartAt_symm_apply]
  let F : C2 → ℂ := fun w => ψ (TwoTorus.proj w) e
  let L : CovariantTensor C2 3 →L[ℂ] ℂ := ContinuousMultilinearMap.apply ℂ (fun _ => C2) ℂ e
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, C2)) x).mem_nhds (mem_extChartAt_target x)
  have hT : HasFDerivAt (fun w => L (tensorFieldInChart x ψ w))
      ((L.restrictScalars ℝ).comp (fderiv ℝ (tensorFieldInChart x ψ) c)) c :=
    (L.restrictScalars ℝ).hasFDerivAt.comp c
      (((hψ x).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hF : HasFDerivAt F ((L.restrictScalars ℝ).comp (fderiv ℝ (tensorFieldInChart x ψ) c)) c :=
    hT.congr_of_eventuallyEq (Filter.eventually_of_mem hn fun w hw => by
      show ψ (TwoTorus.proj w) e = L (tensorFieldInChart x ψ w)
      rw [hread w hw]; rfl)
  have hf : f = fun w => F (S w + (c - S z)) := funext fun w =>
    congrArg (fun q => ψ q e) (TwoTorus.proj_translate hc.symm (S w)).symm
  have hfd : HasFDerivAt f (((L.restrictScalars ℝ).comp
      (fderiv ℝ (tensorFieldInChart x ψ) c)).comp (S.restrictScalars ℝ)) z := by
    rw [hf]
    refine HasFDerivAt.comp (f := fun w => S w + (c - S z)) (g := F) z ?_
      ((S.restrictScalars ℝ).hasFDerivAt.add_const (c - S z))
    simpa using hF
  refine ⟨hfd.differentiableAt, fun v => ?_⟩
  have hv := congrArg L (DFunLike.congr_fun (hd x) (S v))
  rw [hfd.fderiv]
  have hS : S (I * v) = I • S v := by rw [← smul_eq_mul, map_smul]
  have hcubes : L (slotOfForm (X := TwoTorus) (r := 3)
        (show (x : TwoTorus) → C2 [⋀^Fin 1]→L[ℝ] CovariantTensor C2 3 from fun _ => cubes) x (S v)) -
      L (slotOfForm (X := TwoTorus) (r := 3) 0 x (S v)) = (starRingEnd ℂ) v := by
    show cubes (fun _ => S v) e - (0 : ℂ) = _
    simp [cubes, cube, S, e]
  rw [sub_apply, map_sub, hcubes] at hv
  rw [dbarAt_apply] at hv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hS]
  rw [hv]
  simp [L, c]
  ring

/-- On a compact complex torus of dimension two there is exactly one weight system of `dz₁ ∧ dz₂`;
the zero form represents `Θ`, every diagram with vertices goes to zero and the empty one to a
nonzero class. -/
theorem isWeightSystem_torus :
    ∃! W, IsWeightSystem (Y := TwoTorus) (fun _ => detForm) W ∧
      (∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * (k + 1))) Empty),
        W (Jacobi.Space.of ℂ (2 * (k + 1)) D) = 0) ∧ W 1 ≠ 0 := by
  have hs := nondegenerate_detForm
  obtain ⟨W, hW, hW0⟩ := TwoTorus.weightSystem hs
  exact ⟨W, ⟨hW, hW0, TwoTorus.weightSystem_one_ne_zero hs hW⟩, fun W' hW' =>
    (existsUnique_isWeightSystem (TwoTorus.isHolomorphicSymplecticForm_const hs).1).unique hW'.1 hW⟩

end

end RozanskyWitten.WeightSystemSanity
