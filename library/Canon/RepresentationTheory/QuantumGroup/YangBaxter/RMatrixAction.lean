import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic

noncomputable section

open TensorProduct

namespace QuantumGroup.TensorLeg

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The leg `X₁₂ = X ⊗ id` of an operator `X` of `V ⊗ V` on `V ⊗ (V ⊗ V)` (through the
associator).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def leg12 (X : Module.End K (V ⊗[K] V)) : Module.End K (V ⊗[K] (V ⊗[K] V)) :=
  (TensorProduct.assoc K V V V).conj (X.rTensor V)

/-- The leg `X₂₃ = id ⊗ X` of an operator `X` of `V ⊗ V` on `V ⊗ (V ⊗ V)`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def leg23 (X : Module.End K (V ⊗[K] V)) : Module.End K (V ⊗[K] (V ⊗[K] V)) :=
  X.lTensor V

/-- The leg `X₁₃` of an operator `X` of `V ⊗ V` on `V ⊗ (V ⊗ V)`: `X₁₂` conjugated by the flip of
the last two factors, so that `(f ⊗ g)₁₃ = f ⊗ id ⊗ g`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def leg13 (X : Module.End K (V ⊗[K] V)) : Module.End K (V ⊗[K] (V ⊗[K] V)) :=
  leg23 (TensorProduct.comm K V V).toLinearMap * leg12 X *
    leg23 (TensorProduct.comm K V V).toLinearMap

/-- `X₁₂ (u ⊗ (v ⊗ w)) = assoc (X (u ⊗ v) ⊗ w)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem leg12_tmul (X : Module.End K (V ⊗[K] V)) (u v w : V) :
    leg12 X (u ⊗ₜ (v ⊗ₜ w)) = TensorProduct.assoc K V V V (X (u ⊗ₜ v) ⊗ₜ w) := by
  simp [leg12, LinearEquiv.conj_apply]

/-- `X₂₃ (u ⊗ (v ⊗ w)) = u ⊗ X (v ⊗ w)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem leg23_tmul (X : Module.End K (V ⊗[K] V)) (u v w : V) :
    leg23 X (u ⊗ₜ (v ⊗ₜ w)) = u ⊗ₜ X (v ⊗ₜ w) := by
  simp [leg23]

/-- `(f ⊗ g)₁₃ (u ⊗ (v ⊗ w)) = f u ⊗ (v ⊗ g w)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem leg13_map_tmul (f g : Module.End K V) (u v w : V) :
    leg13 (TensorProduct.map f g) (u ⊗ₜ (v ⊗ₜ w)) = f u ⊗ₜ (v ⊗ₜ g w) := by
  simp [leg13, leg12, leg23, LinearEquiv.conj_apply]

/-- `X₁₂` is multiplicative in `X`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem leg12_mul (X Y : Module.End K (V ⊗[K] V)) : leg12 (X * Y) = leg12 X * leg12 Y := by
  ext x
  simp [leg12, LinearEquiv.conj_apply, LinearMap.rTensor_mul]

/-- `X₂₃` is multiplicative in `X`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem leg23_mul (X Y : Module.End K (V ⊗[K] V)) : leg23 (X * Y) = leg23 X * leg23 Y :=
  LinearMap.lTensor_mul V X Y

/-- The flips `s₁₂ = P₁₂`, `s₂₃ = P₂₃` are involutions and satisfy the braid relation
`s₁₂ s₂₃ s₁₂ = s₂₃ s₁₂ s₂₃`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem flip_relations :
    leg12 (TensorProduct.comm K V V).toLinearMap * leg12 (TensorProduct.comm K V V).toLinearMap =
        1 ∧
      leg23 (TensorProduct.comm K V V).toLinearMap *
          leg23 (TensorProduct.comm K V V).toLinearMap = 1 ∧
      leg12 (TensorProduct.comm K V V).toLinearMap *
          leg23 (TensorProduct.comm K V V).toLinearMap *
          leg12 (TensorProduct.comm K V V).toLinearMap =
        leg23 (TensorProduct.comm K V V).toLinearMap *
          leg12 (TensorProduct.comm K V V).toLinearMap *
          leg23 (TensorProduct.comm K V V).toLinearMap := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine TensorProduct.ext' fun u t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [leg12_tmul, leg23_tmul]
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht]

/-- `P₁₂ P₂₃ (assoc (t ⊗ v)) = v ⊗ t` for `t ∈ V ⊗ V`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem flip_flip_assoc (t : V ⊗[K] V) (v : V) :
    leg12 (TensorProduct.comm K V V).toLinearMap (leg23 (TensorProduct.comm K V V).toLinearMap
      (TensorProduct.assoc K V V V (t ⊗ₜ v))) = v ⊗ₜ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [leg12_tmul, leg23_tmul]
  | add s t hs ht => simp only [add_tmul, map_add, hs, ht, tmul_add]

/-- `P₂₃ (assoc (t ⊗ u)) = P₁₂ (u ⊗ t)` for `t ∈ V ⊗ V`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem flip_assoc (t : V ⊗[K] V) (u : V) :
    leg23 (TensorProduct.comm K V V).toLinearMap (TensorProduct.assoc K V V V (t ⊗ₜ u)) =
      leg12 (TensorProduct.comm K V V).toLinearMap (u ⊗ₜ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [leg12_tmul, leg23_tmul]
  | add s t hs ht => simp only [add_tmul, map_add, hs, ht, tmul_add]

/-- The legs move past the flips: `X₂₃ P₁₂ = P₁₂ X₁₃` and `X₁₃ P₁₂ = P₁₂ X₂₃`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem legs_flip12 (X : Module.End K (V ⊗[K] V)) :
    leg23 X * leg12 (TensorProduct.comm K V V).toLinearMap =
        leg12 (TensorProduct.comm K V V).toLinearMap * leg13 X ∧
      leg13 X * leg12 (TensorProduct.comm K V V).toLinearMap =
        leg12 (TensorProduct.comm K V V).toLinearMap * leg23 X := by
  constructor
  · refine TensorProduct.ext' fun u t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      simp only [Module.End.mul_apply, leg13, leg12_tmul, leg23_tmul]
      simp [leg12_tmul, leg23_tmul, flip_flip_assoc]
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
  · refine TensorProduct.ext' fun u t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      simp only [Module.End.mul_apply, leg13, leg12_tmul, leg23_tmul]
      simp [leg12_tmul, leg23_tmul, flip_assoc]
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht]

/-- In a monoid: for involutions `s`, `t` with `sts = tst`, and `a`, `b = tat`, `c` with
`cs = sb`, `bs = sc`, the braid relation `(sa)(tc)(sa) = (tc)(sa)(tc)` holds iff `abc = cba`.
The algebra behind `yangBaxter_iff_qybe` (`s = P₁₂`, `t = P₂₃`, `a, b, c = X₁₂, X₁₃, X₂₃`).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braid_iff_of_flips {M : Type*} [Monoid M] {s t a b c : M} (hs : s * s = 1)
    (ht : t * t = 1) (hst : s * t * s = t * s * t) (hb : b = t * a * t) (hcs : c * s = s * b)
    (hbs : b * s = s * c) :
    s * a * (t * c) * (s * a) = t * c * (s * a) * (t * c) ↔ a * b * c = c * b * a := by
  have hs' : ∀ Y, s * (s * Y) = Y := fun Y => by rw [← mul_assoc, hs, one_mul]
  have ht' : ∀ Y, t * (t * Y) = Y := fun Y => by rw [← mul_assoc, ht, one_mul]
  have hA : ∀ Y, a * (t * Y) = t * (b * Y) := fun Y => by
    rw [hb]; simp only [mul_assoc, ht']
  have hD : ∀ Y, b * (t * Y) = t * (a * Y) := fun Y => by
    rw [hb]; simp only [mul_assoc, ht']
  have hB : ∀ Y, c * (s * Y) = s * (b * Y) := fun Y => by
    rw [← mul_assoc, hcs, mul_assoc]
  have hC : ∀ Y, b * (s * Y) = s * (c * Y) := fun Y => by
    rw [← mul_assoc, hbs, mul_assoc]
  have hP : ∀ Y, t * (s * (t * Y)) = s * (t * (s * Y)) := fun Y => by
    simp only [← mul_assoc, hst]
  have hL : s * a * (t * c) * (s * a) = s * (t * (s * (c * (b * a)))) := by
    simp only [mul_assoc]
    rw [hA, hB, hC]
  have hR : t * c * (s * a) * (t * c) = s * (t * (s * (a * (b * c)))) := by
    simp only [mul_assoc]
    rw [hB, hA, hD, hP]
  rw [hL, hR]
  constructor
  · intro h
    have h' := congrArg (fun T => s * (t * (s * T))) h
    simp only [hs', ht'] at h'
    simp only [mul_assoc]
    exact h'.symm
  · intro h
    simp only [mul_assoc] at h
    rw [h]

/-- The braid relation for the composite of the flip `V ⊗ V → V ⊗ V` with `X` is equivalent to
the quantum Yang–Baxter equation `X₁₂ X₁₃ X₂₃ = X₂₃ X₁₃ X₁₂` for `X`; on the left, the
Yang–Baxter equation in the form of the field `EnhancedYangBaxterOperator.yangBaxter`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem yangBaxter_iff_qybe (X : Module.End K (V ⊗[K] V)) :
    (TensorProduct.assoc K V V V).conj
          (((TensorProduct.comm K V V).toLinearMap * X).rTensor V) *
        ((TensorProduct.comm K V V).toLinearMap * X).lTensor V *
        (TensorProduct.assoc K V V V).conj
          (((TensorProduct.comm K V V).toLinearMap * X).rTensor V) =
      ((TensorProduct.comm K V V).toLinearMap * X).lTensor V *
        (TensorProduct.assoc K V V V).conj
          (((TensorProduct.comm K V V).toLinearMap * X).rTensor V) *
        ((TensorProduct.comm K V V).toLinearMap * X).lTensor V ↔
      leg12 X * leg13 X * leg23 X = leg23 X * leg13 X * leg12 X := by
  obtain ⟨h11, h22, hbr⟩ := flip_relations (K := K) (V := V)
  obtain ⟨hB, hC⟩ := legs_flip12 X
  have h := braid_iff_of_flips h11 h22 hbr rfl hB hC
  rw [← leg12_mul, ← leg23_mul] at h
  exact h

end QuantumGroup.TensorLeg

namespace QuantumGroup

open TensorLeg

variable {K U V : Type*} [Field K] [Ring U] [Bialgebra K U] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The action `Δ_V(u) = (ρ ⊗ ρ)(Δ u)` of `u ∈ U` on `V ⊗ V`, the operator with which the
braiding of an R-matrix action commutes.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def comulAction (ρ : U →ₐ[K] Module.End K V) (u : U) : Module.End K (V ⊗[K] V) :=
  homTensorHomEquiv K V V V V (TensorProduct.map ρ.toLinearMap ρ.toLinearMap (Coalgebra.comul u))

/-- `(ρ ⊗ ρ)(Δ^{op} u) = P Δ_V(u) P`, `P` the flip of `V ⊗ V`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem comulOp_eq (ρ : U →ₐ[K] Module.End K V) (u : U) :
    homTensorHomEquiv K V V V V (TensorProduct.map ρ.toLinearMap ρ.toLinearMap
        (TensorProduct.comm K U U (Coalgebra.comul u))) =
      (TensorProduct.comm K V V).toLinearMap * comulAction ρ u *
        (TensorProduct.comm K V V).toLinearMap := by
  unfold comulAction
  induction Coalgebra.comul (R := K) u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext' fun x y => ?_
    simp [homTensorHomEquiv_apply]
  | add s t hs ht => simp only [map_add, hs, ht, mul_add, add_mul]

/-- A group-like `g` acts on `V ⊗ V` by `ρ g ⊗ ρ g`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem comulAction_of_isGroupLikeElem (ρ : U →ₐ[K] Module.End K V) {g : U}
    (hg : IsGroupLikeElem K g) : comulAction ρ g = TensorProduct.map (ρ g) (ρ g) := by
  simp [comulAction, hg.comul_eq_tmul_self, homTensorHomEquiv_apply]

end QuantumGroup

namespace QuantumGroup

open TensorLeg

variable {K U V : Type*} [Field K] [Ring U] [HopfAlgebra K U] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The algebra flip agrees with the linear flip.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem algComm_apply (x : U ⊗[K] U) :
    Algebra.TensorProduct.comm K U U x = TensorProduct.comm K U U x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The quantum Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` in `(U ⊗ U) ⊗ U` for a
quasitriangular `R` (Drinfeld's argument from `Δ^{op}(h) R = R Δ(h)` and `(Δ ⊗ id)(R) = R₁₃ R₂₃`).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem qybe_of_isQuasitriangular {R : U ⊗[K] U} (hR : HopfAlgebra.IsQuasitriangular R) :
    Algebra.TensorProduct.includeLeft (S := K) R *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := K)) (AlgHom.id K U) R *
        Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id K U) R =
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id K U) R *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := K)) (AlgHom.id K U) R *
        Algebra.TensorProduct.includeLeft (S := K) R := by
  set T := Algebra.TensorProduct.map (Algebra.TensorProduct.comm K U U).toAlgHom (AlgHom.id K U)
  have hL : ∀ t : U ⊗[K] U,
      Algebra.TensorProduct.includeLeft (S := K) R *
          Algebra.TensorProduct.map (Bialgebra.comulAlgHom K U) (AlgHom.id K U) t =
        T (Algebra.TensorProduct.map (Bialgebra.comulAlgHom K U) (AlgHom.id K U) t) *
          Algebra.TensorProduct.includeLeft (S := K) R := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [T, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, AlgHom.id_apply,
        Bialgebra.comulAlgHom_apply]
      have h := hR.comul_op a
      rw [← algComm_apply] at h
      exact congrArg (· ⊗ₜ[K] b) h.symm
    | add s t hs ht => simp only [map_add, mul_add, add_mul, hs, ht]
  have h13 : ∀ t : U ⊗[K] U,
      T (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := K)) (AlgHom.id K U)
        t) = Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id K U) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [T]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h23 : ∀ t : U ⊗[K] U,
      T (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id K U) t) =
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := K)) (AlgHom.id K U)
          t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [T]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [mul_assoc, ← hR.comul_left, hL, hR.comul_left, map_mul, h13, h23]

/-- The image `(ρ ⊗ ρ)(t)` as an operator of `V ⊗ V` is the algebra map
`endTensorEndAlgHom ∘ (ρ ⊗ ρ)` at `t`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem homTensorHomEquiv_map_eq (ρ : U →ₐ[K] Module.End K V) (t : U ⊗[K] U) :
    homTensorHomEquiv K V V V V (TensorProduct.map ρ.toLinearMap ρ.toLinearMap t) =
      (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ ρ) :
        U ⊗[K] U →ₐ[K] Module.End K (V ⊗[K] V)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, homTensorHomEquiv_apply, homTensorHomMap_apply,
      AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The action `(ρ ⊗ ρ)(R)` on `V ⊗ V` of a universal R-matrix `R ∈ U ⊗ U` of the Hopf algebra
`U` in a finite-dimensional representation `ρ`. Its Yang–Baxter and intertwining properties are
derived from the quasitriangularity of `R`, none is assumed. For `U_q(g)` at generic `q` no such `R`
lies in the algebraic tensor square, so that case is outside this definition. -/
def rMatrixEquiv (ρ : U →ₐ[K] Module.End K V) {R : U ⊗[K] U}
    (hR : HopfAlgebra.IsQuasitriangular R) : V ⊗[K] V ≃ₗ[K] V ⊗[K] V :=
  LinearMap.GeneralLinearGroup.toLinearEquiv
    (hR.isUnit.map (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ ρ) :
      U ⊗[K] U →ₐ[K] Module.End K (V ⊗[K] V))).unit

/-- `(ρ ⊗ ρ)(R)` carries the action of `Δ u` to that of `Δ^{op} u`. -/
theorem rMatrixEquiv_intertwines (ρ : U →ₐ[K] Module.End K V) {R : U ⊗[K] U}
    (hR : HopfAlgebra.IsQuasitriangular R) (u : U) :
    (rMatrixEquiv ρ hR).toLinearMap * comulAction ρ u =
      homTensorHomEquiv K V V V V (TensorProduct.map ρ.toLinearMap ρ.toLinearMap
        (TensorProduct.comm K U U (Coalgebra.comul u))) * (rMatrixEquiv ρ hR).toLinearMap := by
  change (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ ρ) :
      U ⊗[K] U →ₐ[K] Module.End K (V ⊗[K] V)) R * comulAction ρ u = _ *
    (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ ρ) :
      U ⊗[K] U →ₐ[K] Module.End K (V ⊗[K] V)) R
  rw [comulAction, homTensorHomEquiv_map_eq, homTensorHomEquiv_map_eq, ← map_mul, ← map_mul,
    hR.comul_op u]

/-- The quantum Yang–Baxter equation `X₁₂ X₁₃ X₂₃ = X₂₃ X₁₃ X₁₂` for `X = (ρ ⊗ ρ)(R)`. -/
theorem rMatrixEquiv_qybe (ρ : U →ₐ[K] Module.End K V) {R : U ⊗[K] U}
    (hR : HopfAlgebra.IsQuasitriangular R) :
    leg12 (rMatrixEquiv ρ hR).toLinearMap * leg13 (rMatrixEquiv ρ hR).toLinearMap *
        leg23 (rMatrixEquiv ρ hR).toLinearMap =
      leg23 (rMatrixEquiv ρ hR).toLinearMap * leg13 (rMatrixEquiv ρ hR).toLinearMap *
        leg12 (rMatrixEquiv ρ hR).toLinearMap := by
  set Ψ : U ⊗[K] U →ₐ[K] Module.End K (V ⊗[K] V) :=
    Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ ρ)
  set Φ : (U ⊗[K] U) ⊗[K] U →ₐ[K] Module.End K ((V ⊗[K] V) ⊗[K] V) :=
    Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map Ψ ρ)
  set e := TensorProduct.assoc K V V V
  have hX : (LinearMap.GeneralLinearGroup.toLinearEquiv (hR.isUnit.map Ψ).unit).toLinearMap =
      Ψ R := rfl
  rw [rMatrixEquiv, hX]
  have hconj : ∀ f g : Module.End K ((V ⊗[K] V) ⊗[K] V),
      e.conj (f * g) = e.conj f * e.conj g := by
    intro f g
    ext x
    simp [LinearEquiv.conj_apply]
  have h12 : e.conj (Φ (Algebra.TensorProduct.includeLeft (S := K) R)) = leg12 (Ψ R) := by
    simp only [Φ, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.map_tmul, map_one, Module.endTensorEndAlgHom_apply]
    rfl
  have h23 : ∀ t : U ⊗[K] U, e.conj (Φ (Algebra.TensorProduct.map
      Algebra.TensorProduct.includeRight (AlgHom.id K U) t)) = leg23 (Ψ t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [leg23]
    | tmul a b =>
      refine TensorProduct.ext' fun u s => ?_
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul v w =>
        simp [Φ, Ψ, e, leg23, LinearEquiv.conj_apply, Module.endTensorEndAlgHom_apply,
          TensorProduct.AlgebraTensorModule.map_tmul]
      | add s s' hs hs' => simp only [tmul_add, map_add, hs, hs']
    | add s t hs ht => simp only [map_add, hs, ht, leg23, LinearMap.lTensor_add]
  have h13 : ∀ t : U ⊗[K] U, e.conj (Φ (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeLeft (S := K)) (AlgHom.id K U) t)) = leg13 (Ψ t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [leg13, leg12]
    | tmul a b =>
      refine TensorProduct.ext' fun u s => ?_
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul v w =>
        have hΨ : Ψ (a ⊗ₜ b) = TensorProduct.map (ρ a) (ρ b) := by
          refine TensorProduct.ext' fun x y => ?_
          simp [Ψ, Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]
        rw [hΨ, leg13_map_tmul]
        simp [Φ, Ψ, e, LinearEquiv.conj_apply, Module.endTensorEndAlgHom_apply,
          TensorProduct.AlgebraTensorModule.map_tmul]
      | add s s' hs hs' => simp only [tmul_add, map_add, hs, hs']
    | add s t hs ht =>
      simp only [map_add, hs, ht, leg13, leg12, LinearMap.rTensor_add, mul_add, add_mul]
  have key := congrArg (fun x => e.conj (Φ x)) (qybe_of_isQuasitriangular hR)
  simp only [map_mul, hconj, h12, h13, h23] at key
  exact key

/-- The braiding `P ∘ (ρ ⊗ ρ)(R)`, `P` the flip. -/
def rMatrixBraiding (ρ : U →ₐ[K] Module.End K V) {R : U ⊗[K] U}
    (hR : HopfAlgebra.IsQuasitriangular R) : V ⊗[K] V ≃ₗ[K] V ⊗[K] V :=
  (rMatrixEquiv ρ hR).trans (TensorProduct.comm K V V)

/-- The braiding commutes with the action of `U` on `V ⊗ V`. -/
theorem rMatrixBraiding_commute_comul (ρ : U →ₐ[K] Module.End K V) {R : U ⊗[K] U}
    (hR : HopfAlgebra.IsQuasitriangular R) (u : U) :
    Commute (rMatrixBraiding ρ hR).toLinearMap (comulAction ρ u) := by
  have hPP : (TensorProduct.comm K V V).toLinearMap * (TensorProduct.comm K V V).toLinearMap =
      (1 : Module.End K (V ⊗[K] V)) := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  show (TensorProduct.comm K V V).toLinearMap * (rMatrixEquiv ρ hR).toLinearMap * _ =
    _ * ((TensorProduct.comm K V V).toLinearMap * (rMatrixEquiv ρ hR).toLinearMap)
  rw [mul_assoc, rMatrixEquiv_intertwines ρ hR u, comulOp_eq, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, hPP, one_mul, mul_assoc]

/-- The braiding satisfies the braid relation on `V ⊗ (V ⊗ V)`. -/
theorem rMatrixBraiding_yangBaxter (ρ : U →ₐ[K] Module.End K V) {R : U ⊗[K] U}
    (hR : HopfAlgebra.IsQuasitriangular R) :
    (TensorProduct.assoc K V V V).conj ((rMatrixBraiding ρ hR).toLinearMap.rTensor V) *
        (rMatrixBraiding ρ hR).toLinearMap.lTensor V *
        (TensorProduct.assoc K V V V).conj ((rMatrixBraiding ρ hR).toLinearMap.rTensor V) =
      (rMatrixBraiding ρ hR).toLinearMap.lTensor V *
        (TensorProduct.assoc K V V V).conj ((rMatrixBraiding ρ hR).toLinearMap.rTensor V) *
        (rMatrixBraiding ρ hR).toLinearMap.lTensor V :=
  (yangBaxter_iff_qybe (rMatrixEquiv ρ hR).toLinearMap).2 (rMatrixEquiv_qybe ρ hR)

/-- The braiding commutes with `μ ⊗ μ` when `μ = ρ g` for a group-like `g`. -/
theorem rMatrixBraiding_commute_groupLike (ρ : U →ₐ[K] Module.End K V) {R : U ⊗[K] U}
    (hR : HopfAlgebra.IsQuasitriangular R) {g : U} (hg : IsGroupLikeElem K g) (μ : V ≃ₗ[K] V)
    (hμ : μ.toLinearMap = ρ g) :
    Commute (rMatrixBraiding ρ hR).toLinearMap
      (TensorProduct.map μ.toLinearMap μ.toLinearMap) := by
  rw [hμ, ← comulAction_of_isGroupLikeElem ρ hg]
  exact rMatrixBraiding_commute_comul ρ hR g

end QuantumGroup
