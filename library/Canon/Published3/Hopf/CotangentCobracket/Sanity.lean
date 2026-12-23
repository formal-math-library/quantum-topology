import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Published3.Hopf.CotangentCobracket
import Canon.Published3.Poisson.CotangentLieAlgebra
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for the Lie cobracket of an affine group

* Its transpose is the bracket of tangent vectors, which determines it.
* It obeys the co-Jacobi identity, and for a Poisson algebraic group the cotangent Lie algebra at
  the unit becomes a Lie bialgebra.
* It vanishes for a commutative group; on `SL_n` it is the transpose of the commutator of matrices.
-/

namespace Published3.CotangentCobracketSanity

open Coalgebra HopfAlgebra TensorProduct

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The cobracket of the differential of any function, also of one that does not vanish at the
unit. -/
theorem apply_unitDifferential_eq (f : H) :
    cotangentCobracket k H (unitDifferential k H f) =
      TensorProduct.map (unitDifferential k H) (unitDifferential k H) (comul f) -
        TensorProduct.comm k _ _
          (TensorProduct.map (unitDifferential k H) (unitDifferential k H) (comul f)) := by
  have h1 : unitDifferential k H 1 = 0 := by
    have h := unitDifferential_mul k H 1 1
    rw [mul_one, map_one (Bialgebra.counitAlgHom k H), one_smul] at h
    exact left_eq_add.1 h
  have h2 : TensorProduct.map (unitDifferential k H) (unitDifferential k H)
      (comul (f - algebraMap k H (counit f))) =
        TensorProduct.map (unitDifferential k H) (unitDifferential k H) (comul f) := by
    rw [map_sub, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one, map_smul,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul, h1, zero_tmul, smul_zero, sub_zero]
  rw [← h2]
  rfl

/-- The cobracket in terms of the summands of the comultiplication. -/
theorem apply_unitDifferential {ι : Type*} (s : Finset ι) (a b : ι → H) (f : H)
    (hf : comul (R := k) f = ∑ i ∈ s, a i ⊗ₜ b i) :
    cotangentCobracket k H (unitDifferential k H f) =
      ∑ i ∈ s, (unitDifferential k H (a i) ⊗ₜ unitDifferential k H (b i) -
        unitDifferential k H (b i) ⊗ₜ unitDifferential k H (a i)) := by
  rw [apply_unitDifferential_eq]
  simp [hf, Finset.sum_sub_distrib]

/-- Every covector at the unit is a differential. -/
theorem unitDifferential_surjective : Function.Surjective (unitDifferential k H) := fun v => by
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ v
  refine ⟨f, congrArg _ (Subtype.ext ?_)⟩
  change (f : H) - algebraMap k H (Bialgebra.counitAlgHom k H f) = f
  rw [(RingHom.mem_ker).1 f.2, map_zero, sub_zero]

/-- A linear form on the cotangent space is a tangent vector. -/
theorem exists_pointDerivation (u : UnitCotangent k H →ₗ[k] k) :
    ∃ ξ : PointDerivation k H, ∀ f, PointDerivation.toForm k H ξ f = u (unitDifferential k H f) :=
  ⟨PointDerivation.mk (u ∘ₗ unitDifferential k H) fun f g => by
    simp [unitDifferential_mul, mul_comm], fun _ => rfl⟩

/-- **The transpose of the cobracket is the bracket** of tangent vectors. -/
theorem pairing_eq_lie (ξ η : PointDerivation k H) (u v : UnitCotangent k H →ₗ[k] k)
    (hu : ∀ f, PointDerivation.toForm k H ξ f = u (unitDifferential k H f))
    (hv : ∀ f, PointDerivation.toForm k H η f = v (unitDifferential k H f)) (f : H) :
    LinearMap.mul' k k (TensorProduct.map u v (cotangentCobracket k H (unitDifferential k H f))) =
      PointDerivation.toForm k H ⁅ξ, η⁆ f := by
  have h1 : ∀ X : H ⊗[k] H, LinearMap.mul' k k (TensorProduct.map u v
      (TensorProduct.map (unitDifferential k H) (unitDifferential k H) X)) =
        LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k H ξ)
          (PointDerivation.toForm k H η) X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul a b => simp [hu, hv]
  have h2 : ∀ X : H ⊗[k] H, LinearMap.mul' k k (TensorProduct.map u v (TensorProduct.comm k _ _
      (TensorProduct.map (unitDifferential k H) (unitDifferential k H) X))) =
        LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k H η)
          (PointDerivation.toForm k H ξ) X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul a b => simp [hu, hv, mul_comm]
  rw [apply_unitDifferential_eq, map_sub, map_sub]
  exact congrArg₂ (· - ·) (h1 (comul f)) (h2 (comul f))

/-- **For a commutative group** the cobracket vanishes. -/
theorem eq_zero_of_isCocomm [IsCocomm k H] : cotangentCobracket k H = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := unitDifferential_surjective x
  have h : ∀ X : H ⊗[k] H, TensorProduct.comm k _ _
      (TensorProduct.map (unitDifferential k H) (unitDifferential k H) X) =
        TensorProduct.map (unitDifferential k H) (unitDifferential k H)
          (TensorProduct.comm k H H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul a b => simp
  rw [apply_unitDifferential_eq, h]
  simp

/-- On **the special linear group** the cobracket of an entry is the skew part of its row by column
product. -/
theorem specialLinear_entry {n : ℕ} (i j : Fin n) :
    cotangentCobracket k _ (unitDifferential k _ (SpecialLinearFunctions.entry k n i j)) =
      ∑ l, (unitDifferential k _ (SpecialLinearFunctions.entry k n i l) ⊗ₜ
          unitDifferential k _ (SpecialLinearFunctions.entry k n l j) -
        unitDifferential k _ (SpecialLinearFunctions.entry k n l j) ⊗ₜ
          unitDifferential k _ (SpecialLinearFunctions.entry k n i l)) :=
  apply_unitDifferential _ _ _ _ (SpecialLinearFunctions.comulAlg_entry k n i j)

/-- **Co-Jacobi identity**: with the cobracket the cotangent space is a Lie coalgebra. -/
theorem coJacobi :
    (cotangentCobracket k H).lTensor _ ∘ₗ cotangentCobracket k H =
      (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
          (cotangentCobracket k H).rTensor _ ∘ₗ cotangentCobracket k H +
        (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
          (TensorProduct.comm k _ _).toLinearMap.rTensor _ ∘ₗ
            (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
              (cotangentCobracket k H).lTensor _ ∘ₗ cotangentCobracket k H := by
  set V := UnitCotangent k H
  set δ := cotangentCobracket k H
  let br : (V →ₗ[k] k) → (V →ₗ[k] k) → V →ₗ[k] k := fun u v =>
    LinearMap.mul' k k ∘ₗ TensorProduct.map u v ∘ₗ δ
  have hbr : ∀ (ξ η : PointDerivation k H) (u v : V →ₗ[k] k),
      (∀ f, PointDerivation.toForm k H ξ f = u (unitDifferential k H f)) →
        (∀ f, PointDerivation.toForm k H η f = v (unitDifferential k H f)) →
          ∀ f, PointDerivation.toForm k H ⁅ξ, η⁆ f = br u v (unitDifferential k H f) :=
    fun ξ η u v hu hv f => (pairing_eq_lie ξ η u v hu hv f).symm
  have hjac : ∀ u v w x, br u (br v w) x = br (br u v) w x + br v (br u w) x := fun u v w x => by
    obtain ⟨f, rfl⟩ := unitDifferential_surjective x
    obtain ⟨ξ, hξ⟩ := exists_pointDerivation u
    obtain ⟨η, hη⟩ := exists_pointDerivation v
    obtain ⟨ζ, hζ⟩ := exists_pointDerivation w
    rw [← hbr _ _ _ _ hξ (hbr _ _ _ _ hη hζ), ← hbr _ _ _ _ (hbr _ _ _ _ hξ hη) hζ,
      ← hbr _ _ _ _ hη (hbr _ _ _ _ hξ hζ), leibniz_lie, map_add, LinearMap.add_apply]
  let F : (V →ₗ[k] k) → (V →ₗ[k] k) → (V →ₗ[k] k) → V ⊗[k] (V ⊗[k] V) →ₗ[k] k := fun u v w =>
    LinearMap.mul' k k ∘ₗ TensorProduct.map u (LinearMap.mul' k k ∘ₗ TensorProduct.map v w)
  have h1 : ∀ u v w, F u v w ∘ₗ δ.lTensor V =
      LinearMap.mul' k k ∘ₗ TensorProduct.map u (br v w) := fun u v w =>
    TensorProduct.ext' fun a b => rfl
  have h2 : ∀ u v w, F u v w ∘ₗ (TensorProduct.assoc k V V V).toLinearMap ∘ₗ δ.rTensor V =
      LinearMap.mul' k k ∘ₗ TensorProduct.map (br u v) w := fun u v w =>
    TensorProduct.ext' fun a b => by
      have e : ∀ X : V ⊗[k] V, F u v w (TensorProduct.assoc k V V V (X ⊗ₜ b)) =
          LinearMap.mul' k k (TensorProduct.map u v X) * w b := fun X => by
        induction X using TensorProduct.induction_on with
        | zero => simp
        | add X Y hX hY => simp only [map_add, TensorProduct.add_tmul, hX, hY, add_mul]
        | tmul c d => simp [F, mul_assoc]
      exact e (δ a)
  have h3 : ∀ u v w, F u v w ∘ₗ (TensorProduct.assoc k V V V).toLinearMap ∘ₗ
      (TensorProduct.comm k V V).toLinearMap.rTensor V ∘ₗ
        (TensorProduct.assoc k V V V).symm.toLinearMap = F v u w := fun u v w => by
    refine TensorProduct.ext' fun a X => ?_
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => rw [TensorProduct.tmul_add, map_add, map_add, hX, hY]
    | tmul c d => simp [F, mul_left_comm]
  let b := Module.Basis.ofVectorSpace k V
  have hrepr : ∀ T i j l, (b.tensorProduct (b.tensorProduct b)).repr T (i, (j, l)) =
      F (b.coord i) (b.coord j) (b.coord l) T := fun T i j l => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => rw [map_add, map_add, Finsupp.add_apply, hX, hY]
    | tmul a X =>
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X Y hX hY => simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, hX, hY]
      | tmul c d => simp [F]; ring
  refine LinearMap.ext fun x => (b.tensorProduct (b.tensorProduct b)).ext_elem fun ⟨i, j, l⟩ => ?_
  rw [hrepr, hrepr, LinearMap.add_apply, map_add]
  have g1 := fun u v w => LinearMap.congr_fun (h1 u v w) (δ x)
  have g2 := fun u v w => LinearMap.congr_fun (h2 u v w) (δ x)
  have g3 := fun u v w => LinearMap.congr_fun (h3 u v w) (δ.lTensor V (δ x))
  exact (g1 _ _ _).trans ((hjac _ _ _ x).trans (congrArg₂ (· + ·) (g2 _ _ _).symm
    ((g3 _ _ _).trans (g1 _ _ _)).symm))

/-- The second order part of the comultiplication of the Poisson bracket of two functions on a
Poisson algebraic group. -/
theorem map_comul_bracket (P : PoissonHopfAlgebra k H) {V : Type*} [AddCommGroup V] [Module k V]
    (d : H →ₗ[k] V) (L : V →ₗ[k] V →ₗ[k] V)
    (hd : ∀ f g, d (f * g) = counit (R := k) f • d g + counit (R := k) g • d f)
    (hL : ∀ f g, d (P.bracket f g) = L (d f) (d g)) (hs : ∀ u v, L u v = -L v u) (f g : H) :
    TensorProduct.map d d (comul (P.bracket f g)) =
      (L (d f)).rTensor V (TensorProduct.map d d (comul g)) +
          (L (d f)).lTensor V (TensorProduct.map d d (comul g)) -
        ((L (d g)).rTensor V (TensorProduct.map d d (comul f)) +
          (L (d g)).lTensor V (TensorProduct.map d d (comul f))) := by
  let D := TensorProduct.map d d
  let r := (TensorProduct.rid k V).toLinearMap ∘ₗ TensorProduct.map d (counit (R := k) (A := H))
  let l := (TensorProduct.lid k V).toLinearMap ∘ₗ TensorProduct.map (counit (R := k) (A := H)) d
  have hr : ∀ f, r (comul f) = d f := fun f => by
    change TensorProduct.rid k V (TensorProduct.map _ _ _) = _
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, lTensor_counit_comul]
    simp
  have hl : ∀ f, l (comul f) = d f := fun f => by
    change TensorProduct.lid k V (TensorProduct.map _ _ _) = _
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, rTensor_counit_comul]
    simp
  have h : ∀ X Y : H ⊗[k] H, D (P.tensorBracket X Y) =
      (L (r X)).rTensor V (D Y) + (L (l X)).lTensor V (D Y) -
        ((L (r Y)).rTensor V (D X) + (L (l Y)).lTensor V (D X)) := fun X Y => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' =>
      simp only [map_add, LinearMap.add_apply, hX, hX', LinearMap.rTensor_add,
        LinearMap.lTensor_add]
      abel
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y Y' hY hY' =>
        simp only [map_add, LinearMap.add_apply, hY, hY', LinearMap.rTensor_add,
          LinearMap.lTensor_add]
        abel
      | tmul a' b' =>
        have h1 : P.tensorBracket (a ⊗ₜ b) (a' ⊗ₜ b') =
          (a * a') ⊗ₜ P.bracket b b' + P.bracket a a' ⊗ₜ (b * b') := rfl
        have h2 : ∀ a b, D (a ⊗ₜ b) = d a ⊗ₜ d b := fun _ _ => rfl
        have h3 : ∀ a b, r (a ⊗ₜ b) = counit (R := k) b • d a := fun _ _ => rfl
        have h4 : ∀ a b, l (a ⊗ₜ b) = counit (R := k) a • d b := fun _ _ => rfl
        simp only [h1, h2, h3, h4, map_add, hd, hL, add_tmul, tmul_add, map_smul,
          LinearMap.smul_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, ← smul_tmul',
          tmul_smul, hs (d a') (d a), hs (d b') (d b), neg_tmul, tmul_neg]
        module
  have h1 := h (comul f) (comul g)
  rwa [← P.comul_bracket, hl, hl, hr, hr] at h1

/-- **The Lie bialgebra of a Poisson algebraic group**: with the cobracket the cotangent Lie algebra
at the unit is a Lie bialgebra. -/
theorem exists_lieBialgebra (P : PoissonHopfAlgebra k H)
    (h : ∀ f g, Bialgebra.counitAlgHom k H (P.bracket f g) = 0) :
    ∃ B : LieBialgebra k
        (CotangentLieAlgebra P.toPoissonAlgebra (Bialgebra.counitAlgHom k H) h),
      B.cobracket = cotangentCobracket k H := by
  set ε := Bialgebra.counitAlgHom k H
  set L := CotangentLieAlgebra.bracket P.toPoissonAlgebra ε h
  refine ⟨⟨cotangentCobracket k H, fun x => ?_, coJacobi, ?_⟩, rfl⟩
  · obtain ⟨f, rfl⟩ := unitDifferential_surjective x
    have hs : ∀ X : UnitCotangent k H ⊗[k] UnitCotangent k H, X - TensorProduct.comm k _ _ X ∈
        Submodule.span k {t | ∃ a b : UnitCotangent k H, t = a ⊗ₜ b - b ⊗ₜ a} := fun X => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X Y hX hY =>
        rw [map_add, add_sub_add_comm]
        exact add_mem hX hY
      | tmul a b => exact Submodule.subset_span ⟨a, b, rfl⟩
    exact (apply_unitDifferential_eq (k := k) f).symm ▸ hs _
  · have hconst : ∀ (a : H) (c : k), P.bracket a (algebraMap k H c) = 0 := fun a c => by
      have h1 := P.leibniz a 1 1
      simp only [mul_one, one_mul, left_eq_add] at h1
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    have hconst' : ∀ (a : H) (c : k), P.bracket (algebraMap k H c) a = 0 := fun a c => by
      have h1 := P.bracket_self (a + algebraMap k H c)
      simpa [P.bracket_self, hconst] using h1
    let V := CotangentLieAlgebra P.toPoissonAlgebra ε h
    let d : H →ₗ[k] V := unitDifferential k H
    have hL : ∀ f g, d (P.bracket f g) = L (d f) (d g) := fun f g => by
      refine congrArg (CotangentLieAlgebra.mk P.toPoissonAlgebra ε h) (Subtype.ext ?_)
      change P.bracket f g - algebraMap k H (ε (P.bracket f g)) =
        P.bracket (f - algebraMap k H (counit f)) (g - algebraMap k H (counit g))
      simp [h, hconst, hconst']
    have hT : ∀ (x : V) (T : V ⊗[k] V), ⁅x, T⁆ = (L x).rTensor V T + (L x).lTensor V T :=
      fun x T => by
        induction T using TensorProduct.induction_on with
        | zero => simp
        | add X Y hX hY =>
          rw [lie_add, hX, hY, map_add, map_add]
          abel
        | tmul a b => exact TensorProduct.LieModule.lie_tmul_right x a b
    refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    obtain ⟨f, rfl⟩ := unitDifferential_surjective x
    obtain ⟨g, rfl⟩ := unitDifferential_surjective y
    have key := map_comul_bracket P d L (unitDifferential_mul k H) hL
      (fun x y => (lie_skew x y).symm) f g
    let δ : V →ₗ[k] V ⊗[k] V := cotangentCobracket k H
    have e : ∀ f, δ (d f) = TensorProduct.map d d (comul f) -
      TensorProduct.comm k _ _ (TensorProduct.map d d (comul f)) := apply_unitDifferential_eq
    change ⁅d f, δ (d g)⁆ - ⁅d g, δ (d f)⁆ - δ (L (d f) (d g)) = 0
    have hr (x : V) (T : V ⊗[k] V) : (L x).rTensor V (TensorProduct.comm k V V T) =
      TensorProduct.comm k V V ((L x).lTensor V T) := TensorProduct.map_comm _ _ T
    have hl (x : V) (T : V ⊗[k] V) : (L x).lTensor V (TensorProduct.comm k V V T) =
      TensorProduct.comm k V V ((L x).rTensor V T) := TensorProduct.map_comm _ _ T
    rw [hT, hT, ← hL, e, e, e, key]
    simp only [map_add, map_sub, hr, hl]
    abel

end Published3.CotangentCobracketSanity
