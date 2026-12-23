/-
Tests for the braiding morphisms of an invariant series.
-/
import Canon.Lemmas.DrinfeldCategory.Regular
import Canon.Published3.QuantumGroup.SeriesBraiding

/-!
# The braiding morphisms of an invariant series, tested

* For `exp(ℏ t / 2)` they are the braiding morphisms of the invariant tensor `t`.
* For `a ⊗ b` the element `a` acts on the first factor and `b` on the second.
* The series is used with all its coefficients.
* They are natural, and invertible when the series is.
* They determine the series.
-/

namespace Published3.TopologicallyFreeLieModule.SeriesBraidingSanity

universe u

open CategoryTheory _root_.TopologicallyFreeLieModule UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}

/-- The series `exp(ℏ t / 2)` of an invariant tensor `t` gives Drinfeld's braiding morphisms. -/
theorem seriesBraiding_expHalf [Algebra ℚ k] {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (X Y : TopologicallyFreeLieModule k g) :
    seriesBraiding (expHalf k g t) (coeff_expHalf_mem_invariants k g ht) X Y =
      braidHom k g t X Y := by
  have h : braidTensor t = t := if_pos ht
  refine Subtype.ext ?_
  show FormalHom.comp _ (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g t))) =
    FormalHom.comp _ (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g (braidTensor t))))
  rw [h]

/-- The constant series `a ⊗ b`: the element `a` acts on the first factor and `b` on the second, and
the factors are exchanged. -/
theorem seriesBraiding_tprod (f : Fin 2 → UniversalEnvelopingAlgebra k g)
    (hf : ∀ n, PowerSeries.coeff n (PowerSeries.C (PiTensorProduct.tprod k f)) ∈ invariants k g 2)
    (X Y : TopologicallyFreeLieModule k g) (v : X.V) (w : Y.V) :
    (seriesBraiding (PowerSeries.C (PiTensorProduct.tprod k f)) hf X Y).1 0 (v ⊗ₜ[k] w) =
      PowerSeries.coeff 0 (Y.act (f 1)) w ⊗ₜ[k] PowerSeries.coeff 0 (X.act (f 0)) v := by
  show FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
    (FormalHom.ofSeries (actSeries₂ X Y (PowerSeries.C (PiTensorProduct.tprod k f)))) 0 _ = _
  rw [FormalHom.const_comp]
  show TensorProduct.comm k X.V Y.V (PowerSeries.coeff 0
    (actSeries₂ X Y (PowerSeries.C (PiTensorProduct.tprod k f))) (v ⊗ₜ[k] w)) = _
  rw [actSeries₂, PowerSeries.coeff_extend, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_zero_C]
  show TensorProduct.comm k X.V Y.V (PowerSeries.coeff 0
    (act₂ X Y (PiTensorProduct.tprod k f)) (v ⊗ₜ[k] w)) = _
  rw [act₂_tprod, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_lTensor]
  simp

/-- The series `ℏ` gives `ℏ` times the exchange of the factors. -/
theorem seriesBraiding_X
    (h : ∀ n, PowerSeries.coeff n (PowerSeries.X : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (X Y : TopologicallyFreeLieModule k g) (v : X.V) (w : Y.V) :
    (seriesBraiding PowerSeries.X h X Y).1 0 (v ⊗ₜ[k] w) = 0 ∧
      (seriesBraiding PowerSeries.X h X Y).1 1 (v ⊗ₜ[k] w) = w ⊗ₜ[k] v := by
  have hc (n : ℕ) : (seriesBraiding PowerSeries.X h X Y).1 n (v ⊗ₜ[k] w) =
      TensorProduct.comm k X.V Y.V (PowerSeries.coeff n
        (PowerSeries.extend (act₂ X Y).toRingHom PowerSeries.X) (v ⊗ₜ[k] w)) := by
    show FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ X Y PowerSeries.X)) n (v ⊗ₜ[k] w) = _
    rw [FormalHom.const_comp]
    rfl
  constructor
  · rw [hc, PowerSeries.coeff_extend]
    simp
    rfl
  · rw [hc, PowerSeries.coeff_extend]
    simp [Finset.Nat.antidiagonal_succ]
    rfl

/-- The morphisms are natural in the first factor. -/
theorem rTensorHom_comp_seriesBraiding (hR : ∀ n, PowerSeries.coeff n R ∈ invariants k g 2)
    {X X' : TopologicallyFreeLieModule k g} (f : X ⟶ X') (Y : TopologicallyFreeLieModule k g) :
    rTensorHom f Y ≫ seriesBraiding R hR X' Y = seriesBraiding R hR X Y ≫ lTensorHom Y f := by
  refine Subtype.ext ?_
  show FormalHom.comp (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k X'.V Y.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ X' Y R))) (FormalHom.rTensor Y.V f.1) =
    FormalHom.comp (FormalHom.lTensor Y.V f.1) (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ X Y R)))
  rw [FormalHom.comp_assoc, ← comp_rTensor_actSeries₂ f.2 Y, ← FormalHom.comp_assoc,
    FormalHom.comm_rTensor, FormalHom.comp_assoc]

/-- The morphisms are natural in the second factor. -/
theorem lTensorHom_comp_seriesBraiding (hR : ∀ n, PowerSeries.coeff n R ∈ invariants k g 2)
    (X : TopologicallyFreeLieModule k g) {Y Y' : TopologicallyFreeLieModule k g} (f : Y ⟶ Y') :
    lTensorHom X f ≫ seriesBraiding R hR X Y' = seriesBraiding R hR X Y ≫ rTensorHom f X := by
  refine Subtype.ext ?_
  show FormalHom.comp (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k X.V Y'.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ X Y' R))) (FormalHom.lTensor X.V f.1) =
    FormalHom.comp (FormalHom.rTensor X.V f.1) (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ X Y R)))
  rw [FormalHom.comp_assoc, ← comp_lTensor_actSeries₂ X f.2, ← FormalHom.comp_assoc,
    FormalHom.comm_lTensor, FormalHom.comp_assoc]

/-- An invertible series gives isomorphisms. -/
theorem isIso_seriesBraiding (hR : ∀ n, PowerSeries.coeff n R ∈ invariants k g 2) (hu : IsUnit R)
    (X Y : TopologicallyFreeLieModule k g) : IsIso (seriesBraiding R hR X Y) := by
  obtain ⟨e, he⟩ := hu
  have h1 : FormalHom.comp
      (FormalHom.comp (FormalHom.ofSeries (actSeries₂ X Y (e⁻¹ : (PowerSeries _)ˣ)))
        (FormalHom.const (TensorProduct.comm k X.V Y.V).symm.toLinearMap))
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ X Y R))) = FormalHom.const LinearMap.id := by
    rw [FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.const _) (FormalHom.const _),
      FormalHom.const_comp_const, LinearEquiv.symm_comp, FormalHom.const_id_comp,
      ← FormalHom.ofSeries_mul, ← he, ← map_mul, Units.inv_mul, map_one, FormalHom.ofSeries_one]
  have h2 : FormalHom.comp
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ X Y R)))
      (FormalHom.comp (FormalHom.ofSeries (actSeries₂ X Y (e⁻¹ : (PowerSeries _)ˣ)))
        (FormalHom.const (TensorProduct.comm k X.V Y.V).symm.toLinearMap)) =
      FormalHom.const LinearMap.id := by
    rw [FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.ofSeries _)
      (FormalHom.ofSeries _), ← FormalHom.ofSeries_mul, ← he, ← map_mul, Units.mul_inv, map_one,
      FormalHom.ofSeries_one, FormalHom.const_id_comp, FormalHom.const_comp_const,
      LinearEquiv.comp_symm]
  exact ⟨⟨⟨_, fun x => FormalHom.comp_eq_comp_of_inverse ((seriesBraiding R hR X Y).2 x) h1 h2⟩,
    Subtype.ext h1, Subtype.ext h2⟩⟩

/-- The morphisms determine the series, when `U(g)` is free over `k`. -/
theorem eq_of_seriesBraiding_eq [Module.Free k (UniversalEnvelopingAlgebra k g)]
    {R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hR : ∀ n, PowerSeries.coeff n R ∈ invariants k g 2)
    (hR' : ∀ n, PowerSeries.coeff n R' ∈ invariants k g 2)
    (h : ∀ X Y, seriesBraiding R hR X Y = seriesBraiding R' hR' X Y) : R = R' := by
  refine actSeries₂_regular_injective k g (PowerSeries.ext fun n => LinearMap.ext fun v => ?_)
  have h1 : FormalHom.comp (FormalHom.const (TensorProduct.comm k _ _).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ (regular k g) (regular k g) R)) n v =
      FormalHom.comp (FormalHom.const (TensorProduct.comm k _ _).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ (regular k g) (regular k g) R')) n v :=
    LinearMap.congr_fun (congrFun (congrArg Subtype.val (h (regular k g) (regular k g))) n) v
  rw [FormalHom.const_comp, FormalHom.const_comp] at h1
  exact (TensorProduct.comm k _ _).injective h1

end Published3.TopologicallyFreeLieModule.SeriesBraidingSanity
