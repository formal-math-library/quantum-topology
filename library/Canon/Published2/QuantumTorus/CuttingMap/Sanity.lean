import Canon.Lemmas.QuantumTrace.FaceSplit
import Canon.Published2.QuantumTorus.CuttingMap
import Canon.QuantumTrace.CuttingTrace

/-!
# Tests of the map to the quantum tori of the pieces
-/

namespace Published2.QuantumTorusCuttingMapTests

open _root_.Published2.QuantumTorus Skein
open scoped TensorProduct

variable {k : Type*} [CommRing k] (ω : kˣ) {E : Type*} [AddCommGroup E] (form : E →+ E →+ ℤ)
  {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)] (form' : ∀ i, L i →+ L i →+ ℤ) (f : ∀ i, E →+ L i)

/-- Value. A monomial goes to the tensor product of the monomials of the pieces. -/
theorem cuttingMap_X (a : E) : cuttingMap ω form form' f (BasedQuantumTorus.X ω form a) =
    PiTensorProduct.tprod k fun i => BasedQuantumTorus.X ω (form' i) (f i a) :=
  (congrArg _ (Skein.QuantumTorus.basis_apply (q := ω) (ω := form) a).symm).trans
    ((monomialBasis ω form).constr_basis k _ a)

/-- Property. The unit goes to the unit. -/
theorem cuttingMap_one : cuttingMap ω form form' f 1 = 1 := by
  refine ((congrArg _ Skein.QuantumTorus.e_zero.symm).trans (cuttingMap_X ω form form' f 0)).trans ?_
  have e : (fun i => BasedQuantumTorus.X ω (form' i) (f i 0)) = 1 :=
    funext fun i => by rw [map_zero]; exact Skein.QuantumTorus.e_zero
  rw [e, PiTensorProduct.one_def]

theorem cuttingMap_X_mul [Fintype ι] (a b : E) :
    cuttingMap ω form form' f (BasedQuantumTorus.X ω form a) *
        cuttingMap ω form form' f (BasedQuantumTorus.X ω form b) =
      ((ω ^ ∑ i, form' i (f i a) (f i b) : kˣ) : k) •
        cuttingMap ω form form' f (BasedQuantumTorus.X ω form (a + b)) := by
  have e : ((fun i => BasedQuantumTorus.X ω (form' i) (f i a)) *
      fun i => BasedQuantumTorus.X ω (form' i) (f i b)) = fun i =>
        ((ω ^ form' i (f i a) (f i b) : kˣ) : k) • BasedQuantumTorus.X ω (form' i) (f i (a + b)) :=
    funext fun i => (Skein.QuantumTorus.e_mul_e (f i a) (f i b)).trans (by rw [map_add]; rfl)
  rw [cuttingMap_X, cuttingMap_X, cuttingMap_X, PiTensorProduct.tprod_mul_tprod, e,
    MultilinearMap.map_smul_univ, ← ChekhovFock.prod_zpow_eq_zpow_sum, Units.coe_prod]

/-- Property. The map is multiplicative exactly if the form of the surface is the sum of the forms of the
pieces, up to the order of `ω`. -/
theorem cuttingMap_mul_iff [Fintype ι] :
    (∀ x y, cuttingMap ω form form' f (x * y) = cuttingMap ω form form' f x * cuttingMap ω form form' f y) ↔
      ∀ a b, ω ^ ∑ i, form' i (f i a) (f i b) = ω ^ form a b := by
  have hX : ∀ a b, BasedQuantumTorus.X ω form a * BasedQuantumTorus.X ω form b =
      ((ω ^ form a b : kˣ) : k) • BasedQuantumTorus.X ω form (a + b) := Skein.QuantumTorus.e_mul_e
  have hb : ∀ a, monomialBasis ω form a = BasedQuantumTorus.X ω form a := Skein.QuantumTorus.basis_apply
  constructor
  · intro h a b
    have h₁ := h (BasedQuantumTorus.X ω form a) (BasedQuantumTorus.X ω form b)
    rw [hX, map_smul, cuttingMap_X_mul, cuttingMap_X] at h₁
    have h₂ := congrArg (fun x => (Basis.piTensorProduct fun i => monomialBasis ω (form' i)).repr x
      fun i => f i (a + b)) h₁
    have h₃ : ∀ i, BasedQuantumTorus.X ω (form' i) (f i (a + b)) = monomialBasis ω (form' i) (f i (a + b)) :=
      fun i => (Skein.QuantumTorus.basis_apply _).symm
    simp only [map_smul, Finsupp.smul_apply, Basis.piTensorProduct_repr_tprod_apply, h₃,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finset.prod_const_one, smul_eq_mul, mul_one] at h₂
    exact Units.ext h₂.symm
  · intro h x y
    have e : (LinearMap.mul k _).compr₂ (cuttingMap ω form form' f) =
        (LinearMap.mul k _).compl₁₂ (cuttingMap ω form form' f) (cuttingMap ω form form' f) := by
      refine (monomialBasis ω form).ext fun a => (monomialBasis ω form).ext fun b => ?_
      show cuttingMap ω form form' f (_ * _) = cuttingMap ω form form' f _ * cuttingMap ω form form' f _
      rw [hb, hb, hX, map_smul, cuttingMap_X_mul, h]
    exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

/-- Property. If a weight is determined by the weights that it gives on the pieces, then the map is
injective. -/
theorem cuttingMap_injective [Finite ι] (hf : Function.Injective fun a i => f i a) :
    Function.Injective (cuttingMap ω form form' f) := by
  let B := Basis.piTensorProduct fun i => monomialBasis ω (form' i)
  have e : B.repr.toLinearMap ∘ₗ cuttingMap ω form form' f =
      Finsupp.lmapDomain k k (fun a i => f i a) ∘ₗ (monomialBasis ω form).repr.toLinearMap := by
    refine (monomialBasis ω form).ext fun a => ?_
    have h₁ : cuttingMap ω form form' f (monomialBasis ω form a) = B fun i => f i a :=
      ((monomialBasis ω form).constr_basis k _ a).trans
        (((Basis.piTensorProduct_apply _ _).trans
          (congrArg _ (funext fun i => Skein.QuantumTorus.basis_apply (f i a)))).symm)
    simp [h₁]
  refine Function.Injective.of_comp (f := B.repr.toLinearMap) ?_
  rw [← LinearMap.coe_comp, e]
  exact (Finsupp.mapDomain_injective hf).comp (monomialBasis ω form).repr.injective

/-- Link. If a surface is cut along all edges of its triangulation, then the pieces are the faces, and the
map is the one of Lê from the Chekhov–Fock algebra to the tensor product of the quantum tori of the faces. -/
theorem toFaceTori_eq {S D F E : Type*} [TopologicalSpace S] [TopologicalSpace D] [Fintype F]
    (lam : Surface.IdealTriangulation S F E) (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (x : ChekhovFock k ω lam.side) : ChekhovFock.toFaceTori ω lam τ x =
      cuttingMap ω (Surface.edgeForm lam.side) (fun _ => Surface.edgeForm τ.side)
        (Surface.facePullback lam.side τ.side) x := by
  refine LinearMap.congr_fun (f := (ChekhovFock.toFaceTori ω lam τ).toLinearMap)
    (Skein.QuantumTorus.linearMap_ext fun a => ?_) x
  exact (Skein.QuantumTorus.mapPiTensor_e _ (Surface.sum_edgeForm_facePullback lam.side
    (Surface.IdealTriangulation.side_unit_injective τ)) a).trans (cuttingMap_X _ _ _ _ a).symm

end Published2.QuantumTorusCuttingMapTests
