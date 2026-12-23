import Canon.Skein.Cluster.FockGoncharov.Tropical

noncomputable section

namespace TropicalFurtherChecks2

open AlgebraicGeometry ClusterAlgebra TensorProduct

universe v w

/-- The uniqueness of the functor `H ↦ H(P)` with `𝔾_m(P) = P`. Let `F` assign to each split
torus `H` an abelian group `F H` and to each homomorphism of split tori `φ : H₁ → H₂`, given by
its map on characters `f = φ^* : H₂.Λ →+ H₁.Λ`, a homomorphism `F H₁ →+ F H₂`, functorially
(identities, composites) and additively in `φ`; and let `e : F 𝔾_m ≅ P`, `𝔾_m` the torus of
lattice `ℤ`. Then `F` is naturally isomorphic to `H ↦ H.cocharacterPoints P = X_*(H) ⊗_ℤ P`
(with `φ ↦ cocharacterPointsMap φ^* P`), by an isomorphism that at `𝔾_m` sends the point
`id ⊗ p` to `e⁻¹ p`. Regime: the source states uniqueness for functors to abelian groups with
`𝔾_m(P) = P`; here the additivity of `F` on homomorphisms is an added hypothesis.
See more: fock-goncharov-moduli-local-systems, §4.1, prose after Lemma 4.1.
Catalogue: qt-con-p-points-h-p-x-h-p-of-a-split-torus. -/
theorem cocharacterPoints_unique (P : Type w) [CoefficientSemifield P]
    (F : PositiveTorus → Type v) [∀ H, AddCommGroup (F H)]
    (Fmap : ∀ H₁ H₂ : PositiveTorus, (H₂.Λ →+ H₁.Λ) → (F H₁ →+ F H₂))
    (hid : ∀ H : PositiveTorus, Fmap H H (AddMonoidHom.id H.Λ) = AddMonoidHom.id (F H))
    (hcomp : ∀ (H₁ H₂ H₃ : PositiveTorus) (f : H₂.Λ →+ H₁.Λ) (g : H₃.Λ →+ H₂.Λ),
      Fmap H₁ H₃ (f.comp g) = (Fmap H₂ H₃ g).comp (Fmap H₁ H₂ f))
    (hadd : ∀ (H₁ H₂ : PositiveTorus) (f g : H₂.Λ →+ H₁.Λ),
      Fmap H₁ H₂ (f + g) = Fmap H₁ H₂ f + Fmap H₁ H₂ g)
    (e : F (PositiveTorus.mk ℤ) ≃+ Additive P) :
    ∃ η : ∀ H : PositiveTorus, H.cocharacterPoints P ≃+ F H,
      (∀ (H₁ H₂ : PositiveTorus) (f : H₂.Λ →+ H₁.Λ) (x : H₁.cocharacterPoints P),
        η H₂ (PositiveTorus.cocharacterPointsMap f P x) = Fmap H₁ H₂ f (η H₁ x)) ∧
      ∀ p : P, η (PositiveTorus.mk ℤ) (LinearMap.id ⊗ₜ[ℤ] Additive.ofMul p) =
        e.symm (Additive.ofMul p) := by
  let G : PositiveTorus := PositiveTorus.mk ℤ
  let Φ : ∀ H₁ H₂ : PositiveTorus, (H₂.Λ →+ H₁.Λ) →+ (F H₁ →+ F H₂) := fun H₁ H₂ =>
    AddMonoidHom.mk' (Fmap H₁ H₂) (hadd H₁ H₂)
  have hΦ : ∀ H₁ H₂ f, Φ H₁ H₂ f = Fmap H₁ H₂ f := fun _ _ _ => rfl
  let B : ∀ H : PositiveTorus, Module.Dual ℤ H.Λ →+ Additive P →+ F H := fun H =>
    AddMonoidHom.mk' (fun a => (Fmap G H a.toAddMonoidHom).comp e.symm.toAddMonoidHom)
      (fun a b => by
        have hab : (a + b).toAddMonoidHom = a.toAddMonoidHom + b.toAddMonoidHom :=
          AddMonoidHom.ext fun _ => rfl
        refine AddMonoidHom.ext fun p => ?_
        simp only [hab, hadd, AddMonoidHom.add_apply, AddMonoidHom.comp_apply])
  let fwd : ∀ H : PositiveTorus, H.cocharacterPoints P →+ F H := fun H =>
    TensorProduct.liftAddHom (B H) (fun r a p => by
      simp only [B, AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, map_zsmul]
      rfl)
  have fwd_tmul : ∀ (H : PositiveTorus) (a : Module.Dual ℤ H.Λ) (p : Additive P),
      fwd H (a ⊗ₜ p) = Fmap G H a.toAddMonoidHom (e.symm p) := fun _ _ _ => rfl
  let b : ∀ H : PositiveTorus, Module.Basis (Module.Free.ChooseBasisIndex ℤ H.Λ) ℤ H.Λ :=
    fun H => Module.Free.chooseBasis ℤ H.Λ
  let bwd : ∀ H : PositiveTorus, F H →+ H.cocharacterPoints P := fun H =>
    ∑ i, (TensorProduct.mk ℤ (Module.Dual ℤ H.Λ) (Additive P) ((b H).coord i)).toAddMonoidHom.comp
      (e.toAddMonoidHom.comp (Fmap H G (zmultiplesHom H.Λ ((b H) i))))
  have bwd_apply : ∀ (H : PositiveTorus) (x : F H),
      bwd H x = ∑ i, (b H).coord i ⊗ₜ e (Fmap H G (zmultiplesHom H.Λ ((b H) i)) x) := by
    intro H x
    simp only [bwd, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, AddEquiv.coe_toAddMonoidHom]
  have left : ∀ (H : PositiveTorus) (x : F H), fwd H (bwd H x) = x := by
    intro H x
    rw [bwd_apply, map_sum]
    simp only [fwd_tmul, AddEquiv.symm_apply_apply]
    have h1 : ∀ i, Fmap G H ((b H).coord i).toAddMonoidHom
        (Fmap H G (zmultiplesHom H.Λ ((b H) i)) x) =
        Fmap H H ((zmultiplesHom H.Λ ((b H) i)).comp ((b H).coord i).toAddMonoidHom) x := by
      intro i
      rw [hcomp H G H]
      rfl
    simp only [h1]
    simp only [← hΦ]
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum]
    have h2 : ∑ i, (zmultiplesHom H.Λ ((b H) i)).comp ((b H).coord i).toAddMonoidHom =
        AddMonoidHom.id H.Λ := by
      ext v
      rw [AddMonoidHom.finsetSum_apply]
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, zmultiplesHom_apply,
        Module.Basis.coord_apply, AddMonoidHom.id_apply]
      exact (b H).sum_repr v
    rw [h2, hΦ, hid]
    rfl
  have right : ∀ (H : PositiveTorus) (x : H.cocharacterPoints P), bwd H (fwd H x) = x := by
    intro H x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a p =>
      rw [fwd_tmul, bwd_apply]
      have h1 : ∀ i, Fmap H G (zmultiplesHom H.Λ ((b H) i)) (Fmap G H a.toAddMonoidHom (e.symm p))
          = a ((b H) i) • e.symm p := by
        intro i
        rw [← AddMonoidHom.comp_apply, ← hcomp G H G]
        have : a.toAddMonoidHom.comp (zmultiplesHom H.Λ ((b H) i)) =
            a ((b H) i) • AddMonoidHom.id ℤ := by
          ext
          simp only [AddMonoidHom.comp_apply, zmultiplesHom_apply, one_smul,
            LinearMap.toAddMonoidHom_coe, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
            smul_eq_mul, mul_one]
        rw [this, ← hΦ, map_zsmul, hΦ, hid]
        rfl
      simp only [h1, map_zsmul, AddEquiv.apply_symm_apply, TensorProduct.tmul_smul]
      simp only [TensorProduct.smul_tmul']
      rw [← TensorProduct.sum_tmul, (b H).sum_dual_apply_smul_coord]
  refine ⟨fun H =>
    { toFun := fwd H
      invFun := bwd H
      left_inv := right H
      right_inv := left H
      map_add' := map_add (fwd H) }, ?_, ?_⟩
  · intro H₁ H₂ f x
    change fwd H₂ _ = Fmap H₁ H₂ f (fwd H₁ x)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul a p =>
      simp only [PositiveTorus.cocharacterPointsMap, LinearMap.toAddMonoidHom_coe,
        TensorProduct.map_tmul, LinearMap.id_apply, fwd_tmul]
      rw [← AddMonoidHom.comp_apply, ← hcomp G H₁ H₂]
      rfl
  · intro p
    change Fmap G G (AddMonoidHom.id ℤ) _ = _
    rw [hid]
    rfl

end TropicalFurtherChecks2
