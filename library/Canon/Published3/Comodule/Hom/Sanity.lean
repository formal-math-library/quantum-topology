/-
Tests of the maps of right comodules.
-/
import Canon.Published3.Comodule.Hom
import Canon.AlgebraicTopology.TQFT.FiniteGauge.ModularFunctor
import Canon.Comodule.Basic
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Canon.RingTheory.Coalgebra.Comodule.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Maps of right comodules, tested

The identity is a comodule map and comodule maps compose.  The comodule maps from `M` to the
coalgebra itself correspond to the linear forms on `M`.  For the coalgebra of a monoid `G` a
comodule map keeps the degree in `G`, and exchanging two degrees is not one.  The notion agrees with
the morphisms of finite-dimensional comodules and, over a cocommutative coalgebra, with the maps of
left comodules.
-/

namespace Published3

namespace ComoduleHomSanity

open TensorProduct Coalgebra

variable {R C L M N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid L] [Module R L] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- A linear map is a comodule map when, for every `m` with coaction `∑ mᵢ ⊗ cᵢ`, the coaction of
`f m` is `∑ f mᵢ ⊗ cᵢ`. -/
theorem mem_iff {P : RightComodule R C M} {Q : RightComodule R C N} {f : M →ₗ[R] N} :
    f ∈ comoduleHom P Q ↔ ∀ m, Q.coact (f m) = f.rTensor C (P.coact m) :=
  LinearMap.ext_iff

/-- The identity is a comodule map. -/
theorem id_mem (P : RightComodule R C M) : LinearMap.id ∈ comoduleHom P P :=
  mem_iff.2 fun m => by simp

/-- Comodule maps compose. -/
theorem comp_mem {P : RightComodule R C L} {Q : RightComodule R C M} {S : RightComodule R C N}
    {f : L →ₗ[R] M} {g : M →ₗ[R] N} (hf : f ∈ comoduleHom P Q) (hg : g ∈ comoduleHom Q S) :
    g ∘ₗ f ∈ comoduleHom P S := by
  rw [mem_iff] at hf hg ⊢
  intro m
  rw [LinearMap.comp_apply, hg, hf, LinearMap.rTensor_comp_apply]

/-- The inverse of a bijective comodule map is a comodule map. -/
theorem symm_mem {P : RightComodule R C M} {Q : RightComodule R C N} {e : M ≃ₗ[R] N}
    (he : e.toLinearMap ∈ comoduleHom P Q) : e.symm.toLinearMap ∈ comoduleHom Q P := by
  rw [mem_iff] at he ⊢
  intro n
  have h := he (e.symm n)
  rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  rw [h, ← LinearMap.rTensor_comp_apply]
  simp

/-- The comodule maps from `M` to the coalgebra `C` correspond to the linear forms on `M`: a map `f`
goes to `ε ∘ f`, and a form `φ` to `m ↦ ∑ φ(mᵢ) cᵢ`, where `∑ mᵢ ⊗ cᵢ` is the coaction of `m`. -/
theorem bijective_counit_comp (P : RightComodule R C M) :
    Function.Bijective fun f : comoduleHom P (RightComodule.self R C) =>
      (counit (R := R) (A := C)) ∘ₗ f.1 := by
  have h1 : ∀ (φ : M →ₗ[R] R) (x : M ⊗[R] C), comul (TensorProduct.lid R C (φ.rTensor C x)) =
      ((TensorProduct.lid R C).toLinearMap ∘ₗ φ.rTensor C).rTensor C
        ((TensorProduct.assoc R M C C).symm ((comul (R := R) (A := C)).lTensor M x)) := by
    intro φ x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp_all
    | tmul m c =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.lTensor_tmul]
      induction comul (R := R) c using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp_all [tmul_add, smul_add]
      | tmul a b => simp [smul_tmul']
  have h2 : ∀ (φ : M →ₗ[R] R) (x : M ⊗[R] C),
      counit (R := R) (TensorProduct.lid R C (φ.rTensor C x)) =
        φ (TensorProduct.rid R M ((counit (R := R) (A := C)).lTensor M x)) := by
    intro φ x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp_all
    | tmul m c => simp [mul_comm]
  refine ⟨fun f g h => Subtype.ext (LinearMap.ext fun m => ?_), fun φ => ?_⟩
  · have h3 : ∀ f : comoduleHom P (RightComodule.self R C), f.1 m =
        TensorProduct.lid R C ((counit (R := R) (A := C) ∘ₗ f.1).rTensor C (P.coact m)) := by
      intro f
      have h4 := congrArg ((counit (R := R) (A := C)).rTensor C) (mem_iff.1 f.2 m)
      rw [← LinearMap.rTensor_comp_apply] at h4
      rw [← h4]
      exact (congrArg (TensorProduct.lid R C) (rTensor_counit_comul (f.1 m))).trans
        (by simp) |>.symm
    rw [h3 f, h3 g]
    exact congrArg (fun F : M →ₗ[R] R => TensorProduct.lid R C (F.rTensor C (P.coact m))) h
  · refine ⟨⟨(TensorProduct.lid R C).toLinearMap ∘ₗ φ.rTensor C ∘ₗ P.coact,
      mem_iff.2 fun m => ?_⟩, LinearMap.ext fun m => ?_⟩
    · refine (h1 φ (P.coact m)).trans ?_
      have h5 : TensorProduct.assoc R M C C (P.coact.rTensor C (P.coact m)) =
          (comul (R := R) (A := C)).lTensor M (P.coact m) := LinearMap.congr_fun P.coassoc m
      rw [← h5, LinearEquiv.symm_apply_apply, ← LinearMap.rTensor_comp_apply]
      rfl
    · exact (h2 φ (P.coact m)).trans (congrArg φ (LinearMap.congr_fun P.coact_counit m))

/-- A linear map is a map of right comodules exactly when it is equivariant. -/
theorem mem_iff_isEquivariant {P : RightComodule R C M} {Q : RightComodule R C N}
    {f : M →ₗ[R] N} : f ∈ comoduleHom P Q ↔ P.IsEquivariant Q f :=
  eq_comm

/-- When the flips of the coactions of `P` and `Q` are left coactions, the maps of right comodules
are the maps of these left comodules. -/
theorem eq_leftComodule_hom {P : RightComodule R C M} {Q : RightComodule R C N}
    {P' : LeftComodule R C M} {Q' : LeftComodule R C N}
    (hP : ∀ m, P'.coact m = TensorProduct.comm R M C (P.coact m))
    (hQ : ∀ n, Q'.coact n = TensorProduct.comm R N C (Q.coact n)) :
    comoduleHom P Q = P'.hom Q' := by
  have h : ∀ (f : M →ₗ[R] N) (x : M ⊗[R] C), f.lTensor C (TensorProduct.comm R M C x) =
      TensorProduct.comm R N C (f.rTensor C x) := by
    intro f x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp_all
    | tmul m c => simp
  ext f
  refine mem_iff.trans (Iff.trans ?_ LinearMap.ext_iff.symm)
  refine forall_congr' fun m => ?_
  change _ ↔ Q'.coact (f m) = f.lTensor C (P'.coact m)
  rw [hP, hQ, h, EmbeddingLike.apply_eq_iff_eq]

/-- The morphisms of finite-dimensional comodules over a field are the comodule maps. -/
theorem mem_iff_mem_homSubmodule {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    [Coalgebra k A] {V W : FDComod k A} {P : RightComodule k A V} {Q : RightComodule k A W}
    (hP : P.coact = V.coact) (hQ : Q.coact = W.coact) (f : V →ₗ[k] W) :
    f ∈ comoduleHom P Q ↔ f ∈ FDComod.homSubmodule V W := by
  rw [FDComod.mem_homSubmodule, ← hP, ← hQ]
  rfl

/-- The conformal blocks of a finite gauge theory, from a comodule `Q` to a comodule `P`, are the
comodule maps. -/
theorem eq_conformalBlock (P : RightComodule R C M) (Q : RightComodule R C N) :
    comoduleHom P Q = Q.conformalBlock P :=
  rfl

/-! ### The coalgebra of a monoid -/

/-- For the coalgebra with basis a monoid `G` and `Δ g = g ⊗ g`, a linear endomorphism is a comodule
map exactly when it multiplies every `g` by a scalar. -/
theorem mem_monoidAlgebra_iff {G : Type*} [Monoid G]
    {f : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G} :
    f ∈ comoduleHom (RightComodule.self R (MonoidAlgebra R G))
        (RightComodule.self R (MonoidAlgebra R G)) ↔
      ∀ g, ∃ c, f (MonoidAlgebra.single g 1) = MonoidAlgebra.single g c := by
  classical
  set b := MonoidAlgebra.basis G R
  have hΔ : ∀ (g : G) (c : R), comul (R := R) (MonoidAlgebra.single g c) =
      c • (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] MonoidAlgebra.single g (1 : R)) := by
    intro g c
    have h : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : R) := by simp
    rw [h, map_smul, MonoidAlgebra.comul_single, CommSemiring.comul_apply, map_tmul]
    rfl
  have hb : ∀ g h : G, b.coord g (MonoidAlgebra.single h (1 : R)) = if h = g then 1 else 0 := by
    intro g h
    rw [← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  have h1 : ∀ (g : G) (x : MonoidAlgebra R G), TensorProduct.rid R (MonoidAlgebra R G)
      ((b.coord g).lTensor _ (comul (R := R) x)) = MonoidAlgebra.single g (b.coord g x) := by
    intro g
    refine LinearMap.congr_fun (f := (TensorProduct.rid R (MonoidAlgebra R G)).toLinearMap ∘ₗ
      (b.coord g).lTensor _ ∘ₗ comul) (g := MonoidAlgebra.lsingle g ∘ₗ b.coord g)
      (b.ext fun h => ?_)
    rw [MonoidAlgebra.basis_apply]
    simp only [LinearMap.comp_apply, hΔ, one_smul, LinearMap.lTensor_tmul, hb]
    by_cases hh : h = g <;> simp [hh]
  refine ⟨fun h g => ⟨b.coord g (f (MonoidAlgebra.single g 1)), ?_⟩, fun h => ?_⟩
  · have h2 : comul (R := R) (f (MonoidAlgebra.single g 1)) =
        f.rTensor _ (comul (R := R) (MonoidAlgebra.single g 1)) := mem_iff.1 h _
    rw [← h1, h2, hΔ, one_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hb]
    simp
  · refine b.ext fun g => ?_
    obtain ⟨c, hc⟩ := h g
    change comul (R := R) (f (MonoidAlgebra.single g 1)) =
      f.rTensor _ (comul (R := R) (MonoidAlgebra.single g 1))
    rw [hc, hΔ, hΔ, one_smul, LinearMap.rTensor_tmul, hc, smul_tmul', MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]

/-- Exchanging the two elements of the group `{1, -1}` is not a comodule map of its group
algebra. -/
theorem mulLeft_not_mem : LinearMap.mulLeft ℤ (MonoidAlgebra.single (-1 : ℤˣ) (1 : ℤ)) ∉
    comoduleHom (RightComodule.self ℤ (MonoidAlgebra ℤ ℤˣ))
      (RightComodule.self ℤ (MonoidAlgebra ℤ ℤˣ)) := by
  intro h
  obtain ⟨c, hc⟩ := mem_monoidAlgebra_iff.1 h 1
  have h1 := congrArg (fun x : MonoidAlgebra ℤ ℤˣ => x.coeff (-1)) hc
  simp at h1

end ComoduleHomSanity

end Published3
