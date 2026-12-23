import Canon.Topology.Knot.Khovanov.Invariance.Curl

noncomputable section

open scoped TensorProduct

namespace Khovanov.TangleCurlSanity

open Khovanov Khovanov.TangleCurl

variable (S : Type*) [Ring S] (M : Type*) [AddCommGroup M] [Module S M]
  [Module (DualNumber ℤ) M] [SMulCommClass S (DualNumber ℤ) M]

/-- `m0 (t ⊗ a) = a t`: the merge acts by `a` on `F(D)` through the arc next to the curl.
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
theorem merge_tmul (t : M) (a : DualNumber ℤ) : merge S M (t ⊗ₜ[ℤ] a) = a • t := by
  simp [merge, actionMul]

/-- `Δ0 t = t ⊗ X + X t ⊗ 1`: Khovanov's `Δ` at `c = 0`, the small circle as the second factor.
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
theorem split_apply (t : M) :
    split S M t = t ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ) +
      ((DualNumber.eps : DualNumber ℤ) • t) ⊗ₜ[ℤ] (1 : DualNumber ℤ) := by
  simp [split, deformedCoaction]

omit [Module (DualNumber ℤ) M] [SMulCommClass S (DualNumber ℤ) M] in
/-- `ε0 (t ⊗ a) = ε(a) t` with `ε(a)` the coefficient of `X` in `a`: `ε(1) = 0`, `ε(X) = 1`.
Catalogue: qt-con-the-map-0-for-the-right-twisted-curl. -/
theorem death_tmul (t : M) (a : DualNumber ℤ) : death S M (t ⊗ₜ[ℤ] a) = a.snd • t := by
  simp [death, deformedCounitContraction, deformedCounit, counit, TrivSqZeroExt.sndHom]
  rfl

/-- `m0 ι0 = Id_{F(D)}` (source, §4.3): the birth followed by the merge is the identity.
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
theorem merge_birth (t : M) : merge S M (birth S M t) = t := by
  have h : birth S M t = t ⊗ₜ[ℤ] (1 : DualNumber ℤ) := by simp [birth, unitInclusion]
  rw [h, merge_tmul, one_smul]

/-- `m0 Δ0 = 2X`: the merge after the split multiplies by `2X` (the handle of `A`).
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
theorem merge_split (t : M) :
    merge S M (split S M t) =
      (DualNumber.eps : DualNumber ℤ) • t + (DualNumber.eps : DualNumber ℤ) • t := by
  rw [split_apply, map_add, merge_tmul, merge_tmul, one_smul]

omit [Module (DualNumber ℤ) M] [SMulCommClass S (DualNumber ℤ) M] in
/-- `ε0 ι0 = 0`: capping off a newborn circle gives `ε(1) = 0`.
Catalogue: qt-con-the-map-0-for-the-right-twisted-curl. -/
theorem death_birth (t : M) : death S M (birth S M t) = 0 := by
  have h : birth S M t = t ⊗ₜ[ℤ] (1 : DualNumber ℤ) := by simp [birth, unitInclusion]
  rw [h, death_tmul, TrivSqZeroExt.snd_one, zero_smul]

/-- `ε0 Δ0 = Id_{F(D)}`: the counit law `(id ⊗ ε) Δ = id` of `A` at `c = 0`.
Catalogue: qt-con-the-map-0-for-the-right-twisted-curl. -/
theorem death_split (t : M) : death S M (split S M t) = t := by
  rw [split_apply, map_add, death_tmul, death_tmul, DualNumber.snd_eps, TrivSqZeroExt.snd_one,
    one_smul, zero_smul, add_zero]

/-- `m0 κ0 = 0` (source, §4.3): `κ0` lands in the kernel of the merge.
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
theorem merge_kappa (t : M) : merge S M (kappa S M t) = 0 := by
  rw [kappa, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, LinearMap.comp_apply,
    merge_birth, sub_self]

/-- `κ0 t = t ⊗ X - X t ⊗ 1`.
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
theorem kappa_apply (t : M) :
    kappa S M t = t ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ) -
      ((DualNumber.eps : DualNumber ℤ) • t) ⊗ₜ[ℤ] (1 : DualNumber ℤ) := by
  have h : ∀ y : M, birth S M y = y ⊗ₜ[ℤ] (1 : DualNumber ℤ) := fun y => by
    simp [birth, unitInclusion]
  rw [kappa, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, merge_split, h,
    TensorProduct.add_tmul, split_apply]
  abel

/-- `℘ ι0 = Id_{F(D)}`: on the newborn circle `℘` is the merge, since `ε(1) = 0`.
Catalogue: qt-con-the-map-for-the-right-twisted-curl. -/
theorem wp_birth (t : M) : wp S M (birth S M t) = t := by
  rw [wp, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, death_birth, map_zero,
    map_zero, merge_birth, sub_zero]

/-- `℘ Δ0 = 0`: by the counit law, `℘ Δ0 = m0 Δ0 - m0 Δ0 ε0 Δ0 = 0`.
Catalogue: qt-con-the-map-for-the-right-twisted-curl. -/
theorem wp_split (t : M) : wp S M (split S M t) = 0 := by
  rw [wp, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, death_split, sub_self]

/-- `℘ (t ⊗ X) = -X t`: `m0 (t ⊗ X) = X t` and `m0 Δ0 ε0 (t ⊗ X) = m0 Δ0 t = 2X t`.
Catalogue: qt-con-the-map-for-the-right-twisted-curl. -/
theorem wp_tmul_eps (t : M) :
    wp S M (t ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ)) = -((DualNumber.eps : DualNumber ℤ) • t) := by
  rw [wp, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, death_tmul,
    DualNumber.snd_eps, one_smul, merge_split, merge_tmul]
  abel

/-- `κ0` is the library's `Khovanov.curlKappa` at `c = 0` (Jones-paper variant, on `A ⊗ M`),
carried across `TensorProduct.comm`.
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
theorem kappa_eq_curlKappa (t : M) :
    kappa S M t = TensorProduct.comm ℤ (DualNumber ℤ) M (curlKappa M 0 t) := by
  simp only [kappa, curlKappa, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]; rfl

/-- `℘` is the library's `Khovanov.curlWp` at `c = 0` (Jones-paper `℘`, on `A ⊗ M`),
carried across `TensorProduct.comm`.
Catalogue: qt-con-the-map-for-the-right-twisted-curl. -/
theorem wp_eq_curlWp (x : M ⊗[ℤ] DualNumber ℤ) :
    wp S M x = curlWp M 0 (TensorProduct.comm ℤ M (DualNumber ℤ) x) := by
  simp only [wp, curlWp, LinearMap.sub_apply, LinearMap.comp_apply]; rfl

end Khovanov.TangleCurlSanity
