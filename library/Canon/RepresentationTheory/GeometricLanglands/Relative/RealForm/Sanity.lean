import Canon.RepresentationTheory.GeometricLanglands.Relative.RealForm

noncomputable section

open CategoryTheory LanglandsDual

namespace RealFormSanity

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- `G^∨ = S₃`, the constant group functor on commutative `ℂ`-algebras. -/
abbrev N3 : CommAlgCat.{0} ℂ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of S3)

/-- The test algebra `R = ℂ`. -/
abbrev R0 : CommAlgCat.{0} ℂ := CommAlgCat.of ℂ ℂ

/-- The transposition `u = (0 1)`. -/
abbrev u : S3 := Equiv.swap 0 1

/-- The transposition `(1 2)`. -/
abbrev t : S3 := Equiv.swap 1 2

/-- The 3-cycle `c = (0 1)(1 2)`. -/
abbrev c3 : S3 := Equiv.swap 0 1 * Equiv.swap 1 2

lemma conj_u_conj_u (x : S3) : u * (u * x * u⁻¹) * u⁻¹ = x := by
  revert x
  decide

/-- `θ^∨ = Int(u)` on the constant group functor `S₃`. -/
def thetaU : Aut N3 :=
  (Functor.const _).mapIso
    (MulEquiv.toGrpIso (X := GrpCat.of S3) (Y := GrpCat.of S3) (MulAut.conj u))

lemma thetaU_mul_self : thetaU * thetaU = 1 :=
  Iso.ext (NatTrans.ext (funext fun _ => GrpCat.ext fun x => conj_u_conj_u x))

lemma conjAe_ne_one : Complex.conjAe ≠ 1 := fun h => by
  have h' := DFunLike.congr_fun h Complex.I
  simp only [Complex.conjAe_coe, Complex.conj_I, AlgEquiv.one_apply] at h'
  exact absurd (congrArg Complex.im h') (by norm_num)

lemma conjAe_mul_self : Complex.conjAe * Complex.conjAe = 1 :=
  AlgEquiv.ext fun z => Complex.conj_conj z

/-- The trivial action, `θ^∨ = id` (split case). -/
abbrev act1 : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3 := 1

/-- The action of the inner involution `θ^∨ = Int(u)`. -/
abbrev actU : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3 := involutionAction thetaU thetaU_mul_self

/-- `σ = (g, conj) ∈ G^L(ℂ)`. -/
def sig (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3) (g : S3) : SemidirectLGroup act R0 := ⟨g, Complex.conjAe⟩

/-- `θ^∨ = act(conj)` on `G^∨(ℂ) = S₃`. -/
def th (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3) (g : S3) : S3 := ((act Complex.conjAe).hom.app R0).hom g

@[simp] lemma sig_left (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3) (g : S3) : (sig act g).left = g := rfl

@[simp] lemma sig_right (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3) (g : S3) :
    (sig act g).right = Complex.conjAe := rfl

lemma sig_eq (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3) (g : S3) :
    sig act g = (SemidirectProduct.inl g : SemidirectLGroup act R0) *
      SemidirectProduct.inr Complex.conjAe :=
  (SemidirectProduct.inl_left_mul_inr_right (sig act g)).symm

lemma inl_mul_sig (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3) (n g : S3) :
    (SemidirectProduct.inl n : SemidirectLGroup act R0) * sig act g = sig act (n * g) := by
  rw [sig_eq, sig_eq, ← mul_assoc, ← map_mul]

lemma sig_mul_inl (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3) (n g : S3) :
    sig act g * (SemidirectProduct.inl n : SemidirectLGroup act R0) = sig act (g * th act n) :=
  SemidirectProduct.ext rfl (mul_one _)

lemma conj_sig (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N3) (n g : S3) :
    (SemidirectProduct.inl n : SemidirectLGroup act R0) * sig act g *
      (SemidirectProduct.inl n : SemidirectLGroup act R0)⁻¹ = sig act (n * g * th act n⁻¹) := by
  rw [inl_mul_sig, ← map_inv, sig_mul_inl]

lemma th_actU (g : S3) (e : involutionAction thetaU thetaU_mul_self Complex.conjAe = thetaU) :
    th actU g = u * g * u⁻¹ := by
  unfold th
  rw [e]
  rfl

/-- `(u, conj)` is an involution of `G^L` for `θ^∨ = id`. -/
lemma sig_u_mem : sig act1 u ∈ lGroupInvolutions act1 R0 :=
  ⟨rfl, SemidirectProduct.ext (show u * u = 1 by decide) conjAe_mul_self⟩

/-- Characterisation: the action defined by an involution `θ^∨` sends `conj` to `θ^∨`.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem involutionAction_conjAe_eq {E : Type} [CommRing E] {N : CommAlgCat.{0} E ⥤ GrpCat.{0}}
    (θ : Aut N) (hθ : θ * θ = 1) : involutionAction θ hθ Complex.conjAe = θ :=
  if_neg conjAe_ne_one

/-- Test (`G^∨ = S₃`, `θ^∨ = id`): `(u, conj)` is an involution in `G^L_{-1}`, `(c, conj)`
with `c` a 3-cycle is not (`c² ≠ 1`).
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem lGroupInvolutions_split_S3 :
    sig act1 u ∈ lGroupInvolutions act1 R0 ∧ sig act1 c3 ∉ lGroupInvolutions act1 R0 := by
  refine ⟨⟨rfl, SemidirectProduct.ext (show u * u = 1 by decide) conjAe_mul_self⟩, fun h => ?_⟩
  exact (show c3 * c3 ≠ 1 by decide) (congrArg SemidirectProduct.left h.2)

/-- Non-instance: the identity of `G^L` is not in `G^L_{-1}`, for every `G^∨`, `θ^∨` and `R`.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem one_not_mem_lGroupInvolutions {E : Type} [CommRing E] {N : CommAlgCat.{0} E ⥤ GrpCat.{0}}
    (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N) (R : CommAlgCat.{0} E) :
    (1 : SemidirectLGroup act R) ∉ lGroupInvolutions act R :=
  fun h => conjAe_ne_one h.1.symm

/-- Characterisation (`θ^∨ = id`): the involutions `((0 1), conj)` and `((1 2), conj)` define the
same element of `Σ` (conjugate by `(0 2) ∈ G^∨`).
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem involutionClasses_split_transpositions :
    ∃ (hu : sig act1 u ∈ lGroupInvolutions act1 R0)
      (ht : sig act1 t ∈ lGroupInvolutions act1 R0),
      (Quotient.mk _ ⟨sig act1 u, hu⟩ : InvolutionClasses act1 R0) =
        Quotient.mk _ ⟨sig act1 t, ht⟩ :=
  ⟨⟨rfl, SemidirectProduct.ext (show u * u = 1 by decide) conjAe_mul_self⟩,
    ⟨rfl, SemidirectProduct.ext (show t * t = 1 by decide) conjAe_mul_self⟩,
    Quotient.sound ⟨(Equiv.swap 0 2 : S3), (conj_sig act1 _ _).trans
      (congrArg (sig act1) (show Equiv.swap 0 2 * u * (Equiv.swap 0 2)⁻¹ = t by decide))⟩⟩

/-- Non-instance (`θ^∨ = id`): `(1, conj)` and `((0 1), conj)` define different elements of `Σ`
(`Σ` is not a point: the split form and the other real form of `S₃ ⋊ ℤ/2`).
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem involutionClasses_split_one_ne_transposition
    (h1 : sig act1 1 ∈ lGroupInvolutions act1 R0) (hu : sig act1 u ∈ lGroupInvolutions act1 R0) :
    (Quotient.mk _ ⟨sig act1 1, h1⟩ : InvolutionClasses act1 R0) ≠
      Quotient.mk _ ⟨sig act1 u, hu⟩ := by
  intro h
  obtain ⟨n, hn⟩ := Quotient.exact h
  have h' := congrArg SemidirectProduct.left ((conj_sig act1 n 1).symm.trans hn)
  exact (show ∀ n : S3, n * 1 * n⁻¹ ≠ u by decide) n h'

/-- Characterisation (`θ^∨ = Int(u)`): `(1, conj)` and `(c, conj)`, `c` a 3-cycle, are involutions
and define the same element of `Σ`: `(n, 1)(1, conj)(n, 1)⁻¹ = (n θ^∨(n)⁻¹, conj)` (twisted
conjugacy; `1` and `c` are not conjugate in `S₃`).
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem involutionClasses_inner_one_eq_threeCycle :
    ∃ (h1 : sig actU 1 ∈ lGroupInvolutions actU R0)
      (hc : sig actU c3 ∈ lGroupInvolutions actU R0),
      (Quotient.mk _ ⟨sig actU 1, h1⟩ : InvolutionClasses actU R0) =
        Quotient.mk _ ⟨sig actU c3, hc⟩ := by
  have e : involutionAction thetaU thetaU_mul_self Complex.conjAe = thetaU := if_neg conjAe_ne_one
  have hmem (g : S3) (hg : g * (u * g * u⁻¹) = 1) : sig actU g ∈ lGroupInvolutions actU R0 :=
    ⟨rfl, SemidirectProduct.ext (by change g * th actU g = 1; rwa [th_actU g e])
      conjAe_mul_self⟩
  obtain ⟨n, hn⟩ : ∃ n : S3, n * 1 * (u * n⁻¹ * u⁻¹) = c3 := by decide
  refine ⟨hmem 1 (by decide), hmem c3 (by decide), Quotient.sound ⟨n, ?_⟩⟩
  change (SemidirectProduct.inl n : SemidirectLGroup actU R0) * sig actU 1 *
    (SemidirectProduct.inl n : SemidirectLGroup actU R0)⁻¹ = sig actU c3
  rw [conj_sig, th_actU _ e, hn]

/-- Test (`θ^∨ = id`, `σ = (u, conj)`): `K^∨_σ = Z(u)`: `u ∈ K^∨_σ` and the 3-cycle is not.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem symmetricSubgroup_split_S3 :
    u ∈ symmetricSubgroup act1 (sig act1 u) ∧ c3 ∉ symmetricSubgroup act1 (sig act1 u) := by
  refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, fun h => ?_⟩
  · rw [inl_mul_sig, sig_mul_inl]
    rfl
  · have h2 := Subgroup.mem_centralizer_singleton_iff.1 h
    rw [inl_mul_sig, sig_mul_inl] at h2
    exact (show c3 * u ≠ u * c3 by decide) (congrArg SemidirectProduct.left h2)

/-- Test (`θ^∨ = Int(u)`): `K^∨_{(u, conj)}` is all of `S₃` (the fixed points of
`Int(u) ∘ θ^∨ = id`, so the 3-cycle lies in it), while `K^∨_{(1, conj)} = (S₃)^{θ^∨} = Z(u)`
does not contain it.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem symmetricSubgroup_inner_S3 :
    c3 ∈ symmetricSubgroup actU (sig actU u) ∧ c3 ∉ symmetricSubgroup actU (sig actU 1) := by
  have e : involutionAction thetaU thetaU_mul_self Complex.conjAe = thetaU := if_neg conjAe_ne_one
  refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, fun h => ?_⟩
  · rw [inl_mul_sig, sig_mul_inl, th_actU _ e]
    exact congrArg (sig actU) (show c3 * u = u * (u * c3 * u⁻¹) by decide)
  · have h2 := Subgroup.mem_centralizer_singleton_iff.1 h
    rw [inl_mul_sig, sig_mul_inl, th_actU _ e] at h2
    exact (show c3 * 1 ≠ 1 * (u * c3 * u⁻¹) by decide) (congrArg SemidirectProduct.left h2)

/-- Test (`θ^∨ = id`, `σ = (u, conj)`), for the group functor `K^∨_σ ↪ G^∨` at `R = ℂ`: `u`
lies in the image of `K^∨_σ(ℂ)` and the 3-cycle does not.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
theorem symmetricSubgroupFunctor_split_S3 :
    (∃ k, ((symmetricSubgroupIncl act1 ⟨sig act1 u, sig_u_mem⟩).app R0).hom k = u) ∧
      ∀ k, ((symmetricSubgroupIncl act1 ⟨sig act1 u, sig_u_mem⟩).app R0).hom k ≠ c3 := by
  refine ⟨⟨(⟨u, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩ :
    symmetricSubgroup act1 (sig act1 u)), rfl⟩, fun k hk => ?_⟩
  · exact (inl_mul_sig act1 u u).trans ((sig_mul_inl act1 u u).symm)
  · obtain ⟨x, hx⟩ := k
    let y : S3 := x
    have h2 : y * u = u * y :=
      congrArg SemidirectProduct.left (Subgroup.mem_centralizer_singleton_iff.1 hx)
    have hy : y = c3 := hk
    rw [hy] at h2
    exact (show c3 * u ≠ u * c3 by decide) h2

end RealFormSanity
