import Canon.Published.VecG.CohomologousIso
import Canon.RingTheory.TwistedGroupAlgebra.Sanity
import Canon.TensorCat.VecG.TwistedCochain.Sanity

/-!
# Tests for the isomorphisms of twisted group algebras

The tests compute the matrix of the isomorphism and of its inverse, and show that two of the
isomorphisms compose to a third. Every isomorphism between the twisted group algebras of one
subgroup has this form, for exactly one cochain `c`, so two of these algebras are isomorphic exactly
when their cochains are cohomologous. For the trivial 3-cocycle the scalars are those of an
isomorphism of ordinary twisted group algebras.

The examples are the algebras `ℚ[x] / (x ^ 2 - r)`, the twisted group algebras of the group with two
elements over `ℚ`: the one for `4` is isomorphic to the one for `1`, the one for `-1` is not.
-/

namespace Published.VecG

namespace CohomologousIsoSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG
open scoped MonObj

section General

variable {k : Type} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {L : Subgroup G} [Finite L] {ψ ψ' ψ'' : L → L → kˣ} (hψ : IsTwistedCochain ω L ψ)
  (hψ' : IsTwistedCochain ω L ψ') (hψ'' : IsTwistedCochain ω L ψ'')

open scoped Classical in
/-- The matrix of a rescaling. -/
theorem mat_rescale (c : L → kˣ) (a b : L) :
    mat (rescale ω c).hom a b = if a = b then (c a : k) else 0 := by
  rw [rescale, monoIso_hom, mat_mono_apply]
  rfl

open scoped Classical in
/-- The isomorphism is diagonal, with the entry `c a` in degree `a`. -/
theorem mat_hom (c : L → kˣ) (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b) (a b : L) :
    mat (cohomologousIso hψ hψ' c hc).hom.hom a b = if a = b then (c a : k) else 0 :=
  mat_rescale c a b

open scoped Classical in
/-- The inverse is diagonal, with the entry `(c a)⁻¹` in degree `a`. -/
theorem mat_inv (c : L → kˣ) (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b) (a b : L) :
    mat (cohomologousIso hψ hψ' c hc).inv.hom a b = if a = b then (c a : k)⁻¹ else 0 := by
  change mat (rescale ω c).inv a b = _
  rw [rescale, monoIso_inv, mat_mono_apply, ← Units.val_inv_eq_inv_val]
  rfl

/-- The composite of two of the isomorphisms rescales by the product of the two cochains. -/
theorem trans_eq (c c' : L → kˣ) (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b)
    (hc' : ∀ a b : L, ψ' a b * c' (a * b) = c' a * c' b * ψ'' a b) :
    ∃ h, cohomologousIso hψ hψ' c hc ≪≫ cohomologousIso hψ' hψ'' c' hc' =
      cohomologousIso hψ hψ'' (c * c') h := by
  refine ⟨fun a b => ?_, Iso.ext (Mon.Hom.ext ?_)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ← mul_assoc, hc, mul_assoc, hc',
      mul_mul_mul_comm (c a) (c' a), mul_assoc (c a * c b)]
  · change (rescale ω c).hom ≫ (rescale ω c').hom = (rescale ω (c * c')).hom
    refine hom_ext fun (a b : L) => ?_
    classical
    rw [mat_comp_rescale, mat_rescale, mat_rescale]
    split_ifs with h
    · subst h
      rfl
    · exact zero_mul _

/-- Every isomorphism of twisted group algebras of one subgroup rescales the basis vectors, by a
cochain `c` that it determines. -/
theorem existsUnique_eq (e : twistedGroupAlgebra ω L ψ hψ ≅ twistedGroupAlgebra ω L ψ' hψ') :
    ∃! c : L → kˣ, ∃ hc, e = cohomologousIso hψ hψ' c hc := by
  classical
  let f : subgroupObj ω L ⟶ subgroupObj ω L := e.hom.hom
  let g : subgroupObj ω L ⟶ subgroupObj ω L := e.inv.hom
  have hfg : f ≫ g = 𝟙 (subgroupObj ω L) := congrArg Mon.Hom.hom e.hom_inv_id
  have hne (h : subgroupObj ω L ⟶ subgroupObj ω L) {a b : L} (hab : a ≠ b) : mat h a b = 0 :=
    mat_eq_zero h fun h => hab (Subtype.ext h)
  have h1 (a : L) : mat f a a * mat g a a = 1 := by
    have h2 : mat (f ≫ g) a a = mat (𝟙 (subgroupObj ω L)) a a := by rw [hfg]
    rw [mat_comp_apply, mat_id, Matrix.one_apply_eq] at h2
    let _ := Fintype.ofFinite L
    exact (Fintype.sum_eq_single (f := fun b : L => mat f a b * mat g b a) a
      fun b hb => by rw [hne f (Ne.symm hb), zero_mul]).symm.trans h2
  let c : L → kˣ := fun a => Units.mkOfMulEqOne _ _ (h1 a)
  have hf : f = (rescale ω c).hom := hom_ext fun (a b : L) => by
    rw [mat_rescale]
    split_ifs with h
    · subst h
      rfl
    · exact hne f h
  have hc (a b : L) : ψ a b * c (a * b) = c a * c b * ψ' a b := by
    have h2 : twistedMul ω L ψ ≫ f = (f ⊗ₘ f) ≫ twistedMul ω L ψ' := e.hom.isMonHom_hom.mul_hom
    have h3 : mat (twistedMul ω L ψ ≫ (rescale ω c).hom) ((a, b) : L × L) (a * b : L) =
        mat (((rescale ω c).hom ⊗ₘ (rescale ω c).hom) ≫ twistedMul ω L ψ') ((a, b) : L × L)
          (a * b : L) := by
      rw [← hf, h2]
    rw [mat_comp_rescale, mat_rescale_tensor_comp, mat_twistedMul, mat_twistedMul, if_pos rfl,
      if_pos rfl] at h3
    exact_mod_cast h3
  refine ⟨c, ⟨hc, Iso.ext (Mon.Hom.ext hf)⟩, ?_⟩
  rintro c' ⟨hc', rfl⟩
  funext a
  refine Units.ext ?_
  exact ((mat_hom hψ hψ' c' hc' a a).trans (if_pos rfl)).symm

/-- Two twisted group algebras of one subgroup are isomorphic exactly when their cochains are
cohomologous. -/
theorem nonempty_iso_iff :
    Nonempty (twistedGroupAlgebra ω L ψ hψ ≅ twistedGroupAlgebra ω L ψ' hψ') ↔
      IsCohomologousCochain ψ' ψ := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨c, ⟨hc, -⟩, -⟩ := existsUnique_eq hψ hψ' e
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨cohomologousIso hψ hψ' c hc⟩

end General

section Ordinary

variable {k : Type} [Field k] {G : Type} [Group G] {L : Subgroup G} [Finite L] {ψ ψ' : L → L → kˣ}

/-- For `ω = 1` the scalars in the degrees of `L` are those of an isomorphism of the ordinary
twisted group algebras, with the product `e_a * e_b = ψ a b • e_(a * b)` of their basis vectors. -/
theorem exists_algEquiv (hψ : IsTwistedCochain (1 : groupCohomology.mulCocycles₃ G kˣ) L ψ)
    (hψ' : IsTwistedCochain (1 : groupCohomology.mulCocycles₃ G kˣ) L ψ') (c : L → kˣ)
    (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b) :
    ∃ φ : TwistedGroupAlgebra k ψ ≃ₐ[k] TwistedGroupAlgebra k ψ', ∀ a : L,
      φ (TwistedGroupAlgebra.of ψ a) =
        mat (cohomologousIso hψ hψ' c hc).hom.hom a a • TwistedGroupAlgebra.of ψ' a := by
  obtain rfl : ψ = fun a b => ψ' a b * (c a * c b * (c (a * b))⁻¹) :=
    funext fun a => funext fun b => by
      rw [← mul_assoc, eq_mul_inv_iff_mul_eq, hc, mul_comm]
  obtain ⟨φ, hφ⟩ := TwistedGroupAlgebraSanity.exists_algEquiv_coboundary ψ' c
  refine ⟨φ, fun a => ?_⟩
  rw [hφ, mat_hom, if_pos rfl]

end Ordinary

section Quadratic

open SmallCocycles

/-- The cochain on the group with two elements whose twisted group algebra is `ℚ[x] / (x ^ 2 - r)`:
it is `r` at the pair of generators and `1` elsewhere. -/
def quadratic (r : ℚˣ) (a b : (⊤ : Subgroup (Multiplicative (ZMod 2)))) : ℚˣ :=
  if a.1 = gen₂ ∧ b.1 = gen₂ then r else 1

/-- The generator of the group with two elements, in the whole group as a subgroup. -/
abbrev gen : (⊤ : Subgroup (Multiplicative (ZMod 2))) :=
  ⟨gen₂, trivial⟩

/-- The elements of the group with two elements. -/
theorem eq_one_or (a : (⊤ : Subgroup (Multiplicative (ZMod 2)))) : a = 1 ∨ a = gen :=
  ((by decide : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = gen₂) a.1).imp Subtype.ext Subtype.ext

/-- The cochain is a 2-cocycle. -/
theorem isTwistedCochain_quadratic (r : ℚˣ) :
    IsTwistedCochain (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) ⊤
      (quadratic r) := by
  have h1 : (1 : Multiplicative (ZMod 2)) ≠ gen₂ := by decide
  have h2 : gen₂ * gen₂ = 1 := by decide
  intro a b c
  rcases eq_one_or a with rfl | rfl <;> rcases eq_one_or b with rfl | rfl <;>
    rcases eq_one_or c with rfl | rfl <;> simp [quadratic, h1, h2]

/-- The cochain that is `2` at the generator and `1` at the identity. -/
def root (a : (⊤ : Subgroup (Multiplicative (ZMod 2)))) : ℚˣ :=
  if a.1 = gen₂ then Units.mk0 2 two_ne_zero else 1

/-- The cochains for `4` and `1` differ by the coboundary of `root`. -/
theorem quadratic_mul_root (a b : (⊤ : Subgroup (Multiplicative (ZMod 2)))) :
    quadratic (Units.mk0 4 four_ne_zero) a b * root (a * b) =
      root a * root b * quadratic 1 a b := by
  have h1 : (1 : Multiplicative (ZMod 2)) ≠ gen₂ := by decide
  have h2 : gen₂ * gen₂ = 1 := by decide
  rcases eq_one_or a with rfl | rfl <;> rcases eq_one_or b with rfl | rfl <;>
    simp [quadratic, root, h1, h2, Units.ext_iff]
  norm_num

/-- The isomorphism `ℚ[x] / (x ^ 2 - 4) ≅ ℚ[x] / (x ^ 2 - 1)` sends `x` to `2 * x`. -/
theorem mat_quadratic : mat (cohomologousIso (isTwistedCochain_quadratic _)
    (isTwistedCochain_quadratic 1) root quadratic_mul_root).hom.hom gen gen = 2 :=
  (mat_hom _ _ root quadratic_mul_root gen gen).trans (by simp [root])

/-- The field `ℚ(i)` is not isomorphic to `ℚ[x] / (x ^ 2 - 1)`. -/
theorem isEmpty_iso_quadratic :
    IsEmpty (twistedGroupAlgebra 1 ⊤ (quadratic (-1)) (isTwistedCochain_quadratic (-1)) ≅
      twistedGroupAlgebra 1 ⊤ (quadratic 1) (isTwistedCochain_quadratic 1)) := by
  refine not_nonempty_iff.1 fun h => ?_
  obtain ⟨c, hc⟩ := (nonempty_iso_iff _ _).1 h
  have h1 : (1 : Multiplicative (ZMod 2)) ≠ gen₂ := by decide
  have h2 : gen₂ * gen₂ = 1 := by decide
  have h3 : gen * gen = 1 := Subtype.ext h2
  have e1 := congrArg Units.val (hc 1 1)
  have e2 := congrArg Units.val (hc gen gen)
  rw [h3] at e2
  simp [quadratic, h1] at e1 e2
  rw [e1, Units.val_one] at e2
  nlinarith [mul_self_nonneg (c gen : ℚ)]

end Quadratic

end CohomologousIsoSanity

end Published.VecG
