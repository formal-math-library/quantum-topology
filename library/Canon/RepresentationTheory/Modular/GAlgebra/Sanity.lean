import Canon.RepresentationTheory.Modular.Block
import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Projection

noncomputable section

open scoped MonoidAlgebra

namespace GAlgebraSanity

/-- The fixed points `A^H` of a G-algebra form an `R`-subalgebra. -/
theorem exists_subalgebra_fixedPoints {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Monoid G] (α : G →* (A ≃ₐ[R] A)) (H : Submonoid G) :
    ∃ S : Subalgebra R A, (S : Set A) = {a | ∀ h ∈ H, α h a = a} :=
  ⟨{ carrier := {a | ∀ h ∈ H, α h a = a}
     mul_mem' := fun ha hb h hh => by rw [map_mul, ha h hh, hb h hh]
     one_mem' := fun h _ => map_one _
     add_mem' := fun ha hb h hh => by rw [map_add, ha h hh, hb h hh]
     zero_mem' := fun h _ => map_zero _
     algebraMap_mem' := fun r h _ => AlgEquiv.commutes _ r }, rfl⟩

/-- `RG` is an interior G-algebra through the inclusion `g ↦ g` of `G` in `RG`. -/
theorem of_toHomUnits_apply {R G : Type*} [CommSemiring R] [Group G] (g : G) :
    ((MonoidAlgebra.of R G).toHomUnits g : R[G]) = MonoidAlgebra.single g 1 := by
  rw [MonoidHom.coe_toHomUnits, MonoidAlgebra.of_apply]

/-- Characterisation: the block `B = e·RG` of a central idempotent `e` is interior through
`g ↦ e g`. -/
theorem blockInterior_apply {R G : Type*} [CommSemiring R] [Group G] {e : R[G]}
    (he : IsIdempotentElem e) (hc : IsMulCentral e) (g : G) :
    (MonoidAlgebra.blockInterior he hc g : he.Corner).1 = e * MonoidAlgebra.of R G g :=
  rfl

/-- Degenerate: for `e = 1` the block is `RG` and its interior structure is
`(of R G).toHomUnits`. -/
theorem blockInterior_one {R G : Type*} [CommSemiring R] [Group G] (g : G) :
    (MonoidAlgebra.blockInterior (IsIdempotentElem.one : IsIdempotentElem (1 : R[G]))
      (Set.mem_center_iff.1 Set.one_mem_center) g : IsIdempotentElem.one.Corner).1 =
      ((MonoidAlgebra.of R G).toHomUnits g : R[G]) :=
  one_mul _

/-- The stabiliser of `1 ∈ RG` under `(g₁, g₂)x = g₁ x g₂⁻¹` is exactly `δ(G)`. -/
theorem stabilizer_one_eq_range_diag {R G : Type*} [CommSemiring R] [Nontrivial R] [Group G] :
    {p : G × G | MonoidAlgebra.of R G p.1 * 1 * MonoidAlgebra.of R G p.2⁻¹ = 1} =
      Set.range (MonoidHom.diag G) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_range, mul_one]
  rw [← map_mul, ← map_one (MonoidAlgebra.of R G)]
  constructor
  · intro h
    exact ⟨p.1, Prod.ext rfl (mul_inv_eq_one.1 (MonoidAlgebra.of_injective h))⟩
  · rintro ⟨g, rfl⟩
    show MonoidAlgebra.of R G (g * g⁻¹) = MonoidAlgebra.of R G 1
    rw [mul_inv_cancel]

/-- Characterisation: the image of `δ` is the diagonal subgroup `{(g₁, g₂) | g₁ = g₂}`. -/
theorem range_diag {G : Type*} [Group G] :
    ((MonoidHom.diag G).range : Set (G × G)) = {p | p.1 = p.2} := by
  ext p
  refine ⟨?_, fun h => ⟨p.1, Prod.ext rfl h⟩⟩
  rintro ⟨g, rfl⟩
  rfl

section Conj

variable {R M A : Type*} [CommSemiring R] [Monoid M] [Semiring A] [Algebra R A]

/-- Characterisation: `g` acts on `A` by `a ↦ u(g) a u(g)⁻¹`. -/
theorem conjAlgAut_apply (u : M →* Aˣ) (g : M) (a : A) :
    u.conjAlgAut R g a = u g * a * ↑(u g)⁻¹ :=
  ConjAct.units_smul_def _ _

/-- Characterisation: `a` is fixed by every `g` exactly when it commutes with every `u(g)`. -/
theorem conjAlgAut_fixed_iff (u : M →* Aˣ) (a : A) :
    (∀ g, u.conjAlgAut R g a = a) ↔ ∀ g, (u g : A) * a = a * u g := by
  simp only [conjAlgAut_apply, Units.mul_inv_eq_iff_eq_mul]

end Conj

/-- The fixed points `(RG)^G` of the conjugation action are exactly the centre `Z(RG)`. -/
theorem conjAlgAut_fixed_iff_mem_center {R G : Type*} [CommSemiring R] [Group G] (x : R[G]) :
    (∀ g, MonoidAlgebra.conjAlgAut R G g x = x) ↔ x ∈ Subsemiring.center R[G] := by
  rw [MonoidAlgebra.conjAlgAut, conjAlgAut_fixed_iff, Subsemiring.mem_center_iff]
  simp only [MonoidHom.coe_toHomUnits]
  refine ⟨fun h y => ?_, fun h g => h _⟩
  induction y using MonoidAlgebra.induction_on with
  | of g => exact h g
  | add y z hy hz => rw [add_mul, mul_add, hy, hz]
  | smul r y hy => rw [smul_mul_assoc, mul_smul_comm, hy]

/-- The symmetric group on three letters, a nonabelian group. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- Non-instance: conjugation on `ℚS₃` is not the trivial action (`(01)` moves `(12)`). -/
theorem conjAlgAut_ne_trivial :
    MonoidAlgebra.conjAlgAut ℚ S3 (Equiv.swap 0 1) (MonoidAlgebra.of ℚ S3 (Equiv.swap 1 2)) ≠
      MonoidAlgebra.of ℚ S3 (Equiv.swap 1 2) := by
  rw [MonoidAlgebra.conjAlgAut, conjAlgAut_apply, MonoidHom.coe_toHomUnits, ← map_inv,
    MonoidHom.coe_toHomUnits, ← map_mul, ← map_mul]
  intro h
  exact absurd (MonoidAlgebra.of_injective h) (by decide)

section End

variable {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V)

/-- `ᵍf = ρ(g) f ρ(g)⁻¹`. -/
theorem rep_conjAlgAut_apply (g : G) (f : Module.End R V) :
    ρ.conjAlgAut g f = ρ g * f * ρ g⁻¹ := by
  rw [Representation.conjAlgAut, conjAlgAut_apply, ← map_inv, Representation.asGroupHom_apply,
    Representation.asGroupHom_apply]

/-- The identity `1_U` is a fixed point of `End_R(U)`. -/
theorem rep_conjAlgAut_one (g : G) : ρ.conjAlgAut g 1 = 1 := by
  rw [rep_conjAlgAut_apply, mul_one, ← map_mul, mul_inv_cancel, map_one]

/-- Characterisation: the fixed points `End_R(U)^G` are the `G`-equivariant endomorphisms. -/
theorem rep_conjAlgAut_fixed_iff (f : Module.End R V) :
    (∀ g, ρ.conjAlgAut g f = f) ↔ ∀ g, ρ g * f = f * ρ g := by
  rw [Representation.conjAlgAut, conjAlgAut_fixed_iff]
  simp only [Representation.asGroupHom_apply]

/-- Agreement with Mathlib: `ᵍf` is `Representation.linHom ρ ρ g f`, the `G`-module `End_R(U)`. -/
theorem rep_conjAlgAut_eq_linHom (g : G) (f : Module.End R V) :
    ρ.conjAlgAut g f = ρ.linHom ρ g f := by
  rw [rep_conjAlgAut_apply, Representation.linHom_apply]
  rfl

/-- Characterisation: `ρ : RG → End_R(U)` is a homomorphism of G-algebras, `RG` by conjugation. -/
theorem asAlgebraHom_isEquivariant :
    ρ.asAlgebraHom.IsEquivariant (MonoidAlgebra.conjAlgAut R G) ρ.conjAlgAut := by
  intro g x
  rw [rep_conjAlgAut_apply, MonoidAlgebra.conjAlgAut, conjAlgAut_apply, ← map_inv,
    MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, map_mul, map_mul,
    Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]

end End

/-- The identity is a homomorphism of G-algebras from any G-algebra to itself. -/
theorem id_isEquivariant {R G A : Type*} [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]
    (α : G →* (A ≃ₐ[R] A)) : (AlgHom.id R A).IsEquivariant α α :=
  fun _ _ => rfl

/-- Non-instance: the identity of `ℚS₃` is not a G-algebra map from conjugation to the trivial
action. -/
theorem not_id_isEquivariant_trivial :
    ¬ (AlgHom.id ℚ ℚ[S3]).IsEquivariant (MonoidAlgebra.conjAlgAut ℚ S3) 1 := fun h =>
  conjAlgAut_ne_trivial (h _ _)

section Averaging

variable {R G : Type*} [CommSemiring R] [Group G]

/-- Characterisation: `x K = K` for `x ∈ K`. -/
theorem of_mul_subgroupSum (K : Subgroup G) [Fintype K] (x : G) (hx : x ∈ K) :
    MonoidAlgebra.of R G x * MonoidAlgebra.subgroupSum R K = MonoidAlgebra.subgroupSum R K := by
  rw [MonoidAlgebra.subgroupSum, Finset.mul_sum]
  exact Fintype.sum_bijective (fun y : K => ⟨x, hx⟩ * y) (Group.mulLeft_bijective _) _ _
    fun y => (map_mul _ _ _).symm

/-- Characterisation: `K · K = |K| K`. -/
theorem subgroupSum_mul_self (K : Subgroup G) [Fintype K] :
    MonoidAlgebra.subgroupSum R K * MonoidAlgebra.subgroupSum R K =
      (Fintype.card K : R) • MonoidAlgebra.subgroupSum R K := by
  calc MonoidAlgebra.subgroupSum R K * MonoidAlgebra.subgroupSum R K
      = ∑ x : K, MonoidAlgebra.of R G x * MonoidAlgebra.subgroupSum R K := Finset.sum_mul _ _ _
    _ = ∑ _x : K, MonoidAlgebra.subgroupSum R K :=
        Finset.sum_congr rfl fun x _ => of_mul_subgroupSum K x x.2
    _ = (Fintype.card K : R) • MonoidAlgebra.subgroupSum R K := by
        rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- Degenerate: the sum over the trivial subgroup is `1`. -/
theorem subgroupSum_bot : MonoidAlgebra.subgroupSum R (⊥ : Subgroup G) = 1 := by
  rw [MonoidAlgebra.subgroupSum, Fintype.sum_unique]
  exact map_one (MonoidAlgebra.of R G)

/-- Characterisation: `e_K` is an idempotent. -/
theorem isIdempotentElem_averagingIdempotent (K : Subgroup G) [Fintype K]
    [Invertible (Fintype.card K : R)] :
    IsIdempotentElem (MonoidAlgebra.averagingIdempotent R K) := by
  unfold IsIdempotentElem MonoidAlgebra.averagingIdempotent
  rw [smul_mul_smul_comm, subgroupSum_mul_self, smul_smul, mul_assoc, invOf_mul_self, mul_one]

/-- Characterisation: `x e_K = e_K` for `x ∈ K`. -/
theorem of_mul_averagingIdempotent (K : Subgroup G) [Fintype K] [Invertible (Fintype.card K : R)]
    (x : G) (hx : x ∈ K) :
    MonoidAlgebra.of R G x * MonoidAlgebra.averagingIdempotent R K =
      MonoidAlgebra.averagingIdempotent R K := by
  rw [MonoidAlgebra.averagingIdempotent, mul_smul_comm, of_mul_subgroupSum K x hx]

/-- Agreement with Mathlib: `e_K` is `GroupAlgebra.average R K` pushed forward along `K ↪ G`. -/
theorem mapDomain_average (K : Subgroup G) [Fintype K] [Invertible (Fintype.card K : R)] :
    MonoidAlgebra.mapDomain K.subtype (GroupAlgebra.average R K) =
      MonoidAlgebra.averagingIdempotent R K := by
  have h := map_sum (MonoidAlgebra.mapDomainRingHom R K.subtype)
    (fun x : K => MonoidAlgebra.single x (1 : R)) Finset.univ
  simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    Subgroup.coe_subtype] at h
  simp only [GroupAlgebra.average, MonoidAlgebra.averagingIdempotent,
    MonoidAlgebra.subgroupSum, MonoidAlgebra.mapDomain_smul, MonoidAlgebra.of_apply, h,
    Subgroup.coe_subtype]

end Averaging

/-- `1 ∈ ℚ` is a primitive idempotent. -/
theorem isPrimitiveIdempotentElem_one_rat : IsPrimitiveIdempotentElem (1 : ℚ) :=
  ⟨IsIdempotentElem.one, one_ne_zero, fun _ _ _ _ hfg _ _ => mul_eq_zero.1 hfg⟩

/-- Degenerate: `0` is not a primitive idempotent (in any semiring). -/
theorem not_isPrimitiveIdempotentElem_zero {A : Type*} [Semiring A] :
    ¬ IsPrimitiveIdempotentElem (0 : A) :=
  fun h => h.ne_zero rfl

/-- The idempotents of the ring of dual numbers `ℚ[ε]/(ε²)` are `0` and `1`. -/
theorem dualNumber_idempotent_eq_zero_or_eq_one {x : DualNumber ℚ} (hx : IsIdempotentElem x) :
    x = 0 ∨ x = 1 := by
  have h1 : x.fst * x.fst = x.fst := by
    simpa using congrArg TrivSqZeroExt.fst hx.eq
  have h2 : x.fst * x.snd + x.snd * x.fst = x.snd := by
    simpa [mul_comm] using congrArg TrivSqZeroExt.snd hx.eq
  rcases mul_eq_zero.1 (show x.fst * (x.fst - 1) = 0 by rw [mul_sub, h1, mul_one, sub_self])
    with h | h
  · left
    rw [h] at h2
    exact TrivSqZeroExt.ext h (by simpa using h2.symm)
  · right
    have h' : x.fst = 1 := sub_eq_zero.1 h
    rw [h'] at h2
    exact TrivSqZeroExt.ext h' (by simp; linarith)

/-- In the product of `ℚ` with the ring of dual numbers `ℚ[ε]/(ε²)` the idempotent `(1, 0)` is
primitive, although it is the sum of the two orthogonal non-zero elements `(0, ε)` and
`(1, -ε)`: these are not idempotents, and only idempotent summands count. -/
theorem isPrimitiveIdempotentElem_prod_dualNumber :
    IsPrimitiveIdempotentElem ((1, 0) : ℚ × DualNumber ℚ) ∧
      ((0, DualNumber.eps) : ℚ × DualNumber ℚ) * (1, -DualNumber.eps) = 0 ∧
      ((1, -DualNumber.eps) : ℚ × DualNumber ℚ) * (0, DualNumber.eps) = 0 ∧
      ((0, DualNumber.eps) : ℚ × DualNumber ℚ) + (1, -DualNumber.eps) = (1, 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, Prod.mk_mul_mk, one_mul, zero_mul]
  · exact fun h => one_ne_zero (congrArg Prod.fst h)
  · rintro ⟨a, x⟩ ⟨b, y⟩ hf hg hfg hgf hsum
    have hx : IsIdempotentElem x := congrArg Prod.snd hf.eq
    have hy : IsIdempotentElem y := congrArg Prod.snd hg.eq
    have hxy : x + y = 0 := congrArg Prod.snd hsum
    have hab : a * b = 0 := congrArg Prod.fst hfg
    have h2 : (1 : DualNumber ℚ) + 1 ≠ 0 := fun h => by
      have := congrArg TrivSqZeroExt.fst h
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_zero] at this
      norm_num at this
    have hx0 : x = 0 := by
      rcases dualNumber_idempotent_eq_zero_or_eq_one hx with rfl | rfl
      · rfl
      · rcases dualNumber_idempotent_eq_zero_or_eq_one hy with rfl | rfl
        · rw [add_zero] at hxy
          exact hxy
        · exact absurd hxy h2
    have hy0 : y = 0 := by rw [hx0, zero_add] at hxy; exact hxy
    subst hx0 hy0
    rcases mul_eq_zero.1 hab with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [Prod.mk_mul_mk, zero_mul, mul_neg, DualNumber.eps_mul_eps, neg_zero]
    rfl
  · rw [Prod.mk_mul_mk, mul_zero, neg_mul, DualNumber.eps_mul_eps, neg_zero]
    rfl
  · rw [Prod.mk_add_mk, zero_add, add_neg_cancel]

/-- Non-instance: `1 = E₁₁ + E₂₂` is not primitive in `M₂(ℚ)`. -/
theorem not_isPrimitiveIdempotentElem_one_matrix :
    ¬ IsPrimitiveIdempotentElem (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have key := h.eq_zero_or_eq_zero !![1, 0; 0, 0] !![0, 0; 0, 1] ?_ ?_ ?_ ?_ ?_
  · rcases key with h1 | h1
    · have := congrFun (congrFun h1 0) 0
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.zero_apply, one_ne_zero] at this
    · have := congrFun (congrFun h1 1) 1
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.zero_apply, one_ne_zero] at this
  all_goals try unfold IsIdempotentElem
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.add_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, mul_one, mul_zero, add_zero, zero_add,
        Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true]

/-- `1 ∈ M₂(ℚ)` is a primitive central idempotent (the centre is `ℚ`), though not primitive. -/
theorem isPrimitiveCentralIdempotentElem_one_matrix :
    IsPrimitiveCentralIdempotentElem (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨Subsemiring.one_mem _, Subtype.ext (mul_one _),
    fun h => one_ne_zero (congrArg Subtype.val h), ?_⟩
  intro f g _ _ hfg _ _
  obtain ⟨c, hc⟩ : (f : Matrix (Fin 2) (Fin 2) ℚ) ∈ Set.range (Matrix.scalar (Fin 2)) := by
    rw [← Matrix.center_eq_range]; exact f.2
  obtain ⟨d, hd⟩ : (g : Matrix (Fin 2) (Fin 2) ℚ) ∈ Set.range (Matrix.scalar (Fin 2)) := by
    rw [← Matrix.center_eq_range]; exact g.2
  have h0 : Matrix.scalar (Fin 2) (c * d) = Matrix.scalar (Fin 2) (0 : ℚ) := by
    rw [map_mul, hc, hd, map_zero]; exact congrArg Subtype.val hfg
  rcases mul_eq_zero.1 (Matrix.scalar_inj.1 h0) with h | h
  · exact Or.inl (Subtype.ext (by rw [← hc, h, map_zero]; rfl))
  · exact Or.inr (Subtype.ext (by rw [← hd, h, map_zero]; rfl))

/-- Non-instance: `(1, 1) ∈ ℚ × ℚ` is not a primitive central idempotent. -/
theorem not_isPrimitiveCentralIdempotentElem_one_prod :
    ¬ IsPrimitiveCentralIdempotentElem (1 : ℚ × ℚ) := by
  rintro ⟨hc, h⟩
  have key := h.eq_zero_or_eq_zero ⟨(1, 0), Subsemiring.mem_center_iff.2 fun _ => mul_comm _ _⟩
    ⟨(0, 1), Subsemiring.mem_center_iff.2 fun _ => mul_comm _ _⟩ ?_ ?_ ?_ ?_ ?_
  · rcases key with h1 | h1
    · have := congrArg (fun x : Subsemiring.center (ℚ × ℚ) => (x : ℚ × ℚ).1) h1
      simp only [ZeroMemClass.coe_zero, Prod.fst_zero, one_ne_zero] at this
    · have := congrArg (fun x : Subsemiring.center (ℚ × ℚ) => (x : ℚ × ℚ).2) h1
      simp only [ZeroMemClass.coe_zero, Prod.snd_zero, one_ne_zero] at this
  all_goals try unfold IsIdempotentElem
  all_goals
    apply Subtype.ext
    ext <;> simp only [MulMemClass.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_zero,
      ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, AddMemClass.mk_add_mk, Prod.mk_add_mk,
      add_zero, zero_add, Prod.fst_one, Prod.snd_one]

/-- Degenerate: `0` is not a primitive central idempotent (in any semiring). -/
theorem not_isPrimitiveCentralIdempotentElem_zero {A : Type*} [Semiring A] :
    ¬ IsPrimitiveCentralIdempotentElem (0 : A) :=
  fun ⟨_, h⟩ => h.ne_zero rfl

/-- Agreement with `IsBlockIdempotent` (`Canon.RepresentationTheory.Modular.Block`, node
`rt-def-block-ring`): in a ring, the primitive central idempotents are the blocks. -/
theorem isPrimitiveCentralIdempotentElem_iff_isBlockIdempotent {A : Type*} [Ring A] (e : A) :
    IsPrimitiveCentralIdempotentElem e ↔ IsBlockIdempotent e := by
  constructor
  · rintro ⟨hc, hp⟩
    have hcm : IsMulCentral e := Set.mem_center_iff.1 hc
    have he : e * e = e := congrArg Subtype.val hp.isIdempotentElem
    refine ⟨he, hcm, fun h => hp.ne_zero (Subtype.ext h), fun f hf hfc hfe => ?_⟩
    have hfe' : e * f = f := (hcm.comm f).eq.trans hfe
    have hsub : e - f ∈ Subsemiring.center A := Subsemiring.mem_center_iff.2 fun a => by
      rw [mul_sub, sub_mul, (hcm.comm a).eq, (hfc.comm a).eq]
    rcases hp.eq_zero_or_eq_zero ⟨f, Set.mem_center_iff.2 hfc⟩ ⟨e - f, hsub⟩
      (Subtype.ext hf)
      (Subtype.ext (show (e - f) * (e - f) = e - f by
        rw [sub_mul, mul_sub, mul_sub, he, hfe', hfe, hf, sub_self, sub_zero]))
      (Subtype.ext (show f * (e - f) = 0 by rw [mul_sub, hfe, hf, sub_self]))
      (Subtype.ext (show (e - f) * f = 0 by rw [sub_mul, hfe', hf, sub_self]))
      (Subtype.ext (show f + (e - f) = e from add_sub_cancel f e)) with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (sub_eq_zero.1 (congrArg Subtype.val h)).symm
  · intro hb
    refine ⟨Set.mem_center_iff.2 hb.isMulCentral, Subtype.ext hb.isIdempotentElem,
      fun h => hb.ne_zero (congrArg Subtype.val h), ?_⟩
    rintro ⟨f, hfc⟩ ⟨g, hgc⟩ hf _ hfg _ hsum
    have hf' : f * f = f := congrArg Subtype.val hf
    have hsum' : f + g = e := congrArg Subtype.val hsum
    have hfg' : f * g = 0 := congrArg Subtype.val hfg
    rcases hb.eq_zero_or_eq f hf' (Set.mem_center_iff.1 hfc)
      (by rw [← hsum', mul_add, hf', hfg', add_zero]) with h | h
    · exact Or.inl (Subtype.ext h)
    · rw [h] at hsum'
      exact Or.inr (Subtype.ext (add_eq_left.1 hsum'))

section Brauer

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V)

/-- For `H = 1` nothing is factored out, since `1` has no proper subgroup. -/
theorem brauerKernel_bot : ρ.brauerKernel ⊥ = ⊥ :=
  iSup_eq_bot.2 fun _ => iSup_eq_bot.2 fun hK => absurd hK not_lt_bot

/-- `U(1) ≅ U^1`. -/
theorem nonempty_brauerQuotient_bot_equiv :
    Nonempty (ρ.brauerQuotient ⊥ ≃ₗ[R]
      Representation.invariants (ρ.comp (⊥ : Subgroup G).subtype)) :=
  ⟨Submodule.quotEquivOfEqBot _ (brauerKernel_bot ρ)⟩

/-- Characterisation: for a finite `H`, every `tr^H_K(u)` with `K < H` vanishes in `U(H)`. -/
theorem brauerKernel_relativeTrace (H K : Subgroup G) [Finite H] (hK : K < H)
    (u : Representation.invariants (ρ.comp K.subtype)) :
    ρ.relativeTrace K H u ∈ ρ.brauerKernel H :=
  (le_iSup₂ (f := fun K (_ : K < H) => LinearMap.range (ρ.relativeTrace K H)) K hK)
    (LinearMap.mem_range_self _ u)

/-- `Br^G_1 : U^G → U(1)` is injective. -/
theorem brauerMorphism_bot_injective : Function.Injective (ρ.brauerMorphism ⊥) := by
  rw [Representation.brauerMorphism, LinearMap.coe_comp]
  refine Function.Injective.comp ?_ (Submodule.inclusion_injective _)
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]
  exact brauerKernel_bot ρ

/-- Characterisation: `g ∈ N_G(H)` acts on `U(H)` through `u ↦ g u` on representatives. -/
theorem brauerQuotientRep_mk (H : Subgroup G) [Finite H] (g : Subgroup.normalizer (H : Set G))
    (u : Representation.invariants (ρ.comp H.subtype)) :
    ∃ v : Representation.invariants (ρ.comp H.subtype), (v : V) = ρ g u ∧
      ρ.brauerQuotientRep H g (Submodule.Quotient.mk u) = Submodule.Quotient.mk v :=
  ⟨_, rfl, rfl⟩

/-- Characterisation: the image of `Br^G_H` lies in the `N_G(H)`-fixed points of `U(H)`. -/
theorem brauerQuotientRep_brauerMorphism (H : Subgroup G) [Finite H]
    (g : Subgroup.normalizer (H : Set G))
    (u : Representation.invariants (ρ.comp (⊤ : Subgroup G).subtype)) :
    ρ.brauerQuotientRep H g (ρ.brauerMorphism H u) = ρ.brauerMorphism H u :=
  congrArg Submodule.Quotient.mk
    (Subtype.ext ((Representation.mem_invariants _ _).1 u.2 ⟨g, Subgroup.mem_top _⟩))

end Brauer

section BrauerTrivial

/-- For the trivial representation, `tr^H_K(u) = |H : H ∩ K| u`. -/
theorem trivial_relativeTrace {R G : Type*} [CommRing R] [Group G] (K H : Subgroup G)
    [(K.subgroupOf H).FiniteIndex]
    (u : Representation.invariants ((Representation.trivial R G R).comp K.subtype)) :
    ((Representation.trivial R G R).relativeTrace K H u : R) =
      (K.subgroupOf H).index • (u : R) := by
  let := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  simp only [Representation.relativeTrace, LinearMap.codRestrict_apply, LinearMap.sum_apply]
  rw [Fintype.sum_congr _ (fun _ => (u : R)) fun q => by
    induction q using Quotient.inductionOn' with | h a => rfl]
  rw [Finset.sum_const, Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card]

/-- The cyclic group of order `2`, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- `1` has index `2` in `C₂`. -/
theorem index_bot_subgroupOf_top : ((⊥ : Subgroup C2).subgroupOf ⊤).index = 2 := by
  rw [Subgroup.bot_subgroupOf, Subgroup.index_bot, Subgroup.card_top, Nat.card_eq_fintype_card]
  rfl

/-- `1` is fixed by the trivial action. -/
theorem one_mem_invariants_trivial (k : Type) [CommRing k] (H : Subgroup C2) :
    (1 : k) ∈ Representation.invariants ((Representation.trivial k C2 k).comp H.subtype) :=
  (Representation.mem_invariants _ _).2 fun _ => rfl

/-- Over `ℚ`, `tr^{C₂}_1` is onto the fixed points of the trivial module. -/
theorem brauerKernel_trivial_rat :
    (Representation.trivial ℚ C2 ℚ).brauerKernel ⊤ = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  have hmem : (1 / 2 : ℚ) * u ∈
      Representation.invariants ((Representation.trivial ℚ C2 ℚ).comp (⊥ : Subgroup C2).subtype) :=
    (Representation.mem_invariants _ _).2 fun _ => rfl
  have htr : (Representation.trivial ℚ C2 ℚ).relativeTrace ⊥ ⊤ ⟨_, hmem⟩ = u := by
    apply Subtype.ext
    rw [trivial_relativeTrace, index_bot_subgroupOf_top, nsmul_eq_mul]
    push_cast
    ring
  rw [← htr]
  exact le_iSup₂ (f := fun K (_ : K < ⊤) =>
    LinearMap.range ((Representation.trivial ℚ C2 ℚ).relativeTrace K ⊤)) ⊥ bot_lt_top
    (LinearMap.mem_range_self _ _)

/-- Over `𝔽₂`, `tr^{C₂}_1 = 2 = 0` on the trivial module. -/
theorem brauerKernel_trivial_zmod_two :
    (Representation.trivial (ZMod 2) C2 (ZMod 2)).brauerKernel ⊤ = ⊥ := by
  have : Fact (Nat.card C2).Prime := ⟨by rw [Nat.card_eq_fintype_card]; exact Nat.prime_two⟩
  refine iSup_eq_bot.2 fun K => iSup_eq_bot.2 fun hK => ?_
  obtain rfl := (Subgroup.eq_bot_or_eq_top_of_prime_card K).resolve_right hK.ne
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun u => Subtype.ext ?_)
  rw [trivial_relativeTrace, index_bot_subgroupOf_top, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

/-- Characteristic-dependent case, `H = G = C₂`, trivial module: over `ℚ`, `tr^H_1(1/2) = 1`, so
`U(H) = 0`; over `𝔽₂`, `tr^H_1 = 2 = 0`, so `U(H) = U^H ≠ 0`. -/
theorem brauerQuotient_trivial_c2 :
    Subsingleton ((Representation.trivial ℚ C2 ℚ).brauerQuotient ⊤) ∧
      Nontrivial ((Representation.trivial (ZMod 2) C2 (ZMod 2)).brauerQuotient ⊤) := by
  refine ⟨Submodule.Quotient.subsingleton_iff.2 brauerKernel_trivial_rat,
    ⟨Submodule.Quotient.mk ⟨1, one_mem_invariants_trivial (ZMod 2) ⊤⟩, 0, fun h => ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, brauerKernel_trivial_zmod_two, Submodule.mem_bot] at h
  exact one_ne_zero (congrArg Subtype.val h)

/-- Characteristic-dependent case, `H = G = C₂`, trivial module: `Br^G_H = 0` over `ℚ`, and
`Br^G_H ≠ 0` over `𝔽₂`. -/
theorem brauerMorphism_trivial_c2 :
    (Representation.trivial ℚ C2 ℚ).brauerMorphism ⊤ = 0 ∧
      (Representation.trivial (ZMod 2) C2 (ZMod 2)).brauerMorphism ⊤ ≠ 0 := by
  refine ⟨LinearMap.ext fun _ => (brauerQuotient_trivial_c2.1).elim _ _, fun h => ?_⟩
  have := LinearMap.congr_fun h ⟨1, one_mem_invariants_trivial (ZMod 2) ⊤⟩
  rw [Representation.brauerMorphism, LinearMap.comp_apply, Submodule.mkQ_apply,
    LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, brauerKernel_trivial_zmod_two,
    Submodule.mem_bot] at this
  exact one_ne_zero (congrArg Subtype.val this)

end BrauerTrivial

section GAlgebraBrauer

variable {R G A : Type*} [CommRing R] [Group G] [Ring A] [Algebra R A]
  (α : G →* (A ≃ₐ[R] A))

/-- Characterisation: `A^H` is the set of `H`-fixed points. -/
theorem mem_fixedSubalgebra_iff (H : Subgroup G) (a : A) :
    a ∈ α.fixedSubalgebra H ↔ ∀ h ∈ H, α h a = a :=
  ⟨fun ha h hh => ha ⟨h, hh⟩, fun ha h => ha h h.2⟩

/-- Characterisation: the G-algebra Brauer morphism identifies the same elements as
`Representation.brauerMorphism` of the underlying representation
`(AlgEquiv.toLinearMapHom R A).comp α`. -/
theorem brauerMorphism_eq_iff (H : Subgroup G) [Finite H] (a b : α.fixedSubalgebra ⊤) :
    α.brauerMorphism H a = α.brauerMorphism H b ↔
      Representation.brauerMorphism ((AlgEquiv.toLinearMapHom R A).comp α) H
          (⟨a, a.2⟩ : Representation.invariants
            (((AlgEquiv.toLinearMapHom R A).comp α).comp (⊤ : Subgroup G).subtype)) =
        Representation.brauerMorphism ((AlgEquiv.toLinearMapHom R A).comp α) H ⟨b, b.2⟩ := by
  rw [MonoidHom.brauerMorphism, AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq, Representation.brauerMorphism,
    LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, TwoSidedIdeal.mem_asIdeal]
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- For `H = 1` nothing is factored out of `A^1`, the Brauer ideal is zero. -/
theorem brauerIdeal_bot : α.brauerIdeal ⊥ = ⊥ := by
  refine TwoSidedIdeal.ext fun x => (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).trans ?_
  have h := SetLike.ext_iff.1 (brauerKernel_bot ((AlgEquiv.toLinearMapHom R A).comp α)) ⟨x, x.2⟩
  rw [Submodule.mem_bot] at h
  exact h.trans ⟨fun h0 => (TwoSidedIdeal.mem_bot _).2 (Subtype.ext (congrArg Subtype.val h0)),
    fun h0 => Subtype.ext (congrArg Subtype.val ((TwoSidedIdeal.mem_bot _).1 h0))⟩

/-- Characterisation: `g ∈ N_G(H)` acts on the algebra `A(H)` through `a ↦ ᵍa` on
representatives. -/
theorem brauerQuotientAlgAut_mk (H : Subgroup G) [Finite H]
    (g : Subgroup.normalizer (H : Set G)) (a : α.fixedSubalgebra H) :
    ∃ b : α.fixedSubalgebra H, (b : A) = α g a ∧
      α.brauerQuotientAlgAut H g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b :=
  ⟨_, rfl, rfl⟩

/-- Characterisation: the image of the algebra hom `Br^G_H : A^G → A(H)` lies in the
`N_G(H)`-fixed points of the `N_G(H)`-algebra `A(H)`. -/
theorem brauerQuotientAlgAut_brauerMorphism (H : Subgroup G) [Finite H]
    (g : Subgroup.normalizer (H : Set G)) (a : α.fixedSubalgebra ⊤) :
    α.brauerQuotientAlgAut H g (α.brauerMorphism H a) = α.brauerMorphism H a :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext (a.2 ⟨g, Subgroup.mem_top _⟩))

end GAlgebraBrauer

end GAlgebraSanity

namespace ModularGAlgebraRouteModels

open MonoidAlgebra

/-- The matrix unit `E₁,₁ = !![1, 0; 0, 0]` of `M₂(ℚ)` is a primitive idempotent: if
`E₁,₁ = f + g` with `f, g` orthogonal idempotents, then `f = E₁,₁ f E₁,₁` is `a E₁,₁` with
`a² = a`, so `f = 0` or `f = E₁,₁` (and then `g = 0`). It is the projection of `ℚ²` onto the
indecomposable summand `ℚ × 0`.
See more: webb-finite-group-rep-theory, §3.6, p. 43, which discusses the matrix-unit idempotents
of a full matrix algebra `M_n(k)`. Here `k = ℚ`, `n = 2`. -/
theorem e11_primitive :
    IsPrimitiveIdempotentElem (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) where
  isIdempotentElem := by
    rw [IsIdempotentElem, Matrix.mul_fin_two]
    norm_num
  ne_zero := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  eq_zero_or_eq_zero f g hf hg hfg hgf hsum := by
    have hfe : f * !![1, 0; 0, 0] = f := by rw [← hsum, mul_add, hf.eq, hfg, add_zero]
    have hef : !![1, 0; 0, 0] * f = f := by rw [← hsum, add_mul, hf.eq, hgf, add_zero]
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℚ, f = !![a, b; c, d] :=
      ⟨f 0 0, f 0 1, f 1 0, f 1 1, (Matrix.eta_fin_two f)⟩
    simp only [Matrix.mul_fin_two] at hfe hef
    have hb : b = 0 := by
      have := congrFun (congrFun hfe 0) 1; simp at this; exact this.symm
    have hc : c = 0 := by
      have := congrFun (congrFun hef 1) 0; simp at this; exact this.symm
    have hd : d = 0 := by
      have := congrFun (congrFun hfe 1) 1; simp at this; exact this.symm
    subst hb hc hd
    have ha : a * a = a := by
      have := congrFun (congrFun hf.eq 0) 0
      simpa [Matrix.mul_fin_two] using this
    rcases mul_eq_zero.1 (show a * (a - 1) = 0 by rw [mul_sub, ha, mul_one, sub_self])
      with h | h
    · subst h
      left
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · obtain rfl : a = 1 := sub_eq_zero.1 h
      right
      calc g = (!![1, 0; 0, 0] + g) - !![1, 0; 0, 0] := by abel
        _ = 0 := by rw [hsum, sub_self]

/-- Webb's first theorem on primitive idempotents, Proposition 7.2.1 (p. 107), in this example:
the proposition relates primitivity of an idempotent to indecomposability of the summand it cuts
out of the regular module. The summand `Ai = A ei` of the regular module `A = M₂(ℚ)` cut out by
`E₁,₁` is indecomposable: whenever `M₂(ℚ) E₁,₁ = V ⊕ W` as left `M₂(ℚ)`-modules, `V = 0` or
`W = 0`. -/
theorem e11_primitive_first
    (V W : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ))
    (hVW : V ⊓ W = ⊥) (hsup : V ⊔ W = Submodule.span _ {!![1, 0; 0, 0]}) :
    V = ⊥ ∨ W = ⊥ := by
  have he := e11_primitive
  have hE : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∈ V ⊔ W :=
    hsup ▸ Submodule.subset_span rfl
  obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1 hE
  have hright : ∀ x ∈ V ⊔ W, x * !![1, 0; 0, 0] = x := by
    intro x hx
    rw [hsup] at hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [smul_eq_mul, mul_assoc, he.isIdempotentElem.eq]
  have hv' := hright v (Submodule.mem_sup_left hv)
  have hw' := hright w (Submodule.mem_sup_right hw)
  have hvw0 : v * w = 0 := by
    have h1 : v * w ∈ W := W.smul_mem v hw
    have h2 : v * w ∈ V := by
      have : v * w = v - v * v := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm w v, hvw, hv']
      rw [this]; exact V.sub_mem hv (V.smul_mem v hv)
    have : v * w ∈ V ⊓ W := ⟨h2, h1⟩
    rwa [hVW, Submodule.mem_bot] at this
  have hwv0 : w * v = 0 := by
    have h1 : w * v ∈ V := V.smul_mem w hv
    have h2 : w * v ∈ W := by
      have : w * v = w - w * w := by
        rw [eq_sub_iff_add_eq, ← mul_add, hvw, hw']
      rw [this]; exact W.sub_mem hw (W.smul_mem w hw)
    have : w * v ∈ V ⊓ W := ⟨h1, h2⟩
    rwa [hVW, Submodule.mem_bot] at this
  have hvv : IsIdempotentElem v := by
    rw [IsIdempotentElem]
    calc v * v = v * (v + w) := by rw [mul_add, hvw0, add_zero]
      _ = v := by rw [hvw, hv']
  have hww : IsIdempotentElem w := by
    rw [IsIdempotentElem]
    calc w * w = w * (v + w) := by rw [mul_add, hwv0, zero_add]
      _ = w := by rw [hvw, hw']
  rcases he.eq_zero_or_eq_zero v w hvv hww hvw0 hwv0 hvw with h0 | h0
  · subst h0
    rw [zero_add] at hvw
    subst hvw
    left
    have hle : V ≤ W := le_sup_left.trans (hsup.le.trans ((Submodule.span_singleton_le_iff_mem
      _ _).2 hw))
    rw [← inf_eq_left.2 hle, hVW]
  · subst h0
    rw [add_zero] at hvw
    subst hvw
    right
    have hle : W ≤ V := le_sup_right.trans (hsup.le.trans ((Submodule.span_singleton_le_iff_mem
      _ _).2 hv))
    rw [← inf_eq_right.2 hle, hVW]

/-- Webb's Corollary 11.1.2 criterion in this example (via Proposition 11.1.1, p. 189, which
identifies endomorphism rings of summands `Ae` with corner rings `eAe`; Corollary 11.1.2 then
characterises primitivity of `e` through the idempotents of `eAe`): in the corner ring
`E₁,₁ M₂(ℚ) E₁,₁ ≅ End(E₁,₁ ℚ²)`, whose identity is `E₁,₁`, the only idempotents are `0` and
`E₁,₁`. -/
theorem e11_primitive_first_corner (f : Matrix (Fin 2) (Fin 2) ℚ) (hf : IsIdempotentElem f)
    (h₁ : !![1, 0; 0, 0] * f = f) (h₂ : f * !![1, 0; 0, 0] = f) :
    f = 0 ∨ f = !![1, 0; 0, 0] := by
  have he := e11_primitive
  have hg : IsIdempotentElem (!![1, 0; 0, 0] - f) := by
    rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, he.isIdempotentElem.eq, h₁, h₂, hf.eq]
    abel
  have hfg : f * (!![1, 0; 0, 0] - f) = 0 := by rw [mul_sub, h₂, hf.eq, sub_self]
  have hgf : (!![1, 0; 0, 0] - f) * f = 0 := by rw [sub_mul, h₁, hf.eq, sub_self]
  rcases he.eq_zero_or_eq_zero f _ hf hg hfg hgf (add_sub_cancel f _) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h).symm

/-- Separation from the nearest degenerate idempotent `0`: `E₁,₁ ≠ 0`, and `0` is not
primitive. -/
theorem e11_primitive_sep_zero : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 ∧
    ¬ IsPrimitiveIdempotentElem (0 : Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨e11_primitive.ne_zero, GAlgebraSanity.not_isPrimitiveIdempotentElem_zero⟩

/-- Separation from the identity, the other idempotent every ring has: `E₁,₁ ≠ 1`, and the
identity `1 = E₁,₁ + E₂,₂` of `M₂(ℚ)` is not primitive (Webb, §3.6, p. 43). -/
theorem e11_primitive_sep_one : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ≠ 1 ∧
    ¬ IsPrimitiveIdempotentElem (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨fun h => ?_, GAlgebraSanity.not_isPrimitiveIdempotentElem_one_matrix⟩
  have := congrFun (congrFun h 1) 1
  simp at this

/-- `E₁,₁` is non-central in `M₂(ℚ)`, as Webb stresses (§3.6, p. 43): it does not commute with
the matrix unit `E₁,₂`. So the witness is not a central idempotent of a product of rings. -/
theorem e11_primitive_sep_noncentral :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 1; 0, 0] ≠
      !![0, 1; 0, 0] * !![1, 0; 0, 0] := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp at this

/-- The cyclic group of order two, written multiplicatively. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The generator `σ` of `C₂`. -/
abbrev σ : C₂ := Multiplicative.ofAdd 1

/-- Every element of `C₂` is `1` or `σ`. -/
theorem c₂_cases (h : C₂) : h = 1 ∨ h = σ := by
  revert h; decide

/-- An element of `R[C₂]` is determined by its coefficients at `1` and `σ`. -/
theorem ext_c₂ {R : Type} [CommRing R] {x y : R[C₂]} (h₁ : x.coeff 1 = y.coeff 1)
    (hσ : x.coeff σ = y.coeff σ) : x = y := by
  apply coeff_injective
  ext h
  rcases c₂_cases h with rfl | rfl
  · exact h₁
  · exact hσ

/-- The coefficient at `1` of a product in `R[C₂]`. -/
theorem coeff_mul_one {R : Type} [CommRing R] (x y : R[C₂]) :
    (x * y).coeff 1 = x.coeff 1 * y.coeff 1 + x.coeff σ * y.coeff σ := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp),
    show (Finset.univ : Finset C₂) = {1, σ} from by decide, Finset.sum_pair (by decide)]
  simp only [inv_one, mul_one, show σ⁻¹ = σ from by decide]

/-- The coefficient at `σ` of a product in `R[C₂]`. -/
theorem coeff_mul_σ {R : Type} [CommRing R] (x y : R[C₂]) :
    (x * y).coeff σ = x.coeff 1 * y.coeff σ + x.coeff σ * y.coeff 1 := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp),
    show (Finset.univ : Finset C₂) = {1, σ} from by decide, Finset.sum_pair (by decide)]
  simp only [inv_one, one_mul, show σ⁻¹ * σ = 1 from by decide]

/-- The coefficients of `1 ∈ R[C₂]`. -/
theorem coeff_one_c₂ {R : Type} [CommRing R] :
    (1 : R[C₂]).coeff 1 = 1 ∧ (1 : R[C₂]).coeff σ = 0 := by
  refine ⟨coeff_one_one, ?_⟩
  rw [one_def, coeff_single, Finsupp.single_apply, if_neg (by decide)]

/-- The coefficient computation behind `one_primitive_F₂C₂`: over `𝔽₂`, two orthogonal
idempotents `a + bσ`, `c + dσ` summing to `1` have one of them zero. -/
theorem f₂_key : ∀ a b c d : ZMod 2, a = a * a + b * b → b = a * b + b * a →
    c = c * c + d * d → d = c * d + d * c → 0 = a * c + b * d → 0 = a * d + b * c →
    a + c = 1 → b + d = 0 → (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  intro a b c d
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
    rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl <;> decide

/-- Webb's phenomenon behind Corollary 11.1.2 in characteristic `2`: the identity of the
group algebra `𝔽₂[ℤ/2]` is a primitive idempotent (the only idempotents are `0` and `1`, since
`(a + bσ)² = (a + b)·1`), so the regular module is indecomposable. -/
theorem one_primitive_F₂C₂ : IsPrimitiveIdempotentElem (1 : (ZMod 2)[C₂]) where
  isIdempotentElem := IsIdempotentElem.one
  ne_zero h := by
    have := congrArg (fun x : (ZMod 2)[C₂] => x.coeff 1) h
    simp only [coeff_one_one, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact one_ne_zero this
  eq_zero_or_eq_zero f g hf hg hfg hgf hsum := by
    have e1 := coeff_mul_one f f
    have e2 := coeff_mul_σ f f
    have e3 := coeff_mul_one g g
    have e4 := coeff_mul_σ g g
    have e5 := coeff_mul_one f g
    have e6 := coeff_mul_σ f g
    have e7 := congrArg (fun x : (ZMod 2)[C₂] => x.coeff 1) hsum
    have e8 := congrArg (fun x : (ZMod 2)[C₂] => x.coeff σ) hsum
    rw [hf.eq] at e1 e2
    rw [hg.eq] at e3 e4
    rw [hfg] at e5 e6
    simp only [coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_one_c₂.1, coeff_one_c₂.2,
      coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at e5 e6 e7 e8
    have key : (f.coeff 1 = 0 ∧ f.coeff σ = 0) ∨ (g.coeff 1 = 0 ∧ g.coeff σ = 0) := by
      exact f₂_key _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8
    rcases key with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ext_c₂ (by simpa using ha) (by simpa using hb)
    · right; exact ext_c₂ (by simpa using ha) (by simpa using hb)

/-- The contrast in characteristic `0`: in `ℚ[ℤ/2]` the identity is not primitive, being the
sum of the orthogonal idempotents `(1 + σ)/2` and `(1 - σ)/2`. -/
theorem one_not_primitive_QC₂ : ¬ IsPrimitiveIdempotentElem (1 : ℚ[C₂]) := by
  intro h
  set f : ℚ[C₂] := single 1 (1 / 2) + single σ (1 / 2) with hf
  set g : ℚ[C₂] := single 1 (1 / 2) + single σ (-1 / 2) with hg
  have hσ1 : (σ : C₂) ≠ 1 := by decide
  have c1 : f.coeff 1 = 1 / 2 ∧ f.coeff σ = 1 / 2 ∧ g.coeff 1 = 1 / 2 ∧ g.coeff σ = -1 / 2 := by
    simp [hf, hg, coeff_add, coeff_single, hσ1, hσ1.symm]
  obtain ⟨a1, a2, a3, a4⟩ := c1
  have o := coeff_one_c₂ (R := ℚ)
  have i1 : IsIdempotentElem f :=
    ext_c₂ (by rw [coeff_mul_one, a1, a2]; norm_num) (by rw [coeff_mul_σ, a1, a2]; norm_num)
  have i2 : IsIdempotentElem g :=
    ext_c₂ (by rw [coeff_mul_one, a3, a4]; norm_num) (by rw [coeff_mul_σ, a3, a4]; norm_num)
  have i3 : f * g = 0 :=
    ext_c₂ (by rw [coeff_mul_one, a1, a2, a3, a4]; simp; norm_num)
      (by rw [coeff_mul_σ, a1, a2, a3, a4]; simp; norm_num)
  have i4 : g * f = 0 :=
    ext_c₂ (by rw [coeff_mul_one, a1, a2, a3, a4]; simp; norm_num)
      (by rw [coeff_mul_σ, a1, a2, a3, a4]; simp; norm_num)
  have i5 : f + g = 1 := by
    refine ext_c₂ ?_ ?_
    · simp only [coeff_add, Finsupp.coe_add, Pi.add_apply]
      rw [a1, a3, o.1]; norm_num
    · simp only [coeff_add, Finsupp.coe_add, Pi.add_apply]
      rw [a2, a4, o.2]; norm_num
  rcases h.eq_zero_or_eq_zero f g i1 i2 i3 i4 i5 with h0 | h0
  · have := congrArg (fun x : ℚ[C₂] => x.coeff 1) h0
    simp only [a1, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    norm_num at this
  · have := congrArg (fun x : ℚ[C₂] => x.coeff 1) h0
    simp only [a3, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    norm_num at this

end ModularGAlgebraRouteModels

namespace GAlgebraSanity

/-- `δ(2) = (2, 2)` in the monoid `(ℕ, ·)`; a map `g ↦ (g, 1)` gives `(2, 1)`.
Catches the map `δ(g) = (g, 1)`. Catalogue: rt-con-diagonal-embedding-2. -/
theorem diag_nat_two : MonoidHom.diag ℕ 2 = (2, 2) := rfl

/-- Non-instance: the G-algebra underlying the interior G-algebra `S₃ → (ℚS₃)ˣ` is not the
trivial G-algebra. Catches a definition with trivial action.
Catalogue: rt-con-g-algebra-underlying-interior-g-algebra. -/
theorem of_toHomUnits_conjAlgAut_perm_three_ne_one :
    (MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3))).toHomUnits.conjAlgAut ℚ ≠ 1 := fun h =>
  conjAlgAut_ne_trivial (by rw [MonoidAlgebra.conjAlgAut, h]; rfl)

/-- Non-instance: conjugation on `ℚS₃` is not the trivial G-algebra structure. Catches a definition with the trivial action. Catalogue: rt-con-g-algebra-structure-rg-conjugation. -/
theorem conjAlgAut_perm_three_ne_one : MonoidAlgebra.conjAlgAut ℚ (Equiv.Perm (Fin 3)) ≠ 1 :=
  fun h => conjAlgAut_ne_trivial (by rw [show MonoidAlgebra.conjAlgAut ℚ S3 = 1 from h]; rfl)

/-- Degenerate: the sum over the trivial subgroup of `C₂` is `1`, not the empty sum. Catches a definition that leaves out
the identity term. Catalogue: rt-con-averaging-idempotent. -/
theorem subgroupSum_bot_c2 :
    MonoidAlgebra.subgroupSum ℚ (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 :=
  subgroupSum_bot

/-- `e_{C₂} = (1 + σ)/2` in `ℚC₂` has coefficient `1/2` at `1`; without the factor
`1/|K|` it would be `1`. Catches a definition without the normalisation. Catalogue: rt-con-averaging-idempotent. -/
theorem averagingIdempotent_top_c2_coeff_one [Fintype (⊤ : Subgroup (Multiplicative (ZMod 2)))]
    [Invertible (Fintype.card (⊤ : Subgroup (Multiplicative (ZMod 2))) : ℚ)] :
    (MonoidAlgebra.averagingIdempotent ℚ (⊤ : Subgroup (Multiplicative (ZMod 2)))).coeff 1 =
      1 / 2 := by
  have hc : Fintype.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
    rw [Fintype.card_eq_nat_card, Subgroup.card_top, Nat.card_eq_fintype_card]; rfl
  rw [MonoidAlgebra.averagingIdempotent, MonoidAlgebra.coeff_smul_apply, invOf_eq_inv, hc,
    MonoidAlgebra.subgroupSum, MonoidAlgebra.coeff_sum, Finset.sum_apply',
    Fintype.sum_eq_single 1 fun x hx => by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact if_neg fun h => hx (Subtype.ext h)]
  simp

/-- Non-instance: `End_ℚ(ℚ{1,2,3})` with `S₃` acting by conjugation is not the trivial
G-algebra (`(01)` carries `ρ(12)` to `ρ(02)`). Catches a definition with the trivial action.
Catalogue: rt-con-g-algebra-structure-end-r. -/
theorem rep_conjAlgAut_ofMulAction_ne_one :
    (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3)).conjAlgAut ≠ 1 := by
  intro h
  have := congrArg (fun φ => φ (Equiv.swap 0 1)
    (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap 1 2))
    (MonoidAlgebra.single (0 : Fin 3) (1 : ℚ))) h
  simp only [rep_conjAlgAut_apply, Module.End.mul_apply, Representation.ofMulAction_single,
    MonoidHom.one_apply, AlgEquiv.one_apply] at this
  have h2 := congrArg (fun x => x.coeff 0) this
  simp [MonoidAlgebra.coeff_single, Equiv.swap_apply_def] at h2

/-- The identity of `ℚS₃` is a homomorphism of G-algebras for conjugation on both sides. Catches
a definition in which the action on the target is forgotten. Catalogue: rt-def-homomorphism-g-algebras. -/
theorem id_isEquivariant_conjAlgAut_perm_three :
    (AlgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).IsEquivariant
      (MonoidAlgebra.conjAlgAut ℚ (Equiv.Perm (Fin 3)))
      (MonoidAlgebra.conjAlgAut ℚ (Equiv.Perm (Fin 3))) :=
  fun _ _ => rfl

/-- For the trivial module `ℚ` of `C₂` and `H = 1`, nothing is factored out. Catches a definition with `K ≤ H` in place of `K < H`. Catalogue: rt-def-brauer-quotient. -/
theorem brauerKernel_trivial_bot_c2 :
    (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ).brauerKernel ⊥ = ⊥ :=
  brauerKernel_bot _

/-- Non-instance: `N_G(1) = S₂` acts nontrivially on `U(1) = U` for the permutation module
`U = ℚ{0,1}`. Catches a definition with the trivial action. Catalogue: rt-def-brauer-quotient. -/
theorem brauerQuotientRep_ofMulAction_bot_ne_one :
    (Representation.ofMulAction ℚ (Equiv.Perm (Fin 2)) (Fin 2)).brauerQuotientRep ⊥ ≠ 1 := by
  intro h
  have hg : Equiv.swap (0 : Fin 2) 1 ∈
      Subgroup.normalizer ((⊥ : Subgroup (Equiv.Perm (Fin 2))) : Set (Equiv.Perm (Fin 2))) := by
    rw [Subgroup.mem_set_normalizer_iff]; intro n
    rw [SetLike.mem_coe, SetLike.mem_coe, Subgroup.mem_bot, Subgroup.mem_bot, conj_eq_one_iff]
  have hu : MonoidAlgebra.single (0 : Fin 2) (1 : ℚ) ∈ Representation.invariants
      ((Representation.ofMulAction ℚ (Equiv.Perm (Fin 2)) (Fin 2)).comp
        (⊥ : Subgroup (Equiv.Perm (Fin 2))).subtype) :=
    (Representation.mem_invariants _ _).2 fun ⟨x, hx⟩ => by
      obtain rfl := Subgroup.mem_bot.1 hx; simp
  obtain ⟨v, hv, hrep⟩ := brauerQuotientRep_mk _ ⊥ ⟨_, hg⟩ ⟨_, hu⟩
  have := LinearMap.congr_fun (DFunLike.congr_fun h ⟨_, hg⟩) (Submodule.Quotient.mk ⟨_, hu⟩)
  rw [hrep, MonoidHom.one_apply, Module.End.one_apply, Submodule.Quotient.eq, brauerKernel_bot,
    Submodule.mem_bot, sub_eq_zero] at this
  have h3 := hv.symm.trans (congrArg Subtype.val this)
  rw [Representation.ofMulAction_single] at h3
  have h2 := congrArg (fun x => x.coeff 1) h3
  simp [MonoidAlgebra.coeff_single] at h2

/-- Over `𝔽₂` the Brauer morphism `Br^{C₂}_{C₂}` of the trivial module is not zero.
Catches a definition given by the zero map. Catalogue: rt-def-brauer-morphism. -/
theorem brauerMorphism_trivial_zmod_two_ne_zero :
    (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).brauerMorphism ⊤ ≠ 0 :=
  brauerMorphism_trivial_c2.2

/-- Non-instance: the block `1·ℚS₂` is not interior through the trivial hom `g ↦ 1`. Catches a definition admitting `g ↦ 1`. Catalogue: rt-con-rg-interior-g-algebra. -/
theorem blockInterior_one_perm_two_ne_one :
    MonoidAlgebra.blockInterior
      (IsIdempotentElem.one : IsIdempotentElem (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 2))))
      (Set.mem_center_iff.1 Set.one_mem_center) ≠ 1 := by
  intro h
  have h1 := blockInterior_one (R := ℚ) (Equiv.swap (0 : Fin 2) 1)
  rw [h] at h1
  have h2 : (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 2))) =
      MonoidAlgebra.of ℚ _ (Equiv.swap 0 1) := h1
  rw [← map_one (MonoidAlgebra.of ℚ _)] at h2
  exact absurd (MonoidAlgebra.of_injective h2) (by decide)

/-- Non-instance: `N_G(1) = S₃` acts nontrivially on the algebra `A(1) = A` for `A = ℚS₃` by
conjugation. Catches a definition with the trivial action. Catalogue: rt-def-brauer-quotient. -/
theorem brauerQuotientAlgAut_conjAlgAut_bot_ne_one :
    (MonoidAlgebra.conjAlgAut ℚ (Equiv.Perm (Fin 3))).brauerQuotientAlgAut ⊥ ≠ 1 := by
  intro h
  have hg : Equiv.swap (0 : Fin 3) 1 ∈
      Subgroup.normalizer ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
    rw [Subgroup.mem_set_normalizer_iff]; intro n
    rw [SetLike.mem_coe, SetLike.mem_coe, Subgroup.mem_bot, Subgroup.mem_bot, conj_eq_one_iff]
  have ha : MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 1 2) ∈
      (MonoidAlgebra.conjAlgAut ℚ (Equiv.Perm (Fin 3))).fixedSubalgebra ⊥ :=
    (mem_fixedSubalgebra_iff _ _ _).2 fun x hx => by
      obtain rfl := Subgroup.mem_bot.1 hx; rw [map_one, AlgEquiv.one_apply]
  obtain ⟨b, hb, hrep⟩ := brauerQuotientAlgAut_mk _ ⊥ ⟨_, hg⟩ ⟨_, ha⟩
  have := DFunLike.congr_fun (DFunLike.congr_fun h ⟨_, hg⟩) (Ideal.Quotient.mk _ ⟨_, ha⟩)
  rw [hrep, MonoidHom.one_apply, AlgEquiv.one_apply, Ideal.Quotient.eq,
    TwoSidedIdeal.mem_asIdeal, brauerIdeal_bot, TwoSidedIdeal.mem_bot, sub_eq_zero] at this
  exact conjAlgAut_ne_trivial (hb.symm.trans (congrArg Subtype.val this))

section PrimitiveIdempotent

/-- Non-instance: `2` is not a primitive idempotent of `ℤ`, as `2 · 2 ≠ 2`. -/
theorem not_isPrimitiveIdempotentElem_two_int : ¬ IsPrimitiveIdempotentElem (2 : ℤ) :=
  fun h => absurd h.isIdempotentElem.eq (by decide)

/-- Characterisation: an element `e` of a ring `A` is a primitive idempotent exactly when it is a
non-zero idempotent and the corner ring `eAe` has no idempotent besides `0` and `e`. -/
theorem isPrimitiveIdempotentElem_iff_corner {A : Type*} [Ring A] (e : A) :
    IsPrimitiveIdempotentElem e ↔ IsIdempotentElem e ∧ e ≠ 0 ∧
      ∀ f : A, IsIdempotentElem f → e * f = f → f * e = f → f = 0 ∨ f = e := by
  constructor
  · intro h
    refine ⟨h.isIdempotentElem, h.ne_zero, fun f hf hef hfe => ?_⟩
    have hg : IsIdempotentElem (e - f) := by
      unfold IsIdempotentElem
      rw [sub_mul, mul_sub, mul_sub, h.isIdempotentElem.eq, hef, hfe, hf.eq, sub_self, sub_zero]
    rcases h.eq_zero_or_eq_zero f (e - f) hf hg (by rw [mul_sub, hfe, hf.eq, sub_self])
      (by rw [sub_mul, hef, hf.eq, sub_self]) (by rw [add_sub_cancel]) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h0).symm
  · rintro ⟨he, h0, h⟩
    refine ⟨he, h0, fun f g hf hg hfg hgf hsum => ?_⟩
    have hef : e * f = f := by rw [← hsum, add_mul, hf.eq, hgf, add_zero]
    have hfe : f * e = f := by rw [← hsum, mul_add, hf.eq, hfg, add_zero]
    rcases h f hf hef hfe with h1 | h1
    · exact Or.inl h1
    · rw [h1] at hsum
      exact Or.inr (left_eq_add.1 hsum.symm)

variable {R U : Type*} [Ring R] [AddCommGroup U] [Module R U]

/-- Characterisation (Webb, Proposition 11.1.1): an idempotent `e` of `End_R(U)` is primitive
exactly when the summand `e(U)` of `U` is indecomposable, that is, non-zero and not the internal
direct sum of two non-zero submodules. -/
theorem isPrimitiveIdempotentElem_end_iff {e : Module.End R U} (he : IsIdempotentElem e) :
    IsPrimitiveIdempotentElem e ↔ LinearMap.range e ≠ ⊥ ∧
      ∀ p q : Submodule R U, p ⊔ q = LinearMap.range e → p ⊓ q = ⊥ → p = ⊥ ∨ q = ⊥ := by
  have hfix : ∀ x ∈ LinearMap.range e, e x = x := by
    rintro _ ⟨y, rfl⟩
    exact congrArg (fun t : Module.End R U => t y) he.eq
  constructor
  · intro h
    refine ⟨fun h0 => h.ne_zero (LinearMap.range_eq_bot.1 h0), fun p q hsup hinf => ?_⟩
    have hp : p ≤ LinearMap.range e := hsup ▸ le_sup_left
    have hq : q ≤ LinearMap.range e := hsup ▸ le_sup_right
    have hker : ∀ x, x - e x ∈ LinearMap.ker e := fun x => by
      rw [LinearMap.mem_ker, map_sub, hfix _ ⟨x, rfl⟩, sub_self]
    have hdisj : ∀ {p q : Submodule R U}, p ≤ LinearMap.range e → q ≤ LinearMap.range e →
        p ⊓ q = ⊥ → p ⊓ (q ⊔ LinearMap.ker e) = ⊥ := by
      intro p q hp hq hinf
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      obtain ⟨hxp, hxq⟩ := hx
      obtain ⟨y, hy, k, hk, rfl⟩ := Submodule.mem_sup.1 hxq
      have hk0 : k = 0 := by
        have h1 := hfix _ (hp hxp)
        rw [map_add, hfix _ (hq hy), LinearMap.mem_ker.1 hk, add_zero] at h1
        exact left_eq_add.1 h1
      rw [hk0, add_zero] at hxp ⊢
      exact (Submodule.eq_bot_iff _).1 hinf y ⟨hxp, hy⟩
    have htop : ∀ {p q : Submodule R U}, p ⊔ q = LinearMap.range e →
        p ⊔ (q ⊔ LinearMap.ker e) = ⊤ := by
      intro p q hsup
      refine eq_top_iff.2 fun x _ => ?_
      rw [← sup_assoc, hsup]
      have : e x + (x - e x) = x := by abel
      rw [← this]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ (hker x)
    have hc1 : IsCompl p (q ⊔ LinearMap.ker e) :=
      IsCompl.of_eq (hdisj hp hq hinf) (htop hsup)
    have hc2 : IsCompl q (p ⊔ LinearMap.ker e) :=
      IsCompl.of_eq (hdisj hq hp (inf_comm p q ▸ hinf)) (htop (sup_comm p q ▸ hsup))
    have hsum : p.projection _ hc1 + q.projection _ hc2 = e := LinearMap.ext fun x => by
      have hex : e x ∈ p ⊔ q := by rw [hsup]; exact ⟨x, rfl⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hex
      have hx : x = a + b + (x - e x) := by rw [hab]; abel
      have h1 : p.projection _ hc1 x = a := by
        conv_lhs => rw [hx]
        rw [map_add, map_add, Submodule.projection_apply_of_mem_left hc1 ha,
          (Submodule.projection_apply_eq_zero_iff hc1).2 (Submodule.mem_sup_left hb),
          (Submodule.projection_apply_eq_zero_iff hc1).2 (Submodule.mem_sup_right (hker x)),
          add_zero, add_zero]
      have h2 : q.projection _ hc2 x = b := by
        conv_lhs => rw [hx]
        rw [map_add, map_add, Submodule.projection_apply_of_mem_left hc2 hb,
          (Submodule.projection_apply_eq_zero_iff hc2).2 (Submodule.mem_sup_left ha),
          (Submodule.projection_apply_eq_zero_iff hc2).2 (Submodule.mem_sup_right (hker x)),
          zero_add, add_zero]
      rw [LinearMap.add_apply, h1, h2, hab]
    rcases h.eq_zero_or_eq_zero _ _ (Submodule.isIdempotentElem_projection hc1)
        (Submodule.isIdempotentElem_projection hc2)
        (LinearMap.ext fun x => (Submodule.projection_apply_eq_zero_iff hc1).2
          (Submodule.mem_sup_left (Submodule.projection_apply_mem hc2 x)))
        (LinearMap.ext fun x => (Submodule.projection_apply_eq_zero_iff hc2).2
          (Submodule.mem_sup_left (Submodule.projection_apply_mem hc1 x))) hsum with h0 | h0
    · left
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      rw [← Submodule.projection_apply_of_mem_left hc1 hx, h0, LinearMap.zero_apply]
    · right
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      rw [← Submodule.projection_apply_of_mem_left hc2 hx, h0, LinearMap.zero_apply]
  · rintro ⟨h0, h⟩
    refine ⟨he, fun h1 => h0 (by rw [h1]; exact LinearMap.range_zero),
      fun f g hf hg hfg hgf hsum => ?_⟩
    have hef : e * f = f := by rw [← hsum, add_mul, hf.eq, hgf, add_zero]
    have heg : e * g = g := by rw [← hsum, add_mul, hg.eq, hfg, zero_add]
    have hsup : LinearMap.range f ⊔ LinearMap.range g = LinearMap.range e := by
      refine le_antisymm (sup_le ?_ ?_) ?_
      · rintro _ ⟨y, rfl⟩
        exact ⟨f y, congrArg (fun t : Module.End R U => t y) hef⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨g y, congrArg (fun t : Module.End R U => t y) heg⟩
      · rintro _ ⟨y, rfl⟩
        rw [← hsum]
        exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y, rfl⟩
    have hinf : LinearMap.range f ⊓ LinearMap.range g = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      obtain ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ := hx
      have h1 : f (f a) = f a := congrArg (fun t : Module.End R U => t a) hf.eq
      have h2 : f (g b) = 0 := congrArg (fun t : Module.End R U => t b) hfg
      rw [← h1, ← hb, h2]
    rcases h _ _ hsup hinf with h1 | h1
    · exact Or.inl (LinearMap.range_eq_bot.1 h1)
    · exact Or.inr (LinearMap.range_eq_bot.1 h1)

/-- Characterisation (Webb, Corollary 11.1.2): the identity of `End_R(U)` is a primitive
idempotent exactly when `U` is indecomposable, that is, non-zero and not the direct sum of two
non-zero submodules. -/
theorem isPrimitiveIdempotentElem_one_end_iff :
    IsPrimitiveIdempotentElem (1 : Module.End R U) ↔
      Nontrivial U ∧ ∀ p q : Submodule R U, IsCompl p q → p = ⊥ ∨ q = ⊥ := by
  constructor
  · intro h
    refine ⟨?_, fun p q hpq => ?_⟩
    · by_contra hU
      rw [not_nontrivial_iff_subsingleton] at hU
      exact h.ne_zero (LinearMap.ext fun x => Subsingleton.elim _ _)
    · have hfg : p.projection q hpq * q.projection p hpq.symm = 0 := LinearMap.ext fun x =>
        (Submodule.projection_apply_eq_zero_iff hpq).2 (Submodule.projection_apply_mem hpq.symm x)
      have hgf : q.projection p hpq.symm * p.projection q hpq = 0 := LinearMap.ext fun x =>
        (Submodule.projection_apply_eq_zero_iff hpq.symm).2 (Submodule.projection_apply_mem hpq x)
      rcases h.eq_zero_or_eq_zero _ _ (Submodule.isIdempotentElem_projection hpq)
        (Submodule.isIdempotentElem_projection hpq.symm) hfg hgf
        (Submodule.projection_add_projection_eq_id hpq) with h0 | h0
      · left
        refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
        rw [← Submodule.projection_apply_of_mem_left hpq hx, h0, LinearMap.zero_apply]
      · right
        refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
        rw [← Submodule.projection_apply_of_mem_left hpq.symm hx, h0, LinearMap.zero_apply]
  · rintro ⟨hU, h⟩
    refine ⟨IsIdempotentElem.one, one_ne_zero, fun f g hf hg hfg hgf hsum => ?_⟩
    have hcompl : IsCompl (LinearMap.range f) (LinearMap.range g) := by
      refine IsCompl.of_eq ?_ ?_
      · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
        obtain ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ := hx
        have h1 : f (f a) = f a := congrArg (fun t : Module.End R U => t a) hf.eq
        have h2 : f (g b) = 0 := congrArg (fun t : Module.End R U => t b) hfg
        rw [← h1, ← hb, h2]
      · refine eq_top_iff.2 fun x _ => ?_
        have hx : f x + g x = x := congrArg (fun t : Module.End R U => t x) hsum
        rw [← hx]
        exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    rcases h _ _ hcompl with h0 | h0
    · exact Or.inl (LinearMap.range_eq_bot.1 h0)
    · exact Or.inr (LinearMap.range_eq_bot.1 h0)

end PrimitiveIdempotent

end GAlgebraSanity
