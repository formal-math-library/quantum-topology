/-
The normalised invariant form and the triangular projections of a Lie algebra of finite type.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.Triangular

/-!
# The invariant form and the triangular projections

For a Cartan datum of finite type the invariant form `B` of the Lie algebra `𝔤` is fixed by
`B (E i) (F i) = 1 / d i`.  It pairs `𝔫₊` with `𝔫₋` and `𝔥` with itself, so `𝔤` is the direct sum
of the three.  With the projections `P₊`, `P₀`, `P₋` on them put `R = P₋ + P₀ / 2` and
`R' = P₊ + P₀ / 2`.

* `QuantumGroup.CartanDatum.invariantForm` and its values on the generators.
* `QuantumGroup.CartanDatum.posProj`, `.cartanProj`, `.negProj`: the projections.
* `QuantumGroup.CartanDatum.negHalf`, `.posHalf`: the maps `R` and `R'`, adjoint to one another
  and with sum the identity.
* `QuantumGroup.CartanDatum.negHalf_lie`: the modified Yang–Baxter equation
  `R [R x, y] + R [x, R y] = R [x, y] + [R x, R y]`.
-/

noncomputable section

open Canon.SerreAlgebra Finsupp

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType)

/-- An invariant symmetric form with the value `1 / d i` on every pair `(E i, F i)`. -/
theorem exists_form (hC : C.IsFiniteType) :
    ∃ B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] ℂ,
      (∀ x y, B x y = B y x) ∧ (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧
        ∀ i, B (CartanMatrix.serreE C.cartan i) (CartanMatrix.serreF C.cartan i) = (C.d i : ℂ)⁻¹ :=
  exists_invariantForm (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)
    (fun i => (C.d i : ℂ)⁻¹) fun i j => by
      have hi : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
      have hj : (C.d j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
      have h : (C.d i : ℂ) * C.cartan i j = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
      simp only [toOther_a]
      field_simp
      linear_combination -h

include hC in
/-- The Lie algebra of a Cartan datum of finite type has finite dimension. -/
theorem finiteDimensional_lieAlgebra : FiniteDimensional ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  Canon.SerreAlgebra.finiteDimensional (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)

/-- The invariant form with `B (E i) (F i) = 1 / d i`. -/
def invariantForm : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] ℂ :=
  (C.exists_form hC).choose

/-- The form is symmetric. -/
theorem invariantForm_comm (x y : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC x y = C.invariantForm hC y x :=
  (C.exists_form hC).choose_spec.1 x y

/-- The form is invariant. -/
theorem invariantForm_lie (x y z : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC ⁅x, y⁆ z = C.invariantForm hC x ⁅y, z⁆ :=
  (C.exists_form hC).choose_spec.2.1 x y z

/-- Root spaces are orthogonal unless their degrees are opposite. -/
theorem invariantForm_eq_zero {γ δ : I →₀ ℤ} {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace γ) (hy : y ∈ C.rootSpace δ) (h : γ + δ ≠ 0) :
    C.invariantForm hC x y = 0 :=
  form_eq_zero_of_add_ne_zero (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)
    (C.invariantForm_lie hC) hx hy h

/-- `B (E i) (F j) = δ_ij / d i`. -/
theorem invariantForm_E_F (i j : I) :
    C.invariantForm hC (CartanMatrix.serreE C.cartan i) (CartanMatrix.serreF C.cartan j) =
      if i = j then (C.d i : ℂ)⁻¹ else 0 := by
  split_ifs with h
  · subst h
    exact (C.exists_form hC).choose_spec.2.2 i
  · refine C.invariantForm_eq_zero hC (C.serreE_mem_rootSpace i) (C.serreF_mem_rootSpace j)
      fun e => h ?_
    rw [add_neg_eq_zero] at e
    exact single_left_injective one_ne_zero e

/-- `B (H i) (H j) = a_ij / d j`. -/
theorem invariantForm_H_H (i j : I) :
    C.invariantForm hC (CartanMatrix.serreH C.cartan i) (CartanMatrix.serreH C.cartan j) =
      (C.cartan i j : ℂ) * (C.d j : ℂ)⁻¹ := by
  have h := form_genH (D := C.toOther) (k := ℂ) (C.invariantForm_lie hC) j i
  rw [C.invariantForm_comm hC]
  refine h.trans ?_
  exact congrArg (fun t => (C.cartan i j : ℂ) * t) ((C.exists_form hC).choose_spec.2.2 j)

/-- Only zero is orthogonal to everything. -/
theorem eq_zero_of_invariantForm {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ y, C.invariantForm hC x y = 0) : x = 0 :=
  eq_zero_of_form (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)
    (C.invariantForm_comm hC) (C.invariantForm_lie hC)
    (fun i => ((C.exists_form hC).choose_spec.2.2 i).trans_ne
      (inv_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne'))) h

/-- Elements are equal when they pair equally with everything. -/
theorem ext_invariantForm {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ z, C.invariantForm hC x z = C.invariantForm hC y z) : x = y :=
  sub_eq_zero.1 <| C.eq_zero_of_invariantForm hC fun z => by
    rw [map_sub, LinearMap.sub_apply, h, sub_self]

/-- Sums of root spaces of two sets of degrees are orthogonal when no degree of one is opposite
to a degree of the other. -/
theorem invariantForm_eq_zero_of_iSup {P Q : (I →₀ ℤ) → Prop}
    (h : ∀ γ δ, P γ → Q δ → γ + δ ≠ 0) {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ ⨆ (γ : I →₀ ℤ) (_ : P γ), C.rootSpace γ)
    (hy : y ∈ ⨆ (γ : I →₀ ℤ) (_ : Q γ), C.rootSpace γ) : C.invariantForm hC x y = 0 := by
  rw [iSup_subtype'] at hx hy
  induction hx using Submodule.iSup_induction' with
  | mem γ x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem δ y hy => exact C.invariantForm_eq_zero hC hx hy (h γ δ γ.2 δ.2)
    | zero => rw [map_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]

/-- `𝔫₊` is isotropic. -/
theorem invariantForm_pos_pos {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.posNilradical C.cartan) (hy : y ∈ CartanMatrix.posNilradical C.cartan) :
    C.invariantForm hC x y = 0 :=
  C.invariantForm_eq_zero_of_iSup hC (fun _ _ hγ hδ => (add_pos hγ hδ).ne')
    (C.posNilradical_le_iSup hC hx) (C.posNilradical_le_iSup hC hy)

/-- `𝔫₋` is isotropic. -/
theorem invariantForm_neg_neg {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.negNilradical C.cartan) (hy : y ∈ CartanMatrix.negNilradical C.cartan) :
    C.invariantForm hC x y = 0 :=
  C.invariantForm_eq_zero_of_iSup hC (fun _ _ hγ hδ => (Left.add_neg hγ hδ).ne)
    (C.negNilradical_le_iSup hC hx) (C.negNilradical_le_iSup hC hy)

/-- `𝔫₊` is orthogonal to `𝔥`. -/
theorem invariantForm_pos_cartan {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.posNilradical C.cartan) (hy : y ∈ CartanMatrix.cartanSpan C.cartan) :
    C.invariantForm hC x y = 0 := by
  refine C.invariantForm_eq_zero_of_iSup hC (Q := fun δ => δ = 0) (fun γ δ hγ hδ => ?_)
    (C.posNilradical_le_iSup hC hx) ?_
  · simpa [hδ] using hγ.ne'
  · rw [iSup_iSup_eq_left, ← C.cartanSpan_eq]
    exact hy

/-- `𝔫₋` is orthogonal to `𝔥`. -/
theorem invariantForm_neg_cartan {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.negNilradical C.cartan) (hy : y ∈ CartanMatrix.cartanSpan C.cartan) :
    C.invariantForm hC x y = 0 := by
  refine C.invariantForm_eq_zero_of_iSup hC (Q := fun δ => δ = 0) (fun γ δ hγ hδ => ?_)
    (C.negNilradical_le_iSup hC hx) ?_
  · simpa [hδ] using hγ.ne
  · rw [iSup_iSup_eq_left, ← C.cartanSpan_eq]
    exact hy

omit [Fintype I] in
/-- Every element is a sum of elements of the three parts. -/
theorem exists_triangular (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ p ∈ CartanMatrix.posNilradical C.cartan, ∃ h ∈ CartanMatrix.cartanSpan C.cartan,
      ∃ m ∈ CartanMatrix.negNilradical C.cartan, p + h + m = x := by
  refine C.rootSpace_induction (p := fun x => ∃ p ∈ CartanMatrix.posNilradical C.cartan,
    ∃ h ∈ CartanMatrix.cartanSpan C.cartan, ∃ m ∈ CartanMatrix.negNilradical C.cartan,
      p + h + m = x) x (fun γ x hx => ?_)
    ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by simp⟩ ?_
  · rcases C.rootSpace_trichotomy γ with h | h | h
    · exact ⟨x, h hx, 0, zero_mem _, 0, zero_mem _, by simp⟩
    · exact ⟨0, zero_mem _, x, h hx, 0, zero_mem _, by simp⟩
    · exact ⟨0, zero_mem _, 0, zero_mem _, x, h hx, by simp⟩
  · rintro x y ⟨p, hp, h, hh, m, hm, rfl⟩ ⟨p', hp', h', hh', m', hm', rfl⟩
    exact ⟨p + p', add_mem hp hp', h + h', add_mem hh hh', m + m', add_mem hm hm', by abel⟩

include hC in
/-- The decomposition into the three parts is unique. -/
theorem triangular_eq_zero {p h m : Matrix.ToLieAlgebra ℂ C.cartan}
    (hp : p ∈ CartanMatrix.posNilradical C.cartan) (hh : h ∈ CartanMatrix.cartanSpan C.cartan)
    (hm : m ∈ CartanMatrix.negNilradical C.cartan) (e : p + h + m = 0) :
    p = 0 ∧ h = 0 ∧ m = 0 := by
  have hp0 : p = 0 := C.eq_zero_of_invariantForm hC fun y => by
    obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := C.exists_triangular y
    have h1 : C.invariantForm hC (p + h + m) m' = 0 := by rw [e, map_zero, LinearMap.zero_apply]
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      C.invariantForm_comm hC h, C.invariantForm_neg_cartan hC hm' hh,
      C.invariantForm_neg_neg hC hm hm', add_zero, add_zero] at h1
    rw [map_add, map_add, C.invariantForm_pos_pos hC hp hp',
      C.invariantForm_pos_cartan hC hp hh', h1, add_zero, add_zero]
  have hm0 : m = 0 := C.eq_zero_of_invariantForm hC fun y => by
    obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := C.exists_triangular y
    have h1 : C.invariantForm hC (p + h + m) p' = 0 := by rw [e, map_zero, LinearMap.zero_apply]
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      C.invariantForm_comm hC h, C.invariantForm_pos_cartan hC hp' hh,
      C.invariantForm_pos_pos hC hp hp', zero_add, zero_add] at h1
    rw [map_add, map_add, h1, C.invariantForm_neg_cartan hC hm hh',
      C.invariantForm_neg_neg hC hm hm', add_zero, add_zero]
  exact ⟨hp0, by simpa [hp0, hm0] using e, hm0⟩

include hC in
/-- `𝔫₊` has `𝔥 + 𝔫₋` as a complement. -/
theorem isCompl_posNilradical :
    IsCompl (CartanMatrix.posNilradical C.cartan).toSubmodule
      (CartanMatrix.cartanSpan C.cartan ⊔ (CartanMatrix.negNilradical C.cartan).toSubmodule) := by
  refine ⟨disjoint_iff_inf_le.2 fun x ⟨hx, hx'⟩ => ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
  · obtain ⟨h, hh, m, hm, rfl⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨h1, -⟩ := C.triangular_eq_zero hC hx (neg_mem hh) (neg_mem hm) (by abel)
    simp [h1]
  · obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := C.exists_triangular x
    rw [add_assoc]
    exact Submodule.add_mem_sup hp (Submodule.add_mem_sup hh hm)

include hC in
/-- `𝔫₋` has `𝔥 + 𝔫₊` as a complement. -/
theorem isCompl_negNilradical :
    IsCompl (CartanMatrix.negNilradical C.cartan).toSubmodule
      (CartanMatrix.cartanSpan C.cartan ⊔ (CartanMatrix.posNilradical C.cartan).toSubmodule) := by
  refine ⟨disjoint_iff_inf_le.2 fun x ⟨hx, hx'⟩ => ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
  · obtain ⟨h, hh, p, hp, rfl⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨-, -, h1⟩ := C.triangular_eq_zero hC (neg_mem hp) (neg_mem hh) hx (by abel)
    simp [h1]
  · obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := C.exists_triangular x
    rw [add_comm, add_comm p h]
    exact Submodule.add_mem_sup hm (Submodule.add_mem_sup hh hp)

/-- The projection on `𝔫₊`. -/
def posProj : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  Submodule.projection _ _ (C.isCompl_posNilradical hC)

/-- The projection on `𝔫₋`. -/
def negProj : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  Submodule.projection _ _ (C.isCompl_negNilradical hC)

/-- The projection on `𝔥`. -/
def cartanProj : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  1 - C.posProj hC - C.negProj hC

/-- The three projections read off the decomposition. -/
theorem proj_add {p h m : Matrix.ToLieAlgebra ℂ C.cartan}
    (hp : p ∈ CartanMatrix.posNilradical C.cartan) (hh : h ∈ CartanMatrix.cartanSpan C.cartan)
    (hm : m ∈ CartanMatrix.negNilradical C.cartan) :
    C.posProj hC (p + h + m) = p ∧ C.cartanProj hC (p + h + m) = h ∧
      C.negProj hC (p + h + m) = m := by
  have h1 : C.posProj hC (p + h + m) = p := by
    rw [add_assoc, map_add]
    rw [show C.posProj hC p = p from Submodule.projection_apply_left _ ⟨p, hp⟩,
      show C.posProj hC (h + m) = 0 from
        Submodule.projection_apply_right _ ⟨_, Submodule.add_mem_sup hh hm⟩, add_zero]
  have h3 : C.negProj hC (p + h + m) = m := by
    rw [add_comm p h, map_add]
    rw [show C.negProj hC m = m from Submodule.projection_apply_left _ ⟨m, hm⟩,
      show C.negProj hC (h + p) = 0 from
        Submodule.projection_apply_right _ ⟨_, Submodule.add_mem_sup hh hp⟩, zero_add]
  refine ⟨h1, ?_, h3⟩
  rw [cartanProj, LinearMap.sub_apply, LinearMap.sub_apply, h1, h3, Module.End.one_apply]
  abel

/-- The values of the projections lie in the three parts and add up to the argument. -/
theorem proj_mem (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.posProj hC x ∈ CartanMatrix.posNilradical C.cartan ∧
      C.cartanProj hC x ∈ CartanMatrix.cartanSpan C.cartan ∧
        C.negProj hC x ∈ CartanMatrix.negNilradical C.cartan ∧
          C.posProj hC x + C.cartanProj hC x + C.negProj hC x = x := by
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := C.exists_triangular x
  obtain ⟨h1, h2, h3⟩ := C.proj_add hC hp hh hm
  rw [h1, h2, h3]
  exact ⟨hp, hh, hm, rfl⟩

/-- The projections on an element of `𝔫₊`. -/
theorem proj_of_mem_pos {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.posNilradical C.cartan) :
    C.posProj hC x = x ∧ C.cartanProj hC x = 0 ∧ C.negProj hC x = 0 := by
  simpa using C.proj_add hC hx (zero_mem _) (zero_mem _)

/-- The projections on an element of `𝔥`. -/
theorem proj_of_mem_cartan {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.cartanSpan C.cartan) :
    C.posProj hC x = 0 ∧ C.cartanProj hC x = x ∧ C.negProj hC x = 0 := by
  simpa using C.proj_add hC (zero_mem _) hx (zero_mem _)

/-- The projections on an element of `𝔫₋`. -/
theorem proj_of_mem_neg {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.negNilradical C.cartan) :
    C.posProj hC x = 0 ∧ C.cartanProj hC x = 0 ∧ C.negProj hC x = x := by
  simpa using C.proj_add hC (zero_mem _) (zero_mem _) hx

/-- `P₊` is adjoint to `P₋` and `P₀` to itself. -/
theorem invariantForm_proj (x y : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC (C.posProj hC x) y = C.invariantForm hC x (C.negProj hC y) ∧
      C.invariantForm hC (C.negProj hC x) y = C.invariantForm hC x (C.posProj hC y) ∧
        C.invariantForm hC (C.cartanProj hC x) y = C.invariantForm hC x (C.cartanProj hC y) := by
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := C.exists_triangular x
  obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := C.exists_triangular y
  obtain ⟨e1, e2, e3⟩ := C.proj_add hC hp hh hm
  obtain ⟨f1, f2, f3⟩ := C.proj_add hC hp' hh' hm'
  rw [e1, e2, e3, f1, f2, f3]
  simp only [map_add, LinearMap.add_apply, C.invariantForm_pos_pos hC hp hp',
    C.invariantForm_pos_cartan hC hp hh', C.invariantForm_neg_neg hC hm hm',
    C.invariantForm_neg_cartan hC hm hh', C.invariantForm_comm hC h p',
    C.invariantForm_pos_cartan hC hp' hh, C.invariantForm_comm hC h m',
    C.invariantForm_neg_cartan hC hm' hh, add_zero, zero_add, and_self]

include hC in
/-- The centre is zero. -/
theorem eq_zero_of_forall_lie {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ y : Matrix.ToLieAlgebra ℂ C.cartan, ⁅x, y⁆ = 0) :
    x = 0 := by
  refine C.eq_zero_of_invariantForm hC fun y => ?_
  have hlie : ∀ a b, C.invariantForm hC x ⁅a, b⁆ = 0 := fun a b => by
    rw [← C.invariantForm_lie hC, h, map_zero, LinearMap.zero_apply]
  have htop : LinearMap.ker (C.invariantForm hC x) = ⊤ := by
    refine CartanMatrix.serre_eq_top C.cartan _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
      fun a _ b _ => hlie a b
    · have e := hlie (CartanMatrix.serreE C.cartan i) (CartanMatrix.serreF C.cartan i)
      rwa [CartanMatrix.serre_lie_E_F, if_pos rfl] at e
    · have e := hlie (CartanMatrix.serreH C.cartan i) (CartanMatrix.serreE C.cartan i)
      rw [CartanMatrix.serre_lie_H_E, C.cartan_diag, map_zsmul, smul_eq_zero] at e
      exact e.resolve_left two_ne_zero
    · have e := hlie (CartanMatrix.serreH C.cartan i) (CartanMatrix.serreF C.cartan i)
      rw [CartanMatrix.serre_lie_H_F, C.cartan_diag, map_neg, neg_eq_zero, map_zsmul,
        smul_eq_zero] at e
      exact e.resolve_left two_ne_zero
  exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)

/-- The map `R = P₋ + P₀ / 2`. -/
def negHalf : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  C.negProj hC + (2 : ℂ)⁻¹ • C.cartanProj hC

/-- The map `R' = P₊ + P₀ / 2`. -/
def posHalf : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  C.posProj hC + (2 : ℂ)⁻¹ • C.cartanProj hC

/-- `R + R'` is the identity. -/
theorem negHalf_add_posHalf (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.negHalf hC x + C.posHalf hC x = x := by
  simp only [negHalf, posHalf, cartanProj, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, Module.End.one_apply]
  module

/-- `R' x = x - R x`. -/
theorem posHalf_eq_sub (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.posHalf hC x = x - C.negHalf hC x :=
  eq_sub_of_add_eq' (C.negHalf_add_posHalf hC x)

/-- `R` is adjoint to `R'`. -/
theorem invariantForm_negHalf (x y : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC (C.negHalf hC x) y = C.invariantForm hC x (C.posHalf hC y) := by
  obtain ⟨-, h2, h3⟩ := C.invariantForm_proj hC x y
  simp [negHalf, posHalf, h2, h3]

/-- `R'` is adjoint to `R`. -/
theorem invariantForm_posHalf (x y : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC (C.posHalf hC x) y = C.invariantForm hC x (C.negHalf hC y) := by
  rw [C.invariantForm_comm hC, ← C.invariantForm_negHalf hC, C.invariantForm_comm hC]

/-- `R` on the root space of a degree: `0`, `1 / 2` or `1` times the identity. -/
theorem negHalf_of_mem_rootSpace {γ : I →₀ ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace γ) :
    (0 < γ → C.negHalf hC x = 0) ∧ (γ = 0 → C.negHalf hC x = (2 : ℂ)⁻¹ • x) ∧
      (γ < 0 → C.negHalf hC x = x) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · obtain ⟨-, h2, h3⟩ := C.proj_of_mem_pos hC (C.rootSpace_le_posNilradical h hx)
    simp [negHalf, h2, h3]
  · rintro rfl
    obtain ⟨-, h2, h3⟩ := C.proj_of_mem_cartan hC (C.cartanSpan_eq.ge hx)
    simp [negHalf, h2, h3]
  · obtain ⟨-, h2, h3⟩ := C.proj_of_mem_neg hC (C.rootSpace_le_negNilradical h hx)
    simp [negHalf, h2, h3]

/-- **The modified Yang–Baxter equation** for `R = P₋ + P₀ / 2`. -/
theorem negHalf_lie (x y : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.negHalf hC ⁅C.negHalf hC x, y⁆ + C.negHalf hC ⁅x, C.negHalf hC y⁆ =
      C.negHalf hC ⁅x, y⁆ + ⁅C.negHalf hC x, C.negHalf hC y⁆ := by
  refine C.rootSpace_induction (p := fun x => C.negHalf hC ⁅C.negHalf hC x, y⁆ +
    C.negHalf hC ⁅x, C.negHalf hC y⁆ = C.negHalf hC ⁅x, y⁆ +
      ⁅C.negHalf hC x, C.negHalf hC y⁆) x (fun γ x hx => ?_) (by simp) (fun a b ha hb => by
    simp only [map_add, add_lie]
    linear_combination (norm := module) ha + hb)
  refine C.rootSpace_induction (p := fun y => C.negHalf hC ⁅C.negHalf hC x, y⁆ +
    C.negHalf hC ⁅x, C.negHalf hC y⁆ = C.negHalf hC ⁅x, y⁆ +
      ⁅C.negHalf hC x, C.negHalf hC y⁆) y (fun δ y hy => ?_) (by simp) (fun a b ha hb => by
    simp only [map_add, lie_add]
    linear_combination (norm := module) ha + hb)
  by_cases hγ0 : C.rootSpace γ = ⊥
  · rw [hγ0, Submodule.mem_bot] at hx
    simp [hx]
  by_cases hδ0 : C.rootSpace δ = ⊥
  · rw [hδ0, Submodule.mem_bot] at hy
    simp [hy]
  have key : ∀ ε, C.rootSpace ε ≠ ⊥ → 0 < ε ∨ ε = 0 ∨ ε < 0 := fun ε hε => by
    rcases eq_or_ne ε 0 with h | h
    · exact Or.inr (Or.inl h)
    · rcases C.nonneg_or_nonpos_of_rootSpace_ne_bot hε with h' | h'
      · exact Or.inl (lt_of_le_of_ne h' h.symm)
      · exact Or.inr (Or.inr (lt_of_le_of_ne h' h))
  obtain ⟨a1, a2, a3⟩ := C.negHalf_of_mem_rootSpace hC hx
  obtain ⟨b1, b2, b3⟩ := C.negHalf_of_mem_rootSpace hC hy
  obtain ⟨c1, c2, c3⟩ := C.negHalf_of_mem_rootSpace hC
    (C.lie_mem_rootSpace hC hx hy)
  rcases key γ hγ0 with hγ | rfl | hγ <;> rcases key δ hδ0 with hδ | rfl | hδ
  · simp [a1 hγ, b1 hδ, c1 (add_pos hγ hδ)]
  · simp [a1 hγ, b2 rfl, c1 (by simpa using hγ)]
  · simp [a1 hγ, b3 hδ]
  · simp [a2 rfl, b1 hδ, c1 (by simpa using hδ)]
  · have hxy : ⁅x, y⁆ = 0 := C.lie_eq_zero_of_mem_zero hx hy
    simp [a2 rfl, b2 rfl, hxy]
  · simp [a2 rfl, b3 hδ, c3 (by simpa using hδ), add_comm]
  · simp [a3 hγ, b1 hδ]
  · simp [a3 hγ, b2 rfl, c3 (by simpa using hγ)]
  · simp [a3 hγ, b3 hδ, c3 (Left.add_neg hγ hδ)]

end QuantumGroup.CartanDatum

end
