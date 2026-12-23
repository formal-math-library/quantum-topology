/-
Tests for the Bott–Samelson bimodule `B_s`.
-/
import Canon.RingTheory.BottSamelsonBimodule
import Canon.Lemmas.RingTheory.FixedTensorSubalgebra
import Canon.Lemmas.RingTheory.PolynomialReflection
import Canon.Soergel.Bimodule

/-!
# Tests for `BottSamelsonBimodule.cId`, `BottSamelsonBimodule.cRoot`, `BottSamelsonBimodule.piece`

For any ring endomorphism `s` of a commutative ring `R`:

* `a · c_id · b` is the pure tensor `a ⊗ b` (`smul_op_smul_cId`), and `c · c_id = c_id · c`
  exactly when `c` is fixed by `s`: the tensor product is over the fixed subring, no more and no
  less (`smul_cId_eq_op_smul_cId_iff`);
* `c_id · c_id = c_id` and `c_id · c_s = c_s`, the multiplication rules (3.4) and (3.5)
  (`cId_mul_cId`, `cId_mul_cRoot`), and `c_id`, `c_s` are not zero (`cId_ne_zero`, `cRoot_ne_zero`).

When `s` is an involution with `s α = -α`, `α` is regular and divides every `r - s r` (so that
the Demazure operator `∂_s r = (r - s r) / α` is defined):

* `r · c_s = c_s · r`, relation (3.2) (`smul_cRoot_eq_op_smul_cRoot`);
* `r · c_id = c_id · s r + ∂_s r · c_s`, relation (3.3) (`smul_cId_eq`);
* `c_s · c_s = c_s · α`, rule (3.6) (`cRoot_mul_cRoot`);
* `c_id`, `c_s` is a basis of `B_s` as a right and as a left module
  (`existsUnique_right`, `existsUnique_left`).

For a graded ring `R`:

* the pieces are those of `R ⊗ R`, graded by the total degree, moved down by one
  (`piece_eq_totalDegree`); the left and the right action of a homogeneous element of degree `i`
  raise the degree by `i` (`smul_mem_piece`, `op_smul_mem_piece`);
* a homogeneous `c` of degree `i` gives the two elements `c · c_id` and `c_id · c` of the piece of
  degree `i - 1`, which are equal exactly when `c` is fixed by `s`
  (`smul_cId_mem_piece_and_eq_iff`);
* `c_id` has degree `-1` and no other (`cId_mem_piece_iff`), `c_s` has degree `1` and no other
  (`cRoot_mem_piece_iff`), and `a · c_id · b` has degree `deg a + deg b - 1`
  (`smul_op_smul_cId_mem_piece_iff`);
* under the hypotheses above, for `s` graded and `α` of degree `2`: the piece of degree `d`
  consists of the `a · c_id + b · c_s` with `a` of degree `d + 1` and `b` of degree `d - 1`
  (`mem_piece_iff`), the pieces form a piece (`isInternal_piece`), and a piece vanishes when
  `R` has nothing in degree `d + 1` (`piece_eq_bot`).

The source's case, the polynomial functions on `k^σ` over a domain `k` with `2` invertible (the
source has `ℝ`), with `s` the reflection with root `α = ∑ a_l x_l` and coroot `c`, and the linear
forms in degree `2`: the hypotheses hold, so the bases, the relation (3.3) and the grading are as
in the source (`reflection_existsUnique_right`, `reflection_existsUnique_left`,
`reflection_smul_cId`, `reflection_isInternal_piece`, `reflection_mem_piece_iff`), and `B_s`
vanishes in the degrees below `-1` (`reflection_piece_eq_bot`).

The bimodule `B_i` of the triply graded link homology, `Soergel.soergel`, is the Bott–Samelson
bimodule of the transposition of two neighbouring variables of `k[x_1, …, x_n]`, with the same
pure tensors and the same piece (`exists_addEquiv_soergel`).
-/

namespace BottSamelsonBimodule

namespace Sanity

open TensorProduct MulOpposite

section General

variable {R : Type*} [CommRing R] (s : R →+* R)

/-- `a · c_id · b` is the pure tensor `a ⊗ b`: the left action is on the left factor and the
right action on the right factor. -/
theorem smul_op_smul_cId (a b : R) :
    a • op b • cId s = a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b := by
  change a • (((1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b) *
    ((1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R))) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, smul_tmul', smul_eq_mul, mul_one, mul_one, mul_one]

/-- `a · c_id = a ⊗ 1`. -/
theorem smul_cId (a : R) : a • cId s = a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) := by
  simpa using smul_op_smul_cId s a 1

/-- `c_id · b = 1 ⊗ b`. -/
theorem op_smul_cId (b : R) :
    op b • cId s = (1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b := by
  simpa using smul_op_smul_cId s 1 b

/-- `c · c_id = c_id · c` exactly when `c` is fixed by `s`: the tensor product is taken over the
subring of the elements fixed by `s`. -/
theorem smul_cId_eq_op_smul_cId_iff (c : R) : c • cId s = op c • cId s ↔ s c = c := by
  rw [smul_cId, op_smul_cId]
  exact FixedTensor.tmul_one_eq_one_tmul_iff s c

/-- Rule (3.4): `c_id · c_id = c_id`. -/
theorem cId_mul_cId : cId s * cId s = cId s :=
  one_mul (1 : R ⊗[RingHom.eqLocus s (RingHom.id R)] R)

/-- Rule (3.5): `c_id · c_s = c_s`. -/
theorem cId_mul_cRoot [Invertible (2 : R)] (α : R) : cId s * cRoot s α = cRoot s α :=
  one_mul (cRoot s α : R ⊗[RingHom.eqLocus s (RingHom.id R)] R)

/-- `c_id` is not zero. -/
theorem cId_ne_zero [Nontrivial R] : cId s ≠ 0 := by
  intro h
  have h1 : FixedTensor.mulHom s (cId s) = 1 := (FixedTensor.mulHom_tmul s 1 1).trans (mul_one 1)
  have h0 : FixedTensor.mulHom s (cId s) = 0 :=
    (congrArg (FixedTensor.mulHom s) h).trans (map_zero _)
  exact zero_ne_one (h0.symm.trans h1)

/-- `c_s` is not zero when `α` is not. -/
theorem cRoot_ne_zero [Invertible (2 : R)] {α : R} (hα : α ≠ 0) : cRoot s α ≠ 0 := by
  intro h
  have h1 : FixedTensor.mulHom s (cRoot s α) = α := FixedTensor.mulHom_half
  have h0 : FixedTensor.mulHom s (cRoot s α) = 0 :=
    (congrArg (FixedTensor.mulHom s) h).trans (map_zero _)
  exact hα (h1.symm.trans h0)

end General

section Reflection

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {s : R →+* R} {α : R}
  (hs : ∀ r, s (s r) = r) (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0)
  (hdiv : ∀ r, α ∣ r - s r)

include hs hα hreg hdiv

/-- Relation (3.2): `r · c_s = c_s · r`. -/
theorem smul_cRoot_eq_op_smul_cRoot (r : R) : r • cRoot s α = op r • cRoot s α := by
  have h := FixedTensor.tmul_one_mul_half hs hα hreg hdiv r
  rw [← FixedTensor.smul_eq_tmul_one_mul] at h
  exact h

omit hdiv in
/-- Relation (3.3): `r · c_id = c_id · s r + ∂_s r · c_s`, where `q = ∂_s r` is the quotient of
`r - s r` by `α`. -/
theorem smul_cId_eq {r q : R} (h : r - s r = α * q) :
    r • cId s = op (s r) • cId s + q • cRoot s α := by
  rw [smul_cId, op_smul_cId]
  exact FixedTensor.tmul_one_eq hs hα hreg h

/-- Rule (3.6): `c_s · c_s = c_s · α`. -/
theorem cRoot_mul_cRoot : cRoot s α * cRoot s α = op α • cRoot s α :=
  FixedTensor.half_mul_half hs hα hreg hdiv

/-- `c_id`, `c_s` is a basis of `B_s` as a right module. -/
theorem existsUnique_right (x : BottSamelsonBimodule s) :
    ∃! p : R × R, x = op p.1 • cId s + op p.2 • cRoot s α := by
  obtain ⟨a, b, hab⟩ := FixedTensor.exists_right hs hα hreg hdiv x
  refine ⟨(a, b), ?_, ?_⟩
  · change x = op a • cId s + op b • cRoot s α
    rw [op_smul_cId]
    exact hab
  · rintro ⟨a', b'⟩ h
    have h' : x = op a' • cId s + op b' • cRoot s α := h
    rw [op_smul_cId] at h'
    obtain ⟨h1, h2⟩ := FixedTensor.right_unique hs hα hreg (hab.symm.trans h')
    exact Prod.ext h1.symm h2.symm

/-- `c_id`, `c_s` is a basis of `B_s` as a left module. -/
theorem existsUnique_left (x : BottSamelsonBimodule s) :
    ∃! p : R × R, x = p.1 • cId s + p.2 • cRoot s α := by
  obtain ⟨a, b, hab⟩ := FixedTensor.exists_left hs hα hreg hdiv x
  refine ⟨(a, b), ?_, ?_⟩
  · change x = a • cId s + b • cRoot s α
    rw [smul_cId]
    exact hab
  · rintro ⟨a', b'⟩ h
    have h' : x = a' • cId s + b' • cRoot s α := h
    rw [smul_cId] at h'
    obtain ⟨h1, h2⟩ := FixedTensor.left_unique hα hreg (hab.symm.trans h')
    exact Prod.ext h1.symm h2.symm

end Reflection

section Graded

variable {R : Type*} [CommRing R] (s : R →+* R) {σ : Type*} [SetLike σ R]

/-- The shift: the piece of degree `d` of `B_s` is the part of total degree `d + 1` of
`R ⊗ R`. -/
theorem piece_eq_totalDegree (𝒜 : ℤ → σ) (d : ℤ) :
    piece s 𝒜 d = FixedTensor.totalDegree s 𝒜 (d + 1) := by
  simp only [piece, FixedTensor.totalDegree, smul_op_smul_cId]
  rfl

/-- For `c` of degree `i`, both `c · c_id` and `c_id · c` lie in the piece of degree `i - 1` of
`B_s`, and they are the same element exactly when `c` is fixed by `s`: inside a piece an element
passes across the tensor sign when it is fixed, and only then. -/
theorem smul_cId_mem_piece_and_eq_iff (𝒜 : ℤ → σ) (h1 : (1 : R) ∈ 𝒜 0) {i : ℤ} {c : R}
    (hc : c ∈ 𝒜 i) :
    c • cId s ∈ piece s 𝒜 (i - 1) ∧ op c • cId s ∈ piece s 𝒜 (i - 1) ∧
      (c • cId s = op c • cId s ↔ s c = c) :=
  ⟨AddSubgroup.subset_closure ⟨i, 0, c, 1, hc, h1, by ring, by rw [op_one, one_smul]⟩,
    AddSubgroup.subset_closure ⟨0, i, 1, c, h1, hc, by ring, by rw [one_smul]⟩,
    smul_cId_eq_op_smul_cId_iff s c⟩

variable [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- The left action of a homogeneous element of degree `i` raises the degree by `i`. -/
theorem smul_mem_piece {i d : ℤ} {a : R} {x : BottSamelsonBimodule s} (ha : a ∈ 𝒜 i)
    (hx : x ∈ piece s 𝒜 d) : a • x ∈ piece s 𝒜 (i + d) := by
  rw [piece_eq_totalDegree] at hx ⊢
  have h := FixedTensor.smul_mem 𝒜 ha hx
  rw [← add_assoc] at h
  exact h

/-- The right action of a homogeneous element of degree `i` raises the degree by `i`. -/
theorem op_smul_mem_piece {i d : ℤ} {a : R} {x : BottSamelsonBimodule s} (ha : a ∈ 𝒜 i)
    (hx : x ∈ piece s 𝒜 d) : op a • x ∈ piece s 𝒜 (d + i) := by
  rw [piece_eq_totalDegree] at hx ⊢
  have h := FixedTensor.one_tmul_mul_mem 𝒜 ha hx
  rw [add_right_comm] at h
  exact h

/-- `c_id` is homogeneous of degree `-1`, and of no other degree. -/
theorem cId_mem_piece_iff [Nontrivial R] {d : ℤ} : cId s ∈ piece s 𝒜 d ↔ d = -1 := by
  rw [piece_eq_totalDegree]
  constructor
  · intro h
    have h1 : (1 : R) ∈ 𝒜 (d + 1) := by
      have h2 := FixedTensor.mulHom_mem 𝒜 h
      rwa [show FixedTensor.mulHom s (cId s) = 1 from
        (FixedTensor.mulHom_tmul s 1 1).trans (mul_one 1)] at h2
    have := DirectSum.degree_eq_of_mem_mem 𝒜 h1 (SetLike.one_mem_graded 𝒜) one_ne_zero
    omega
  · rintro rfl
    exact FixedTensor.tmul_mem 𝒜 (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded 𝒜)
      (by norm_num)

/-- `c_s` is homogeneous of degree `1`, and of no other degree, for `α ≠ 0` of degree `2`. -/
theorem cRoot_mem_piece_iff [Invertible (2 : R)] {α : R} (hαg : α ∈ 𝒜 2) (hα0 : α ≠ 0) {d : ℤ} :
    cRoot s α ∈ piece s 𝒜 d ↔ d = 1 := by
  rw [piece_eq_totalDegree]
  constructor
  · intro h
    have h1 : α ∈ 𝒜 (d + 1) := by
      have h2 := FixedTensor.mulHom_mem 𝒜 h
      rwa [show FixedTensor.mulHom s (cRoot s α) = α from FixedTensor.mulHom_half] at h2
    have := DirectSum.degree_eq_of_mem_mem 𝒜 h1 hαg hα0
    omega
  · rintro rfl
    exact FixedTensor.half_mem 𝒜 hαg

/-- `a · c_id · b` has degree `deg a + deg b - 1`, and no other degree when `a * b ≠ 0`. -/
theorem smul_op_smul_cId_mem_piece_iff {i j d : ℤ} {a b : R} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j)
    (hab : a * b ≠ 0) : a • op b • cId s ∈ piece s 𝒜 d ↔ d = i + j - 1 := by
  rw [piece_eq_totalDegree, smul_op_smul_cId]
  constructor
  · intro h
    have h1 : a * b ∈ 𝒜 (d + 1) := by
      have h2 := FixedTensor.mulHom_mem 𝒜 h
      rwa [FixedTensor.mulHom_tmul] at h2
    have := DirectSum.degree_eq_of_mem_mem 𝒜 h1 (SetLike.mul_mem_graded ha hb) hab
    omega
  · rintro rfl
    exact FixedTensor.tmul_mem 𝒜 ha hb (by ring)

variable [Invertible (2 : R)] {s} {α : R}
  (hs : ∀ r, s (s r) = r) (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0)
  (hdiv : ∀ r, α ∣ r - s r) (hsg : ∀ i r, r ∈ 𝒜 i → s r ∈ 𝒜 i)

include hs hα hreg hdiv hsg

/-- The graded basis: the piece of degree `d` consists of the `a · c_id + b · c_s` with `a` of
degree `d + 1` and `b` of degree `d - 1`. -/
theorem mem_piece_iff (hαg : α ∈ 𝒜 2) {d : ℤ} {x : BottSamelsonBimodule s} :
    x ∈ piece s 𝒜 d ↔ ∃ a ∈ 𝒜 (d + 1), ∃ b ∈ 𝒜 (d - 1), x = a • cId s + b • cRoot s α := by
  rw [piece_eq_totalDegree]
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, hab⟩ := (FixedTensor.mem_iff 𝒜 hs hα hreg hdiv hsg hαg).mp hx
    refine ⟨a, ha, b, ?_, ?_⟩
    · rwa [show d + 1 - 2 = d - 1 by ring] at hb
    · rw [smul_cId]
      exact hab
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [smul_cId] at hab
    refine (FixedTensor.mem_iff 𝒜 hs hα hreg hdiv hsg hαg).mpr ⟨a, ha, b, ?_, hab⟩
    rwa [show d + 1 - 2 = d - 1 by ring]

/-- The pieces form a grading of `B_s`. -/
theorem isInternal_piece : DirectSum.IsInternal (piece s 𝒜) := by
  have h : piece s 𝒜 = fun d => FixedTensor.totalDegree s 𝒜 (d + 1) :=
    funext (piece_eq_totalDegree s 𝒜)
  rw [h]
  exact ⟨FixedTensor.injective_coe 𝒜 hs hα hreg hdiv hsg, FixedTensor.surjective_coe 𝒜⟩

/-- The piece of degree `d` vanishes when `R` has nothing in degree `d + 1`. -/
theorem piece_eq_bot {d : ℤ} (h0 : ∀ r ∈ 𝒜 (d + 1), r = 0) : piece s 𝒜 d = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
  rw [piece_eq_totalDegree] at hx
  exact FixedTensor.eq_zero_of_mem 𝒜 hs hα hreg hdiv hsg h0 hx

end Graded

section PolynomialFunctions

open MvPolynomial

variable {σ k : Type*} [Fintype σ] [CommRing k] [IsDomain k] [Invertible (2 : MvPolynomial σ k)]
  {a c : σ → k} (h : ∑ l, a l * c l = 2)

include h

/-- For the polynomial functions on `k^σ` and the reflection with root `α = ∑ a_l x_l` and coroot
`c`: `c_id`, `c_s` is a basis of `B_s` as a right module. -/
theorem reflection_existsUnique_right
    (x : BottSamelsonBimodule (PolynomialReflection.hom a c).toRingHom) :
    ∃! p : MvPolynomial σ k × MvPolynomial σ k,
      x = op p.1 • cId (PolynomialReflection.hom a c).toRingHom +
        op p.2 • cRoot (PolynomialReflection.hom a c).toRingHom (PolynomialReflection.root a) :=
  existsUnique_right (s := (PolynomialReflection.hom a c).toRingHom)
    (α := PolynomialReflection.root a) (PolynomialReflection.hom_hom h)
    (PolynomialReflection.hom_root h)
    (PolynomialReflection.root_mul_eq_zero h
      (PolynomialReflection.two_ne_zero_of_invertible (σ := σ)))
    PolynomialReflection.root_dvd x

/-- For the polynomial functions on `k^σ` and the reflection with root `α = ∑ a_l x_l` and coroot
`c`: `c_id`, `c_s` is a basis of `B_s` as a left module. -/
theorem reflection_existsUnique_left
    (x : BottSamelsonBimodule (PolynomialReflection.hom a c).toRingHom) :
    ∃! p : MvPolynomial σ k × MvPolynomial σ k,
      x = p.1 • cId (PolynomialReflection.hom a c).toRingHom +
        p.2 • cRoot (PolynomialReflection.hom a c).toRingHom (PolynomialReflection.root a) :=
  existsUnique_left (s := (PolynomialReflection.hom a c).toRingHom)
    (α := PolynomialReflection.root a) (PolynomialReflection.hom_hom h)
    (PolynomialReflection.hom_root h)
    (PolynomialReflection.root_mul_eq_zero h
      (PolynomialReflection.two_ne_zero_of_invertible (σ := σ)))
    PolynomialReflection.root_dvd x

/-- For the polynomial functions on `k^σ` and the reflection `s` with root `α` and coroot `c`:
every `r` has a Demazure quotient `q = (r - s r) / α`, and `r · c_id = c_id · s r + q · c_s`. -/
theorem reflection_smul_cId (r : MvPolynomial σ k) :
    ∃ q, r - PolynomialReflection.hom a c r = PolynomialReflection.root a * q ∧
      r • cId (PolynomialReflection.hom a c).toRingHom =
        op (PolynomialReflection.hom a c r) • cId (PolynomialReflection.hom a c).toRingHom +
          q • cRoot (PolynomialReflection.hom a c).toRingHom (PolynomialReflection.root a) := by
  obtain ⟨q, hq⟩ := PolynomialReflection.root_dvd (a := a) (c := c) r
  exact ⟨q, hq, smul_cId_eq (s := (PolynomialReflection.hom a c).toRingHom)
    (α := PolynomialReflection.root a) (PolynomialReflection.hom_hom h)
    (PolynomialReflection.hom_root h)
    (PolynomialReflection.root_mul_eq_zero h
      (PolynomialReflection.two_ne_zero_of_invertible (σ := σ)))
    hq⟩

/-- For the polynomial functions on `k^σ`, graded with the linear forms in degree `2`, and a
reflection: the pieces form a grading of `B_s`. -/
theorem reflection_isInternal_piece :
    DirectSum.IsInternal (piece (PolynomialReflection.hom a c).toRingHom
      (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)))) := by
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ))) :=
    weightedGradedAlgebra k _
  exact isInternal_piece (s := (PolynomialReflection.hom a c).toRingHom)
    (α := PolynomialReflection.root a) _ (PolynomialReflection.hom_hom h)
    (PolynomialReflection.hom_root h)
    (PolynomialReflection.root_mul_eq_zero h
      (PolynomialReflection.two_ne_zero_of_invertible (σ := σ)))
    PolynomialReflection.root_dvd PolynomialReflection.hom_mem

/-- For the polynomial functions on `k^σ`, graded with the linear forms in degree `2`, and a
reflection: the piece of degree `d` of `B_s` consists of the `p · c_id + q · c_s` with `p` of
degree `d + 1` and `q` of degree `d - 1`. -/
theorem reflection_mem_piece_iff {d : ℤ}
    {x : BottSamelsonBimodule (PolynomialReflection.hom a c).toRingHom} :
    x ∈ piece (PolynomialReflection.hom a c).toRingHom
        (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ))) d ↔
      ∃ p ∈ weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) (d + 1),
        ∃ q ∈ weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) (d - 1),
          x = p • cId (PolynomialReflection.hom a c).toRingHom +
            q • cRoot (PolynomialReflection.hom a c).toRingHom (PolynomialReflection.root a) := by
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ))) :=
    weightedGradedAlgebra k _
  exact mem_piece_iff (s := (PolynomialReflection.hom a c).toRingHom)
    (α := PolynomialReflection.root a) _ (PolynomialReflection.hom_hom h)
    (PolynomialReflection.hom_root h)
    (PolynomialReflection.root_mul_eq_zero h
      (PolynomialReflection.two_ne_zero_of_invertible (σ := σ)))
    PolynomialReflection.root_dvd PolynomialReflection.hom_mem PolynomialReflection.root_mem

/-- For the polynomial functions on `k^σ`, graded with the linear forms in degree `2`, and a
reflection: `B_s` vanishes in the degrees below `-1`. -/
theorem reflection_piece_eq_bot {d : ℤ} (hd : d < -1) :
    piece (PolynomialReflection.hom a c).toRingHom
      (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ))) d = ⊥ := by
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ))) :=
    weightedGradedAlgebra k _
  exact piece_eq_bot (s := (PolynomialReflection.hom a c).toRingHom)
    (α := PolynomialReflection.root a) _ (PolynomialReflection.hom_hom h)
    (PolynomialReflection.hom_root h)
    (PolynomialReflection.root_mul_eq_zero h
      (PolynomialReflection.two_ne_zero_of_invertible (σ := σ)))
    PolynomialReflection.root_dvd PolynomialReflection.hom_mem
    fun r hr => PolynomialReflection.eq_zero_of_mem_of_neg (by omega) hr

end PolynomialFunctions

section TypeA

/-- The bimodule `B_i` of the triply graded link homology, `Soergel.soergel`, is the Bott–Samelson
bimodule of the transposition of the `i`-th and the next variable of `k[x_1, …, x_n]`, graded
with the variables in degree `2`: an additive bijection sends `a · c_id · b` to the pure tensor
`a ⊗ b` and the piece of degree `d` onto the part of internal degree `d` in homological degree
`0`. -/
theorem exists_addEquiv_soergel (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    ∃ e : BottSamelsonBimodule (Soergel.swapVar k n i).toRingHom ≃+
        (Soergel.soergel k n i).carrier,
      (∀ a b : MvPolynomial (Fin n) k,
        e (a • op b • cId (Soergel.swapVar k n i).toRingHom) =
          a ⊗ₜ[Soergel.invariants k n i] b) ∧
      ∀ (d : ℤ) (x : BottSamelsonBimodule (Soergel.swapVar k n i).toRingHom),
        x ∈ piece (Soergel.swapVar k n i).toRingHom (Soergel.polyPiece k n) d ↔
          e x ∈ (Soergel.soergel k n i).piece d 0 := by
  have hB : ∀ x, x ∈ Soergel.invariants k n i ↔ (Soergel.swapVar k n i).toRingHom x = x :=
    Soergel.mem_invariants k n i
  refine ⟨FixedTensor.subalgebraEquiv _ (Soergel.invariants k n i) hB, fun a b => ?_,
    fun d x => ?_⟩
  · exact congrArg (FixedTensor.subalgebraEquiv _ (Soergel.invariants k n i) hB)
      (smul_op_smul_cId _ a b)
  · have h : (Soergel.soergel k n i).piece d 0 = Soergel.soergelPiece k n i (d + 1) := by
      change (if (0 : ℤ) = 0 then Soergel.soergelPiece k n i (d + 1) else ⊥) = _
      exact if_pos rfl
    rw [piece_eq_totalDegree, h]
    exact FixedTensor.mem_totalDegree_iff_subalgebraEquiv_mem _ _ hB (Soergel.polyPiece k n)
      (d + 1) x

end TypeA

end Sanity

end BottSamelsonBimodule
