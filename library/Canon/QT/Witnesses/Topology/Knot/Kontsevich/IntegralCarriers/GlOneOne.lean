import Canon.QT.Witnesses.Topology.Knot.Kontsevich.IntegralCarriers.LeftPairing

noncomputable section

namespace KontsevichCarriersCheck

namespace GlOneOne

open KontsevichCarriers KontsevichCarriers.SuperSymmetricAlgebra

/-- The even part: the vectors with `a = b = 0`. -/
def evenSub : Submodule ℚ (Fin 4 → ℚ) where
  carrier := {v | v 2 = 0 ∧ v 3 = 0}
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    simp [h1, h2, h3, h4]
  zero_mem' := by simp
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    simp [h1, h2]

/-- The odd part: the vectors with `h = c = 0`. -/
def oddSub : Submodule ℚ (Fin 4 → ℚ) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0}
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    simp [h1, h2, h3, h4]
  zero_mem' := by simp
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    simp [h1, h2]

/-- The parity grading of `gl(1|1)`. -/
def gr : ZMod 2 → Submodule ℚ (Fin 4 → ℚ) := fun i => if i = 0 then evenSub else oddSub

/-- Even vectors are those with `a = b = 0`. -/
theorem mem_gr_zero (v : Fin 4 → ℚ) : v ∈ gr 0 ↔ v 2 = 0 ∧ v 3 = 0 := by
  simp only [gr]
  rfl

/-- Odd vectors are those with `h = c = 0`. -/
theorem mem_gr_one (v : Fin 4 → ℚ) : v ∈ gr 1 ↔ v 0 = 0 ∧ v 1 = 0 := by
  simp only [gr, if_neg (by decide : (1 : ZMod 2) ≠ 0)]
  rfl

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  revert s
  decide

/-- The even component of a vector. -/
def evenProj : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![v 0, v 1, 0, 0]
  map_add' v w := by
    ext j
    fin_cases j <;> simp
  map_smul' c v := by
    ext j
    fin_cases j <;> simp

/-- The odd component of a vector. -/
def oddProj : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![0, 0, v 2, v 3]
  map_add' v w := by
    ext j
    fin_cases j <;> simp
  map_smul' c v := by
    ext j
    fin_cases j <;> simp

/-- The even component is even. -/
theorem evenProj_mem (v : Fin 4 → ℚ) : evenProj v ∈ gr 0 := by
  rw [mem_gr_zero]
  simp [evenProj]

/-- The odd component is odd. -/
theorem oddProj_mem (v : Fin 4 → ℚ) : oddProj v ∈ gr 1 := by
  rw [mem_gr_one]
  simp [oddProj]

/-- The parity decomposition of `gl(1|1)`, built from the two coordinate projections. -/
@[reducible]
def decomposition : DirectSum.Decomposition gr where
  decompose' v := DirectSum.of (fun i => gr i) 0 ⟨evenProj v, evenProj_mem v⟩ +
    DirectSum.of (fun i => gr i) 1 ⟨oddProj v, oddProj_mem v⟩
  left_inv v := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    ext j
    fin_cases j <;> simp [evenProj, oddProj]
  right_inv d := by
    have hd : d =
        DirectSum.of (fun i => gr i) 0 (d 0) + DirectSum.of (fun i => gr i) 1 (d 1) := by
      ext i : 1
      rcases zmod_two_cases i with rfl | rfl
      · rw [DirectSum.add_apply, DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ (by decide : (0 : ZMod 2) ≠ 1), add_zero]
      · rw [DirectSum.add_apply, DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ (by decide : (1 : ZMod 2) ≠ 0), zero_add]
    have h0 := (mem_gr_zero _).1 (d 0).2
    have h1 := (mem_gr_one _).1 (d 1).2
    conv_lhs => rw [hd]
    conv_rhs => rw [hd]
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    congr 2
    · ext j
      fin_cases j <;> simp [evenProj] <;>
        first | exact h1.1 | exact h1.2 | exact h0.1.symm | exact h0.2.symm
    · ext j
      fin_cases j <;> simp [oddProj] <;>
        first | exact h0.1 | exact h0.2 | exact h1.1.symm | exact h1.2.symm

attribute [local instance] decomposition

/-- The bracket of `gl(1|1)` in coordinates. -/
def bracket : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearMap.mk₂ ℚ (fun v w => ![0, v 2 * w 3 + v 3 * w 2, v 0 * w 2 - v 2 * w 0,
      v 3 * w 0 - v 0 * w 3])
    (fun _ _ _ => by ext j; fin_cases j <;> simp <;> ring)
    (fun _ _ _ => by ext j; fin_cases j <;> simp <;> ring)
    (fun _ _ _ => by ext j; fin_cases j <;> simp <;> ring)
    (fun _ _ _ => by ext j; fin_cases j <;> simp <;> ring)

/-- The bracket in coordinates. -/
theorem bracket_apply (v w : Fin 4 → ℚ) : bracket v w = ![0, v 2 * w 3 + v 3 * w 2,
    v 0 * w 2 - v 2 * w 0, v 3 * w 0 - v 0 * w 3] := rfl

/-- A homogeneous vector, written by its vanishing coordinates. -/
theorem mem_gr_cases {i : ZMod 2} {v : Fin 4 → ℚ} (hv : v ∈ gr i) :
    (i = 0 ∧ v 2 = 0 ∧ v 3 = 0) ∨ (i = 1 ∧ v 0 = 0 ∧ v 1 = 0) := by
  rcases zmod_two_cases i with rfl | rfl
  · exact Or.inl ⟨rfl, (mem_gr_zero v).1 hv⟩
  · exact Or.inr ⟨rfl, (mem_gr_one v).1 hv⟩

/-- `(1 : ZMod 2).val = 1`. -/
theorem val_one : (1 : ZMod 2).val = 1 := rfl

/-- The Lie superalgebra `gl(1|1)`. -/
def bracketStructure : LieSuperalgebra gr where
  bracket := bracket
  bracket_mem i j x y hx hy := by
    rcases mem_gr_cases hx with ⟨rfl, hx2, hx3⟩ | ⟨rfl, hx0, hx1⟩ <;>
    rcases mem_gr_cases hy with ⟨rfl, hy2, hy3⟩ | ⟨rfl, hy0, hy1⟩
    · rw [zero_add, mem_gr_zero]; simp [bracket_apply, *]
    · rw [zero_add, mem_gr_one]; simp [bracket_apply, *]
    · rw [add_zero, mem_gr_one]; simp [bracket_apply, *]
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl, mem_gr_zero]
      simp [bracket_apply, *]
  skew i j x y hx hy := by
    rcases mem_gr_cases hx with ⟨rfl, hx2, hx3⟩ | ⟨rfl, hx0, hx1⟩ <;>
    rcases mem_gr_cases hy with ⟨rfl, hy2, hy3⟩ | ⟨rfl, hy0, hy1⟩ <;>
    · ext j
      fin_cases j <;> simp [bracket_apply, val_one, *] <;>
        ring
  jacobi i j l x y z hx hy hz := by
    rcases mem_gr_cases hx with ⟨rfl, hx2, hx3⟩ | ⟨rfl, hx0, hx1⟩ <;>
    rcases mem_gr_cases hy with ⟨rfl, hy2, hy3⟩ | ⟨rfl, hy0, hy1⟩ <;>
    rcases mem_gr_cases hz with ⟨rfl, hz2, hz3⟩ | ⟨rfl, hz0, hz1⟩ <;>
    · ext j
      fin_cases j <;>
        simp [bracket_apply, val_one, *] <;> ring

/-- The supertrace form of `gl(1|1)` in coordinates. -/
def str : LinearMap.BilinForm ℚ (Fin 4 → ℚ) :=
  LinearMap.mk₂ ℚ (fun v w => v 0 * w 0 + v 0 * w 1 + v 1 * w 0 + v 2 * w 3 - v 3 * w 2)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The supertrace form in coordinates. -/
theorem str_apply (v w : Fin 4 → ℚ) :
    str v w = v 0 * w 0 + v 0 * w 1 + v 1 * w 0 + v 2 * w 3 - v 3 * w 2 := rfl

/-- The supertrace form is even. -/
theorem str_even : IsEvenForm gr str := by
  intro p q x y hx hy hpq
  rcases mem_gr_cases hx with ⟨rfl, hx2, hx3⟩ | ⟨rfl, hx0, hx1⟩ <;>
  rcases mem_gr_cases hy with ⟨rfl, hy2, hy3⟩ | ⟨rfl, hy0, hy1⟩
  · exact absurd rfl hpq
  · simp [str_apply, hx2, hx3, hy0, hy1]
  · simp [str_apply, hx0, hx1, hy2, hy3]
  · exact absurd rfl hpq

/-- The supertrace form is supersymmetric. -/
theorem str_supersymm (p q : ZMod 2) (x y : Fin 4 → ℚ) (hx : x ∈ gr p) (hy : y ∈ gr q) :
    str x y = (-1 : ℚ) ^ (p.val * q.val) * str y x := by
  rcases mem_gr_cases hx with ⟨rfl, hx2, hx3⟩ | ⟨rfl, hx0, hx1⟩ <;>
  rcases mem_gr_cases hy with ⟨rfl, hy2, hy3⟩ | ⟨rfl, hy0, hy1⟩ <;>
  · simp [str_apply, val_one, *] <;> ring

/-- The supertrace form is invariant: `B([x, y], z) = B(x, [y, z])`. -/
theorem str_invariant : IsInvariantForm bracketStructure str := by
  intro x y z
  change str (bracket x y) z = str x (bracket y z)
  simp [str_apply, bracket_apply]
  ring

end GlOneOne

end KontsevichCarriersCheck

end

noncomputable section

namespace KontsevichCarriersCheck

open KontsevichCarriers KontsevichCarriers.SuperSymmetricAlgebra

/-- The grading of `ℚ²` in which every vector is odd. -/
def allOdd : ZMod 2 → Submodule ℚ (Fin 2 → ℚ) := fun i => if i = 1 then ⊤ else ⊥

/-- Every vector lies in the odd part. -/
theorem mem_allOdd_one (v : Fin 2 → ℚ) : v ∈ allOdd 1 := by simp [allOdd]

/-- The even part is zero. -/
theorem eq_zero_of_mem_allOdd_zero {v : Fin 2 → ℚ} (hv : v ∈ allOdd 0) : v = 0 := by
  simpa [allOdd] using hv

/-- The decomposition of `ℚ²` into its (zero) even and (whole) odd part, built directly. -/
@[reducible]
def allOddDecomposition : DirectSum.Decomposition allOdd where
  decompose' v := DirectSum.of (fun i => allOdd i) 1 ⟨v, mem_allOdd_one v⟩
  left_inv v := by simp
  right_inv d := by
    have hd : d = DirectSum.of (fun i => allOdd i) 1 (d 1) := by
      ext i : 1
      have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
      rcases h2 i with rfl | rfl
      · exact Subtype.ext ((eq_zero_of_mem_allOdd_zero (d 0).2).trans
          (eq_zero_of_mem_allOdd_zero (DirectSum.of (fun i => allOdd i) 1 (d 1) 0).2).symm)
      · rw [DirectSum.of_eq_same]
    conv_rhs => rw [hd]
    rw [hd]
    simp

attribute [local instance] allOddDecomposition

/-- The symplectic form `B(v, w) = v₀ w₁ - v₁ w₀`. -/
def symp : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun v w => v 0 * w 1 - v 1 * w 0) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The symplectic form is even: the even part is zero. -/
theorem symp_even : IsEvenForm allOdd symp := by
  intro p q x y hx hy hpq
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases h2 p with rfl | rfl
  · rw [eq_zero_of_mem_allOdd_zero hx, map_zero, LinearMap.zero_apply]
  · rcases h2 q with rfl | rfl
    · rw [eq_zero_of_mem_allOdd_zero hy, map_zero]
    · exact absurd rfl hpq

/-- The first basis vector. -/
def e₀ : Fin 2 → ℚ := Pi.single 0 1

/-- The second basis vector. -/
def e₁ : Fin 2 → ℚ := Pi.single 1 1

/-- The pairing of `e₀ e₁` with itself is `1`: the odd sign shows. -/
theorem pairing_e₀e₁ :
    pairing symp symp_even (superSymι allOdd e₀ * superSymι allOdd e₁)
      (superSymι allOdd e₀ * superSymι allOdd e₁) = 1 := by
  rw [pairing_ι_mul_ι symp_even (mem_allOdd_one e₀) (mem_allOdd_one e₁) (mem_allOdd_one e₀)
    (mem_allOdd_one e₁)]
  simp [symp, e₀, e₁, show (1 : ZMod 2).val = 1 from rfl]

/-- With the sign left out the value would be `-1`: the product of the two cross terms. -/
theorem cross_terms : symp e₀ e₀ * symp e₁ e₁ - symp e₀ e₁ * symp e₁ e₀ = 1 ∧
    symp e₀ e₀ * symp e₁ e₁ + symp e₀ e₁ * symp e₁ e₀ = -1 := by
  simp [symp, e₀, e₁]

/-- The pairing statement at this space, through the built pairing. -/
example : superPairingStatement (𝓛 := allOdd) symp := superPairingStatement_holds symp

/-- The contraction statement at this space. -/
example : contractionStatement allOdd symp := contractionStatement_holds allOdd symp

/-- Trivial case: on the zero form, the pairing of `1` with `1` is `1`. -/
example (h : IsEvenForm allOdd (0 : LinearMap.BilinForm ℚ (Fin 2 → ℚ))) :
    pairing 0 h 1 1 = 1 := by
  rw [pairing_one, map_one]

/-- The zero form is even. -/
example : IsEvenForm allOdd (0 : LinearMap.BilinForm ℚ (Fin 2 → ℚ)) :=
  fun _ _ _ _ _ _ _ => rfl

end KontsevichCarriersCheck

end

noncomputable section

namespace KontsevichCarriersCheck

open KontsevichCarriers KontsevichCarriers.SuperSymmetricAlgebra

attribute [local instance] allOddDecomposition

section General

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛] {B : LinearMap.BilinForm k L}

/-- The right pairing of two products of two homogeneous generators. -/
theorem pairingRight_ι_mul_ι (hB : IsEvenForm 𝓛 B) {p q r s : ZMod 2} {x y z w : L}
    (hx : x ∈ 𝓛 p) (hy : y ∈ 𝓛 q) (hz : z ∈ 𝓛 r) (hw : w ∈ 𝓛 s) :
    pairingRight B hB (superSymι 𝓛 x * superSymι 𝓛 y) (superSymι 𝓛 z * superSymι 𝓛 w) =
      B y z * B x w + (-1 : k) ^ (q.val * r.val) * (B y w * B x z) := by
  have cy := isContraction_contractionOp hB hy
  have hΨ : contractionHom hB (superSymι 𝓛 y) = contractionOp hB y := by
    rw [contractionHom, lift_ι]
  rw [pairingRight_apply, contractionHom_ι_mul, hΨ, Module.End.mul_apply, cy.2 r z hz,
    contractionOp_ι hB hy hw, map_add, map_smul, map_smul, contractionOp_ι hB hx hw,
    mul_smul_comm, mul_one, map_smul, contractionOp_ι hB hx hz]
  simp only [map_add, map_smul, map_one, smul_eq_mul, mul_one]

end General

/-- The right pairing of `e₀ e₁` with itself is `-1`, against `1` for the header's pairing. -/
theorem pairingRight_e₀e₁ :
    pairingRight symp symp_even (superSymι allOdd e₀ * superSymι allOdd e₁)
      (superSymι allOdd e₀ * superSymι allOdd e₁) = -1 := by
  rw [pairingRight_ι_mul_ι symp_even (mem_allOdd_one e₀) (mem_allOdd_one e₁)
    (mem_allOdd_one e₀) (mem_allOdd_one e₁)]
  simp [symp, e₀, e₁, show (1 : ZMod 2).val = 1 from rfl]

/-- The two pairings differ on the odd plane. -/
theorem pairing_ne_pairingRight : pairing symp symp_even ≠ pairingRight symp symp_even := by
  intro h
  have h1 := pairing_e₀e₁
  rw [h, pairingRight_e₀e₁] at h1
  norm_num at h1

end KontsevichCarriersCheck

end

