import Canon.QT.Witnesses.Topology.Knot.Kontsevich.IntegralCarriers.GlOneOne

noncomputable section

namespace KontsevichCarriersCheck

namespace GlOneOne

open KontsevichCarriers KontsevichCarriers.SuperSymmetricAlgebra

attribute [local instance] decomposition

/-- The even vector `h = E₁₁`. -/
def vh : Fin 4 → ℚ := ![1, 0, 0, 0]

/-- The even central vector `c = 1`. -/
def vc : Fin 4 → ℚ := ![0, 1, 0, 0]

/-- The odd vector `a = E₁₂`. -/
def va : Fin 4 → ℚ := ![0, 0, 1, 0]

/-- The odd vector `b = E₂₁`. -/
def vb : Fin 4 → ℚ := ![0, 0, 0, 1]

/-- `h` is even. -/
theorem vh_mem : vh ∈ gr 0 := (mem_gr_zero _).2 (by simp [vh])

/-- `c` is even. -/
theorem vc_mem : vc ∈ gr 0 := (mem_gr_zero _).2 (by simp [vc])

/-- `a` is odd. -/
theorem va_mem : va ∈ gr 1 := (mem_gr_one _).2 (by simp [va])

/-- `b` is odd. -/
theorem vb_mem : vb ∈ gr 1 := (mem_gr_one _).2 (by simp [vb])

/-- The coordinates of `h`. -/
theorem vh_coords : vh 0 = 1 ∧ vh 1 = 0 ∧ vh 2 = 0 ∧ vh 3 = 0 := by simp [vh]

/-- The coordinates of `c`. -/
theorem vc_coords : vc 0 = 0 ∧ vc 1 = 1 ∧ vc 2 = 0 ∧ vc 3 = 0 := by simp [vc]

/-- The coordinates of `a`. -/
theorem va_coords : va 0 = 0 ∧ va 1 = 0 ∧ va 2 = 1 ∧ va 3 = 0 := by simp [va]

/-- The coordinates of `b`. -/
theorem vb_coords : vb 0 = 0 ∧ vb 1 = 0 ∧ vb 2 = 0 ∧ vb 3 = 1 := by simp [vb]

/-- `[x, h] = -x₂ a + x₃ b`. -/
theorem bracket_vh (x : Fin 4 → ℚ) :
    bracketStructure.bracket x vh = (-(x 2)) • va + (x 3) • vb := by
  change bracket x vh = _
  ext j
  fin_cases j <;> simp [bracket_apply, vh, va, vb]

/-- `c` is central. -/
theorem bracket_vc (x : Fin 4 → ℚ) : bracketStructure.bracket x vc = 0 := by
  change bracket x vc = _
  ext j
  fin_cases j <;> simp [bracket_apply, vc]

/-- `[x, a] = x₃ c + x₀ a`. -/
theorem bracket_va (x : Fin 4 → ℚ) :
    bracketStructure.bracket x va = (x 3) • vc + (x 0) • va := by
  change bracket x va = _
  ext j
  fin_cases j <;> simp [bracket_apply, vc, va]

/-- `[x, b] = x₂ c - x₀ b`. -/
theorem bracket_vb (x : Fin 4 → ℚ) :
    bracketStructure.bracket x vb = (x 2) • vc - (x 0) • vb := by
  change bracket x vb = _
  ext j
  fin_cases j <;> simp [bracket_apply, vc, vb]

/-- The superadjoint action on a product of two generators. -/
theorem superAdjoint_ι_mul_ι {p q : ZMod 2} {x y : Fin 4 → ℚ} (hx : x ∈ gr p) (hy : y ∈ gr q)
    (z : Fin 4 → ℚ) : superAdjoint bracketStructure hx (superSymι gr y * superSymι gr z) =
      superSymι gr (bracketStructure.bracket x y) * superSymι gr z +
        (-1 : ℚ) ^ (p.val * q.val) •
          (superSymι gr y * superSymι gr (bracketStructure.bracket x z)) := by
  rw [(isSuperAdjoint_superAdjoint bracketStructure hx).2 q y hy, superAdjoint_ι]

/-- The invariant `t = 2hc - c² - 2ab`. -/
def t : SuperSymmetricAlgebra gr :=
  (2 : ℚ) • (superSymι gr vh * superSymι gr vc) - superSymι gr vc * superSymι gr vc -
    (2 : ℚ) • (superSymι gr va * superSymι gr vb)

/-- The odd `b` and the even `c` commute in `S(L)`. -/
theorem ι_vb_mul_ι_vc :
    superSymι gr vb * superSymι gr vc = superSymι gr vc * superSymι gr vb := by
  rw [ι_mul_ι gr vb_mem vc_mem]
  simp

/-- `t = 2hc - c² - 2ab` is invariant. -/
theorem t_mem : t ∈ superInvariants bracketStructure := by
  rw [mem_superInvariants_iff]
  intro p x hx
  rw [t, map_sub, map_sub, map_smul, map_smul, superAdjoint_ι_mul_ι hx vh_mem,
    superAdjoint_ι_mul_ι hx vc_mem, superAdjoint_ι_mul_ι hx va_mem, bracket_vh, bracket_vc,
    bracket_va, bracket_vb]
  simp only [map_add, map_sub, map_smul, map_zero, add_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, zero_mul, mul_zero, ZMod.val_zero, pow_zero, smul_zero, add_zero]
  rcases mem_gr_cases hx with ⟨rfl, hx2, hx3⟩ | ⟨rfl, hx0, hx1⟩
  · simp only [hx2, hx3, ZMod.val_zero, zero_mul, pow_zero, one_smul, neg_zero, zero_smul,
      add_zero, zero_add, smul_zero, sub_zero]
    module
  · simp only [hx0, val_one, one_mul, pow_one, zero_smul, add_zero, ι_vb_mul_ι_vc]
    module

/-- The coinvariant relation `D_a(hb)`. -/
def s : SuperSymmetricAlgebra gr :=
  superAdjoint bracketStructure va_mem (superSymι gr vh * superSymι gr vb)

/-- `D_a(hb)` lies in the coinvariant relations. -/
theorem s_mem : s ∈ superCoinvariantRel bracketStructure := by
  rw [superCoinvariantRel_eq]
  exact Submodule.subset_span (Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2 ⟨va,
    Set.mem_iUnion.2 ⟨va_mem, Set.mem_range_self _⟩⟩⟩)

/-- `D_a(hb) = -ab + hc`. -/
theorem s_eq :
    s = (-1 : ℚ) • (superSymι gr va * superSymι gr vb) + superSymι gr vh * superSymι gr vc := by
  rw [s, superAdjoint_ι_mul_ι va_mem vh_mem, bracket_vh, bracket_vb]
  have a0 : va 0 = 0 := by simp [va]
  have a2 : va 2 = 1 := by simp [va]
  have a3 : va 3 = 0 := by simp [va]
  rw [a0, a2, a3]
  simp only [zero_smul, one_smul, add_zero, sub_zero, ZMod.val_zero, mul_zero, pow_zero,
    map_smul, smul_mul_assoc]

/-- The header's pairing (generator on the left) gives `P(D_a(hb), t) = 4`. -/
theorem pairing_s_t : pairing str str_even s t = 4 := by
  have e1 := pairing_ι_mul_ι str_even va_mem vb_mem vh_mem vc_mem
  have e2 := pairing_ι_mul_ι str_even va_mem vb_mem vc_mem vc_mem
  have e3 := pairing_ι_mul_ι str_even va_mem vb_mem va_mem vb_mem
  have e4 := pairing_ι_mul_ι str_even vh_mem vc_mem vh_mem vc_mem
  have e5 := pairing_ι_mul_ι str_even vh_mem vc_mem vc_mem vc_mem
  have e6 := pairing_ι_mul_ι str_even vh_mem vc_mem va_mem vb_mem
  rw [s_eq, t]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, e4, e5, e6]
  obtain ⟨h0, h1, h2, h3⟩ := vh_coords
  obtain ⟨c0, c1, c2, c3⟩ := vc_coords
  obtain ⟨a0, a1, a2, a3⟩ := va_coords
  obtain ⟨b0, b1, b2, b3⟩ := vb_coords
  simp only [str_apply, h0, h1, h2, h3, c0, c1, c2, c3, a0, a1, a2, a3, b0, b1, b2, b3, val_one,
    ZMod.val_zero]
  norm_num

/-- The right pairing gives `Q(D_a(hb), t) = 0`, as it must: it descends. -/
theorem pairingRight_s_t : pairingRight str str_even s t = 0 := by
  have e1 := pairingRight_ι_mul_ι str_even va_mem vb_mem vh_mem vc_mem
  have e2 := pairingRight_ι_mul_ι str_even va_mem vb_mem vc_mem vc_mem
  have e3 := pairingRight_ι_mul_ι str_even va_mem vb_mem va_mem vb_mem
  have e4 := pairingRight_ι_mul_ι str_even vh_mem vc_mem vh_mem vc_mem
  have e5 := pairingRight_ι_mul_ι str_even vh_mem vc_mem vc_mem vc_mem
  have e6 := pairingRight_ι_mul_ι str_even vh_mem vc_mem va_mem vb_mem
  rw [s_eq, t]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, e4, e5, e6]
  obtain ⟨h0, h1, h2, h3⟩ := vh_coords
  obtain ⟨c0, c1, c2, c3⟩ := vc_coords
  obtain ⟨a0, a1, a2, a3⟩ := va_coords
  obtain ⟨b0, b1, b2, b3⟩ := vb_coords
  simp only [str_apply, h0, h1, h2, h3, c0, c1, c2, c3, a0, a1, a2, a3, b0, b1, b2, b3, val_one,
    ZMod.val_zero]
  norm_num

/-- The header's metric statement is false: on `gl(1|1)` with the supertrace form, the
header's pairing does not vanish on a coinvariant relation against an invariant. -/
theorem not_superPairingMetricStatement :
    ¬ superPairingMetricStatement bracketStructure str := by
  intro h
  have hP : pairing str str_even 1 1 = 1 ∧
      (∀ y u, pairing str str_even 1 (superSymι gr y * u) = 0) ∧
      ∀ (p : ZMod 2) (x : Fin 4 → ℚ), x ∈ gr p → ∀ D, IsContraction str p x D →
        ∀ u v, pairing str str_even (superSymι gr x * u) v = pairing str str_even u (D v) :=
    ⟨by rw [pairing_one, map_one], fun y u => by rw [pairing_one, counit_ι_mul],
      fun p x hx D hD u v => by
        rw [pairing_ι_mul, isContraction_unique (isContraction_contractionOp str_even hx) hD]⟩
  have h0 := h str_even str_supersymm str_invariant _ hP s s_mem t t_mem
  rw [pairing_s_t] at h0
  norm_num at h0

end GlOneOne

end KontsevichCarriersCheck

end

noncomputable section

namespace KontsevichCarriersCheck

open KontsevichCarriers KontsevichCarriers.SuperSymmetricAlgebra

/-- The grading of `ℚ` in which every vector is even. -/
def allEven : ZMod 2 → Submodule ℚ ℚ := fun i => if i = 0 then ⊤ else ⊥

/-- Every vector lies in the even part. -/
theorem mem_allEven_zero (v : ℚ) : v ∈ allEven 0 := by simp [allEven]

/-- The odd part is zero. -/
theorem allEven_one : allEven 1 = ⊥ := by
  simp [allEven, show (1 : ZMod 2) ≠ 0 from by decide]

/-- The decomposition of `ℚ` into its (whole) even and (zero) odd part, built directly. -/
@[reducible]
def allEvenDecomposition : DirectSum.Decomposition allEven where
  decompose' v := DirectSum.of (fun i => allEven i) 0 ⟨v, mem_allEven_zero v⟩
  left_inv v := by simp
  right_inv d := by
    have hd : d = DirectSum.of (fun i => allEven i) 0 (d 0) := by
      ext i : 1
      rcases GlOneOne.zmod_two_cases i with rfl | rfl
      · rw [DirectSum.of_eq_same]
      · have h1 : ((d 1 : ℚ)) ∈ (⊥ : Submodule ℚ ℚ) := allEven_one ▸ (d 1).2
        rw [Submodule.mem_bot] at h1
        rw [DirectSum.of_eq_of_ne _ _ _ (by decide : (1 : ZMod 2) ≠ 0)]
        exact Subtype.ext (by simpa using h1)
    conv_rhs => rw [hd]
    conv_lhs => rw [hd]
    simp

attribute [local instance] allEvenDecomposition GlOneOne.decomposition

/-- The zero form is even. -/
theorem zero_even : IsEvenForm allEven (0 : LinearMap.BilinForm ℚ ℚ) :=
  fun _ _ _ _ _ _ _ => rfl

/-- Trivial case: with no odd part, the two pairings of the zero form agree. -/
example : pairing 0 zero_even = pairingRight 0 zero_even :=
  pairing_eq_pairingRight allEven_one zero_even

/-- Trivial case: with no odd part, the metric statement holds at the zero bracket. -/
example : superPairingMetricStatement (zeroBracket allEven) (0 : LinearMap.BilinForm ℚ ℚ) :=
  superPairingMetricStatement_of_odd_eq_bot allEven_one _

/-- The refutation at the type of the statement it refutes. -/
example : ¬ superPairingMetricStatement GlOneOne.bracketStructure GlOneOne.str :=
  GlOneOne.not_superPairingMetricStatement

/-- The two pairings of `gl(1|1)` differ on the coinvariant relation and the invariant. -/
example : pairing GlOneOne.str GlOneOne.str_even GlOneOne.s GlOneOne.t ≠
    pairingRight GlOneOne.str GlOneOne.str_even GlOneOne.s GlOneOne.t := by
  rw [GlOneOne.pairing_s_t, GlOneOne.pairingRight_s_t]
  norm_num

end KontsevichCarriersCheck

end

