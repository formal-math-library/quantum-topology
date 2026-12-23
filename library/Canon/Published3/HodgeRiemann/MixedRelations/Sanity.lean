import Canon.Lemmas.Links3.HodgeRiemann.BlowUpRing
import Canon.Published3.HodgeRiemann.MixedRelations
import Mathlib.Analysis.Convex.Cone.Basic

/-!
# Tests of the mixed Hodge–Riemann relations

The examples are the algebras `BlowUpRing t` with the basis `1`, `h`, `e`, `p` and the products
`h² = p`, `h e = 0`, `e² = t p`.
-/

namespace Published3

open BlowUpRing

section PoincareDuality

variable {t : ℝ}

/-- Example. The algebra has Poincaré duality if the form on its part of degree one is
nondegenerate. -/
theorem isPoincareDualityAlgebra_formAlgebra (ht : t ≠ 0) :
    IsPoincareDualityAlgebra (part t) 2 (deg t) where
  nontrivial := inferInstance
  finiteDimensional := inferInstance
  adjoin_eq_top := adjoin_part_one
  deg_eq_zero _ hi _ hx := hx 3 hi.symm
  eq_zero _ hx := eq_zero_of_deg_mul ht hx

/-- Non-example. It has no Poincaré duality if the form is degenerate. -/
theorem not_isPoincareDualityAlgebra_formAlgebra :
    ¬ IsPoincareDualityAlgebra (part 0) 2 (deg 0) := fun h => by
  have h2 := h.eq_zero (mk ![0, 0, 1, 0]) fun y => by simp [deg_apply, coord_mul]
  simpa using congrFun (congrArg coord h2) 2

/-- Non-example. Nor is it standard graded if its generators have degree two. -/
theorem not_isPoincareDualityAlgebra_partOf_two :
    ¬ IsPoincareDualityAlgebra (partOf (-1) 2) 4 (deg (-1)) := fun h => by
  have h1 : (partOf (-1) 2 1 : Set (BlowUpRing (-1))) ⊆ (⊥ : Subalgebra ℝ (BlowUpRing (-1))) :=
    fun x hx => by
      rw [show x = 0 from ext_coord fun j => hx j (by fin_cases j <;> decide)]
      exact zero_mem _
  exact line_notMem_bot (Algebra.adjoin_le h1 (h.adjoin_eq_top ▸ Algebra.mem_top))

/-- Non-example. The dimension is two and not three. -/
theorem not_isPoincareDualityAlgebra_three :
    ¬ IsPoincareDualityAlgebra (part (-1)) 3 (deg (-1)) := fun h => by
  have h1 := h.deg_eq_zero 2 (by decide) (line * line) (SetLike.mul_mem_graded mem_line mem_line)
  simp [deg_mul, line] at h1

variable {A : Type*} [CommRing A] [Algebra ℝ A] {𝒜 : ℕ → Submodule ℝ A} [GradedAlgebra 𝒜] {d : ℕ}
  {deg : A →ₗ[ℝ] ℝ}

/-- Property. The parts of complementary degrees pair perfectly. -/
theorem IsPoincareDualityAlgebra.eq_zero_of_mem (h : IsPoincareDualityAlgebra 𝒜 d deg) {i j : ℕ}
    (hij : i + j = d) {x : A} (hx : x ∈ 𝒜 i) (h0 : ∀ y ∈ 𝒜 j, deg (x * y) = 0) : x = 0 := by
  refine h.eq_zero x fun y => ?_
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [mul_zero, map_zero]
  | @homogeneous k m =>
    by_cases hk : k = j
    · subst hk
      exact h0 m m.2
    · exact h.deg_eq_zero (i + k) (by omega) _ (SetLike.mul_mem_graded hx m.2)
  | add m m' hm hm' => rw [mul_add, map_add, hm, hm', add_zero]

/-- Property. There is nothing above the top degree. -/
theorem IsPoincareDualityAlgebra.eq_bot (h : IsPoincareDualityAlgebra 𝒜 d deg) {i : ℕ}
    (hi : d < i) :
    𝒜 i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => h.eq_zero x fun y => ?_
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [mul_zero, map_zero]
  | @homogeneous k m => exact h.deg_eq_zero (i + k) (by omega) _ (SetLike.mul_mem_graded hx m.2)
  | add m m' hm hm' => rw [mul_add, map_add, hm, hm', add_zero]

/-- Property. The part of degree zero consists of the multiples of the unit. -/
theorem IsPoincareDualityAlgebra.mem_zero (h : IsPoincareDualityAlgebra 𝒜 d deg) {x : A}
    (hx : x ∈ 𝒜 0) : ∃ r : ℝ, algebraMap ℝ A r = x := by
  have key : ∀ y ∈ Algebra.adjoin ℝ (𝒜 1 : Set A),
      ∃ r : ℝ, algebraMap ℝ A r = GradedRing.projZeroRingHom 𝒜 y := fun y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact ⟨0, by
        rw [map_zero, GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_ne 𝒜 hy
          one_ne_zero]⟩
    | algebraMap r => exact ⟨r, by
        rw [GradedRing.projZeroRingHom_apply,
          DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r)]⟩
    | add y z _ _ hy hz =>
      obtain ⟨r, hr⟩ := hy
      obtain ⟨s, hs⟩ := hz
      exact ⟨r + s, by rw [map_add, map_add, hr, hs]⟩
    | mul y z _ _ hy hz =>
      obtain ⟨r, hr⟩ := hy
      obtain ⟨s, hs⟩ := hz
      exact ⟨r * s, by rw [map_mul, map_mul, hr, hs]⟩
  obtain ⟨r, hr⟩ := key x (h.adjoin_eq_top ▸ Algebra.mem_top)
  exact ⟨r, hr.trans
    (by rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_same 𝒜 hx])⟩

/-- Property. The degree map is injective on the top degree. -/
theorem IsPoincareDualityAlgebra.eq_zero_of_deg (h : IsPoincareDualityAlgebra 𝒜 d deg) {x : A}
    (hx : x ∈ 𝒜 d) (h0 : deg x = 0) : x = 0 :=
  h.eq_zero_of_mem (add_zero d) hx fun y hy => by
    obtain ⟨r, rfl⟩ := h.mem_zero hy
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, h0, smul_zero]

end PoincareDuality

section Nef

/-- Property. For an open convex cone the nef classes are the classes in its closure. -/
theorem isNef_iff_mem_closure {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] (K : ConvexCone ℝ V) (hK : IsOpen (K : Set V))
    (hne : (K : Set V).Nonempty) (x : V) : IsNef (K : Set V) x ↔ x ∈ closure (K : Set V) := by
  refine ⟨fun h => ?_, fun h a ha t ht => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    have hlim : Filter.Tendsto (fun r : ℝ => r • a + x) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have hc : Continuous fun r : ℝ => r • a + x := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => ?_)
    have hr' : (0 : ℝ) < r := hr
    have h1 := K.smul_mem hr' (h a ha r⁻¹ (inv_nonneg.2 hr'.le))
    rwa [smul_add, smul_smul, mul_inv_cancel₀ hr'.ne', one_smul] at h1
  · rcases ht.eq_or_lt with rfl | ht
    · rwa [zero_smul, add_zero]
    · have hc : Continuous fun y : V => a + t • (x - y) := by fun_prop
      obtain ⟨y, hy, hyK⟩ := mem_closure_iff.1 h _ (hK.preimage hc) (by simpa using ha)
      have h1 : a + t • (x - y) + t • y ∈ K := K.add_mem hy (K.smul_mem ht hyK)
      rwa [smul_sub, add_assoc, sub_add_cancel] at h1

/-- Example. For the open quadrant of the plane a basis vector is nef. -/
theorem isNef_quadrant : IsNef {v : ℝ × ℝ | 0 < v.1 ∧ 0 < v.2} (1, 0) := fun a ha t ht => by
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at ha ⊢
  constructor <;> simp <;> linarith [ha.1, ha.2]

/-- Non-example. A vector outside the closed quadrant is not nef. -/
theorem not_isNef_quadrant : ¬ IsNef {v : ℝ × ℝ | 0 < v.1 ∧ 0 < v.2} (1, -1) := fun h => by
  have h1 := (h (1, 1) (by simp) 1 zero_le_one).2
  simp at h1

end Nef

section MixedRelations

/-- Example. The relations hold for the projective plane blown up in one point, with the cone of the
classes `a h + b e`, `|b| < a`. -/
theorem isMixedHodgeRiemann_blowUp :
    IsMixedHodgeRiemann (part (-1)) 2 (deg (-1)) (cone (-1)) 0 1 where
  mem := SetLike.GradedOne.one_mem
  injective q n hq L hL x hx h0 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : q = 0 ∧ n = 2 ∨ q = 1 ∧ n = 0 := by omega
    · have h1 := deg_mul_pos (hL 0) (hL 1)
      rw [eq_smul_one hx] at h0 ⊢
      rw [Fin.prod_univ_two, one_mul, mul_smul_comm, mul_one] at h0
      have h2 := congrArg (deg (-1)) h0
      rw [map_smul, map_zero, smul_eq_mul, mul_eq_zero, or_iff_left h1.ne'] at h2
      rw [h2, zero_smul, mul_zero]
    · simpa using h0
  surjective q n hq L hL y hy := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : q = 0 ∧ n = 2 ∨ q = 1 ∧ n = 0 := by omega
    · have h1 := deg_mul_pos (hL 0) (hL 1)
      refine ⟨(deg (-1) y / deg (-1) (L 0 * L 1)) • 1,
        Submodule.smul_mem _ _ SetLike.GradedOne.one_mem, ?_⟩
      rw [Fin.prod_univ_two, one_mul, one_mul, mul_smul_comm, mul_one]
      refine eq_of_deg (Submodule.smul_mem _ _ (SetLike.mul_mem_graded (hL 0).1 (hL 1).1)) hy ?_
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1.ne']
    · exact ⟨y, hy, by simp⟩
  pos q n hq L₀ hL₀ L hL x hx h0 hx0 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : q = 0 ∧ n = 2 ∨ q = 1 ∧ n = 0 := by omega
    · have h1 := deg_mul_pos (hL 0) (hL 1)
      rw [eq_smul_one hx] at hx0 ⊢
      have h2 : coord x 0 ≠ 0 := fun h => hx0 (by rw [h, zero_smul, mul_zero])
      rw [Fin.prod_univ_two, one_mul, mul_smul_comm, mul_one, mul_smul_comm, mul_one, map_smul,
        map_smul, pow_zero, one_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 h2) h1
    · have := deg_sq_neg hL₀ hx (by simpa using h0) (by simpa using hx0)
      simpa using this

/-- Non-example. They fail for a surface on whose classes the product is positive definite. -/
theorem not_isMixedHodgeRiemann_definite :
    ¬ IsMixedHodgeRiemann (part 1) 2 (deg 1) (cone 1) 0 1 := fun h => by
  have hL : (mk ![0, 1, 0, 0] : BlowUpRing 1) ∈ cone 1 :=
    ⟨fun j hj => by fin_cases j <;> simp_all [degree], by simp⟩
  have hx : (mk ![0, 0, 1, 0] : BlowUpRing 1) ∈ part 1 1 := fun j hj => by
    fin_cases j <;> simp_all [degree]
  have h1 := h.pos 1 0 rfl _ hL (fun i => i.elim0) (fun i => i.elim0) _ hx
    (ext_coord fun j => by fin_cases j <;> simp [coord_mul]) fun h0 => by
      simpa using congrFun (congrArg coord h0) 2
  rw [Fin.prod_univ_zero, one_mul, one_mul, deg_mul] at h1
  simp at h1
  linarith

/-- Example. On the blown up plane the relations hold for the class of a line. -/
theorem isMixedHodgeRiemann_line :
    IsMixedHodgeRiemann (part (-1)) 2 (deg (-1)) (cone (-1)) 1 line where
  mem := mem_line
  injective q n hq L hL x hx h0 := by
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ n = 1 := by omega
    have h1 := deg_line_mul_pos (hL 0)
    rw [eq_smul_one hx] at h0 ⊢
    rw [Fin.prod_univ_one, mul_smul_comm, mul_one] at h0
    have h2 := congrArg (deg (-1)) h0
    rw [map_smul, map_zero, smul_eq_mul, mul_eq_zero, or_iff_left h1.ne'] at h2
    rw [h2, zero_smul, mul_zero]
  surjective q n hq L hL y hy := by
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ n = 1 := by omega
    have h1 := deg_line_mul_pos (hL 0)
    refine ⟨(deg (-1) (line * y) / deg (-1) (line * L 0)) • 1,
      Submodule.smul_mem _ _ SetLike.GradedOne.one_mem, ?_⟩
    rw [Fin.prod_univ_one, mul_smul_comm, mul_one]
    refine eq_of_deg (Submodule.smul_mem _ _ (SetLike.mul_mem_graded mem_line (hL 0).1))
      (SetLike.mul_mem_graded mem_line hy) ?_
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1.ne']
  pos q n hq L₀ hL₀ L hL x hx h0 hx0 := by
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ n = 1 := by omega
    have h1 := deg_line_mul_pos (hL 0)
    rw [eq_smul_one hx] at hx0 ⊢
    have h2 : coord x 0 ≠ 0 := fun h => hx0 (by rw [h, zero_smul, mul_zero])
    rw [Fin.prod_univ_one, mul_smul_comm, mul_one, mul_smul_comm, mul_one, map_smul,
      map_smul, pow_zero, one_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 h2) h1

/-- Example. For the class zero the quotient is zero, so that there is nothing to satisfy. -/
theorem isMixedHodgeRiemann_zero (c : ℕ) :
    IsMixedHodgeRiemann (part (-1)) 2 (deg (-1)) (cone (-1)) c 0 where
  mem := zero_mem _
  injective q n hq L hL x hx h0 := zero_mul x
  surjective q n hq L hL y hy := ⟨0, zero_mem _, by rw [mul_zero, zero_mul]⟩
  pos q n hq L₀ hL₀ L hL x hx h0 hx0 := absurd (zero_mul x) hx0

variable {A : Type*} [CommRing A] [Algebra ℝ A] {𝒜 : ℕ → Submodule ℝ A} [GradedAlgebra 𝒜] {d c : ℕ}
  {deg : A →ₗ[ℝ] ℝ} {K : Set A} {C : A}

/-- Property. Products of ample classes with the class have positive degree. -/
theorem IsMixedHodgeRiemann.deg_pos (hA : IsPoincareDualityAlgebra 𝒜 d deg) (hK : K ⊆ 𝒜 1)
    (h : IsMixedHodgeRiemann 𝒜 d deg K c C) (hC : C ≠ 0) {n : ℕ} (hn : n + c = d) (L₀ : A)
    (hL₀ : L₀ ∈ K)
    (L : Fin n → A) (hL : ∀ i, L i ∈ K) : 0 < deg (C * ∏ i, L i) := by
  have hprod : ∏ i, L i ∈ 𝒜 n := by
    simpa using SetLike.prod_mem_graded 𝒜 (fun _ => 1) L (F := Finset.univ) fun i _ => hK (hL i)
  have h0 : C * L₀ * (∏ i, L i) = 0 := by
    have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded h.mem (hK hL₀)) hprod
    rwa [hA.eq_bot (by omega), Submodule.mem_bot] at hm
  simpa using h.pos 0 n (by omega) L₀ hL₀ L hL 1 SetLike.GradedOne.one_mem (by rw [h0, zero_mul])
    (by rwa [mul_one])

/-- Property. The Khovanskii–Teissier inequality. -/
theorem IsMixedHodgeRiemann.mul_le_sq (hA : IsPoincareDualityAlgebra 𝒜 d deg) (hK : K ⊆ 𝒜 1)
    (h : IsMixedHodgeRiemann 𝒜 d deg K c C) (hc : 2 + c = d) {a b : A} (ha : a ∈ K) (hb : b ∈ 𝒜 1) :
    deg (C * a * a) * deg (C * b * b) ≤ deg (C * a * b) ^ 2 := by
  by_cases hC : C = 0
  · simp [hC]
  have hpos : 0 < deg (C * a * a) := by
    simpa [pow_two, mul_assoc] using h.deg_pos hA hK hC hc a ha (fun _ : Fin 2 => a) fun _ => ha
  set α := deg (C * a * a)
  set β := deg (C * a * b)
  set γ := deg (C * b * b)
  have hx : α • b - β • a ∈ 𝒜 1 :=
    sub_mem (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ (hK ha))
  have h0 : C * a * (α • b - β • a) = 0 := by
    refine hA.eq_zero_of_deg ?_ ?_
    · rw [← hc, show 2 + c = c + 1 + 1 by omega]
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded h.mem (hK ha)) hx
    · rw [mul_sub, map_sub, mul_smul_comm, mul_smul_comm, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      ring
  have h1 : deg (C * (α • b - β • a) * (α • b - β • a)) = α * (α * γ - β ^ 2) := by
    have e : C * (α • b - β • a) * (α • b - β • a) =
        (α * α) • (C * b * b) - (2 * α * β) • (C * a * b) + (β * β) • (C * a * a) := by
      simp only [Algebra.smul_def, map_mul, map_ofNat]
      ring
    rw [e, map_add, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : deg (C * (α • b - β • a) * (α • b - β • a)) ≤ 0 := by
    by_cases hz : C * (α • b - β • a) = 0
    · rw [hz, zero_mul, map_zero]
    · have := h.pos 1 0 (by omega) a ha (fun i => i.elim0) (fun i => i.elim0) _ hx
          (by simpa using h0) hz
      simp at this
      exact this.le
  rw [h1] at h2
  nlinarith

end MixedRelations

end Published3
