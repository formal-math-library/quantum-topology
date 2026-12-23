import Canon.Topology.Knot.Kontsevich.FramedTangle

noncomputable section

open Set Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace FramedPairingAgreement

/-- The printed `dzⱼ/dt` against the velocity `v = z'(s)/h(s)` that `framedPairingWeight` writes
at each end of a chord: along a local inverse `s` of the height at a non-critical point `s₀` of a
curve differentiable there, `d/dt z(s(t)) = z'(s₀)/h(s₀)`, `z = x₀ + i x₁` the planar coordinate
and `h` the derivative of the height.
See more: cdm-vassiliev-book, §9.1.1, displayed formula, p. 260 (with §8.2's `dzⱼ`). -/
theorem hasDerivAt_planar_comp_localInverse {ι : Type*} (δ : ι → ℝ → ℝ³) (c : ι) (s₀ t₀ : ℝ)
    (s : ℝ → ℝ) (hh : deriv (fun s => δ c s 2) s₀ ≠ 0) (hd : DifferentiableAt ℝ (δ c) s₀)
    (hs : ContinuousAt s t₀) (hs₀ : s t₀ = s₀) (hinv : ∀ᶠ τ in 𝓝 t₀, δ c (s τ) 2 = τ) :
    HasDerivAt (fun τ => (⟨δ c (s τ) 0, δ c (s τ) 1⟩ : ℂ))
      (deriv (fun s => (⟨δ c s 0, δ c s 1⟩ : ℂ)) s₀ /
        ((deriv (fun s => δ c s 2) s₀ : ℝ) : ℂ)) t₀ := by
  have hcoord : ∀ i : Fin 3, DifferentiableAt ℝ (fun s => δ c s i) s₀ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp s₀ hd
  have hzfun : (fun s => (⟨δ c s 0, δ c s 1⟩ : ℂ)) =
      fun s => ((δ c s 0 : ℝ) : ℂ) + ((δ c s 1 : ℝ) : ℂ) * Complex.I := by
    funext s; exact Complex.mk_eq_add_mul_I _ _
  have hz : DifferentiableAt ℝ (fun s => (⟨δ c s 0, δ c s 1⟩ : ℂ)) s₀ := by
    rw [hzfun]
    exact ((hcoord 0).hasDerivAt.ofReal_comp.add
      ((hcoord 1).hasDerivAt.ofReal_comp.mul_const Complex.I)).differentiableAt
  have hheight : HasDerivAt (fun s => δ c s 2) (deriv (fun s => δ c s 2) s₀) (s t₀) := by
    rw [hs₀]
    exact (differentiableAt_of_deriv_ne_zero hh).hasDerivAt
  have hsd : HasDerivAt s (deriv (fun s => δ c s 2) s₀)⁻¹ t₀ :=
    HasDerivAt.of_local_left_inverse hs hheight hh hinv
  have hzd : HasDerivAt (fun s => (⟨δ c s 0, δ c s 1⟩ : ℂ))
      (deriv (fun s => (⟨δ c s 0, δ c s 1⟩ : ℂ)) s₀) (s t₀) := by
    rw [hs₀]; exact hz.hasDerivAt
  have hcomp := hzd.scomp t₀ hsd
  rw [Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul] at hcomp
  exact hcomp

/-- The weight of a framed pairing against the printed form of §9.1.1 (p. 260):
`(-1)^{↓} ⋀ⱼ (dzⱼ - dz'ⱼ)/(zⱼ - z'ⱼ)`, read as the coefficient of `dt₁ ∧ ⋯ ∧ dtₘ`. Here `↓` is the
number of the `2m` ends at which the curve goes down (`h < 0`, §8.2), `zⱼ(t) = z(s j (tⱼ))` on `γ`
and `z'ⱼ(t) = z(s' j (tⱼ))` on `γ'`, `s j`, `s' j` local inverses of the height at the ends of
the chord `j`, at which the height is not critical and the curve differentiable; the coefficient of
`dt₁ ∧ ⋯ ∧ dtₘ` in `ω₁ ∧ ⋯ ∧ ωₘ` is its value on the standard basis, `det (ωⱼ(eᵢ))`. The
definition compared is `framedPairingWeight`.
See more: cdm-vassiliev-book, §9.1.1, displayed formula, p. 260; `↓` as in §8.2. -/
theorem framedPairingWeight_eq_wedge_coeff {ι : Type*} (γ γ' : ι → ℝ → ℝ³) {m : ℕ}
    (P : Fin m → (ι × ℝ) × (ι × ℝ)) (t : Fin m → ℝ) (s s' : Fin m → ℝ → ℝ)
    (hh : ∀ j, deriv (fun u => γ (P j).1.1 u 2) (P j).1.2 ≠ 0)
    (hh' : ∀ j, deriv (fun u => γ' (P j).2.1 u 2) (P j).2.2 ≠ 0)
    (hd : ∀ j, DifferentiableAt ℝ (γ (P j).1.1) (P j).1.2)
    (hd' : ∀ j, DifferentiableAt ℝ (γ' (P j).2.1) (P j).2.2)
    (hs : ∀ j, ContinuousAt (s j) (t j)) (hs' : ∀ j, ContinuousAt (s' j) (t j))
    (hs₀ : ∀ j, s j (t j) = (P j).1.2) (hs₀' : ∀ j, s' j (t j) = (P j).2.2)
    (hinv : ∀ j, ∀ᶠ τ in 𝓝 (t j), γ (P j).1.1 (s j τ) 2 = τ)
    (hinv' : ∀ j, ∀ᶠ τ in 𝓝 (t j), γ' (P j).2.1 (s' j τ) 2 = τ) :
    framedPairingWeight γ γ' P =
      (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin m × Bool =>
        (if k.2 then deriv (fun u => γ' (P k.1).2.1 u 2) (P k.1).2.2
          else deriv (fun u => γ (P k.1).1.1 u 2) (P k.1).1.2) < 0).card *
      (Matrix.of fun j i : Fin m =>
        (((⟨γ (P j).1.1 (s j (t j)) 0, γ (P j).1.1 (s j (t j)) 1⟩ : ℂ) -
            ⟨γ' (P j).2.1 (s' j (t j)) 0, γ' (P j).2.1 (s' j (t j)) 1⟩)⁻¹ •
          (fderiv ℝ (fun τ : Fin m → ℝ =>
              (⟨γ (P j).1.1 (s j (τ j)) 0, γ (P j).1.1 (s j (τ j)) 1⟩ : ℂ)) t -
            fderiv ℝ (fun τ : Fin m → ℝ =>
              (⟨γ' (P j).2.1 (s' j (τ j)) 0, γ' (P j).2.1 (s' j (τ j)) 1⟩ : ℂ)) t))
          (Pi.single i 1)).det := by
  classical
  have fderiv_comp_apply_single : ∀ (g : ℝ → ℂ) (j i : Fin m) (t : Fin m → ℝ) (g' : ℂ),
      HasDerivAt g g' (t j) →
      fderiv ℝ (fun τ : Fin m → ℝ => g (τ j)) t (Pi.single i 1) = if i = j then g' else 0 := by
    intro g j i t g' hg
    have hf : HasFDerivAt (fun τ : Fin m → ℝ => g (τ j))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp
          (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ)) t :=
      (hasDerivAt_iff_hasFDerivAt.mp hg).comp t (hasFDerivAt_apply j t)
    rw [hf.fderiv]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hA := fun j => hasDerivAt_planar_comp_localInverse γ (P j).1.1 (P j).1.2 (t j) (s j)
    (hh j) (hd j) (hs j) (hs₀ j) (hinv j)
  have hA' := fun j => hasDerivAt_planar_comp_localInverse γ' (P j).2.1 (P j).2.2 (t j) (s' j)
    (hh' j) (hd' j) (hs' j) (hs₀' j) (hinv' j)
  have hM : (Matrix.of fun j i : Fin m =>
      (((⟨γ (P j).1.1 (s j (t j)) 0, γ (P j).1.1 (s j (t j)) 1⟩ : ℂ) -
            ⟨γ' (P j).2.1 (s' j (t j)) 0, γ' (P j).2.1 (s' j (t j)) 1⟩)⁻¹ •
          (fderiv ℝ (fun τ : Fin m → ℝ =>
              (⟨γ (P j).1.1 (s j (τ j)) 0, γ (P j).1.1 (s j (τ j)) 1⟩ : ℂ)) t -
            fderiv ℝ (fun τ : Fin m → ℝ =>
              (⟨γ' (P j).2.1 (s' j (τ j)) 0, γ' (P j).2.1 (s' j (τ j)) 1⟩ : ℂ)) t))
          (Pi.single i 1)) =
      Matrix.diagonal (fun j : Fin m =>
        ((⟨γ (P j).1.1 (P j).1.2 0, γ (P j).1.1 (P j).1.2 1⟩ : ℂ) -
            ⟨γ' (P j).2.1 (P j).2.2 0, γ' (P j).2.1 (P j).2.2 1⟩)⁻¹ *
          (deriv (fun u => (⟨γ (P j).1.1 u 0, γ (P j).1.1 u 1⟩ : ℂ)) (P j).1.2 /
              ((deriv (fun u => γ (P j).1.1 u 2) (P j).1.2 : ℝ) : ℂ) -
            deriv (fun u => (⟨γ' (P j).2.1 u 0, γ' (P j).2.1 u 1⟩ : ℂ)) (P j).2.2 /
              ((deriv (fun u => γ' (P j).2.1 u 2) (P j).2.2 : ℝ) : ℂ))) := by
    ext j i
    rw [Matrix.of_apply]
    have e1 := fderiv_comp_apply_single
      (fun τ => (⟨γ (P j).1.1 (s j τ) 0, γ (P j).1.1 (s j τ) 1⟩ : ℂ)) j i t _ (hA j)
    have e2 := fderiv_comp_apply_single
      (fun τ => (⟨γ' (P j).2.1 (s' j τ) 0, γ' (P j).2.1 (s' j τ) 1⟩ : ℂ)) j i t _ (hA' j)
    simp only at e1 e2
    rw [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, e1, e2, hs₀ j,
      hs₀' j, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [smul_eq_mul]
    · simp [hij, Ne.symm hij]
  have hsign : (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin m × Bool =>
        (if k.2 then deriv (fun u => γ' (P k.1).2.1 u 2) (P k.1).2.2
          else deriv (fun u => γ (P k.1).1.1 u 2) (P k.1).1.2) < 0).card =
      ∏ j : Fin m, ((if deriv (fun u => γ (P j).1.1 u 2) (P j).1.2 < 0 then -1 else 1) *
        (if deriv (fun u => γ' (P j).2.1 u 2) (P j).2.2 < 0 then -1 else 1) : ℂ) := by
    rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_bool]
    split_ifs <;> simp_all
  rw [hM, Matrix.det_diagonal, hsign, ← Finset.prod_mul_distrib]
  unfold framedPairingWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

/-- The chord diagram `D_P` of a framed pairing against the printed construction of §9.1.1
(p. 260): the definition compared is `IsFramedPairingDiagram` (with its feet
`framedPairingFoot`). The print projects the end on `K_ε` back to `K` and places the chord's
feet at the projected points, in their order along `K`. Here: the feet of `P` are `2m` distinct
half-edges (`framedPairingFoot P` is injective); for every `P` exactly one diagram `D` satisfies
`IsFramedPairingDiagram P D`; and two ends on one component whose projected points are in the
order `s < s'` of the parameter have feet ranked `r < r'`.
See more: cdm-vassiliev-book, §9.1.1, displayed formula and prose, p. 260. -/
theorem isFramedPairingDiagram_existsUnique {X : TangleSkeleton} {m : ℕ}
    (P : Fin m → (X.Component × ℝ) × (X.Component × ℝ)) :
    Function.Injective (framedPairingFoot P) ∧ (∃! D, IsFramedPairingDiagram P D) ∧
      ∀ k k' : Fin m × Bool,
        (if k.2 then (P k.1).2 else (P k.1).1).1 = (if k'.2 then (P k'.1).2 else (P k'.1).1).1 →
        (if k.2 then (P k.1).2 else (P k.1).1).2 < (if k'.2 then (P k'.1).2 else (P k'.1).1).2 →
        ∃ r r', framedPairingFoot P k = .foot (if k.2 then (P k.1).2 else (P k.1).1).1 r ∧
          framedPairingFoot P k' = .foot (if k.2 then (P k.1).2 else (P k.1).1).1 r' ∧
            r < r' := by
  classical
  set a : Fin m × Bool → X.Component × ℝ := fun k => if k.2 then (P k.1).2 else (P k.1).1
    with ha
  let n : Fin m × Bool → ℕ := fun i => 2 * i.1.val + i.2.toNat
  let lt : Fin m × Bool → Fin m × Bool → Prop := fun i k =>
    (a i).1 = (a k).1 ∧ ((a i).2 < (a k).2 ∨ (a i).2 = (a k).2 ∧ n i < n k)
  have hfoot : ∀ k, framedPairingFoot P k =
      .foot (a k).1 (Finset.univ.filter fun i => lt i k).card := by
    intro k
    unfold framedPairingFoot
    congr
  have htrans : ∀ i j k, lt i j → lt j k → lt i k := by
    rintro i j k ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨h1.trans h3, ?_⟩
    rcases h2 with h2 | ⟨h2, h2'⟩ <;> rcases h4 with h4 | ⟨h4, h4'⟩
    · exact Or.inl (h2.trans h4)
    · exact Or.inl (lt_of_lt_of_eq h2 h4)
    · exact Or.inl (lt_of_eq_of_lt h2 h4)
    · exact Or.inr ⟨h2.trans h4, h2'.trans h4'⟩
  have hirr : ∀ i, ¬ lt i i := by
    rintro i ⟨_, h | ⟨_, h⟩⟩ <;> exact lt_irrefl _ h
  have hcard : ∀ i k, lt i k → (Finset.univ.filter fun x => lt x i).card <
      (Finset.univ.filter fun x => lt x k).card := by
    intro i k hik
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩,
        fun h => hirr i (Finset.mem_filter.mp h).2⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans x i k (Finset.mem_filter.mp hx).2 hik⟩
  have hn_inj : ∀ i k, n i = n k → i = k := by
    rintro ⟨i1, b1⟩ ⟨k1, b2⟩ h
    have hv : i1.val = k1.val ∧ b1 = b2 := by
      cases b1 <;> cases b2 <;> simp [n] at h ⊢ <;> omega
    rw [Fin.ext hv.1, hv.2]
  have htri : ∀ i k, i ≠ k → (a i).1 = (a k).1 → lt i k ∨ lt k i := by
    intro i k hne hc
    rcases lt_trichotomy (a i).2 (a k).2 with h | h | h
    · exact Or.inl ⟨hc, Or.inl h⟩
    · rcases lt_trichotomy (n i) (n k) with h' | h' | h'
      · exact Or.inl ⟨hc, Or.inr ⟨h, h'⟩⟩
      · exact absurd (hn_inj _ _ h') hne
      · exact Or.inr ⟨hc.symm, Or.inr ⟨h.symm, h'⟩⟩
    · exact Or.inr ⟨hc.symm, Or.inl h⟩
  have hinj : Function.Injective (framedPairingFoot P) := by
    intro i k h
    by_contra hne
    rw [hfoot, hfoot] at h
    simp only [JacobiDiagram.HalfEdge.foot.injEq] at h
    rcases htri i k hne h.1 with hl | hl
    · exact absurd h.2 (hcard i k hl).ne
    · exact absurd h.2 (hcard k i hl).ne'
  set F := framedPairingFoot P with hF
  have hpair : ∀ D, IsFramedPairingDiagram P D → ∀ k, D.pair (F k) = F (k.1, !k.2) := by
    rintro D ⟨_, hP⟩ ⟨j, b⟩
    cases b
    · exact hP j
    · show D.pair (framedPairingFoot P (j, true)) = framedPairingFoot P (j, false)
      rw [← hP j, D.pair_pair]
  have hfix : ∀ D, IsFramedPairingDiagram P D → ∀ e, (¬ ∃ k, F k = e) → D.pair e = e := by
    rintro D ⟨hE, _⟩ e he
    refine (D.pair_eq_self e).mpr ?_
    rw [hE]
    simpa using he
  refine ⟨hinj, existsUnique_of_exists_of_unique ?_ ?_, ?_⟩
  · let pr : JacobiDiagram.HalfEdge X Empty → JacobiDiagram.HalfEdge X Empty := fun e =>
      if h : ∃ k, F k = e then F ((Classical.choose h).1, !(Classical.choose h).2) else e
    have hprF : ∀ k, pr (F k) = F (k.1, !k.2) := by
      intro k
      have h : ∃ k', F k' = F k := ⟨k, rfl⟩
      simp only [pr, dif_pos h]
      rw [hinj (Classical.choose_spec h)]
    have hswap : ∀ k, F (k.1, !k.2) ≠ F k := by
      intro k h
      have := congrArg Prod.snd (hinj h)
      simp at this
    refine ⟨JacobiDiagram.mk (Finset.univ.image F) pr ?_ ?_ ?_, rfl,
      fun j => hprF (j, false)⟩
    · intro e
      by_cases h : ∃ k, F k = e
      · obtain ⟨k, rfl⟩ := h
        rw [hprF, hprF]
        simp
      · simp only [pr, dif_neg h]
    · intro e
      by_cases h : ∃ k, F k = e
      · obtain ⟨k, rfl⟩ := h
        rw [hprF]
        simp only [hswap k, false_iff, not_not]
        exact Finset.mem_image_of_mem F (Finset.mem_univ k)
      · simp only [pr, dif_neg h, true_iff]
        simpa using h
    · intro v k k' h
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
      rw [hfoot] at hx
      cases hx
  · intro D₁ D₂ h₁ h₂
    ext e
    · rw [h₁.1, h₂.1]
    · by_cases h : ∃ k, F k = e
      · obtain ⟨k, rfl⟩ := h
        rw [hpair D₁ h₁, hpair D₂ h₂]
      · rw [hfix D₁ h₁ e h, hfix D₂ h₂ e h]
  · intro k k' hc h2
    refine ⟨_, _, hfoot k, ?_, hcard k k' ⟨hc, Or.inl h2⟩⟩
    rw [hfoot k', hc]

end FramedPairingAgreement
