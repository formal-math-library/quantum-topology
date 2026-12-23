import Canon.Lemmas.Links2.PuncturedPlane.Circles
import Canon.Published2.GeometricBasis

/-!
# Tests for geometric bases of the fundamental group of a punctured plane

The standard generators, numbered from the left to the right, are a geometric basis.  The elements
of two geometric bases are conjugate, and so are their products, and a geometric basis may be
conjugated as a whole.  With three punctures there is a basis that consists of one loop round each
puncture but is not geometric: its product is no loop round all punctures.
-/

namespace Published2.PuncturedPlane.GeometricBasisSanity

open Complex FundamentalGroup Metric Set

variable {V : Set ℂ} {n : ℕ} {c : Fin n ≃ V} {b : ↥Vᶜ}

/-- The standard generators are a geometric basis. -/
theorem isGeometricBasis_standardGenerator (hV : ∀ v ∈ V, v.im = 0) (hb : (b : ℂ).im < 0)
    (hc : StrictMono fun i => (c i : ℂ).re) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (h : ∀ i, closedBall (c i : ℂ) (ρ i) ∩ V = {(c i : ℂ)}) :
    IsGeometricBasis c fun i => standardGenerator hV hb (hρ i) (h i) := by
  have := Finite.of_equiv _ c
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_standardGenerator V.toFinite hV hb
  refine ⟨?_, fun i => ?_, ?_⟩
  · have e : FreeGroup.lift (fun i => standardGenerator hV hb (hρ i) (h i)) =
        ((FreeGroup.freeGroupCongr c).trans ψ.symm).toMonoidHom := by
      ext i
      simp [← hψ (c i) (ρ i) (hρ i) (h i)]
    rw [e]
    exact ((FreeGroup.freeGroupCongr c).trans ψ.symm).bijective
  · refine ⟨ρ i, ⟨fun z => ⟨c i + ρ i * z, notMem_of_dist_le (h i) ?_ ?_⟩, by fun_prop⟩, h i,
      fun _ => rfl, representsLoop_meridian _ _ (hρ i) (h i) fun _ => rfl⟩
    · simp [abs_of_pos (hρ i), Circle.norm_coe]
    · simp [(hρ i).ne']
  · obtain ⟨r, hr, hVr⟩ := V.toFinite.isBounded.subset_ball_lt 0 0
    refine ⟨r, ⟨fun z => ⟨r * z, fun hv => ?_⟩, by fun_prop⟩, hVr, fun _ => rfl,
      representsLoop_prod_standardGenerator hV hb hc hρ h hr hVr fun _ => rfl⟩
    simpa [abs_of_pos hr, Circle.norm_coe] using hVr hv

/-- The punctures `0, …, n - 1`. -/
noncomputable def natPunctures (n : ℕ) : Fin n ≃ range fun i : Fin n => ((i : ℕ) : ℂ) :=
  Equiv.ofInjective _ fun _ _ h => Fin.ext (Nat.cast_injective h)

/-- The plane without the points `0, …, n - 1` has a geometric basis at the base point `-i`. -/
theorem exists_isGeometricBasis (n : ℕ) : ∃ (h : -I ∉ range fun i : Fin n => ((i : ℕ) : ℂ))
    (g : Fin n → FundamentalGroup _ (⟨-I, h⟩ : ↥(range fun i : Fin n => ((i : ℕ) : ℂ))ᶜ)),
    IsGeometricBasis (natPunctures n) g := by
  refine ⟨?_, _, isGeometricBasis_standardGenerator (ρ := fun _ => 1 / 2) ?_ ?_ ?_ (fun _ => by norm_num)
    fun i => ?_⟩
  · rintro ⟨i, hi⟩
    simpa using congrArg im hi
  · rintro _ ⟨i, rfl⟩
    simp
  · simp
  · intro i j hij
    change ((i : ℕ) : ℂ).re < ((j : ℕ) : ℂ).re
    simpa using hij
  · refine (subset_antisymm ?_ (singleton_subset_iff.2 ⟨mem_closedBall_self (by norm_num),
      (natPunctures n i).2⟩))
    rintro _ ⟨h, j, rfl⟩
    change dist (((j : ℕ) : ℤ) : ℂ) (((i : ℕ) : ℤ) : ℂ) ≤ 1 / 2 at h
    rw [dist_eq, ← Int.cast_sub, norm_intCast] at h
    have h1 : |((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| < 1 := by exact_mod_cast h.trans_lt one_half_lt_one
    rw [Fin.ext (by exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1) : (j : ℕ) = i)]
    rfl

/-- A circle about a puncture in the plane without the punctures has a positive radius. -/
theorem radius_pos {v : ℂ} {r : ℝ} {γ : C(Circle, ↥Vᶜ)} (h : closedBall v r ∩ V = {v})
    (hγ : ∀ z, (γ z : ℂ) = v + r * z) : 0 < r := by
  have hv : v ∈ closedBall v r ∩ V := h.symm ▸ mem_singleton v
  refine (dist_nonneg.trans (mem_closedBall.1 hv.1)).lt_of_ne fun h0 => (γ 1).2 ?_
  rw [hγ, ← h0]
  simpa using hv.2

/-- Small circles about a puncture are freely homotopic, so elements of two geometric bases that
belong to one puncture are conjugate. -/
theorem isConj {g g' : Fin n → FundamentalGroup ↥Vᶜ b} (h : IsGeometricBasis c g)
    (h' : IsGeometricBasis c g') (i : Fin n) : IsConj (g i) (g' i) := by
  obtain ⟨r, γ, hVr, hγ, hg⟩ := h.representsLoop i
  obtain ⟨r', γ', hVr', hγ', hg'⟩ := h'.representsLoop i
  have hr := radius_pos hVr hγ
  have hr' := radius_pos hVr' hγ'
  refine hg.isConj (hg'.of_homotopic (homotopic_of_concentric (ofReal_ne_zero.2 hr'.ne')
    (ofReal_ne_zero.2 hr.ne') (fun v hv hd => ?_) (fun z => (hγ' z).trans (by ring))
    fun z => (hγ z).trans (by ring)))
  rw [norm_real, norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at hd
  have hvc : v = c i := by
    rcases le_total r' r with hle | hle
    · rw [uIcc_of_le hle] at hd
      exact mem_singleton_iff.1 (hVr ▸ ⟨mem_closedBall.2 hd.2, hv⟩)
    · rw [uIcc_of_ge hle] at hd
      exact mem_singleton_iff.1 (hVr' ▸ ⟨mem_closedBall.2 hd.2, hv⟩)
  rw [hvc, dist_self] at hd
  exact (lt_min hr' hr).not_ge hd.1

/-- The products of two geometric bases are conjugate. -/
theorem isConj_prod {g g' : Fin n → FundamentalGroup ↥Vᶜ b} (h : IsGeometricBasis c g)
    (h' : IsGeometricBasis c g') : IsConj (List.ofFn g).prod (List.ofFn g').prod := by
  obtain ⟨r, γ, hVr, hγ, hg⟩ := h.representsLoop_prod
  obtain ⟨r', γ', hVr', hγ', hg'⟩ := h'.representsLoop_prod
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
  · rw [Subsingleton.elim g g']
  have hr := dist_nonneg.trans_lt (mem_ball.1 (hVr (c i).2))
  have hr' := dist_nonneg.trans_lt (mem_ball.1 (hVr' (c i).2))
  refine hg.isConj (hg'.of_homotopic (homotopic_of_concentric (z₀ := 0) (ofReal_ne_zero.2 hr'.ne')
    (ofReal_ne_zero.2 hr.ne') (fun v hv hd => ?_) (fun z => (hγ' z).trans (by ring))
    fun z => (hγ z).trans (by ring)))
  rw [norm_real, norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at hd
  exact (lt_min (hVr' hv) (hVr hv)).not_ge hd.1

/-- A geometric basis may be conjugated as a whole. -/
theorem isGeometricBasis_conj {g : Fin n → FundamentalGroup ↥Vᶜ b} (h : IsGeometricBasis c g)
    (a : FundamentalGroup ↥Vᶜ b) : IsGeometricBasis c fun i => a * g i * a⁻¹ := by
  have e : (fun i => a * g i * a⁻¹) = MulAut.conj a ∘ g := rfl
  rw [e]
  refine ⟨?_, fun i => ?_, ?_⟩
  · have e' : FreeGroup.lift (MulAut.conj a ∘ g) =
        (MulAut.conj a).toMonoidHom.comp (FreeGroup.lift g) := by
      ext i
      simp
    rw [e']
    exact (MulAut.conj a).bijective.comp h.bijective_lift
  · obtain ⟨r, γ, hVr, hγ, hg⟩ := h.representsLoop i
    exact ⟨r, γ, hVr, hγ, hg.conj a⟩
  · obtain ⟨r, γ, hVr, hγ, hg⟩ := h.representsLoop_prod
    refine ⟨r, γ, hVr, hγ, ?_⟩
    rw [← List.map_ofFn, ← map_list_prod]
    exact hg.conj a

/-- With three punctures, a loop round each puncture and a free basis are not enough: if the second
of the standard generators is conjugated by the first one, the product is no loop round all
punctures. -/
theorem not_isGeometricBasis {c : Fin 3 ≃ V} {g : Fin 3 → FundamentalGroup ↥Vᶜ b}
    (h : IsGeometricBasis c g) : ¬IsGeometricBasis c ![g 0, g 0 * g 1 * (g 0)⁻¹, g 2] := by
  intro h'
  let φ : FundamentalGroup ↥Vᶜ b →* Equiv.Perm (Fin 3) :=
    (FreeGroup.lift ![.swap 0 1, .swap 1 2, (.swap 0 1 * .swap 1 2)⁻¹]).comp
      (MulEquiv.ofBijective _ h.bijective_lift).symm.toMonoidHom
  have hφ : ∀ i, φ (g i) = ![.swap 0 1, .swap 1 2, (.swap 0 1 * .swap 1 2)⁻¹] i := fun i => by
    have e : (MulEquiv.ofBijective _ h.bijective_lift).symm (g i) = FreeGroup.of i := by
      rw [MulEquiv.symm_apply_eq]
      simp
    simp [φ, e]
  have h0 : φ (g 0) = .swap 0 1 := hφ 0
  have h1 : φ (g 1) = .swap 1 2 := hφ 1
  have h2 : φ (g 2) = (.swap 0 1 * .swap 1 2)⁻¹ := hφ 2
  have key := φ.map_isConj (isConj_prod h h')
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_one, map_mul, map_inv, h0, h1,
    h2] at key
  rw [← mul_assoc, mul_inv_cancel, isConj_one_right] at key
  exact absurd key (by decide)

end Published2.PuncturedPlane.GeometricBasisSanity
