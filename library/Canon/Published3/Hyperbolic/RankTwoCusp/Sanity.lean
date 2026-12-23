import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Published3.Hyperbolic.RankTwoCusp

/-!
# Tests for rank-2 cusps

* Which points of hyperbolic 3-space have the same image in the quotient `H³/G`; two cases are
  computed.
* The quotient is the product of the torus and the ray `(0, ∞)`.
* The rank-2 cusp is a closed subset of the quotient, the orbits of the points of height at least
  one, and a cusp neighbourhood of its complete hyperbolic structure in the sense of
  `Hyperbolic.CompleteStructure.IsCuspNeighbourhood`.
-/

namespace Published3.Hyperbolic.RankTwoCuspSanity

open _root_.Hyperbolic Topology

variable (b : Module.Basis (Fin 2) ℝ ℂ)

/-- In the basis `1, i` the orbit of the point `(1/4, 1)` is sent to the class of `1/4` in the torus
and the height `1`. -/
theorem rankTwoCuspHomeomorph_apply :
    rankTwoCuspHomeomorph Complex.basisOneI (Quotient.mk _
      ⟨UpperHalfSpace.mk (1 / 4) 1 one_pos, le_refl (1 : ℝ)⟩) =
        (QuotientAddGroup.mk (1 / 4), ⟨1, le_refl (1 : ℝ)⟩) :=
  rfl

/-! ### The quotient of hyperbolic 3-space -/

/-- Two points have the same image exactly when they have the same height and their plane
coordinates differ by an element of the lattice. -/
theorem proj_eq_proj_iff {p q : UpperHalfSpace} :
    (cuspStructure b).proj p = (cuspStructure b).proj q ↔
      q.t = p.t ∧ ∃ m n : ℤ, q.z = p.z + (m * b 0 + n * b 1) := by
  rw [CompleteStructure.proj_eq_iff_exists_mem]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hg
    exact ⟨rfl, m, n, rfl⟩
  · rintro ⟨ht, m, n, hz⟩
    exact ⟨_, mem_closure_pair_translation.2 ⟨m, n, rfl⟩, UpperHalfSpace.ext hz.symm ht.symm⟩

/-- In the basis `1, i` the points `(0, 1)` and `(2 + 3i, 1)` have the same image, the points
`(0, 1)` and `(i/2, 1)` have not. -/
theorem proj_values :
    (cuspStructure Complex.basisOneI).proj (UpperHalfSpace.mk 0 1 one_pos) =
        (cuspStructure Complex.basisOneI).proj
          (UpperHalfSpace.mk (2 + 3 * Complex.I) 1 one_pos) ∧
      (cuspStructure Complex.basisOneI).proj (UpperHalfSpace.mk 0 1 one_pos) ≠
        (cuspStructure Complex.basisOneI).proj (UpperHalfSpace.mk (Complex.I / 2) 1 one_pos) := by
  refine ⟨(proj_eq_proj_iff _).2 ⟨rfl, 2, 3, by simp⟩, fun h => ?_⟩
  obtain ⟨-, m, n, h⟩ := (proj_eq_proj_iff _).1 h
  have h1 := congrArg Complex.im h
  simp only [UpperHalfSpace.mk_z, Complex.coe_basisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1
  have h2 : (2 * n : ℝ) = 1 := by
    simp at h1
    linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- The quotient is the product of the torus and the ray `(0, ∞)`. -/
theorem exists_homeomorph_torus :
    ∃ e : MulAction.orbitRel.Quotient (parabolicGroup b) UpperHalfSpace ≃ₜ
      (ℂ ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup) × Set.Ioi (0 : ℝ),
      ∀ p, e ((cuspStructure b).proj p) = (QuotientAddGroup.mk p.z, ⟨p.t, p.t_pos⟩) := by
  let f (p : UpperHalfSpace) :
      (ℂ ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup) × Set.Ioi (0 : ℝ) :=
    (QuotientAddGroup.mk p.z, ⟨p.t, p.t_pos⟩)
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
  let c : UpperHalfSpace ≃ₜ ℂ × Set.Ioi (0 : ℝ) :=
    { toFun := fun p => (p.z, ⟨p.t, p.t_pos⟩)
      invFun := fun q => UpperHalfSpace.mk q.1 q.2 q.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := hz.prodMk (ht.subtype_mk _)
      continuous_invFun := Continuous.subtype_mk (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)) _ }
  have hf : IsOpenQuotientMap f :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap .id).comp c.isOpenQuotientMap
  have h (p q : UpperHalfSpace) : f p = f q ↔ MulAction.orbitRel (parabolicGroup b) _ p q := by
    refine Iff.trans ?_ ((proj_eq_proj_iff b (p := p) (q := q)).symm.trans Quotient.eq)
    refine Prod.ext_iff.trans (and_comm.trans (and_congr (Subtype.ext_iff.trans eq_comm) ?_))
    refine QuotientAddGroup.eq.trans ?_
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨k, hk⟩
      rw [Fin.sum_univ_two, zsmul_eq_mul, zsmul_eq_mul] at hk
      exact ⟨k 0, k 1, by linear_combination -hk⟩
    · rintro ⟨m, n, hmn⟩
      refine ⟨![m, n], ?_⟩
      rw [Fin.sum_univ_two, zsmul_eq_mul, zsmul_eq_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hmn
  exact ⟨(Equiv.ofBijective (Quotient.lift f fun p q => (h p q).2)
    ⟨fun p q => Quotient.inductionOn₂ p q fun p q e => Quotient.sound ((h p q).1 e),
    fun m => let ⟨p, hp⟩ := hf.surjective m; ⟨Quotient.mk _ p, hp⟩⟩).toHomeomorphOfContinuousOpen
      (hf.continuous.quotient_lift _)
      (.of_comp continuous_quotient_mk' Quotient.mk_surjective hf.isOpenMap), fun _ => rfl⟩

/-! ### The cusp in the quotient -/

/-- The rank-2 cusp is a closed subset of the quotient of hyperbolic 3-space: the images of the
points of height at least one. -/
theorem exists_isClosedEmbedding :
    ∃ ι : RankTwoCusp b → MulAction.orbitRel.Quotient (parabolicGroup b) UpperHalfSpace,
      IsClosedEmbedding ι ∧
      (∀ p : unitHoroball b, ι (Quotient.mk _ p) = (cuspStructure b).proj p.1) ∧
      Set.range ι = (cuspStructure b).proj '' {p | 1 ≤ p.t} := by
  have hπ : IsOpenQuotientMap (cuspStructure b).proj :=
    ⟨(cuspStructure b).proj_surj, (cuspStructure b).proj_continuous,
      (cuspStructure b).proj_isOpenMap⟩
  have hiff (p q : UpperHalfSpace) : (cuspStructure b).proj p = (cuspStructure b).proj q ↔
      ∃ g : parabolicGroup b, g • q = p := Quotient.eq
  let ι : RankTwoCusp b → MulAction.orbitRel.Quotient (parabolicGroup b) UpperHalfSpace :=
    Quotient.lift (fun p : unitHoroball b => (cuspStructure b).proj p.1) fun p q h => by
      obtain ⟨g, rfl⟩ := h
      exact (hiff _ _).2 ⟨g, rfl⟩
  have hc : Continuous ι := (hπ.continuous.comp continuous_subtype_val).quotient_lift _
  refine ⟨ι, .of_continuous_injective_isClosedMap hc ?_ ?_, fun p => rfl, ?_⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨g, hg⟩ := (hiff _ _).1 h
    exact Quotient.sound ⟨g, Subtype.ext hg⟩
  · intro C hC
    have hH : IsClosed {p : UpperHalfSpace | 1 ≤ p.t} :=
      isClosed_Ici.preimage (continuous_snd.comp continuous_subtype_val)
    rw [← hπ.isQuotientMap.isClosed_preimage]
    convert hH.isClosedMap_subtype_val _ (hC.preimage continuous_quotient_mk') using 1
    ext p
    constructor
    · rintro ⟨⟨q⟩, hq, h⟩
      obtain ⟨g, rfl⟩ := (hiff _ _).1 h.symm
      refine ⟨g • q, ?_, rfl⟩
      change (Quotient.mk _ (g • q) : RankTwoCusp b) ∈ C
      rwa [show (Quotient.mk _ (g • q) : RankTwoCusp b) = Quotient.mk _ q from
        Quotient.sound ⟨g, rfl⟩]
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
  · ext m
    constructor
    · rintro ⟨⟨q⟩, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Quotient.mk _ ⟨p, hp⟩, rfl⟩

/-- Link with `Hyperbolic.CompleteStructure.IsCuspNeighbourhood`: the images of the points of height
at least one are a cusp of the complete hyperbolic structure. -/
theorem isCuspNeighbourhood :
    (cuspStructure b).IsCuspNeighbourhood ((cuspStructure b).proj '' {p | 1 ≤ p.t}) := by
  have hH : closedHoroball 1 = {p : UpperHalfSpace | 1 ≤ p.t} := by
    simp [closedHoroball]
  have himg : ∀ γ ∈ parabolicGroup b, γ '' closedHoroball 1 = closedHoroball 1 := by
    intro γ hγ
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
    rw [hH]
    exact image_setOf_le_t_of_forall_t_eq _ (fun p => translation_apply_t _ p) 1
  refine ⟨1, ⟨fun γ hγ => .inl (himg γ hγ), translation (b 0), translation (b 1), b 0, b 1,
    fun p => by simp [UpperHalfSpace.shift]; rfl, fun p => by simp [UpperHalfSpace.shift]; rfl, ?_,
    fun γ => ⟨fun hγ => hγ.1, fun hγ => ⟨hγ, himg γ hγ⟩⟩⟩, by rw [hH]⟩
  convert b.linearIndependent using 1
  exact funext fun i => by fin_cases i <;> rfl

end Published3.Hyperbolic.RankTwoCuspSanity
