import Canon.Other.Proofs.Lemmas.Analysis.PositiveKernelLimit
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SingularSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightShift

/-!
# Positivity on singular vectors along a path

Let modules at parameters varying along an interval have bases of weight vectors in which the
divided powers of the `E i` and a form vary continuously. If the singular vectors of a weight span
spaces of constant dimension on which the form is, up to a phase, Hermitian, positive at the start
and nondegenerate before the end, it is nonnegative at the end.

## Main results

* `Canon.LusztigSpecialisation.repr_eq_zero_of_mem_weightSpace`
* `Canon.LusztigSpecialisation.conj_mul_nonneg_of_path`
-/

noncomputable section

open Module Set ComplexConjugate ComplexOrder Matrix

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I}

section Basis

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  {F : Type*} {b : Basis F k V} {wt : F → I → ℤ}

/-- In a basis of weight vectors the coordinates of a weight vector at the other weights vanish. -/
theorem repr_eq_zero_of_mem_weightSpace (hb : ∀ f, b f ∈ weightSpace D ζ V (wt f)) {μ : I → ℤ}
    {v : V} (hv : v ∈ weightSpace D ζ V μ) {f : F} (hf : wt f ≠ μ) : b.repr v f = 0 := by
  have hspan : Submodule.span k (b '' {g | wt g = μ}) ≤ weightSpace D ζ V μ :=
    Submodule.span_le.2 (by rintro _ ⟨g, rfl : wt g = μ, rfl⟩; exact hb g)
  have hrest : Submodule.span k (b '' {g | wt g ≠ μ}) ≤
      ⨆ (ν) (_ : ν ≠ μ), weightSpace D ζ V ν :=
    Submodule.span_le.2 (by
      rintro _ ⟨g, hg, rfl⟩
      exact le_iSup₂ (f := fun ν (_ : ν ≠ μ) => weightSpace D ζ V ν) (wt g) hg (hb g))
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (show v ∈
      Submodule.span k (b '' {g | wt g = μ}) ⊔ Submodule.span k (b '' {g | wt g ≠ μ}) by
    rw [← Submodule.span_union, ← Set.image_union,
      show {g | wt g = μ} ∪ {g | wt g ≠ μ} = Set.univ from Set.ext fun g => by simp [em],
      Set.image_univ, b.span_eq]
    trivial)
  have hy0 : y = 0 := Submodule.disjoint_def.1 (iSupIndep_weightSpace μ) y
    ((Submodule.add_mem_iff_right _ (hspan hx)).1 hv) (hrest hy)
  rw [hy0, add_zero]
  exact Finsupp.notMem_support_iff.1 fun h => hf (b.mem_span_image.1 hx h)

/-- A high divided power of `E i` kills the vectors of a given weight in a module with finitely
many weights. -/
theorem dividedE_smul_eq_zero_of_weight_le [Finite F] [Fintype I]
    (b : Basis F k V) (hb : ∀ f, b f ∈ weightSpace D ζ V (wt f)) (μ : I → ℤ) {N : ℕ}
    (hN : ∀ i f, wt f i ≤ μ i + N) (i : I) {r : ℕ} (hr : N < r) {v : V}
    (hv : v ∈ weightSpace D ζ V μ) : ofForm D ζ (lusztigForm.dividedE D i r) • v = 0 := by
  refine b.ext_elem fun f => ?_
  rw [map_zero, Finsupp.zero_apply]
  refine repr_eq_zero_of_mem_weightSpace hb (dividedE_smul_mem_weightSpace_add i hv r) fun e => ?_
  have h := hN i f
  have h' := congrFun e i
  rw [D.a_self] at h'
  omega

end Basis

variable [Fintype I] {F : Type*} [Fintype F] {wt : F → I → ℤ} {μ : I → ℤ} {ζ : ℝ → ℂˣ}
  {V : ℝ → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
  [∀ t, Module (LusztigSpecialisation D (ζ t)) (V t)]
  [∀ t, IsScalarTower ℂ (LusztigSpecialisation D (ζ t)) (V t)]

/-- **Positivity at the end of a path.** -/
theorem conj_mul_nonneg_of_path {a c : ℝ} (hac : a ≤ c) {p : ℝ → ℂ}
    (hp : ContinuousOn p (Icc a c)) (hp1 : ∀ t ∈ Icc a c, conj (p t) * p t = 1)
    (b : ∀ t, Basis F ℂ (V t)) (hb : ∀ t f, b t f ∈ weightSpace D (ζ t) (V t) (wt f))
    (B : ∀ t, V t →ₗ⋆[ℂ] V t →ₗ[ℂ] ℂ)
    (hE : ∀ i r f f', ContinuousOn
      (fun t => (b t).repr (ofForm D (ζ t) (lusztigForm.dividedE D i r) • b t f) f') (Icc a c))
    (hB : ∀ f f', ContinuousOn (fun t => B t (b t f) (b t f')) (Icc a c)) {d : ℕ}
    (hd : ∀ t ∈ Icc a c, finrank ℂ (singularSpace D (ζ t) (V t) μ) = d)
    (hherm : ∀ t ∈ Icc a c, ∀ v ∈ singularSpace D (ζ t) (V t) μ,
      ∀ w ∈ singularSpace D (ζ t) (V t) μ, B t w v = p t ^ 2 * conj (B t v w))
    (hnd : ∀ t ∈ Ico a c, ∀ v ∈ singularSpace D (ζ t) (V t) μ,
      (∀ w ∈ singularSpace D (ζ t) (V t) μ, B t w v = 0) → v = 0)
    (hpos : ∀ v ∈ singularSpace D (ζ a) (V a) μ, v ≠ 0 → 0 < (conj (p a) * B a v v).re)
    {v : V c} (hv : v ∈ singularSpace D (ζ c) (V c) μ) : 0 ≤ conj (p c) * B c v v := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i f, wt f i ≤ μ i + N :=
    ⟨∑ i, ∑ f, (wt f i - μ i).natAbs, fun i f => by
      have := (Finset.single_le_sum (f := fun f => (wt f i - μ i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)).trans
        (Finset.single_le_sum (f := fun i => ∑ f, (wt f i - μ i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))
      omega⟩
  let S := {f // wt f = μ}
  let Φ : ∀ t, (S → ℂ) →ₗ[ℂ] V t := fun t =>
    Fintype.linearCombination ℂ fun f : S => b t f.1
  let A : ℝ → Matrix ((I × Fin N) × F) S ℂ := fun t => Matrix.of fun q f =>
    (b t).repr (ofForm D (ζ t) (lusztigForm.dividedE D q.1.1 (q.1.2 + 1)) • b t f.1) q.2
  let G : ℝ → Matrix S S ℂ := fun t =>
    Matrix.of fun f g => conj (p t) * B t (b t f.1) (b t g.1)
  have hG : ∀ t x y, star x ⬝ᵥ G t *ᵥ y = conj (p t) * B t (Φ t x) (Φ t y) := by
    intro t x y
    simp only [Φ, G, Fintype.linearCombination_apply, map_sum, map_smulₛₗ, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, dotProduct, mulVec,
      Matrix.of_apply, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  have hA : ∀ t x q, (A t *ᵥ x) q =
      (b t).repr (ofForm D (ζ t) (lusztigForm.dividedE D q.1.1 (q.1.2 + 1)) • Φ t x) q.2 := by
    intro t x q
    simp only [A, Φ, Fintype.linearCombination_apply, Finset.smul_sum, smul_comm (ofForm D (ζ t) _),
      map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun f _ => mul_comm _ _
  have hinj : ∀ t, Function.Injective (Φ t) := fun t =>
    ((b t).linearIndependent.comp _ Subtype.val_injective).fintypeLinearCombination_injective
  have hΦw : ∀ t x, Φ t x ∈ weightSpace D (ζ t) (V t) μ := fun t x => by
    rw [Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ ?_
    simpa only [f.2] using hb t f.1
  have hker : ∀ t,
      (LinearMap.ker (A t).mulVecLin).map (Φ t) = singularSpace D (ζ t) (V t) μ := by
    intro t
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine Submodule.mem_inf.2 ⟨hΦw t x, ?_⟩
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Algebra.lsmul_coe]
      intro i r
      by_cases hr : r < N
      · refine (b t).ext_elem fun f => ?_
        rw [map_zero, Finsupp.zero_apply, ← hA t x ((i, ⟨r, hr⟩), f)]
        exact congrFun hx _
      · exact dividedE_smul_eq_zero_of_weight_le (b t) (hb t) _ hN i (by omega) (hΦw t x)
    · obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.1 hw
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Algebra.lsmul_coe] at hw2
      have e : Φ t (fun f => (b t).repr w f.1) = w := by
        rw [Fintype.linearCombination_apply]
        conv_rhs => rw [← (b t).sum_repr w]
        refine (Finset.sum_subtype (Finset.univ.filter fun f => wt f = μ)
          (by simp) fun f => (b t).repr w f • b t f).symm.trans (Finset.sum_filter_of_ne ?_)
        intro f _ hf
        by_contra hne
        exact hf (by rw [repr_eq_zero_of_mem_weightSpace (hb t) hw1 hne, zero_smul])
      refine ⟨fun f => (b t).repr w f.1, funext fun q => ?_, e⟩
      show (A t *ᵥ _) q = 0
      rw [hA, e, hw2, map_zero, Finsupp.zero_apply]
  have hsing : ∀ t x, A t *ᵥ x = 0 → Φ t x ∈ singularSpace D (ζ t) (V t) μ := fun t x hx =>
    hker t ▸ ⟨x, hx, rfl⟩
  have hAc : ContinuousOn A (Icc a c) :=
    continuousOn_pi.2 fun q => continuousOn_pi.2 fun f => hE _ _ _ _
  have hGc : ContinuousOn G (Icc a c) :=
    continuousOn_pi.2 fun f => continuousOn_pi.2 fun g =>
      (Complex.continuous_conj.comp_continuousOn hp).mul (hB _ _)
  have hherm' : ∀ t ∈ Icc a c, ∀ x y, A t *ᵥ x = 0 → A t *ᵥ y = 0 →
      star y ⬝ᵥ G t *ᵥ x = conj (star x ⬝ᵥ G t *ᵥ y) := by
    intro t ht x y hx hy
    rw [hG, hG, hherm t ht _ (hsing t x hx) _ (hsing t y hy), map_mul, Complex.conj_conj]
    linear_combination (p t * conj (B t (Φ t x) (Φ t y))) * hp1 t ht
  obtain ⟨x, hx, rfl⟩ := (hker c).symm ▸ hv
  have him := hherm' c ⟨hac, le_rfl⟩ x x hx hx
  rw [hG] at him
  refine Complex.nonneg_iff.2 ⟨?_, ((Complex.conj_eq_iff_im).1 him.symm).symm⟩
  rw [← hG]
  refine re_form_nonneg_of_finrank_ker_eq hac hAc hGc (d := d) (fun t ht => ?_) hherm'
    (fun t ht x hx h => ?_) (fun x hx hx0 => ?_) hx
  · rw [((LinearMap.ker (A t).mulVecLin).equivMapOfInjective (Φ t) (hinj t)).finrank_eq, hker,
      hd t ht]
  · refine hinj t ((map_zero (Φ t)).symm ▸ hnd t ht _ (hsing t x hx) fun w hw => ?_)
    obtain ⟨y, hy, rfl⟩ := (hker t).symm ▸ hw
    have h0 := h y hy
    rw [hG, mul_eq_zero] at h0
    exact h0.resolve_left fun h1 => by simpa [h1] using hp1 t (Ico_subset_Icc_self ht)
  · rw [hG]
    exact hpos _ (hsing a x hx) fun h0 => hx0 (hinj a (h0.trans (map_zero _).symm))

end Canon.LusztigSpecialisation

end
