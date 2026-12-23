import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Canon.Other.Proofs.Lemmas.Skein.Tubular.CopiesOfCopies
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique

/-!
# Finitely many colours on one circle beside a link

The pair functional at a primitive `4r`-th root of unity kills the colour `r - 1`, so beside any
link a polynomial on a circle acts as a combination of the colours `0, …, r - 2`, the same in all
manifolds.

## Main results

* `Canon.ClosedOrientedManifold.apply_threadEach_update_mul_eq_zero`
* `Canon.ClosedOrientedManifold.exists_colour_expansion`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

/-- A polynomial of degree below `N` is a combination of the first `N` colours. -/
theorem exists_eq_sum_chebyshevS (N : ℕ) {P : ℂ[X]} (hP : ∀ m, N ≤ m → P.coeff m = 0) :
    ∃ b : ℕ → ℂ, P = ∑ n ∈ Finset.range N, b n • Chebyshev.S ℂ (n : ℤ) := by
  induction N generalizing P with
  | zero => exact ⟨0, by ext m; simpa using hP m m.zero_le⟩
  | succ N ih =>
    obtain ⟨hm, hd⟩ := chebyshevS_monic_and_natDegree ℂ N
    obtain ⟨b, hb⟩ := ih (P := P - P.coeff N • Chebyshev.S ℂ (N : ℤ)) fun m hm' => by
      rcases hm'.eq_or_lt with rfl | hlt
      · have : (Chebyshev.S ℂ (N : ℤ)).coeff N = 1 := by simpa [hd] using hm.coeff_natDegree
        simp [this]
      · simp [hP m hlt, coeff_eq_zero_of_natDegree_lt (p := Chebyshev.S ℂ (N : ℤ))
            (hd.trans_lt hlt)]
    refine ⟨update b N (P.coeff N), ?_⟩
    rw [Finset.sum_range_succ, update_self, Finset.sum_congr rfl fun n hn => by
      rw [update_of_ne (Finset.mem_range.1 hn).ne], ← hb, sub_add_cancel]

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- Threading as a linear map of the polynomial on one component. -/
def threadAt (K : FramedLink I M) (P : Fin K.numComponents → R[X]) (c : Fin K.numComponents) :
    R[X] →ₗ[R] SkeinModule o R A where
  toFun p := threadEach o A K (update P c p)
  map_add' := threadEach_update_add K P c
  map_smul' w p := by
    classical
    let s : Fin K.numComponents → Finset ℕ := fun d => (P d).support ∪ p.support
    have hs : ∀ q : R[X], q.support ⊆ p.support → ∀ d, (update P c q d).support ⊆ s d :=
      fun q hq d => by
        rcases eq_or_ne d c with rfl | hd
        · rw [update_self]
          exact hq.trans Finset.subset_union_right
        · rw [update_of_ne hd]
          exact Finset.subset_union_left
    rw [threadEach_eq_sum_of_subset K _ (hs _ (support_smul w p)),
      threadEach_eq_sum_of_subset K _ (hs p subset_rfl), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.id_apply, smul_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), update_self, update_self, coeff_smul,
      smul_eq_mul, mul_assoc]
    refine congrArg (· • _) (congrArg _ (congrArg _ (Finset.prod_congr rfl fun d hd => ?_)))
    rw [update_of_ne (Finset.ne_of_mem_erase hd), update_of_ne (Finset.ne_of_mem_erase hd)]

end SkeinModule

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {p r : ℕ} {a : ℂˣ}

/-- A functional of pair values vanishes on threaded links with the colour `r - 1` on a component,
times any polynomial. -/
theorem apply_threadEach_update_mul_eq_zero (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hr : orderOf (a ^ 4) = r) {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v,
      M.IsPairValue p a K v → v = Φ (SkeinModule.mk M.orientation ℂ a K))
    (L : FramedLink (𝓡 3) M.carrier) (c : Fin L.numComponents) (Q : ℂ[X]) :
    Φ (SkeinModule.threadEach M.orientation a L
      (update (fun _ => X) c (Q * Chebyshev.S ℂ ((r : ℤ) - 1)))) = 0 := by
  classical
  obtain ⟨Φ', hΦ', hzero⟩ := M.exists_pairFunctional hp ha
  obtain rfl : Φ = Φ' := SkeinModule.hom_ext fun K => by
    obtain ⟨D, S, hD⟩ := M.exists_isLinkPresentedBy K
    exact (hΦ K _ ⟨⟨hp, ha⟩, D, S, hD, rfl⟩).symm.trans (hΦ' K _ ⟨⟨hp, ha⟩, D, S, hD, rfl⟩)
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' =>
    rw [add_mul, SkeinModule.threadEach_update_add, map_add, hQ, hQ', add_zero]
  | monomial n w =>
    -- the component and its `n` extra copies, the colour on one of them
    obtain ⟨L', hL'⟩ := L.exists_isParallelCopies (update (fun _ => 1) c (n + 1))
    obtain ⟨f, hf, hthread⟩ :=
      SkeinModule.exists_threadEach_eq_prod (o := M.orientation) (A := a) hL'
    obtain ⟨x₀, hx₀⟩ : ∃ x, f x = c := by
      have h := hf c
      rw [update_self] at h
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq h.symm)
      exact ⟨x, (Finset.mem_filter.1 hx).2⟩
    have hprod : (fun c' => ∏ x ∈ Finset.univ.filter (fun x => f x = c'),
        update (fun _ => (X : ℂ[X])) x₀ (Chebyshev.S ℂ ((r : ℤ) - 1)) x) =
        update (fun _ => X) c (X ^ n * Chebyshev.S ℂ ((r : ℤ) - 1)) := by
      funext c'
      rcases eq_or_ne c' c with rfl | hc
      · rw [update_self, Finset.prod_update_of_mem (by simp [hx₀]), Finset.prod_const,
          Finset.card_sdiff_of_subset (by simp [hx₀]), hf, update_self, mul_comm]
        simp
      · rw [update_of_ne hc, Finset.prod_congr rfl (g := fun _ => (X : ℂ[X])) fun x hx => ?_,
          Finset.prod_const, hf, update_of_ne hc, pow_one]
        refine update_of_ne ?_ _ _
        rintro rfl
        exact hc ((Finset.mem_filter.1 hx).2.symm.trans hx₀)
    have h0 := hzero L' (update (fun _ => (X : ℂ[X])) x₀ (Chebyshev.S ℂ ((r : ℤ) - 1))) x₀
      (by rw [update_self, hr])
    rw [hthread, hprod] at h0
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_mul_assoc,
      show SkeinModule.threadEach _ _ L (update _ c _) = _ from
        map_smul (SkeinModule.threadAt L (fun _ => X) c) w _, map_smul]
    show w • Φ (SkeinModule.threadEach _ _ L (update _ c _)) = 0
    rw [h0, smul_zero]

/-- A polynomial has coefficients in the colours up to `r - 2` that give its value on a component
beside any link, in every manifold. -/
theorem exists_colour_expansion (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hr : orderOf (a ^ 4) = r) (hr1 : 1 ≤ r) (P : ℂ[X]) :
    ∃ b : ℕ → ℂ, ∀ (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
      (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ),
      (∀ (K : FramedLink (𝓡 3) N.carrier) v,
        N.IsPairValue p a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K)) →
      ∀ (L : FramedLink (𝓡 3) N.carrier) (c : Fin L.numComponents),
        Φ (SkeinModule.threadEach N.orientation a L (update (fun _ => X) c P)) =
          ∑ n ∈ Finset.range (r - 1), b n *
            Φ (SkeinModule.threadEach N.orientation a L
              (update (fun _ => X) c (Chebyshev.S ℂ (n : ℤ)))) := by
  set T := Chebyshev.S ℂ ((r : ℤ) - 1) with hT
  obtain ⟨hm, hd⟩ := chebyshevS_monic_and_natDegree ℂ (r - 1)
  rw [show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega, ← hT] at hm hd
  obtain ⟨b, hb⟩ := exists_eq_sum_chebyshevS (r - 1) (P := P %ₘ T) fun m hm' => by
    rcases Nat.eq_zero_or_pos (r - 1) with h0 | hpos
    · rw [show T = 1 from hm.natDegree_eq_zero.1 (hd.trans h0), modByMonic_one, coeff_zero]
    · refine coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt P hm ?_).trans_le (hd ▸ hm'))
      exact fun h => by simp [h] at hd; omega
  refine ⟨b, fun N _ Φ hΦ L c => ?_⟩
  let F := Φ.comp (SkeinModule.threadAt (o := N.orientation) (A := a) L (fun _ => X) c)
  show F P = ∑ n ∈ Finset.range (r - 1), b n * F (Chebyshev.S ℂ (n : ℤ))
  rw [← modByMonic_add_div P T, map_add, mul_comm T,
    show F (P /ₘ T * T) = 0 from apply_threadEach_update_mul_eq_zero hp ha hr hΦ L c _, add_zero,
    hb, map_sum]
  simp only [map_smul, smul_eq_mul]

end ClosedOrientedManifold

end Canon

end
