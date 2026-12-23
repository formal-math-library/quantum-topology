import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadedKauffman
import Canon.Other.Proofs.Lemmas.Skein.ClassicalShadow.OfThreading
import Canon.Other.Proofs.Lemmas.Skein.Threading.Separated
import Canon.Other.Proofs.Lemmas.Skein.SpaceMinusOne

/-!
# Components threaded with `T_N` in space

At a primitive root of unity of order `2 N`, `N` odd, a component of a link in space that is
threaded with `T_N` may be deleted at the cost of the factor `-2`, whatever is threaded on the
other components: other links pass through it, and alone it is the same multiple of the empty
link as at `A = -1`.

## Main results

* `Canon.Skein.threadEach_chebyshev_space`
* `Canon.Skein.threadEach_chebyshev_mul_space`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open SkeinModule (threadEach threadBeside isThreading_iff_eq_threadEach IsThreading)

/-- A primitive root of order `2 N` has fourth power of order `N` and `N`th power `-1`, for odd
`N`. -/
lemma pow_facts_of_isPrimitiveRoot {A : ℂˣ} {N : ℕ} (hN : Odd N)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * N)) :
    IsPrimitiveRoot ((A : ℂ) ^ 4) N ∧ (A : ℂ) ^ (4 * N) = 1 ∧ (A : ℂ) ^ (2 * N) = 1 ∧
      A ^ N ^ 2 = -1 := by
  have h0 : 0 < N := hN.pos
  have h4 := isPrimitiveRoot_pow_four_of_sq hN (hA.pow (by omega) rfl)
  have hN1 : (A : ℂ) ^ N = -1 :=
    (hA.pow (a := N) (b := 2) (by omega) (by ring)).eq_neg_one_of_two_right
  exact ⟨h4, by rw [pow_mul, h4.pow_eq_one], hA.pow_eq_one, units_pow_sq_eq_neg_one hN hN1⟩

variable {A : ℂˣ} {N : ℕ}

/-- At a primitive root of order `2 N` a knot threaded with `T_N` beside a link in space is `-2`
times the link. -/
theorem threadBeside_chebyshev_space (hN : Odd N) (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (L K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hd : Disjoint L.image K.image)
    (hK : K.numComponents = 1) :
    threadBeside (standardOrientation 3) A (Chebyshev.C ℂ (N : ℤ)) L K hd =
      (-2 : ℂ) • SkeinModule.mk (standardOrientation 3) ℂ A L := by
  obtain ⟨h4, h4N, h2N, hsq⟩ := pow_facts_of_isPrimitiveRoot hN hA
  obtain ⟨R₀, hR₀⟩ := K.isCompact_image.isBounded.subset_closedBall 0
  set r : ℝ := max R₀ 0 + 1 with hr_def
  have hsmall : ∀ x ∈ K.image, ∀ i, |x i| < r := fun x hx i => by
    have h := mem_closedBall_zero_iff.1 (hR₀ hx)
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i
      _ < r := by rw [hr_def]; linarith [le_max_left R₀ 0]
  have hr : 0 < r := by positivity
  -- the link moved far away
  obtain ⟨L', hiso, hfar⟩ := exists_isIsotopic_far L (4 * r)
  have hd' : Disjoint L'.image K.image := disjoint_left.2 fun x hx hxK => by
    linarith [hfar x hx, (abs_lt.1 (hsmall x hxK 0)).2]
  have hpass : SkeinModule.CanPassThrough (standardOrientation 3) A (Chebyshev.C ℂ (N : ℤ)) :=
    h2N ▸ canPassThrough_chebyshev (standardOrientation 3) h4N
  rw [hpass.threadBeside_eq_of_isIsotopic finrank_euclideanSpace_fin hiso K hK hd hd',
    SkeinModule.mk_eq_mk_of_isIsotopic hiso,
    threadBeside_eq_smul_of_far _ L' K hd' hr hfar hsmall]
  obtain ⟨Ch, hCh⟩ : ∃ Ch : SkeinModule (standardOrientation 3) ℂ (-1) →ₗ[ℂ]
      SkeinModule (standardOrientation 3) ℂ A, ∀ Y, IsThreading (standardOrientation 3) A
        (Chebyshev.C ℂ (N : ℤ)) Y (Ch (SkeinModule.mk _ ℂ (-1) Y)) :=
    hsq ▸ SkeinModule.exists_linearMap_isThreading (o := standardOrientation 3) hN.pos h4
      fun L LA LB x xA xB => SkeinModule.threaded_kauffmanTriple hN.pos h4 L LA LB x xA xB
  have hthread := fun Y => isThreading_iff_eq_threadEach.1 (hCh Y)
  set e₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := FramedLink.emptyLink _ _
  have : IsEmpty (Fin e₀.numComponents) := Fin.isEmpty'
  have hempty : Ch (SkeinModule.mk _ ℂ (-1) e₀) = SkeinModule.mk _ ℂ A e₀ :=
    (hCh e₀).unique (SkeinModule.isThreading_of_numComponents_eq_zero rfl)
  have hk : threadEach (standardOrientation 3) A K (fun _ => Chebyshev.C ℂ (N : ℤ)) =
      (-2 : ℂ) • SkeinModule.mk (standardOrientation 3) ℂ A e₀ := by
    rw [← hthread K, mk_eq_smul_empty_atMinusOne K, map_smul, hempty, hK, pow_one]
  rw [hk, map_smul, SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one]

/-- At a primitive root of order `2 N` a component of a link in space threaded with `T_N` may be
deleted at the cost of the factor `-2`. -/
theorem threadEach_chebyshev_space (hN : Odd N) (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (i : Fin L.numComponents)
    (P : Fin L.numComponents → ℂ[X]) :
    threadEach (standardOrientation 3) A L (update P i (Chebyshev.C ℂ (N : ℤ))) =
      (-2 : ℂ) • threadEach (standardOrientation 3) A L (update P i 1) := by
  obtain ⟨K, U, hU, n, κ, band, hb, hK, h⟩ :=
    exists_spectatorMap_eq_update (o := standardOrientation 3) (A := A) (R := ℂ) L i
  rw [← h P, ← h P, ← LinearMap.smul_apply]
  refine LinearMap.congr_fun (SkeinModule.hom_ext fun L' => ?_) _
  rw [LinearMap.smul_apply, spectatorMap_one, SkeinModule.map_mk, spectatorMap_mk]
  exact threadBeside_chebyshev_space hN hA _ K _ hK

/-- At a primitive root of order `2 N` the factor `T_N` in the colour of a component of a link in
space is the factor `-2`. -/
theorem threadEach_chebyshev_mul_space (hN : Odd N) (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (i : Fin L.numComponents)
    (P : Fin L.numComponents → ℂ[X]) (Q : ℂ[X]) :
    threadEach (standardOrientation 3) A L (update P i (Chebyshev.C ℂ (N : ℤ) * Q)) =
      (-2 : ℂ) • threadEach (standardOrientation 3) A L (update P i Q) := by
  classical
  obtain ⟨f, hf, hprod⟩ := SkeinModule.exists_threadEach_eq_prod (o := standardOrientation 3)
    (R := ℂ) (A := A) (L.isParallelCopies_parallel fun c => if c = i then 2 else 1)
  obtain ⟨a, b, hab, hfib⟩ := Finset.card_eq_two.1 ((hf i).trans (if_pos rfl))
  let Q' : Fin (L.parallel fun c => if c = i then 2 else 1).numComponents → ℂ[X] :=
    update (fun x => P (f x)) b Q
  have hfa : f a = i ∧ f b = i := by
    constructor
    · simpa using hfib.ge (Finset.mem_insert_self a {b})
    · simpa using hfib.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have key : ∀ C : ℂ[X], (fun c => ∏ x ∈ Finset.univ.filter (fun x => f x = c), update Q' a C x) =
      update P i (C * Q) := fun C => by
    funext c
    rcases eq_or_ne c i with rfl | hc
    · rw [update_self, hfib, Finset.prod_pair hab]
      simp [Q', hab.symm]
    · rw [update_of_ne hc]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ((hf c).trans (if_neg hc))
      have hfx : f x = c := by simpa using hx.ge (Finset.mem_singleton_self x)
      rw [hx, Finset.prod_singleton]
      have hxa : x ≠ a := fun h => hc (by rw [← hfx, h, hfa.1])
      have hxb : x ≠ b := fun h => hc (by rw [← hfx, h, hfa.2])
      simp [Q', hxa, hxb, hfx]
  rw [← key, ← hprod, threadEach_chebyshev_space hN hA, hprod, key, one_mul]

end Canon.Skein

end
