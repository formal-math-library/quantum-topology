import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationUnique

/-!
# A presentation functional kills the vanishing colour

At a root of unity `a` with `a ^ 4` of order `r`, the functional of a surgery presentation vanishes
on every threaded link with the colour `r - 1` on one of its components.

## Main results

* `Canon.SpatialFramedLink.IsPresentationFunctional.apply_threadEach_eq_zero`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink.IsPresentationFunctional

variable {M : ClosedOrientedManifold 3} {p : ℕ} {a : ℂˣ} {G : SpatialFramedLink}
  {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
  {σ : Fin G.numComponents → ℝ × ℂ → M.carrier}
  {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}

/-- The functional of a presentation is zero on a threaded link with the colour `r - 1` on one of
its components, `r` the order of `a ^ 4`. -/
theorem apply_threadEach_eq_zero (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (ht : G.toLink.HasTubeFramings τ G.framingNumber)
    (g : G.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hΦ : G.IsPresentationFunctional ψ p Φ)
    {r : ℕ} (hr : orderOf (a ^ 4) = r) (L : FramedLink (𝓡 3) M.carrier)
    (R : Fin L.numComponents → ℂ[X]) (i : Fin L.numComponents)
    (hR : R i = Chebyshev.S ℂ ((r : ℤ) - 1)) :
    Φ (SkeinModule.threadEach M.orientation a L R) = 0 := by
  obtain ⟨D, -, g', -, hoff⟩ :=
    g.exists_general_position g.isSurgeryExchange.target_tubes L
  obtain ⟨Ψ, hΨ⟩ := g'.exists_presentationFunctional hp ha ht
  obtain ⟨K, ι, hd, hK⟩ := g'.exists_reading L hoff
  obtain rfl := hΦ.eq hp ha ht g ht g' hΨ
  have hd' : Disjoint K.image G.toFramedLink.image := G.image_toFramedLink.symm ▸ hd
  have hR' : R = (R ∘ ι.symm) ∘ ι := funext fun j => by simp
  rw [hR', hΨ.apply_threadEach_of_band_eq g' K hd' L ι hK (R ∘ ι.symm)]
  have h4 : a ^ (4 * r) = 1 := by
    rw [pow_mul, ← hr, pow_orderOf_eq_one]
  have hr1 : 1 ≤ r := by
    rw [← hr]
    exact orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, Units.ext (by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul, ha.pow_eq_one, one_pow])⟩)
  have ha4 : (a : ℂ) ^ 4 ≠ 1 := ha.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have hreg : (((a ^ (2 : ℤ) : ℂˣ) : ℂ) - ((a ^ (-2 : ℤ) : ℂˣ) : ℂ)) ≠ 0 := fun h => ha4 (by
    have h' : a ^ (2 : ℤ) = a ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
    have := congrArg (fun u : ℂˣ => u * a ^ (2 : ℤ)) h'
    rw [← zpow_add, ← zpow_add] at this
    rw [show (2 : ℤ) + 2 = ((4 : ℕ) : ℤ) by norm_num, show (-2 : ℤ) + 2 = 0 by norm_num,
      zpow_natCast, zpow_zero] at this
    simpa using congrArg Units.val this)
  refine mul_eq_zero_of_right _ (Skein.SpaceBracket.spaceBracket_threadEach_colour_eq_zero
    (fun x hx => (mul_eq_zero.1 hx).resolve_left hreg) hr1 h4
    (fun x hx => (mul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 (by omega))) _
    (Fin.castAdd _ (ι i)) _ ?_)
  rw [Fin.append_left, comp_apply, ι.symm_apply_apply, hR]

end Canon.SpatialFramedLink.IsPresentationFunctional

end
