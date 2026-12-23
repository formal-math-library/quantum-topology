import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossPatch
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossScale

/-!
# The families contracted across their axis

Where the members have room to contract across their axis and their points at the scales submerse
onto the coordinates from each direction on over its intervals, the contracted points form a family
of bordisms.  It restricts along maps of vertices.

## Main definitions

* `TangleGeneral.Higher.HasAcrossCuts p σ T J`: the velocities reach over the intervals.
* `TangleGeneral.Higher.acrossBordism`: the contracted family.

## Main results

* `TangleGeneral.Higher.acrossBordism_spatial`: naturality.
-/

open Set Function HigherBord
open CobordismGeneral.Generation
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

/-- **The cuts at the scales**: where a point at a scale of a chart of a part lies over an interval
of a direction, its velocities reach all coordinates from this direction on. -/
def HasAcrossCuts (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (T : (Fin (l + 1) → ℝ) → ℝ) (J : ∀ i, IntSimplex (K' i) l) : Prop :=
  ∀ (M : Set (Total 0 (k + (n + 1)) l)) (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
    (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ),
    M ⊆ σ.M → IsBirthChart p M dom φ F sh →
    ∀ (x : Fin (n + 1) → ℝ) (s : ExtSimplex l), (x, s.1) ∈ acrossDom p dom T →
      (acrossPath p φ F (T s.1) (x, s.1), s) ∈ boxFamily J →
      ∀ i j, (J i).a j s ≤ acrossPath p φ F (T s.1) (x, s.1) i →
        acrossPath p φ F (T s.1) (x, s.1) i ≤ (J i).b j s →
        Surjective fun v (r : {r : Fin (k + (n + 1)) // i ≤ r}) ↦
          fderiv ℝ (fun y ↦ acrossPath p φ F (T s.1) (y, s.1)) x v r.1

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ} (hroom : IsAcrossRoom p σ J) (hn : 1 ≤ n) (hT : ContDiff ℝ ∞ T)
  (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1) (hcut : HasAcrossCuts p σ T J)

/-- **The family of the contracted points.** -/
def acrossBordism : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l :=
  patchBordism J (fun _ hx ↦ acrossSet_subset_box hx)
    (fun _ hQ hQc ↦ hroom.isCompact_acrossSet_inter hn hT.continuous hT01 hQ hQc)
    (fun x hx ↦ by
      obtain ⟨W, _, _, _, _, _, coord, hxW, -, -, hW⟩ :=
        hroom.exists_isSheetPatch hn hT hT01 hx
      exact ⟨W, _, _, coord, hW, hxW⟩)
    fun i j x hx h₁ h₂ ↦ by
      obtain ⟨W, M, dom, φ, F, sh, coord, hxW, hM, h, hW⟩ :=
        hroom.exists_isSheetPatch hn hT hT01 hx
      refine ⟨W, _, _, coord, hW, hxW, ?_⟩
      obtain ⟨hτ, he⟩ := hW.coord_spec hx hxW
      have hM₁ := h.across hn hT (M' := {y : Total 0 (k + (n + 1)) l |
        ∃ u, (u, y.2.2.1) ∈ acrossDom p dom T ∧
          acrossPath p φ F (T y.2.2.1) (u, y.2.2.1) = y.2.1}) fun y s ↦ Iff.rfl
      have hd := hM₁.fderiv_slice hτ
      simp only [← hd]
      rw [he] at h₁ h₂
      exact hcut M dom φ F sh hM h (coord x.2) x.2.2 hτ
        (show _ ∈ boxFamily J by rw [← he]; exact acrossSet_subset_box hx) i j h₁ h₂

/-- **It restricts along maps of vertices.** -/
theorem acrossBordism_spatial (f : Fin (m + 1) → Fin (l + 1))
    (hT' : ContDiff ℝ ∞ (T ∘ ExtSimplex.pushforward f))
    (hT01' : ∀ s : ExtSimplex m, (T ∘ ExtSimplex.pushforward f) s.1 ∈ Icc (0 : ℝ) 1)
    (hcut' : HasAcrossCuts p (σ.spatial f) (T ∘ ExtSimplex.pushforward f)
      fun i ↦ (J i).spatial f) :
    (acrossBordism hroom hn hT hT01 hcut).spatial f =
      acrossBordism (hroom.spatial f) hn hT' hT01' hcut' :=
  PBordSimplex.ext rfl rfl

end TangleGeneral.Higher
