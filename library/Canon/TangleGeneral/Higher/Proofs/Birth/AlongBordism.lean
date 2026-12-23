import Canon.TangleGeneral.Higher.Proofs.Birth.AlongPatch

/-!
# The bordisms of members contracted along their axis

When the members have room and the contracted sheets have every value from a direction on at the
points over its intervals, the contracted members form a family of bordisms in the new boxes.  It
restricts along maps of vertices, and at scale `1` in the old boxes it is the family itself.

## Main definitions

* `TangleGeneral.Higher.AlongCuts p σ J ζ T`: the cuts of the contracted sheets.
* `TangleGeneral.Higher.alongBordism`: **the family of contracted members.**

## Main results

* `TangleGeneral.Higher.alongBordism_spatial`: naturality.
* `TangleGeneral.Higher.alongBordism_of_eq_one`: at scale `1` nothing changes.
-/

open Set HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {ζ T : (Fin (l + 1) → ℝ) → ℝ}
  {J : ∀ i, IntSimplex (K' i) l}

/-- **The cuts of the contracted sheets**: at a point over an interval of a direction the sheet of
each chart of a part of the family has every value from this direction on. -/
def AlongCuts (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (J : ∀ i, IntSimplex (K' i) l) (ζ T : (Fin (l + 1) → ℝ) → ℝ) : Prop :=
  ∀ M dom φ F sh, IsBirthChart (l := l) p M dom φ F sh → M ⊆ σ.M →
    ∀ x (s : ExtSimplex l) (i : Fin (k + (n + 1))) (j : Fin (K' i + 1)),
      (x, s.1) ∈ alongDom p dom ζ T →
      (alongPoint p φ F (ζ s.1) (T s.1) (x, s.1), s) ∈ boxFamily J →
      alongPoint p φ F (ζ s.1) (T s.1) (x, s.1) i ∈
        Icc ((J i).a j s) ((J i).b j s) →
      Function.Surjective fun v (r : {r // i ≤ r}) ↦ fderiv ℝ
        (fun q ↦ alongPoint p φ F (ζ q.2) (T q.2) q) (x, s.1) (v, 0) r.1

variable (hn : 1 ≤ n) (hroom : IsAlongRoom p σ J ζ) (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T)
  (hT' : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1) (hcut : AlongCuts p σ J ζ T)

/-- **The family of members contracted along their axis.** -/
def alongBordism : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l :=
  patchBordism (S := alongSet p σ.M ζ T J) J (fun _ hx ↦ alongSet_subset_box hx)
    (fun _ hQ hQc ↦ hroom.isCompact_alongSet hn hζ hT hT' hQ hQc)
    (fun z hz ↦ by
      obtain ⟨M, dom, φ, F, sh, h, hM, h₀⟩ := exists_chart_of_alongSet hn hz
      obtain ⟨a, y, s⟩ := z
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain ⟨W, coord, hW, hpatch⟩ := h.exists_isSheetPatch_along hn hM
        (fun s ↦ let ⟨D, ψ, G, sg, g, _⟩ := hroom.exists_chart s; ⟨D, ψ, G, sg, g⟩)
        hζ hT (alongSet_subset_box hz) h₀
      exact ⟨W, _, _, coord, hpatch, hW⟩)
    fun i j z hz ha hb ↦ by
      obtain ⟨M, dom, φ, F, sh, h, hM, h₀⟩ := exists_chart_of_alongSet hn hz
      obtain ⟨a, y, s⟩ := z
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain ⟨W, coord, hW, hpatch⟩ := h.exists_isSheetPatch_along hn hM
        (fun s ↦ let ⟨D, ψ, G, sg, g, _⟩ := hroom.exists_chart s; ⟨D, ψ, G, sg, g⟩)
        hζ hT (alongSet_subset_box hz) h₀
      obtain ⟨hx, hxy⟩ := hpatch.coord_spec hz hW
      refine ⟨W, _, _, coord, hpatch, hW, hcut M dom φ F sh h hM _ s i j hx ?_ ?_⟩ <;>
        rw [← hxy]
      exacts [alongSet_subset_box hz, ⟨ha, hb⟩]

/-- **It restricts along maps of vertices.** -/
theorem alongBordism_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (hcut' : AlongCuts p (σ.spatial f) (fun i ↦ (J i).spatial f) (ζ ∘ ExtSimplex.pushforward f)
      (T ∘ ExtSimplex.pushforward f)) :
    (alongBordism hn hroom hζ hT hT' hcut).spatial f =
      alongBordism hn (hroom.spatial f) (hζ.comp (ExtSimplex.pushforward f).contDiff)
        (hT.comp (ExtSimplex.pushforward f).contDiff) (fun s ↦ hT' (ExtSimplex.map f s))
        hcut' :=
  PBordSimplex.ext rfl rfl

/-- **At scale `1` in the old boxes nothing changes.** -/
theorem alongBordism_of_eq_one (hroom : IsAlongRoom p σ σ.I ζ) (hcut : AlongCuts p σ σ.I ζ T)
    (h₁ : ∀ s : ExtSimplex l, T s.1 = 1) : alongBordism hn hroom hζ hT hT' hcut = σ :=
  PBordSimplex.ext rfl ((hroom.alongSet_of_eq_one hn h₁).trans
    (inter_eq_left.2 fun _ hx ↦ σ.subset_box _ hx))

end TangleGeneral.Higher
