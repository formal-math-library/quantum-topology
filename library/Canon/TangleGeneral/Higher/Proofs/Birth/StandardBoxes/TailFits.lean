import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.CubicFold
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.TailNumbers
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.TailPlaced
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomGap

/-!
# The cubics of a tail fit its zoomed walls

Straight starts whose zoom goes in the last time to the values at the inflections by the cubes of
the radii leave a gap beyond one around the critical values of cubics.  The cubic at the end of the
straight move is beyond the intervals at the radius of the tail, so its zoom is at the zoomed
walls, and so is a cubic with a scale within the width.  So at both ends the moves of framings of
the tail fit these walls and have walls at all times over them.

## Main results

* `TangleGeneral.Higher.InTargets.exists_fitsZoomedWalls_cubics`: **both cubics fit in one gap.**
* `TangleGeneral.Higher.InTargets.walls_zoomedOut_cubics`: **walls at all times.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open CobordismLow.Sites (pairProfile pairProfile_zero_critical)
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace InTargets

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {κ : Type} [Fintype κ] {a₁ : κ}
  {R : ∀ {L}, (SimplexData.self X).Data L → (Fin (L.unop.len + 1) → ℝ) → κ →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {S : SimplexData X} (G : InTargets S d) (T₀ : StraightStarts (SimplexData.self X) d a₁ R)
  (g : NaturalFunction X) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
  {K : Fin (k + (n + 1)) → ℕ} {o : PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len}
  {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hT : IsStraightStart p ax o (T₀.intervals (S.toSimplex D)) ζ (T₀.frame (S.toSimplex D)))
  {t : ExtSimplex L.unop.len}
  (hzoom : (T₀.frame (S.toSimplex D)).endSlope t.1 < 0 ∧
    G.shift D t.1 (Fin.last (k + n)) = (T₀.frame (S.toSimplex D)).endValue t.1 ∧
    G.size D t.1 (Fin.last (k + n)) =
      inflectionRadius ((T₀.frame (S.toSimplex D)).endSlope t.1) ^ 3)
  {a e : ℝ} (ha : 0 < a) (he : 0 < e)
  (hnormal : ∀ Y, ((T₀.frame (S.toSimplex D)).model
      (G.shift D t.1 ax.castSucc + G.size D t.1 ax.castSucc * Y, t.1) -
        G.shift D t.1 (Fin.last (k + n))) / G.size D t.1 (Fin.last (k + n)) =
    pairProfile 0 (Y / a))
  (hwidth : 4 * e ≤ G.width.value (S.toSimplex D) t)
include hax hn hp hT hzoom ha he hnormal hwidth

/-- **The cubic of the straight end, zoomed, and a cubic within the width fit the zoomed walls out
in one gap**, over the radius of the tail. -/
theorem exists_fitsZoomedWalls_cubics :
    ∃ g₁ g₂,
      G.FitsZoomedWalls (T₀.onData S) (G.tailRadius T₀ g) ax D
          ((T₀.frame (S.toSimplex D)).startPoint ax) t g₁ g₂ (fun Y ↦ pairProfile 0 (Y / a)) ∧
        G.FitsZoomedWalls (T₀.onData S) (G.tailRadius T₀ g) ax D
          ((T₀.frame (S.toSimplex D)).startPoint ax) t g₁ g₂ fun Y ↦ pairProfile 0 (Y / e) := by
  have hF := T₀.isStraightFrame (S.toSimplex D)
  obtain ⟨hdown, hcentre, -, hsur, hav⟩ := hT.spec hF hax hn (T₀.reads (S.toSimplex D)) hp
  obtain ⟨t₁, t₂, hμ⟩ := hT.fold
  have hspan : ∀ s : ExtSimplex L.unop.len, (T₀.frame (S.toSimplex D)).centre s.1 ax ∈
      Ioo ((T₀.intervals (S.toSimplex D) (axisDir k n)).a 0 s)
        ((T₀.intervals (S.toSimplex D) (axisDir k n)).b (Fin.last _) s) := fun s ↦ by
    rw [hcentre]
    exact hT.centre_mem s
  obtain ⟨g₁, g₂, ⟨h₁, h₂⟩, hwin, hgap⟩ := hF.exists_zoomed_gap hμ hdown hspan hT.model_eq hav
    (hsur.continuous _) hzoom.1 (G.smooth_shift D) (G.smooth_size D) (G.pos D) hzoom.2.1 hzoom.2.2
  have hcrit : ∀ {r : ℝ}, 0 < r → ∀ Y, deriv (fun Y ↦ pairProfile 0 (Y / r)) Y = 0 →
      pairProfile 0 (Y / r) ∈ Ioo g₁ g₂ := by
    intro r hr Y hY
    simp only [div_eq_inv_mul] at hY
    rw [deriv_comp_mul_left, smul_eq_mul, mul_eq_zero, inv_eq_zero] at hY
    rw [div_eq_inv_mul]
    rcases pairProfile_zero_critical (hY.resolve_left hr.ne') with ⟨-, e'⟩ | ⟨-, e'⟩ <;>
      rw [e'] <;> constructor <;> linarith
  obtain ⟨-, hreach', hfold, -⟩ := G.tailRadius_spec T₀ g (S := S) (S.toSimplex D) t
  obtain ⟨hb₁, hb₂⟩ := G.cubic_beyond_zoomedWalls (T₀.onData S) (G.tailRadius T₀ g) ax D he
    one_pos hwidth (by linarith) hfold
  have hM := hreach'.trans
    (((T₀.onData S).radius_spec (G.radiusBound (G.tailRadius T₀ g)) D).2 t).2.le
  have hbeyond := fun Y : ℝ ↦ modelProfile_beyond (a := fun _ ↦ (0 : ℝ)) (b := fun _ ↦ (0 : ℝ))
    (lo := fun _ ↦ (T₀.intervals (S.toSimplex D) (Fin.last (k + n))).a 0 t)
    (hi := fun _ ↦ (T₀.intervals (S.toSimplex D) (Fin.last (k + n))).b (Fin.last _) t) (X := Y)
    (hdown t).1
  have hl := G.pos D t.1 (Fin.last (k + n))
  have hax₀ := (G.pos D t.1 ax.castSucc).ne'
  refine ⟨g₁, g₂, ⟨hwin, hgap, hcrit ha, ?_, ?_⟩, ⟨hwin, hgap, hcrit he, ?_, ?_⟩⟩
  · rw [← hnormal, mul_div_cancel₀ _ hax₀, add_sub_cancel, (zoomIntervals_eq _ _ _ _ _ _ _).1]
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hl.le
    rw [hT.model_eq]
    exact ((hbeyond _).1 (neg_le_neg hM)).1
  · rw [← hnormal, mul_div_cancel₀ _ hax₀, add_sub_cancel, (zoomIntervals_eq _ _ _ _ _ _ _).2]
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hl.le
    rw [hT.model_eq]
    exact ((hbeyond _).2 hM).1
  · simpa using hb₁
  · simpa using hb₂

variable {T' : Type} [TopologicalSpace T'] [CompactSpace T'] {sgn : ℝ}
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (u : L ⟶ L') (D : S.Data L),
    Q (S.comap u D) = (Q D).comap (simplexParameter u))
  (f : NaturalFunction X) {κ' : Type} [Fintype κ'] {b₀ : κ'}
  {R₀ : κ' → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {E : DualEnds k n i L.unop.len}
  (h : IsDualEnds R₀ b₀ E)
  (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ b₀ *ᵥ y) a = y r)

/-- **A move of framings between these cubics has walls at all times over the zoomed walls out**,
when the number of the other walls is far enough for it. -/
theorem walls_zoomedOut_cubics
    (hstart : ∀ Y, E.startProfile (Y, t.1) = pairProfile 0 (Y / a))
    (hend : ∀ Y, E.endProfile (Y, t.1) = pairProfile 0 (Y / e))
    (hfar : ∃ N₁, IsFar p (straightRestSign n i) (h.saddlePath hax hn hR₀)
        (G.window (T₀.onData S) (G.tailRadius T₀ g) ax D) t N₁ ∧
      zoomFarBound (zoomBound (G.shift D t.1) (G.size D t.1)) N₁ ≤
        ((T₀.onData S).number (G.radiusBound (G.tailRadius T₀ g)) hax hn hp
          (G.numberBound (T₀.onData S) (G.tailRadius T₀ g) ax Q hQ hQc hQn f)).value
            (S.toSimplex D) t)
    (τ : I) :
    let c := (T₀.frame (S.toSimplex D)).startPoint ax
    let J := G.zoomedOut (T₀.onData S) (G.tailRadius T₀ g) ax Q hQ hQc hQn f hn hp hax D c
    ∃ B, IsWalled p (fun r ↦ sideOf (c r) (T₀.intervals (S.toSimplex D) r)) B
        ((h.saddlePath hax hn hR₀).member (t, τ) (fun r j ↦ (J r).a j t) fun r j ↦ (J r).b j t) ∧
      IsWalledFold (fun r ↦ sideOf (c r) (T₀.intervals (S.toSimplex D) r))
        ((h.saddlePath hax hn hR₀).member (t, τ) (fun r j ↦ (J r).a j t)
          fun r j ↦ (J r).b j t) := by
  obtain ⟨g₁, g₂, ha', he'⟩ :=
    G.exists_fitsZoomedWalls_cubics T₀ g hax hn hp D hT hzoom ha he hnormal hwidth
  have hdesc : ∀ {μ : ℝ → ℝ} {r : ℝ}, 0 < r → (∀ Y, μ Y = pairProfile 0 (Y / r)) →
      ∃ Y, deriv μ Y < 0 := fun {μ r} hr e ↦ ⟨0, by
    rw [show μ = fun Y ↦ pairProfile 0 (r⁻¹ * Y) from funext fun Y ↦ by rw [e, div_eq_inv_mul],
      deriv_comp_mul_left, smul_eq_mul]
    refine mul_neg_of_pos_of_neg (inv_pos.2 hr) ?_
    rw [(CobordismLow.Sites.hasDerivAt_pairProfile 0 _).deriv]
    norm_num⟩
  exact G.walls_zoomedOut_dual (T₀.onData S) _ ax Q hQ hQc hQn f hn hp hax D _ h hR₀ hfar
    ⟨hdesc ha hstart, hdesc he hend⟩
    (by rwa [show (fun Y ↦ E.startProfile (Y, t.1)) = _ from funext hstart])
    (by rwa [show (fun Y ↦ E.endProfile (Y, t.1)) = _ from funext hend]) τ

end InTargets

end TangleGeneral.Higher

end
