import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomGap
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomStraight
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomFollow
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndInstance
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndWalls

/-!
# The walls out which serve the moves at the top axis

The straight moves of natural fields at the top axis have natural paths, so walls out can be chosen
with numbers above what these ask through a zoom.  After a zoom the profiles of the fields over
parameters of a meet are standard cubics scaled by the factors along the axis, so widths four times
these factors hold them.

## Main definitions

* `TangleGeneral.Higher.IsTopFields.saddlePath`: **the path of the straight move of the fields.**
* `TangleGeneral.Higher.CoordinateFactors.scaleWidth`: four times a factor, natural.
* `TangleGeneral.Higher.InTargets.topWalls`: **the walls out zoomed.**

## Main results

* `TangleGeneral.Higher.IsTopFields.saddlePath_comap`: it pulls back with the fields.
* `TangleGeneral.Higher.profile_meetEndFields`: the profile at the end of a zoom is the cubic.
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (pairProfile)
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ}

namespace IsTopFields

variable {κ : Type} [Fintype κ] {a₀ : κ}
  {R₀ : κ → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ} {F : TopFields k (n + 1) n l}
  (h : IsTopFields R₀ F)
  (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
    (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
  {ax : Fin (k + (n + 1))} (hax : (ax : ℕ) + 1 = k + (n + 1))

include h in
/-- The slopes are continuous over the simplex. -/
theorem continuous_readSlopes (a : Fin (n + 2)) (b : Fin (k + (n + 1))) :
    Continuous fun s : ExtSimplex l ↦ F.readSlopes R₀ s.1 a₀ a b :=
  (h.contDiff_readSlopes a₀ a b).continuous.comp continuous_subtype_val

/-- **The path of the straight move of the fields.** -/
def saddlePath : SaddlePath k (n + 1) (ExtSimplex l) I :=
  h.isStraightFrame_frame.saddlePath hax (Nat.succ_pos n) (h.readSlopes_lift hR₀)
    h.continuous_readSlopes

/-- It is a saddle at the last index. -/
theorem isSaddle_saddlePath :
    (h.saddlePath hR₀ hax).IsSaddle (Fin.last (n + 1)) (straightRestSign (n + 1) (n + 1)) :=
  h.isStraightFrame_frame.isSaddle_saddlePath hax (Nat.succ_pos n) (h.readSlopes_lift hR₀) rfl
    h.continuous_readSlopes

/-- **It pulls back with the fields.** -/
theorem saddlePath_comap {m : ℕ} {F' : TopFields k (n + 1) n m} (h' : IsTopFields R₀ F')
    (φ : C(ExtSimplex m, ExtSimplex l))
    (hF : ∀ s, (F'.frame R₀).fixed s.1 = (F.frame R₀).fixed (φ s).1 ∧
      F'.readSlopes R₀ s.1 a₀ = F.readSlopes R₀ (φ s).1 a₀) :
    h'.saddlePath hR₀ hax = (h.saddlePath hR₀ hax).comap φ :=
  h.isStraightFrame_frame.saddlePath_comap h'.isStraightFrame_frame hax _ (h.readSlopes_lift hR₀)
    (h'.readSlopes_lift hR₀) h.continuous_readSlopes h'.continuous_readSlopes φ (fun s ↦ (hF s).1)
    fun s ↦ (hF s).2

end IsTopFields

/-- Four times a factor, natural. -/
def CoordinateFactors.scaleWidth {X : SSet.{0}} {S : SimplexData X}
    (K : CoordinateFactors k n S) (r : Fin (k + (n + 1))) : NaturalFunction X :=
  NaturalFunction.ofData S
    (fun D ↦ ⟨fun s ↦ 4 * K.factor D s.1 r,
      continuous_const.mul
        ((continuous_apply r).comp ((K.smooth D).continuous.comp continuous_subtype_val))⟩)
    (fun h ↦ ContinuousMap.ext fun s ↦ congrArg (4 * · r) (K.congr h s))
    fun f D ↦ ContinuousMap.ext fun s ↦ congrArg (4 * · r) (K.natural f D s)

/-- Its value at data. -/
theorem CoordinateFactors.scaleWidth_value {X : SSet.{0}} {S : SimplexData X}
    (K : CoordinateFactors k n S) (r : Fin (k + (n + 1))) {L : SimplexCategoryᵒᵖ}
    (D : S.Data L) (s : ExtSimplex L.unop.len) :
    (K.scaleWidth r).value (S.toSimplex D) s = 4 * K.factor D s.1 r :=
  congrArg (4 * · r) (K.congr (S.toSimplex_choose (S.toSimplex D)) s)

/-- **The profile at the end of a zoom is the cubic** scaled by the factor along the axis. -/
theorem profile_meetEndFields {ι : Type*} [Fintype ι]
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hone : ∃ a, g a = 1)
    {L : SimplexCategoryᵒᵖ} (z : (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}).obj L)
    (F : StraightFrame k (n + 1) (n + 1) L.unop.len)
    (c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ)
    (P : (Fin (L.unop.len + 1) → ℝ) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (q : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (s : ExtSimplex L.unop.len) (Y : ℝ) :
    (meetEndFields hone z F (fun w ↦ horizontalFactor (c w)) P q).profile (Y, s.1) =
      pairProfile 0 (Y / c s.1 (Fin.last (k + n) : Fin (k + (n + 1))).castSucc) := by
  simp [meetEndFields, StraightFrame.zoomedFields, toSimplex_val, horizontalFactor]

namespace InTargets

variable {d : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}} {S : SimplexData X}
  (G : InTargets (n := n + 1) S d) {κ : Type} [Fintype κ] {a₀ : κ}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → κ →
    Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  (T : StraightStarts S d a₀ R) {R₀ : κ → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ}
  {F : ∀ {L}, S.Data L → TopFields k (n + 1) n L.unop.len}
  (hF : ∀ {L} (D : S.Data L), IsTopFields R₀ (F D))
  (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
    (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
  {ax : Fin (k + (n + 1))} (hax : (ax : ℕ) + 1 = k + (n + 1))
  (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, ((F D).frame R₀).fixed s.1 = ((F D').frame R₀).fixed s.1 ∧
      (F D).readSlopes R₀ s.1 a₀ = (F D').readSlopes R₀ s.1 a₀)
  (hnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    ((F (S.comap φ D)).frame R₀).fixed s.1 =
        ((F D).frame R₀).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
      (F (S.comap φ D)).readSlopes R₀ s.1 a₀ =
        (F D).readSlopes R₀ (ExtSimplex.map φ.unop.toOrderHom s).1 a₀)
  (g f : NaturalFunction X)

/-- **Zoomed walls out with numbers above what the straight moves of the fields ask.** -/
abbrev topWalls {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    ∀ r, IntSimplex (d.unop r).len L.unop.len :=
  G.zoomedOut T g ax (fun D ↦ (hF D).saddlePath hR₀ hax)
    (fun D ↦ (hF D).isSaddle_saddlePath hR₀ hax)
    (fun {_ _ D'} e ↦ (hF D').saddlePath_comap hR₀ hax (hF _) (ContinuousMap.id _) (hcongr e))
    (fun φ D ↦ (hF D).saddlePath_comap hR₀ hax (hF _) (simplexParameter φ) (hnat φ D))
    f (Nat.succ_pos n) rfl hax D
    (StraightFrame.startPoint (k := k) (n := n + 1) ax (T.frame D))

end InTargets

end TangleGeneral.Higher

end
