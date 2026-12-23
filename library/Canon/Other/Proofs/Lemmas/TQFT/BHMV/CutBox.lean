import Canon.Other.Proofs.Lemmas.Skein.Encircling.BoxPieces
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingScale
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.LevelLines
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutPair
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutPosition

/-!
# Boxes round the places where a link crosses a cut

A link of the standard handlebodies that crosses the cut through a hole transversally is moved,
without leaving the cuts that it misses, to one which near that cut consists of straight vertically
framed lines through a box across the cut at prescribed places.

## Main results

* `Canon.BHMVPlanar.exists_cutBox`
-/

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein (IsPositiveEmbedding)
open Skein.Encircling (HoldsInBox lineSet inBox)
open Skein.LineKink (Space framed hasDerivAt_of_coords)

variable {genera : List ℕ}

/-- Coordinates round a rectangle in the plane of a cut: the first axis is the first axis of space
moved to the cut, the second stands upright and the third lies in the plane of the cut. -/
def cutFrame (q : Hole genera) (mid h zm w : ℝ) (p : Space) : Space :=
  !₂[holeX q.1 q.2 + p 0, mid + h * p 2, zm + w * p 1]

/-- The inverse of the coordinates round a rectangle. -/
def cutCoord (q : Hole genera) (mid h zm w : ℝ) (x : Space) : Space :=
  !₂[x 0 - holeX q.1 q.2, (x 2 - zm) / w, (x 1 - mid) / h]

/-- The chart of a box across a cut. -/
def cutChart (q : Hole genera) (mid a zm b ε : ℝ) (p : Space) : Space :=
  !₂[holeX q.1 q.2 + ε * Skein.Torus.squash (p 1), mid - a * Skein.Torus.squash (p 0),
    zm + b * Skein.Torus.squash (p 2)]

section Frame

variable (q : Hole genera) (mid h zm w : ℝ)

lemma contDiff_cutFrame : ContDiff ℝ ∞ (cutFrame q mid h zm w) :=
  contDiff_piLp' 2 fun i => by fin_cases i <;> simp [cutFrame] <;> fun_prop

lemma contDiff_cutCoord : ContDiff ℝ ∞ (cutCoord q mid h zm w) :=
  contDiff_piLp' 2 fun i => by fin_cases i <;> simp [cutCoord] <;> fun_prop

variable {h w}

lemma cutFrame_cutCoord (hh : h ≠ 0) (hw : w ≠ 0) (x : Space) :
    cutFrame q mid h zm w (cutCoord q mid h zm w x) = x := by
  ext i; fin_cases i <;> simp [cutFrame, cutCoord] <;> field_simp <;> ring

lemma cutCoord_cutFrame (hh : h ≠ 0) (hw : w ≠ 0) (p : Space) :
    cutCoord q mid h zm w (cutFrame q mid h zm w p) = p := by
  ext i; fin_cases i <;> simp [cutFrame, cutCoord] <;> field_simp

lemma fderiv_cutFrame (p v : Space) :
    fderiv ℝ (cutFrame q mid h zm w) p v = !₂[v 0, h * v 2, w * v 1] := by
  refine (((contDiff_cutFrame q mid h zm w).differentiable (by simp)
    p).hasFDerivAt.hasLineDerivAt v).unique (hasDerivAt_of_coords fun i => ?_)
  fin_cases i
  · simpa [cutFrame] using ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).const_add
      (p 0) |>.const_add (holeX q.1 q.2)
  · simpa [cutFrame] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v 2)).const_add
      (p 2)).const_mul h |>.const_add mid
  · simpa [cutFrame] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).const_add
      (p 1)).const_mul w |>.const_add zm

lemma injective_fderiv_cutCoord (hh : h ≠ 0) (hw : w ≠ 0) (x : Space) :
    Injective (fderiv ℝ (cutCoord q mid h zm w) x) := by
  refine Injective.of_comp (f := fderiv ℝ (cutFrame q mid h zm w) (cutCoord q mid h zm w x)) ?_
  have e : cutFrame q mid h zm w ∘ cutCoord q mid h zm w = id :=
    funext (cutFrame_cutCoord q mid zm hh hw)
  rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp x
    ((contDiff_cutFrame q mid h zm w).differentiable (by simp) _)
    ((contDiff_cutCoord q mid h zm w).differentiable (by simp) _), e, fderiv_id]
  exact injective_id

lemma injective_fderiv_cutFrame (hh : h ≠ 0) (hw : w ≠ 0) (p : Space) :
    Injective (fderiv ℝ (cutFrame q mid h zm w) p) := fun v v' e => by
  rw [fderiv_cutFrame, fderiv_cutFrame] at e
  have e' : ∀ i : Fin 3, (!₂[v 0, h * v 2, w * v 1] : Space) i =
      (!₂[v' 0, h * v' 2, w * v' 1] : Space) i := fun i => by rw [e]
  ext i
  fin_cases i
  · simpa using e' 0
  · simpa [hw] using e' 2
  · simpa [hh] using e' 1

/-- A motion of space read in the coordinates round a rectangle moves space. -/
lemma isEmbeddingFamily_conj (hh : h ≠ 0) (hw : w ≠ 0) {g : ℝ → Space → Space}
    (hg : IsEmbeddingFamily g) : IsEmbeddingFamily fun s x =>
      cutFrame q mid h zm w (g s (cutCoord q mid h zm w x)) := by
  refine ⟨(contDiff_cutFrame q mid h zm w).comp (hg.smooth.comp (contDiff_fst.prodMk
    ((contDiff_cutCoord q mid h zm w).comp contDiff_snd))), fun s x y e => ?_, fun s x => ?_,
    funext fun x => ?_⟩
  · have := hg.injective s (LeftInverse.injective (cutCoord_cutFrame q mid zm hh hw) e)
    exact LeftInverse.injective (cutFrame_cutCoord q mid zm hh hw) this
  · rw [show (fun x => cutFrame q mid h zm w (g s (cutCoord q mid h zm w x))) =
        cutFrame q mid h zm w ∘ g s ∘ cutCoord q mid h zm w from rfl,
      fderiv_comp x ((contDiff_cutFrame q mid h zm w).differentiable (by simp) _)
        (((hg.contDiff_member s).comp (contDiff_cutCoord q mid h zm w)).differentiable (by simp) _),
      fderiv_comp x ((hg.contDiff_member s).differentiable (by simp) _)
        ((contDiff_cutCoord q mid h zm w).differentiable (by simp) _)]
    exact (injective_fderiv_cutFrame q mid zm hh hw _).comp
      ((hg.injective_fderiv s _).comp (injective_fderiv_cutCoord q mid zm hh hw x))
  · simp [hg.zero, cutFrame_cutCoord q mid zm hh hw]

lemma tangentMap_cutFrame (p v : Space) :
    tangentMap (𝓡 3) (𝓡 3) (cutFrame q mid h zm w) (⟨p, v⟩ : TangentBundle (𝓡 3) Space) =
      ⟨cutFrame q mid h zm w p, !₂[v 0, h * v 2, w * v 1]⟩ := by
  rw [tangentMap, mfderiv_eq_fderiv]
  exact congrArg (TotalSpace.mk _) (fderiv_cutFrame q mid zm p v)

end Frame

section Chart

variable (q : Hole genera) (mid a zm b ε : ℝ)

lemma contDiff_cutChart : ContDiff ℝ ∞ (cutChart q mid a zm b ε) := by
  have := Skein.Torus.contDiff_squash
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [cutChart] <;> fun_prop

lemma cutChart_of_mem {p : Space} (hp : p ∈ Skein.modelBox) :
    cutChart q mid a zm b ε p = !₂[holeX q.1 q.2 + ε * p 1, mid - a * p 0, zm + b * p 2] := by
  simp [cutChart, Skein.Torus.squash_eq_self (hp _).le]

lemma fderiv_cutChart (p v : Space) :
    fderiv ℝ (cutChart q mid a zm b ε) p v =
      !₂[ε * (deriv Skein.Torus.squash (p 1) * v 1), -(a * (deriv Skein.Torus.squash (p 0) * v 0)),
        b * (deriv Skein.Torus.squash (p 2) * v 2)] := by
  have hs : ∀ j, HasDerivAt (fun t : ℝ => Skein.Torus.squash (p j + t * v j))
      (deriv Skein.Torus.squash (p j) * v j) 0 := fun j =>
    ((Skein.Torus.contDiff_squash.differentiable (by simp) (p j)).hasDerivAt).comp_of_eq 0
      (((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (p j) |>.congr_deriv (one_mul _))
      (by simp)
  refine (((contDiff_cutChart q mid a zm b ε).differentiable (by simp)
    p).hasFDerivAt.hasLineDerivAt v).unique (hasDerivAt_of_coords fun i => ?_)
  fin_cases i
  · simpa [cutChart] using ((hs 1).const_mul ε).const_add (holeX q.1 q.2)
  · simpa [cutChart] using ((hs 0).const_mul a).const_sub mid
  · simpa [cutChart] using ((hs 2).const_mul b).const_add zm

variable {a b ε}

lemma isPositiveEmbedding_cutChart (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    IsPositiveEmbedding (standardOrientation 3) (cutChart q mid a zm b ε) := by
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (contDiff_cutChart q mid a zm b ε).contMDiff (fun p p' e => ?_) fun p => ?_
  · have e' : ∀ i, cutChart q mid a zm b ε p i = cutChart q mid a zm b ε p' i := fun i => by rw [e]
    ext i
    fin_cases i
    · exact Skein.Torus.squash_injective (by simpa [cutChart, ha.ne'] using e' 1)
    · exact Skein.Torus.squash_injective (by simpa [cutChart, hε.ne'] using e' 0)
    · exact Skein.Torus.squash_injective (by simpa [cutChart, hb.ne'] using e' 2)
  · rw [Skein.Closure.differential_eq_fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    erw [fderiv_cutChart, fderiv_cutChart, fderiv_cutChart]
    simp
    have := Skein.Torus.deriv_squash_pos (p 0)
    have := Skein.Torus.deriv_squash_pos (p 1)
    have := Skein.Torus.deriv_squash_pos (p 2)
    positivity

lemma framed_cutChart_vertical {p : Space} (hp : p ∈ Skein.modelBox) :
    framed (𝓡 3) (cutChart q mid a zm b ε) (p, Skein.vertical) =
      (⟨!₂[holeX q.1 q.2 + ε * p 1, mid - a * p 0, zm + b * p 2], !₂[0, 0, b]⟩ :
        TangentBundle (𝓡 3) Space) := by
  refine TotalSpace.ext (cutChart_of_mem q mid a zm b ε hp) (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) (cutChart q mid a zm b ε) p Skein.vertical = _
  rw [mfderiv_eq_fderiv]
  refine (fderiv_cutChart q mid a zm b ε p Skein.vertical).trans ?_
  ext i
  fin_cases i <;> simp [Skein.vertical, Skein.Torus.deriv_squash_eq_one (hp _)]

end Chart

/-- A box across the cut through a hole, with room round it in the handlebodies away from the cuts
of given other holes. -/
structure CutBox (q : Hole genera) (S : Finset (Hole genera)) where
  /-- The middle of the box along the second axis. -/
  mid : ℝ
  /-- The middle of the box along the third axis. -/
  zm : ℝ
  /-- The half width of the box along the second axis. -/
  a : ℝ
  /-- The half width of the box along the third axis. -/
  b : ℝ
  /-- The half width of the box along the first axis. -/
  ε : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  ε_pos : 0 < ε
  lo : 1 < mid - 4 * a
  band : zm - 4 * b - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ zm + 4 * b - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  room : ∀ x : Space, |x 0 - holeX q.1 q.2| ≤ 4 * ε → |x 1 - mid| ≤ 4 * a → |x 2 - zm| ≤ 4 * b →
    x ∈ standardHandlebodyUnion genera ∧ ∀ p ∈ S, x ∉ cutPlane p.1 p.2

namespace CutBox

variable {q : Hole genera} {S : Finset (Hole genera)} (B : CutBox q S)

/-- The chart of a box in space. -/
abbrev spaceChart : Space → Space := cutChart q B.mid B.a B.zm B.b B.ε

lemma spaceChart_mem (p : Space) : B.spaceChart p ∈ standardHandlebodyUnion genera := by
  have h : ∀ {c : ℝ} (t : ℝ), 0 < c → |c * Skein.Torus.squash t| ≤ 4 * c := fun t hc => by
    rw [abs_mul, abs_of_pos hc]
    nlinarith [Skein.Torus.squash_abs_lt t, abs_nonneg (Skein.Torus.squash t)]
  refine (B.room _ ?_ ?_ ?_).1
  · simpa [cutChart] using h (p 1) B.ε_pos
  · simpa [cutChart] using h (p 0) B.a_pos
  · simpa [cutChart] using h (p 2) B.b_pos

/-- The chart of a box in the handlebodies. -/
def chart (p : Space) : standardHandlebodyUnion genera := ⟨B.spaceChart p, B.spaceChart_mem p⟩

lemma contMDiff_chart : ContMDiff (𝓡 3) (𝓡 3) ∞ B.chart := fun p =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ p).1
    ((contDiff_cutChart q B.mid B.a B.zm B.b B.ε).contMDiff p)

lemma isPositiveEmbedding_chart :
    IsPositiveEmbedding (standardHandlebodyOrientation genera) B.chart :=
  IsPositiveEmbedding.of_comp (f := Subtype.val) (o' := standardOrientation 3)
    (isPositiveEmbedding_cutChart q B.mid B.zm B.a_pos B.b_pos B.ε_pos) B.contMDiff_chart
    contMDiff_subtype_val Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation genera)

lemma tangentMap_val_framed (v : Space × Space) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion genera → Space)
      (framed (𝓡 3) B.chart v) = framed (𝓡 3) B.spaceChart v :=
  (congrFun (tangentMap_comp
    (contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    (B.contMDiff_chart.mdifferentiable (by simp))) ⟨v.1, v.2⟩).symm

end CutBox

/-- Round the points where a link meets a cut there is a rectangle in its plane with room in the
handlebodies away from all other cuts. -/
lemma exists_cutRectangle (q : Hole genera) {P : Set Space} (hP : P.Finite)
    (hPq : P ⊆ cutPlane q.1 q.2) (hPU : P ⊆ standardHandlebodyUnion genera) :
    ∃ mid h zm w η : ℝ, 0 < h ∧ 0 < w ∧ 0 < η ∧ 1 < mid - h ∧
      zm - w - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ zm + w - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ P, |x 1 - mid| < h ∧ |x 2 - zm| < w) ∧
      ∀ x : Space, |x 0 - holeX q.1 q.2| ≤ η → |x 1 - mid| ≤ h → |x 2 - zm| ≤ w →
        x ∈ standardHandlebodyUnion genera ∧ ∀ p : Hole genera, p ≠ q → x ∉ cutPlane p.1 p.2 := by
  set c := holeX q.1 q.2
  set R : ℝ := 3 * (genera[q.1] : ℝ) + 2 with hRdef
  have hj : ((q.2 : ℕ) : ℝ) + 1 ≤ (genera[q.1] : ℝ) := mod_cast q.2.2
  have hc3 : 3 ≤ c := by
    have : (0 : ℝ) ≤ (q.2 : ℕ) := Nat.cast_nonneg _
    simp only [c, holeX]; linarith
  have hcR : c + 2 ≤ R := by simp only [c, R, holeX]; linarith
  set Y : ℝ := Real.sqrt (R ^ 2 - c ^ 2)
  have hY : 1 < Y := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hY2 : Y ^ 2 = R ^ 2 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hpt : ∀ x ∈ P, x 1 ∈ Ioo 1 Y ∧ x 2 - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    obtain ⟨h0, h1, h2⟩ := hPq hx
    obtain ⟨k', hR, -, hz⟩ := mem_standardHandlebodyUnion.1 (hPU hx)
    have hk : k' = q.1 := by
      have e1 : ((k' : ℕ) : ℝ) < (q.1 : ℕ) + 1 := by linarith [hz.1, h2.2]
      have e2 : ((q.1 : ℕ) : ℝ) < (k' : ℕ) + 1 := by linarith [hz.2, h2.1]
      exact Fin.ext (by norm_cast at e1 e2; omega)
    subst hk
    rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq] at hR
    have hsq := (Real.sqrt_lt' (by positivity)).1 hR
    simp [h0] at hsq
    refine ⟨⟨h1, (Real.lt_sqrt (by linarith)).2 ?_⟩, h2⟩
    simp only [R, c, Fin.getElem_fin] at hsq ⊢
    nlinarith
  obtain ⟨σ, ⟨hσ1, hσ2, hσP⟩, hσ⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
    ((eventually_lt_nhds (show (0 : ℝ) < (Y - 1) / 2 by linarith)).and
      ((eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).and
        ((eventually_all_finite hP).2 fun x hx =>
          (eventually_lt_nhds (sub_pos.2 (hpt x hx).1.1)).and
            ((eventually_lt_nhds (sub_pos.2 (hpt x hx).1.2)).and
              ((eventually_lt_nhds (hpt x hx).2.1).and
                (eventually_lt_nhds (sub_pos.2 (hpt x hx).2.2)))))))).and
      self_mem_nhdsWithin).exists
  replace hσ : 0 < σ := hσ
  obtain ⟨η, ⟨hη1, hη2⟩, hη⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
    ((eventually_lt_nhds (show (0 : ℝ) < 5 / 4 by norm_num)).and
      ((Continuous.tendsto (f := fun η : ℝ => (c + η) ^ 2 + (Y - σ) ^ 2) (by fun_prop) 0).eventually
        (eventually_lt_nhds (show (c + 0) ^ 2 + (Y - σ) ^ 2 < R ^ 2 by nlinarith))))).and
          self_mem_nhdsWithin).exists
  replace hη : 0 < η := hη
  refine ⟨(1 + Y) / 2, (Y - 1) / 2 - σ, 2 * (q.1 : ℝ) + 1 / 2, 1 / 2 - σ, η, by linarith,
    by linarith, hη, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    fun x hx => ?_, fun x h0 h1 h2 => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hσP x hx
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · obtain ⟨u1, u2⟩ := abs_le.1 h0
    obtain ⟨v1, v2⟩ := abs_le.1 h1
    obtain ⟨w1, w2⟩ := abs_le.1 h2
    have hband : x 2 - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨mem_standardHandlebodyUnion.2 ⟨q.1, ?_, fun i => ?_, hband⟩, fun p hp hx =>
      notMem_nearHole_of_mem_cutPlane hp hx ⟨h0.trans hη1.le, hband⟩⟩
    · rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq]
      refine (Real.sqrt_lt' (by positivity)).2 ?_
      simp
      simp only [R, Fin.getElem_fin] at hη2 ⊢
      nlinarith
    · refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
      simp [planeCoord_apply]
      rw [abs_of_pos (by linarith)]
      linarith

variable {S : Finset (Hole genera)}

/-- A link that crosses a cut transversally in as many points as there are places is moved to one
which near the cut consists of straight lines at those places in a box. -/
theorem exists_cutBox (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) {q : Hole genera}
    (hS : MissesCuts S (inSpace L)) (ht : IsTransversalAt q (inSpace L)) {X : Finset ℝ}
    (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0)
    (hn : ((inSpace L).image ∩ cutPlane q.1 q.2).encard = X.card + 1) :
    ∃ (L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (B : CutBox q S)
      (C : Set (TangentBundle (𝓡 3) (standardHandlebodyUnion genera))),
      L.IsIsotopic L' ∧ MissesCuts S (inSpace L') ∧
      HoldsInBox B.chart C (lineSet (insert 0 X)) L' ∧
      (∀ x ∈ (inSpace L').image, |x 0 - holeX q.1 q.2| < B.ε → 0 ≤ x 1 →
        x 2 - 2 * (q.1 : ℝ) ∈ Icc (0 : ℝ) 1 → x ∈ B.spaceChart '' Skein.modelBox) ∧
      ∀ x ∈ (inSpace L').image, ∀ y, dist y x ≤ B.ε →
        y ∈ standardHandlebodyUnion genera ∧ ∀ p ∈ S, y ∉ cutPlane p.1 p.2 := by
  set c := holeX q.1 q.2
  have hfin := finite_image_inter_cutPlane L ht
  have hqS : q ∉ S := fun hq => by
    rw [disjoint_iff_inter_eq_empty.1 (hS q hq), encard_empty] at hn
    exact absurd hn (by exact_mod_cast (Nat.succ_ne_zero X.card).symm)
  obtain ⟨mid, h, zm, w, η, hh, hw, hη, hlo, hb1, hb2, hPin, hroom⟩ :=
    exists_cutRectangle q hfin inter_subset_right
      (inter_subset_left.trans (image_inSpace_subset L))
  have hroomS : ∀ x : Space, |x 0 - c| ≤ η → |x 1 - mid| ≤ h → |x 2 - zm| ≤ w →
      x ∈ standardHandlebodyUnion genera ∧ ∀ p ∈ S, x ∉ cutPlane p.1 p.2 := fun x h0 h1 h2 =>
    ⟨(hroom x h0 h1 h2).1, fun p hp => (hroom x h0 h1 h2).2 p fun e => hqS (e ▸ hp)⟩
  set Θ := cutFrame q mid h zm w
  set Θi := cutCoord q mid h zm w
  set K := (inSpace L).map (contDiff_cutCoord q mid h zm w).contMDiff
    (LeftInverse.injective (cutFrame_cutCoord q mid zm hh.ne' hw.ne'))
    fun x => by rw [mfderiv_eq_fderiv]; exact injective_fderiv_cutCoord q mid zm hh.ne' hw.ne' x
    with hKdef
  -- the closed part of the plane over which the cut lies
  set Z : Set Skein.Level.Plane :=
    {p | 0 ≤ mid + h * p 1 ∧ zm + w * p 0 - 2 * (q.1 : ℝ) ∈ Icc (0 : ℝ) 1}
  have hZ : IsClosed Z := (isClosed_le continuous_const
    (continuous_const.add (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))).inter
      (isClosed_Icc.preimage ((continuous_const.add
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).sub continuous_const))
  have hsqZ : Skein.Level.square ⊆ Z := fun p ⟨p0, p1⟩ => by
    obtain ⟨a0, a1⟩ := abs_lt.1 p0
    obtain ⟨c0, c1⟩ := abs_lt.1 p1
    exact ⟨by nlinarith, by nlinarith [hb1.1], by nlinarith [hb2.2]⟩
  have hcross : ∀ x : Space, Θi x 0 = 0 ∧ Skein.Level.across (Θi x) ∈ Z ↔
      x ∈ cutWall q := fun x => by
    simp [Θi, Z, cutCoord, cutWall, Skein.Level.across_apply, sub_eq_zero,
      mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hw.ne']
  have hPK : {p ∈ K.image | p 0 = 0 ∧ Skein.Level.across p ∈ Z} =
      Θi '' ((inSpace L).image ∩ cutPlane q.1 q.2) := by
    rw [hKdef, FramedLink.image_map]
    ext p
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hp⟩
      exact mem_image_of_mem _
        ⟨hx, mem_cutPlane_of_mem (image_inSpace_subset L hx) ((hcross x).1 hp)⟩
    · rintro ⟨x, ⟨hx, hxq⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hx, (hcross x).2 (cutPlane_subset_cutWall q hxq)⟩
  have hcard : {p ∈ K.image | p 0 = 0 ∧ Skein.Level.across p ∈ Z}.ncard = (insert 0 X).card := by
    rw [hPK, ncard_image_of_injective _
      (LeftInverse.injective (cutFrame_cutCoord q mid zm hh.ne' hw.ne')), ncard_def, hn,
      Finset.card_insert_of_notMem fun h0 => lt_irrefl _ (hX 0 h0).2]
    rfl
  let xs : Fin (insert 0 X).card → ℝ := fun m => ((insert 0 X).equivFin.symm m : ℝ)
  have hxs : ∀ m, xs m ∈ Ioc (-(1 / 2) : ℝ) 0 := fun m => by
    rcases Finset.mem_insert.1 ((insert 0 X).equivFin.symm m).2 with e | e
    · simp only [xs, e]; norm_num
    · exact Ioo_subset_Ioc_self (hX _ e)
  let b₀ : Fin (insert 0 X).card → Skein.Level.Plane := fun m => !₂[0, -(xs m / 4)]
  have hb₀ : Injective b₀ := fun m m' e => (insert 0 X).equivFin.symm.injective (Subtype.ext (by
    simpa [b₀, xs] using congrArg (fun p : Skein.Level.Plane => p 1) e))
  have hb₀S : ∀ m, b₀ m ∈ Skein.Level.square := fun m => by
    obtain ⟨e1, e2⟩ := hxs m
    exact ⟨by simp [b₀], by simp [b₀, abs_lt]; constructor <;> linarith⟩
  obtain ⟨g, δ, hg, hδ, hδη, hgout, hline, honly⟩ :=
    Skein.Level.exists_straight_lines (K := K) hZ hsqZ
      (hPK ▸ hfin.image _) (fun p hp h0 hpZ => by
        obtain ⟨x, hx, rfl⟩ := hPK.subset ⟨hp, h0, hpZ⟩
        obtain ⟨a1, a2⟩ := hPin x hx
        simp [Θi, cutCoord, Skein.Level.square, Skein.Level.across_apply, abs_div, abs_of_pos hh,
          abs_of_pos hw, div_lt_one hh, div_lt_one hw, a1, a2])
      (fun i t h0 hp => by
        have hx : (inSpace L).curve i t ∈ cutPlane q.1 q.2 :=
          mem_cutPlane_of_mem (image_inSpace_subset L ((inSpace L).proj_band_mem_image i t))
            ((hcross _).1 ⟨h0, hp⟩)
        have e : (fun u => K.curve i u 0) = fun u => (inSpace L).curve i u 0 - c := funext fun u =>
          show Θi ((inSpace L).curve i u) 0 = _ by simp [Θi, cutCoord, c]
        rw [e, deriv_sub_const]
        exact ht i t hx)
      hcard hb₀ hb₀S hη
  set g' : ℝ → Space → Space := fun s x => Θ (g s (Θi x))
  have hg' : IsEmbeddingFamily g' := isEmbeddingFamily_conj q mid zm hh.ne' hw.ne' hg
  have hrect : ∀ p : Space, |p 0| ≤ η → Skein.Level.across p ∈ Skein.Level.square →
      Θ p ∈ standardHandlebodyUnion genera ∧ ∀ r ∈ S, Θ p ∉ cutPlane r.1 r.2 := fun p h0 hp => by
    have hp' : |p 1| < 1 ∧ |p 2| < 1 := by
      simpa [Skein.Level.square, Skein.Level.across_apply] using hp
    refine hroomS _ (by simpa [Θ, cutFrame, c] using h0) ?_ ?_
    · simpa [Θ, cutFrame, abs_mul, abs_of_pos hh] using mul_le_of_le_one_right hh.le hp'.2.le
    · simpa [Θ, cutFrame, abs_mul, abs_of_pos hw] using mul_le_of_le_one_right hw.le hp'.1.le
  have hkeep : ∀ s, ∀ x ∈ (inSpace L).image,
      g' s x ∈ standardHandlebodyUnion genera ∧ ∀ r ∈ S, g' s x ∉ cutPlane r.1 r.2 := by
    intro s x hx
    by_cases e : g s (Θi x) = Θi x
    · simp only [g', e, Θ, Θi, cutFrame_cutCoord q mid zm hh.ne' hw.ne']
      exact ⟨image_inSpace_subset L hx, fun r hr => (hS r hr).notMem_of_mem_left hx⟩
    · exact (hgout s (g s (Θi x))).elim (fun e' => absurd (hg.injective s e') e)
        fun h' => hrect _ h'.1 h'.2
  obtain ⟨L₁, hL₁, hiso₁⟩ := exists_moved L hg' fun s => by
    rintro _ ⟨x, hx, rfl⟩; exact (hkeep s x hx).1
  have hS₁ : MissesCuts S (inSpace L₁) := fun r hr => by
    rw [hL₁, FramedLink.image_map, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact (hkeep 1 x hx).2 r hr
  -- the framed points of the moved link near the cut
  have hT : ∀ z, tangentMap (𝓡 3) (𝓡 3) (g' 1) z = tangentMap (𝓡 3) (𝓡 3) Θ
      (tangentMap (𝓡 3) (𝓡 3) (g 1) (tangentMap (𝓡 3) (𝓡 3) Θi z)) := fun z => by
    show tangentMap (𝓡 3) (𝓡 3) (Θ ∘ (g 1 ∘ Θi)) z = _
    rw [tangentMap_comp_at z
        ((contDiff_cutFrame q mid h zm w).contMDiff.mdifferentiableAt (by simp))
        ((((hg.contDiff_member 1).comp (contDiff_cutCoord q mid h zm w)).contMDiff
          ).mdifferentiableAt (by simp)),
      tangentMap_comp_at z ((hg.contDiff_member 1).contMDiff.mdifferentiableAt (by simp))
        ((contDiff_cutCoord q mid h zm w).contMDiff.mdifferentiableAt (by simp))]
  have hsupp₁ : (inSpace L₁).support = tangentMap (𝓡 3) (𝓡 3) Θ ''
      (tangentMap (𝓡 3) (𝓡 3) (g 1) '' K.support) := by
    have hK₀ : K.support = tangentMap (𝓡 3) (𝓡 3) Θi '' (inSpace L).support :=
      FramedLink.support_map _ _ _ _
    rw [hL₁, FramedLink.support_map, hK₀, image_image, image_image]
    exact image_congr fun z _ => hT _
  have hwall : ∀ z ∈ (inSpace L₁).support, |z.proj 0 - c| ≤ δ → 0 ≤ z.proj 1 →
      z.proj 2 - 2 * (q.1 : ℝ) ∈ Icc (0 : ℝ) 1 →
        ∃ m, z.proj 1 = mid - h / 4 * xs m ∧ z.proj 2 = zm ∧ ∃ a > 0, z.2 = !₂[0, 0, w * a] := by
    intro z hz h0 h1 h2
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩ := hsupp₁.subset hz
    set y := g 1 z₀.proj
    have e : (tangentMap (𝓡 3) (𝓡 3) Θ (tangentMap (𝓡 3) (𝓡 3) (g 1) z₀)).proj = Θ y := rfl
    rw [e] at h0 h1 h2 ⊢
    obtain ⟨m, hy, a, ha, hv⟩ := honly z₀ hz₀ (by simpa [Θ, cutFrame, c] using h0)
      ⟨by simpa [Θ, cutFrame, Skein.Level.across_apply] using h1,
        by simpa [Θ, cutFrame, Skein.Level.across_apply] using h2⟩
    refine ⟨m, ?_, ?_, a, ha, ?_⟩
    · rw [show y = _ from hy]; simp [Θ, cutFrame, Skein.Level.join, b₀]; ring
    · rw [show y = _ from hy]; simp [Θ, cutFrame, Skein.Level.join, b₀]
    · have e' : tangentMap (𝓡 3) (𝓡 3) (g 1) z₀ =
          (⟨y, !₂[0, a, 0]⟩ : TangentBundle (𝓡 3) Space) := TotalSpace.ext rfl (heq_of_eq hv)
      rw [e', tangentMap_cutFrame]
      simp
      rfl
  have hon : ∀ m r, |r| ≤ δ → ∃ a > 0, (⟨!₂[c + r, mid - h / 4 * xs m, zm], !₂[0, 0, w * a]⟩ :
      TangentBundle (𝓡 3) Space) ∈ (inSpace L₁).support := fun m r hr => by
    obtain ⟨a, ha, hmem⟩ := hline m r hr
    refine ⟨a, ha, hsupp₁.superset ⟨_, hmem, (tangentMap_cutFrame q mid zm _ _).trans ?_⟩⟩
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · ext i; fin_cases i <;> simp [Skein.Level.join, b₀, cutFrame, c]
      ring
    · show (!₂[_, _, _] : Space) = _
      simp
  -- make the framings vertical of the size of the box
  let β₀ : ContDiffBump c := ⟨δ / 2, δ, by linarith, by linarith⟩
  let β₁ : ContDiffBump mid := ⟨3 * h / 4, h, by linarith, by linarith⟩
  let β₂ : ContDiffBump zm := ⟨3 * w / 4, w, by linarith, by linarith⟩
  let χ : Space → ℝ := fun x => β₀ (x 0) * β₁ (x 1) * β₂ (x 2)
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨mul_nonneg (mul_nonneg β₀.nonneg β₁.nonneg) β₂.nonneg,
      mul_le_one₀ (mul_le_one₀ β₀.le_one β₁.nonneg β₁.le_one) β₂.nonneg β₂.le_one⟩
  let vec : TangentBundle (𝓡 3) Space → Space := fun z => z.2
  let den : TangentBundle (𝓡 3) Space → ℝ := fun z =>
    (1 - χ z.proj) + χ z.proj * (vec z 2 / (w / 4))
  have hden : ∀ z ∈ (inSpace L₁).support, 0 < den z := fun z hz => by
    obtain ⟨h0, h1⟩ := hχ01 z.proj
    rcases h0.eq_or_lt with e | e
    · simp [den, ← e]
    have hne := e.ne'
    simp only [χ, mul_ne_zero_iff] at hne
    obtain ⟨⟨n0, n1⟩, n2⟩ := hne
    have d0 : |z.proj 0 - c| < δ := by
      by_contra h'; exact n0 (β₀.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 h'))
    have d1 : |z.proj 1 - mid| < h := by
      by_contra h'; exact n1 (β₁.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 h'))
    have d2 : |z.proj 2 - zm| < w := by
      by_contra h'; exact n2 (β₂.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 h'))
    obtain ⟨l1, u1⟩ := abs_lt.1 d1
    obtain ⟨l2, u2⟩ := abs_lt.1 d2
    obtain ⟨m, -, -, a, ha, hv⟩ := hwall z hz d0.le (by linarith)
      ⟨by linarith [hb1.1], by linarith [hb2.2]⟩
    have hv2 : vec z 2 = w * a := by
      rw [show vec z = !₂[0, 0, w * a] from hv]; simp
    show 0 < (1 - χ z.proj) + χ z.proj * (vec z 2 / (w / 4))
    rw [hv2]
    have : 0 < χ z.proj * (w * a / (w / 4)) := by positivity
    linarith
  let val' : TangentBundle (𝓡 3) (standardHandlebodyUnion genera) → TangentBundle (𝓡 3) Space :=
    tangentMap (𝓡 3) (𝓡 3) Subtype.val
  obtain ⟨L₂, hiso₂, hsupp₂⟩ := L₁.exists_isIsotopic_scale (ρ := fun z => (den (val' z))⁻¹)
    (fun i => by
      have hp : ContDiff ℝ ∞ ((inSpace L₁).curve i) := ((inSpace L₁).contMDiff_curve i).contDiff
      have hv : ContDiff ℝ ∞ fun t => ((inSpace L₁).band i t).2 :=
        ((contMDiff_snd_tangentBundle_modelSpace _ (𝓡 3)).comp
          ((inSpace L₁).isFramedLinkBand.smooth i)).contDiff
      have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun t => (inSpace L₁).curve i t j := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hp
      have hχc : ContDiff ℝ ∞ fun t => χ ((inSpace L₁).curve i t) :=
        ((β₀.contDiff.comp (hc 0)).mul (β₁.contDiff.comp (hc 1))).mul (β₂.contDiff.comp (hc 2))
      exact ((contDiff_const.sub hχc).add (hχc.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hv).div_const _))).inv
        fun t => (hden _ (mem_iUnion.2 ⟨i, t, rfl⟩)).ne')
    fun z hz => inv_pos.2 (hden _ (by
      rw [inSpace, FramedLink.support_map]; exact mem_image_of_mem _ hz))
  have hsupp₂' : (inSpace L₂).support =
      (fun z => (⟨z.proj, (den z)⁻¹ • z.2⟩ : TangentBundle (𝓡 3) Space)) ''
        (inSpace L₁).support := by
    rw [inSpace, inSpace, FramedLink.support_map, FramedLink.support_map, hsupp₂, image_image,
      image_image]
    exact image_congr fun z _ => TotalSpace.ext rfl (heq_of_eq (map_smul _ _ _))
  have himg₂ : (inSpace L₂).image = (inSpace L₁).image := by
    rw [FramedLink.image, hsupp₂', image_image]; rfl
  have hS₂ : MissesCuts S (inSpace L₂) := fun r hr => himg₂ ▸ hS₁ r hr
  obtain ⟨μ, hμ, hmargin⟩ := exists_displacement_margin L₂ hS₂
  set ε := min (min (δ / 8) (η / 4)) μ
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) hμ
  have hεδ : ε ≤ δ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  let B : CutBox q S := ⟨mid, zm, h / 4, w / 4, ε, by linarith, by linarith, hε, by linarith,
    by rw [mul_div_cancel₀ w four_ne_zero]; exact ⟨hb1, hb2⟩,
    fun x h0 h1 h2 => hroomS x (by linarith) (by linarith) (by linarith)⟩
  have hmid : ∀ m, |mid - h / 4 * xs m - mid| ≤ 3 * h / 4 := fun m => by
    obtain ⟨e1, e2⟩ := hxs m
    rw [abs_le]
    constructor <;> nlinarith
  have hlines : ∀ p ∈ Skein.modelBox, ∀ m, p 0 = xs m → p 2 = 0 →
      framed (𝓡 3) B.spaceChart (p, Skein.vertical) ∈ (inSpace L₂).support := fun p hp m h0 h2 => by
    have hr : |ε * p 1| ≤ δ / 2 := by
      rw [abs_mul, abs_of_pos hε]; nlinarith [hp 1, abs_nonneg (p 1)]
    obtain ⟨a, ha, hmem⟩ := hon m (ε * p 1) (by linarith)
    refine hsupp₂'.superset ⟨_, hmem, ?_⟩
    obtain ⟨e1, e2⟩ := hxs m
    have hden' : den (⟨!₂[c + ε * p 1, mid - h / 4 * xs m, zm], !₂[0, 0, w * a]⟩ :
        TangentBundle (𝓡 3) Space) = w * a / (w / 4) := by
      have hone : χ !₂[c + ε * p 1, mid - h / 4 * xs m, zm] = 1 := by
        simp only [χ]
        rw [β₀.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, β₀] using hr),
          β₁.one_of_mem_closedBall (by simpa [β₁, abs_div] using hmid m),
          β₂.one_of_mem_closedBall (by
            simp [β₂]; linarith)]
        norm_num
      simp [den, hone, vec]
    simp only [hden']
    rw [framed_cutChart_vertical q mid zm hp]
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · simp [h0, h2, B, c]
    · show ((w * a / (w / 4))⁻¹ • (!₂[0, 0, w * a] : Space) : Space) = !₂[0, 0, B.b]
      ext i; fin_cases i <;> simp [B]
      field_simp
  have hnear : ∀ z ∈ (inSpace L₂).support, |z.proj 0 - c| < ε → 0 ≤ z.proj 1 →
      z.proj 2 - 2 * (q.1 : ℝ) ∈ Icc (0 : ℝ) 1 → ∃ p ∈ Skein.modelBox, ∃ m, p 0 = xs m ∧
        p 2 = 0 ∧ z = framed (𝓡 3) B.spaceChart (p, Skein.vertical) := by
    intro z hz h0 h1 h2
    obtain ⟨z₁, hz₁, rfl⟩ := hsupp₂'.subset hz
    obtain ⟨m, e1, e2, a, ha, hv⟩ := hwall z₁ hz₁ (by linarith) h1 h2
    set p : Space := !₂[xs m, (z₁.proj 0 - c) / ε, 0]
    obtain ⟨x1, x2⟩ := hxs m
    have hp : p ∈ Skein.modelBox := fun i => by
      fin_cases i
      · simp [p, abs_lt]; constructor <;> linarith
      · simp [p, abs_div, abs_of_pos hε, div_lt_one hε]; exact h0
      · simp [p]
    refine ⟨p, hp, m, by simp [p], by simp [p], ?_⟩
    have hchart := framed_cutChart_vertical q mid zm (a := h / 4) (b := w / 4) (ε := ε) hp
    have hpt : z₁.proj = !₂[c + ε * p 1, mid - h / 4 * p 0, zm + w / 4 * p 2] := by
      ext i; fin_cases i <;> simp [p, e1, e2, mul_div_cancel₀ _ hε.ne']
    have hone : χ z₁.proj = 1 := by
      simp only [χ]
      rw [β₀.one_of_mem_closedBall (by
          simp only [Metric.mem_closedBall, Real.dist_eq, β₀]; linarith),
        β₁.one_of_mem_closedBall (by simpa [β₁, e1, abs_div] using hmid m),
        β₂.one_of_mem_closedBall (by
          simp [β₂, e2]; linarith)]
      norm_num
    rw [show B.spaceChart = cutChart q mid (h / 4) zm (w / 4) ε from rfl, hchart]
    refine TotalSpace.ext hpt (heq_of_eq ?_)
    show ((den z₁)⁻¹ • vec z₁ : Space) = !₂[0, 0, w / 4]
    rw [show den z₁ = vec z₁ 2 / (w / 4) by simp [den, hone],
      show vec z₁ = !₂[0, 0, w * a] from hv]
    ext i; fin_cases i <;> simp
    field_simp
  have hval := injective_tangentMap Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv
  refine ⟨L₂, B, {z ∈ L₂.support | z.proj ∉ B.chart '' Skein.modelBox}, .trans _ _ _ hiso₁ hiso₂,
    hS₂, ⟨disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩ hz'; exact hz.2 hz'), ?_⟩,
    fun x hx h0 h1 h2 => ?_,
    fun x hx y hy => hmargin x hx y (hy.trans (min_le_right _ _))⟩
  · refine Subset.antisymm (fun z hz => ?_) (union_subset (fun z hz => hz.1) ?_)
    · by_cases hbox : z.proj ∈ B.chart '' Skein.modelBox
      swap
      · exact .inl ⟨hz, hbox⟩
      obtain ⟨p, hp, e⟩ := hbox
      have hz' : val' z ∈ (inSpace L₂).support := by
        rw [inSpace, FramedLink.support_map]; exact mem_image_of_mem _ hz
      have hproj : (val' z).proj = B.spaceChart p := (congrArg Subtype.val e).symm
      have hco : (val' z).proj = !₂[c + ε * p 1, mid - h / 4 * p 0, zm + w / 4 * p 2] :=
        hproj.trans (cutChart_of_mem q B.mid B.a B.zm B.b B.ε hp)
      obtain ⟨p', hp', m, hm, hp2, e'⟩ := hnear _ hz'
        (by rw [hco]; simp [abs_mul, abs_of_pos hε]; nlinarith [hp 1])
        (by rw [hco]; simp; nlinarith [(abs_lt.1 (hp 0)).1, (abs_lt.1 (hp 0)).2])
        (by rw [hco]; simp; constructor <;>
          nlinarith [hb1.1, hb2.2, (abs_lt.1 (hp 2)).1, (abs_lt.1 (hp 2)).2])
      refine .inr ⟨(p', Skein.vertical), ⟨⟨?_, hp2, rfl⟩, hp'⟩, hval ?_⟩
      · show p' 0 ∈ insert 0 X
        rw [hm]
        exact ((insert 0 X).equivFin.symm m).2
      · rw [CutBox.tangentMap_val_framed]; exact e'.symm
    · rintro _ ⟨⟨p, v⟩, ⟨⟨h0, h2, hv⟩, hp⟩, rfl⟩
      obtain rfl : v = Skein.vertical := hv
      have hmem := hlines p hp ((insert 0 X).equivFin ⟨p 0, h0⟩) (by simp [xs]) h2
      rw [← CutBox.tangentMap_val_framed, inSpace, FramedLink.support_map] at hmem
      obtain ⟨z, hz, e⟩ := hmem
      exact hval e ▸ hz
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨p, hp, -, -, -, e⟩ := hnear z hz h0 h1 h2
    exact ⟨p, hp, (congrArg TotalSpace.proj e).symm⟩

end Canon.BHMVPlanar
