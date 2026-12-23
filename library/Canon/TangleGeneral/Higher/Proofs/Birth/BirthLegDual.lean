import Canon.TangleGeneral.Higher.Proofs.Birth.InflectionZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.LegStart

/-!
# The move of framings on the new leg

The straight move of the frames of data at inflections is followed by the normalising zoom of its
graphs, with the halves of the weights of the marks as exponents of the factors.  It starts at the
identity and stays in the part at the births where the second derivatives over the magnifications
are allowed for the data at the end.  Where a move of framings starts at the fields of the zoomed
end, it is reached.

## Main definitions

* `TangleGeneral.Higher.FrameChoice.inflectionZoom`: **the zoom.**

## Main results

* `TangleGeneral.Higher.FrameChoice.inflectionZoom_zero`: it starts at the identity.
* `TangleGeneral.Higher.FrameChoice.weights_inflectionZoom`: at the end the weights vanish.
* `TangleGeneral.Higher.FrameChoice.labelled_inflectionZoom_mem`: **it stays in the part.**
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.inflectionStart`: **the move of framings is
  reached.**
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open CobordismGeneral (IsOpenCondition)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace FrameChoice

variable {k n i : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {p : Fin (n + 1)} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    I ((Z : SSet).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {ax : Fin (k + n)} {hi : i + 1 ≤ n} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + n)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k n) (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ Z.obj L)
  {a₀ : ι} (hA : A a₀ = 1)

/-- **The normalising zoom of the straight graphs**, over the exponentials of the halves of the
weights of the data. -/
def inflectionZoom : GraphZoom
    (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).toGraphChoice :=
  let F := FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced hmem
  (F.endNumbers (fun E u ↦ (FrameChoice.ofFrameData_end S r h hn hax hA E u).1)
      fun E u ↦ (FrameChoice.ofFrameData_end S r h hn hax hA E u).2.1).weightedZoom
    (CoordinateFactors.ofFrameData S r h hnat) F.toGraphChoice
    (fun E ↦ inflectionBase (r.app _ (S.toSimplex E)))
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection)
    fun E s ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection s

/-- **It starts at the identity**, and so do the values. -/
theorem inflectionZoom_zero {L : SimplexCategoryᵒᵖ} (E : S.Data L) :
    let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    (∀ s : ExtSimplex L.unop.len,
        G.shift (fun _ ↦ 0) E s.1 = 0 ∧ G.size (fun _ ↦ 0) E s.1 = 1) ∧
      ∀ q, G.follow (fun _ ↦ 0) E q = q.2 :=
  ⟨NormalNumbers.weightedZoom_zero _ _ _ _
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection)
    (fun E s ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection s) E,
    NormalNumbers.follow_weightedZoom_zero _ _ _ _
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection)
    (fun E s ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection s) E⟩

/-- **At the end the zoomed source has no weights.** -/
theorem weights_inflectionZoom {L : SimplexCategoryᵒᵖ} (E : S.Data L) (s : ExtSimplex L.unop.len) :
    let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    ((G.source (fun _ ↦ 1) E).label
      ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
          (h (S.toSimplex E)).exists_inflection s, s),
        G.point_mem (fun _ ↦ 1) E s⟩).1.1.2.2.2 = 0 :=
  NormalNumbers.weights_source_weightedZoom _ (fun E ↦ inflectionBase (r.app _ (S.toSimplex E)))
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection) _ _
    (fun E s ↦ inflectionSource_eq_euclidVectorL hn
      (h (S.toSimplex E)).hasMemberCharts (h (S.toSimplex E)).exists_inflection s) E s
    (CoordinateFactors.factor_ofFrameData S r h hnat hn E s)

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {c₀ : ι}
  (C : DualChoice S ax R₀ c₀)
  (e : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ)
  (Q : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  (he : ∀ {L} (E : S.Data L), ContDiff ℝ ∞ (e E) ∧ ∀ u c, 0 < e E u c)
  (hec : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' →
    ∀ s : ExtSimplex L.unop.len, e E s.1 = e E' s.1)
  (hen : ∀ {L L'} (f : L ⟶ L') (E : S.Data L) (s : ExtSimplex L'.unop.len),
    e (S.comap f E) s.1 = e E (ExtSimplex.map f.unop.toOrderHom s).1)
  (hQ : ∀ {L} (E : S.Data L) u, Q E u * Q E u = Q E u ∧
    (Q E u)ᵀ * (C.ends E).startProduct u = (C.ends E).startProduct u * Q E u ∧
    (C.ends E).startRows u * Q E u = (C.ends E).startRows u)
  (hsmall : ∀ {L} (E : S.Data L) u,
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    F.scale u ≤ slopeScale
      (fun a ↦ diagonal (e E u)⁻¹ * (R₀ a * Q E u * orthoBasis ((C.ends E).startProduct u)))
      (diagonal (e E u) * ((C.ends E).startRows u * orthoBasis ((C.ends E).startProduct u))))
  (hstart : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    let G := FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    let a := G.size (fun _ ↦ 1) E
    let q := G.shift (fun _ ↦ 1) E
    (C.ends E).centre s.1 = zoomedCentre q a F.centre s.1 ∧
      (C.ends E).plane s.1 = zoomedPlane a F.plane s.1 ∧
      (C.ends E).startRows s.1 = F.startRows a (e E) s.1 ∧
      (C.ends E).startProduct s.1 = F.startProduct a s.1 ∧
      ∀ Y, (C.ends E).startProfile (Y, s.1) =
        (F.model (q s.1 ax.castSucc + a s.1 ax.castSucc * Y, s.1) -
          q s.1 (Fin.last (k + n))) / a s.1 (Fin.last (k + n)))

/-- **The move of framings is reached from the straight move of the frames of data**, through the
zoom, the raise of the weight, the covectors and the restarted frame. -/
theorem _root_.TangleGeneral.Higher.SimplexData.Stage.IsReached.inflectionStart {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ (FrameChoice.ofFrameData S r hn b hb I hI
      (markTwistAction k n) h hnat hax hplaced hmem).straightStage)
    (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      (FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).labelled w E ∈
        Z.obj L)
    (hplaced₁ hmem₁)
    {ℓ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Fin (n + 1) → Fin (k + (n + 1)) → ℝ)}
    (hcongr : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → ℓ E = ℓ E')
    (hℓ : ∀ {L L'} (f : L ⟶ L') (E : S.Data L) (s : ExtSimplex L'.unop.len),
      ℓ (S.comap f E) s = ℓ E (ExtSimplex.map f.unop.toOrderHom s))
    (hmem₂ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      let F := FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
        hmem
      let G := FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
      (C.raisedChoice (G.toGraphChoice hzoom) (fun E ↦ (F.frame E).scale) e G.zoomedWeight Q
          (fun E ↦ ⟨(F.isStraightFrame E).contDiff_scale, (F.isStraightFrame E).scale_pos⟩) he
          (fun E ↦ G.zoomedWeight_spec E) hQ hsmall
          (fun q s ↦ FrameChoice.scale_factors_congr e hec q s)
          (fun f E s ↦ FrameChoice.scale_factors_natural e hen f E s)
          (fun q s ↦ G.zoomedWeight_congr q s) (fun f E s ↦ G.zoomedWeight_natural f E s)
          (fun E s ↦ G.weightedFrameAt_end C e he hstart hzoom E s) (fun _ ↦ rfl) hplaced₁
          hmem₁).toGraphChoice.covectorGraph i ℓ w E ∈ Z.obj L)
    (hplaced₃ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      let B := C.restartFrameAt (fun E ↦ ((FrameChoice.ofFrameData S r hn b hb I hI
        (markTwistAction k n) h hnat hax hplaced hmem).frame E).scale) e E
      IsPlanePlaced B.centre B.plane (B.timedHeight ax w) (C.intervals E))
    (hmem₃ : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      let F := FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
        hmem
      frameGraph ((C.isDualEnds E).isStraightFrame_restart (F.isStraightFrame E).contDiff_scale
          (F.isStraightFrame E).scale_pos (he E).1 (he E).2 (hQ E) (hsmall E)) (hplaced₃ w E)
        C.action (C.source (fun _ ↦ 0) E) (C.point E) (C.point_mem (fun _ ↦ 0) E)
        (C.isSource (fun _ ↦ 0) E) ∈ Z.obj L)
    (hwalls : ∀ {L} (E : S.Data L), C.intervals E =
      ((FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice
        hzoom).intervals (fun _ ↦ 1) E)
    (hpoint : ∀ {L} (E : S.Data L) s, C.point E s =
      inflectionSource hn (h (S.toSimplex E)).hasMemberCharts (h (S.toSimplex E)).exists_inflection
        s)
    (hα : C.action = markTwistAction k n)
    (hsource : ∀ {L} (E : S.Data L), ∃ f : C(ExtSimplex L.unop.len × Mark k n, Mark k n),
      let G := FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
      C.source (fun _ ↦ 0) E =
          changeValues f (changeValues (covectorMap i (ℓ E) fun _ ↦ 1) (G.source (fun _ ↦ 1) E)) ∧
        ∀ s, let v := ((changeValues (covectorMap i (ℓ E) fun _ ↦ 1)
            (G.source (fun _ ↦ 1) E)).label
              ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
              (h (S.toSimplex E)).exists_inflection s, s), G.point_mem _ E s⟩).1.1.2
          f (s, v) = v) :
    SimplexData.Stage.IsReached f₀ C.dualStage :=
  hreach.zoomedStart (FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA) C e Q
    he hec hen hQ hsmall hstart hzoom
    (fun _ E ↦ (FrameChoice.inflectionZoom_zero S r hn b hb I hI h hnat hax hplaced hmem hA E).1)
    (fun _ E ↦ (FrameChoice.inflectionZoom_zero S r hn b hb I hI h hnat hax hplaced hmem hA E).2)
    hplaced₁ hmem₁ hcongr hℓ hmem₂ hplaced₃ hmem₃ hwalls hpoint hα hsource

end FrameChoice

section Mem

variable {k n i : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hle : memberwiseSub (HasBirthFormNear p (IsPairClass A i)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (S : SimplexData (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (r : (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (birthPart π p (IsPairClass A i) B
      IsStarMember d ⊓ newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len), b ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (birthPart π p (IsPairClass A i) B
      IsStarMember d ⊓ newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    I ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) =
      fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (birthPart π p (IsPairClass A i) B
      IsStarMember d ⊓ newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len),
    D ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      D z (ExtSimplex.map f.unop.toOrderHom s) ∧
    (∀ Y, g ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) (Y, s.1) =
      g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
    μ ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + n)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k n) (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d).obj L)
  {a₀ : ι} (hA : A a₀ = 1)

include hBP hle hall hπ in
/-- **The zoom stays in the part at the births and its new middle**, where at the time one the
second derivatives over the magnification are allowed for the data. -/
theorem FrameChoice.labelled_inflectionZoom_mem (hp : (p : ℕ) = i)
    (hbd : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      let z := S.toSimplex E
      let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z)
        (μ z)
      ∀ Y, (F.axisPoint ax (StraightFrame.moveTime (fun _ ↦ 1) s.1) Y s.1, s) ∈ boxFamily (I z) →
        ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦
            F.profileAt (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1) Y),
          (s, c / μ z s) ∈ (birthFrame ax hi (D z) (birthSlopeAt ax hi (D z) A) F.centre
            (g z)).boundSet ax A (fun t ↦ (D z t).covectorRead ax hi) fun t ↦ (D z t).mark.2.2)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L) :
    (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).labelled w E ∈
      (birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  exact FrameChoice.ofFrameData_weightedZoom_mem hπ (isOpenCondition_isPairClass A i) hn hle hs
    hBP hall S r b hb I hI h hnat hax hA hp hplaced hmem _ _ w E (hbd E)

end Mem

end TangleGeneral.Higher

end
