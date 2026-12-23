import Canon.Other.Proofs.Skein.RibbonSkeinModule
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples

/-!
# Vertical segments in a cylinder

The ribbon graphs of framed vertical segments over distinct points of a manifold and their
pictures; in particular vertical lines between the two faces. Also pictures of graphs without pieces.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.Skein.VerticalSegment

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type w} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The framed vertical segment over a framed point from the height `b`, traversed with speed
`a`. -/
def segment (p : TangentBundle I S) (b a t : ℝ) : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) :=
  ⟨(p.proj, b + a * t), (p.2, (0 : ℝ))⟩

omit [IsManifold I ∞ S] in
/-- The vertical segment moves with speed `a`. -/
lemma segment_velocity (p : TangentBundle I S) (b a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (segment p b a u).proj) (Icc 0 1) t (1 : ℝ) :
      E × ℝ) = (0, a) := by
  show (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u : ℝ => (p.proj, b + a * u)) (Icc 0 1) t (1 : ℝ) :
    E × ℝ) = (0, a)
  erw [((hasMFDerivWithinAt_const p.proj (Icc (0 : ℝ) 1) t).prodMk
    ((((hasFDerivAt_id t).const_mul a).const_add b).hasMFDerivAt.hasMFDerivWithinAt
      (s := Icc (0 : ℝ) 1))).mfderivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)]
  exact Prod.ext rfl (mul_one a)

/-- The vertical segment is smooth. -/
lemma contMDiff_segment (p : TangentBundle I S) (b a : ℝ) :
    ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (segment p b a) :=
  contMDiff_equivTangentBundleProd_symm.comp ((contMDiff_const (c := p)).prodMk
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) (M := ℝ))).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff))

omit [IsManifold I ∞ S] [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Vertical ribbon points with equal heights and speeds are equal. -/
lemma point_congr (x : S) (w : E) (X : V) {h h' r r' : ℝ} (eh : h = h') (er : r = r') :
    ((⟨(x, h), (w, (0 : ℝ))⟩, ⟨(x, h), ((0 : E), r)⟩, X) :
        RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) =
      (⟨(x, h'), (w, (0 : ℝ))⟩, ⟨(x, h'), ((0 : E), r')⟩, X) := by
  subst eh er
  rfl

section Segments

variable {n : ℕ} (p : Fin n → TangentBundle I S) (hinj : Function.Injective fun i => (p i).proj)
  (hp : ∀ i, ((p i).2 : E) ≠ 0) (X : Fin n → V) (b a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)

/-- The graph of the vertical segments over distinct points from the heights `b`, with speeds
`a`. -/
def segments : EmbeddedRibbonGraph V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) where
  numLoops := 0
  numEdges := n
  numCoupons := 0
  numEnds := n * 2
  loop := fun i => i.elim0
  edge := fun i => segment (p i) (b i) (a i)
  coupon := fun c => c.elim0
  loopColour := fun i => i.elim0
  edgeColour := X
  label := fun c => c.elim0
  endpoint := finProdFinEquiv.trans (Equiv.emptySum _ (Fin (n * 2))).symm
  isFramedLinkBand := FramedLink.isFramedLinkBand_elim0
  smooth_edge := fun i => (contMDiff_segment (p i) (b i) (a i)).contMDiffOn
  independent_edge := fun i t ht => by
    rw [segment_velocity (p i) (b i) (a i) ht]
    refine LinearIndependent.pair_iff.2 fun x y h => ?_
    have h1' : x • (0 : E) + y • (show E from (p i).2) = (0 : E) := congrArg Prod.fst h
    have h2' : x * a i + y * 0 = 0 := congrArg Prod.snd h
    simp [ha i] at h1' h2'
    exact ⟨h2', (smul_eq_zero.1 h1').resolve_right (hp i)⟩
  smooth_coupon := fun c => c.elim0
  immersed_coupon := fun c => c.elim0
  injOn_edge := fun x _ y _ h => by
    obtain ⟨i, t⟩ := x
    obtain ⟨j, u⟩ := y
    obtain rfl : i = j := hinj (congrArg Prod.fst h :)
    have e : b i + a i * t = b i + a i * u := congrArg Prod.snd h
    exact Prod.ext rfl (mul_left_cancel₀ (ha i) (add_left_cancel e))
  injOn_coupon := fun x => x.1.elim0
  loop_ne_edge := fun i => i.elim0
  loop_notMem_coupon := fun i => i.elim0
  edge_notMem_coupon := fun _ _ _ c => c.elim0
  end_notMem_coupon := fun _ _ _ _ c => c.elim0
  attached := fun _ _ c => c.elim0

/-- The picture of the segments. -/
lemma picture_segments :
    RibbonPicture.ofGraph (segments p hinj hp X b a ha) =
      ({d | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        d = (⟨((p i).proj, b i + a i * t), ((p i).2, (0 : ℝ))⟩,
          ⟨((p i).proj, b i + a i * t), ((0 : E), r * a i)⟩, X i)}, ∅) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.range_eq_empty_iff.2 ⟨fun i => i.elim0⟩)
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    · exact i.elim0
    · refine ⟨i, t, ht, r, hr, ?_⟩
      show (segment (p i) (b i) (a i) t,
        (⟨((p i).proj, b i + a i * t), r • _⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)), X i) = _
      rw [EmbeddedRibbonGraph.velocity]
      erw [segment_velocity (p i) (b i) (a i) ht]
      refine Prod.ext rfl (Prod.ext (congrArg (Bundle.TotalSpace.mk (_, _)) ?_) rfl)
      exact Prod.ext (smul_zero r) rfl
  · rintro ⟨i, t, ht, r, hr, rfl⟩
    refine ⟨Sum.inr i, t, ht, r, hr, ?_⟩
    show _ = (segment (p i) (b i) (a i) t,
      (⟨((p i).proj, b i + a i * t), r • _⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)), X i)
    rw [EmbeddedRibbonGraph.velocity]
    erw [segment_velocity (p i) (b i) (a i) ht]
    refine Prod.ext rfl (Prod.ext (congrArg (Bundle.TotalSpace.mk (_, _)) ?_) rfl)
    exact Prod.ext (smul_zero r).symm rfl

end Segments

section Lines

variable {n : ℕ} (p : Fin n → TangentBundle I S) (hinj : Function.Injective fun i => (p i).proj)
  (hp : ∀ i, ((p i).2 : E) ≠ 0) (X : Fin n → V) (up : Fin n → Bool)

/-- The graph of the vertical lines between the two faces over distinct points, upwards where the
flag is set. -/
def lines : EmbeddedRibbonGraph V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
  segments p hinj hp X (fun i => if up i then 0 else 1) (fun i => if up i then 1 else -1)
    fun i => by cases up i <;> simp

/-- The picture of the lines. -/
lemma picture_lines :
    RibbonPicture.ofGraph (lines p hinj hp X up) =
      ({d | ∃ i, ∃ h ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        d = (⟨((p i).proj, h), ((p i).2, (0 : ℝ))⟩,
          ⟨((p i).proj, h), ((0 : E), if up i then r else -r)⟩, X i)}, ∅) := by
  rw [lines, picture_segments]
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro ⟨i, t, ht, r, hr, rfl⟩
    cases hi : up i
    · exact ⟨i, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, r, hr,
        point_congr _ _ _ (by simp; ring) (by simp [hi])⟩
    · exact ⟨i, t, ht, r, hr, point_congr _ _ _ (by simp) (by simp [hi])⟩
  · rintro ⟨i, t, ht, r, hr, rfl⟩
    cases hi : up i
    · exact ⟨i, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, r, hr,
        point_congr _ _ _ (by simp [hi]) (by simp [hi])⟩
    · exact ⟨i, t, ht, r, hr, point_congr _ _ _ (by simp [hi]) (by simp [hi])⟩

end Lines

/-- The graph of one vertical segment up to the height `a`. -/
def graph (p : TangentBundle I S) (hp : (p.2 : E) ≠ 0) (X : V) {a : ℝ} (ha : 0 < a) :
    EmbeddedRibbonGraph V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
  segments (n := 1) (fun _ => p) (fun i j _ => Subsingleton.elim (α := Fin 1) i j) (fun _ => hp)
    (fun _ => X) (fun _ => 0) (fun _ => a) fun _ => ha.ne'

/-- The picture of the segment consists of the upward ribbons over the point at heights up to
`a`. -/
lemma picture (p : TangentBundle I S) (hp : (p.2 : E) ≠ 0) (X : V) {a : ℝ} (ha : 0 < a) :
    RibbonPicture.ofGraph (graph p hp X ha) =
      ({d | ∃ h ∈ Icc 0 a, ∃ r : ℝ, 0 < r ∧
        d = (⟨(p.proj, h), (p.2, (0 : ℝ))⟩, ⟨(p.proj, h), ((0 : E), r)⟩, X)}, ∅) := by
  refine (picture_segments (n := 1) _ _ _ _ _ _ _).trans ?_
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro ⟨i, t, ht, r, hr, rfl⟩
    exact ⟨a * t, ⟨mul_nonneg ha.le ht.1, mul_le_of_le_one_right ha.le ht.2⟩, r * a,
      mul_pos hr ha, point_congr _ _ _ (zero_add _) rfl⟩
  · rintro ⟨h, hh, r, hr, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, h = a * t := ⟨h / a, (mul_div_cancel₀ h ha.ne').symm⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s * a := ⟨r / a, (div_mul_cancel₀ r ha.ne').symm⟩
    exact ⟨(0 : Fin 1), t, ⟨nonneg_of_mul_nonneg_right hh.1 ha,
      le_of_mul_le_mul_left (hh.2.trans_eq (mul_one a).symm) ha⟩, s,
      pos_of_mul_pos_left hr ha.le, point_congr _ _ _ (zero_add _).symm rfl⟩

/-- The empty graph has an empty picture. -/
lemma empty_picture :
    RibbonPicture.ofGraph
      (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)).1 = (∅, ∅) :=
  Prod.ext (Set.eq_empty_iff_forall_notMem.2 fun _ ⟨e, _⟩ => e.elim Fin.elim0 Fin.elim0)
    (Set.range_eq_empty_iff.2 ⟨fun i => i.elim0⟩)

end Canon.Skein.VerticalSegment

end
