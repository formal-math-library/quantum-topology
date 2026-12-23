import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix
import Canon.TangleGeneral.Continuous.Proofs.ClopenCondition
import Canon.TangleGeneral.Continuous.Proofs.Marked.ShrinkRate
import Canon.TangleGeneral.Continuous.Proofs.OpenCondition
import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Smooth families with an open condition model the continuous ones

A condition on members and values which is open in families of marked members need not survive
shrinking, but being open it survives small shrinking.  Roomy families with the condition smooth
through roomy families with it, so they form a model of families which needs no shrinking.  A
small positive rate of shrinking, chosen continuously for a continuous family and smoothly and
naturally for smooth ones, makes all families with the condition roomy.  So smooth families with
the condition restrict to the continuous ones by a weak equivalence.

## Main definitions

* `TangleGeneral.Continuous.roomyOpenModel`: the roomy families with the condition.
* `TangleGeneral.Continuous.KeptByShrinking`: a positive rate up to which shrinking keeps it.

## Main results

* `TangleGeneral.Continuous.isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Set Filter HigherBord
open scoped unitInterval Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ} {G : MarkCondition k n V} (hG : G.IsOpenCondition)
  {Q : FamilyMember (k + n) 1 K → (Canon.Bordism.Ambient (k + n) → Option V) → Prop}
  (hQ : IsOpenMemberCondition G π Q)

/-- The roomy families of marked members with an open condition form a model of families, in
which nothing needs shrinking. -/
def roomyOpenModel : FamilyModel where
  Member := TangMember (markProj π V) K
  IsFamily v := IsMarkedFamily G v ∧ (∀ s, Q (v s).base (markValue (v s))) ∧
    IsRoomyFamily fun s ↦ (v s).base
  isFamily_comp h φ := ⟨h.1.comp φ, fun s ↦ h.2.1 (φ s), h.2.2.comp φ⟩
  isFamily_glue C hC hcov h := ⟨IsMarkedFamily.of_closedCover C hC hcov fun j ↦ (h j).1,
    fun s ↦ by
      obtain ⟨j, hj⟩ := hcov s
      exact (h j).2.1 ⟨s, hj⟩,
    IsRoomyFamily.of_closedCover C hC hcov fun j ↦ (h j).2.2⟩
  IsSmooth v := (markedModel G hG π K).IsSmooth v ∧ (∀ s, Q (v s).base (markValue (v s))) ∧
    IsRoomyFamily fun s ↦ (v s).base
  isFamily_of_isSmooth h :=
    ⟨isMarkedFamily_iff.2 ((markedModel G hG π K).isFamily_of_isSmooth h.1), h.2⟩
  isSmooth_comp h f := ⟨(markedModel G hG π K).isSmooth_comp h.1 f, fun _ ↦ h.2.1 _,
    h.2.2.comp ⟨_, ExtSimplex.continuous_map f⟩⟩
  IsRoomy _ := True
  isRoomy_comp _ _ := trivial
  isRoomy_glue _ _ _ _ := trivial
  shrink _ μ := μ
  shrink_zero _ := rfl
  isFamily_shrink h _ := h
  isSmooth_shrink h _ := h
  isRoomy_shrink_one _ := trivial
  isRoomy_shrink _ _ _ := trivial
  exists_smoothing {l v} S h _ hS := by
    obtain ⟨W, hW, hWQ, h₀, h₁, hr, hS'⟩ := exists_markedSmoothing_of_open hG hQ S v h.1 h.2.1
      h.2.2 fun j hj m f hf ↦ (hS j hj m f hf).1.1.2
    exact ⟨W, ⟨hW, hWQ, hr⟩, h₀,
      ⟨⟨⟨hW.isTangFamily.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, h₁⟩, fun s ↦ hW.good (s, 1)⟩,
        fun _ ↦ hWQ _, hr.comp ⟨fun s ↦ (s, 1), by fun_prop⟩⟩, trivial, hS'⟩

variable (Q) in
/-- A positive rate up to which shrinking keeps the condition on a member. -/
def KeptByShrinking (r : ℝ) (μ : TangMember (markProj π V) K) : Prop :=
  0 < r ∧ ∀ t ∈ Icc (0 : ℝ) 1, Q (μ.shrink (t * r)).base (markValue (μ.shrink (t * r)))

include hG hQ in
/-- Along a family with the condition, the rates up to which shrinking keeps it form an open set
containing small positive rates near each parameter. -/
theorem isOpen_keptByShrinking {P : Type} [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P]
    [WeaklyLocallyCompactSpace P] [LocallyPathConnectedSpace P]
    {v : P → TangMember (markProj π V) K} (hv : IsMarkedFamily G v) :
    IsOpen ({z | KeptByShrinking Q z.2 (v z.1)} : Set (P × ℝ)) ∧
      ∀ s, Q (v s).base (markValue (v s)) → ∀ᶠ z in 𝓝 (s, (0 : ℝ)), 0 < z.2 →
        KeptByShrinking Q z.2 (v z.1) := by
  let w : P × ℝ × ℝ → TangMember (markProj π V) K := fun q ↦ (v q.1).shrink (q.2.2 * q.2.1)
  have hw : IsMarkedFamily G w := isMarkedFamily_iff.2 ((markedModel G hG π K).isFamily_shrink
    ((markedModel G hG π K).isFamily_comp (isMarkedFamily_iff.1 hv) ⟨Prod.fst, continuous_fst⟩)
    ⟨fun q : P × ℝ × ℝ ↦ q.2.2 * q.2.1, by fun_prop⟩)
  let e : C((P × ℝ) × ℝ, P × ℝ × ℝ) := ⟨fun q ↦ (q.1.1, q.1.2, q.2), by fun_prop⟩
  have ho : IsOpen (e ⁻¹' {q | Q (w q).base (markValue (w q))}) :=
    (hQ hw).preimage e.continuous
  have hall : ∀ z : P × ℝ, (∀ t ∈ Icc (0 : ℝ) 1, (z, t) ∈ e ⁻¹' {q | Q (w q).base
      (markValue (w q))}) → ∀ᶠ z' in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
        Q ((v z'.1).shrink (t * z'.2)).base (markValue ((v z'.1).shrink (t * z'.2))) :=
    fun z h ↦ isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦
      ho.mem_nhds (h t ht)
  refine ⟨isOpen_iff_mem_nhds.2 fun z hz ↦ ?_, fun s hs ↦ ?_⟩
  · filter_upwards [hall z hz.2, (isOpen_lt continuous_const continuous_snd).mem_nhds hz.1]
      with z' h₁ h₂
    exact ⟨h₂, h₁⟩
  · refine (hall (s, 0) fun t _ ↦ ?_).mono fun z' h h₂ ↦ ⟨h₂, h⟩
    change Q ((v s).shrink (t * 0)).base (markValue ((v s).shrink (t * 0)))
    rwa [mul_zero, TangMember.shrink_of_nonpos le_rfl]

/-- Rates up to which shrinking keeps the condition form a convex set. -/
theorem convex_keptByShrinking (μ : TangMember (markProj π V) K) :
    Convex ℝ {r | KeptByShrinking Q r μ} := by
  intro a ha b hb x y hx hy hxy
  wlog h : a ≤ b generalizing a b x y
  · rw [add_comm]
    exact this hb ha hy hx (by rwa [add_comm]) (le_of_not_ge h)
  have hpos : 0 < x • a + y • b := by
    have := mul_le_mul_of_nonneg_left h hy
    have e : (x + y) * a = a := by rw [hxy, one_mul]
    simp only [smul_eq_mul]
    nlinarith [ha.1]
  refine ⟨hpos, fun t ht ↦ ?_⟩
  have hle : x • a + y • b ≤ b := by
    have := mul_le_mul_of_nonneg_left h hx
    have e : (x + y) * b = b := by rw [hxy, one_mul]
    simp only [smul_eq_mul]
    nlinarith
  have hmem : t * ((x • a + y • b) / b) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 (div_nonneg hpos.le hb.1.le),
      mul_le_one₀ ht.2 (div_nonneg hpos.le hb.1.le) ((div_le_one hb.1).2 hle)⟩
  have h' := hb.2 _ hmem
  rwa [show t * ((x • a + y • b) / b) * b = t * (x • a + y • b) by
    field_simp [hb.1.ne']] at h'

variable (π K) in
/-- The roomy continuous families among those with a condition. -/
def roomyCont (Q' : TangMember (markProj π V) K → Prop) :
    (pointwiseSub (markedModel G hG π K) Q' : SSet.{0}).Subcomplex where
  obj _ := {v | IsRoomyFamily fun s ↦ (v.1.1 s).base}
  map f _ hv := hv.comp (Canon.TopologicalSimplex.map f.unop)

/-- The continuous families of the model are the roomy ones with the condition. -/
def roomyContIso : (roomyOpenModel hG hQ).cont ≅
    (roomyCont π K hG fun μ ↦ Q μ.base (markValue μ) : SSet.{0}) where
  hom :=
    { app := fun _ ↦ ↾fun v ↦ ⟨⟨⟨v.1, isMarkedFamily_iff.1 v.2.1⟩, v.2.2.1⟩, v.2.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun v ↦ ⟨v.1.1.1, isMarkedFamily_iff.2 v.1.1.2, v.1.2, v.2⟩
      naturality := fun _ _ _ ↦ rfl }

include hQ in
/-- **Continuous families with an open condition deform to roomy ones.** -/
theorem isWeakEquivalence_roomyCont_ι :
    Canon.IsWeakEquivalence (roomyCont π K hG fun μ ↦ Q μ.base (markValue μ)).ι := by
  classical
  let F := markedModel G hG π K
  let Q' : F.Member → Prop := fun μ ↦ Q μ.base (markValue μ)
  let T : SSet.{0} := pointwiseSub F Q'
  let A : T.Subcomplex := roomyCont π K hG fun μ ↦ Q μ.base (markValue μ)
  let P : Local.Pullbacks T :=
    { pull := fun u v ↦ ⟨(contPullbacks F).pull u v.1, fun s ↦ v.2 (u s)⟩
      pull_map := fun _ _ ↦ rfl
      pull_pull := fun _ _ _ ↦ rfl }
  have : SSet.KanComplex T := kanComplex_pointwiseSub F Q'
  let M := roomyOpenModel hG hQ
  let e : M.cont ≅ (A : SSet.{0}) := roomyContIso hG hQ
  have : SSet.KanComplex M.cont := M.kanComplex_cont
  have : SSet.KanComplex (A : SSet.{0}) := Canon.kanComplex_of_iso e
  refine P.isWeakEquivalence_ι_of_deformations A fun {l} x hx ↦ ?_
  have : LocallyPathConnectedSpace (Canon.TopologicalSimplex l) :=
    (convex_stdSimplex ℝ (Fin (l + 1))).locallyPathConnectedSpace
  have hv : IsMarkedFamily G x.1.1 := isMarkedFamily_iff.2 x.1.2
  -- one small rate for the whole family
  obtain ⟨c, hc⟩ : ∃ c, ∀ s, KeptByShrinking Q c (x.1.1 s) := by
    have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set (Canon.TopologicalSimplex l)),
        0 < r → KeptByShrinking Q r (x.1.1 s) :=
      isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦
        (continuous_swap.tendsto ((0 : ℝ), s)).eventually
          ((isOpen_keptByShrinking hG hQ hv).2 s (x.2 s))
    obtain ⟨r, hr, hr'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, fun s ↦ hr s trivial hr'⟩
  let u : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l) → T _⦋a⦌ :=
    fun w ↦ ⟨⟨fun p ↦ (x.1.1 (w p).2).shrink ((w p).1 * c),
      F.isFamily_shrink (F.isFamily_comp x.1.2 ⟨fun p ↦ (w p).2, by fun_prop⟩)
        ⟨fun p ↦ (w p).1 * c, by fun_prop⟩⟩, fun p ↦ (hc (w p).2).2 _ (w p).1.2⟩
  refine ⟨u, fun _ _ ↦ rfl, fun φ ↦ Subtype.ext (Subtype.ext (funext fun p ↦ ?_)),
    fun {a} w hw ↦ ?_⟩
  · change (x.1.1 (φ p)).shrink (((0 : I) : ℝ) * c) = x.1.1 (φ p)
    rw [Icc.coe_zero, zero_mul]
    exact TangMember.shrink_of_nonpos le_rfl _
  -- at the end and over the boundary the shrunk members are roomy
  let C : Option (Fin (l + 1)) → Set (Canon.TopologicalSimplex a) := fun o ↦
    o.elim {p | (w p).1 = 1} fun j ↦ {p | (w p).2.1 j = 0}
  have hC : ∀ o, IsClosed (C o) := by
    rintro (_ | j)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp (by fun_prop)))
        continuous_const
  refine IsRoomyFamily.of_closedCover C hC (fun p ↦ (hw p).elim (fun h ↦ ⟨none, h⟩)
    fun ⟨j, hj⟩ ↦ ⟨some j, hj⟩) ?_
  rintro (_ | j)
  · change IsRoomyFamily fun p : C none ↦
      ((x.1.1 (w p.1).2).base.shrink (((w p.1).1 : ℝ) * c))
    exact isRoomyFamily_shrink_of_pos
      (hv.comp ⟨fun p : C none ↦ (w p.1).2, by fun_prop⟩).isTangFamily.isMemberFamily
      ⟨fun p : C none ↦ ((w p.1).1 : ℝ) * c, by fun_prop⟩ fun p ↦ by
        change 0 < ((w p.1).1 : ℝ) * c
        rw [show (w p.1).1 = 1 from p.2, Icc.coe_one, one_mul]
        exact (hc (w p.1).2).1
  · let q : C(C (some j), Canon.TopologicalSimplex l) := ⟨fun p ↦ (w p.1).2, by fun_prop⟩
    suffices hr : IsRoomyFamily fun p ↦ (x.1.1 (q p)).base from
      IsMemberFamily.isRoomyFamily_shrink (hv.comp q).isTangFamily.isMemberFamily hr
        fun p ↦ ((w p.1).1 : ℝ) * c
    cases l with
    | zero =>
      have hempty : ∀ p : C (some j), False := fun p ↦ by
        have h₁ := (q p).2.2
        rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 j] at h₁
        exact zero_ne_one ((show (q p).1 j = 0 from p.2).symm.trans h₁)
      exact ⟨fun p ↦ (hempty p).elim, fun p ↦ (hempty p).elim⟩
    | succ l =>
      let f := Canon.TopologicalSimplex.map (SimplexCategory.δ (n := l) j)
      have hf : Topology.IsEmbedding f := (Continuous.isClosedEmbedding f.continuous
        (Canon.TopologicalSimplex.map_δ_injective j)).isEmbedding
      have hq : ∀ p, q p ∈ range f := fun p ↦
        Canon.TopologicalSimplex.exists_map_δ_eq j (q p) p.2
      let r : C(C (some j), range f) := ⟨fun p ↦ ⟨q p, hq p⟩, q.continuous.subtype_mk hq⟩
      let ψ : C(C (some j), Canon.TopologicalSimplex l) :=
        ⟨fun p ↦ hf.toHomeomorph.symm (r p), hf.toHomeomorph.symm.continuous.comp r.continuous⟩
      have hψ : ∀ p, f (ψ p) = q p := fun p ↦
        congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply (r p))
      have h : IsRoomyFamily fun p ↦ (x.1.1 (f (ψ p))).base :=
        IsRoomyFamily.comp (hx (SimplexCategory.δ j) fun hs ↦
          (hs j).elim fun i hi ↦ Fin.succAbove_ne j i hi) ψ
      simpa only [hψ] using h

/-- The rates for the smooth families with an open condition. -/
def openMargins : SmoothMargins
    (smoothPointwiseSub (markedModel G hG π K) fun μ ↦ Q μ.base (markValue μ) : SSet.{0}) ℝ where
  Allows _ v s r := KeptByShrinking Q r (v.1.1 s)
  map_iff _ _ _ _ _ _ := Iff.rfl
  isOpen := fun L v ↦ by
    have : LocallyCompactSpace (ExtSimplex L.unop.len) :=
      (ExtSimplex.chart L.unop.len).isClosedEmbedding.locallyCompactSpace
    have : LocallyPathConnectedSpace (ExtSimplex L.unop.len) :=
      (ExtSimplex.chart L.unop.len).isOpenEmbedding.locallyPathConnectedSpace
    exact (isOpen_keptByShrinking hG hQ
      (isMarkedFamily_iff.2 ((markedModel G hG π K).isFamily_of_isSmooth v.1.2))).1
  convex _ _ _ := convex_keptByShrinking _
  exists_allows := fun L v s ↦ by
    have : LocallyCompactSpace (ExtSimplex L.unop.len) :=
      (ExtSimplex.chart L.unop.len).isClosedEmbedding.locallyCompactSpace
    have : LocallyPathConnectedSpace (ExtSimplex L.unop.len) :=
      (ExtSimplex.chart L.unop.len).isOpenEmbedding.locallyPathConnectedSpace
    have hv : IsMarkedFamily G v.1.1 :=
      isMarkedFamily_iff.2 ((markedModel G hG π K).isFamily_of_isSmooth v.1.2)
    have h : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → KeptByShrinking Q r (v.1.1 s) :=
      ((Continuous.prodMk_right s).tendsto (0 : ℝ)).eventually
        ((isOpen_keptByShrinking hG hQ hv).2 s (v.2 s))
    obtain ⟨r, hr, hr'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr hr'⟩

/-- The share of the rate reached at a point of a homotopy. -/
def rateShare {L : SimplexCategoryᵒᵖ} (φ : (Δ[1] : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) : ℝ :=
  Real.smoothTransition (ExtSimplex.affine (FamilyModel.edgeValue ![0, 1] φ) s)

include hG in
/-- A smooth family shrunk along a smooth rate is smooth. -/
theorem isSmooth_shrink_of_isSmooth {l : ℕ} {v : ExtSimplex l → TangMember (markProj π V) K}
    (hv : (markedModel G hG π K).IsSmooth v) {θ : ExtSimplex l → ℝ}
    (hθ : ExtSimplex.IsSmooth θ) :
    (markedModel G hG π K).IsSmooth fun s ↦ (v s).shrink (θ s) := by
  obtain ⟨⟨hfam, p, hp⟩, hgood⟩ := hv
  obtain ⟨q, hq⟩ := exists_shrink_of_isSmooth p hθ
  exact ⟨⟨hfam.shrink ⟨θ, continuous_of_isSmooth hθ⟩, q,
    hq.trans (funext fun s ↦ by rw [congrFun hp s]; rfl)⟩,
    ((markedModel G hG π K).isFamily_shrink ⟨hfam, hgood⟩ ⟨θ, continuous_of_isSmooth hθ⟩).2⟩

/-- Roomy smooth families with the condition among all smooth ones with it. -/
def ofRoomySmooth : (roomyOpenModel hG hQ).smooth ⟶
    (smoothPointwiseSub (markedModel G hG π K) fun μ ↦ Q μ.base (markValue μ) : SSet.{0}) where
  app _ := ↾fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2.1⟩
  naturality _ _ _ := rfl

include hQ in
/-- **Smooth families with an open condition deform to roomy ones.** -/
theorem isWeakEquivalence_ofRoomySmooth :
    Canon.IsWeakEquivalence (ofRoomySmooth hG hQ) := by
  let F := markedModel G hG π K
  let S : SSet.{0} := smoothPointwiseSub F fun μ ↦ Q μ.base (markValue μ)
  let M := roomyOpenModel hG hQ
  let a : M.smooth ⟶ S := ofRoomySmooth hG hQ
  let R : SmoothMargins S ℝ := openMargins hG hQ
  let R' : SmoothMargins M.smooth ℝ :=
    { Allows := fun L v s r ↦ R.Allows (a.app L v) s r
      map_iff := fun _ _ f v s r ↦ R.map_iff f (a.app _ v) s r
      isOpen := fun L v ↦ R.isOpen (a.app L v)
      convex := fun L v s ↦ R.convex (a.app L v) s
      exists_allows := fun L v s ↦ R.exists_allows (a.app L v) s }
  let h : R'.marked ⟶ R.marked :=
    { app := fun L ↦ ↾fun z ↦ ⟨(a.app L z.1.1, z.1.2), z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  let g : R.marked ⟶ M.smooth :=
    { app := fun L ↦ ↾fun z ↦ ⟨fun s ↦ (z.1.1.1.1 s).shrink (z.1.2 s),
        isSmooth_shrink_of_isSmooth hG z.1.1.1.2 z.2.1,
        fun s ↦ by simpa only [one_mul] using (z.2.2 s).2 1 (right_mem_Icc.2 zero_le_one),
        isRoomyFamily_shrink_of_pos
          (F.isFamily_of_isSmooth z.1.1.1.2).1.isMemberFamily
          ⟨z.1.2, continuous_of_isSmooth z.2.1⟩ fun s ↦ (z.2.2 s).1⟩
      naturality := fun _ _ _ ↦ rfl }
  have hshare : ∀ {L : SimplexCategoryᵒᵖ} (φ : (Δ[1] : SSet.{0}).obj L),
      ExtSimplex.IsSmooth (rateShare φ) ∧ ∀ s, rateShare φ s ∈ Icc (0 : ℝ) 1 :=
    fun φ ↦ ⟨(ExtSimplex.isSmooth_affine _).comp_contDiff Real.smoothTransition.contDiff,
      fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  have hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (φ : (Δ[1] : SSet.{0}).obj L)
      (s : ExtSimplex L'.unop.len), rateShare ((Δ[1] : SSet.{0}).map f φ) s =
        rateShare φ (ExtSimplex.map f.unop.toOrderHom s) := fun f φ s ↦
    congrArg Real.smoothTransition (ExtSimplex.affine_map f.unop.toOrderHom
      (FamilyModel.edgeValue ![0, 1] φ) s).symm
  -- shrinking little by little in both
  let H : R.marked ⊗ Δ[1] ⟶ S :=
    { app := fun L ↦ ↾fun z ↦ ⟨⟨fun s ↦ (z.1.1.1.1.1 s).shrink (rateShare z.2 s * z.1.1.2 s),
        isSmooth_shrink_of_isSmooth hG z.1.1.1.1.2 ((hshare z.2).1.mul z.1.2.1)⟩,
        fun s ↦ (z.1.2.2 s).2 _ ((hshare z.2).2 s)⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext <| Subtype.ext <| funext fun s ↦ by
          exact congrArg (fun t ↦ TangMember.shrink (t * z.1.1.2 _) (z.1.1.1.1.1 _))
            (hnat f z.2 s) }
  let H' : R'.marked ⊗ Δ[1] ⟶ M.smooth :=
    { app := fun L ↦ ↾fun z ↦ ⟨fun s ↦ (z.1.1.1.1 s).shrink (rateShare z.2 s * z.1.1.2 s),
        isSmooth_shrink_of_isSmooth hG z.1.1.1.2.1 ((hshare z.2).1.mul z.1.2.1),
        fun s ↦ (z.1.2.2 s).2 _ ((hshare z.2).2 s),
        IsMemberFamily.isRoomyFamily_shrink
          (F.isFamily_of_isSmooth z.1.1.1.2.1).1.isMemberFamily z.1.1.1.2.2.2 _⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext <| funext fun s ↦ by
          exact congrArg (fun t ↦ TangMember.shrink (t * z.1.1.2 _) (z.1.1.1.1 _))
            (hnat f z.2 s) }
  have h0 : ∀ {L : SimplexCategoryᵒᵖ} (i : Fin 2) (φ : (Δ[1] : SSet.{0}).obj L)
      (_ : ∀ t, SSet.stdSimplex.asOrderHom φ t = i) (s : ExtSimplex L.unop.len),
      rateShare φ s = (i : ℝ) := fun i φ hφ s ↦ by
    have : FamilyModel.edgeValue ![(0 : ℝ), 1] φ = fun _ ↦ (i : ℝ) := funext fun t ↦ by
      change ![(0 : ℝ), 1] (SSet.stdSimplex.asOrderHom φ t) = _
      rw [hφ t]
      fin_cases i <;> simp
    simp only [rateShare, this, ExtSimplex.affine, ← Finset.sum_mul, s.2, one_mul]
    fin_cases i <;> simp
  have hga : Canon.IsWeakEquivalence (g ≫ a) := by
    refine R.isWeakEquivalence_proj.congr_isHomotopic (.of_homotopy H ?_ ?_)
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext <| Subtype.ext <| funext fun s ↦ ?_
      change (z.1.1.1.1 s).shrink (rateShare _ s * z.1.2 s) = z.1.1.1.1 s
      rw [h0 0 _ (fun _ ↦ rfl), Fin.val_zero, Nat.cast_zero, zero_mul]
      exact TangMember.shrink_of_nonpos le_rfl _
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext <| Subtype.ext <| funext fun s ↦ ?_
      change (z.1.1.1.1 s).shrink (rateShare _ s * z.1.2 s) = (z.1.1.1.1 s).shrink (z.1.2 s)
      rw [h0 1 _ (fun _ ↦ rfl), Fin.val_one, Nat.cast_one, one_mul]
  have hhg : Canon.IsWeakEquivalence (h ≫ g) := by
    refine R'.isWeakEquivalence_proj.congr_isHomotopic (.of_homotopy H' ?_ ?_)
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext <| funext fun s ↦ ?_
      change (z.1.1.1 s).shrink (rateShare _ s * z.1.2 s) = z.1.1.1 s
      rw [h0 0 _ (fun _ ↦ rfl), Fin.val_zero, Nat.cast_zero, zero_mul]
      exact TangMember.shrink_of_nonpos le_rfl _
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext <| funext fun s ↦ ?_
      change (z.1.1.1 s).shrink (rateShare _ s * z.1.2 s) = (z.1.1.1 s).shrink (z.1.2 s)
      rw [h0 1 _ (fun _ ↦ rfl), Fin.val_one, Nat.cast_one, one_mul]
  have hh := Canon.IsWeakEquivalence.of_comp_comp hhg hga
  exact (Canon.IsWeakEquivalence.comp_iff_right
    ((Canon.IsWeakEquivalence.comp_iff_right hh).1 hhg)).1 hga

include hQ in
/-- **Smooth families with an open condition on members model the continuous ones.** -/
theorem isWeakEquivalence_restrictPointwise_of_isOpenMemberCondition :
    Canon.IsWeakEquivalence
      (restrictPointwise (markedModel G hG π K) fun μ ↦ Q μ.base (markValue μ)) := by
  let M := roomyOpenModel hG hQ
  let A := roomyCont π K hG fun μ ↦ Q μ.base (markValue μ)
  let e : M.cont ≅ (A : SSet.{0}) := roomyContIso hG hQ
  have := Iso.isIso_hom e
  have hsq : ofRoomySmooth hG hQ ≫
      restrictPointwise (markedModel G hG π K) (fun μ ↦ Q μ.base (markValue μ)) =
        M.restrict ≫ e.hom ≫ A.ι :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  refine (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_ofRoomySmooth hG hQ)).1 ?_
  rw [hsq]
  exact M.isWeakEquivalence_restrict.comp
    ((Canon.IsWeakEquivalence.of_isIso e.hom).comp (isWeakEquivalence_roomyCont_ι hG hQ))

end TangleGeneral.Continuous
