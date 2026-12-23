import Canon.Skein.Stated.Comodule
import Canon.Skein.Stated.Splitting.Sanity
import Canon.Lemmas.ComplementaryLemmas.AnnulusTwist

/-!
# Tests of the coactions at a boundary edge

The identification of a surface with what is left of it when a bigon is cut out is the identity
away from the edge. On the annulus a push of an arc into the surface is of this kind, and a full
twist is not. For the bigon the coactions at its two edges are the coproduct.
-/

namespace ComplementaryLemmas.EdgeCoactionSanity

noncomputable section

open Set unitInterval

/-! ### Maps that move points near an arc only -/

section Homotopy

variable {F : Type*} [TopologicalSpace F]

/-- The point at the time `t` of the segment from `a` to `b`. -/
def segment (t a b : I) : I :=
  ⟨(1 - (t : ℝ)) * a + t * b, by
    have h := mul_nonneg (sub_nonneg.2 t.2.2) a.2.1
    have h' := mul_nonneg t.2.1 b.2.1
    have k := mul_le_mul_of_nonneg_left a.2.2 (sub_nonneg.2 t.2.2)
    have k' := mul_le_mul_of_nonneg_left b.2.2 t.2.1
    constructor <;> linarith⟩

theorem continuous_segment : Continuous fun p : I × I × I => segment p.1 p.2.1 p.2.2 :=
  Continuous.subtype_mk (by fun_prop) _

theorem segment_self (t a : I) : segment t a a = a := Subtype.ext (by simp only [segment]; ring)

theorem segment_zero (a b : I) : segment 0 a b = a := Subtype.ext (by simp [segment])

theorem segment_one (a b : I) : segment 1 a b = b := Subtype.ext (by simp [segment])

/-- An embedding that moves points near an arc only can be deformed to the identity without moving
any of its fixed points. So it winds no path between two fixed points round the surface. -/
theorem homotopicRel_of_isSupportedNear [T2Space F] {e : C(I, F)} {f : C(F, F)}
    (h : IsSupportedNear e f) (hf : Function.Injective f) :
    f.HomotopicRel (ContinuousMap.id F) {x | f x = x} := by
  classical
  obtain ⟨D, hD, -, hfix⟩ := h
  have hmaps : ∀ x ∈ range D, f x ∈ range D := fun x hx => by
    by_contra hn
    exact hn ((hf (hfix _ hn)).symm ▸ hx)
  let E : I × I ≃ₜ range D := (D.continuous.isClosedEmbedding hD).isEmbedding.toHomeomorph
  have hE : ∀ y, D (E.symm y) = y := fun y => congrArg Subtype.val (E.apply_symm_apply y)
  let move : I × range D → F := fun p =>
    D (segment p.1 (E.symm ⟨f p.2, hmaps _ p.2.2⟩).1 (E.symm p.2).1,
      segment p.1 (E.symm ⟨f p.2, hmaps _ p.2.2⟩).2 (E.symm p.2).2)
  have hmove : Continuous move := by
    have h1 : Continuous fun p : I × range D => E.symm ⟨f p.2, hmaps _ p.2.2⟩ :=
      E.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    have h2 : Continuous fun p : I × range D => E.symm p.2 := E.symm.continuous.comp continuous_snd
    exact D.continuous.comp ((continuous_segment.comp
      (continuous_fst.prodMk (h1.fst.prodMk h2.fst))).prodMk (continuous_segment.comp
        (continuous_fst.prodMk (h1.snd.prodMk h2.snd))))
  have hself : ∀ t (x : range D), f x = x → move (t, x) = x := fun t x hx => by
    have : (⟨f x, hmaps _ x.2⟩ : range D) = x := Subtype.ext hx
    simp only [move, this, segment_self]
    exact hE x
  let H : I × F → F := fun p => if hp : p.2 ∈ range D then move (p.1, ⟨p.2, hp⟩) else p.2
  have hH : ∀ t x, f x = x → H (t, x) = x := fun t x hx => by
    by_cases hp : x ∈ range D
    · exact (dif_pos hp).trans (hself t ⟨x, hp⟩ hx)
    · exact dif_neg hp
  have hcont : Continuous H := by
    have hK : IsClosed (range D) := (isCompact_range D.continuous).isClosed
    have hfixed : IsClosed {x | f x = x} := isClosed_eq f.continuous continuous_id
    rw [← continuousOn_univ, show (univ : Set (I × F)) =
      Prod.snd ⁻¹' range D ∪ Prod.snd ⁻¹' {x | f x = x} from (eq_univ_of_forall fun p => by
        by_cases hp : p.2 ∈ range D
        exacts [Or.inl hp, Or.inr (hfix _ hp)]).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hK.preimage continuous_snd)
      (hfixed.preimage continuous_snd)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hmove.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun p => p.2))).congr
          fun p => ?_
      exact (show H p.1 = move (p.1.1, ⟨p.1.2, p.2⟩) from dif_pos p.2).symm
    · exact continuousOn_snd.congr fun p hp => hH p.1 p.2 hp
  refine ⟨⟨⟨⟨H, hcont⟩, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
  · by_cases hp : x ∈ range D
    · refine (dif_pos hp).trans ?_
      simp only [move, segment_zero]
      exact hE ⟨f x, hmaps x hp⟩
    · exact (dif_neg hp).trans (hfix x hp).symm
  · by_cases hp : x ∈ range D
    · refine (dif_pos hp).trans ?_
      simp only [move, segment_one]
      exact hE ⟨x, hp⟩
    · exact dif_neg hp
  · exact (hH t x hx).trans (Eq.symm hx)

end Homotopy

/-! ### Maps of the annulus -/

section Annulus

open Annulus

/-- Example. The push moves points near the arc only; and it moves the whole arc off the boundary,
so that a bigon is left over. -/
theorem isSupportedNear_push : IsSupportedNear outerArc push ∧ ∀ t, (push (outerArc t)).2 < 1 := by
  refine ⟨⟨sector, injective_sector, ?_, fun x hx => ?_⟩, fun t => ?_⟩
  · have ho : IsOpen {x : UnitAddCircle × I | ‖x.1‖ < 1 / 4} :=
      isOpen_lt (by fun_prop) continuous_const
    rintro _ ⟨t, rfl⟩
    exact interior_maximal (fun x hx => mem_range_sector (le_of_lt hx)) ho (norm_outerArc_lt t)
  · have h : depth x.1 = 0 := max_eq_left (by
      by_contra hn
      exact hx (mem_range_sector (by linarith)))
    exact Prod.ext rfl (Subtype.ext (by simp [push, h]))
  · have h : 0 < depth (outerArc t).1 := lt_max_of_lt_right (by linarith [norm_outerArc_lt t])
    show (1 - depth (outerArc t).1) * (1 : ℝ) < 1
    linarith

/-- Non-example. A full twist of the annulus, followed by the push, moves more than a square: it
moves a whole circle. -/
theorem not_isSupportedNear_twist : ¬IsSupportedNear outerArc (push.comp twist) := by
  rintro ⟨D, hD, -, h⟩
  refine not_subset_range hD fun z => ?_
  by_contra hz
  have h1 : z + ((1 / 2 : ℝ) : UnitAddCircle) = z :=
    congrArg (fun x : UnitAddCircle × I => x.1) (h _ hz)
  rw [add_eq_left, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by constructor <;> rw [hn] <;> norm_num
  norm_cast at h2
  omega

end Annulus

/-! ### The coactions of any surface -/

section Surface

open Kauffman
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace H F₀]
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {R : Type*}
  [CommRing R] {ω : Rˣ} {B : ArcMarkedSurface 𝓝 F₀}
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F₀] [SecondCountableTopology F₀]
  {oB : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F₀ × Icc (-1 : ℝ) 1)} {e : S.Edge} {bL bR : B.Edge}

open Classical in
/-- The point of `X` that is glued to the point `y` of `Y`, if there is one, when the arc `b` of `Y`
is glued to the reverse of the arc `a` of `X`. -/
def partner {X Y : Type*} (a : I → X) (b : I → Y) (y : Y) : Option X :=
  if h : ∃ t, b t = y then some (a (σ h.choose)) else none

theorem partner_apply {X Y : Type*} (a : I → X) {b : I → Y} (hb : Function.Injective b) (t : I) :
    partner a b (b t) = some (a (σ t)) := by
  have h : ∃ t', b t' = b t := ⟨t, rfl⟩
  exact (dif_pos h).trans (congrArg (fun t => some (a (σ t))) (hb h.choose_spec))

theorem eq_of_eqvGen {Z W : Type*} {r : Z → Z → Prop} (f : Z → W)
    (hf : ∀ u v, r u v → f u = f v) {u v : Z} (h : Relation.EqvGen r u v) : f u = f v :=
  congrArg (Quot.lift f hf) (Quot.eqvGen_sound h)

/-- The identification of `S` with what is left of `S` can be deformed to the identity while the
other edges are kept in place. So no arc between two of them is wound round the surface. -/
theorem rightEdgeCoaction_homotopicRel {π : C(F ⊕ F₀, F)}
    (Δ : RightEdgeCoaction S o R ω B oB e bL bR π) :
    (π.comp ⟨Sum.inl, continuous_inl⟩).HomotopicRel (ContinuousMap.id F)
      {x | ∃ c ≠ e, x ∈ range (S.edge c)} := by
  have := S.t2Space
  have hB : Function.Injective (B.edge bL) := fun t t' h =>
    congrArg Prod.snd (B.injective (a₁ := (bL, t)) (a₂ := (bL, t')) h)
  obtain ⟨h⟩ := homotopicRel_of_isSupportedNear Δ.isSupportedNear fun x y hxy =>
    Option.some_injective F (eq_of_eqvGen (Sum.elim some (partner (S.edge e) (B.edge bL))) (by
      rintro _ _ ⟨-, t, rfl, rfl⟩
      exact (congrArg (fun t => some (S.edge e t)) (symm_symm t).symm).trans
        (partner_apply (S.edge e) hB (σ t)).symm) ((Δ.gluing.isGluing.2.2.1 _ _).1 hxy))
  refine ⟨⟨h.toHomotopy, fun t x hx => h.prop' t x ?_⟩⟩
  obtain ⟨c, hc, u, rfl⟩ := hx
  exact Δ.edge_eq.2 c hc u

/-- The same for the coaction on the left. -/
theorem leftEdgeCoaction_homotopicRel {π : C(F₀ ⊕ F, F)}
    (Δ : LeftEdgeCoaction S o R ω B oB e bL bR π) :
    (π.comp ⟨Sum.inr, continuous_inr⟩).HomotopicRel (ContinuousMap.id F)
      {x | ∃ c ≠ e, x ∈ range (S.edge c)} := by
  have := S.t2Space
  have hB : Function.Injective (B.edge bR) := fun t t' h =>
    congrArg Prod.snd (B.injective (a₁ := (bR, t)) (a₂ := (bR, t')) h)
  obtain ⟨h⟩ := homotopicRel_of_isSupportedNear Δ.isSupportedNear fun x y hxy =>
    Option.some_injective F (eq_of_eqvGen (Sum.elim (partner (S.edge e) (B.edge bR)) some) (by
      rintro _ _ ⟨-, t, rfl, rfl⟩
      exact partner_apply (S.edge e) hB t) ((Δ.gluing.isGluing.2.2.1 _ _).1 hxy))
  refine ⟨⟨h.toHomotopy, fun t x hx => h.prop' t x ?_⟩⟩
  obtain ⟨c, hc, u, rfl⟩ := hx
  exact Δ.edge_eq.2 c hc u

end Surface

/-! ### The coactions of the bigon -/

section Bigon

open GluedBigons ThickenedOrientation Kauffman SquareEdgeChart
open scoped TensorProduct

attribute [local instance] fact_finrank fact_finrank_thick

/-- The bigon is itself a square round each of its edges, so nothing is asked of its maps. -/
theorem isSupportedNear_bigon (b : Bool) (f : C(Square, Square)) : IsSupportedNear (side b) f := by
  have hm : ∀ t : I, 2 * (t : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  let D : C(I × I, Square) := ⟨fun p => (⟨2 * p.1 - 1, hm p.1⟩, ⟨2 * p.2 - 1, hm p.2⟩),
    (Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk (by fun_prop) _)⟩
  have hD : range D = univ := eq_univ_of_forall fun w =>
    ⟨(⟨(w.1 + 1) / 2, by linarith [w.1.2.1], by linarith [w.1.2.2]⟩,
      ⟨(w.2 + 1) / 2, by linarith [w.2.2.1], by linarith [w.2.2.2]⟩),
      Prod.ext (Subtype.ext (by show 2 * (((w.1 : ℝ) + 1) / 2) - 1 = w.1; ring))
        (Subtype.ext (by show 2 * (((w.2 : ℝ) + 1) / 2) - 1 = w.2; ring))⟩
  refine ⟨D, fun p q h => ?_, by simp [hD], fun x hx => absurd (hD ▸ mem_univ x) hx⟩
  have h1 : 2 * (p.1 : ℝ) - 1 = 2 * q.1 - 1 := congrArg (fun w : Square => (w.1 : ℝ)) h
  have h2 : 2 * (p.2 : ℝ) - 1 = 2 * q.2 - 1 := congrArg (fun w : Square => (w.2 : ℝ)) h
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- Example. The splitting of the bigon into two bigons is the coaction at its upper edge, and the
coaction at its lower edge. -/
theorem nonempty_edgeCoaction (d : SplitGluing R ω bigon squareOrientation bigon bigon
    squareOrientation squareOrientation true false proj) :
    Nonempty (RightEdgeCoaction bigon squareOrientation R ω bigon squareOrientation true false true
      proj) ∧
    Nonempty (LeftEdgeCoaction bigon squareOrientation R ω bigon squareOrientation false false true
      proj) := by
  refine ⟨⟨⟨d, ⟨isBigon_bigon, nofun⟩, ⟨half_side true, fun c hc t => ?_⟩,
    isSupportedNear_bigon true _⟩⟩, ⟨⟨d, ⟨isBigon_bigon, nofun⟩,
      ⟨half_side false, fun c hc t => ?_⟩, isSupportedNear_bigon false _⟩⟩⟩
  · cases c
    exacts [half_side false t, absurd rfl hc]
  · cases c
    exacts [absurd rfl hc, half_side true t]

/-- Value. The coaction at the upper edge of the bigon is the coproduct: the generator `α^{ij}` goes
to the sum of `α^{ik} ⊗ α^{kj}` over the two states `k`. -/
theorem rightEdgeCoaction_arcClass (Δ : RightEdgeCoaction bigon squareOrientation R ω bigon
    squareOrientation true false true proj) (i j : ℤˣ) :
    Δ.toLinearMap (StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) i j) =
      ∑ k : ℤˣ, StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) i k ⊗ₜ[R]
        StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) k j :=
  GluedBigonsSanity.splitGluing_arcClass Δ.toSplitGluing i j

/-- Value. So is the coaction at the lower edge. -/
theorem leftEdgeCoaction_arcClass (Δ : LeftEdgeCoaction bigon squareOrientation R ω bigon
    squareOrientation false false true proj) (i j : ℤˣ) :
    Δ.toLinearMap (StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) i j) =
      ∑ k : ℤˣ, StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) i k ⊗ₜ[R]
        StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) k j :=
  GluedBigonsSanity.splitGluing_arcClass Δ.toSplitGluing i j

end Bigon

end

end ComplementaryLemmas.EdgeCoactionSanity
