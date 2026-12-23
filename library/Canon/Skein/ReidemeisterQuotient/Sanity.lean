import Canon.Lemmas.Skein.SoloLink
import Canon.Skein.ReidemeisterQuotient
import Canon.Skein.MulticurveLink.Sanity
import Canon.Skein.MulticurveLinkMoves.Sanity

/-!
# Tests for the Reidemeister quotient

* The algebra `A`: the product of two links is their superposition, the empty link is the unit,
  the two sides of a second, a marked second and a third move are equal, and `A` is the universal
  algebra with these properties.  The class of a link is not zero.
* Muller's construction: if the quotient of the free module on the links by the three moves is an
  algebra under superposition, as he observes, then it is `A`.
* The empty link is a two-sided unit for superposition; superposition is directed, and the
  number of curves adds.
* Two bent strands of the plane are the upper one drawn on top of the lower one, and not the
  lower one on top of the upper one; in `A` their product is the class of two strands which do
  not cross.
* The skein algebra, a quotient algebra of `A`: Muller's relations hold in it, and it is not zero
  when `q + q⁻¹ = 1`.  In the half-plane two arcs which leave one marked point of the boundary
  `q`-commute.
* When every point is marked, the empty link is the only link, and `A` is the ring of
  coefficients.
-/

namespace Skein.ReidemeisterQuotientSanity

open Set
open scoped Manifold ContDiff

open Kauffman.reidemeisterSkeinQuotient MulticurveLink HomotopicMulticurves MoveModels
  MulticurveLinkMovesSanity MulticurveLinkRelationsSanity

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S} {o : Manifold.Orientation I S}
  {R : Type*} [CommRing R]

/-- The class of a link is the image of the generator. -/
theorem mk_eq (X : MulticurveLink I M) : mk o R X =
    RingQuot.mkAlgHom R (Kauffman.superpositionRelations o M R) (.ι R (.mk X)) :=
  (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)

/-- Every class of links is that of a link. -/
theorem exists_mk (c : MulticurveLinkClass I M) :
    ∃ X : MulticurveLink I M, MulticurveLinkClass.mk X = c :=
  Quot.exists_rep c

/-- **The product of `A` is superposition.** -/
theorem mk_mul_mk {X Y Z : MulticurveLink I M} (h : X.IsSuperposition Y Z) :
    mk o R X * mk o R Y = mk o R Z := by
  rw [mk_eq, mk_eq, mk_eq, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inl ⟨X, Y, Z, h, rfl, rfl⟩))

/-- **The unit of `A` is the empty link.** -/
theorem mk_eq_one {X : MulticurveLink I M} (h : X.curves = 0) : mk o R X = 1 := by
  rw [mk_eq, ← map_one (RingQuot.mkAlgHom R (Kauffman.superpositionRelations o M R))]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨X, h, rfl, rfl⟩)

/-- The three moves hold in `A`. -/
theorem mk_eq_of_move {X Y : MulticurveLink I M} (h : X.IsReidemeisterTwo o Y ∨
    X.IsMarkedReidemeisterTwo o Y ∨ X.IsReidemeisterThree o Y) : mk o R X = mk o R Y := by
  rw [mk_eq, mk_eq]
  exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inr ⟨X, Y, h, rfl, rfl⟩))

/-- **The universal property of `A`.** A function on the classes of links with values in an
algebra extends to a homomorphism from `A`, in one way only, when it turns superpositions into
products, has the value `1` on the empty link and is not changed by the three moves. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra R B] (f : MulticurveLinkClass I M → B)
    (h1 : ∀ X : MulticurveLink I M, X.curves = 0 → f (.mk X) = 1)
    (h2 : ∀ X Y Z : MulticurveLink I M, X.IsSuperposition Y Z →
      f (.mk X) * f (.mk Y) = f (.mk Z))
    (h3 : ∀ X Y : MulticurveLink I M, (X.IsReidemeisterTwo o Y ∨ X.IsMarkedReidemeisterTwo o Y ∨
      X.IsReidemeisterThree o Y) → f (.mk X) = f (.mk Y)) :
    ∃! φ : Kauffman.reidemeisterSkeinQuotient o M R →ₐ[R] B,
      ∀ X : MulticurveLink I M, φ (mk o R X) = f (.mk X) := by
  have hf : ∀ ⦃x y⦄, Kauffman.superpositionRelations o M R x y →
      FreeAlgebra.lift R f x = FreeAlgebra.lift R f y := by
    rintro x y (⟨X, h, rfl, rfl⟩ | ⟨X, Y, Z, h, rfl, rfl⟩ | ⟨X, Y, h, rfl, rfl⟩)
    · rw [FreeAlgebra.lift_ι_apply, map_one, h1 X h]
    · rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        h2 X Y Z h]
    · rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, h3 X Y h]
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, hf⟩, fun X => ?_, fun φ hφ => ?_⟩
  · rw [mk_eq, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun c => ?_))
    obtain ⟨X, rfl⟩ := exists_mk c
    have h := hφ X
    rw [mk_eq] at h
    simpa using h

/-- No class of a link is zero: the links may all be sent to `1`. -/
theorem mk_ne_zero [Nontrivial R] (X : MulticurveLink I M) : mk o R X ≠ 0 := fun h => by
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom (o := o) (R := R) (M := M) (fun _ => (1 : R))
    (fun _ _ => rfl) (fun _ _ _ _ => one_mul 1) fun _ _ _ => rfl
  have h1 := hφ X
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **Muller's construction.** Let `N` be the span of the differences of links related by one of
the three moves.  Muller observes that the quotient `Q` of the free module on the links by `N` is
an algebra under superposition, any two links being homotopic to two links which have one.  If so,
then `A` is `Q`. -/
theorem exists_algEquiv {Q : Type*} [Ring Q] [Algebra R Q]
    (π : (MulticurveLinkClass I M →₀ R) →ₗ[R] Q) (hπ : Function.Surjective π)
    (hN : LinearMap.ker π = Submodule.span R {x | ∃ X Y : MulticurveLink I M,
      (X.IsReidemeisterTwo o Y ∨ X.IsMarkedReidemeisterTwo o Y ∨ X.IsReidemeisterThree o Y) ∧
        x = .single (.mk X) 1 - .single (.mk Y) 1})
    (h1 : ∀ X : MulticurveLink I M, X.curves = 0 → π (.single (.mk X) 1) = 1)
    (h2 : ∀ X Y Z : MulticurveLink I M, X.IsSuperposition Y Z →
      π (.single (.mk X) 1) * π (.single (.mk Y) 1) = π (.single (.mk Z) 1))
    (h3 : ∀ c d : MulticurveLinkClass I M, ∃ X Y Z : MulticurveLink I M,
      .mk X = c ∧ .mk Y = d ∧ X.IsSuperposition Y Z) :
    ∃ e : Kauffman.reidemeisterSkeinQuotient o M R ≃ₐ[R] Q, ∀ x, e (ofLinks o R x) = π x := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom (o := o) (R := R) (fun c => π (.single c 1)) h1 h2
    fun X Y h => by
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hN]
      exact Submodule.subset_span ⟨X, Y, h, rfl⟩
  have he : ∀ x, φ (ofLinks o R x) = π x := LinearMap.congr_fun
    (f := φ.toLinearMap ∘ₗ ofLinks o R) (Finsupp.lhom_ext' fun c => LinearMap.ext_ring (by
      obtain ⟨X, rfl⟩ := exists_mk c
      exact hφ X))
  have hmul : LinearMap.range (ofLinks (M := M) o R) * LinearMap.range (ofLinks o R) ≤
      LinearMap.range (ofLinks o R) := by
    conv_lhs => rw [ofLinks, Finsupp.range_linearCombination, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩
    obtain ⟨X, Y, Z, rfl, rfl, h⟩ := h3 c d
    exact ⟨_, (mk_mul_mk h).symm.trans (congrArg₂ _ (mk_eq X) (mk_eq Y))⟩
  have hr : ∀ a, a ∈ LinearMap.range (ofLinks (M := M) o R) := fun a => by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R _ a
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r ⟨_, mk_eq_one (X := ofSimple 0
        SimpleMulticurveClassSanity.isSimpleMulticurve_zero) rfl⟩
    | grade1 c =>
      obtain ⟨X, rfl⟩ := exists_mk c
      exact ⟨_, mk_eq X⟩
    | mul x y hx hy =>
      rw [map_mul]
      exact hmul (Submodule.mul_mem_mul hx hy)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  refine ⟨AlgEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun a ha => ?_, fun y => ?_⟩, he⟩
  · obtain ⟨x, rfl⟩ := hr a
    have hx : x ∈ LinearMap.ker π := (he x).symm.trans ha
    rw [hN] at hx
    refine LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hx)
    rintro _ ⟨X, Y, h, rfl⟩
    exact LinearMap.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (mk_eq_of_move h)))
  · obtain ⟨x, rfl⟩ := hπ y
    exact ⟨_, he x⟩

/-- The empty link is a unit on the left for superposition. -/
theorem isSuperposition_empty_left {Z₀ : MulticurveLink I M} (h : Z₀.curves = 0)
    (X : MulticurveLink I M) : Z₀.IsSuperposition X X := by
  have he : ∀ p a v, ¬Z₀.HasDirection p a v := fun p a v hd => by
    have := a.1.2
    simp [h] at this
    exact this.elim0
  refine ⟨by rw [h, zero_add], fun p v w => ⟨fun hw => Or.inr (Or.inl hw), ?_⟩⟩
  rintro (⟨a, b, ha, -⟩ | hw | ⟨⟨a, ha⟩, -⟩)
  exacts [(he p a v ha).elim, hw, (he p a v ha).elim]

/-- The empty link is a unit on the right for superposition. -/
theorem isSuperposition_empty_right {Z₀ : MulticurveLink I M} (h : Z₀.curves = 0)
    (X : MulticurveLink I M) : X.IsSuperposition Z₀ X := by
  have he : ∀ p a v, ¬Z₀.HasDirection p a v := fun p a v hd => by
    have := a.1.2
    simp [h] at this
    exact this.elim0
  refine ⟨by rw [h, add_zero], fun p v w => ⟨Or.inl, ?_⟩⟩
  rintro (hw | ⟨a, b, ha, -⟩ | ⟨-, b, hb⟩)
  exacts [hw, (he p a v ha).elim, (he p b w hb).elim]

open Classical in
/-- Superposition is directed: where a strand of `X` meets one of `Y`, that of `Y` is not on top
unless one of the two links already says so. -/
theorem not_above_reverse {X Y Z : MulticurveLink I M} (h : X.IsSuperposition Y Z) {p : S}
    {v w : E} (hXw : ∀ a, ¬X.HasDirection p a w) (hYv : ∀ b, ¬Y.HasDirection p b v) :
    ¬Z.Above p w v := by
  rw [h.2]
  rintro (⟨a, b, ha, -⟩ | ⟨a, b, -, hb, -⟩ | ⟨⟨a, ha⟩, -⟩)
  exacts [hXw a ha, hYv b hb, hXw a ha]

/-- The numbers of curves add, so a link is no superposition of itself with a non-empty link. -/
theorem not_isSuperposition_self {X Y : MulticurveLink I M} (hY : Y.curves ≠ 0) :
    ¬X.IsSuperposition Y X := fun h => by
  have := congrArg Multiset.card h.1
  rw [Multiset.card_add] at this
  exact hY (Multiset.card_eq_zero.1 (by omega))

/-! ### The skein algebra as a quotient algebra -/

/-- The skein relations hold in the skein algebra. -/
theorem toSkeinQuotient_ofLinks (v : Rˣ) {x : MulticurveLinkClass I M →₀ R}
    (hx : x ∈ skeinRelations I M o R v) : toSkeinQuotient M o R v (ofLinks o R x) = 0 :=
  (RingQuot.mkAlgHom_rel R ⟨x, hx, rfl, rfl⟩).trans (map_zero _)

/-- A multiple of a class of a link. -/
theorem ofLinks_single (X : MulticurveLink I M) (a : R) :
    ofLinks o R (.single (.mk X) a) = a • Kauffman.reidemeisterSkeinQuotient.mk o R X := by
  rw [mk_eq]
  exact Finsupp.linearCombination_single R a _

/-- **The Kauffman skein relation**: `L = q L_A + q⁻¹ L_B` at a crossing. -/
theorem skeinQuotient_kauffman (v : Rˣ) {L LA LB : MulticurveLink I M}
    (h : IsKauffmanTriple o L LA LB) : toSkeinQuotient M o R v (mk o R L) =
      ((v ^ 2 : Rˣ) : R) • toSkeinQuotient M o R v (mk o R LA) +
        ((v⁻¹ ^ 2 : Rˣ) : R) • toSkeinQuotient M o R v (mk o R LB) := by
  have h0 := toSkeinQuotient_ofLinks (o := o) v (Or.inl (Or.inl (Or.inl ⟨L, LA, LB, h, rfl⟩)))
  rw [map_sub, map_sub, map_sub, map_sub, ofLinks_single, ofLinks_single, ofLinks_single, one_smul,
    map_smul, map_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- **The boundary skein relation**: an end put on top of, or below, a class of simultaneous ends
at a marked point is a power of `q ^ (1 / 2)` times the link in which they are simultaneous. -/
theorem skeinQuotient_merge (v : Rˣ) {L L₀ : MulticurveLink I M} {n : ℤ}
    (h : IsBoundaryMerge o L L₀ n) : toSkeinQuotient M o R v (mk o R L) =
      ((v ^ n : Rˣ) : R) • toSkeinQuotient M o R v (mk o R L₀) := by
  have h0 := toSkeinQuotient_ofLinks (o := o) v (Or.inl (Or.inl (Or.inr ⟨L, L₀, n, h, rfl⟩)))
  rw [map_sub, map_sub, ofLinks_single, ofLinks_single, one_smul, map_smul, sub_eq_zero] at h0
  exact h0

/-- **The value of the unknot** is `-(q² + q⁻²)`. -/
theorem skeinQuotient_unknot (v : Rˣ) {L L' : MulticurveLink I M} (h : IsUnknotRemoval L L') :
    toSkeinQuotient M o R v (mk o R L) +
      (((v ^ 4 : Rˣ) : R) + ((v⁻¹ ^ 4 : Rˣ) : R)) • toSkeinQuotient M o R v (mk o R L') = 0 := by
  have h0 := toSkeinQuotient_ofLinks (o := o) v (Or.inl (Or.inr ⟨L, L', h, rfl⟩))
  rw [map_add, map_add, ofLinks_single, ofLinks_single, one_smul, map_smul] at h0
  exact h0

/-- In the skein algebra a link with a free contractible arc is zero. -/
theorem skeinQuotient_eq_zero (v : Rˣ) {X : MulticurveLink I M} (h : HasFreeContractibleArc X) :
    toSkeinQuotient M o R v (mk o R X) = 0 :=
  toSkeinQuotient_ofLinks v (Or.inr ⟨X, h, rfl⟩)

/-! ### Links without ends -/

/-- The ends of an arc are marked. -/
theorem ends_mem (c : MarkedCurve I S M) (hc : c.loop ≠ true) : c.toFun 0 ∈ M ∧ c.toFun 1 ∈ M :=
  c.2.2.2.2.2.1 (Bool.eq_false_of_not_eq_true hc)

/-- A loop has no marked point. -/
theorem notMem_of_loop (c : MarkedCurve I S M) (hc : c.loop = true) (t : ℝ) : c.toFun t ∉ M :=
  c.2.2.2.2.2.2 t (Or.inl hc)

open Classical in
/-- A link has no marked point exactly when all its curves are loops. -/
theorem disjoint_carrier_iff (X : MulticurveLink I M) :
    Disjoint X.carrier M ↔ ∀ x : X.curves, x.1.loop = true := by
  refine ⟨fun h x => ?_, fun h => disjoint_left.2 fun p hp hpM => ?_⟩
  · by_contra hl
    exact disjoint_left.1 h (mem_iUnion₂.2 ⟨x.1, Multiset.coe_mem, 0, rfl⟩) (ends_mem _ hl).1
  · obtain ⟨c, hc, t, rfl⟩ := mem_iUnion₂.1 hp
    exact notMem_of_loop c (h ⟨c, ⟨0, Multiset.count_pos.2 hc⟩⟩) t hpM

open Classical in
/-- The value `1` on the links without ends and `0` on the others is a function of the class. -/
theorem exists_loops_indicator : ∃ f : MulticurveLinkClass I M → R,
    ∀ X : MulticurveLink I M, f (.mk X) = if Disjoint X.carrier M then 1 else 0 := by
  refine ⟨Quot.lift (fun X => if Disjoint X.carrier M then 1 else 0) fun X Y h => ?_,
    fun X => rfl⟩
  obtain ⟨e, F, rev, hF, -⟩ := h
  have hl : ∀ x, (e x).1.loop = x.1.loop := fun x => by
    obtain ⟨⟨hloop, -⟩, h0, h1⟩ := hF x
    rw [← h0, ← hloop 1]
    have key : ∀ t, (F x 1).toFun t = (e x).1.toFun (revParam (rev x) t) := congrFun h1
    by_cases hF1 : (F x 1).loop = true
    · by_contra hne
      have hm := ends_mem (e x).1 fun h => hne (h.trans hF1.symm)
      refine notMem_of_loop (F x 1) hF1 0 ?_
      rw [key]
      cases rev x
      · exact hm.1
      · simpa [revParam] using hm.2
    · by_contra hne
      have hm := (ends_mem (F x 1) hF1).1
      rw [key] at hm
      exact notMem_of_loop (e x).1 (by_contra fun h => hne
        ((Bool.eq_false_of_not_eq_true h).trans (Bool.eq_false_of_not_eq_true hF1).symm)) _ hm
  have : Disjoint X.carrier M ↔ Disjoint Y.carrier M := by
    rw [disjoint_carrier_iff, disjoint_carrier_iff]
    exact ⟨fun h y => by rw [← e.apply_symm_apply y, hl]; exact h _, fun h x => hl x ▸ h _⟩
  simp only [this]

/-- Links which agree off a set without marked points have the same marked points. -/
theorem disjoint_iff_of_agreeOff {X Y : MulticurveLink I M} {U : Set S} (hU : Disjoint U M)
    (h : X.AgreeOff Y U) : Disjoint X.carrier M ↔ Disjoint Y.carrier M := by
  have key : ∀ Z : MulticurveLink I M, Disjoint Z.carrier M ↔ Disjoint (Z.carrier \ U) M := fun Z =>
    ⟨fun hd => hd.mono_left sdiff_subset, fun hd => disjoint_left.2 fun p hp hpM =>
      disjoint_left.1 hd ⟨hp, fun hpU => disjoint_left.1 hU hpU hpM⟩ hpM⟩
  rw [key X, key Y, h.1]

/-- A link with the picture of the marked second move has an end at the marked point. -/
theorem not_disjoint_of_marked {X : MulticurveLink I M} {e : PartialEquiv S ℂ} {k : ℕ}
    {d : Fin k → ℂ} {h : Fin (2 + k) → ℝ → ℝ} {b : Bool} (he : IsDiscChart o {z | 0 ≤ z.im} e)
    (hM : e.source ∩ M = {e.symm 0})
    (hX : X.HasPicture e (fun _ => Ici 0) (markedStrands b d) h) : ¬Disjoint X.carrier M := by
  have h0 : (0 : ℂ) ∈ (⋃ i, markedStrands b d i '' Ici 0) ∩ e.target := by
    refine ⟨mem_iUnion.2 ⟨Fin.castAdd k 0, 0, self_mem_Ici, ?_⟩,
      he.2.2.1 ⟨Metric.mem_closedBall_self zero_le_two, le_refl (0 : ℝ)⟩⟩
    rw [markedStrands, Fin.append_left]
    exact Complex.ext (by simp) (by simp)
  rw [← hX.1] at h0
  obtain ⟨x, ⟨hx, hxs⟩, hx0⟩ := h0
  have hxM : x ∈ e.source ∩ M := by
    rw [hM, ← hx0, e.left_inv hxs]
    rfl
  exact fun hd => disjoint_left.1 hd hx hxM.2

open Classical in
/-- **The skein algebra is not zero** when `q + q⁻¹ = 1`: it has a character with the value `1` on
the links without ends and `0` on the others. -/
theorem exists_skein_character (v : Rˣ) (hv : ((v ^ 2 : Rˣ) : R) + ((v⁻¹ ^ 2 : Rˣ) : R) = 1) :
    ∃ φ : skeinQuotient M o R v →ₐ[R] R, ∀ X : MulticurveLink I M,
      φ (toSkeinQuotient M o R v (mk o R X)) = if Disjoint X.carrier M then 1 else 0 := by
  obtain ⟨f, hf⟩ := exists_loops_indicator (I := I) (M := M) (R := R)
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom (o := o) (R := R) f
    (fun X hX => by
      rw [hf, if_pos]
      simp [carrier, hX])
    (fun X Y Z h => by
      have hZ : Disjoint Z.carrier M ↔ Disjoint X.carrier M ∧ Disjoint Y.carrier M := by
        rw [← disjoint_union_left]
        refine iff_of_eq (congrArg (Disjoint · M) ?_)
        ext p
        simp [carrier, h.1, or_and_right, exists_or]
      rw [hf, hf, hf]
      simp only [hZ]
      split_ifs <;> simp_all)
    (fun X Y h => by
      have hXY : Disjoint X.carrier M ↔ Disjoint Y.carrier M := by
        rcases h with ⟨e, -, he, ha, -⟩ | ⟨e, k, d, h, he, hM, -, -, -, -, hX, hY⟩ |
          ⟨e, h, -, he, ha, -⟩
        · exact disjoint_iff_of_agreeOff he ha
        · exact iff_of_false (not_disjoint_of_marked he hM hX) (not_disjoint_of_marked he hM hY)
        · exact disjoint_iff_of_agreeOff he ha
      rw [hf, hf]
      simp only [hXY])
  have h4 : ((v ^ 4 : Rˣ) : R) + ((v⁻¹ ^ 4 : Rˣ) : R) = -1 := by
    have hu : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := v.mul_inv
    push_cast at hv ⊢
    linear_combination (v ^ 2 + (v⁻¹ : Rˣ) ^ 2 + 1 : R) * hv -
      2 * ((v : R) * (v⁻¹ : Rˣ) + 1) * hu
  have hone : ∀ X : MulticurveLink I M, ∀ a : R, φ (ofLinks o R (.single (.mk X) a)) =
      a * if Disjoint X.carrier M then 1 else 0 := fun X a => by
    rw [ofLinks_single, map_smul, hφ, hf, smul_eq_mul]
  refine ⟨RingQuot.liftAlgHom R ⟨φ, ?_⟩, fun X => ?_⟩
  · rintro a b ⟨x, hx, rfl, rfl⟩
    rw [map_zero]
    rcases hx with ((⟨L, LA, LB, ⟨e, -, he, hA, hB, -⟩, rfl⟩ | ⟨L, L₀, n, h, rfl⟩) |
      ⟨L, L', h, rfl⟩) | ⟨L, h, rfl⟩
    · have hA' := disjoint_iff_of_agreeOff he hA
      have hB' := disjoint_iff_of_agreeOff he hB
      rw [map_sub, map_sub, map_sub, map_sub, hone, hone, hone]
      simp only [← hA', ← hB']
      linear_combination -(if Disjoint L.carrier M then 1 else 0 : R) * hv
    · obtain ⟨p, hp, -, a, -, -, ha, -, -, -, -, -, h0, -⟩ := h
      have hL : ¬Disjoint L.carrier M := fun hd =>
        disjoint_left.1 hd (mem_carrier_iff.2 ⟨a, ha⟩) hp
      rw [map_sub, map_sub, hone, hone, h0, if_neg hL, mul_zero, mul_zero, sub_zero]
    · obtain ⟨c, hc, ⟨hl, -⟩, -, h0, -⟩ := h
      have hL : Disjoint L'.carrier M ↔ Disjoint L.carrier M := by
        rw [h0]
        refine ⟨fun hd => disjoint_left.2 fun p hp hpM => ?_, fun hd => hd.mono_left sdiff_subset⟩
        refine disjoint_left.1 hd ⟨hp, ?_⟩ hpM
        rintro ⟨t, rfl⟩
        exact notMem_of_loop c hl t hpM
      rw [map_add, map_add, hone, hone]
      simp only [hL]
      linear_combination (if Disjoint L.carrier M then 1 else 0 : R) * h4
    · obtain ⟨c, hc, ⟨hl, -⟩, -⟩ := h
      have hL : ¬Disjoint L.carrier M := fun hd => disjoint_left.1 hd
        (mem_iUnion₂.2 ⟨c, hc, 0, rfl⟩) (ends_mem c (by simp [hl])).1
      rw [hone, if_neg hL, mul_zero]
  · rw [← hf, ← hφ]
    exact RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _

/-- When every point is marked there is no curve at all, so the empty link is the only link and
`A` is the ring of coefficients. -/
theorem bijective_algebraMap_univ {o : Manifold.Orientation I S} :
    Function.Bijective (algebraMap R (Kauffman.reidemeisterSkeinQuotient o (univ : Set S) R)) := by
  have hX : ∀ X : MulticurveLink I (univ : Set S), X.curves = 0 := fun X =>
    Multiset.eq_zero_of_forall_notMem fun c _ => by
      by_cases hl : c.loop = true
      · exact notMem_of_loop c hl 0 (mem_univ _)
      · exact c.2.2.2.2.2.2 (1 / 2) (Or.inr (by norm_num)) (mem_univ _)
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom (o := o) (R := R) (M := (univ : Set S))
    (fun _ => (1 : R)) (fun _ _ => rfl) (fun _ _ _ _ => one_mul 1) fun _ _ _ => rfl
  obtain ⟨ψ, -, hψ⟩ := existsUnique_algHom (o := o) (R := R) (M := (univ : Set S))
    (fun _ => (1 : Kauffman.reidemeisterSkeinQuotient o (univ : Set S) R))
    (fun _ _ => rfl) (fun _ _ _ _ => one_mul 1) fun _ _ _ => rfl
  have he : (Algebra.ofId R _).comp φ = AlgHom.id R _ :=
    (hψ _ fun X => by rw [AlgHom.comp_apply, hφ, map_one]).trans
      (hψ _ fun X => mk_eq_one (hX X)).symm
  refine ⟨fun a b h => ?_, fun x => ⟨φ x, DFunLike.congr_fun he x⟩⟩
  have h' := congrArg φ h
  rwa [AlgHom.commutes, AlgHom.commutes] at h'

open Classical in
/-- **Two arcs, one on top of the other.** A link whose curves are two arcs `c` and `d`, neither of
which meets itself, with `c` above `d` at each common point, is the superposition of `c` and `d`. -/
theorem isSuperposition_pair {c d : MarkedCurve I S M} (hc : c.loop = false)
    (hci : InjOn c.toFun (Icc 0 1)) (hd : d.loop = false) (hdi : InjOn d.toFun (Icc 0 1))
    (hcd : c ≠ d) {Z : MulticurveLink I M} (hZ : Z.curves = {c, d})
    (hover : ∀ a b : Z.curves × ℝ, Z.Over a b ↔
      (∃ p, a ∈ multicurveStrands Z.curves p ∧ b ∈ multicurveStrands Z.curves p) ∧
        (b.1.1 = c → a.1.1 = c)) :
    (soloLink hc hci).IsSuperposition (soloLink hd hdi) Z := by
  have hmem : ∀ a : Z.curves × ℝ, a.1.1 = c ∨ a.1.1 = d := fun a => by
    have h : ∀ e ∈ Z.curves, e = c ∨ e = d := by simp [hZ]
    exact h _ Multiset.coe_mem
  have down : ∀ {e : MarkedCurve I S M} (he : e.loop = false) (hei : InjOn e.toFun (Icc 0 1))
      {p v} {a : Z.curves × ℝ}, a.1.1 = e → Z.HasDirection p a v →
        ∃ x, (soloLink he hei).HasDirection p x v := fun {e} he hei {p v a} h hv => by
    obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq
      (show e ∈ (soloLink he hei).curves from Multiset.mem_singleton_self _)
    exact ⟨(x, a.2), hasDirection_congr (hx.trans h.symm) rfl hv⟩
  have up : ∀ {e : MarkedCurve I S M} (he : e.loop = false) (hei : InjOn e.toFun (Icc 0 1))
      (_ : e ∈ Z.curves) {p v} {x : (soloLink he hei).curves × ℝ},
      (soloLink he hei).HasDirection p x v →
        ∃ a : Z.curves × ℝ, a.1.1 = e ∧ Z.HasDirection p a v := fun {e} he hei heZ {p v x} hv => by
    obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq heZ
    exact ⟨(y, x.2), hy, hasDirection_congr (hy.trans (Multiset.mem_singleton.1
      (Multiset.coe_mem (x := x.1))).symm) rfl hv⟩
  have hcZ : c ∈ Z.curves := by simp [hZ]
  have hdZ : d ∈ Z.curves := by simp [hZ]
  refine ⟨hZ, fun p v w => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    rcases hmem a with e | e <;> rcases hmem b with e' | e'
    · obtain ⟨x, hx⟩ := down hc hci e ha
      obtain ⟨y, hy⟩ := down hc hci e' hb
      exact Or.inl ⟨x, y, hx, hy, p, hx.1, hy.1⟩
    · exact Or.inr (Or.inr ⟨down hc hci e ha, down hd hdi e' hb⟩)
    · exact absurd ((((hover a b).1 hab).2 e').symm.trans e) hcd
    · obtain ⟨x, hx⟩ := down hd hdi e ha
      obtain ⟨y, hy⟩ := down hd hdi e' hb
      exact Or.inr (Or.inl ⟨x, y, hx, hy, p, hx.1, hy.1⟩)
  · rintro (⟨x, y, hx, hy, -⟩ | ⟨x, y, hx, hy, -⟩ | ⟨⟨x, hx⟩, y, hy⟩)
    · obtain ⟨a, ha, ha'⟩ := up hc hci hcZ hx
      obtain ⟨b, hb, hb'⟩ := up hc hci hcZ hy
      exact ⟨a, b, ha', hb', (hover a b).2 ⟨⟨p, ha'.1, hb'.1⟩, fun _ => ha⟩⟩
    · obtain ⟨a, ha, ha'⟩ := up hd hdi hdZ hx
      obtain ⟨b, hb, hb'⟩ := up hd hdi hdZ hy
      exact ⟨a, b, ha', hb', (hover a b).2 ⟨⟨p, ha'.1, hb'.1⟩,
        fun e => absurd (e.symm.trans hb) hcd⟩⟩
    · obtain ⟨a, ha, ha'⟩ := up hc hci hcZ hx
      obtain ⟨b, hb, hb'⟩ := up hd hdi hdZ hy
      exact ⟨a, b, ha', hb', (hover a b).2 ⟨⟨p, ha'.1, hb'.1⟩, fun _ => ha⟩⟩

end General

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

open Classical in
/-- **An example of superposition.** The two bent strands which cross twice are the upper strand
drawn on top of the lower one, and they are not the lower one drawn on top of the upper one. -/
theorem isSuperposition_planeLink :
    (soloLink (c := planeArc true true) rfl (injOn_planeArc _ _)).IsSuperposition
        (soloLink (c := planeArc true false) rfl (injOn_planeArc _ _)) (planeLink true) ∧
      ¬(soloLink (c := planeArc true false) rfl (injOn_planeArc _ _)).IsSuperposition
        (soloLink (c := planeArc true true) rfl (injOn_planeArc _ _)) (planeLink true) := by
  refine ⟨isSuperposition_pair rfl _ rfl _ (planeArc_ne true) rfl fun _ _ => Iff.rfl, fun h => ?_⟩
  obtain ⟨p, -, a, b, v, w, ha, hb, hv, hw, hnot⟩ := exists_planeLink_crossing
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq
    (show planeArc true true ∈ (soloLink (c := planeArc true true) rfl (injOn_planeArc _ _)).curves
      from Multiset.mem_singleton_self _)
  obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq
    (show planeArc true false ∈
        (soloLink (c := planeArc true false) rfl (injOn_planeArc _ _)).curves
      from Multiset.mem_singleton_self _)
  exact hnot ((h.2 p w v).2 (Or.inr (Or.inr
    ⟨⟨(y, b.2), hasDirection_congr (hy.trans hb.symm) rfl hw⟩,
      (x, a.2), hasDirection_congr (hx.trans ha.symm) rfl hv⟩)))

/-- **The product of the two bent strands** is, by the second move, the class of the two strands
which do not cross. -/
theorem mk_mul_mk_planeArc :
    Kauffman.reidemeisterSkeinQuotient.mk PlanarDomain.planeOrientation ℤ
        (soloLink (c := planeArc true true) rfl (injOn_planeArc _ _)) *
      Kauffman.reidemeisterSkeinQuotient.mk PlanarDomain.planeOrientation ℤ
        (soloLink (c := planeArc true false) rfl (injOn_planeArc _ _)) =
      Kauffman.reidemeisterSkeinQuotient.mk PlanarDomain.planeOrientation ℤ (planeLink false) :=
  (mk_mul_mk isSuperposition_planeLink.1).trans (mk_eq_of_move (Or.inl isReidemeisterTwo_planeLink))

end Plane

section HalfPlane

attribute [local instance] MoveModels.fact_finrank

/-- In the half-plane the crossed and the uncrossed pair of arcs at a marked point agree in `A`,
and their class is not zero. -/
theorem halfLink_eq_and_ne_zero :
    Kauffman.reidemeisterSkeinQuotient.mk HalfPlaneBand.halfPlaneOrientation ℤ (halfLink true) =
        Kauffman.reidemeisterSkeinQuotient.mk HalfPlaneBand.halfPlaneOrientation ℤ
          (halfLink false) ∧
      Kauffman.reidemeisterSkeinQuotient.mk HalfPlaneBand.halfPlaneOrientation ℤ (halfLink true) ≠
        0 :=
  ⟨mk_eq_of_move (Or.inr (Or.inl isMarkedReidemeisterTwo_halfLink)), mk_ne_zero _⟩

open HalfPlaneArcs in
/-- **Two arcs at a marked point `q`-commute.** In the half-plane two segments leave the marked
origin.  In the skein algebra the product with the clockwise one on top is `q` times the product
with it below, where `v ^ 2 = q`. -/
theorem mul_arcs_eq {R : Type*} [CommRing R] (v : Rˣ) :
    let x := fun b => toSkeinQuotient marked HalfPlaneBand.halfPlaneOrientation R v
      (Kauffman.reidemeisterSkeinQuotient.mk _ R (soloLink (c := arc b) rfl (injOn_arc b)))
    x true * x false = ((v ^ 2 : Rˣ) : R) • (x false * x true) := by
  have key : ∀ b, toSkeinQuotient marked HalfPlaneBand.halfPlaneOrientation R v
      (Kauffman.reidemeisterSkeinQuotient.mk _ R (soloLink (c := arc b) rfl (injOn_arc b))) *
        toSkeinQuotient marked HalfPlaneBand.halfPlaneOrientation R v
          (Kauffman.reidemeisterSkeinQuotient.mk _ R (soloLink (c := arc !b) rfl (injOn_arc !b))) =
      ((v ^ (if b then 1 else -1 : ℤ) : Rˣ) : R) •
        toSkeinQuotient marked HalfPlaneBand.halfPlaneOrientation R v
          (Kauffman.reidemeisterSkeinQuotient.mk _ R (link none)) := fun b => by
    rw [← skeinQuotient_merge v (isBoundaryMerge_arcs b), ← map_mul]
    refine congrArg _ (mk_mul_mk (isSuperposition_pair rfl _ rfl _ ?_ ?_ fun _ _ => ?_))
    · cases b
      exacts [arc_ne.symm, arc_ne]
    · cases b
      exacts [Multiset.pair_comm _ _, rfl]
    · exact and_congr Iff.rfl (by simp)
  intro x
  have hv : v ^ (1 : ℤ) = v ^ 2 * v ^ (-1 : ℤ) := by group
  refine (key true).trans ?_
  rw [show x false * x true = _ from key false, smul_smul, ← Units.val_mul]
  exact congrArg (fun u : Rˣ => (u : R) • _) hv

end HalfPlane

end Skein.ReidemeisterQuotientSanity
