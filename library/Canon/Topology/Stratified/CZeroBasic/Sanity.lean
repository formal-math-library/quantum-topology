/-
Tests for basics.
-/
import Canon.Topology.Stratified.CZeroBasic
import Canon.Topology.Stratified.CZero.Sanity

/-!
# Tests for `IsCZeroBasic`

* The Euclidean spaces with one stratum (the link is empty) and the half-spaces `ℝ^k × [0, ∞)`
  with the boundary as lower stratum (the link is a point) are basics; so is the cone of the
  circle.
* A basic is a `C⁰` stratified space, it is connected and nonempty, and its least stratum, the
  cone locus, is homeomorphic to a Euclidean space.
* A compact basic is a point, so the circle is not a basic; neither are the empty space and the
  rationals.
-/

noncomputable section

open scoped NNReal

open Topology Topology.StratifiedSpace

universe u

namespace IsCZeroStratified

/-- Every point of a `C⁰` stratified space has a neighbourhood that meets only finitely many
strata. -/
theorem exists_nhds_finite_image_strat {X : StratifiedSpace.{u}} (hX : IsCZeroStratified X) :
    ∀ x : X.carrier, ∃ U ∈ nhds x, (X.strat '' U).Finite := by
  induction hX with
  | empty => exact fun x => x.elim
  | @openCone Y _ _ _ ih =>
    intro x
    choose U hU hf using ih
    obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun y _ => hU y
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    refine (((t.finite_toSet.biUnion fun y _ => hf y).image fun p =>
      (WithUpper.toUpper ((WithUpper.ofUpper p : Y.poset) : WithBot Y.poset))).insert
        (WithUpper.toUpper (⊥ : WithBot Y.poset))).subset ?_
    rintro _ ⟨c, -, rfl⟩
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨r, y, hr, rfl⟩
    · exact Set.mem_insert _ _
    · obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ y))
      exact Or.inr ⟨Y.strat y, Set.mem_biUnion hi ⟨y, hy, rfl⟩, by
        change _ = if r = 0 then _ else _
        rw [if_neg hr.ne']⟩
  | @prod Y Z _ _ _ ihY ihZ =>
    intro z
    obtain ⟨U, hU, hUf⟩ := ihY z.1
    obtain ⟨V, hV, hVf⟩ := ihZ z.2
    refine ⟨U ×ˢ V, prod_mem_nhds hU hV, ?_⟩
    refine ((hUf.prod hVf).image fun p =>
      (WithUpper.toUpper (WithUpper.ofUpper p.1, WithUpper.ofUpper p.2) :
        WithUpper (Y.poset × Z.poset))).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(Y.strat w.1, Z.strat w.2), ⟨⟨w.1, hw.1, rfl⟩, ⟨w.2, hw.2, rfl⟩⟩, rfl⟩
  | @of_isOpenEmbedding U X f e _ hf he ih =>
    intro x
    obtain ⟨V, hV, hVf⟩ := ih (f.toContinuousMap x)
    refine ⟨f.toContinuousMap ⁻¹' V, f.toContinuousMap.continuous.continuousAt.preimage_mem_nhds hV,
      Set.Finite.of_finite_image (f := f.base) (hVf.subset ?_) ?_⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨f.toContinuousMap y, hy, f.comm y⟩
    · intro p _ q _ h
      rw [← WithUpper.toUpper_ofUpper p, ← WithUpper.toUpper_ofUpper q, he, he] at h
      rw [← WithUpper.toUpper_ofUpper p, ← WithUpper.toUpper_ofUpper q,
        e.injective (WithUpper.toUpper.injective h)]
  | @of_openCover X ι U f e _ hf _ hcov ih =>
    intro x
    obtain ⟨i, y, rfl⟩ := hcov x
    obtain ⟨V, hV, hVf⟩ := ih i y
    refine ⟨(f i).toContinuousMap '' V, (hf i).isOpenMap.image_mem_nhds hV,
      (hVf.image (f i).base).subset ?_⟩
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(U i).strat z, ⟨z, hz, rfl⟩, ((f i).comm z).symm⟩

/-- The open cone of a compact `C⁰` stratified space is one, whatever the poset: only finitely
many strata occur, and they form a compact poset. -/
theorem openCone_of_compactSpace {L : StratifiedSpace.{u}} [CompactSpace L.carrier]
    (hL : IsCZeroStratified L) : IsCZeroStratified L.openCone := by
  choose U hU hf using hL.exists_nhds_finite_image_strat
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun y _ => hU y
  have hfin : (Set.range fun x => WithUpper.ofUpper (L.strat x)).Finite := by
    refine ((t.finite_toSet.biUnion fun y _ => hf y).image WithUpper.ofUpper).subset ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ y))
    exact ⟨L.strat y, Set.mem_biUnion hi ⟨y, hy, rfl⟩, rfl⟩
  let Q := Set.range fun x => WithUpper.ofUpper (L.strat x)
  have : Finite Q := hfin.to_subtype
  let L' : StratifiedSpace.{u} :=
    { carrier := L.carrier
      poset := Q
      strat := ⟨fun x => WithUpper.toUpper ⟨WithUpper.ofUpper (L.strat x), x, rfl⟩,
        IsUpper.continuous_iff_Iic.2 fun w =>
          (isClosed_Iic (a := WithUpper.toUpper (WithUpper.ofUpper w).1)).preimage
            L.strat.continuous⟩
      continuous_toUpperSet :=
        WithUpperSet.continuous_toUpperSet_iff.2 fun x => L.eventually_strat_le x }
  have : CompactSpace L'.carrier := inferInstanceAs (CompactSpace L.carrier)
  have : Finite L'.poset := inferInstanceAs (Finite Q)
  have : Finite (WithUpper L'.poset) := inferInstanceAs (Finite Q)
  have : Finite (WithBot L'.poset) := inferInstanceAs (Finite (Option Q))
  let e : L'.poset ↪o L.poset := OrderEmbedding.subtype Q
  let f : StratifiedHom L'.strat L.strat :=
    { toContinuousMap := ContinuousMap.id _
      base := ⟨fun p => WithUpper.toUpper (e (WithUpper.ofUpper p)),
        WithUpper.continuous_of_monotone_of_finite e.monotone⟩
      comm := fun _ => rfl }
  have hc : IsCZeroStratified L'.openCone :=
    openCone (of_isOpenEmbedding f e hL IsOpenEmbedding.id fun _ => rfl)
  let e' : L'.openCone.poset ↪o L.openCone.poset := e.withBotMap
  have : Finite L'.openCone.poset := inferInstanceAs (Finite (Option Q))
  let g : StratifiedHom L'.openCone.strat L.openCone.strat :=
    { toContinuousMap := ContinuousMap.id _
      base := ⟨fun p => WithUpper.toUpper (e' (WithUpper.ofUpper p)),
        WithUpper.continuous_of_monotone_of_finite e'.monotone⟩
      comm := fun c => by
        rcases OpenCone.eq_apex_or_eq_mk (c : OpenCone L.carrier) with rfl | ⟨r, y, hr, rfl⟩
        · rfl
        · have h : L'.openConeStrat (OpenCone.mk r y) =
              WithUpper.toUpper ((WithUpper.ofUpper (L'.strat y) : L'.poset) : WithBot L'.poset) :=
            if_neg hr.ne'
          change L.openConeStrat (OpenCone.mk r y) =
            WithUpper.toUpper (e' (WithUpper.ofUpper (L'.openConeStrat (OpenCone.mk r y))))
          rw [h]
          exact if_neg hr.ne' }
  exact of_openCover (ι := PUnit.{u + 1}) (fun _ => L'.openCone) (fun _ => g) (fun _ => e')
    (fun _ => hc) (fun _ => IsOpenEmbedding.id) (fun _ _ => rfl) fun c => ⟨PUnit.unit, c, rfl⟩

end IsCZeroStratified

namespace IsCZeroBasic

/-- For a compact `C⁰` stratified space `L`, `ℝ^k × C(L)` is a basic. -/
theorem euclideanCone (k : ℕ) {L : StratifiedSpace.{u}} [CompactSpace L.carrier]
    (hL : IsCZeroStratified L) : IsCZeroBasic (L.euclideanCone k) :=
  ⟨k, L, ‹_›, hL, Homeomorph.refl _, OrderIso.refl _, fun _ => rfl⟩

/-- Euclidean spaces with one stratum are basics: the link is empty. -/
theorem euclideanSpace (k : ℕ) :
    IsCZeroBasic (unstratified (EuclideanSpace ℝ (Fin k))) := by
  have : IsEmpty (StratifiedSpace.empty.{0}).carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (StratifiedSpace.empty.{0}).poset := inferInstanceAs (IsEmpty PEmpty)
  have : CompactSpace (StratifiedSpace.empty.{0}).carrier :=
    inferInstanceAs (CompactSpace PEmpty)
  have : Finite (WithUpper (StratifiedSpace.empty.{0}).poset) := inferInstanceAs (Finite PEmpty)
  let e : (unstratified (EuclideanSpace ℝ (Fin k))).poset ≃o
      (StratifiedSpace.empty.euclideanCone k).poset :=
    { toFun := fun _ => (⊥ : WithBot PEmpty)
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := show ∀ a : WithBot PEmpty.{1}, ⊥ = a from fun a => by
        induction a using WithBot.recBotCoe with
        | bot => rfl
        | coe b => exact b.elim
      map_rel_iff' := fun {a b} => iff_of_true le_rfl le_rfl }
  refine ⟨k, StratifiedSpace.empty, ‹_›, IsCZeroStratified.empty,
    (Homeomorph.prodUnique _ (OpenCone (StratifiedSpace.empty.{0}).carrier)).symm, e,
    fun x => ?_⟩
  rfl

/-- Some basic is a single point: the basic of dimension zero with empty link. -/
theorem exists_subsingleton :
    ∃ X : StratifiedSpace.{0}, IsCZeroBasic X ∧ Subsingleton X.carrier :=
  ⟨_, euclideanSpace 0, inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))⟩

/-- The half-spaces `ℝ^k × [0, ∞)`, the boundary being the lower stratum, are basics: the link is
a point. -/
theorem halfSpace (k : ℕ) :
    IsCZeroBasic ((unstratified PUnit.{1}).euclideanCone k) ∧
      Nonempty (((unstratified PUnit.{1}).euclideanCone k).carrier ≃ₜ
        EuclideanSpace ℝ (Fin k) × ℝ≥0) := by
  have : CompactSpace (unstratified PUnit.{1}).carrier := inferInstanceAs (CompactSpace PUnit)
  have : Finite (WithUpper (unstratified PUnit.{1}).poset) := inferInstanceAs (Finite PUnit)
  exact ⟨euclideanCone k IsCZeroStratified.point,
    ⟨(Homeomorph.refl _).prodCongr OpenCone.homeomorphNNReal⟩⟩

/-- The open cone of the circle, times any Euclidean space, is a basic. -/
theorem coneCircle (k : ℕ) : IsCZeroBasic ((unstratified Circle).euclideanCone k) := by
  have : CompactSpace (unstratified Circle).carrier := inferInstanceAs (CompactSpace Circle)
  have : Finite (WithUpper (unstratified Circle).poset) := inferInstanceAs (Finite PUnit)
  exact euclideanCone k (IsCZeroStratified.of_chartedSpace 1 Circle)

/-- Nothing is asked of the poset of the link: the empty space over the natural numbers in the
reversed order, whose upper topology is not compact, is the link of a basic. -/
theorem exists_not_compactSpace_poset :
    ∃ (L : StratifiedSpace.{0}) (_ : CompactSpace L.carrier),
      ¬ CompactSpace (WithUpper L.poset) ∧ IsCZeroBasic (L.euclideanCone 0) := by
  let L : StratifiedSpace.{0} :=
    { carrier := PEmpty
      poset := ℕᵒᵈ
      strat := ⟨fun x => x.elim, continuous_of_discreteTopology⟩
      continuous_toUpperSet := continuous_of_discreteTopology }
  have : CompactSpace L.carrier := inferInstanceAs (CompactSpace PEmpty)
  have hL : IsCZeroStratified L := IsCZeroStratified.of_openCover (ι := PEmpty.{1})
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) fun x => PEmpty.elim x
  refine ⟨L, ‹_›, fun h => ?_, euclideanCone 0 hL⟩
  have : CompactSpace (WithUpper ℕᵒᵈ) := h
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => Set.Iic (WithUpper.toUpper (OrderDual.toDual n)))
    (fun n => Set.Iic_subset_Iic.2 (show OrderDual.toDual (n + 1) ≤ OrderDual.toDual n from
      OrderDual.toDual_le_toDual.2 n.le_succ))
    (fun n => Set.nonempty_Iic) isClosed_Iic.isCompact fun n => isClosed_Iic
  have h1 : OrderDual.ofDual (WithUpper.ofUpper m) + 1 ≤ OrderDual.ofDual (WithUpper.ofUpper m) :=
    Set.mem_iInter.1 hm _
  omega

/-- A basic is a `C⁰` stratified space: it is the product of the Euclidean space with the cone. -/
theorem isCZeroStratified {X : StratifiedSpace.{0}} (h : IsCZeroBasic X) :
    IsCZeroStratified X := by
  obtain ⟨k, L, _, hL, φ, e, he⟩ := h
  let E := unstratified (EuclideanSpace ℝ (Fin k))
  have : ParacompactSpace (E.carrier × L.openCone.carrier) :=
    inferInstanceAs (ParacompactSpace (EuclideanSpace ℝ (Fin k) × OpenCone L.carrier))
  have hp : IsCZeroStratified (E.prod L.openCone) :=
    .prod (IsCZeroStratified.euclideanSpace k) (.openCone_of_compactSpace hL)
  let i : (L.euclideanCone k).poset ↪o (E.prod L.openCone).poset :=
    OrderEmbedding.ofMapLEIff (fun a => (PUnit.unit, a)) fun a b =>
      ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩
  refine (IsCZeroStratified.iff_of_homeomorph (U := X) (X := E.prod L.openCone) φ
    (e.toOrderEmbedding.trans i) ?_ fun x => ?_).2 hp
  · refine IsUpper.continuous_iff_Iic.2 fun w => ?_
    convert isClosed_Iic (a := WithUpper.toUpper (e.symm (WithUpper.ofUpper w).2)) using 1
    ext p
    exact ⟨fun h => (e.le_symm_apply).2 h.2, fun h => ⟨le_rfl, (e.le_symm_apply).1 h⟩⟩
  · exact congrArg (fun a => WithUpper.toUpper (PUnit.unit, WithUpper.ofUpper a)) (he x)

/-- The poset of a basic has a least element, and the stratum over it, the cone locus, is
homeomorphic to a Euclidean space. -/
theorem exists_least_stratum {X : StratifiedSpace.{u}} (h : IsCZeroBasic X) :
    ∃ (k : ℕ) (p : X.poset), (∀ q, p ≤ q) ∧
      Nonempty (↥(X.strat ⁻¹' {WithUpper.toUpper p}) ≃ₜ EuclideanSpace ℝ (Fin k)) := by
  obtain ⟨k, L, _, -, φ, e, he⟩ := h
  refine ⟨k, e.symm (⊥ : WithBot L.poset), fun q => e.symm_apply_le.2 (bot_le (α := WithBot L.poset)), ?_⟩
  have hmem : ∀ x, X.strat x = WithUpper.toUpper (e.symm (⊥ : WithBot L.poset)) ↔
      (φ x).2 = OpenCone.apex := by
    intro x
    rw [← StratifiedSpace.openCone_strat_eq_bot_iff L (φ x).2]
    constructor
    · intro hx
      refine (he x).trans ?_
      rw [hx]
      exact congrArg WithUpper.toUpper (e.apply_symm_apply _)
    · intro hx
      have h1 : e (WithUpper.ofUpper (X.strat x)) = (⊥ : WithBot L.poset) :=
        WithUpper.toUpper.injective ((he x).symm.trans hx)
      exact congrArg WithUpper.toUpper (e.symm_apply_eq.2 h1.symm).symm
  exact ⟨{
    toFun := fun x => (φ x.1).1
    invFun := fun v => ⟨φ.symm (v, OpenCone.apex),
      (hmem _).2 (congrArg Prod.snd (φ.apply_symm_apply (v, OpenCone.apex)))⟩
    left_inv := fun x => Subtype.ext
      (φ.symm_apply_eq.2 (Prod.ext rfl ((hmem x.1).1 x.2).symm))
    right_inv := fun v => congrArg Prod.fst (φ.apply_symm_apply _)
    continuous_toFun := continuous_fst.comp (φ.continuous.comp continuous_subtype_val)
    continuous_invFun :=
      (φ.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _ }⟩

/-- A basic is connected: every point is joined to the cone locus along its ray. -/
theorem connectedSpace {X : StratifiedSpace.{u}} (h : IsCZeroBasic X) :
    ConnectedSpace X.carrier := by
  obtain ⟨k, L, _, -, φ, e, -⟩ := h
  have : PreconnectedSpace (OpenCone L.carrier) := by
    refine ⟨isPreconnected_of_forall OpenCone.apex fun c _ => ?_⟩
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
    · exact ⟨{OpenCone.apex}, Set.subset_univ _, rfl, rfl, isPreconnected_singleton⟩
    · exact ⟨Set.range fun s => OpenCone.mk s x, Set.subset_univ _, ⟨0, OpenCone.mk_zero x⟩,
        ⟨t, rfl⟩, isPreconnected_range
          (OpenCone.continuous_mk.comp (continuous_id.prodMk continuous_const))⟩
  have : ConnectedSpace (OpenCone L.carrier) := { toNonempty := ⟨OpenCone.apex⟩ }
  have : ConnectedSpace (L.euclideanCone k).carrier :=
    inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin k) × OpenCone L.carrier))
  exact φ.symm.surjective.connectedSpace φ.symm.continuous

/-- A compact basic is a point. -/
theorem subsingleton_of_compactSpace {X : StratifiedSpace.{u}} (h : IsCZeroBasic X)
    [CompactSpace X.carrier] : Subsingleton X.carrier := by
  obtain ⟨k, L, _, -, φ, e, -⟩ := h
  have : CompactSpace (EuclideanSpace ℝ (Fin k) × OpenCone L.carrier) := φ.compactSpace
  have hE : CompactSpace (EuclideanSpace ℝ (Fin k)) :=
    ⟨by
      have h1 := isCompact_range
        (continuous_fst (X := EuclideanSpace ℝ (Fin k)) (Y := OpenCone L.carrier))
      convert h1 using 1
      exact (Set.range_eq_univ.2 fun v => ⟨(v, OpenCone.apex), rfl⟩).symm⟩
  have hk : k = 0 := by
    by_contra hk
    have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
    exact noncompact_univ (EuclideanSpace ℝ (Fin k)) isCompact_univ
  subst hk
  have hL : IsEmpty L.carrier := ⟨fun x => by
    have hc : CompactSpace ℝ≥0 := ⟨by
      have h1 := isCompact_range (OpenCone.continuous_radius.comp
        (continuous_snd (X := EuclideanSpace ℝ (Fin 0)) (Y := OpenCone L.carrier)))
      convert h1 using 1
      exact (Set.range_eq_univ.2 fun t => ⟨(0, OpenCone.mk t x), OpenCone.radius_mk t x⟩).symm⟩
    obtain ⟨a, ha⟩ := hc.isCompact_univ.bddAbove
    exact (lt_add_one a).not_ge (ha (Set.mem_univ (a + 1)))⟩
  have : Subsingleton (L.euclideanCone 0).carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0) × OpenCone L.carrier))
  exact φ.injective.subsingleton

/-- The circle with one stratum is a `C⁰` stratified space but not a basic. -/
theorem not_circle : IsCZeroStratified (unstratified Circle) ∧
    ¬ IsCZeroBasic (unstratified Circle) := by
  refine ⟨IsCZeroStratified.of_chartedSpace 1 Circle, fun h => ?_⟩
  have : CompactSpace (unstratified Circle).carrier := inferInstanceAs (CompactSpace Circle)
  have := subsingleton_of_compactSpace h
  have h1 : ((1 : Circle) : ℂ) = ((Circle.exp Real.pi : Circle) : ℂ) :=
    congrArg _ (Subsingleton.elim (α := (unstratified Circle).carrier) (1 : Circle) _)
  simp [Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- The empty space is not a basic: a basic has a cone point. -/
theorem not_empty : ¬ IsCZeroBasic StratifiedSpace.empty.{u} := fun h => by
  have := connectedSpace h
  obtain ⟨x⟩ := (inferInstance : Nonempty (StratifiedSpace.empty.{u}).carrier)
  exact PEmpty.elim x

/-- The rationals are not a basic. -/
theorem not_rat : ¬ IsCZeroBasic (unstratified ℚ) := fun h =>
  IsCZeroStratified.not_rat (isCZeroStratified h)

end IsCZeroBasic

end
