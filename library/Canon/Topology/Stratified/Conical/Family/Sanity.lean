/-
Tests for families of conically smooth open embeddings.
-/
import Canon.Topology.Stratified.Conical.Family
import Canon.Lemmas.Topology.Conical.GlobalChart
import Canon.Lemmas.Topology.Conical.ChartFamily
import Canon.Lemmas.Topology.Conical.EmbeddingImage
import Canon.Lemmas.Topology.Conical.ParacompactOpens
import Canon.Lemmas.Topology.Conical.Pruned
import Canon.Lemmas.Topology.Conical.TwoPoints
import Canon.Lemmas.FurtherTheory.ConicalFamilies.LineProduct
import Canon.Lemmas.FurtherTheory.StratifiedHomology.ComponentPoset
import Canon.Lemmas.Supplements.Conical.SplitLegs
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for families of conically smooth open embeddings

* Between Euclidean spaces the families are the smooth maps `E × ℝᵐ → ℝⁿ` which give open
  embeddings over `E` with smooth inverse.
* Out of a connected space a family lies over one map of the posets of strata, an isomorphism onto
  its image. If the strata are finitely many and all are met, the families constant in the parameter
  are the conically smooth open embeddings.
* Every singular manifold is isomorphic to the one stratified over the sum of the posets of its
  components, out of which every family lies over a map of the whole posets.
* With the strata indexed by their dimensions the families are the open embeddings over the
  identity of the posets which are conically smooth with conically smooth inverse; the line
  stratified at a point is an example.
* A map constant in the parameter is a family exactly when it is an open embedding which carries
  charts to charts and on each component keeps the order of the strata.
* Identities and charts are families, composites and pullbacks along smooth maps of the parameters
  are; moving the parameter does not change the stratum.
* The line cut at a point, its half-lines in two strata, is not embedded in the one where they are
  one stratum, nor that one in it; and it is not enough to keep the order of the strata near each
  point. A singular point has no family into a manifold.
* A family out of a disjoint union is the same as families out of the summands with disjoint
  images: so two lines embed in one line, and two points in two points of one stratum.
* The shrinking of the cone on a finite set towards its point is a family, fixes the singular point
  and is not onto.
* The translations of the line are a family over it; the translations by `|t|`, the cubes, the
  cube roots and the constant maps are none.
-/

noncomputable section

namespace Topology

namespace ConicalFamilyTest

open Set ConicalLevel Supplements
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : ConicallySmoothStratifiedSpace}

/-! ### Properties -/

/-- Identities are families, and composites of families are. -/
theorem id_and_comp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y Z : ConicallySmoothStratifiedSpace) :
    IsOpenEmbeddingFamily E (fun z : E × X.carrier => z.2) ∧
      ∀ (f : E × X.carrier → Y.carrier) (g : E × Y.carrier → Z.carrier),
        IsOpenEmbeddingFamily E f → IsOpenEmbeddingFamily E g →
          IsOpenEmbeddingFamily E fun z => g (z.1, f z) :=
  ⟨isOpenEmbeddingFamily_id, fun _ _ hf hg => hg.comp hf⟩

/-- At each parameter a family is an open embedding which on each component keeps the order of the
strata. -/
theorem slice {f : E × X.carrier → Y.carrier} (hf : IsOpenEmbeddingFamily E f) (t : E) :
    IsOpenEmbedding (fun x => f (t, x)) ∧ ∀ a, ∀ b ∈ connectedComponent a,
      (Y.toStratifiedSpace.strat (f (t, a)) ≤ Y.toStratifiedSpace.strat (f (t, b)) ↔
        X.toStratifiedSpace.strat a ≤ X.toStratifiedSpace.strat b) :=
  ⟨(hf.pullback (E' := Fin 0 → ℝ) (A := fun _ => t) contDiff_const).isOpenEmbedding 0,
    fun _ _ => hf.strat_le_iff t⟩

/-- At a parameter where a family lies over a map of the whole posets which reflects the order of
the strata met it is a conically smooth open embedding of stratified spaces. -/
theorem slice_strict {f : E × X.carrier → Y.carrier} (hf : IsOpenEmbeddingFamily E f) (t : E)
    (F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat)
    (hF : ∀ x, F.toContinuousMap x = f (t, x))
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f (t, x)) ≤ Y.toStratifiedSpace.strat (f (t, x')) →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x') :
    IsConicallySmoothOpenEmbedding fun x => f (t, x) :=
  (hf.pullback (E' := Fin 0 → ℝ) (A := fun _ => t) contDiff_const).isConicallySmoothOpenEmbedding
    F hF hle

/-- Families pull back along smooth maps of the parameters, functorially as functions do. -/
theorem pullback {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E × X.carrier → Y.carrier} (hf : IsOpenEmbeddingFamily E f) {A : E' → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) : IsOpenEmbeddingFamily E' fun z => f (A z.1, z.2) :=
  hf.pullback hA

/-- Moving the parameter does not change the stratum of the image of a point. -/
theorem strat_eq_of_param {f : E × X.carrier → Y.carrier} (hf : IsOpenEmbeddingFamily E f)
    (t s : E) (x : X.carrier) :
    Y.toStratifiedSpace.strat (f (t, x)) = Y.toStratifiedSpace.strat (f (s, x)) :=
  hf.strat_apply_eq ⟨fun r => (r, x), Continuous.prodMk_left x⟩ (fun _ _ => rfl) t s

open ConicallySmoothStratifiedSpace in
/-- A family out of a disjoint union is the same as families out of the summands with disjoint
images, so the union is the coproduct. -/
theorem coproduct_iff {ι : Type} [Fintype ι] (X : ι → ConicallySmoothStratifiedSpace)
    (f : E × (disjointUnion X).carrier → Y.carrier) :
    IsOpenEmbeddingFamily E f ↔
      (∀ i, IsOpenEmbeddingFamily E fun z : E × (X i).carrier => f (z.1, pointMk X i z.2)) ∧
        ∀ i j, i ≠ j → ∀ t, Disjoint (range fun x => f (t, pointMk X i x))
          (range fun x => f (t, pointMk X j x)) := by
  refine ⟨fun hf => ⟨fun i => hf.comp (isOpenEmbeddingFamily_pointMk X i), fun i j hij t => ?_⟩,
    fun h => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hij (congrArg (fun w => w.2.1) (hf.1.injective (a₁ := (t, pointMk X j b))
      (a₂ := (t, pointMk X i a)) (Prod.ext rfl hb))).symm
  · exact isOpenEmbeddingFamily_copair h.1 h.2

/-! ### Maps of posets -/

/-- **The given strata.**  The families are the open embeddings over the parameters, conically smooth
with conically smooth inverse, which on each component keep and reflect the order of the strata. -/
theorem iff_given_strata (f : E × X.carrier → Y.carrier) :
    IsOpenEmbeddingFamily E f ↔
      IsOpenEmbedding (fun z => (z.1, f z)) ∧
        (∀ w, ∀ w' ∈ connectedComponent w,
          (Y.toStratifiedSpace.strat (f w) ≤ Y.toStratifiedSpace.strat (f w') ↔
            X.toStratifiedSpace.strat w.2 ≤ X.toStratifiedSpace.strat w'.2)) ∧
        IsConicallySmoothFamilyOn E univ f ∧
        ∀ k : E × Y.carrier → X.carrier, (∀ z, k (z.1, f z) = z.2) →
          IsConicallySmoothFamilyOn E (range fun z => (z.1, f z)) k :=
  isOpenEmbeddingFamily_iff

/-- A map over a continuous map of the whole posets which reflects the order of the strata met,
is an open embedding over the parameters, and is conically smooth with conically smooth inverse,
is a family. -/
theorem of_posetMap {f : E × X.carrier → Y.carrier}
    (base : C(WithUpper X.toStratifiedSpace.poset, WithUpper Y.toStratifiedSpace.poset))
    (hb : ∀ z : E × X.carrier,
      Y.toStratifiedSpace.strat (f z) = base (X.toStratifiedSpace.strat z.2))
    (hle : ∀ x x', base (X.toStratifiedSpace.strat x) ≤ base (X.toStratifiedSpace.strat x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x')
    (he : IsOpenEmbedding fun z => (z.1, f z)) (hs : IsConicallySmoothFamilyOn E univ f)
    (hk : ∀ k : E × Y.carrier → X.carrier, (∀ z, k (z.1, f z) = z.2) →
      IsConicallySmoothFamilyOn E (range fun z => (z.1, f z)) k) :
    IsOpenEmbeddingFamily E f := by
  refine isOpenEmbeddingFamily_iff.2
    ⟨he, fun w w' _ => ?_, hs, hk⟩
  rw [hb, hb]
  exact ⟨hle _ _, fun h => monotone_of_continuous_withUpper base.continuous h⟩

/-- Out of a connected space the families are exactly the open embeddings over a map of the posets of
the strata met which is an isomorphism onto its image, conically smooth with conically smooth
inverse. -/
theorem iff_posetMap_of_connected [PreconnectedSpace X.carrier] (f : E × X.carrier → Y.carrier) :
    IsOpenEmbeddingFamily E f ↔
      IsOpenEmbedding (fun z => (z.1, f z)) ∧
        (∃ h : range X.toStratifiedSpace.strat ↪o WithUpper Y.toStratifiedSpace.poset,
          ∀ z : E × X.carrier,
            Y.toStratifiedSpace.strat (f z) = h ⟨_, mem_range_self z.2⟩) ∧
        IsConicallySmoothFamilyOn E univ f ∧
        ∀ k : E × Y.carrier → X.carrier, (∀ z, k (z.1, f z) = z.2) →
          IsConicallySmoothFamilyOn E (range fun z => (z.1, f z)) k := by
  refine isOpenEmbeddingFamily_iff.trans (and_congr_right fun _ => and_congr_left' ⟨fun h => ?_, ?_⟩)
  · have hle : ∀ w w', Y.toStratifiedSpace.strat (f w) ≤ Y.toStratifiedSpace.strat (f w') ↔
        X.toStratifiedSpace.strat w.2 ≤ X.toStratifiedSpace.strat w'.2 := fun w w' =>
      h w w' (PreconnectedSpace.connectedComponent_eq_univ w ▸ mem_univ w')
    choose x hx using fun p : range X.toStratifiedSpace.strat => p.2
    refine ⟨OrderEmbedding.ofMapLEIff (fun p => Y.toStratifiedSpace.strat (f (0, x p)))
      fun p q => ?_, fun z => ?_⟩
    · refine (hle _ _).trans ?_
      rw [hx p, hx q]
      rfl
    · have hz := hx ⟨_, mem_range_self z.2⟩
      exact le_antisymm ((hle _ _).2 hz.ge) ((hle _ _).2 hz.le)
  · rintro ⟨h, hh⟩ w w' -
    rw [hh, hh, h.le_iff_le]
    rfl

/-- Out of a connected space with finitely many strata, which are all met, the families constant in
the parameter are exactly the conically smooth open embeddings. -/
theorem const_iff_openEmbedding [PreconnectedSpace X.carrier] [Finite X.toStratifiedSpace.poset]
    (hs : Function.Surjective X.toStratifiedSpace.strat) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : X.carrier → Y.carrier) :
    IsOpenEmbeddingFamily E (fun z : E × X.carrier => f z.2) ↔ IsConicallySmoothOpenEmbedding f := by
  refine ⟨fun hf => ?_, fun hf => hf.isOpenEmbeddingFamily E⟩
  obtain ⟨-, ⟨h, hh⟩, -⟩ := (iff_posetMap_of_connected _).1 hf
  refine slice_strict hf 0 ⟨⟨f, (slice hf 0).1.continuous⟩, ⟨fun p => h ⟨p, hs p⟩,
    continuous_of_monotone_of_finite fun p q hpq => h.monotone hpq⟩, fun x => hh (0, x)⟩
    (fun _ => rfl) fun x x' => ?_
  exact (hf.strat_le_iff 0 (PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ x')).1

/-- Every singular manifold is isomorphic to one, with the same points, stratified over the sum of
the posets of its components, out of which every family lies over a map of the whole posets. -/
theorem exists_iso_orderHom (X : ConicallySmoothStratifiedSpace) :
    ∃ (X' : ConicallySmoothStratifiedSpace) (e : X'.carrier ≃ₜ X.carrier),
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
        IsOpenEmbeddingFamily E (fun z : E × X'.carrier => e z.2) ∧
        IsOpenEmbeddingFamily E (fun z : E × X.carrier => e.symm z.2) ∧
        ∀ (Y : ConicallySmoothStratifiedSpace) (f : E × X'.carrier → Y.carrier),
          IsOpenEmbeddingFamily E f →
            ∃ b : X'.toStratifiedSpace.poset →o Y.toStratifiedSpace.poset, ∀ z,
              WithUpper.ofUpper (Y.toStratifiedSpace.strat (f z)) =
                b (WithUpper.ofUpper (X'.toStratifiedSpace.strat z.2)) :=
  FurtherTheory.StratifiedHomology.exists_iso_orderHom X

/-- The map of the posets has to reflect the order: the line cut at a point, its half-lines in two
strata, is not embedded by the identity in the one where they are one stratum, though the identity is
conically smooth with its inverse and lies over a map of the posets. -/
theorem not_merge : ¬ IsOpenEmbeddingFamily (X := splitLegs) (Y := Conical.coneFiniteSet Bool) ℝ
    fun z : ℝ × OpenCone Bool => z.2 := fun h => by
  have hle := (h.strat_le_iff 0 (a := OpenCone.mk 1 true) (b := OpenCone.mk 1 false)
    (PreconnectedSpace.connectedComponent_eq_univ (X := OpenCone Bool) _ ▸ mem_univ _)).1 le_rfl
  rw [strat_splitLegs one_pos, strat_splitLegs one_pos] at hle
  have := congrArg (fun p : Conical.Antichain₂ => p.1.1)
    (Conical.antichain₂_eq_of_le (WithBot.coe_le_coe.1 hle))
  simp [Conical.apart] at this

/-- There has to be a map of the posets: the identity is no embedding in the other direction. -/
theorem not_split : ¬ IsOpenEmbeddingFamily (X := Conical.coneFiniteSet Bool) (Y := splitLegs) ℝ
    fun z : ℝ × OpenCone Bool => z.2 := fun h => by
  have hle := (h.strat_le_iff 0 (a := OpenCone.mk 1 true) (b := OpenCone.mk 1 false)
    (PreconnectedSpace.connectedComponent_eq_univ (X := OpenCone Bool) _ ▸ mem_univ _)).2 le_rfl
  rw [strat_splitLegs one_pos, strat_splitLegs one_pos] at hle
  have := congrArg (fun p : Conical.Antichain₂ => p.1.1)
    (Conical.antichain₂_eq_of_le (WithBot.coe_le_coe.1 hle))
  simp [Conical.apart] at this

open FurtherTheory FurtherTheory.StratifiedHomology ConicallySmoothStratifiedSpace in
/-- The order of the strata has to be kept on each component, not only near each point.  The plane
stratified by a line, without a point of the line, is connected.  The two half-lines of the line may
be one stratum or two, and near each point this makes no difference. -/
theorem exists_locally_not_family :
    ∃ (X Y : ConicallySmoothStratifiedSpace) (f : X.carrier → Y.carrier), IsOpenEmbedding f ∧
      (∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U,
        (Y.toStratifiedSpace.strat (f a) ≤ Y.toStratifiedSpace.strat (f b) ↔
          X.toStratifiedSpace.strat a ≤ X.toStratifiedSpace.strat b)) ∧
      (∀ x, ∃ φ ∈ X.charts, x ∈ range φ.map ∧
        (⟨φ.dim, φ.link, φ.str, f ∘ φ.map⟩ :
          BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts) ∧
      ¬ IsOpenEmbeddingFamily ℝ fun z : ℝ × X.carrier => f z.2 := by
  classical
  have : CompactSpace (Conical.finiteSet Bool).carrier := inferInstanceAs (CompactSpace Bool)
  have : ParacompactSpace (ℝ × (Conical.coneFiniteSet Bool).carrier) :=
    ConicallySmoothStructure.paracompactSpace_prod_openCone
      (L := (Conical.finiteSet Bool).toStratifiedSpace) ℝ
  let P := lineProduct (Conical.coneFiniteSet Bool)
  let U : Set (ℝ × OpenCone Bool) := {(0, OpenCone.apex)}ᶜ
  have hU : IsOpen (X := P.carrier) U := isOpen_compl_singleton (X := P.carrier)
  have := P.paracompactSpace_opens ⟨U, hU⟩
  let X := P.openSubspace hU
  let t : X.carrier → ℝ := fun z => z.1.1
  let c : X.carrier → OpenCone Bool := fun z => z.1.2
  have htc : Continuous t :=
    continuous_fst.comp (continuous_subtype_val (p := fun z : P.carrier => z ∈ U))
  have hcc : Continuous c :=
    continuous_snd.comp (continuous_subtype_val (p := fun z : P.carrier => z ∈ U))
  have ht : ∀ z, c z = OpenCone.apex → t z ≠ 0 := fun z hz h => z.2 (Prod.ext h hz)
  have hX : ∀ a b, X.toStratifiedSpace.strat a ≤ X.toStratifiedSpace.strat b ↔
      (c b = OpenCone.apex → c a = OpenCone.apex) := by
    have h1 : ∀ {r : ℝ≥0} (i : Bool), 0 < r →
        (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (OpenCone.mk r i) =
          WithUpper.toUpper ((PUnit.unit : PUnit) : WithBot PUnit) := fun i hr => if_neg hr.ne'
    intro a b
    change (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (c a) ≤
      (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (c b) ↔ _
    rcases OpenCone.eq_apex_or_eq_mk (c a) with ha | ⟨r, i, hr, ha⟩
    · exact iff_of_true (ha ▸ (bot_le : (⊥ : WithBot PUnit) ≤ _)) fun _ => ha
    · have hna : c a ≠ OpenCone.apex := fun h => hr.ne' (OpenCone.mk_eq_apex_iff.1 (ha ▸ h))
      rcases OpenCone.eq_apex_or_eq_mk (c b) with hb | ⟨r', i', hr', hb⟩
      · refine iff_of_false (fun h => ?_) fun h => hna (h hb)
        rw [ha, h1 i hr, hb] at h
        exact WithBot.not_coe_le_bot _ h
      · refine iff_of_true ?_ fun h => (hr'.ne' (OpenCone.mk_eq_apex_iff.1 (hb ▸ h))).elim
        rw [ha, h1 i hr, hb, h1 i' hr']
        exact le_rfl
  let s : X.carrier → WithTop Conical.Antichain₂ := fun z =>
    if c z = OpenCone.apex then Conical.apart (decide (0 < t z)) else ⊤
  have hs : ∀ a b, s a ≤ s b ↔
      (c b = OpenCone.apex → c a = OpenCone.apex ∧ (0 < t a ↔ 0 < t b)) := by
    intro a b
    by_cases hb : c b = OpenCone.apex
    · by_cases ha : c a = OpenCone.apex
      · simp only [s, if_pos ha, if_pos hb, WithTop.coe_le_coe]
        refine ⟨fun h _ => ⟨ha, ?_⟩, fun h => ?_⟩
        · have := congrArg (fun p : Conical.Antichain₂ => p.1.1) (Conical.antichain₂_eq_of_le h)
          simpa [Conical.apart] using this
        · simp [(h hb).2]
      · simp [s, if_neg ha, if_pos hb, ha, hb]
    · simp [s, if_neg hb, hb]
  have hev : ∀ z, ∀ᶠ w in nhds z, s z ≤ s w := by
    intro z
    by_cases hz : c z = OpenCone.apex
    · rcases lt_or_gt_of_ne (ht z hz) with h | h
      · filter_upwards [htc.continuousAt.eventually_lt_const h] with w hw
        exact (hs z w).2 fun _ => ⟨hz, iff_of_false h.not_gt hw.not_gt⟩
      · filter_upwards [htc.continuousAt.eventually_const_lt h] with w hw
        exact (hs z w).2 fun _ => ⟨hz, iff_of_true h hw⟩
    · filter_upwards [(isClosed_singleton.preimage hcc).isOpen_compl.mem_nhds hz] with w hw
      exact (hs z w).2 fun h => (hw h).elim
  let s' : C(X.carrier, WithUpper (WithTop Conical.Antichain₂)) :=
    ⟨fun z => WithUpper.toUpper (s z), by
      refine IsUpper.continuous_iff_Iic.2 fun w => isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 ?_)
      intro z hz
      filter_upwards [hev z] with w' hw' h
      exact hz (hw'.trans h)⟩
  have hs' : Continuous fun x => WithUpperSet.toUpperSet (WithUpper.ofUpper (s' x)) :=
    WithUpperSet.continuous_toUpperSet_iff.2 hev
  have : Finite (relabelled X hs').poset := inferInstanceAs (Finite (Option Conical.Antichain₂))
  obtain ⟨r, hr⟩ := (relabelled X hs').exists_hasRank
  have hle : ∀ φ ∈ X.charts, ∀ x ∈ range φ.map, ∀ y ∈ range φ.map,
      (s' x ≤ s' y ↔ X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat y) := by
    rintro φ hφ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine (hs _ _).trans (Iff.trans ?_ (hX _ _).symm)
    refine forall_congr' fun hy => and_iff_left_of_imp fun hx => ?_
    have hsing : ∀ p, c (φ.map (p, OpenCone.apex)) = OpenCone.apex := fun p =>
      (hX _ _).1 (strat_apex_le hφ p x) hx
    have hapex : ∀ z, c (φ.map z) = OpenCone.apex → z.2 = OpenCone.apex := fun z hz =>
      (X.str.isStratifiedOpenEmbedding_map hφ).snd_eq_apex (p := 0)
        (le_antisymm ((hX _ _).2 fun _ => hz) ((hX _ _).2 fun _ => hsing 0))
    have key : ∀ p q, 0 < t (φ.map (p, OpenCone.apex)) → 0 < t (φ.map (q, OpenCone.apex)) := by
      intro p q h
      by_contra h'
      obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge
        (f := fun p => t (φ.map (p, OpenCone.apex))) (c := 0)
        (htc.comp ((X.str.isOpenEmbedding_map hφ).continuous.comp
          (continuous_id.prodMk continuous_const))) ⟨q, not_lt.1 h'⟩ ⟨p, h.le⟩
      exact ht _ (hsing v) hv
    obtain ⟨p, a⟩ := x
    obtain ⟨q, b⟩ := y
    obtain rfl : a = OpenCone.apex := hapex (p, a) hx
    obtain rfl : b = OpenCone.apex := hapex (q, b) hy
    exact ⟨key p q, key q p⟩
  obtain ⟨b, hb⟩ := exists_structure_relabelled hr hle
  refine ⟨X, ⟨relabelled X hs', b⟩, id, IsOpenEmbedding.id, fun x => ?_, fun x => ?_, fun hf => ?_⟩
  · obtain ⟨φ, hφ, hx⟩ := X.str.exists_mem_range_map x
    exact ⟨_, (X.str.isOpenEmbedding_map hφ).isOpen_range, hx, hle φ hφ⟩
  · obtain ⟨φ, hφ, hx⟩ := X.str.exists_mem_range_map x
    obtain ⟨ψ, hψ, hsurj, hr⟩ := X.str.exists_chart_surjective hφ
    exact ⟨ψ, hψ, hr.symm ▸ hx, hb ψ hψ hsurj⟩
  · let γ : ℝ → X.carrier := fun r => ⟨(r, OpenCone.mk (Real.toNNReal (1 - r ^ 2)) true), fun h => by
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      simpa using OpenCone.mk_eq_apex_iff.1 h⟩
    have hγ : Continuous γ := by
      refine Continuous.subtype_mk (p := fun z : P.carrier => z ∈ U) (continuous_id.prodMk
        (OpenCone.continuous_mk.comp (Continuous.prodMk ?_ continuous_const))) _
      exact continuous_real_toNNReal.comp (by fun_prop)
    have hc : ∀ r : ℝ, r ^ 2 = 1 → c (γ r) = OpenCone.apex := fun r hr =>
      OpenCone.mk_eq_apex_iff.2 (by simp [hr])
    have h := (hf.strat_le_iff 0 ((isPreconnected_range hγ).subset_connectedComponent
      ⟨1, rfl⟩ ⟨-1, rfl⟩)).2 ((hX _ _).2 fun _ => hc 1 (by norm_num))
    have h' := ((hs _ _).1 h (hc (-1) (by norm_num))).2
    have : ¬ (0 : ℝ) < -1 := by norm_num
    exact this (h'.1 one_pos)

open Conical in
/-- Two points of two incomparable strata embed onto two points of one stratum. -/
theorem apart_to_one_stratum :
    IsOpenEmbeddingFamily (X := pointsApart) (Y := Conical.finiteSet Bool) ℝ
      fun z : ℝ × Bool => z.2 := by
  have hsub : ∀ {A : StratifiedSpace.{0}} {n : ℕ}
      (m : EuclideanSpace ℝ (Fin n) × OpenCone A.carrier → Bool), Function.Injective m →
        IsEmpty A.carrier ∧ Subsingleton (EuclideanSpace ℝ (Fin n)) := by
    intro A n m hm
    refine ⟨isEmpty_link (K := Bool) m hm, ?_⟩
    have hfin : Finite (EuclideanSpace ℝ (Fin n) × OpenCone A.carrier) :=
      Finite.of_injective m hm
    by_contra hn
    rw [not_subsingleton_iff_nontrivial] at hn
    have : Infinite (EuclideanSpace ℝ (Fin n)) := Module.Free.infinite ℝ _
    have : Infinite (EuclideanSpace ℝ (Fin n) × OpenCone A.carrier) :=
      Infinite.of_injective (fun p => (p, OpenCone.apex)) fun _ _ e => congrArg Prod.fst e
    exact not_finite (EuclideanSpace ℝ (Fin n) × OpenCone A.carrier)
  refine isOpenEmbeddingFamily_iff.2 ⟨IsOpenEmbedding.id, fun (w : ℝ × Bool) (w' : ℝ × Bool) hw => ?_,
    fun φ _ ψ hψ g _ => ?_, fun k _ φ _ ψ hψ g _ => ?_⟩
  · have h : w'.2 ∈ connectedComponent w.2 := continuous_snd.mapsTo_connectedComponent w hw
    rw [connectedComponent_eq_singleton, mem_singleton_iff] at h
    exact iff_of_true (h ▸ le_rfl) (h ▸ le_rfl)
  · obtain ⟨_, _⟩ := hsub ψ.map ((Conical.finiteSet Bool).str.isOpenEmbedding_map hψ).injective
    exact smoothOn_subsingleton _ _ _ _
  · obtain ⟨_, _⟩ := hsub ψ.map (pointsApart.str.isOpenEmbedding_map hψ).injective
    exact smoothOn_subsingleton _ _ _ _

/-- The line stratified at a point has no family into a manifold: its strata are not locally
constant. -/
theorem not_singular_to_smooth (n : ℕ)
    (f : E × OpenCone Bool → EuclideanSpace ℝ (Fin n)) :
    ¬ IsOpenEmbeddingFamily (X := Conical.coneFiniteSet Bool) (Y := Conical.euclidean n) E f := by
  intro hf
  have hc : IsLocallyConstant fun r : ℝ≥0 =>
      (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (OpenCone.mk r true) :=
    (hf.isLocallyConstant_strat (fun _ _ _ _ => rfl)).comp_continuous
      (OpenCone.continuous_mk.comp (continuous_id.prodMk continuous_const))
  have h := hc.apply_eq_of_preconnectedSpace (0 : ℝ≥0) 1
  have h0 : (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (OpenCone.mk (0 : ℝ≥0) true) =
      WithUpper.toUpper (⊥ : WithBot PUnit) := if_pos rfl
  have h1 : (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (OpenCone.mk (1 : ℝ≥0) true) =
      WithUpper.toUpper ((PUnit.unit : PUnit) : WithBot PUnit) := if_neg one_ne_zero
  exact WithBot.bot_ne_coe (congrArg WithUpper.ofUpper (h0.symm.trans (h.trans h1)))

/-- A family out of a Euclidean space stays in one stratum, so it is no refinement: none covers
both the point and a leg of the line stratified at a point. -/
theorem not_smooth_onto_singular
    (f : E × EuclideanSpace ℝ (Fin 1) → OpenCone Bool)
    (hf : IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.coneFiniteSet Bool) E f) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (OpenCone.mk 0 true)
  obtain ⟨b, hb⟩ := hsurj (OpenCone.mk 1 true)
  have h0 : (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (f a) =
      WithUpper.toUpper (⊥ : WithBot PUnit) := by
    rw [ha]
    exact if_pos rfl
  have h1 : (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (f b) =
      WithUpper.toUpper ((PUnit.unit : PUnit) : WithBot PUnit) := by
    rw [hb]
    exact if_neg one_ne_zero
  let c : C(E × EuclideanSpace ℝ (Fin 1), E × (Conical.euclidean 1).carrier) := ⟨id, continuous_id⟩
  have hab : (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (f a) =
      (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (f b) :=
    hf.strat_apply_eq c (fun _ _ => rfl) a b
  exact WithBot.bot_ne_coe (congrArg WithUpper.ofUpper (h0.symm.trans (hab.trans h1)))

/-! ### Charts -/

/-- An open embedding with conically smooth inverse is a family constant in the parameter. -/
theorem of_openEmbedding (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X.carrier → Y.carrier} (hf : IsConicallySmoothMap f)
    (he : IsOpenEmbedding f)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x')
    (hinv : ∀ χ ∈ Y.charts, ∀ φ ∈ X.charts,
      ∀ l : EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier →
          EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier,
        EqOn (f ∘ φ.map ∘ l) χ.map (χ.map ⁻¹' (f '' range φ.map)) →
          conicallySmoothLevel.SmoothOn χ.str φ.str (EuclideanSpace ℝ (Fin χ.dim))
            (EuclideanSpace ℝ (Fin φ.dim)) (χ.map ⁻¹' (f '' range φ.map)) l) :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 :=
  isOpenEmbeddingFamily_const E hf he hle hinv

/-- A leg of the line stratified at a point is a family into it, constant in the parameter. -/
theorem exists_leg (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ f : E × EuclideanSpace ℝ (Fin 1) → (Conical.coneFiniteSet Bool).toStratifiedSpace.carrier,
      IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.coneFiniteSet Bool) E f := by
  let leg : BasicChart ConicallySmoothStructure (Conical.coneFiniteSet Bool).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 2) (Conical.legChart true 0 1)
  have : IsEmpty leg.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  exact ⟨_, isOpenEmbeddingFamily_chart (φ := leg) (Set.mem_image_of_mem
    (BasicChart.mapStr fun _ => toStructure 2)
    ((Conical.exists_coneFiniteSet Bool).choose_spec (Or.inr ⟨true, 0, 1, one_pos, rfl⟩))) E⟩

/-- The line stratified at a point has a family into itself which fixes that point and takes
everything to within distance one of it. -/
theorem exists_singular_nonsurjective (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ f : E × OpenCone Bool → OpenCone Bool,
      IsOpenEmbeddingFamily (X := Conical.coneFiniteSet Bool) (Y := Conical.coneFiniteSet Bool)
          E f ∧
        (∀ t, f (t, OpenCone.apex) = OpenCone.apex) ∧ ∀ z, OpenCone.mk 1 true ≠ f z :=
  ⟨_, Conical.isOpenEmbeddingFamily_shrink Bool E one_pos, fun _ => Conical.shrink_apex 1,
    fun z h => by
      have hlt := Conical.radius_shrink_lt one_pos z.2
      rw [← h, OpenCone.radius_mk] at hlt
      exact lt_irrefl _ hlt⟩

open FurtherTheory.StratifiedHomology

/-- A map, constant in the parameter, is a family exactly when it is an open embedding which carries
charts to charts and on each component keeps the order of the strata. -/
theorem iff_charts (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X.carrier → Y.carrier) :
    IsOpenEmbeddingFamily E (fun z : E × X.carrier => f z.2) ↔
      IsOpenEmbedding f ∧
        (∀ φ ∈ X.charts, Function.Surjective φ.link.strat →
          (⟨φ.dim, φ.link, φ.str, f ∘ φ.map⟩ :
            BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts) ∧
        ∀ x, ∀ y ∈ connectedComponent x,
          (Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f y) ↔
            X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat y) := by
  refine ⟨fun hf => ⟨(slice hf 0).1, fun φ hφ hs => comp_mem_charts hf 0 hφ hs, (slice hf 0).2⟩,
    fun ⟨hf, h, hle⟩ => isOpenEmbeddingFamily_of_components hf hle (fun x => ?_) E⟩
  obtain ⟨φ, hφ, hs, p, rfl⟩ := exists_surjective_locus_chart x
  exact ⟨φ, hφ, mem_range_self _, h φ hφ hs⟩

/-- The strata of `X` are indexed by their dimensions: the usual choice of the poset. -/
def IsByDimension (X : ConicallySmoothStratifiedSpace) (d : X.toStratifiedSpace.poset ↪o ℕ) :
    Prop :=
  ∀ φ ∈ X.charts, ∀ p,
    d (WithUpper.ofUpper (X.toStratifiedSpace.strat (φ.map (p, OpenCone.apex)))) = φ.dim

/-- With the strata indexed by their dimensions the families are exactly the open embeddings over
the identity of the posets which are conically smooth with conically smooth inverse. -/
theorem iff_of_isByDimension {d : X.toStratifiedSpace.poset ↪o ℕ} (hd : IsByDimension X d)
    {d' : Y.toStratifiedSpace.poset ↪o ℕ} (hd' : IsByDimension Y d')
    (f : E × X.carrier → Y.carrier) :
    IsOpenEmbeddingFamily E f ↔
      IsOpenEmbedding (fun z => (z.1, f z)) ∧
        (∀ z, d' (WithUpper.ofUpper (Y.toStratifiedSpace.strat (f z))) =
          d (WithUpper.ofUpper (X.toStratifiedSpace.strat z.2))) ∧
        IsConicallySmoothFamilyOn E univ f ∧
        ∀ k : E × Y.carrier → X.carrier, (∀ z, k (z.1, f z) = z.2) →
          IsConicallySmoothFamilyOn E (range fun z => (z.1, f z)) k := by
  refine ⟨fun hf => ⟨hf.1, fun ⟨t, x⟩ => ?_, hf.2.2⟩, fun ⟨he, h, hs⟩ => isOpenEmbeddingFamily_iff.2
    ⟨he, fun w w' _ => ?_, hs⟩⟩
  · obtain ⟨φ, hφ, hs, p, rfl⟩ := exists_surjective_locus_chart x
    exact (hd' _ (comp_mem_charts hf t hφ hs) p).trans (hd φ hφ p).symm
  · have key : WithUpper.ofUpper (Y.toStratifiedSpace.strat (f w)) ≤
        WithUpper.ofUpper (Y.toStratifiedSpace.strat (f w')) ↔
          WithUpper.ofUpper (X.toStratifiedSpace.strat w.2) ≤
            WithUpper.ofUpper (X.toStratifiedSpace.strat w'.2) := by
      rw [← d'.le_iff_le, ← d.le_iff_le, h, h]
    exact key

/-- The line stratified at a point is so stratified: the point has dimension zero, the legs have
dimension one. -/
theorem isByDimension_line :
    ∃ d, IsByDimension (Conical.coneFiniteSet Bool) d := by
  let d : WithBot PUnit ↪o ℕ := OrderEmbedding.ofMapLEIff (WithBot.recBotCoe 0 fun _ => 1)
    fun a b => by
      induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;> simp
  refine ⟨d, fun φ hφ p => ?_⟩
  rcases OpenCone.eq_apex_or_eq_mk (φ.map (p, OpenCone.apex)) with h | ⟨t, b, ht, h⟩
  · have h0 := dim_eq_of_apex hφ (Conical.identityChart_mem_coneFiniteSet Bool) (p := p) (q := 0) h
    rw [h, h0]
    rfl
  · let leg : BasicChart ConicallySmoothStructure (Conical.coneFiniteSet Bool).toStratifiedSpace :=
      BasicChart.mapStr (fun _ => toStructure 2)
        (Conical.legChart b (EuclideanSpace.single 0 (Real.log t)) 1)
    have hleg : leg ∈ (Conical.coneFiniteSet Bool).charts :=
      Set.mem_image_of_mem (BasicChart.mapStr fun _ => toStructure 2)
        ((Conical.exists_coneFiniteSet Bool).choose_spec (Or.inr ⟨b, _, 1, one_pos, rfl⟩))
    have hmap : leg.map (0, OpenCone.apex) = OpenCone.mk t b := by
      show OpenCone.mk (Real.toNNReal (Real.exp (OpenPartialHomeomorph.univBall
        (EuclideanSpace.single (0 : Fin 1) (Real.log t)) 1 0 0))) b = _
      rw [OpenPartialHomeomorph.univBall_apply_zero]
      simp [Real.exp_log (NNReal.coe_pos.2 ht)]
    rw [h, dim_eq_of_apex hφ hleg (p := p) (q := 0) (h.trans hmap.symm)]
    have hs : (Conical.coneFiniteSet Bool).toStratifiedSpace.strat (OpenCone.mk t b) =
        WithUpper.toUpper ((PUnit.unit : PUnit) : WithBot PUnit) := if_neg ht.ne'
    rw [hs]
    rfl

/-! ### Euclidean spaces -/

/-- Smooth families of maps of Euclidean spaces, read on an open set. -/
theorem contDiffOn_of_family [FiniteDimensional ℝ E] {m n : ℕ}
    {S : Set (E × EuclideanSpace ℝ (Fin m))} (hS : IsOpen S)
    {f : E × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : IsConicallySmoothFamilyOn (X := Conical.euclidean m) (Y := Conical.euclidean n) E S f) :
    ContDiffOn ℝ (⊤ : ℕ∞) f S := by
  let τm : BasicChart ConicallySmoothStructure (Conical.euclidean m).toStratifiedSpace :=
    ⟨m, StratifiedSpace.empty, toStructure 1 Conical.emptyLink₁, fun z => z.1⟩
  let τn : BasicChart ConicallySmoothStructure (Conical.euclidean n).toStratifiedSpace :=
    ⟨n, StratifiedSpace.empty, toStructure 1 Conical.emptyLink₁, fun z => z.1⟩
  have : IsEmpty τm.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty τn.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have hs := hf τm (Conical.identityChart_mem_euclidean m) τn
    (Conical.identityChart_mem_euclidean n) (fun z => (f (τm.prodMap E z), OpenCone.apex))
    fun z _ => rfl
  have hU : τm.prodMap E ⁻¹' (S ∩ f ⁻¹' range τn.map) = τm.prodMap E ⁻¹' S := by
    ext z
    exact ⟨fun h => h.1, fun h => ⟨h, (f (τm.prodMap E z), OpenCone.apex), rfl⟩⟩
  replace hs := hs.mono hU.ge
  exact (contDiffOn_of_smoothOn (hS.preimage (Topology.continuous_prodMap
    (Conical.identityChart_mem_euclidean m))) hs).congr fun p _ => rfl

/-- Between Euclidean spaces a family is a smooth map which gives an open embedding over the
parameters whose inverse is smooth. -/
theorem iff_contDiff [FiniteDimensional ℝ E] {m n : ℕ}
    (f : E × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    IsOpenEmbeddingFamily (X := Conical.euclidean m) (Y := Conical.euclidean n) E f ↔
      IsOpenEmbedding (fun z : E × EuclideanSpace ℝ (Fin m) => (z.1, f z)) ∧
        ContDiff ℝ (⊤ : ℕ∞) f ∧
        ∀ k : E × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
          (∀ z, k (z.1, f z) = z.2) →
            ContDiffOn ℝ (⊤ : ℕ∞) k (range fun z : E × EuclideanSpace ℝ (Fin m) => (z.1, f z)) := by
  constructor
  · rintro ⟨he, -, hs, hk⟩
    exact ⟨he, contDiffOn_univ.1 (contDiffOn_of_family isOpen_univ hs),
      fun k h => contDiffOn_of_family he.isOpen_range (hk k h)⟩
  · rintro ⟨he, hs, hk⟩
    refine isOpenEmbeddingFamily_iff.2
      ⟨he, fun _ _ _ => Iff.rfl,
        Conical.isConicallySmoothFamilyOn_euclidean isOpen_univ hs.contDiffOn, fun k h => ?_⟩
    exact Conical.isConicallySmoothFamilyOn_euclidean he.isOpen_range (hk k h)

/-- The line embeds onto each of its half-lines. -/
theorem halfLine {c : ℝ} (hc : c ≠ 0) :
    IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.euclidean 1) ℝ
      fun z : ℝ × EuclideanSpace ℝ (Fin 1) =>
        EuclideanSpace.single (0 : Fin 1) (c * Real.exp (z.2 0)) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have he : ∀ r, EuclideanSpace.single (0 : Fin 1) r = e.symm r := fun r =>
    e.injective (by simp [e])
  have hopen : IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin 1) =>
      EuclideanSpace.single (0 : Fin 1) (c * Real.exp (x 0)) := by
    simp only [he]
    exact e.symm.toHomeomorph.isOpenEmbedding.comp ((Homeomorph.mulLeft₀ c hc).isOpenEmbedding.comp
      (Real.isOpenEmbedding_exp.comp e.toHomeomorph.isOpenEmbedding))
  refine (iff_contDiff _).2 ⟨IsOpenEmbedding.id.prodMap hopen, ?_, fun k hk => ?_⟩
  · simp only [he]
    exact e.symm.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp (e.contDiff.comp contDiff_snd)))
  · have hlog : ∀ z : ℝ × EuclideanSpace ℝ (Fin 1),
        e (EuclideanSpace.single (0 : Fin 1) (c * Real.exp (z.2 0))) / c = Real.exp (e z.2) :=
      fun z => by rw [he, e.apply_symm_apply, mul_div_cancel_left₀ _ hc]; rfl
    refine (e.symm.contDiff.comp_contDiffOn (((e.contDiff.comp contDiff_snd).div_const
      c).contDiffOn.log ?_)).congr ?_
    · rintro _ ⟨z, rfl⟩
      exact (hlog z).symm ▸ (Real.exp_pos _).ne'
    · rintro _ ⟨z, rfl⟩
      refine (hk z).trans (e.symm_apply_eq.2 ?_ |>.symm)
      exact (congrArg Real.log (hlog z)).trans (Real.log_exp _)

open ConicallySmoothStratifiedSpace in
/-- Two lines, whose strata are incomparable, embed together in the one stratum of a line. -/
theorem two_lines_to_line :
    IsOpenEmbeddingFamily (X := disjointUnion fun _ : Bool => Conical.euclidean 1)
      (Y := Conical.euclidean 1) ℝ fun z : ℝ × Σ _ : Bool, EuclideanSpace ℝ (Fin 1) =>
        EuclideanSpace.single (0 : Fin 1) ((if z.2.1 then 1 else -1) * Real.exp (z.2.2 0)) := by
  refine (coproduct_iff (fun _ : Bool => Conical.euclidean 1) _).2
    ⟨fun b => halfLine (c := if b then 1 else -1) (by split_ifs <;> norm_num), fun b b' hb t => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨(x : EuclideanSpace ℝ (Fin 1)), rfl⟩ ⟨(y : EuclideanSpace ℝ (Fin 1)), hy⟩
  have h : (if b' then 1 else -1) * Real.exp (y 0) = (if b then 1 else -1) * Real.exp (x 0) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hy
  have hx := Real.exp_pos (x 0)
  have hy' := Real.exp_pos (y 0)
  cases b <;> cases b' <;> simp at h hb <;> linarith

/-- The translations of the line are a family over it. -/
theorem translations :
    IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.euclidean 1) ℝ
      fun z : ℝ × EuclideanSpace ℝ (Fin 1) =>
        z.2 + z.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  let e : ℝ × EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ × EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun z => (z.1, z.2 + z.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      invFun := fun z => (z.1, z.2 - z.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      left_inv := fun z => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun z => Prod.ext rfl (sub_add_cancel _ _)
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.add (continuous_fst.smul continuous_const))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub (continuous_fst.smul continuous_const)) }
  refine (iff_contDiff _).2 ⟨e.isOpenEmbedding,
    contDiff_snd.add (contDiff_fst.smul contDiff_const), fun k hk => ?_⟩
  refine (contDiff_snd.sub (contDiff_fst.smul (contDiff_const
    (c := EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))).contDiffOn.congr ?_
  rintro _ ⟨z, rfl⟩
  exact (hk z).trans
    (add_sub_cancel_right z.2 (z.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).symm

/-- The translations by `|t|` are no family, though each is an open embedding. -/
theorem not_translations_abs :
    ¬ IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.euclidean 1) ℝ
      fun z : ℝ × EuclideanSpace ℝ (Fin 1) =>
        z.2 + |z.1| • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  intro h
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ =>
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (0 + |t| • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
      (((iff_contDiff _).1 h).2.1.comp
        (contDiff_id.prodMk (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin 1))))))
  refine not_differentiableAt_abs_zero
    ((hd.differentiable (by simp)).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
  simp

/-- The cube of the line, constant in the parameter, is no family: its inverse is not smooth. -/
theorem not_cube :
    ¬ IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.euclidean 1) ℝ
      fun z : ℝ × EuclideanSpace ℝ (Fin 1) => (z.2 0) ^ 2 • z.2 := by
  intro h
  obtain ⟨he, -, hk⟩ := (iff_contDiff _).1 h
  obtain ⟨k, hk'⟩ : ∃ k : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      ∀ z : ℝ × EuclideanSpace ℝ (Fin 1), k (z.1, (z.2 0) ^ 2 • z.2) = z.2 :=
    Topology.exists_inverse (X := Conical.euclidean 1) (Y := Conical.euclidean 1)
      (f := fun z : ℝ × EuclideanSpace ℝ (Fin 1) => (z.2 0) ^ 2 • z.2) he
      fun _ => (0 : EuclideanSpace ℝ (Fin 1))
  let cube : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun p => (p 0) ^ 2 • p
  have hc : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
    simpa using ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := 0)).pow 2
  have hd : HasFDerivAt (fun p => ((0 : ℝ), cube p))
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1)) 0 :=
    ((hasFDerivAt_const (0 : ℝ) 0).prodMk
      ((hc.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1)))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp) :
          HasFDerivAt cube
            (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0)).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  have hk0 : DifferentiableAt ℝ k ((0 : ℝ), cube 0) :=
    ((hk k hk').contDiffAt (he.isOpen_range.mem_nhds ⟨((0 : ℝ), 0), rfl⟩)).differentiableAt
      (by simp)
  have hcomp := hk0.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 1)) hd
  rw [ContinuousLinearMap.comp_zero] at hcomp
  replace hcomp := hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => (hk' ((0 : ℝ), p)).symm :
      id =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin 1))] _)
  have heq := DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id 0))
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) heq

/-- The cube root of the line, constant in the parameter, is no family: it is not smooth, though
it is an open embedding with smooth inverse. -/
theorem not_cube_root (e : EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1))
    (he : ∀ p, e p = (p 0) ^ 2 • p) :
    ¬ IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.euclidean 1) ℝ
      fun z : ℝ × EuclideanSpace ℝ (Fin 1) => e.symm z.2 := by
  intro h
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun p : EuclideanSpace ℝ (Fin 1) => e.symm p :=
    ((iff_contDiff _).1 h).2.1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hc : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
    simpa using ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := 0)).pow 2
  have hd : HasFDerivAt (fun p => e p)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [funext he]
    exact (hc.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1)))).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  have hcomp := ((hs.differentiable (by simp)).differentiableAt (x := e 0)).hasFDerivAt.comp
    (0 : EuclideanSpace ℝ (Fin 1)) hd
  rw [ContinuousLinearMap.comp_zero] at hcomp
  replace hcomp := hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => (e.symm_apply_apply p).symm :
      id =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin 1))] _)
  have heq := DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id 0))
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) heq

/-- The constant maps of the line are no family. -/
theorem not_const :
    ¬ IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.euclidean 1) ℝ
      fun _ : ℝ × EuclideanSpace ℝ (Fin 1) => (0 : EuclideanSpace ℝ (Fin 1)) := by
  intro h
  have := h.1.injective (a₁ := ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
    (a₂ := ((0 : ℝ), EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) rfl
  simpa using congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin 1) => z.2 0) this

end ConicalFamilyTest

end Topology

end
