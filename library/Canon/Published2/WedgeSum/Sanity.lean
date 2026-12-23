import Canon.BoxMap.Basic.Sanity
import Canon.Published2.WedgeSum
import Canon.Topology.Homotopy.WellPointed
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Tests for the wedge sum

* Based maps out of the wedge sum are families of based maps out of the summands: the wedge sum is
  the coproduct of pointed spaces.
* The summands are embedded, two of them meet in the base point alone, and together they cover the
  wedge sum. The disjoint union has the wedge sum as a quotient when there is a summand.
* The wedge sum of no space is a point. For finitely many spaces the wedge sum is embedded in the
  product, as the union of the coordinate axes through the base point.
* The wedge sum is the one that the library has for based spaces, and for copies of one sphere it is
  the quotient of boxes by their boundaries.
-/

namespace Published2.WedgeSum.Tests

open Topology

universe u v w

variable {J : Type v} {X : J → Type u} [∀ j, TopologicalSpace (X j)] (x : ∀ j, X j)

/-- The inclusions preserve base points. -/
theorem inclusion_apply_base (j : J) : inclusion x j (x j) = basePoint x :=
  (Quot.sound ⟨j, rfl, rfl⟩).symm

/-- The quotient map restricts to the inclusions of the summands. -/
theorem ofSigma_apply (j : J) (y : X j) : ofSigma x ⟨j, y⟩ = inclusion x j y :=
  rfl

/-- Every point of the wedge sum is the base point or lies in a summand. -/
theorem eq_or_exists (p : Wedge x) : p = basePoint x ∨ ∃ j y, inclusion x j y = p := by
  induction p using Quot.ind with
  | mk a =>
    rcases a with _ | ⟨j, y⟩
    exacts [Or.inl rfl, Or.inr ⟨j, y, rfl⟩]

/-- A subset of the wedge sum is open when its intersections with the summands are. -/
theorem isOpen_iff (U : Set (Wedge x)) : IsOpen U ↔ ∀ j, IsOpen (inclusion x j ⁻¹' U) := by
  refine ⟨fun h j ↦ h.preimage (inclusion x j).continuous, fun h ↦ ?_⟩
  refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨isOpen_discrete _, isOpen_sigma_iff.2 fun j ↦ h j⟩)

/-- **Universal property**: based maps from the summands to a space extend uniquely to a based map
from the wedge sum. -/
theorem existsUnique_map {Z : Type w} [TopologicalSpace Z] (z : Z) (f : ∀ j, C(X j, Z))
    (hf : ∀ j, f j (x j) = z) :
    ∃! g : C(Wedge x, Z), g (basePoint x) = z ∧ ∀ j, g.comp (inclusion x j) = f j := by
  let g : Wedge x → Z := Quot.lift (Sum.elim (fun _ ↦ z) fun p ↦ f p.1 p.2) (by
    rintro _ _ ⟨j, rfl, rfl⟩
    exact (hf j).symm)
  have hg : Continuous g :=
    continuous_quot_lift _ (continuous_const.sumElim (continuous_sigma fun j ↦ (f j).continuous))
  refine ⟨⟨g, hg⟩, ⟨rfl, fun _ ↦ rfl⟩, fun g' hg' ↦ ContinuousMap.ext fun p ↦ ?_⟩
  rcases eq_or_exists x p with rfl | ⟨j, y, rfl⟩
  exacts [hg'.1, DFunLike.congr_fun (hg'.2 j) y]

/-- The map from the wedge sum to the product that puts each summand on its coordinate axis. -/
theorem exists_toPi [DecidableEq J] : ∃ g : C(Wedge x, ∀ j, X j),
    g (basePoint x) = x ∧ ∀ j y, g (inclusion x j y) = Function.update x j y := by
  obtain ⟨g, ⟨h0, h⟩, -⟩ := existsUnique_map x (Z := ∀ j, X j) x
    (fun j ↦ ⟨Function.update x j, continuous_const.update j continuous_id⟩)
    fun j ↦ Function.update_eq_self j x
  exact ⟨g, h0, fun j y ↦ DFunLike.congr_fun (h j) y⟩

/-- The summands are embedded in the wedge sum. -/
theorem isEmbedding_inclusion (j : J) : IsEmbedding (inclusion x j) := by
  classical
  obtain ⟨g, -, hg⟩ := exists_toPi x
  refine .of_leftInverse (f := fun p ↦ g p j) (fun y ↦ ?_) ?_ (inclusion x j).continuous
  · exact (congrFun (hg j y) j).trans (Function.update_self ..)
  · exact (continuous_apply j).comp g.continuous

/-- Two different summands meet in the base point alone. -/
theorem eq_base_of_inclusion_eq {i j : J} (h : i ≠ j) {a : X i} {b : X j}
    (e : inclusion x i a = inclusion x j b) : a = x i ∧ b = x j := by
  classical
  obtain ⟨g, -, hg⟩ := exists_toPi x
  have e' := congrArg g e
  rw [hg, hg] at e'
  constructor
  · simpa [h] using congrFun e' i
  · simpa [h.symm] using (congrFun e' j).symm

/-- The disjoint union of a nonempty family is mapped onto the wedge sum as a quotient. -/
theorem isQuotientMap_ofSigma [Nonempty J] : IsQuotientMap (ofSigma x) := by
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun U ↦ ?_, fun p ↦ ?_⟩
  · rw [isOpen_iff, isOpen_sigma_iff]
    rfl
  · rcases eq_or_exists x p with rfl | ⟨j, y, rfl⟩
    · exact ⟨⟨Classical.arbitrary J, x _⟩, inclusion_apply_base x _⟩
    · exact ⟨⟨j, y⟩, rfl⟩

/-- The wedge sum of an empty family is a point. -/
theorem subsingleton_wedge [IsEmpty J] : Subsingleton (Wedge x) :=
  ⟨fun p q ↦ by
    have key : ∀ r, r = basePoint x := fun r ↦
      (eq_or_exists x r).resolve_right fun ⟨j, _⟩ ↦ isEmptyElim j
    rw [key p, key q]⟩

/-- The wedge sum of finitely many pointed spaces is the subspace of their product of the points
with at most one coordinate off the base point; for two spaces `X` and `Y` it is
`X × {y₀} ∪ {x₀} × Y`. -/
theorem exists_isEmbedding_pi [Finite J] [Nonempty J] [DecidableEq J] :
    ∃ g : Wedge x → ∀ j, X j, IsEmbedding g ∧
      Set.range g = ⋃ j, Set.range (Function.update x j) := by
  obtain ⟨g, h0, hg⟩ := exists_toPi x
  have hex : ∀ p : Wedge x, ∃ j y, inclusion x j y = p := fun p ↦
    (isQuotientMap_ofSigma x).surjective p |>.imp' _ fun z hz ↦ ⟨z.2, hz⟩
  refine ⟨g, ⟨⟨le_antisymm (continuous_iff_le_induced.1 g.continuous) fun U hU ↦ ?_⟩, ?_⟩, ?_⟩
  · have hU' := (isOpen_iff x U).1 hU
    have hbase : ∀ j, x j ∈ inclusion x j ⁻¹' U ↔ basePoint x ∈ U := fun j ↦ by
      rw [Set.mem_preimage, inclusion_apply_base]
    by_cases hb : basePoint x ∈ U
    · refine ⟨Set.univ.pi fun j ↦ inclusion x j ⁻¹' U,
        isOpen_set_pi Set.finite_univ fun j _ ↦ hU' j, Set.ext fun p ↦ ?_⟩
      rcases eq_or_exists x p with rfl | ⟨j, y, rfl⟩
      · refine iff_of_true ?_ hb
        rw [Set.mem_preimage, h0]
        exact fun j _ ↦ (hbase j).2 hb
      · rw [Set.mem_preimage, hg]
        refine ⟨fun h ↦ by simpa using h j trivial, fun h i _ ↦ ?_⟩
        by_cases hij : i = j
        · subst hij
          simpa using h
        · rw [Function.update_of_ne hij]
          exact (hbase i).2 hb
    · refine ⟨⋃ j, {q | q j ∈ inclusion x j ⁻¹' U},
        isOpen_iUnion fun j ↦ (hU' j).preimage (continuous_apply j), Set.ext fun p ↦ ?_⟩
      rw [Set.mem_preimage, Set.mem_iUnion]
      rcases eq_or_exists x p with rfl | ⟨j, y, rfl⟩
      · rw [h0]
        exact iff_of_false (fun ⟨j, hj⟩ ↦ hb ((hbase j).1 hj)) hb
      · rw [hg]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨j, by simpa using h⟩⟩
        by_cases hij : i = j
        · subst hij
          simpa using hi
        · rw [Set.mem_ofPred_eq, Function.update_of_ne hij] at hi
          exact absurd ((hbase i).1 hi) hb
  · intro p q hpq
    obtain ⟨i, a, rfl⟩ := hex p
    obtain ⟨j, b, rfl⟩ := hex q
    rw [hg, hg] at hpq
    by_cases hij : i = j
    · subst hij
      rw [Function.update_injective x i hpq]
    · have ha : a = x i := by simpa [hij] using congrFun hpq i
      have hb : x j = b := by simpa [Ne.symm hij] using congrFun hpq j
      rw [ha, ← hb, inclusion_apply_base, inclusion_apply_base]
  · refine Set.ext fun q ↦ ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨j, y, rfl⟩ := hex p
      exact Set.mem_iUnion.2 ⟨j, y, (hg j y).symm⟩
    · obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.1 h
      exact ⟨inclusion x j y, hg j y⟩

/-- The wedge sum of based spaces that the library has is this one. -/
theorem exists_homeomorph_iWedge {J : Type u} (X : J → PointedTopCat.{u}) :
    ∃ e : (PointedTopCat.iWedge X).right ≃ₜ Wedge fun j ↦ (X j).pt,
      e (PointedTopCat.iWedge X).pt = basePoint _ ∧
        ∀ j y, e ((PointedTopCat.iWedge.ι X j).right y) = inclusion _ j y := by
  have h1 : Continuous (Sum.map (fun _ ↦ PUnit.unit) id :
      PUnit.{u + 1} ⊕ (Σ j, (X j).right) → PUnit.{1} ⊕ Σ j, (X j).right) :=
    continuous_const.sumMap continuous_id
  have h2 : Continuous (Sum.map (fun _ ↦ PUnit.unit) id :
      PUnit.{1} ⊕ (Σ j, (X j).right) → PUnit.{u + 1} ⊕ Σ j, (X j).right) :=
    continuous_const.sumMap continuous_id
  refine ⟨{ toFun := Quot.map _ ?_, invFun := Quot.map _ ?_, left_inv := ?_, right_inv := ?_
            continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp h1)
            continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp h2) },
    rfl, fun _ _ ↦ rfl⟩
  · rintro _ _ ⟨rfl, j, rfl⟩
    exact ⟨j, rfl, rfl⟩
  · rintro _ _ ⟨j, rfl, rfl⟩
    exact ⟨rfl, j, rfl⟩
  · rintro ⟨_ | _⟩ <;> rfl
  · rintro ⟨_ | _⟩ <;> rfl

/-- The wedge of spheres that is made of boxes by collapsing their boundaries is the wedge sum of
copies of one sphere, which is a single box with its boundary collapsed. -/
theorem exists_homeomorph_boxMap_wedge (L : Type u) (k : ℕ) :
    ∃ e : BoxMap.Wedge L k ≃ₜ Wedge fun _ : L ↦ (BoxMap.Wedge.base : BoxMap.Wedge PUnit.{1} k),
      e BoxMap.Wedge.base = basePoint _ ∧
        ∀ l p, e (BoxMap.Wedge.mk l p) = inclusion _ l (BoxMap.Wedge.mk PUnit.unit p) := by
  let b : BoxMap.Wedge PUnit.{1} k := BoxMap.Wedge.base
  let s (l : L) : BoxMap.Wedge PUnit.{1} k → BoxMap.Wedge L k :=
    Quot.map (Sum.map (fun q ↦ ⟨l, q.2⟩) fun _ ↦ PUnit.unit) fun a c h ↦ by
      rcases a with _ | _ <;> rcases c with _ | _ <;> exact h
  have hs (l : L) : Continuous (s l) :=
    (BoxMap.BasicSanity.continuous_iff_comp_mk _).2 fun _ ↦ BoxMap.Wedge.continuous_mk l
  obtain ⟨ψ, ⟨h0, h1⟩, -⟩ := existsUnique_map (fun _ : L ↦ b) (BoxMap.Wedge.base : BoxMap.Wedge L k)
    (fun l ↦ ⟨s l, hs l⟩) fun _ ↦ rfl
  let t : (Σ _ : L, Fin k → unitInterval) ⊕ PUnit.{u + 1} → Wedge fun _ : L ↦ b :=
    Sum.elim (fun q ↦ inclusion _ q.1 (BoxMap.Wedge.mk PUnit.unit q.2)) fun _ ↦ basePoint _
  have key : ∀ a, BoxMap.Wedge.Collapsed a → t a = basePoint _ := by
    rintro (q | _) hq
    · exact (congrArg (inclusion _ q.1) (BoxMap.Wedge.mk_eq_base _ hq)).trans
        (inclusion_apply_base _ q.1)
    · rfl
  refine ⟨⟨⟨Quot.lift t fun a c h ↦ (key a h.1).trans (key c h.2).symm, ψ, ?_, ?_⟩,
    (BoxMap.BasicSanity.continuous_iff_comp_mk _).2 fun l ↦
      (inclusion _ l).continuous.comp (BoxMap.Wedge.continuous_mk _), ψ.continuous⟩,
    rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨q | _⟩
    · exact DFunLike.congr_fun (h1 q.1) _
    · exact h0
  · intro p
    rcases eq_or_exists _ p with rfl | ⟨l, ⟨q | _⟩, rfl⟩
    · exact congrArg _ h0
    · exact congrArg _ (DFunLike.congr_fun (h1 l) _)
    · exact (congrArg _ (DFunLike.congr_fun (h1 l) _)).trans (inclusion_apply_base _ l).symm

end Published2.WedgeSum.Tests
