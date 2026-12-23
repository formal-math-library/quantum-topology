import Canon.AlgebraicTopology.Operad.LittleDisks.Configuration
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Published3.InfinityCat.LittleDiscs

/-!
# Tests for the ∞-operad of little discs

* `isEmbedding_operation`, `range_operation`: the operations with `k` inputs are the `k`-tuples of
  rectilinear embeddings of the disc with disjoint images, as a space.
* `exists_hom_two`, `exists_index_eq_none`: there are operations with two inputs for `n ≥ 1`, and
  there are none for `n = 0`.
* `proj_edge`: the structure map forgets the embeddings.
-/

namespace Published3.LittleDiscsSanity

open CategoryTheory Simplicial _root_.InfinityCat Metric Topology

variable {n k : ℕ}

/-- The family of `k` copies of the disc. -/
abbrev copies (n k : ℕ) : LittleDiscs n :=
  ⟨k, fun _ => PUnit.unit⟩

/-- The image of a rectilinear embedding is a ball. -/
theorem image_range (X Y : UnitDisc n) (d : X ⟶ Y) :
    Subtype.val '' Set.range ((UnitDisc.points n).map d) = ball d.centre d.radius := by
  ext v
  constructor
  · rintro ⟨_, ⟨(w : ball (0 : EuclideanSpace ℝ (Fin n)) 1), rfl⟩, rfl⟩
    have hw := mem_ball_zero_iff.1 w.2
    change d.radius • (w : EuclideanSpace ℝ (Fin n)) + d.centre ∈ _
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg d.radius_pos.le]
    exact mul_lt_of_lt_one_right d.radius_pos hw
  · intro hv
    refine ⟨_, ⟨⟨d.radius⁻¹ • (v - d.centre), ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_iff_norm] at hv
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg d.radius_pos.le,
        inv_mul_lt_iff₀ d.radius_pos, mul_one]
      exact hv
    · change d.radius • d.radius⁻¹ • (v - d.centre) + d.centre = v
      rw [smul_inv_smul₀ d.radius_pos.ne', sub_add_cancel]

/-- Rectilinear embeddings have disjoint images exactly if the two little discs do not overlap. -/
theorem disjoint_range_iff {X X' Y : UnitDisc n} (d : X ⟶ Y) (e : X' ⟶ Y) :
    Disjoint (Set.range ((UnitDisc.points n).map d)) (Set.range ((UnitDisc.points n).map e)) ↔
      _root_.Operad.LittleDisk.Apart (E := EuclideanSpace ℝ (Fin n)) d e := by
  rw [_root_.Operad.LittleDisk.Apart, ← image_range X Y d, ← image_range X' Y e]
  exact (Set.disjoint_image_iff Subtype.val_injective).symm

/-- The map of a rectilinear embedding is injective. -/
theorem injective_map {X Y : UnitDisc n} (d : X ⟶ Y) :
    Function.Injective ((UnitDisc.points n).map d) := by
  intro (v : ball (0 : EuclideanSpace ℝ (Fin n)) 1) (w : ball (0 : EuclideanSpace ℝ (Fin n)) 1) h
  have h1 : d.radius • (v : EuclideanSpace ℝ (Fin n)) + d.centre =
    d.radius • (w : EuclideanSpace ℝ (Fin n)) + d.centre := congrArg Subtype.val h
  exact Subtype.ext (smul_right_injective _ d.radius_pos.ne' (add_right_cancel h1))

/-- The operation of a `k`-tuple of little discs that do not overlap. -/
def operation (c : _root_.Operad.LittleDiskConfig (EuclideanSpace ℝ (Fin n)) k) :
    copies n k ⟶ copies n 1 :=
  ⟨fun i => Sum.inr ⟨0, c.1 i⟩, fun _ _ f _ => injective_map f, fun i i' j f f' hii' hi hi' => by
    obtain rfl : c.1 i = f := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi)).2
    obtain rfl : c.1 i' = f' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi')).2
    exact (disjoint_range_iff _ _).2 (c.2 hii')⟩

/-- **The spaces `E_n(k)`**: the `k`-tuples of little discs that do not overlap are a space of
morphisms from `k` discs to one. -/
theorem isEmbedding_operation : IsEmbedding (operation (n := n) (k := k)) := by
  have h1 : IsEmbedding (Pi.map fun (i : Fin k)
      (c : _root_.Operad.LittleDisk (EuclideanSpace ℝ (Fin n))) =>
        (Sum.inr ⟨0, c⟩ : OperadicNerve.Fam.Component (copies n k) (copies n 1) i)) :=
    IsEmbedding.piMap fun _ => IsEmbedding.inr.comp IsOpenEmbedding.sigmaMk.isEmbedding
  have h2 : Continuous (operation (n := n) (k := k)) :=
    continuous_induced_rng.2 (h1.continuous.comp continuous_subtype_val)
  exact IsEmbedding.of_comp h2 continuous_subtype_val (h1.comp IsEmbedding.subtypeVal)

/-- The morphisms to one disc that send no disc to the base point are the tuples of little discs
that do not overlap. -/
theorem range_operation : Set.range (operation (n := n) (k := k)) =
    {f | ∀ i, OperadicNerve.Fam.Hom.index f i = some 0} := by
  ext f
  constructor
  · rintro ⟨c, rfl⟩ i
    rfl
  · intro hf
    have key : ∀ i, ∃ c : _root_.Operad.LittleDisk (EuclideanSpace ℝ (Fin n)),
        f.1 i = Sum.inr ⟨0, c⟩ := fun i => by
      have hi := hf i
      rcases h : f.1 i with u | ⟨j, c⟩
      · rw [OperadicNerve.Fam.Hom.index, h] at hi
        exact absurd hi (Option.some_ne_none _).symm
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact ⟨c, rfl⟩
    choose c hc using key
    exact ⟨⟨c, fun i i' hii' => (disjoint_range_iff _ _).1 (f.2.2 i i' 0 _ _ hii' (hc i) (hc i'))⟩,
      Subtype.ext (funext fun i => (hc i).symm)⟩

/-- For `n ≥ 1` there are operations with two inputs. -/
theorem exists_hom_two (n : ℕ) : ∃ f : copies (n + 1) 2 ⟶ copies (n + 1) 1,
    ∀ i, OperadicNerve.Fam.Hom.index f i = some 0 := by
  let d (a : ℝ) (ha : |a| = 1 / 2) :
      _root_.Operad.LittleDisk (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨1 / 2, EuclideanSpace.single 0 a, by norm_num, by
      rw [PiLp.norm_single, Real.norm_eq_abs, ha]; norm_num,
      fun h => absurd (Subsingleton.elim (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0)
        (by simp)⟩
  have h : (d (1 / 2) (by norm_num)).Apart (d (-1 / 2) (by norm_num)) := by
    have h1 : EuclideanSpace.single (0 : Fin (n + 1)) (1 / 2 : ℝ) -
        EuclideanSpace.single 0 (-1 / 2) = EuclideanSpace.single 0 1 := by
      ext i
      by_cases hi : i = 0
      · subst hi
        norm_num
      · simp [hi]
    rw [_root_.Operad.LittleDisk.apart_iff, h1, PiLp.norm_single]
    norm_num [d]
  let c : _root_.Operad.LittleDiskConfig (EuclideanSpace ℝ (Fin (n + 1))) 2 :=
    ⟨![d (1 / 2) (by norm_num), d (-1 / 2) (by norm_num)], fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h
      · exact h.symm
      · exact absurd rfl hij⟩
  exact ⟨operation c, fun _ => rfl⟩

/-- For `n = 0` there are no operations with two inputs: the disc is a point. -/
theorem exists_index_eq_none (f : copies 0 2 ⟶ copies 0 1) :
    ∃ i, OperadicNerve.Fam.Hom.index f i = none := by
  by_contra! hf
  have hmem : f ∈ Set.range (operation (n := 0) (k := 2)) := by
    rw [range_operation]
    intro i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    rw [hj, Subsingleton.elim j 0]
  obtain ⟨c, -⟩ := hmem
  have h := ((c.1 0).apart_iff (c.1 1)).1 (c.2 (by decide))
  rw [Subsingleton.elim ((c.1 0).centre - (c.1 1).centre) 0, norm_zero] at h
  linarith [(c.1 0).radius_pos, (c.1 1).radius_pos]

/-- The structure map sends the edge of a morphism from `k` to `l` discs to its map of pointed sets
from `⟨k⟩` to `⟨l⟩`. -/
theorem proj_edge {X Y : LittleDiscs n} (f : X ⟶ Y) :
    (littleDiscsProj n).app _ (OperadicNerve.edge f) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of Y.1)
        (OperadicNerve.Fam.Hom.index f) :=
  OperadicNerve.proj_app_edge f

end Published3.LittleDiscsSanity
