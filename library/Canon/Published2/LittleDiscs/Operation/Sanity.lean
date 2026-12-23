/-
Tests for the space of operations of the little discs operad.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Configuration
import Canon.Published2.LittleDiscs.Operation

/-!
# Tests for `Published2.LittleDiscs.Operation`

* The operations with one disc at the target that forget no disc are the configurations of little
  discs, with the same topology.
* The two halves of an interval are an operation; two full discs cannot be put in one disc.
* In dimension zero, where all discs are points, an operation is an injective partial map.
-/

namespace Published2.LittleDiscs.OperationSanity

open Operad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G S T : Type*}

section Config

variable {n : ℕ}

/-- A configuration of little discs as an operation with one disc at the target. -/
def ofConfig (c : LittleDiskConfig E n) : Operation E Unit (Fin n) Unit :=
  ⟨fun s => some ((), c.1 s, ()), fun _ _ _ _ _ hs h h' => by
    cases h
    cases h'
    exact c.2 hs⟩

theorem ofConfig_injective : Function.Injective (ofConfig : LittleDiskConfig E n → _) :=
  fun _ _ h => Subtype.ext (funext fun s =>
    congrArg (fun x => x.2.1) (Option.some.inj (congrFun (congrArg Operation.slot h) s)))

/-- The operations with one disc at the target that forget no disc are the configurations of little
discs. -/
theorem range_ofConfig : Set.range (ofConfig : LittleDiskConfig E n → _)
    = {c | ∀ s, (c.slot s).isSome} := by
  ext c
  constructor
  · rintro ⟨c, rfl⟩ s
    rfl
  · intro h
    refine ⟨⟨fun s => ((c.slot s).get (h s)).2.1, fun s s' hs => ?_⟩,
      Operation.ext (funext fun s => ?_)⟩
    · exact c.apart s s' ⟨⟩ _ _ hs (Option.some_get (h s)).symm (Option.some_get (h s')).symm
    · exact Option.some_get (h s)

/-- The configurations have the topology of the operations. -/
theorem isInducing_ofConfig : Topology.IsInducing (ofConfig : LittleDiskConfig E n → _) := by
  have h : Topology.IsInducing fun d : LittleDisk E =>
      (Sum.inr ⟨(), d, ()⟩ : Unit ⊕ (Σ _ : Unit, LittleDisk E × Unit)) :=
    Topology.IsEmbedding.inr.isInducing.comp (Topology.IsEmbedding.sigmaMk.isInducing.comp
      (Homeomorph.prodPUnit (LittleDisk E)).symm.isInducing)
  refine (Topology.IsInducing.of_comp_iff ⟨rfl⟩).1 ?_
  exact (Topology.IsInducing.piMap fun _ : Fin n => h).comp .subtypeVal

end Config

/-- The two halves of an interval. -/
noncomputable def halves : Operation ℝ Unit Bool Unit :=
  ⟨fun b => some ((), ⟨1 / 2, if b then 1 / 2 else -1 / 2, by norm_num, by
      split_ifs <;> norm_num, fun h => absurd (Subsingleton.elim (0 : ℝ) 1) zero_ne_one⟩, ()), by
    rintro (_ | _) (_ | _) t d d' h hd hd'
    · exact absurd rfl h
    · cases hd
      cases hd'
      exact (LittleDisk.apart_iff _ _).2 (by norm_num)
    · cases hd
      cases hd'
      exact (LittleDisk.apart_iff _ _).2 (by norm_num)
    · exact absurd rfl h⟩

/-- Two full discs cannot be put in one disc. -/
theorem not_two_full [Nontrivial E] (c : Operation E G Bool Unit) :
    ¬ ∀ b, ∃ y, c.slot b = some y ∧ y.2.1.radius = 1 := by
  intro h
  obtain ⟨⟨_, d⟩, hd, h1⟩ := h true
  obtain ⟨⟨_, d'⟩, hd', h1'⟩ := h false
  have h2 := (LittleDisk.apart_iff _ _).1 (c.apart true false () d d' (by simp) hd hd')
  have h3 := norm_sub_le d.1.centre d'.1.centre
  have h4 := d.1.radius_add_norm_le
  have h5 := d'.1.radius_add_norm_le
  simp only at h1 h1'
  linarith

/-- In dimension zero, two discs do not go to the same disc. -/
theorem eq_of_subsingleton [Subsingleton E] (c : Operation E G S T) {s s' : S} {t : T}
    {d d' : LittleDisk E × G} (h : c.slot s = some (t, d)) (h' : c.slot s' = some (t, d')) :
    s = s' := by
  by_contra hs
  have := (LittleDisk.apart_iff _ _).1 (c.apart s s' t d d' hs h h')
  rw [Subsingleton.elim (d.1.centre - d'.1.centre) 0, norm_zero] at this
  linarith [d.1.radius_pos, d'.1.radius_pos]

end Published2.LittleDiscs.OperationSanity
