/-
Tests: the Polyak algebra.
-/
import Canon.Virtual.PolyakAlgebra
import Canon.GaussDiagram.CircleGaussDiagram.Sanity
import Canon.GaussDiagram.VirtualMoves.Sanity
import Canon.Virtual.VirtualKnot.Sanity

/-!
# Tests: the Polyak algebra

The first tests are about subdiagrams.  The subdiagram on a set of arrows is the diagram induced
on these arrows, it has as many arrows as the set, and it is the only such diagram up to the
numbering of its arrows.

The sum of all subdiagrams is computed for the diagram without arrows, a kink, two parallel and
two crossing arrows and the trefoil diagram, where equal subdiagrams on different sets of arrows
are counted separately.  In general it does not depend on the numbering of the arrows, its
coefficients add up to `2 ^ k` for a diagram with `k` arrows, and the diagram without arrows has
the coefficient `1` in it.

In the Polyak algebra the linearized Reidemeister relations hold, and it is the largest quotient
of the free abelian group on the Gauss diagrams in which they do.  A kink is zero, and so are two
arrows of opposite signs with neighbouring tails and neighbouring heads; the class of the sum of
all subdiagrams of the trefoil diagram is written out.  The coefficient of the
diagram without arrows is a function on the Polyak algebra, so this diagram has infinite order and
the class of the sum of all subdiagrams of a Gauss diagram is never zero.  This class is an
invariant of virtual knots.
-/

namespace GaussDiagramB

variable {n : ℕ}

open CircleGaussDiagram

/-! ### Subdiagrams -/

/-- The arrows kept are the arrows of the set. -/
theorem mem_keptArrows {m : ℕ} (S : Finset (Fin m)) (a : Fin m) : a ∈ keptArrows S ↔ a ∈ S := by
  simp [keptArrows]

/-- The arrows of the subdiagram on `S` are the arrows of `S`, each once. -/
theorem exists_get_keptArrows_iff {m : ℕ} (S : Finset (Fin m)) (a : Fin m) :
    (∃ j, (keptArrows S).get j = a) ↔ a ∈ S := by
  rw [← mem_keptArrows, List.mem_iff_get]

/-- The subdiagram on a set of arrows has as many arrows as the set. -/
theorem restrict_arrows (D : GaussDiagramB n) (S : Finset (Fin D.arrows)) :
    (D.restrict S).arrows = S.card := by
  have hnd : (keptArrows S).Nodup := (List.nodup_finRange _).filter _
  have h : (keptArrows S).toFinset = S := by
    ext a
    rw [List.mem_toFinset, mem_keptArrows]
  change (keptArrows S).length = S.card
  rw [← List.toFinset_card_of_nodup hnd, h]

/-- Keeping the ends of the arrows in `S` and naming the arrows kept by their old names again
leaves the word without the ends of the other arrows. -/
theorem map_filterMap_keptEnd {m : ℕ} (S : Finset (Fin m)) (l : List (Fin m × Bool)) :
    (l.filterMap (keptEnd S)).map (Prod.map (fun j => (keptArrows S).get j) id) =
      l.filter fun e => decide (∃ b, (keptArrows S).get b = e.1) := by
  rw [List.map_filterMap, ← List.filterMap_eq_filter]
  refine List.filterMap_congr fun e _ => ?_
  by_cases he : e.1 ∈ keptArrows S
  · have h1 : keptEnd S e = some (⟨(keptArrows S).idxOf e.1, List.idxOf_lt_length_iff.2 he⟩, e.2) :=
      dif_pos he
    have h2 : decide (∃ b, (keptArrows S).get b = e.1) = true :=
      decide_eq_true (List.mem_iff_get.1 he)
    rw [h1, Option.guard_pos (p := fun x : Fin m × Bool =>
      decide (∃ b, (keptArrows S).get b = x.1)) h2]
    exact congrArg some (Prod.ext (List.getElem_idxOf _) rfl)
  · have h1 : keptEnd S e = none := dif_neg he
    have h2 : decide (∃ b, (keptArrows S).get b = e.1) = false :=
      decide_eq_false fun h => he (List.mem_iff_get.2 h)
    rw [h1, (Option.guard_eq_none_iff (p := fun x : Fin m × Bool =>
      decide (∃ b, (keptArrows S).get b = x.1))).2 h2]
    rfl

/-- The subdiagram on a set `S` of arrows is the diagram induced on `S`: its cyclic words, with
the arrows named by their old names, are the words of `D` without the ends of the arrows outside
`S`, and its signs are those of `D`. -/
theorem restrict_isSubdiagram (D : GaussDiagramB n) (S : Finset (Fin D.arrows)) :
    IsSubdiagram (D.restrict S) D fun j => (keptArrows S).get j := by
  refine isSubdiagram_iff.2 ⟨fun i => ?_, fun b => rfl⟩
  change (filterMapCycle (keptEnd S) (D.circle i)).map _ = _
  refine Quotient.inductionOn' (D.circle i) fun l => ?_
  exact congrArg (fun l : List (Fin D.arrows × Bool) => (l : Cycle (Fin D.arrows × Bool)))
    (map_filterMap_keptEnd S l)

/-- A cyclic word is determined by what an injective renaming makes of it. -/
theorem cycle_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Cycle.map f) := by
  intro s t
  refine Quotient.inductionOn₂' s t fun l₁ l₂ h => ?_
  rw [Cycle.mk''_eq_coe, Cycle.mk''_eq_coe, Cycle.map_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
  obtain ⟨k, hk⟩ := h
  rw [← List.map_rotate] at hk
  exact Cycle.coe_eq_coe.2 ⟨k, List.map_injective_iff.2 hf hk⟩

/-- The diagram induced on a set of arrows is determined up to the numbering of its arrows: two
diagrams that `D` induces on the same arrows are carried to each other by a renumbering. -/
theorem IsSubdiagram.iso_of_range_eq {D₁ D₂ D : GaussDiagramB n}
    {ι₁ : Fin D₁.arrows → Fin D.arrows} {ι₂ : Fin D₂.arrows → Fin D.arrows}
    (h₁ : IsSubdiagram D₁ D ι₁) (h₂ : IsSubdiagram D₂ D ι₂)
    (h : ∀ a, (∃ b, ι₁ b = a) ↔ ∃ b, ι₂ b = a) : D₁.Iso D₂ := by
  have hr : Set.range ι₁ = Set.range ι₂ := Set.ext h
  let σ : Fin D₁.arrows ≃ Fin D₂.arrows :=
    (Equiv.ofInjective ι₁ h₁.1).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective ι₂ h₂.1).symm)
  have hσ : ∀ b, ι₂ (σ b) = ι₁ b := fun b =>
    Equiv.apply_ofInjective_symm h₂.1 (Equiv.setCongr hr (Equiv.ofInjective ι₁ h₁.1 b))
  refine ⟨1, σ, fun i => ?_, fun a => ?_⟩
  · refine cycle_map_injective (f := Prod.map ι₂ id)
      (Function.Injective.prodMap h₂.1 Function.injective_id) ?_
    have hcomp : Prod.map ι₂ id ∘ Prod.map σ id = Prod.map ι₁ (id : Bool → Bool) := by
      funext e
      exact Prod.ext (hσ e.1) rfl
    have hp : (fun e : Fin D.arrows × Bool => decide (∃ b, ι₁ b = e.1)) =
        fun e => decide (∃ b, ι₂ b = e.1) := by
      funext e
      exact decide_eq_decide.2 (h e.1)
    rw [cycle_map_map, hcomp, h₁.2.1 i, hp]
    exact (h₂.2.1 i).symm
  · rw [h₁.2.2, h₂.2.2, hσ]

/-- A diagram that `D` induces on the arrows in a set `S` is, up to the numbering of its arrows,
the subdiagram of `D` on `S`. -/
theorem IsSubdiagram.iso_restrict {D₀ D : GaussDiagramB n} {ι : Fin D₀.arrows → Fin D.arrows}
    (h : IsSubdiagram D₀ D ι) (S : Finset (Fin D.arrows)) (hS : ∀ a, (∃ b, ι b = a) ↔ a ∈ S) :
    D₀.Iso (D.restrict S) :=
  h.iso_of_range_eq (D.restrict_isSubdiagram S) fun a =>
    (hS a).trans (exists_get_keptArrows_iff S a).symm

/-- Renumbering the arrows of a Gauss diagram on one circle renumbers its subdiagrams. -/
theorem restrict_iso_restrict_map {D D' : GaussDiagramB 1} (σ : Fin D.arrows ≃ Fin D'.arrows)
    (hc : (D.circle 0).map (Prod.map σ id) = D'.circle 0) (hs : ∀ a, D.sign a = D'.sign (σ a))
    (S : Finset (Fin D.arrows)) : (D.restrict S).Iso (D'.restrict (S.map σ.toEmbedding)) := by
  have h1 : IsSubdiagram (D.restrict S) D'
      (σ ∘ (fun j => (keptArrows S).get j) ∘ (Equiv.refl _).symm) :=
    IsSubdiagram.of_renumbering (Equiv.refl _) σ
      (fun i => by rw [Equiv.coe_refl, Prod.map_id, cycle_map_id]) (fun a => rfl)
      (fun i => by rw [Subsingleton.elim i 0, hc]) (fun a => (hs a).symm)
      (D.restrict_isSubdiagram S)
  refine h1.iso_restrict _ fun a => ⟨?_, fun ha => ?_⟩
  · rintro ⟨b, rfl⟩
    exact Finset.mem_map_of_mem _ ((exists_get_keptArrows_iff S _).1 ⟨b, rfl⟩)
  · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b, hb⟩ := (exists_get_keptArrows_iff S a₀).2 ha₀
    exact ⟨b, congrArg σ hb⟩

/-! ### The sum of all subdiagrams -/

/-- The sum of all subdiagrams does not depend on the numbering of the arrows, so it is a
function of the Gauss diagram. -/
theorem subdiagramSum_eq_of_iso {D D' : GaussDiagramB 1} (h : D.Iso D') :
    D.subdiagramSum = D'.subdiagramSum := by
  obtain ⟨σ, hc, hs⟩ := ofDiagram_eq_iff_exists_equiv.1 (ofDiagram_eq_iff.2 h)
  unfold subdiagramSum
  refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun S => ?_
  rw [ofDiagram_eq_iff.2 (restrict_iso_restrict_map σ hc hs S)]
  rfl

/-- There is one term for each set of arrows: the coefficients of the sum of all subdiagrams of a
diagram with `k` arrows add up to `2 ^ k`. -/
theorem sum_subdiagramSum (D : GaussDiagramB 1) :
    (D.subdiagramSum.sum fun _ c => c) = 2 ^ D.arrows := by
  unfold subdiagramSum
  rw [← Finsupp.sum_finsetSum_index (h_zero := fun _ => rfl) (h_add := fun _ _ _ => rfl)]
  simp

/-- The empty set of arrows counts, once: the diagram without arrows has the coefficient `1` in
the sum of all subdiagrams of any Gauss diagram. -/
theorem subdiagramSum_apply_unknotDiagram (D : GaussDiagramB 1) :
    D.subdiagramSum (ofDiagram unknotDiagram) = 1 := by
  classical
  have h : ∀ S : Finset (Fin D.arrows),
      (Finsupp.single (ofDiagram (D.restrict S)) (1 : ℤ)) (ofDiagram unknotDiagram) =
        if S = ∅ then 1 else 0 := fun S => by
    rw [Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [ofDiagram_eq_unknot_iff, restrict_arrows, Finset.card_eq_zero]
  unfold subdiagramSum
  rw [Finsupp.finsetSum_apply, Finset.sum_congr rfl fun S _ => h S, Finset.sum_ite_eq']
  exact if_pos (Finset.mem_univ _)

/-- The sum of all subdiagrams, computed from a list of the subdiagrams up to renumbering. -/
theorem subdiagramSum_eq_sum (D : GaussDiagramB 1) (f : Finset (Fin D.arrows) → GaussDiagramB 1)
    (h : ∀ S, (D.restrict S).Iso (f S)) :
    D.subdiagramSum = ∑ S, Finsupp.single (ofDiagram (f S)) 1 :=
  Finset.sum_congr rfl fun S _ => by rw [ofDiagram_eq_iff.2 (h S)]

/-- The diagram without arrows is its only subdiagram. -/
theorem subdiagramSum_unknotDiagram :
    unknotDiagram.subdiagramSum = Finsupp.single (ofDiagram unknotDiagram) 1 := by
  rw [subdiagramSum_eq_sum unknotDiagram (fun _ => unknotDiagram) (by decide)]
  exact Finset.sum_singleton _ _

/-- A kink has two subdiagrams: itself and the diagram without arrows. -/
theorem subdiagramSum_kinkDiagram (s : ℤˣ) :
    (kinkDiagram s).subdiagramSum =
      Finsupp.single (ofDiagram (kinkDiagram s)) 1 +
        Finsupp.single (ofDiagram unknotDiagram) 1 := by
  have h : ∀ s, ∀ S : Finset (Fin 1),
      ((kinkDiagram s).restrict S).Iso (if S = ∅ then unknotDiagram else kinkDiagram s) := by
    decide
  rw [subdiagramSum_eq_sum (kinkDiagram s) _ (h s)]
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {{0}, ∅} := by decide
  rw [hu, Finset.sum_pair (Finset.singleton_ne_empty _)]
  rfl

/-- A sum over the sets of arrows of a diagram with two arrows has four terms. -/
theorem sum_finset_fin_two {M : Type*} [AddCommMonoid M] (g : Finset (Fin 2) → M) :
    ∑ S, g S = g {0, 1} + g {0} + g {1} + g ∅ := by
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {{0, 1}, {0}, {1}, ∅} := by decide
  have h1 : ({0, 1} : Finset (Fin 2)) ∉ ({{0}, {1}, ∅} : Finset (Finset (Fin 2))) := by decide
  have h2 : ({0} : Finset (Fin 2)) ∉ ({{1}, ∅} : Finset (Finset (Fin 2))) := by decide
  rw [hu, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair (Finset.singleton_ne_empty _),
    add_assoc, add_assoc]

/-- Two arrows give four subdiagrams: the diagram, each arrow alone, which is a kink with the
sign of that arrow, and the diagram without arrows.  Here the two arrows are parallel. -/
theorem subdiagramSum_bigonDiagram (s t : ℤˣ) :
    (bigonDiagram s t).subdiagramSum =
      Finsupp.single (ofDiagram (bigonDiagram s t)) 1 +
        Finsupp.single (ofDiagram (kinkDiagram s)) 1 +
        Finsupp.single (ofDiagram (kinkDiagram t)) 1 +
        Finsupp.single (ofDiagram unknotDiagram) 1 := by
  have h : ∀ s t, ∀ S : Finset (Fin 2), ((bigonDiagram s t).restrict S).Iso
      (if S = {0, 1} then bigonDiagram s t else if S = {0} then kinkDiagram s
        else if S = {1} then kinkDiagram t else unknotDiagram) := by
    decide
  rw [subdiagramSum_eq_sum _ _ (h s t), sum_finset_fin_two]
  rfl

/-- The same for two arrows that cross. -/
theorem subdiagramSum_crossedBigonDiagram (s t : ℤˣ) :
    (crossedBigonDiagram s t).subdiagramSum =
      Finsupp.single (ofDiagram (crossedBigonDiagram s t)) 1 +
        Finsupp.single (ofDiagram (kinkDiagram s)) 1 +
        Finsupp.single (ofDiagram (kinkDiagram t)) 1 +
        Finsupp.single (ofDiagram unknotDiagram) 1 := by
  have h : ∀ s t, ∀ S : Finset (Fin 2), ((crossedBigonDiagram s t).restrict S).Iso
      (if S = {0, 1} then crossedBigonDiagram s t else if S = {0} then kinkDiagram s
        else if S = {1} then kinkDiagram t else unknotDiagram) := by
    decide
  rw [subdiagramSum_eq_sum _ _ (h s t), sum_finset_fin_two]
  rfl

/-- Equal subdiagrams on different sets of arrows are counted separately: the trefoil diagram
has eight subdiagrams, among them three times a pair of crossing arrows and three times a
kink. -/
theorem subdiagramSum_trefoilDiagram (s : ℤˣ) :
    (trefoilDiagram s).subdiagramSum =
      Finsupp.single (ofDiagram (trefoilDiagram s)) 1 +
        Finsupp.single (ofDiagram (crossedDiagram s)) 3 +
        Finsupp.single (ofDiagram (kinkDiagram s)) 3 +
        Finsupp.single (ofDiagram unknotDiagram) 1 := by
  have h : ∀ s, ∀ S : Finset (Fin 3), ((trefoilDiagram s).restrict S).Iso
      (if S.card = 3 then trefoilDiagram s else if S.card = 2 then crossedDiagram s
        else if S.card = 1 then kinkDiagram s else unknotDiagram) := by
    decide
  rw [subdiagramSum_eq_sum _ _ (h s), ← Finset.powerset_univ]
  rw [Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin 3))) fun k =>
    Finsupp.single (ofDiagram (if k = 3 then trefoilDiagram s else if k = 2 then crossedDiagram s
      else if k = 1 then kinkDiagram s else unknotDiagram)) (1 : ℤ)]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.reduceAdd, Finsupp.smul_single,
    Int.nsmul_eq_mul, mul_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    OfNat.zero_ne_ofNat, ↓reduceIte, zero_ne_one, Nat.choose_zero_right, Nat.cast_one,
    OfNat.one_ne_ofNat, Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceEqDiff,
    Nat.choose_succ_self_right, Nat.choose_self]
  abel

end GaussDiagramB

namespace Virtual

namespace PolyakAlgebra

open GaussDiagramB CircleGaussDiagram

/-! ### The quotient -/

/-- Every element of the Polyak algebra is the class of a formal sum of Gauss diagrams. -/
theorem mk_surjective : Function.Surjective mk :=
  QuotientAddGroup.mk'_surjective _

/-- Two formal sums of Gauss diagrams have the same class exactly if their difference lies in the
subgroup that the linearized Reidemeister relations generate. -/
theorem mk_eq_mk_iff {x y : CircleGaussDiagram →₀ ℤ} :
    mk x = mk y ↔ x - y ∈ polyakRelations := by
  rw [← sub_eq_zero, ← map_sub]
  exact QuotientAddGroup.eq_zero_iff _

/-- The linearized Reidemeister relations hold in the Polyak algebra: the sums of all subdiagrams
of two Gauss diagrams that differ by one move have the same class. -/
theorem mk_subdiagramSum_eq {D D' : GaussDiagramB 1} (h : D.IsVirtualReidemeisterMove D') :
    mk D.subdiagramSum = mk D'.subdiagramSum :=
  mk_eq_mk_iff.2 (AddSubgroup.subset_closure ⟨D, D', h, rfl⟩)

/-- The Polyak algebra is the largest quotient of the free abelian group on the Gauss diagrams in
which the linearized Reidemeister relations hold: an additive map that takes the same value on
the sums of all subdiagrams of any two Gauss diagrams that differ by one move factors through
it, in one way only. -/
theorem existsUnique_lift {A : Type*} [AddCommGroup A] (f : (CircleGaussDiagram →₀ ℤ) →+ A)
    (hf : ∀ D D' : GaussDiagramB 1, D.IsVirtualReidemeisterMove D' →
      f D.subdiagramSum = f D'.subdiagramSum) :
    ∃! g : PolyakAlgebra →+ A, ∀ x, g (mk x) = f x := by
  have hle : polyakRelations ≤ f.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨D, D', h, rfl⟩
    exact (map_sub f _ _).trans (sub_eq_zero.2 (hf D D' h))
  refine ⟨QuotientAddGroup.lift polyakRelations f hle, fun x => rfl, fun g hg => ?_⟩
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := mk_surjective y
  exact hg x

/-! ### Relations between small diagrams -/

/-- The linearized first move: a kink has the class zero. -/
theorem mk_single_kinkDiagram (s : ℤˣ) :
    mk (Finsupp.single (ofDiagram (kinkDiagram s)) 1) = 0 := by
  have h := mk_subdiagramSum_eq (isVirtualReidemeisterMove_kink_unknot s)
  rw [subdiagramSum_kinkDiagram, subdiagramSum_unknotDiagram, map_add] at h
  exact add_eq_right.1 h

/-- The linearized second move on the diagram without arrows: the sum of two parallel arrows of
opposite signs and of each of the two arrows alone has the class zero, and so have the two
parallel arrows. -/
theorem mk_single_bigonDiagram (s : ℤˣ) :
    mk (Finsupp.single (ofDiagram (bigonDiagram s (-s))) 1) = 0 := by
  have h := mk_subdiagramSum_eq (isVirtualReidemeisterMove_unknot_bigon s).2
  rw [subdiagramSum_bigonDiagram, subdiagramSum_unknotDiagram, map_add, map_add, map_add,
    mk_single_kinkDiagram, mk_single_kinkDiagram, add_zero, add_zero] at h
  exact add_eq_right.1 h

/-- The same for two crossing arrows of opposite signs with neighbouring tails and neighbouring
heads. -/
theorem mk_single_crossedBigonDiagram (s : ℤˣ) :
    mk (Finsupp.single (ofDiagram (crossedBigonDiagram s (-s))) 1) = 0 := by
  have h := mk_subdiagramSum_eq (isVirtualReidemeisterMove_unknot_crossedBigon s).2
  rw [subdiagramSum_crossedBigonDiagram, subdiagramSum_unknotDiagram, map_add, map_add, map_add,
    mk_single_kinkDiagram, mk_single_kinkDiagram, add_zero, add_zero] at h
  exact add_eq_right.1 h

/-- The linearized third move on the triangle of the trefoil diagram with one crossing changed. -/
theorem mk_subdiagramSum_changedTrefoilDiagram (s : ℤˣ) :
    mk (changedTrefoilDiagram ![s, -s, s]).subdiagramSum =
      mk (threeKinksDiagram ![s, -s, s]).subdiagramSum :=
  mk_subdiagramSum_eq (isVirtualReidemeisterMove_changedTrefoil s)

/-- Equal subdiagrams on different sets of arrows are counted separately.  The class of the sum of
all subdiagrams of the trefoil diagram is the class of the diagram, three times the class of a
pair of crossing arrows and the class of the diagram without arrows; the three kinks are zero. -/
theorem mk_subdiagramSum_trefoilDiagram (s : ℤˣ) :
    mk (trefoilDiagram s).subdiagramSum =
      mk (Finsupp.single (ofDiagram (trefoilDiagram s)) 1) +
        3 • mk (Finsupp.single (ofDiagram (crossedDiagram s)) 1) +
        mk (Finsupp.single (ofDiagram unknotDiagram) 1) := by
  have h3 : ∀ d : CircleGaussDiagram,
      mk (Finsupp.single d 3) = 3 • mk (Finsupp.single d 1) := fun d => by
    rw [← map_nsmul, Finsupp.smul_single, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [subdiagramSum_trefoilDiagram, map_add, map_add, map_add, h3, h3, mk_single_kinkDiagram,
    smul_zero, add_zero]

/-! ### The Polyak algebra is not zero -/

/-- The coefficient of the diagram without arrows is a function on the Polyak algebra. -/
theorem exists_coeff_unknotDiagram :
    ∃ c : PolyakAlgebra →+ ℤ, ∀ x, c (mk x) = x (ofDiagram unknotDiagram) := by
  refine (existsUnique_lift (Finsupp.applyAddHom (ofDiagram unknotDiagram)) fun D D' _ => ?_).exists
  exact (subdiagramSum_apply_unknotDiagram D).trans (subdiagramSum_apply_unknotDiagram D').symm

/-- The diagram without arrows has infinite order in the Polyak algebra, while a kink is zero:
the Polyak algebra is not zero, and it is not the free abelian group on the Gauss diagrams. -/
theorem mk_single_unknotDiagram_eq_zero_iff (k : ℤ) :
    mk (Finsupp.single (ofDiagram unknotDiagram) k) = 0 ↔ k = 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_coeff_unknotDiagram
    have h1 := hc (Finsupp.single (ofDiagram unknotDiagram) k)
    rw [h, map_zero, Finsupp.single_eq_same] at h1
    exact h1.symm
  · rintro rfl
    rw [Finsupp.single_zero, map_zero]

/-- The empty set of arrows counts in the sum of all subdiagrams: the class of this sum in the
Polyak algebra is never zero, since the diagram without arrows has the coefficient `1` in it. -/
theorem mk_subdiagramSum_ne_zero (D : GaussDiagramB 1) : mk D.subdiagramSum ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_coeff_unknotDiagram
  intro h
  have h1 := hc D.subdiagramSum
  rw [h, map_zero, subdiagramSum_apply_unknotDiagram] at h1
  exact zero_ne_one h1

/-- A subdiagram keeps the signs of its own arrows.  Of two parallel arrows with the signs `s`
and `t`, the subdiagram on the second arrow is the kink with the sign `t`, and it is the kink
with the sign `s` only if `s = t`; being a kink, it has the class zero in the Polyak algebra. -/
theorem mk_single_restrict_bigonDiagram (s t : ℤˣ) :
    ofDiagram ((bigonDiagram s t).restrict {1}) = ofDiagram (kinkDiagram t) ∧
      (ofDiagram ((bigonDiagram s t).restrict {1}) = ofDiagram (kinkDiagram s) ↔ s = t) ∧
      mk (Finsupp.single (ofDiagram ((bigonDiagram s t).restrict {1})) 1) = 0 := by
  have h1 : ∀ s t : ℤˣ, ((bigonDiagram s t).restrict {1}).Iso (kinkDiagram t) := by decide
  have h2 : ∀ s t : ℤˣ, (kinkDiagram t).Iso (kinkDiagram s) ↔ s = t := by decide
  refine ⟨ofDiagram_eq_iff.2 (h1 s t), ?_, ?_⟩
  · rw [ofDiagram_eq_iff.2 (h1 s t), ofDiagram_eq_iff]
    exact h2 s t
  · rw [ofDiagram_eq_iff.2 (h1 s t)]
    exact mk_single_kinkDiagram t

/-- A subdiagram keeps the direction of its arrows.  The subdiagram of two parallel arrows with
the signs `s` and `t` on the set of both arrows is this diagram again; it is the diagram with the
two signs exchanged, which is the diagram with both arrows reversed, only if `s = t`; and it has
the class of the diagram in the Polyak algebra. -/
theorem mk_single_restrict_bigonDiagram_univ (s t : ℤˣ) :
    ofDiagram ((bigonDiagram s t).restrict {0, 1}) = ofDiagram (bigonDiagram s t) ∧
      (ofDiagram ((bigonDiagram s t).restrict {0, 1}) = ofDiagram (bigonDiagram t s) ↔ s = t) ∧
      mk (Finsupp.single (ofDiagram ((bigonDiagram s t).restrict {0, 1})) 1) =
        mk (Finsupp.single (ofDiagram (bigonDiagram s t)) 1) := by
  have h1 : ∀ s t : ℤˣ, ((bigonDiagram s t).restrict {0, 1}).Iso (bigonDiagram s t) := by decide
  have h2 : ∀ s t : ℤˣ, (bigonDiagram s t).Iso (bigonDiagram t s) ↔ s = t := by decide
  refine ⟨ofDiagram_eq_iff.2 (h1 s t), ?_, ?_⟩
  · rw [ofDiagram_eq_iff.2 (h1 s t), ofDiagram_eq_iff]
    exact h2 s t
  · rw [ofDiagram_eq_iff.2 (h1 s t)]

/-- The sum of all subdiagrams of two parallel arrows with the signs `s` and `t`, in the free
abelian group on the Gauss diagrams: the diagram, the first arrow alone, which is the kink with
the sign `s`, the second arrow alone, which is the kink with the sign `t`, and the diagram without
arrows.  Kinks being zero in the Polyak algebra, the class of this sum is the sum of the classes
of the diagram and of the diagram without arrows. -/
theorem mk_subdiagramSum_bigonDiagram (s t : ℤˣ) :
    (bigonDiagram s t).subdiagramSum =
        Finsupp.single (ofDiagram (bigonDiagram s t)) 1 +
          Finsupp.single (ofDiagram (kinkDiagram s)) 1 +
          Finsupp.single (ofDiagram (kinkDiagram t)) 1 +
          Finsupp.single (ofDiagram unknotDiagram) 1 ∧
      mk (bigonDiagram s t).subdiagramSum =
        mk (Finsupp.single (ofDiagram (bigonDiagram s t)) 1) +
          mk (Finsupp.single (ofDiagram unknotDiagram) 1) := by
  refine ⟨subdiagramSum_bigonDiagram s t, ?_⟩
  rw [subdiagramSum_bigonDiagram, map_add, map_add, map_add, mk_single_kinkDiagram,
    mk_single_kinkDiagram, add_zero, add_zero]

/-- The sum of all subdiagrams does not depend on the numbering of the arrows: it is a function
of the Gauss diagram, as the source has it, and so is its class in the Polyak algebra. -/
theorem mk_subdiagramSum_eq_of_iso {D D' : GaussDiagramB 1} (h : D.Iso D') :
    D.subdiagramSum = D'.subdiagramSum ∧ mk D.subdiagramSum = mk D'.subdiagramSum :=
  ⟨subdiagramSum_eq_of_iso h, congrArg mk (subdiagramSum_eq_of_iso h)⟩

/-! ### The invariant of virtual knots -/

/-- The class of the sum of all subdiagrams is an invariant of virtual knots with values in the
Polyak algebra. -/
theorem exists_virtualKnot_invariant :
    ∃ φ : VirtualKnot → PolyakAlgebra,
      ∀ D : GaussDiagramB 1, φ (VirtualKnot.ofDiagram D) = mk D.subdiagramSum := by
  refine VirtualKnot.exists_lift (fun D => mk D.subdiagramSum) fun D D' h => ?_
  rcases h with h | h | h | h
  · exact congrArg mk (subdiagramSum_eq_of_iso h)
  · exact mk_subdiagramSum_eq (Or.inl (Or.inl h))
  · exact mk_subdiagramSum_eq (Or.inl (Or.inr (Or.inl h)))
  · exact mk_subdiagramSum_eq (Or.inl (Or.inr (Or.inr h)))

end PolyakAlgebra

end Virtual
