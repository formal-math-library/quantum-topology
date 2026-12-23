import Canon.GarsideBaxter.DualArtin.Sanity
import Canon.Published3.Coxeter.DualArtinLift

/-!
# Tests for the universal property of the dual Artin group

* Examples: the inclusion of the interval in the Coxeter group and the reflection length, as an
  element of an infinite cyclic group, are multiplicative on the interval. They give the natural
  homomorphism to the Coxeter group and the degree.
* Not an example: inversion is not multiplicative on the interval below a product of two reflections
  of the infinite dihedral group.
* Universal property: the interval maps to the dual Artin group, each map that is multiplicative on
  the interval is the composite of this map with one and only one homomorphism, the lift, and every
  homomorphism is a lift.
-/

namespace Published3.DualArtinLiftSanity

open Published3.Coxeter GarsideBaxter GarsideBaxter.CoxeterIntervalSanity DihedralGroup

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)

/-- Example. The inclusion of the interval in the Coxeter group is multiplicative. -/
theorem isIntervalMul_val : IsIntervalMul cs fun u : reflectionInterval cs w => (u : W) :=
  fun _ _ _ h _ => h

/-- Example. The reflection length is multiplicative on the interval, although the reflections have
square `1` in the Coxeter group. -/
theorem isIntervalMul_length : IsIntervalMul cs fun u : reflectionInterval cs w =>
    Multiplicative.ofAdd (reflectionLength cs (u : W) : ℤ) := fun u v x _ h => by
  simp only [h, Nat.cast_add, ofAdd_add]

/-- Not an example. For the reflections `s` and `t` of the infinite dihedral group the inverse of
`s t` is `t s`, and not `s t`. -/
theorem not_isIntervalMul_inv : ¬ IsIntervalMul infiniteDihedral
    fun u : reflectionInterval infiniteDihedral (r 1) => (u : DihedralGroup 0)⁻¹ := by
  intro h
  have hs (i : ZMod 0) : sr i ∈ reflectionInterval infiniteDihedral (r 1) :=
    (mem_interval_infiniteDihedral _).mpr (by simp)
  have := h ⟨sr 0, hs 0⟩ ⟨sr 1, hs 1⟩ ⟨r 1, self_mem_reflectionInterval _ _⟩ (by simp)
    (by simp [reflectionLength_sr, reflectionLength_r])
  simp at this

variable {cs w}

/-- Property. The lift sends the generator of a reflection to the value of the reflection. -/
theorem dualArtinLift_of (f : reflectionInterval cs w → G) (hf : IsIntervalMul cs f)
    (t : IntervalReflection cs w) :
    dualArtinLift f hf (DualArtinGroup.of cs w t) = f ⟨t, t.2.2⟩ :=
  PresentedGroup.toGroup.of _

variable (cs w) in
/-- Value. The inclusion gives the natural homomorphism to the Coxeter group. -/
theorem dualArtinLift_val (t : IntervalReflection cs w) :
    dualArtinLift _ (isIntervalMul_val cs w) (DualArtinGroup.of cs w t) = t :=
  dualArtinLift_of _ _ t

variable (cs w) in
/-- Value. The reflection length gives the degree, which is one on every generator. -/
theorem dualArtinLift_length (t : IntervalReflection cs w) :
    dualArtinLift _ (isIntervalMul_length cs w) (DualArtinGroup.of cs w t) =
      Multiplicative.ofAdd 1 := by
  rw [dualArtinLift_of, reflectionLength_of_isReflection cs t.2.1, Nat.cast_one]

/-- Every element of the interval is a shortest product of reflections of the interval. -/
theorem exists_word (u : reflectionInterval cs w) : ∃ l : List (IntervalReflection cs w),
    (u : W) = intervalWordProd cs l ∧ reflectionLength cs (u : W) = l.length := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨L, hL, hLr, rfl⟩ := exists_minimal_reflection_word cs u
  have hin : ∀ t ∈ L, t ∈ reflectionInterval cs w := fun t ht => by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ht
    rw [List.prod_append, List.prod_cons, ← mul_assoc] at hu hL
    refine mem_reflectionInterval_of_mul cs hu ?_
    have hp := reflectionLength_prod_le cs (l := p) fun r hr => hLr r (by simp [hr])
    have hq := reflectionLength_prod_le cs (l := q) fun r hr => hLr r (by simp [hr])
    rw [← hL, reflectionLength_of_isReflection cs (hLr t ht), List.length_append, List.length_cons]
    omega
  exact ⟨L.pmap Subtype.mk fun t ht => ⟨hLr t ht, hin t ht⟩,
    by simp [intervalWordProd, List.map_pmap, List.pmap_eq_map], by simp [hL]⟩

variable (cs w) in
/-- Universal property. The interval maps to the dual Artin group: there is a map that is
multiplicative on the interval and sends every reflection to its generator. -/
theorem exists_isIntervalMul_of :
    ∃ ι : reflectionInterval cs w → DualArtinGroup cs w, IsIntervalMul cs ι ∧
      ∀ t : IntervalReflection cs w, ι ⟨t, t.2.2⟩ = DualArtinGroup.of cs w t := by
  choose l hl hl' using exists_word (cs := cs) (w := w)
  have key (k : List (IntervalReflection cs w)) (u : reflectionInterval cs w)
      (h : (u : W) = intervalWordProd cs k) (h' : reflectionLength cs (u : W) = k.length) :
      ((l u).map (DualArtinGroup.of cs w)).prod = (k.map (DualArtinGroup.of cs w)).prod :=
    DualArtinGroup.prod_of_eq cs ((hl u).symm.trans h) (by rw [← hl]; exact u.2)
      (by rw [← hl, hl']) (h'.symm.trans (hl' u))
  refine ⟨fun u => ((l u).map (DualArtinGroup.of cs w)).prod, fun u v x h h' => ?_, fun t => ?_⟩
  · rw [← List.prod_append, ← List.map_append]
    refine key _ _ ?_ (by rw [h', hl', hl', List.length_append])
    rw [h, hl u, hl v]
    simp [intervalWordProd]
  · simpa using key [t] ⟨t, t.2.2⟩ (by simp [intervalWordProd])
      (reflectionLength_of_isReflection cs t.2.1)

/-- Universal property. A map that is multiplicative on the interval is the composite of the map of
the interval to the dual Artin group with one and only one homomorphism, its lift. -/
theorem comp_eq_iff_eq_dualArtinLift {ι : reflectionInterval cs w → DualArtinGroup cs w}
    (hι : IsIntervalMul cs ι)
    (hι' : ∀ t : IntervalReflection cs w, ι ⟨t, t.2.2⟩ = DualArtinGroup.of cs w t)
    {f : reflectionInterval cs w → G} (hf : IsIntervalMul cs f) (φ : DualArtinGroup cs w →* G) :
    φ ∘ ι = f ↔ φ = dualArtinLift f hf := by
  refine ⟨fun h => DualArtinSanity.hom_eq cs fun t => ?_, fun h => funext fun u => ?_⟩
  · rw [dualArtinLift_of, ← h, Function.comp_apply, hι']
  · obtain ⟨l, hl, hl'⟩ := exists_word u
    rw [h, Function.comp_apply, ← hι.prod_eq l u hl hl', ← hf.prod_eq l u hl hl', map_list_prod,
      List.map_map]
    exact congrArg List.prod (List.map_congr_left fun t _ =>
      (congrArg _ (hι' t)).trans (dualArtinLift_of f hf t))

/-- Universal property. Every homomorphism of the dual Artin group is a lift. -/
theorem exists_eq_dualArtinLift (φ : DualArtinGroup cs w →* G) :
    ∃ (f : reflectionInterval cs w → G) (hf : IsIntervalMul cs f), φ = dualArtinLift f hf := by
  obtain ⟨ι, hι, hι'⟩ := exists_isIntervalMul_of cs w
  have hf : IsIntervalMul cs (φ ∘ ι) := fun u v x h h' => by
    rw [Function.comp_apply, hι u v x h h', map_mul]
    rfl
  exact ⟨φ ∘ ι, hf, (comp_eq_iff_eq_dualArtinLift hι hι' hf φ).mp rfl⟩

end Published3.DualArtinLiftSanity
