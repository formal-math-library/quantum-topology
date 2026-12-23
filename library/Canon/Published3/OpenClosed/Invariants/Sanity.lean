/-
Tests for the invariants of open-closed surfaces.
-/
import Canon.Published3.OpenClosed.Invariants
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Tests for the invariants of open-closed surfaces

* Intervals on the same boundary circle lie on the same component.
* The generating surfaces: the disc, the pair of pants, the zipper, the half disc and the merging
  strip have Euler characteristics `1`, `-1`, `0`, `1` and `1`; a closed surface of genus `g` has
  `2 - 2 g`, and a window lowers the Euler characteristic by one.
* The strip and the annulus with an interval on each boundary circle have different invariants, and
  so have surfaces of different genus.
* Isomorphism is an equivalence relation, and isomorphic invariants have the same numbers of
  boundary circles and Euler characteristics. The Euler characteristic of a disjoint union is the
  sum of those of its parts.
-/

namespace Published3.OpenClosedInvariants

section General

variable {C I C' I' : Type*} [Finite C] [Finite I] [Finite C'] [Finite I']
  (S T U : OpenClosedInvariants C I) (V : OpenClosedInvariants C' I')

/-- Intervals on the same circle of the boundary lie on the same component. -/
theorem intervalComponent_eq_of_sameCycle {i j : I} (h : S.next.SameCycle i j) :
    S.intervalComponent i = S.intervalComponent j := by
  have hp : ∀ (n : ℕ) (i : I), S.intervalComponent ((S.next ^ n) i) = S.intervalComponent i :=
    fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply, S.intervalComponent_next, ih]
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact (hp n i).symm

/-- The invariants of a surface are isomorphic to themselves. -/
theorem nonempty_iso_refl : Nonempty (Iso S S) :=
  ⟨⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩

variable {S T U}

/-- Isomorphism of invariants is symmetric. -/
theorem nonempty_iso_symm (e : Iso S T) : Nonempty (Iso T S) :=
  ⟨⟨e.component.symm, fun c => by rw [← e.circleComponent, Equiv.symm_apply_apply],
    fun i => by rw [← e.intervalComponent, Equiv.symm_apply_apply], e.next.symm,
    fun x => by rw [← e.windows, Equiv.apply_symm_apply],
    fun x => by rw [← e.genus, Equiv.apply_symm_apply]⟩⟩

/-- Isomorphism of invariants is transitive. -/
theorem nonempty_iso_trans (e : Iso S T) (f : Iso T U) : Nonempty (Iso S U) :=
  ⟨⟨e.component.trans f.component,
    fun c => by rw [Equiv.trans_apply, e.circleComponent, f.circleComponent],
    fun i => by rw [Equiv.trans_apply, e.intervalComponent, f.intervalComponent],
    e.next.trans f.next, fun x => by rw [Equiv.trans_apply, f.windows, e.windows],
    fun x => by rw [Equiv.trans_apply, f.genus, e.genus]⟩⟩

/-- Corresponding components of surfaces with isomorphic invariants have the same number of boundary
circles. -/
theorem Iso.boundaryCount_eq (e : Iso S T) (x : S.Component) :
    T.boundaryCount (e.component x) = S.boundaryCount x := by
  have h1 : ∀ c, T.circleComponent c = e.component x ↔ S.circleComponent c = x := fun c => by
    rw [← e.circleComponent, e.component.apply_eq_iff_eq]
  have h2 : ∀ i, T.intervalComponent i = e.component x ↔ S.intervalComponent i = x := fun i => by
    rw [← e.intervalComponent, e.component.apply_eq_iff_eq]
  simp only [boundaryCount, h1, h2, e.windows]
  rw [e.next]

/-- Corresponding components of surfaces with isomorphic invariants have the same Euler
characteristic. -/
theorem Iso.eulerChar_eq (e : Iso S T) (x : S.Component) :
    T.eulerChar (e.component x) = S.eulerChar x := by
  rw [eulerChar, eulerChar, e.boundaryCount_eq, e.genus]

/-- Surfaces with isomorphic invariants have the same Euler characteristic. -/
theorem Iso.totalEulerChar_eq (e : Iso S T) : T.totalEulerChar = S.totalEulerChar := by
  rw [totalEulerChar, totalEulerChar, ← finsum_comp_equiv e.component]
  exact finsum_congr e.eulerChar_eq

variable (S)

/-- The cycles of two permutations are those of their sum. -/
theorem sameCycle_sumCongr {A B : Type*} (σ : Equiv.Perm A) (τ : Equiv.Perm B) :
    (∀ i j, Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) (Sum.inl i) (Sum.inl j) ↔ σ.SameCycle i j) ∧
    ∀ i j, Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) (Sum.inr i) (Sum.inr j) ↔ τ.SameCycle i j := by
  have h : ∀ n : ℤ, (Equiv.sumCongr σ τ : Equiv.Perm (A ⊕ B)) ^ n =
      Equiv.sumCongr (σ ^ n) (τ ^ n) :=
    fun n => (map_zpow (Equiv.Perm.sumCongrHom A B) (σ, τ) n).symm
  constructor <;> intro i j <;> refine exists_congr fun n => ?_ <;> rw [h] <;> simp

/-- A component of the first surface keeps its number of boundary circles in a disjoint union. -/
theorem boundaryCount_disjointUnion_inl (x : S.Component) :
    (S.disjointUnion V).boundaryCount (Sum.inl x) = S.boundaryCount x := by
  have h1 : {c | (S.disjointUnion V).circleComponent c = Sum.inl x} =
      Sum.inl '' {c | S.circleComponent c = x} := by
    ext (c | c) <;> simp [disjointUnion]
  have h2 : {i | (S.disjointUnion V).intervalComponent i = Sum.inl x} =
      Sum.inl '' {i | S.intervalComponent i = x} := by
    ext (c | c) <;> simp [disjointUnion]
  let f : Quotient (Equiv.Perm.SameCycle.setoid S.next) →
      Quotient (Equiv.Perm.SameCycle.setoid (S.disjointUnion V).next) :=
    Quotient.map Sum.inl fun i j h => ((sameCycle_sumCongr S.next V.next).1 i j).2 h
  have hf : Function.Injective f := by
    rintro ⟨i⟩ ⟨j⟩ h
    exact Quotient.sound (((sameCycle_sumCongr S.next V.next).1 i j).1 (Quotient.exact h))
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
  · rw [h1, Set.ncard_image_of_injective _ Sum.inl_injective]
  · rw [h2, ← Set.ncard_image_of_injective _ hf, Set.image_image, Set.image_image]
    rfl

/-- A component of the second surface keeps its number of boundary circles in a disjoint union. -/
theorem boundaryCount_disjointUnion_inr (x : V.Component) :
    (S.disjointUnion V).boundaryCount (Sum.inr x) = V.boundaryCount x := by
  have h1 : {c | (S.disjointUnion V).circleComponent c = Sum.inr x} =
      Sum.inr '' {c | V.circleComponent c = x} := by
    ext (c | c) <;> simp [disjointUnion]
  have h2 : {i | (S.disjointUnion V).intervalComponent i = Sum.inr x} =
      Sum.inr '' {i | V.intervalComponent i = x} := by
    ext (c | c) <;> simp [disjointUnion]
  let f : Quotient (Equiv.Perm.SameCycle.setoid V.next) →
      Quotient (Equiv.Perm.SameCycle.setoid (S.disjointUnion V).next) :=
    Quotient.map Sum.inr fun i j h => ((sameCycle_sumCongr S.next V.next).2 i j).2 h
  have hf : Function.Injective f := by
    rintro ⟨i⟩ ⟨j⟩ h
    exact Quotient.sound (((sameCycle_sumCongr S.next V.next).2 i j).1 (Quotient.exact h))
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
  · rw [h1, Set.ncard_image_of_injective _ Sum.inr_injective]
  · rw [h2, ← Set.ncard_image_of_injective _ hf, Set.image_image, Set.image_image]
    rfl

/-- A component of the first surface keeps its Euler characteristic in a disjoint union. -/
theorem eulerChar_disjointUnion_inl (x : S.Component) :
    (S.disjointUnion V).eulerChar (Sum.inl x) = S.eulerChar x :=
  congrArg (fun n : ℕ => (2 - 2 * S.genus x - n : ℤ)) (boundaryCount_disjointUnion_inl S V x)

/-- A component of the second surface keeps its Euler characteristic in a disjoint union. -/
theorem eulerChar_disjointUnion_inr (x : V.Component) :
    (S.disjointUnion V).eulerChar (Sum.inr x) = V.eulerChar x :=
  congrArg (fun n : ℕ => (2 - 2 * V.genus x - n : ℤ)) (boundaryCount_disjointUnion_inr S V x)

/-- The Euler characteristic of a disjoint union is the sum of the Euler characteristics. -/
theorem totalEulerChar_disjointUnion :
    (S.disjointUnion V).totalEulerChar = S.totalEulerChar + V.totalEulerChar := by
  have := @Fintype.ofFinite S.Component S.finite
  have := @Fintype.ofFinite V.Component V.finite
  have h : ∀ f : S.Component ⊕ V.Component → ℤ,
      ∑ᶠ x, f x = ∑ᶠ x, f (Sum.inl x) + ∑ᶠ x, f (Sum.inr x) := fun f => by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Fintype.sum_sum_type]
  exact (h _).trans (congrArg₂ (· + ·) (finsum_congr (eulerChar_disjointUnion_inl S V))
    (finsum_congr (eulerChar_disjointUnion_inr S V)))

/-- A connected surface has as many boundary circles as there are circles in its black boundary,
windows, and cycles of the open boundary permutation. -/
theorem boundaryCount_of_subsingleton [Subsingleton S.Component] (x : S.Component) :
    S.boundaryCount x =
      Nat.card C + S.windows x + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid S.next)) := by
  have h1 : {c | S.circleComponent c = x} = Set.univ :=
    Set.eq_univ_of_forall fun c => Subsingleton.elim _ _
  have h2 : {i | S.intervalComponent i = x} = Set.univ :=
    Set.eq_univ_of_forall fun i => Subsingleton.elim _ _
  rw [boundaryCount, h1, h2, Set.image_univ, Set.ncard_univ, Quotient.mk_surjective.range_eq,
    Set.ncard_univ]

/-- The invariants of connected surfaces are isomorphic if and only if they have the same open
boundary permutation, window number and genus. -/
theorem nonempty_iso_iff_of_connected (T : OpenClosedInvariants C I) [Subsingleton S.Component]
    [Subsingleton T.Component] (x : S.Component) (y : T.Component) :
    Nonempty (Iso S T) ↔ S.next = T.next ∧ S.windows x = T.windows y ∧ S.genus x = T.genus y := by
  constructor
  · rintro ⟨e⟩
    rw [← e.windows, ← e.genus, Subsingleton.elim (e.component x) y]
    exact ⟨e.next, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨fun _ => y, fun _ => x, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _, h1, fun z => ?_, fun z => ?_⟩⟩
    · rw [Subsingleton.elim z x, h2]
      rfl
    · rw [Subsingleton.elim z x, h3]
      rfl

end General

section Examples

/-- A permutation with a single cycle. -/
theorem card_cycles_eq_one {A : Type*} (σ : Equiv.Perm A) (a : A) (h : ∀ i, σ.SameCycle a i) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨⟦a⟧⟩⟩
  rintro ⟨i⟩ ⟨j⟩
  exact Quotient.sound ((h i).symm.trans (h j))

/-- The identity has a cycle for every element. -/
theorem card_cycles_one (A : Type*) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm A))) = Nat.card A := by
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk _) ⟨fun i j h => ?_,
    Quotient.mk_surjective⟩)).symm
  exact Equiv.Perm.sameCycle_one.1 (Quotient.exact h)

/-- A connected closed surface of genus `g` has the Euler characteristic `2 - 2 g`. -/
theorem eulerChar_closed (g : ℕ) (S : OpenClosedInvariants (Fin 0) (Fin 0)) (x : S.Component)
    (hx : ∀ y, y = x) (hw : S.windows x = 0) (hg : S.genus x = g) :
    S.eulerChar x = 2 - 2 * g := by
  have : Subsingleton S.Component := ⟨fun a b => (hx a).trans (hx b).symm⟩
  have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid S.next)) :=
    ⟨fun q => q.out.elim0⟩
  simp [eulerChar, boundaryCount_of_subsingleton, hw, hg]

/-- The pair of pants has three boundary circles and the Euler characteristic `-1`. -/
theorem eulerChar_pants (S : OpenClosedInvariants (Fin 3) (Fin 0)) (x : S.Component)
    (hx : ∀ y, y = x) (hw : S.windows x = 0) (hg : S.genus x = 0) : S.eulerChar x = -1 := by
  have : Subsingleton S.Component := ⟨fun a b => (hx a).trans (hx b).symm⟩
  have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid S.next)) :=
    ⟨fun q => q.out.elim0⟩
  simp [eulerChar, boundaryCount_of_subsingleton, hw, hg]

/-- A sphere with one circle in the black boundary and one window is an annulus, with the Euler
characteristic zero. -/
theorem eulerChar_annulus (S : OpenClosedInvariants (Fin 1) (Fin 0)) (x : S.Component)
    (hx : ∀ y, y = x) (hw : S.windows x = 1) (hg : S.genus x = 0) : S.eulerChar x = 0 := by
  have : Subsingleton S.Component := ⟨fun a b => (hx a).trans (hx b).symm⟩
  have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid S.next)) :=
    ⟨fun q => q.out.elim0⟩
  simp [eulerChar, boundaryCount_of_subsingleton, hw, hg]

/-- The zipper, an annulus with one circle and one interval in the black boundary, has the Euler
characteristic zero. -/
theorem eulerChar_zipper (S : OpenClosedInvariants (Fin 1) (Fin 1)) (x : S.Component)
    (hx : ∀ y, y = x) (hw : S.windows x = 0) (hg : S.genus x = 0) : S.eulerChar x = 0 := by
  have : Subsingleton S.Component := ⟨fun a b => (hx a).trans (hx b).symm⟩
  simp [eulerChar, boundaryCount_of_subsingleton, hw, hg]

/-- The merging strip, a disc with three intervals in the black boundary, has a single boundary
circle and the Euler characteristic one. -/
theorem eulerChar_mergingStrip (S : OpenClosedInvariants (Fin 0) (Fin 3)) (x : S.Component)
    (hx : ∀ y, y = x) (hn : S.next = finRotate 3) (hw : S.windows x = 0) (hg : S.genus x = 0) :
    S.eulerChar x = 1 := by
  have : Subsingleton S.Component := ⟨fun a b => (hx a).trans (hx b).symm⟩
  have h := card_cycles_eq_one S.next 0 fun i => by
    rw [hn]
    refine isCycle_finRotate.sameCycle ?_ ?_ <;> revert i <;> decide
  simp [eulerChar, boundaryCount_of_subsingleton, hw, hg, h]

/-- A strip, whose two intervals follow each other, is a disc, and its Euler characteristic is one.
-/
theorem eulerChar_strip (S : OpenClosedInvariants (Fin 0) (Fin 2)) (x : S.Component)
    (hx : ∀ y, y = x) (hn : S.next = Equiv.swap 0 1) (hw : S.windows x = 0) (hg : S.genus x = 0) :
    S.eulerChar x = 1 := by
  have : Subsingleton S.Component := ⟨fun a b => (hx a).trans (hx b).symm⟩
  have h := card_cycles_eq_one S.next 0 fun i => ⟨i, by rw [hn]; revert i; decide⟩
  simp [eulerChar, boundaryCount_of_subsingleton, hw, hg, h]

/-- An annulus with one interval on each of its boundary circles has the Euler characteristic zero.
-/
theorem eulerChar_openAnnulus (S : OpenClosedInvariants (Fin 0) (Fin 2)) (x : S.Component)
    (hx : ∀ y, y = x) (hn : S.next = 1) (hw : S.windows x = 0) (hg : S.genus x = 0) :
    S.eulerChar x = 0 := by
  have : Subsingleton S.Component := ⟨fun a b => (hx a).trans (hx b).symm⟩
  simp [eulerChar, boundaryCount_of_subsingleton, hw, hg, hn, card_cycles_one]

/-- The two intervals of a strip lie on the same component. -/
theorem intervalComponent_strip (S : OpenClosedInvariants (Fin 0) (Fin 2))
    (hS : S.next = Equiv.swap 0 1) : S.intervalComponent 0 = S.intervalComponent 1 :=
  S.intervalComponent_eq_of_sameCycle ⟨1, by simp [hS]⟩

/-- In a disjoint union, a disc whose boundary is a window remains a disc. -/
theorem eulerChar_disjointUnion_disc (S T : OpenClosedInvariants (Fin 0) (Fin 0)) (y : T.Component)
    (hy : ∀ z, z = y) (hw : T.windows y = 1) (hg : T.genus y = 0) :
    (S.disjointUnion T).eulerChar (Sum.inr y) = 1 := by
  have : Subsingleton T.Component := ⟨fun a b => (hy a).trans (hy b).symm⟩
  have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid T.next)) := ⟨fun q => q.out.elim0⟩
  rw [eulerChar_disjointUnion_inr]
  simp [eulerChar, boundaryCount_of_subsingleton, hw, hg]

/-- Two spheres have the Euler characteristic four. -/
theorem totalEulerChar_two_spheres (S : OpenClosedInvariants (Fin 0) (Fin 0)) (x : S.Component)
    (hx : ∀ y, y = x) (hw : S.windows x = 0) (hg : S.genus x = 0) :
    (S.disjointUnion S).totalEulerChar = 4 := by
  have h : S.totalEulerChar = 2 := by
    rw [totalEulerChar, finsum_eq_single _ x fun y hy => absurd (hx y) hy,
      eulerChar_closed 0 S x hx hw hg]
    rfl
  rw [totalEulerChar_disjointUnion, h]
  rfl

/-- The strip and the annulus with one interval on each boundary circle have different invariants.
-/
theorem isEmpty_iso_strip_openAnnulus (S T : OpenClosedInvariants (Fin 0) (Fin 2))
    (hS : S.next = Equiv.swap 0 1) (hT : T.next = 1) : IsEmpty (Iso S T) := by
  refine ⟨fun e => ?_⟩
  have h := e.next
  rw [hS, hT] at h
  exact absurd (DFunLike.congr_fun h 0) (by decide)

/-- It matters on which component a circle of the black boundary lies: on one of genus zero or on
one of genus one. -/
theorem isEmpty_iso_of_circle (S T : OpenClosedInvariants (Fin 1) (Fin 0))
    (hS : S.genus (S.circleComponent 0) = 0) (hT : T.genus (T.circleComponent 0) = 1) :
    IsEmpty (Iso S T) :=
  ⟨fun e => absurd (e.genus (S.circleComponent 0)) (by rw [e.circleComponent, hS, hT]; decide)⟩

/-- It matters on which component an interval of the black boundary lies: on one of genus zero or on
one of genus one. -/
theorem isEmpty_iso_of_interval (S T : OpenClosedInvariants (Fin 0) (Fin 1))
    (hS : S.genus (S.intervalComponent 0) = 0) (hT : T.genus (T.intervalComponent 0) = 1) :
    IsEmpty (Iso S T) :=
  ⟨fun e => absurd (e.genus (S.intervalComponent 0)) (by rw [e.intervalComponent, hS, hT]; decide)⟩

/-- The sphere and the torus have different invariants. -/
theorem isEmpty_iso_sphere_torus (S T : OpenClosedInvariants (Fin 0) (Fin 0))
    (hS : ∀ x, S.genus x = 0) (hT : ∀ x, T.genus x = 1) (x : S.Component) : IsEmpty (Iso S T) :=
  ⟨fun e => absurd (e.genus x) (by rw [hS, hT]; decide)⟩

/-- The pair of pants: three circles on one component. -/
def pants : OpenClosedInvariants (Fin 3) (Fin 0) where
  Component := Unit
  circleComponent _ := ()
  intervalComponent _ := ()
  next := 1
  intervalComponent_next _ := rfl
  windows _ := 0
  genus _ := 0

/-- The Euler characteristic of the pair of pants. -/
theorem eulerChar_pants_eq : pants.eulerChar () = -1 :=
  eulerChar_pants pants () (fun _ => rfl) rfl rfl

/-- The strip between two intervals. -/
def strip : OpenClosedInvariants (Fin 0) (Fin 2) where
  Component := Unit
  circleComponent _ := ()
  intervalComponent _ := ()
  next := Equiv.swap 0 1
  intervalComponent_next _ := rfl
  windows _ := 0
  genus _ := 0

/-- The Euler characteristic of the strip and of two strips. -/
theorem totalEulerChar_strip :
    strip.totalEulerChar = 1 ∧ (strip.disjointUnion strip).totalEulerChar = 2 := by
  have h : strip.totalEulerChar = 1 := by
    exact (finsum_eq_single _ (() : strip.Component) fun y hy => absurd rfl hy).trans
      (eulerChar_strip strip () (fun _ => rfl) rfl rfl rfl)
  exact ⟨h, by rw [totalEulerChar_disjointUnion, h]; rfl⟩

/-- A connected surface of genus zero with four circles and six intervals in its black boundary and
the open boundary permutation `(2 5 6) (3 4)`, which is the permutation of the example in the
source. The intervals are numbered from zero here. -/
def sixIntervals : OpenClosedInvariants (Fin 4) (Fin 6) where
  Component := Unit
  circleComponent _ := ()
  intervalComponent _ := ()
  next := Equiv.swap 1 4 * Equiv.swap 4 5 * Equiv.swap 2 3
  intervalComponent_next _ := rfl
  windows _ := 0
  genus _ := 0

/-- The surface has the four circles and one boundary circle for each of the cycles `(1)`, `(2 5 6)`
and `(3 4)`. -/
theorem boundaryCount_sixIntervals : sixIntervals.boundaryCount () = 7 := by
  have : Subsingleton sixIntervals.Component := inferInstanceAs (Subsingleton Unit)
  have h : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid sixIntervals.next)) = 3 := by
    let σ : Equiv.Perm (Fin 6) := Equiv.swap 1 4 * Equiv.swap 4 5 * Equiv.swap 2 3
    let _ : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r :=
      fun a b => inferInstanceAs (Decidable (σ.SameCycle a b))
    let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Quotient.fintype _
    exact (Nat.card_eq_fintype_card (α := Quotient (Equiv.Perm.SameCycle.setoid σ))).trans
      (by decide)
  refine (boundaryCount_of_subsingleton sixIntervals ()).trans ?_
  rw [h, Nat.card_fin]
  rfl

end Examples

end Published3.OpenClosedInvariants
