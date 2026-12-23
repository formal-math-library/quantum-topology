/-
Tests for the direct limit of the Floer groups over the integers.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.NoCircles
import Canon.Lemmas.StatementNotions.SignedContactElement.GeneratorClass
import Canon.Lemmas.StatementNotions.SignedFloerLimit.SignedSystem
import Canon.StatementNotions.SignedFloerLimit.Witnesses.SphereCircle
import Canon.StatementNotions.SignedStepMap.Sanity

/-!
# Tests for the direct limit of the Floer groups over the integers

* The elements of modules that isomorphisms join, in general: two elements are the same exactly when
  an isomorphism carries the one to the other or both count as zero; functions on them are the
  families of functions that respect this; with the change of sign as the one isomorphism the
  elements of `ℤ` are the natural numbers.
* Every element is represented at a vertex with a system of orientations in the canonical class.  An
  element of a Floer group and its image under a move are the same, and so are an element and its
  negative.  If composites of moves from a pair to itself are the identity up to sign, then no other
  elements of its group are the same.
* If composites of moves are unique up to sign, then signs can be chosen for them so that they form a
  transitive system, and the limit is the group of this system modulo `±1`.
* There is one zero.  The elements of the groups of other systems count as zero.
* The sign is forgotten, so the limit has multiples and a zero, and no addition: on the three-sphere
  none is that of the group `ℤ`.
* Where the group is `ℤ` its elements are the natural numbers.  On the three-sphere `0`, `1` and `2`
  differ, and the diagrams of genus zero and one have the same elements.
* On a diagram of `S² × S¹` one system of orientations is canonical, with the group `ℤ²`, and another
  with the group `ℤ/2` is not.
* Elements of one parity stay elements of one parity.  So on `S² × S¹` two elements of `ℤ²` are the
  same only if their coordinates agree up to signs and order, and an automorphism of `ℤ²` joins two
  elements that are not the same.
-/

namespace StatementNotions.SignedFloerLimit

open FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff Polynomial

section Model

variable {R ι : Type*} [Semiring R] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)] {r : ∀ i j, (A i ≃ₗ[R] A j) → Prop} {K : Set ι}

/-- **When inverses and composites are among the isomorphisms**, two elements are the same exactly
when one of the isomorphisms carries the one to the other, or both count as zero. -/
theorem model_eq_iff (hr : IsGroupoid r) {i j : ι} (a : A i) (b : A j) :
    (model.mk i a : model r K) = model.mk j b ↔
      (∃ F, r i j F ∧ F a = b) ∨ (i ∈ reached r K → a = 0) ∧ (j ∈ reached r K → b = 0) :=
  ⟨exists_or_of_model_eq hr id fun hF => ⟨_, hr.symm hF⟩, fun h => Quot.sound h⟩

/-- **The universal property**: the functions on the limit are the families of functions on the
modules that the isomorphisms respect and that have one value at all elements that count as zero. -/
theorem existsUnique_model_lift {P : Type*} (g : ∀ i, A i → P)
    (hg : ∀ i j F, r i j F → ∀ a, g j (F a) = g i a) (p : P)
    (h0 : ∀ i a, (i ∈ reached r K → a = 0) → g i a = p) :
    ∃! G : model r K → P, ∀ i a, G (model.mk i a) = g i a := by
  refine ⟨Quot.lift (fun a => g a.1 a.2) fun a b h => ?_, fun _ _ => rfl,
    fun _ hG => funext fun c => Quot.inductionOn c fun a => hG a.1 a.2⟩
  rcases h with ⟨F, hF, e⟩ | ⟨ha, hb⟩
  · exact e ▸ (hg _ _ F hF a.2).symm
  · exact (h0 _ _ ha).trans (h0 _ _ hb).symm

end Model

/-- Values: with the identity alone two integers are the same when they are equal, with the change
of sign when they are equal up to sign. -/
theorem model_int_iff (a b : ℤ) :
    ((model.mk () a : model (A := fun _ : Unit => ℤ) (fun _ _ F => F = .refl ℤ ℤ) Set.univ) =
        model.mk () b ↔ a = b) ∧
      ((model.mk () a : model (A := fun _ : Unit => ℤ) (fun _ _ F => F = .neg ℤ) Set.univ) =
        model.mk () b ↔ a = b ∨ a = -b) := by
  refine ⟨⟨fun h => ?_, fun h => h ▸ rfl⟩, fun h => ?_, ?_⟩
  · obtain ⟨G, hG, -⟩ := existsUnique_model_lift (K := Set.univ)
      (r := fun _ _ F => F = .refl ℤ ℤ) (fun (_ : Unit) (a : ℤ) => a) (fun _ _ F hF _ => hF ▸ rfl) 0
      fun _ _ h => h ⟨(), trivial, .refl⟩
    exact (hG () a).symm.trans ((congrArg G h).trans (hG () b))
  · obtain ⟨G, hG, -⟩ := existsUnique_model_lift (r := fun _ _ F => F = .neg ℤ) (K := Set.univ)
      (fun (_ : Unit) (a : ℤ) => a.natAbs) (fun _ _ F hF a => hF ▸ Int.natAbs_neg a) 0
      fun _ _ h => Int.natAbs_eq_zero.2 (h ⟨(), trivial, .refl⟩)
    exact Int.natAbs_eq_natAbs_iff.1 ((hG () a).symm.trans ((congrArg G h).trans (hG () b)))
  · rintro (rfl | rfl)
    · rfl
    · exact (Quot.sound (.inl ⟨_, rfl, rfl⟩)).symm

/-- Values: of two copies of `ℤ` only the first is to count.  Without isomorphisms the integers of the
first differ and those of the second are all the same; with the identity from the first to the second
the integers of the second differ too. -/
theorem model_bool_iff (a b : ℤ) :
    ((model.mk true a : model (A := fun _ : Bool => ℤ) (R := ℤ) (fun _ _ _ => False) {true}) =
        model.mk true b ↔ a = b) ∧
      (model.mk false a : model (A := fun _ : Bool => ℤ) (R := ℤ) (fun _ _ _ => False) {true}) =
        model.mk false b ∧
      ((model.mk false a : model (A := fun _ : Bool => ℤ) (fun _ _ F => F = .refl ℤ ℤ) {true}) =
        model.mk false b ↔ a = b) := by
  have h1 : ∀ i ∈ reached (R := ℤ) (A := fun _ : Bool => ℤ) (fun _ _ _ => False) {true},
      i = true := by
    rintro i ⟨_, rfl, h⟩
    induction h with
    | refl => rfl
    | tail _ h => exact h.choose_spec.elim
  refine ⟨⟨fun h => ?_, fun h => h ▸ rfl⟩, Quot.sound (.inr ⟨fun h => ?_, fun h => ?_⟩),
    fun h => ?_, fun h => h ▸ rfl⟩
  · obtain ⟨G, hG, -⟩ := existsUnique_model_lift (R := ℤ) (A := fun _ : Bool => ℤ)
      (r := fun _ _ _ => False) (K := {true}) (fun i a => if i then a else 0) nofun 0
      fun i a h => by
        cases i
        exacts [rfl, h ⟨true, rfl, .refl⟩]
    exact (hG true a).symm.trans ((congrArg G h).trans (hG true b))
  · exact absurd (h1 _ h) Bool.false_ne_true
  · exact absurd (h1 _ h) Bool.false_ne_true
  · obtain ⟨G, hG, -⟩ := existsUnique_model_lift (A := fun _ : Bool => ℤ)
      (r := fun _ _ F => F = .refl ℤ ℤ) (K := {true}) (fun _ a => a) (fun _ _ F hF _ => hF ▸ rfl) 0
      fun i a h => h ⟨true, rfl, .single ⟨_, rfl⟩⟩
    exact (hG false a).symm.trans ((congrArg G h).trans (hG false b))

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} {h : integralGroup n o}
  {h' : integralGroup n' o'}

/-- **There is one zero**: the zeros of all groups are the same. -/
theorem of_zero (n n' : FloerVertex X .hat s) (o : n.diagram.Orientations)
    (o' : n'.diagram.Orientations) : of n o 0 = of n' o' 0 :=
  Quot.sound (.inr ⟨fun _ => rfl, fun _ => rfl⟩)

/-- **The elements of other systems count as zero**: only those of the canonical class add elements
to the limit. -/
theorem of_eq_of_zero_of_not_isInCanonicalClass (hn : ¬ IsInCanonicalClass n o)
    (h : integralGroup n o) : of n o h = of n o 0 :=
  Quot.sound (.inr ⟨fun h => absurd h hn, fun _ => rfl⟩)

/-- If moves lead from a canonical system to canonical systems alone among those of the diagram, as
the invariance of the canonical class says, then all elements of the others are zero. -/
theorem of_eq_of_zero_of_not_isCanonicalOrientation
    (hn : IsInCanonicalClass n o → n.diagram.IsCanonicalOrientation o s)
    (ho : ¬ n.diagram.IsCanonicalOrientation o s) (h : integralGroup n o) : of n o h = of n o 0 :=
  of_eq_of_zero_of_not_isInCanonicalClass (fun h => ho (hn h)) h

/-- Every element is represented at a vertex with a system in the canonical class, if there is
one. -/
theorem exists_of_eq (hn : IsInCanonicalClass n o) (c : SignedFloerLimit X s) :
    ∃ (n' : FloerVertex X .hat s) (o' : n'.diagram.Orientations) (h' : integralGroup n' o'),
      IsInCanonicalClass n' o' ∧ of n' o' h' = c := by
  obtain ⟨⟨⟨n', o'⟩, h'⟩, rfl⟩ := Quot.exists_rep c
  by_cases hn' : IsInCanonicalClass n' o'
  · exact ⟨n', o', h', hn', rfl⟩
  · exact ⟨n, o, 0, hn, (of_zero n n' o o').trans (of_eq_of_zero_of_not_isInCanonicalClass hn' h').symm⟩

/-- An element and its negative are the same. -/
theorem of_neg (n : FloerVertex X .hat s) (o : n.diagram.Orientations) (h : integralGroup n o) :
    of n o (-h) = of n o h :=
  of_apply (isSignedStepMap_neg n o)

/-- All isomorphisms of the groups, with identities, inverses and composites. -/
theorem isGroupoid_true : IsGroupoid (R := ℤ[X])
    (A := fun p : (n : FloerVertex X .hat s) × n.diagram.Orientations => integralGroup p.1 p.2)
    fun _ _ _ => True :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

/-- **Elements that are the same correspond under an isomorphism** of the two groups, or they are
zero. -/
theorem exists_equiv_of_eq (hn : IsInCanonicalClass n o)
    (hn' : IsInCanonicalClass n' o') (e : of n o h = of n' o' h') :
    (∃ F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o', F h = h') ∨ h = 0 ∧ h' = 0 :=
  (exists_or_of_eq isGroupoid_true (fun _ => trivial) e).imp (fun ⟨F, _, e⟩ => ⟨F, e⟩)
    fun ⟨h, h'⟩ => ⟨h hn, h' hn'⟩

/-- In the canonical class only zero is the same as zero. -/
theorem of_eq_of_zero_iff (hn : IsInCanonicalClass n o) : of n o h = of n' o' 0 ↔ h = 0 := by
  refine ⟨fun e => ?_, fun e => e ▸ of_zero ..⟩
  rcases exists_or_of_eq isGroupoid_true (fun _ => trivial) e with ⟨F, -, e⟩ | ⟨h, -⟩
  exacts [F.map_eq_zero_iff.1 e, h hn]

/-- **No addition**: where classes of the group of a pair add up in the limit, each is its own
negative.  So the elements up to sign form a set and no group. -/
theorem add_self_eq_zero (hn : IsInCanonicalClass n o)
    {add : SignedFloerLimit X s → SignedFloerLimit X s → SignedFloerLimit X s}
    (hadd : ∀ a b, of n o (a + b) = add (of n o a) (of n o b)) (h : integralGroup n o) :
    h + h = 0 :=
  (of_eq_of_zero_iff (o' := o) hn).1 <| by
    rw [hadd, ← add_neg_cancel h, hadd, of_neg]

/-- **Multiples**: multiplication by an element of the ring is a map of the limit. -/
theorem existsUnique_smul (p : ℤ[X]) : ∃! m : SignedFloerLimit X s → SignedFloerLimit X s,
    ∀ (n : FloerVertex X .hat s) (o : n.diagram.Orientations) (h : integralGroup n o),
      m (of n o h) = of n o (p • h) := by
  refine ⟨Quot.lift (fun a => of a.1.1 a.1.2 (p • a.2)) fun a b h => ?_, fun _ _ _ => rfl,
    fun m hm => funext fun c => Quot.inductionOn c fun a => hm a.1.1 a.1.2 a.2⟩
  rcases h with ⟨F, hF, e⟩ | ⟨ha, hb⟩
  · rw [← e, ← map_smul]
    exact (of_apply hF).symm
  · exact Quot.sound (.inr ⟨fun h => (congrArg (p • ·) (ha h)).trans (smul_zero p),
      fun h => (congrArg (p • ·) (hb h)).trans (smul_zero p)⟩)

/-- **Where the group is `ℤ` the elements are the natural numbers**: two integers are the same
exactly when they are equal up to sign. -/
theorem of_eq_of_iff (hn : IsInCanonicalClass n o) {h₁ h₂ : integralGroup n o}
    (e : integralGroup n o ≃+ ℤ) : of n o h₁ = of n o h₂ ↔ (e h₁).natAbs = (e h₂).natAbs := by
  constructor
  · intro h
    have key : ∀ {a b : integralGroup n o}, of n o a = of n o b → e a ∣ e b := fun {a b} h => by
      rcases exists_equiv_of_eq hn hn h with ⟨F, rfl⟩ | ⟨rfl, rfl⟩
      · have ha : a = e a • e.symm 1 := e.injective (by simp)
        refine ⟨e (F (e.symm 1)), ?_⟩
        conv_lhs => rw [ha]
        rw [map_zsmul, map_zsmul, smul_eq_mul]
      · exact dvd_rfl
    exact Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.2 (key h)) (Int.natAbs_dvd_natAbs.2 (key h.symm))
  · intro h
    rcases Int.natAbs_eq_natAbs_iff.1 h with h | h
    · rw [e.injective h]
    · rw [e.injective (h.trans (map_neg e h₂).symm), of_neg]

/-- **The quotient by the sign**: if a family of isomorphisms that contains the moves, inverses and
composites has from a pair to itself only the identity and its negative, then two elements of the
group are the same exactly when they are equal up to sign. -/
theorem of_eq_of_iff_eq_or_eq_neg (hn : IsInCanonicalClass n o)
    {q : ∀ i j : (n : FloerVertex X .hat s) × n.diagram.Orientations,
      (integralGroup i.1 i.2 ≃ₗ[ℤ[X]] integralGroup j.1 j.2) → Prop} (hq : IsGroupoid q)
    (hm : ∀ {i j F}, IsSignedStepMap i.1 j.1 i.2 j.2 F → q i j F)
    (h : ∀ F, q ⟨n, o⟩ ⟨n, o⟩ F → F = .refl .. ∨ F = .neg _) (a b : integralGroup n o) :
    of n o a = of n o b ↔ a = b ∨ a = -b := by
  refine ⟨fun e => ?_, ?_⟩
  · rcases exists_or_of_eq hq hm e with ⟨F, hF, rfl⟩ | ⟨ha, hb⟩
    · rcases h F hF with rfl | rfl
      exacts [.inl rfl, .inr (neg_neg a).symm]
    · exact .inl ((ha hn).trans (hb hn).symm)
  · rintro (rfl | rfl)
    exacts [rfl, of_neg n o b]

/-- **The group with signs**: let composites of moves join all groups in the canonical class that
are not trivial, and let them be unique up to sign.  Then signs can be chosen for them so that they
form a transitive system.  An element of its group has a member at each pair, and the isomorphisms
carry these to each other with their signs.  The limit is this group modulo `±1`. -/
theorem exists_isSignedSystem_and_equiv (hn : IsInCanonicalClass n o)
    (hj : ∀ p q : CanonicalPair s, Nontrivial p.group → ∃ F, p.IsComposite q F)
    (hl : ∀ (p : CanonicalPair s) F, p.IsComposite p F → F = .refl .. ∨ F = .neg _) :
    ∃ Φ : ∀ p q : CanonicalPair s, p.group ≃ₗ[ℤ[X]] q.group, IsSignedSystem Φ ∧
      ∃ e : MulAction.orbitRel.Quotient ℤˣ (compatibleFamilies Φ) ≃ SignedFloerLimit X s,
        ∀ (a : compatibleFamilies Φ) (p : CanonicalPair s), e ⟦a⟧ = of p.1.1 p.1.2 (a.1 p) := by
  obtain ⟨Φ, h⟩ := exists_isSignedSystem_of_forall hj hl
  refine ⟨Φ, h, h.exists_equiv_of_forall (p₀ := ⟨⟨n, o⟩, hn⟩) fun x y => ?_⟩
  exact eq_comm.trans (of_eq_of_iff_eq_or_eq_neg hn (isGroupoid_isComposite fun h => .symm _ h)
    (fun h => .single h) (hl ⟨⟨n, o⟩, hn⟩) y x)

/-- In genus zero every system of orientations is in the canonical class. -/
theorem isInCanonicalClass_of_genus_eq_zero {n : FloerVertex X .hat s} (h0 : n.diagram.genus = 0)
    (x : n.diagram.spinGenerators s) (o : n.diagram.Orientations) :
    IsInCanonicalClass n o :=
  isInCanonicalClass (isCanonicalOrientation_of_genus_eq_zero h0 o ⟨x.1, x.2⟩)

/-- In genus zero the hat group of a generator is `ℤ`, so its elements in the limit are the natural
numbers. -/
theorem exists_equiv_of_genus_eq_zero {n : FloerVertex X .hat s} (h0 : n.diagram.genus = 0)
    (x : n.diagram.spinGenerators s) (o : n.diagram.Orientations) :
    ∃ e : integralGroup n o ≃+ ℤ,
      ∀ h₁ h₂, of n o h₁ = of n o h₂ ↔ (e h₁).natAbs = (e h₂).natAbs := by
  have : Subsingleton (n.diagram.spinGenerators s) := subsingleton_spinGenerators h0
  obtain ⟨e, -⟩ := exists_equiv_isGeneratorClass_iff x fun a b k =>
    (ContactCurves.CobordismReduction.count_eq_zero_of_genus (J := n.path) (or := o) h0
      a.1 b.1 k).1
  exact ⟨e, fun _ _ => of_eq_of_iff (isInCanonicalClass_of_genus_eq_zero h0 x o) e⟩

open FloerTheory.StabilisationValue in
/-- Example: on the three-sphere the elements `0`, `1`, `2` of the group of the diagram of genus
zero differ in the limit. -/
theorem exists_sphere (s : StabilisationExample.baseSphere.SpinClass)
    (o : (sphereVertex .hat s).diagram.Orientations) :
    ∃ h : integralGroup (sphereVertex .hat s) o, of _ o 0 ≠ of _ o h ∧ of _ o h ≠ of _ o (h + h) ∧
      of _ o 0 ≠ of _ o (h + h) := by
  obtain ⟨⟨x⟩, -⟩ := nonempty_spinGenerators s
  obtain ⟨e, he⟩ := exists_equiv_of_genus_eq_zero rfl x o
  refine ⟨e.symm 1, ?_⟩
  simp only [ne_eq, he, map_add, map_zero, AddEquiv.apply_symm_apply]
  decide

open FloerTheory.StabilisationValue in
/-- Example: on the three-sphere no addition of the limit is that of the group `ℤ`. -/
theorem not_exists_add_sphere (s : StabilisationExample.baseSphere.SpinClass)
    (o : (sphereVertex .hat s).diagram.Orientations) :
    ¬ ∃ add : SignedFloerLimit StabilisationExample.baseSphere s →
        SignedFloerLimit StabilisationExample.baseSphere s →
          SignedFloerLimit StabilisationExample.baseSphere s,
      ∀ a b, of (sphereVertex .hat s) o (a + b) = add (of _ o a) (of _ o b) := fun ⟨_, hadd⟩ => by
  obtain ⟨⟨x⟩, -⟩ := nonempty_spinGenerators s
  obtain ⟨e, -⟩ := exists_equiv_of_genus_eq_zero rfl x o
  have h := congrArg e
    (add_self_eq_zero (isInCanonicalClass_of_genus_eq_zero rfl x o) hadd (e.symm 1))
  simp at h

open StabilisationExample in
/-- Example: on the three-sphere the groups of the diagrams of genus zero and one have the same
elements in the limit. -/
theorem range_of_eq (s : baseSphere.SpinClass) (o : base.Orientations)
    (o' : stabilisedBase.Orientations) :
    Set.range (of (sphereVertex .hat s) o) =
      Set.range (of (FloerTheory.StabilisedVertexValues.vertex .hat s) o') := by
  obtain ⟨e, h, h'⟩ := exists_isSignedStepMap_stabilisation s o o'
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨e a, of_apply h⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨e.symm a, of_apply h'⟩

/-- Example: on a diagram of genus one of `S² × S¹` the group is `ℤ²` for one system of orientations,
which is canonical, and `ℤ/2` for another, which is not. -/
theorem exists_sphereCircle : ∃ (s : FloerTheory.SphereCircleVertex.based.SpinClass)
    (n : FloerVertex FloerTheory.SphereCircleVertex.based .hat s) (o o' : n.diagram.Orientations),
    Nonempty (integralGroup n o ≃+ ℤ × ℤ) ∧ n.diagram.IsCanonicalOrientation o s ∧
    Nonempty (integralGroup n o' ≃+ ZMod 2) ∧ ¬ n.diagram.IsCanonicalOrientation o' s := by
  obtain ⟨s, -, ⟨o, ho⟩, o', ⟨e'⟩⟩ := SphereCircle.exists_spinClass
  refine ⟨s, SphereCircle.vertex s, o, o', ho, (SphereCircle.isCanonicalOrientation_iff o).2 ho,
    ⟨e'⟩, fun h => ?_⟩
  obtain ⟨e⟩ := (SphereCircle.isCanonicalOrientation_iff o').1 h
  exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite (ℤ × ℤ)))
    (Finite.of_equiv (ZMod 2) (e'.symm.trans e).toEquiv)

open FurtherProofs.OpenBook StepParity

/-- Elements that are the same correspond under an isomorphism that keeps the parity, or they are
zero. -/
theorem exists_keepsParts_of_eq (hn : IsInCanonicalClass n o)
    (hn' : IsInCanonicalClass n' o') (e : of n o h = of n' o' h') :
    (∃ F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o', KeepsParts F.toLinearMap ∧ F h = h') ∨
      h = 0 ∧ h' = 0 :=
  (exists_or_of_eq (q := fun _ _ F => KeepsParts F.toLinearMap)
    ⟨fun _ => ShiftsParts.id fun _ _ => rfl, fun h => ShiftsParts.symm h,
      fun h h' => ShiftsParts.comp h' h⟩ keepsParts_of_isSignedStepMap e).imp id
    fun ⟨h, h'⟩ => ⟨h hn, h' hn'⟩

/-- Zero is of one parity. -/
theorem isHomogeneousModulo_zero {G : Type*} {M : G → ℤ} {N : ℕ} {c : G → G → ℤ → ℤ} {L : Set ℤ} :
    IsHomogeneousModulo M N (0 : levelHomology c L) :=
  ⟨0, 0, by rw [map_zero]; exact zero_mem _, by simp, rfl⟩

/-- **Elements of one parity**, even or odd for the intersection of the two tori at the generators,
are the same only as elements of one parity. -/
theorem isHomogeneousModulo_iff_of_eq (hn : IsInCanonicalClass n o)
    (hn' : IsInCanonicalClass n' o') (e : of n o h = of n' o' h') :
    IsHomogeneousModulo (fun x : n.diagram.spinGenerators s => parity x.1) 2 h ↔
      IsHomogeneousModulo (fun x : n'.diagram.spinGenerators s => parity x.1) 2 h' := by
  have key : ∀ {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} {h : integralGroup n o} {h' : integralGroup n' o'},
      IsInCanonicalClass n o → IsInCanonicalClass n' o' → of n o h = of n' o' h' →
      IsHomogeneousModulo (fun x : n.diagram.spinGenerators s => parity x.1) 2 h →
      IsHomogeneousModulo (fun x : n'.diagram.spinGenerators s => parity x.1) 2 h' :=
    fun hn hn' e he => by
      rcases exists_keepsParts_of_eq hn hn' e with ⟨F, hF, rfl⟩ | ⟨-, rfl⟩
      exacts [hF.isHomogeneousModulo he, isHomogeneousModulo_zero]
  exact ⟨key hn hn' e, key hn' hn e.symm⟩

/-- Example: on `S² × S¹` two elements of the group `ℤ²` are the same only if their coordinates
agree up to signs and order. -/
theorem exists_natAbs_eq_sphereCircle : ∃ (s : FloerTheory.SphereCircleVertex.based.SpinClass)
    (n : FloerVertex FloerTheory.SphereCircleVertex.based .hat s) (o : n.diagram.Orientations)
    (e : integralGroup n o ≃+ ℤ × ℤ), ∀ a b, of n o a = of n o b →
      (e b).1.natAbs = (e a).1.natAbs ∧ (e b).2.natAbs = (e a).2.natAbs ∨
        (e b).1.natAbs = (e a).2.natAbs ∧ (e b).2.natAbs = (e a).1.natAbs := by
  obtain ⟨s, o, e, he⟩ := SphereCircle.exists_equiv_isHomogeneousModulo_iff
  have hn := isInCanonicalClass ((SphereCircle.isCanonicalOrientation_iff o).2 ⟨e⟩)
  refine ⟨s, SphereCircle.vertex s, o, e, fun a b h => ?_⟩
  rcases exists_keepsParts_of_eq hn hn h with ⟨F, hF, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := SphereCircle.natAbs_eq_of_keepsAxes ((e.symm.trans F.toAddEquiv).trans e)
      (fun c hc => (he _).1 (hF.isHomogeneousModulo ((he _).2 (by simpa using hc)))) (e a)
    simpa using h1
  · exact .inl ⟨rfl, rfl⟩

/-- Example: an automorphism of the group of a vertex can carry an element to one that differs from
it in the limit.  On `S² × S¹` one does. -/
theorem exists_equiv_of_ne : ∃ (X : BasedThreeManifold) (s : X.SpinClass)
    (n : FloerVertex X .hat s) (o : n.diagram.Orientations) (h : integralGroup n o)
    (F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o), of n o (F h) ≠ of n o h := by
  obtain ⟨s, o, h, F, h₁, h₂⟩ := SphereCircle.exists_equiv_not_isHomogeneousModulo
  have hn : IsInCanonicalClass (SphereCircle.vertex s) o := by
    refine isInCanonicalClass (by_contra fun hn => h₂ ?_)
    by_cases h0 : h = 0
    · rwa [h0, map_zero, ← h0]
    · rwa [SphereCircle.eq_of_not_isCanonicalOrientation hn (F.map_ne_zero_iff.2 h0) h0]
  exact ⟨_, s, SphereCircle.vertex s, o, h, F, fun e =>
    h₂ ((isHomogeneousModulo_iff_of_eq hn hn e).2 h₁)⟩

end StatementNotions.SignedFloerLimit
